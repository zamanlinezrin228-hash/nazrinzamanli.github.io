#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
build_meditation.py — Azərbaycan dilində rəhbərli meditasiya audiosu qurur.

script.txt-dəki mətni edge-tts ilə səsləndirir, hər [FASİLƏ N] işarəsinin
yerinə dəqiq N saniyəlik sükut qoyur, "..." olan yerlərdə qısa dayanma əlavə
edir, səs səviyyəsini bütün fayl boyu bərabərləşdirir (~ -16 LUFS), varsa
music.mp3-ü fon kimi əlavə edir və nəticəni MP3 kimi saxlayır.

İstifadə:
    python build_meditation.py                   # Banu (qadın səsi) -> su_baskini_girisi.mp3
    python build_meditation.py --voice babek     # Babək (kişi səsi) -> su_baskini_girisi_babek.mp3
    python build_meditation.py --check           # yalnız script.txt-i yoxla, səs yaratma
    python build_meditation.py --no-music        # music.mp3 olsa belə fon musiqisiz

Tələblər:
    pip install edge-tts pydub
    pip install audioop-lts      # yalnız Python 3.13 və yuxarı üçün (pydub ona ehtiyac duyur)
    ffmpeg sistemdə quraşdırılmalıdır (https://ffmpeg.org)

Fon musiqisi: qovluqda music.mp3 varsa əlavə olunur. Yoxdursa, `python make_music.py`
ilə orijinal sakit fon musiqisi yarada və ya öz music.mp3 faylınızı qoya bilərsiniz.

Səsləndirilmiş hissələr .tts_cache/ qovluğunda saxlanır. script.txt-də bir
cümləni dəyişib yenidən işlətsəniz, yalnız dəyişən hissə yenidən yaradılır.
"""

from __future__ import annotations

import argparse
import asyncio
import hashlib
import os
import re
import shutil
import statistics
import subprocess
import sys
import unicodedata
import warnings as _warnings
from dataclasses import dataclass, field
from pathlib import Path

_warnings.filterwarnings("ignore", category=SyntaxWarning)  # pydub-un yeni Python-da zərərsiz xəbərdarlıqları

# =============================================================================
# AYARLAR — lazım olanı burada dəyişin
# =============================================================================
BASE_DIR = Path(__file__).resolve().parent

SCRIPT_FILE = BASE_DIR / "script.txt"
MUSIC_FILE = BASE_DIR / "music.mp3"          # varsa, fon musiqisi kimi istifadə olunur
OUTPUT_FILE = BASE_DIR / "su_baskini_girisi.mp3"
CACHE_DIR = BASE_DIR / ".tts_cache"

VOICES = {
    "banu": "az-AZ-BanuNeural",    # qadın (əsas)
    "babek": "az-AZ-BabekNeural",  # kişi (alternativ)
}
DEFAULT_VOICE = "banu"
RATE = "-20%"                 # yavaş, sakit
PITCH = "-2Hz"

FADE_MS = 150                 # hər səs seqmentinin əvvəlində və sonunda fade-in/fade-out
ELLIPSIS_PAUSE_MS = 1200      # "..." yerində əlavə sükut (0 = bölmə, yalnız TTS-in öz dayanması)
PARAGRAPH_GAP_MS = 1200       # [FASİLƏ] işarəsi olmayan abzas keçidində sükut
LEAD_IN_MS = 500              # faylın ən əvvəlində sükut
TRIM_SILENCE = True           # TTS-in öz baş/son sükutunu FADE_MS uzunluğuna qədər qısalt
TRIM_THRESHOLD_DBFS = -50.0

TARGET_LUFS = -16.0           # yekun inteqral səs səviyyəsi
LIMIT_DBFS = -1.5             # pik limiteri (kəsik/xışıltı olmasın deyə)
WORK_LUFS = -23.0             # aralıq iş səviyyəsi (16-bit emalda ehtiyat payı saxlayır)
MAX_SEGMENT_GAIN_DB = 6.0     # hissələr arası bərabərləşdirmədə maksimum düzəliş

MUSIC_BELOW_SPEECH_DB = 16.0  # fon musiqisi nitqdən bu qədər dB aşağı (22 = çox zəif, telefonda eşidilmir)
MUSIC_FADE_IN_MS = 3000
MUSIC_FADE_OUT_MS = 8000
MUSIC_LOOP_CROSSFADE_MS = 1500
MUSIC_INTRO_MS = 4000         # musiqi varsa: səs başlamazdan əvvəl yalnız musiqi (LEAD_IN_MS əvəzinə)
MUSIC_OUTRO_MS = 4000         # musiqi varsa: sonda əlavə musiqi, fade-out son sözdən sonra bitsin

SAMPLE_RATE = 44100
CHANNELS = 2
BITRATE = "128k"
TITLE = ""                    # MP3 başlığı (ID3); boş qalsa yazılmır

TTS_CONCURRENCY = 4
TTS_RETRIES = 4
MAX_PAUSE_SECONDS = 900       # bundan uzun fasilə şübhəli sayılır (xəbərdarlıq)

# =============================================================================
# [FASİLƏ N] işarələrinin oxunması və yoxlanması
# =============================================================================
# Düzgün format (orijinal mətndə): [FASİLƏ 5], [FASİLƏ 2.5]
STRICT_RE = re.compile(r"\[\s*FASİLƏ\s+(\d+(?:\.\d+)?)\s*\]")
# Aşağıdakılar "qatlanmış" mətndə işləyir: böyük hərf, İ→I, Ə→E, diakritiksiz.
# Qeyri-standart, amma başa düşülən yazılışlar: [FASILE 5], [fasilə: 5 san], [PAUZA 5]
LENIENT_RE = re.compile(
    r"\[\s*(?:FASIL[EA]H?|PAUZA|PAUSE)\s*[:=\-]?\s*(\d+(?:[.,]\d+)?)\s*"
    r"(?:SANIYE|SAN|SN|SEC|S)?\.?\s*\]"
)
# Mətndə axtarılan bütün namizədlər: istənilən [...], bağlanmamış "[FASİLƏ 5"
# və mötərizəsiz "FASİLƏ 5"
_BARE = r"(?:FASIL[EA]H?|PAUZA)\s*[:=]?\s*\d+(?:[.,]\d+)?(?:\s*(?:SANIYE|SAN|SN)\b)?"
TOKEN_RE = re.compile(
    r"\[[^\[\]\n]*\]"
    r"|\[\s*" + _BARE +
    r"|(?<![\w\[])" + _BARE
)
PAUSE_WORD_RE = re.compile(r"FASIL|PAUZ|PAUSE")
ELLIPSIS_SPLIT_RE = re.compile(r"(?<=\.\.\.)(?!\.)\s*")


def _fold_char(c: str) -> str:
    """Bir simvolu bir simvola çevirir (uzunluq dəyişmir ki, mövqelər uyğun qalsın)."""
    if c in "əƏ":
        return "E"
    base = unicodedata.normalize("NFD", c)[0]
    up = base.upper()
    return up if len(up) == 1 else base


def fold(s: str) -> str:
    return "".join(_fold_char(c) for c in s)


@dataclass
class Speech:
    text: str
    line: int
    fragments: list[str] = field(default_factory=list)


@dataclass
class Pause:
    seconds: float
    line: int
    raw: str
    auto: bool = False   # True = işarə deyil, skriptin özü əlavə etdi (abzas keçidi)


def split_fragments(text: str) -> list[str]:
    """Mətni "..." yerlərindən bölür; "..." əvvəlki hissədə qalır (təbii, enən intonasiya)."""
    if ELLIPSIS_PAUSE_MS <= 0:
        return [text]
    parts = [p.strip() for p in ELLIPSIS_SPLIT_RE.split(text)]
    return [p for p in parts if re.search(r"\w", p)]


def parse_script(raw: str):
    text = unicodedata.normalize("NFC", raw)
    text = text.replace("\r\n", "\n").replace("\r", "\n").replace("…", "...")
    folded = fold(text)
    assert len(folded) == len(text)

    warnings: list[tuple[int, str]] = []
    items: list[Speech | Pause] = []

    def line_of(pos: int) -> int:
        return text.count("\n", 0, pos) + 1

    # 1) Bütün namizəd işarələri tap və təsnif et
    clean = list(text)          # tanınmayan [..] işarələri burada boşluqla silinir
    pauses: list[tuple[int, int, float, str]] = []
    covered: list[tuple[int, int]] = []
    for m in TOKEN_RE.finditer(folded):
        s, e = m.span()
        raw_tok, f_tok, line = text[s:e], m.group(0), line_of(s)
        if raw_tok.startswith("[") and not raw_tok.endswith("]"):
            covered.append((s, e))
            sec = float(re.search(r"\d+(?:[.,]\d+)?", raw_tok).group(0).replace(",", "."))
            pauses.append((s, e, sec, raw_tok))
            warnings.append((line, f"{raw_tok!r}: mötərizə bağlanmayıb → [FASİLƏ {sec:g}] kimi qəbul edildi"))
        elif raw_tok.startswith("["):
            covered.append((s, e))
            strict = STRICT_RE.fullmatch(raw_tok)
            lenient = LENIENT_RE.fullmatch(f_tok)
            if strict:
                pauses.append((s, e, float(strict.group(1)), raw_tok))
            elif lenient:
                sec = float(lenient.group(1).replace(",", "."))
                pauses.append((s, e, sec, raw_tok))
                warnings.append((line, f"qeyri-standart yazılış {raw_tok!r} → [FASİLƏ {sec:g}] kimi qəbul edildi"))
            elif PAUSE_WORD_RE.search(f_tok):
                clean[s:e] = " " * (e - s)
                warnings.append((line, f"səhv formatda fasilə işarəsi {raw_tok!r} (saniyə oxunmur) — NƏZƏRƏ ALINMADI"))
            else:
                clean[s:e] = " " * (e - s)
                warnings.append((line, f"tanınmayan işarə {raw_tok!r} — səsləndirilmədi, fasilə də qoyulmadı"))
        else:
            # Mötərizəsiz "FASİLƏ 5" — yalnız böyük hərflə yazılıbsa işarə sayılır
            word = raw_tok.split()[0].rstrip(":=")
            if word.isupper():
                covered.append((s, e))
                sec = float(re.search(r"\d+(?:[.,]\d+)?", raw_tok).group(0).replace(",", "."))
                pauses.append((s, e, sec, raw_tok))
                warnings.append((line, f"{raw_tok!r} mötərizəsiz yazılıb → [FASİLƏ {sec:g}] kimi qəbul edildi"))

    # 2) İşarə kimi tanınmayan "fasilə" sözləri (tapılmayan işarə ola bilər)
    for m in PAUSE_WORD_RE.finditer(folded):
        if not any(s <= m.start() < e for s, e in covered):
            ln = line_of(m.start())
            snippet = text[m.start():m.start() + 14].split("\n")[0]
            warnings.append((ln, f"'{snippet}…' işarə kimi tanınmadı (mötərizə və ya rəqəm yoxdur?) — mətn kimi səsləndiriləcək"))

    clean_text = "".join(clean)

    # 3) Mətn hissələrini və fasilələri ardıcıllıqla yığ
    def add_speech(start: int, end: int) -> None:
        chunk = clean_text[start:end]
        for b in re.finditer(r"[\[\]]", chunk):
            warnings.append((line_of(start + b.start()), f"cütü olmayan mötərizə '{b.group(0)}' — silindi (işarə yarımçıq qalıb?)"))
        # Abzaslara böl (boş sətirlə ayrılan)
        offset = start
        paragraphs = []
        for para in re.split(r"(\n\s*\n)", chunk):
            if para.strip() and not re.fullmatch(r"\n\s*\n", para):
                lead = len(para) - len(para.lstrip())
                paragraphs.append((offset + lead, para))
            offset += len(para)
        for i, (pos, para) in enumerate(paragraphs):
            body = re.sub(r"[\[\]]", " ", para)
            body = re.sub(r"\s+", " ", body).strip()
            if not re.search(r"\w", body):
                continue
            if i > 0:
                ln = line_of(pos)
                warnings.append((ln, f"bu abzasdan əvvəl [FASİLƏ] işarəsi yoxdur — {PARAGRAPH_GAP_MS / 1000:g} san qısa sükut qoyuldu"))
                items.append(Pause(PARAGRAPH_GAP_MS / 1000, ln, "(abzas)", auto=True))
            items.append(Speech(body, line_of(pos), split_fragments(body)))

    prev = 0
    for s, e, sec, raw_tok in sorted(pauses):
        add_speech(prev, s)
        prev = e
        line = line_of(s)
        if sec <= 0:
            warnings.append((line, f"{raw_tok!r}: fasilə 0 saniyədir — nəzərə alınmadı"))
            continue
        if sec > MAX_PAUSE_SECONDS:
            warnings.append((line, f"{raw_tok!r}: {sec:g} san çox uzundur — yoxlayın (yenə də qoyuldu)"))
        items.append(Pause(sec, line, raw_tok))
    add_speech(prev, len(clean_text))

    real_pauses = [it for it in items if isinstance(it, Pause) and not it.auto]
    if not real_pauses:
        warnings.append((0, "mətndə heç bir [FASİLƏ N] işarəsi tapılmadı"))
    warnings.sort(key=lambda w: w[0])
    return items, warnings


# =============================================================================
# Köməkçi funksiyalar
# =============================================================================
def die(msg: str, code: int = 1) -> None:
    print(f"\nXƏTA: {msg}", file=sys.stderr)
    sys.exit(code)


def fmt_mmss(seconds: float) -> str:
    m, s = divmod(int(round(seconds)), 60)
    return f"{m}:{s:02d}"


def get_proxy(cli_proxy: str | None) -> str | None:
    return cli_proxy or os.environ.get("HTTPS_PROXY") or os.environ.get("https_proxy") or None


def edge_tts_cmd() -> list[str]:
    exe = shutil.which("edge-tts")
    return [exe] if exe else [sys.executable, "-m", "edge_tts"]


def check_voices(voice: str, proxy: str | None) -> None:
    """`edge-tts --list-voices` ilə az-AZ səslərinin mövcudluğunu yoxlayır."""
    cmd = edge_tts_cmd() + ["--list-voices"]
    if proxy:
        cmd += ["--proxy", proxy]
    print("Səslər yoxlanılır: edge-tts --list-voices ...")
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", timeout=120)
    except (OSError, subprocess.TimeoutExpired) as e:
        die(f"edge-tts işə düşmədi: {e}")
    if r.returncode != 0:
        tail = "\n".join(r.stderr.strip().splitlines()[-3:])
        die("edge-tts səs siyahısını ala bilmədi (internet bağlantısını yoxlayın).\n" + tail)
    az = sorted({ln.split()[0] for ln in r.stdout.splitlines() if ln.startswith("az-AZ")})
    print("  Tapılan az-AZ səsləri: " + (", ".join(az) if az else "(yoxdur)"))
    if voice not in az:
        die(f"{voice} səsi edge-tts siyahısında yoxdur.")


def cache_path(text: str, voice: str) -> Path:
    key = hashlib.sha1(f"{voice}\n{RATE}\n{PITCH}\n{text}".encode("utf-8")).hexdigest()[:20]
    return CACHE_DIR / voice / f"{key}.mp3"


async def synthesize_all(texts: list[str], voice: str, proxy: str | None, use_cache: bool) -> dict[str, Path]:
    import edge_tts

    unique = list(dict.fromkeys(texts))
    paths = {t: cache_path(t, voice) for t in unique}
    todo = [t for t in unique if not (use_cache and paths[t].exists() and paths[t].stat().st_size > 0)]
    print(f"Səsləndirmə: {len(unique)} unikal hissə, {len(unique) - len(todo)} keşdən, {len(todo)} yenidən yaradılır")
    if not todo:
        return paths
    (CACHE_DIR / voice).mkdir(parents=True, exist_ok=True)
    sem = asyncio.Semaphore(TTS_CONCURRENCY)
    done = 0

    async def one(text: str) -> None:
        nonlocal done
        path = paths[text]
        tmp = path.with_suffix(".part")
        last_err: Exception | None = None
        async with sem:
            for attempt in range(1, TTS_RETRIES + 1):
                try:
                    comm = edge_tts.Communicate(text, voice, rate=RATE, pitch=PITCH, proxy=proxy)
                    await comm.save(str(tmp))
                    if not tmp.exists() or tmp.stat().st_size == 0:
                        raise RuntimeError("boş audio qayıtdı")
                    tmp.replace(path)
                    done += 1
                    print(f"  [{done}/{len(todo)}] {text[:70]}")
                    return
                except Exception as e:  # şəbəkə xətaları və s. — yenidən cəhd
                    last_err = e
                    tmp.unlink(missing_ok=True)
                    await asyncio.sleep(1.5 * attempt)
        raise RuntimeError(f"TTS alınmadı: {text[:60]!r}: {type(last_err).__name__}: {last_err}")

    await asyncio.gather(*(one(t) for t in todo))
    return paths


def load_audio(path: Path):
    """Faylı ffmpeg ilə 44.1 kHz stereo 16-bit-ə çevirib pydub AudioSegment kimi qaytarır."""
    from pydub import AudioSegment

    r = subprocess.run(
        ["ffmpeg", "-v", "error", "-i", str(path), "-f", "s16le", "-acodec", "pcm_s16le",
         "-ar", str(SAMPLE_RATE), "-ac", str(CHANNELS), "-"],
        capture_output=True,
    )
    if r.returncode != 0 or not r.stdout:
        die(f"{path} oxunmadı: {r.stderr.decode(errors='replace')[-300:]}")
    return AudioSegment(data=r.stdout, sample_width=2, frame_rate=SAMPLE_RATE, channels=CHANNELS)


def silence(seconds: float):
    from pydub import AudioSegment

    frames = int(round(seconds * SAMPLE_RATE))
    return AudioSegment(data=b"\x00" * (frames * 2 * CHANNELS), sample_width=2,
                        frame_rate=SAMPLE_RATE, channels=CHANNELS)


def measure(seg, peak: bool = False) -> tuple[float, float]:
    """EBU R128: (inteqral səs səviyyəsi LUFS, true peak dBFS). Sükut hissələri ölçməyə daxil olmur."""
    r = subprocess.run(
        ["ffmpeg", "-hide_banner", "-nostats", "-f", "s16le", "-ar", str(seg.frame_rate),
         "-ac", str(seg.channels), "-i", "-", "-af", f"ebur128=peak={'true' if peak else 'none'}",
         "-f", "null", "-"],
        input=seg.raw_data, capture_output=True,
    )
    return parse_ebur128(r.stderr.decode(errors="replace"))


def measure_file(path: Path) -> tuple[float, float]:
    r = subprocess.run(
        ["ffmpeg", "-hide_banner", "-nostats", "-i", str(path), "-af", "ebur128=peak=true", "-f", "null", "-"],
        capture_output=True,
    )
    return parse_ebur128(r.stderr.decode(errors="replace"))


def parse_ebur128(log: str) -> tuple[float, float]:
    summary = log[log.rfind("Summary:"):]
    i = re.search(r"I:\s*(-?[\d.]+|-inf)\s*LUFS", summary)
    p = re.search(r"Peak:\s*(-?[\d.]+|-inf)\s*dBFS", summary)
    to_f = lambda m: float(m.group(1)) if m and m.group(1) != "-inf" else float("-inf")
    return to_f(i), to_f(p)


def trim_edges(seg):
    """TTS-in uzun baş/son sükutunu qısaldır, FADE_MS qədər təbii sükut saxlayır."""
    from pydub.silence import detect_leading_silence

    lead = detect_leading_silence(seg, silence_threshold=TRIM_THRESHOLD_DBFS, chunk_size=5)
    trail = detect_leading_silence(seg.reverse(), silence_threshold=TRIM_THRESHOLD_DBFS, chunk_size=5)
    start = max(0, lead - FADE_MS)
    end = len(seg) - max(0, trail - FADE_MS)
    return seg[start:end] if end - start > 2 * FADE_MS else seg


def build_music_bed(music_path: Path, total_ms: int, speech_lufs: float):
    music = load_audio(music_path)
    m_lufs, _ = measure(music)
    if m_lufs == float("-inf"):
        print("  music.mp3 sükutdur — fon musiqisi əlavə edilmədi")
        return None
    gain = (speech_lufs - MUSIC_BELOW_SPEECH_DB) - m_lufs
    music = music.apply_gain(gain)
    # Döngü: hər təkrarda sonu ilə əvvəli crossfade olunur ki, birləşmə yerində kəsik olmasın
    xf = max(0, min(MUSIC_LOOP_CROSSFADE_MS, len(music) // 4))
    if xf:
        head = music[:xf].fade_in(xf).overlay(music[-xf:].fade_out(xf))
        first = music[:-xf]
        unit = head + music[xf:-xf]
    else:
        first = unit = music
    reps = max(0, -(-(total_ms - len(first)) // max(1, len(unit))))
    bed = first._spawn(first.raw_data + unit.raw_data * reps)[:total_ms]
    if len(bed) < total_ms:
        bed += silence((total_ms - len(bed)) / 1000)
    bed = bed.fade_in(min(MUSIC_FADE_IN_MS, total_ms // 4)).fade_out(min(MUSIC_FADE_OUT_MS, total_ms // 2))
    print(f"  music.mp3: {fmt_mmss(len(music) / 1000)}, {m_lufs:.1f} LUFS → {m_lufs + gain:.1f} LUFS "
          f"(nitqdən {MUSIC_BELOW_SPEECH_DB:g} dB aşağı), {reps + 1} dəfə təkrarlandı")
    return bed


def master_filter(gain_db: float) -> str:
    """Yekun gücləndirmə + pik limiteri (float-da işləyir, 16-bit kəsilməsi olmur)."""
    limit = 10 ** (LIMIT_DBFS / 20)
    help_txt = subprocess.run(["ffmpeg", "-hide_banner", "-h", "filter=alimiter"],
                              capture_output=True, text=True).stdout
    latency = ":latency=1" if "latency" in help_txt else ""
    return f"volume={gain_db:.2f}dB:precision=float,alimiter=limit={limit:.4f}:level=0:attack=5:release=80{latency}"


def calibrate_gain(voice_seg, start_lufs: float) -> tuple[float, float]:
    """Yalnız nitqi limiterdən keçirib ölçür və nitq dəqiq TARGET_LUFS olana qədər gücləndirməni düzəldir.
    Belə ki, fondakı musiqi nitqin səviyyəsinə təsir etmir."""
    gain = TARGET_LUFS - start_lufs
    lufs = start_lufs
    for _ in range(4):
        r = subprocess.run(
            ["ffmpeg", "-hide_banner", "-nostats", "-f", "s16le", "-ar", str(voice_seg.frame_rate),
             "-ac", str(voice_seg.channels), "-i", "-", "-af", master_filter(gain) + ",ebur128=peak=none",
             "-f", "null", "-"],
            input=voice_seg.raw_data, capture_output=True,
        )
        lufs = parse_ebur128(r.stderr.decode(errors="replace"))[0]
        if abs(lufs - TARGET_LUFS) <= 0.1:
            break
        gain += TARGET_LUFS - lufs
    return gain, lufs


def encode_mp3(seg, out_path: Path, gain_db: float) -> None:
    cmd = ["ffmpeg", "-y", "-v", "error", "-f", "s16le", "-ar", str(seg.frame_rate), "-ac", str(seg.channels),
           "-i", "-", "-af", master_filter(gain_db), "-ar", str(SAMPLE_RATE), "-ac", str(CHANNELS),
           "-c:a", "libmp3lame", "-b:a", BITRATE, "-id3v2_version", "3"]
    if TITLE:
        cmd += ["-metadata", f"title={TITLE}"]
    cmd.append(str(out_path))
    r = subprocess.run(cmd, input=seg.raw_data, capture_output=True)
    if r.returncode != 0:
        die("MP3 yazılmadı: " + r.stderr.decode(errors="replace")[-500:])


def probe(path: Path) -> dict:
    r = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "format=duration,bit_rate:stream=sample_rate,channels",
         "-of", "default=nw=1", str(path)],
        capture_output=True, text=True,
    )
    info = {}
    for line in r.stdout.splitlines():
        k, _, v = line.partition("=")
        info[k] = v
    return info


# =============================================================================
# Əsas axın
# =============================================================================
def main() -> None:
    try:
        sys.stdout.reconfigure(encoding="utf-8")
        sys.stderr.reconfigure(encoding="utf-8")
    except Exception:
        pass

    ap = argparse.ArgumentParser(description="Azərbaycan dilində rəhbərli meditasiya audiosu qurur.")
    ap.add_argument("--voice", default=DEFAULT_VOICE,
                    help="banu (qadın, əsas), babek (kişi) və ya tam səs adı, məs. az-AZ-BabekNeural")
    ap.add_argument("--script", type=Path, default=SCRIPT_FILE, help="mətn faylı (default: script.txt)")
    ap.add_argument("--out", type=Path, default=None, help="çıxış MP3 faylı")
    ap.add_argument("--music", type=Path, default=MUSIC_FILE, help="fon musiqisi (default: music.mp3, varsa)")
    ap.add_argument("--no-music", action="store_true", help="fon musiqisi əlavə etmə")
    ap.add_argument("--check", action="store_true", help="yalnız mətni və işarələri yoxla, səs yaratma")
    ap.add_argument("--no-cache", action="store_true", help="keşi nəzərə alma, hər şeyi yenidən səsləndir")
    ap.add_argument("--proxy", default=None, help="HTTP proxy (default: HTTPS_PROXY mühit dəyişəni)")
    args = ap.parse_args()

    voice = VOICES.get(args.voice.lower(), args.voice)
    out_path = args.out
    if out_path is None:
        out_path = OUTPUT_FILE
        if voice != VOICES[DEFAULT_VOICE]:
            short = next((k for k, v in VOICES.items() if v == voice), voice)
            out_path = OUTPUT_FILE.with_name(f"{OUTPUT_FILE.stem}_{short}{OUTPUT_FILE.suffix}")

    # ---- 1. Mətnin oxunması və [FASİLƏ N] yoxlaması --------------------------
    if not args.script.exists():
        die(f"{args.script} tapılmadı.")
    items, warnings = parse_script(args.script.read_text(encoding="utf-8"))
    speeches = [it for it in items if isinstance(it, Speech)]
    pauses = [it for it in items if isinstance(it, Pause) and not it.auto]
    fragments = [f for sp in speeches for f in sp.fragments]
    n_ellipsis = sum(len(sp.fragments) - 1 for sp in speeches)
    pause_total = sum(p.seconds for p in items if isinstance(p, Pause)) + n_ellipsis * ELLIPSIS_PAUSE_MS / 1000

    print(f"Mətn: {args.script.name} — {len(speeches)} mətn hissəsi, {len(fragments)} səs seqmenti")
    print(f"[FASİLƏ N] işarələri: {len(pauses)} tapıldı, cəmi {sum(p.seconds for p in pauses):g} san "
          f"({fmt_mmss(sum(p.seconds for p in pauses))})")
    print("  " + ", ".join(f"{p.seconds:g}" for p in pauses))
    print(f'"..." dayanmaları: {n_ellipsis} × {ELLIPSIS_PAUSE_MS / 1000:g} san')
    if warnings:
        print(f"\nXƏBƏRDARLIQ ({len(warnings)}):")
        for ln, msg in warnings:
            print(f"  ⚠ {'sətir ' + str(ln) + ': ' if ln else ''}{msg}")
    else:
        print("Bütün işarələr düzgün oxundu, xəbərdarlıq yoxdur.")
    if args.check:
        print(f"\n(--check) Səs yaradılmadı. Təxmini sükut cəmi: {fmt_mmss(pause_total)} + nitq.")
        return

    # ---- 2. Alətlər və səslərin yoxlanması ----------------------------------
    if not shutil.which("ffmpeg") or not shutil.which("ffprobe"):
        die("ffmpeg/ffprobe tapılmadı. Quraşdırın: https://ffmpeg.org/download.html")
    try:
        import edge_tts  # noqa: F401
        from pydub import AudioSegment  # noqa: F401
    except ImportError as e:
        hint = " (Python 3.13+ üçün: pip install audioop-lts)" if "audioop" in str(e) else ""
        die(f"Paket çatışmır: {e}. Quraşdırın: pip install edge-tts pydub{hint}")
    proxy = get_proxy(args.proxy)
    print()
    check_voices(voice, proxy)

    # ---- 3. Səsləndirmə ------------------------------------------------------
    print(f"\nSəs: {voice}, sürət {RATE}, ton {PITCH}")
    try:
        paths = asyncio.run(synthesize_all(fragments, voice, proxy, use_cache=not args.no_cache))
    except RuntimeError as e:
        die(str(e))

    # ---- 4. Seqmentlərin hazırlanması və hissələrin bərabərləşdirilməsi -------
    print("\nSeqmentlər hazırlanır (trim, 150 ms fade, səviyyə bərabərləşdirmə)...")
    prepared: dict[str, object] = {}
    for text, path in paths.items():
        seg = load_audio(path)
        if TRIM_SILENCE:
            seg = trim_edges(seg)
        prepared[text] = seg.fade_in(FADE_MS).fade_out(FADE_MS)

    para_lufs = []
    for sp in speeches:
        joined = sum((prepared[f] for f in sp.fragments[1:]), prepared[sp.fragments[0]])
        para_lufs.append(measure(joined)[0])
    valid = [x for x in para_lufs if x != float("-inf")]
    ref = statistics.median(valid) if valid else WORK_LUFS
    para_gain = []
    for lufs in para_lufs:
        rel = 0.0 if lufs == float("-inf") else max(-MAX_SEGMENT_GAIN_DB, min(MAX_SEGMENT_GAIN_DB, ref - lufs))
        para_gain.append(rel + (WORK_LUFS - ref))
    print(f"  Hissələrin səviyyəsi: {min(valid):.1f}…{max(valid):.1f} LUFS (median {ref:.1f}) → hamısı {WORK_LUFS:g} LUFS-ə")

    # ---- 5. Birləşdirmə -----------------------------------------------------
    use_music = bool(not args.no_music and args.music and args.music.exists())
    parts = [silence((MUSIC_INTRO_MS if use_music else LEAD_IN_MS) / 1000)]
    speech_ms = 0.0
    si = 0
    for it in items:
        if isinstance(it, Pause):
            parts.append(silence(it.seconds))
            continue
        gain = para_gain[si]
        si += 1
        for k, frag in enumerate(it.fragments):
            seg = prepared[frag].apply_gain(gain)
            speech_ms += len(seg)
            parts.append(seg)
            if k < len(it.fragments) - 1:
                parts.append(silence(ELLIPSIS_PAUSE_MS / 1000))
    if use_music:
        parts.append(silence(MUSIC_OUTRO_MS / 1000))
    voice_track = parts[0]._spawn(b"".join(p.raw_data for p in parts))
    total_ms = len(voice_track)
    speech_lufs, _ = measure(voice_track)

    # ---- 6. Fon musiqisi (opsional) -----------------------------------------
    mix = voice_track
    music_used = False
    if use_music:
        print("\nFon musiqisi əlavə olunur...")
        bed = build_music_bed(args.music, total_ms, speech_lufs)
        if bed is not None:
            mix = voice_track.overlay(bed)
            music_used = True
    else:
        print(f"\nFon musiqisi: {'söndürülüb (--no-music)' if args.no_music else 'music.mp3 yoxdur (yaratmaq üçün: python make_music.py)'} — yalnız səs və sükut.")

    # ---- 7. Normalizasiya və MP3 ---------------------------------------------
    print(f"\nNormalizasiya ({TARGET_LUFS:g} LUFS, limiter {LIMIT_DBFS:g} dBFS) və MP3 yazılır...")
    gain, voice_out_lufs = calibrate_gain(voice_track, speech_lufs)
    encode_mp3(mix, out_path, gain)
    out_lufs, out_peak = measure_file(out_path)

    info = probe(out_path)
    dur = float(info.get("duration", total_ms / 1000))
    print("\n" + "=" * 60)
    print(f"HAZIRDIR: {out_path.name}")
    print(f"  Ümumi uzunluq:     {fmt_mmss(dur)} (dəq:san)")
    print(f"  Fasilə işarələri:  {len(pauses)} tapıldı (cəmi {fmt_mmss(sum(p.seconds for p in pauses))} sükut)")
    print(f"  Nitq:              {fmt_mmss(speech_ms / 1000)} | '...' dayanmaları: {n_ellipsis}")
    print(f"  Səs səviyyəsi:     nitq {voice_out_lufs:.1f} LUFS | bütün fayl {out_lufs:.1f} LUFS, "
          f"true peak {out_peak:.1f} dBFS")
    print(f"  Format:            {int(info.get('bit_rate', 0)) // 1000} kbps, "
          f"{'stereo' if info.get('channels') == '2' else info.get('channels')}, {info.get('sample_rate')} Hz")
    print(f"  Fon musiqisi:      {'var' if music_used else 'yoxdur'}")
    print(f"  Xəbərdarlıq:       {len(warnings)}")
    print("=" * 60)


if __name__ == "__main__":
    main()
