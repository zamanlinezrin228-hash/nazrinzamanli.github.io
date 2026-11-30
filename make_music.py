#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
make_music.py — meditasiya üçün sakit fon musiqisi yaradır (music.mp3).

Musiqi tamamilə proqramla sintez olunur: yumşaq ambient akkordlar, uzaqdan
gələn su dalğası səsi və arabir zəif zəng tonu. Heç bir hazır musiqidən
istifadə olunmur, ona görə müəllif hüququ problemi yoxdur. Fayl tikişsiz
loop üçün qurulub: sonu başlanğıcına kəsiksiz keçir.

İstifadə:
    python make_music.py            # music.mp3 yaradır
    python build_meditation.py      # music.mp3-ü avtomatik fon kimi əlavə edir

Öz musiqinizi istəsəniz, music.mp3-ü öz faylınızla əvəz edin.
Tələblər: pip install numpy ; ffmpeg
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import numpy as np

# =============================================================================
# AYARLAR
# =============================================================================
BASE_DIR = Path(__file__).resolve().parent
OUTPUT = BASE_DIR / "music.mp3"

SR = 44100
SEED = 7                 # başqa variant üçün dəyişin
CHORD_SEC = 24.0         # hər akkordun uzunluğu
FADE_SEC = 12.0          # akkordlar arası yumşaq keçid
WATER_DB = -13.0         # su dalğaları akkordlardan nə qədər aşağı (0 = söndür: None)
BELL_DB = -15.0          # zəng tonları (None = söndür)
BELL_EVERY = (14, 24)    # zənglər arası saniyə (min, maks)
REVERB_SEC = 4.0
REVERB_WET = 0.4
BITRATE = "192k"
TRANSPOSE = 12            # akkordları bu qədər yarımton yuxarı (12 = bir oktava; telefonda eşidilsin deyə)

# Akkordlar (MIDI nömrələri) — Re major ətrafında sakit, həll olunmamış keçidlər
CHORDS = [
    [38, 45, 54, 57, 64],   # Dadd9    D2 A2 F#3 A3 E4
    [35, 47, 54, 57, 62],   # Bm7      B1 B2 F#3 A3 D4
    [43, 50, 54, 59, 66],   # Gmaj7    G2 D3 F#3 B3 F#4
    [45, 52, 57, 61, 64],   # A        A2 E3 A3 C#4 E4
    [38, 50, 54, 57, 61],   # Dmaj7    D2 D3 F#3 A3 C#4
    [40, 47, 55, 59, 62],   # Em7      E2 B2 G3 B3 D4
    [43, 50, 55, 59, 64],   # G6/9     G2 D3 G3 B3 E4
    [45, 52, 55, 57, 62],   # A7sus4   A2 E3 G3 A3 D4
]
BELL_NOTES = [74, 76, 78, 81, 83, 86]  # Re pentatonik: D5 E5 F#5 A5 B5 D6


def midi_hz(m: float) -> float:
    return 440.0 * 2 ** ((m - 69) / 12)


def rms(x: np.ndarray) -> float:
    return float(np.sqrt(np.mean(x ** 2)))


def add_circular(buf: np.ndarray, sig: np.ndarray, start: int) -> None:
    """Siqnalı dairəvi zaman oxuna əlavə edir (sonu başa keçir) — tikişsiz loop üçün."""
    n = buf.shape[1]
    idx = (start + np.arange(sig.shape[1])) % n
    buf[:, idx] += sig


def shaped_noise(rng, n: int, lo: float, hi: float, slope: float) -> np.ndarray:
    """Dövri (tikişsiz) rəngli küy: lo..hi Hz zolağında, 1/f^slope spektri ilə."""
    f = np.fft.rfftfreq(n, 1 / SR)
    f[0] = 1.0
    mag = f ** -slope / (1 + (lo / f) ** 4) / (1 + (f / hi) ** 4)
    mag[0] = 0.0
    x = np.fft.irfft(mag * np.exp(1j * rng.uniform(0, 2 * np.pi, f.size)), n=n)
    return x / (x.std() + 1e-12)


def make_pad(rng, n: int) -> np.ndarray:
    out = np.zeros((2, n))
    win = int((CHORD_SEC + FADE_SEC) * SR)
    fade = int(FADE_SEC * SR)
    env = np.ones(win)
    ramp = 0.5 - 0.5 * np.cos(np.linspace(0, np.pi, fade))
    env[:fade], env[-fade:] = ramp, ramp[::-1]       # qonşu akkordların cəmi = 1
    t = np.arange(win) / SR
    for k, chord in enumerate(CHORDS):
        sig = np.zeros((2, win))
        for j, m in enumerate(chord):
            amp = 1.0 / (1 + 0.35 * j)                 # aşağı səslər bir az güclü
            layers = [(m + TRANSPOSE, amp)]
            if j == 0 and TRANSPOSE:
                layers.append((m, 0.5 * amp))            # bas notu öz oktavasında da (qulaqlıqda isti səs)
            for (note, a), (cents, pan) in ((l, v) for l in layers for v in ((-5, 0.2), (0, 0.5), (5, 0.8))):
                f = midi_hz(note) * 2 ** (cents / 1200)
                ph = rng.uniform(0, 2 * np.pi)
                w = 2 * np.pi * f * t + ph
                tone = np.sin(w) + 0.22 * np.sin(2 * w) + 0.06 * np.sin(3 * w)
                breath = 1 + 0.2 * np.sin(2 * np.pi * t / rng.uniform(9, 15) + rng.uniform(0, 2 * np.pi))
                v = a * tone * breath
                sig[0] += v * np.cos(pan * np.pi / 2)
                sig[1] += v * np.sin(pan * np.pi / 2)
        add_circular(out, sig * env, int((k * CHORD_SEC - FADE_SEC / 2) * SR))
    return out


def make_water(rng, n: int) -> np.ndarray:
    T = n / SR
    t = np.arange(n) / SR
    wave_period = T / round(T / 9.6)                   # ~9.6 san, loop-a tam bölünür
    w = (0.5 - 0.5 * np.cos(2 * np.pi * t / wave_period)) ** 1.5
    swell = 0.75 + 0.25 * np.sin(2 * np.pi * t / (T / 3))
    body_env = (0.3 + 0.7 * w) * swell
    foam_env = w ** 3 * swell
    out = np.zeros((2, n))
    for c in range(2):
        body = shaped_noise(rng, n, 150, 1200, 0.5)
        foam = shaped_noise(rng, n, 900, 3500, 0.3)
        # sağ/sol kanalda dalğa bir az fərqli zamanda gəlsin
        shift = int(0.35 * SR) * c
        out[c] = np.roll(body * body_env, shift) + 0.18 * np.roll(foam * foam_env, shift)
    return out


def make_bells(rng, n: int) -> np.ndarray:
    out = np.zeros((2, n))
    dur = int(7 * SR)
    t = np.arange(dur) / SR
    env = (1 - np.exp(-t / 0.03)) * np.exp(-t / 1.8)
    pos = rng.uniform(0, 5) * SR
    while pos < n:
        f = midi_hz(rng.choice(BELL_NOTES))
        pan = rng.uniform(0.25, 0.75)
        sig = np.zeros((2, dur))
        for c, det in ((0, 0.9993), (1, 1.0007)):        # yüngül parıltı üçün kanal fərqi
            ff = f * det
            tone = (np.sin(2 * np.pi * ff * t) + 0.25 * np.sin(2 * np.pi * 2.0 * ff * t)
                    + 0.08 * np.sin(2 * np.pi * 3.01 * ff * t) * np.exp(-t / 0.6))
            g = np.cos(pan * np.pi / 2) if c == 0 else np.sin(pan * np.pi / 2)
            sig[c] = tone * env * g * rng.uniform(0.6, 1.0)
        add_circular(out, sig, int(pos))
        pos += rng.uniform(*BELL_EVERY) * SR
    return out


def circular_reverb(rng, x: np.ndarray) -> np.ndarray:
    """Eksponensial sönən küy impulsu ilə dairəvi konvolyusiya (loop tikişsiz qalır)."""
    n = x.shape[1]
    L = int(REVERB_SEC * SR)
    t = np.arange(L) / SR
    out = np.empty_like(x)
    for c in range(2):
        ir = rng.standard_normal(L) * np.exp(-t * 6.9 / (REVERB_SEC * 0.85))
        ir[: int(0.02 * SR)] = 0                       # 20 ms pre-delay
        IR = np.fft.rfft(ir, n=n)
        f = np.fft.rfftfreq(n, 1 / SR)
        IR /= (1 + (f / 4000) ** 2)                    # qaranlıq, yumşaq quyruq
        wet = np.fft.irfft(np.fft.rfft(x[c]) * IR, n=n)
        wet *= rms(x[c]) / (rms(wet) + 1e-12)
        out[c] = (1 - REVERB_WET) * x[c] + REVERB_WET * wet
    return out


def tone_shape(x: np.ndarray) -> np.ndarray:
    """35 Hz-dən aşağını və 7 kHz-dən yuxarını yumşaq kəsir (dairəvi, FFT ilə)."""
    n = x.shape[1]
    f = np.fft.rfftfreq(n, 1 / SR)
    f[0] = 1e-3
    h = 1 / (1 + (35 / f) ** 4) / (1 + (f / 7000) ** 4)
    return np.stack([np.fft.irfft(np.fft.rfft(x[c]) * h, n=n) for c in range(2)])


def main() -> None:
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    rng = np.random.default_rng(SEED)
    T = CHORD_SEC * len(CHORDS)
    n = int(T * SR)
    print(f"Fon musiqisi sintez olunur: {len(CHORDS)} akkord × {CHORD_SEC:g} san = {T:g} san loop")

    mix = make_pad(rng, n)
    pad_rms = rms(mix)
    if WATER_DB is not None:
        water = make_water(rng, n)
        mix += water * (pad_rms * 10 ** (WATER_DB / 20) / rms(water))
    if BELL_DB is not None:
        bells = make_bells(rng, n)
        mix += bells * (pad_rms * 10 ** (BELL_DB / 20) / rms(bells))

    mix = tone_shape(circular_reverb(rng, mix))
    mix *= 10 ** (-3 / 20) / np.abs(mix).max()         # pik -3 dBFS (səviyyəni build skripti tənzimləyir)

    data = mix.T.astype("<f4").tobytes()
    r = subprocess.run(
        ["ffmpeg", "-y", "-v", "error", "-f", "f32le", "-ar", str(SR), "-ac", "2", "-i", "-",
         "-c:a", "libmp3lame", "-b:a", BITRATE, str(OUTPUT)],
        input=data, capture_output=True,
    )
    if r.returncode != 0:
        sys.exit("MP3 yazılmadı: " + r.stderr.decode(errors="replace")[-400:])
    m, s = divmod(int(round(T)), 60)
    print(f"Hazırdır: {OUTPUT.name} ({m}:{s:02d}, {BITRATE})")


if __name__ == "__main__":
    main()
