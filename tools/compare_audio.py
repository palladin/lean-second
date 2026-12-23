"""Compare the full Lean WAV with SRAV audio and video on one absolute clock."""
import argparse
import json
import subprocess
import sys
import tempfile
import wave
import zipfile
from pathlib import Path

import numpy as np

from compare import HEADER, ORIGIN_US, START, read_chunk, recording


RATE, OUTPUT, MILLIHZ = 44100, 48000, 70086
TICKS = 69005
ORIGIN = (ORIGIN_US * RATE + 500000) // 1000000
LANDMARKS = {
    0: "opening", 5539: "landing", 7652: "MUSIC1", 10722: "tunnel",
    15789: "CRT collapse", 21438: "Plasma", 26156: "particles",
    30802: "terrain", 33657: "MUSIC0 order 18", 37559: "end logo",
    45955: "scroll", 59102: "jump command", 59111: "order 33",
    68928: "fade", 68987: "silence", 69004: "last scan",
}


def output_at(tick):
    return tick * OUTPUT * 1000 // MILLIHZ


def at(tick):
    """First capture-rate sample on or after the Lean block boundary."""
    return (output_at(tick) * RATE + OUTPUT - 1) // OUTPUT


def capture(archive):
    entries = json.loads(archive.read("reference/manifest.json"))["chunks"]
    result = np.empty((at(TICKS), 2), dtype="<i2")
    cursor = 0
    for entry in entries:
        if entry["firstSample"] != cursor:
            raise ValueError(f"PCM discontinuity at pair {cursor}")
        count = entry["samples"]
        end = cursor + count
        lo, hi = max(ORIGIN, cursor), min(ORIGIN + len(result), end)
        if lo < hi:
            data = read_chunk(archive, entry)
            samples = np.frombuffer(data, "<i2", count * 2, HEADER.size).reshape(count, 2)
            result[lo-ORIGIN:hi-ORIGIN] = samples[lo-cursor:hi-cursor]
        cursor = end
    if cursor < ORIGIN + len(result):
        raise ValueError("Recording ends before the show")
    return result


def resample(path):
    """Read the real player's output. Use absolute 160/147 positions so
    linear interpolation never restarts at a chapter or second boundary."""
    result = np.empty((at(TICKS), 2), dtype="<i2")
    with wave.open(str(path), "rb") as wav:
        if (wav.getframerate(), wav.getnchannels(), wav.getsampwidth(), wav.getnframes()) != (
                OUTPUT, 2, 2, output_at(TICKS)):
            raise ValueError("Expected a complete 48 kHz stereo 16-bit render of the full show")
        for start in range(0, len(result), RATE):
            stop = min(start + RATE, len(result))
            index, frac = np.divmod(np.arange(start, stop) * 160, 147)
            wav.setpos(int(index[0]))
            raw = wav.readframes(int(index[-1] - index[0] + 2))
            pcm = np.frombuffer(raw, "<i2").reshape(-1, 2).astype(np.int32)
            index -= index[0]
            left = pcm[index]
            delta = pcm[np.minimum(index+1, len(pcm)-1)] - left
            result[start:stop] = left + (delta * frac[:, None] + 73) // 147
    return result


def describe(name, reference, player):
    # Accumulate in short windows without keeping full-length float arrays.
    totals = np.zeros((6, 2))
    for start in range(0, len(reference), RATE):
        a = reference[start:start+RATE].astype(float)
        b = player[start:start+RATE].astype(float)
        for row, values in zip(totals, (a, b, a*a, b*b, a*b, (a-b)**2)):
            row += values.sum(axis=0)
    a, b, aa, bb, ab, error = totals / len(reference)
    corr = (ab-a*b) / np.sqrt((aa-a*a)*(bb-b*b))
    balance = 10 * np.log10(bb/aa)
    print(f"{name:16} {corr[0]:.6f} {corr[1]:.6f}  {np.sqrt(error[0]):7.1f} {np.sqrt(error[1]):7.1f}"
          f"  {balance[0]:+6.3f} {balance[1]:+6.3f}")


def lag(reference, player, tick):
    """Best local stereo correlation within 20 ms. Never apply the offset."""
    pad = RATE // 50
    start = min(max(pad, at(tick)), len(player)-RATE-pad)
    a = reference[start-pad:start+RATE+pad].astype(float)
    b = player[start:start+RATE].astype(float)
    # Zero padding by the search width is sufficient for the valid shifts.
    n = 1 << (len(a)-1).bit_length()
    product = np.fft.rfft(a, n, axis=0) * np.fft.rfft(b, n, axis=0).conj()
    dot = np.fft.irfft(product.sum(axis=1), n)[:2*pad+1]
    energy = np.r_[0, (a*a).sum(axis=1).cumsum()]
    denom = np.sqrt((energy[RATE:] - energy[:-RATE]) * (b*b).sum())
    if not denom[pad]:
        return "silent"
    offset = np.argmax(dot / np.maximum(1, denom)) - pad
    return f"{offset * 1000 / RATE:+.3f}"


def quiet(reference, player, tick, restart):
    lo, hi = at(tick), at(tick+4) if restart else at(TICKS)
    for label, pcm in (("capture", reference), ("player", player)):
        if pcm[lo:hi].any():
            raise ValueError(f"{label} is audible in expected silent blocks starting at {tick}")
        before = pcm[max(0, lo-2*RATE):lo].any(axis=1)
        if not before.any():
            raise ValueError(f"No signal before silence at {tick}")
        begin = lo - np.argmax(before[::-1])
        end = len(pcm)
        if restart:
            after = pcm[hi:hi+RATE].any(axis=1)
            if not after.any():
                raise ValueError(f"No signal after restart at {tick}")
            end = hi + np.argmax(after)
        print(f"{label:8} quiet at {tick}   [{begin}, {end}) pairs   "
              f"[{begin*MILLIHZ/(1000*RATE):.3f}, {end*MILLIHZ/(1000*RATE):.3f}) ticks")


def excerpts(reference, player, directory):
    errors = []
    for start in range(0, len(player)-RATE+1, RATE):
        d = reference[start:start+RATE].astype(float) - player[start:start+RATE]
        errors.append((np.mean(d*d), start))
    chosen = []
    for error, start in sorted(errors, reverse=True):
        if any(abs(start-other) < 3*RATE for other in chosen):
            continue
        chosen.append(start)
        tick = start * MILLIHZ // (RATE * 1000)
        print(f"High error at tick {tick}, second {start//RATE}, RMS {np.sqrt(error):.1f}")
        if directory:
            directory.mkdir(parents=True, exist_ok=True)
            for label, pcm in (("capture", reference), ("player", player)):
                with wave.open(str(directory / f"{tick}-{label}.wav"), "wb") as out:
                    out.setparams((2, 2, RATE, 0, "NONE", "NONE"))
                    out.writeframes(pcm[start:start+RATE].tobytes())
        if len(chosen) == 3:
            break


def compare(archive, wav, directory):
    reference, player = capture(archive), resample(wav)
    print(f"Origin at SRAV frame {START}, PCM pair {ORIGIN}. Comparing {len(player):,} pairs at {RATE} Hz.")
    print("Segment          Pearson L / R      RMS error L / R   level Δ dB L / R")
    for name, first, stop in (("Opening", 0, 7648), ("MUSIC1", 7652, 33653),
                              ("Reprise", 33657, TICKS), ("Full show", 0, TICKS)):
        span = slice(at(first), at(stop))
        describe(name, reference[span], player[span])
    for name, pcm in (("capture", reference), ("player", player)):
        print(f"{name:8} range {pcm.min()} to {pcm.max()}, "
              f"rail hits at -32768 / 32512   {(pcm == -32768).sum()} / {(pcm == 32512).sum()}")
    print("Tick   Landmark           capture minus nominal (ms)   audio lag (ms)")
    for tick, label in LANDMARKS.items():
        _, frame = next(recording(archive, tick, tick+1))
        if tick == 0 and frame.us != ORIGIN_US:
            raise ValueError("Unexpected origin timestamp")
        delta = (frame.us-ORIGIN_US)/1000 - tick*1e6/MILLIHZ
        offset = lag(reference, player, tick) if tick < 68987 else "silent"
        print(f"{tick:5}  {label:18} {delta:+9.3f}                     {offset:>8}")
    quiet(reference, player, 7648, True)
    quiet(reference, player, 33653, True)
    quiet(reference, player, 68987, False)
    excerpts(reference, player, directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--wav", type=Path, help="reuse a full-show WAV exported by the player")
    parser.add_argument("--excerpts", type=Path, help="write the three highest-error pairs of short WAVs")
    args = parser.parse_args()
    with zipfile.ZipFile(args.archive) as archive, tempfile.TemporaryDirectory() as tmp:
        path = args.wav
        if path is None:
            subprocess.run(["lake", "build", "second"], stdout=sys.stderr, check=True)
            path = Path(tmp) / "show.wav"
            subprocess.run([".lake/build/bin/second", "--wav", str(path)], check=True)
        compare(archive, path, args.excerpts)


if __name__ == "__main__":
    main()
