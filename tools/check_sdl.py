"""Check the SDL playback path without opening a window or a sound device."""
import os
import subprocess
import tempfile
import time
import wave
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PLAYER = ROOT / ".lake/build/bin/second"


def play(directory, *args, delay=16):
    raw = Path(directory) / "device.raw"
    # Give the file writer scheduling slack. Only the muted test measures
    # wall time. The disk checks compare the samples supplied to SDL.
    env = dict(os.environ, SDL_VIDEODRIVER="dummy", SDL_AUDIODRIVER="disk",
               SDL_DISKAUDIOFILE=str(raw), SDL_DISKAUDIODELAY=str(delay))
    # SDL logs a warning at critical priority whenever the disk driver opens.
    result = subprocess.run([PLAYER, *args], cwd=directory, env=env, stderr=subprocess.PIPE,
                            text=True, timeout=30)
    return result, raw


def check(*args):
    with tempfile.TemporaryDirectory() as tmp:
        wav = Path(tmp) / "expected.wav"
        subprocess.run([PLAYER, *args, "--wav", wav], cwd=tmp, check=True, timeout=30)
        result, raw = play(tmp, *args)
        if result.returncode:
            raise RuntimeError(f"SDL failed for {' '.join(args)}\n{result.stderr}")
        with wave.open(str(wav), "rb") as sound:
            if (sound.getframerate(), sound.getnchannels(), sound.getsampwidth()) != (48000, 2, 2):
                raise ValueError("Expected 48 kHz stereo S16LE")
            expected = sound.readframes(sound.getnframes())
        actual = raw.read_bytes()

    # SDL may write silence before the device starts or after it drains.
    # Keep every sample inside the interval, including intentional rests.
    start = actual.find(expected)
    if not any(expected) or start < 0 or start % 4 or len(actual) % 4:
        raise ValueError(f"Missing or misaligned stereo samples for {' '.join(args)} "
                         f"({len(expected)} expected bytes, {len(actual)} captured bytes)")
    if any(actual[:start]) or any(actual[start+len(expected):]):
        raise ValueError(f"Unexpected audio outside {' '.join(args)}")


def check_clocks():
    with tempfile.TemporaryDirectory() as tmp:
        start = time.monotonic()
        muted, raw = play(tmp, "--mute", "--part", "techno", "--ticks", "71")
        if muted.returncode or raw.exists() or time.monotonic() - start < 1:
            raise RuntimeError(f"Muted playback must use the silent clock\n{muted.stderr}")

        # A device that consumes nothing for over a second must not hang
        # the player. Delay the disk driver's next callback past that limit.
        stalled, _ = play(tmp, "--part", "sinfld", "--ticks", "16", delay=1500)
        if stalled.returncode == 0 or "Audio device stopped consuming samples" not in stalled.stderr:
            raise RuntimeError(f"Expected a stalled audio device error\n{stalled.stderr}")


def main():
    subprocess.run(["lake", "build", "second"], cwd=ROOT, check=True)
    # Finish before, at and after reaching the three-refresh reserve.
    check("--part", "techno", "--ticks", "1")
    check("--part", "sinfld", "--ticks", "2")
    check("--part", "pam", "--ticks", "3")
    # Half a second includes the rests and the first notes at both restarts.
    for mode in ([], ["--short"]):
        chapters = subprocess.check_output([PLAYER, *mode, "--list"], text=True)
        for line in chapters.splitlines():
            name, _, _ = line.partition("\t")
            check(*mode, "--part", name, "--ticks", "35")
    check("--part", "ddstars", "--ticks", "11")
    check_clocks()
    print("SDL output matched all WAV exports. Silent clock and stalled device checks passed.")


if __name__ == "__main__":
    main()
