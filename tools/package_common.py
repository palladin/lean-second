"""Shared notices and smoke tests for the standalone player."""
import shutil
import subprocess
import wave
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def copy_notices(resources):
    shutil.copyfile(ROOT / "LICENSE", resources / "LICENSE")
    for notice in ("FutureCrew-UNLICENSE.txt", "SDL2.txt"):
        shutil.copyfile(ROOT / "notices" / notice, resources / notice)
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    for notice in ("LICENSE", "LICENSES"):
        shutil.copyfile(lean / notice, resources / f"Lean-{notice}.txt")


def check_player(player, cwd):
    # Run outside the checkout without Lake's toolchain and library paths.
    env = dict(PATH="/usr/bin:/bin", SDL_VIDEODRIVER="dummy", SDL_AUDIODRIVER="dummy")

    def run(*args, error=None):
        result = subprocess.run([player, *args], cwd=cwd, env=env, text=True,
                                capture_output=True, timeout=30)
        if error is None:
            if result.returncode:
                raise RuntimeError(result.stderr)
        elif result.returncode != 1 or not result.stderr.startswith(error):
            raise RuntimeError(f"Unexpected response to {args!r}\n{result.stderr}")
        return result.stdout

    if len(run("--list").splitlines()) != 19 or len(run("--short", "--list").splitlines()) != 5:
        raise RuntimeError("Unexpected chapter list")
    run("--part", "missing", error="unknown part")
    run("--ticks", "0", error="expected a positive tick count")
    run("--unknown", error="unknown or incomplete argument")
    run("--part", "techno", "--ticks", "3")
    run("--mute", "--fullscreen", "--part", "ddstars", "--ticks", "3")
    run("--part", "lnszoom", "--ticks", "128", "--snapshot", "frame.ppm", "--wav", "music.wav")
    header = b"P6\n320 200\n255\n"
    ppm = (cwd / "frame.ppm").read_bytes()
    if not ppm.startswith(header) or len(ppm) != len(header) + 320*200*3 or not any(ppm[len(header):]):
        raise RuntimeError("Invalid portrait snapshot")
    with wave.open(str(cwd / "music.wav"), "rb") as wav:
        if wav.getparams()[:4] != (2, 2, 48000, 87664) or not any(wav.readframes(wav.getnframes())):
            raise RuntimeError("Invalid stereo WAV export")
