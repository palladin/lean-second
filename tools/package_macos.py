"""Assemble the local application from Lake's executable. Run with lake run app."""
import plistlib
import shutil
import subprocess
import sys
import tempfile
import wave
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
NAME = "Second Reality"


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def check_linkage(player):
    # This bundle ships no dylibs. Reject links back to a build machine,
    # including a dynamic SDL fallback that works in the developer's shell.
    libraries = output("otool", "-L", player).splitlines()[1:]
    for line in libraries:
        if not line.lstrip().startswith(("/System/Library/", "/usr/lib/")):
            raise RuntimeError(f"Non-system dependency {line.strip()}. Build with static SDL2.")
    info = output("xcrun", "vtool", "-show-build", player)
    fields = dict(line.split() for line in info.splitlines() if len(line.split()) == 2)
    if fields.get("platform") != "MACOS" or fields["minos"] == "99.0":
        raise RuntimeError(f"Invalid macOS deployment target\n{info}")
    return fields["minos"]


def assemble(app, player, version):
    contents = app / "Contents"
    resources = contents / "Resources"
    resources.mkdir(parents=True)
    binary = contents / "MacOS" / "second"
    binary.parent.mkdir()
    shutil.copy(player, binary)
    info = {
        "CFBundleDisplayName": NAME,
        "CFBundleExecutable": binary.name,
        "CFBundleIdentifier": "local.lean.secondreality",
        "CFBundleInfoDictionaryVersion": "6.0",
        "CFBundleName": NAME,
        "CFBundlePackageType": "APPL",
        "CFBundleShortVersionString": version,
        "CFBundleVersion": "1",
        "LSMinimumSystemVersion": check_linkage(binary),
        "NSHighResolutionCapable": True,
        "NSHumanReadableCopyright": "Original demo, artwork and music by Future Crew (1993).",
        "NSPrincipalClass": "NSApplication",
    }
    (contents / "Info.plist").write_bytes(plistlib.dumps(info))
    for notice in ("FutureCrew-UNLICENSE.txt", "SDL2.txt"):
        shutil.copyfile(ROOT / "notices" / notice, resources / notice)
    lean = Path(output("lean", "--print-prefix"))
    for notice in ("LICENSE", "LICENSES"):
        shutil.copyfile(lean / notice, resources / f"Lean-{notice}.txt")
    subprocess.run(["codesign", "--force", "--sign", "-", "--timestamp=none", app], check=True)


def check(app):
    subprocess.run(["codesign", "--verify", "--strict", app], check=True)
    player = app / "Contents/MacOS/second"
    # Run outside the checkout without Lake's toolchain and library paths.
    env = dict(PATH="/usr/bin:/bin", SDL_VIDEODRIVER="dummy", SDL_AUDIODRIVER="dummy")

    def run(*args, error=None):
        result = subprocess.run([player, *args], cwd=app.parent, env=env, text=True,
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
    ppm = (app.parent / "frame.ppm").read_bytes()
    if not ppm.startswith(header) or len(ppm) != len(header) + 320*200*3 or not any(ppm[len(header):]):
        raise RuntimeError("Invalid portrait snapshot")
    with wave.open(str(app.parent / "music.wav"), "rb") as wav:
        if wav.getparams()[:4] != (2, 2, 48000, 87664) or not any(wav.readframes(wav.getnframes())):
            raise RuntimeError("Invalid stereo WAV export")


def package(player, version):
    destination = player.parent.parent / f"{NAME}.app"
    with tempfile.TemporaryDirectory(dir=destination.parent) as staging:
        bundle = Path(staging) / destination.name
        assemble(bundle, player, version)
        with tempfile.TemporaryDirectory() as isolated:
            check(shutil.copytree(bundle, Path(isolated) / bundle.name))

        # Preserve the last working app until the replacement passes every check.
        previous = Path(staging) / "previous.app"
        if destination.exists():
            destination.rename(previous)
        try:
            bundle.rename(destination)
        except OSError:
            if previous.exists():
                previous.rename(destination)
            raise
    print(f"Verified {destination} ({version})")


if __name__ == "__main__":
    package(Path(sys.argv[1]).resolve(), sys.argv[2])
