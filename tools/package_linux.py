"""Build a Linux x86-64 release from Lake's executable. Run with lake run app."""
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

from package_common import check_player, copy_notices


def check_linkage(player):
    with player.open("rb") as binary:
        header = binary.read(20)
    # ELF64, little endian, EM_X86_64. Check the binary even on an emulated host.
    if header[:6] != b"\x7fELF\x02\x01" or int.from_bytes(header[18:20], "little") != 62:
        raise RuntimeError("Expected a Linux x86-64 executable")
    libraries = subprocess.check_output(
        ["ldd", player], text=True, env={"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    )
    if "not found" in libraries or "liblean" in libraries or "libSDL2" not in libraries:
        raise RuntimeError(f"Unexpected dependencies for the standalone player\n{libraries}")


def package(player, version):
    name = f"second-reality-{version}-linux-x86_64"
    destination = player.parent.parent / f"{name}.tar.gz"
    with tempfile.TemporaryDirectory(dir=destination.parent) as staging:
        folder = Path(staging) / name
        folder.mkdir()
        binary = folder / "second"
        shutil.copy(player, binary)
        check_linkage(binary)
        subprocess.run(["strip", "--strip-unneeded", binary], check=True)
        notices = folder / "notices"
        notices.mkdir()
        copy_notices(notices)
        (folder / "README.txt").write_text(
            "Second Reality in Lean for Linux x86-64\n\n"
            "Install the SDL2 runtime (libsdl2-2.0-0 on Debian and Ubuntu).\n"
            "Run ./second for the full demo or ./second --short for the five-scene cut.\n"
            "Space pauses, F toggles fullscreen and Esc exits. See ./second --help.\n"
        )
        with tempfile.TemporaryDirectory() as isolated:
            copy = shutil.copytree(folder, Path(isolated) / name)
            check_player(copy / "second", copy.parent)

        archive = Path(staging) / destination.name
        with tarfile.open(archive, "w:gz") as tar:
            tar.add(folder, arcname=name)
        archive.replace(destination)
    print(f"Verified {destination}")


if __name__ == "__main__":
    package(Path(sys.argv[1]).resolve(), sys.argv[2])
