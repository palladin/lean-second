import Lake
open System Lake DSL

package second where
  version := v!"0.1.0"

-- include_str accepts UTF-8. Encode each byte as one nonzero scalar,
-- including embedded NULs, and keep the encoder out of the player.
target packedAssets pkg : Array FilePath := do
  let names : Array FilePath := #[
    "SRTITLE.UP", "PIC.UH", "TUNNEL.DAT", "SINIT.DAT", "LENS.EXB", "LENS.EXP", "MUSIC1.S3M"]
  let dir := pkg.buildDir / "assets"
  let jobs ← names.mapM fun name => do
    let input ← inputBinFile (pkg.dir / "assets" / name)
    buildFileAfterDep (dir / name) input fun file => do
      let data ← IO.FS.readBinFile file
      let encoded := data.data.foldl (fun (s : String) b => s.push (Char.ofNat (b.toNat + 1))) ""
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / name) encoded
  return Job.collectArray jobs

lean_lib Second where
  needs := #[packedAssets]

private def sdlFlags (options : Array String) : IO (Array String) := do
  let flags ← IO.Process.run { cmd := "pkg-config", args := options.push "sdl2" }
  return (flags.trimAscii.toString.splitOn " ").filter (· != "") |>.toArray

-- Use SDL's archive when available on macOS. Avoid putting Homebrew's
-- library directory ahead of the archives shipped with the Lean toolchain.
private def sdlLinkArgs : IO (Array String) := do
  if Platform.isOSX then
    let dir ← IO.Process.run { cmd := "pkg-config", args := #["--variable=libdir", "sdl2"] }
    let archive := FilePath.mk dir.trimAscii.toString / "libSDL2.a"
    if ← archive.pathExists then
      let sdk ← IO.Process.run { cmd := "xcrun", args := #["--show-sdk-path"] }
      let root := sdk.trimAscii.toString
      let flags ← sdlFlags #["--static", "--libs-only-l", "--libs-only-other"]
      let libs := flags.map fun arg => if arg == "-lSDL2" then archive.toString else arg
      return libs ++ #["-F" ++ root ++ "/System/Library/Frameworks", "-L" ++ root ++ "/usr/lib"]
  sdlFlags #["--libs"]

input_file sdlSource where
  path := "native" / "sdl.c"

target sdlObject pkg : FilePath := do
  let src ← sdlSource.fetch
  let flags := #["-I", (← getLeanIncludeDir).toString] ++ (← sdlFlags #["--cflags"])
  buildO (pkg.buildDir / "native" / "sdl.o") src flags #["-std=c11", "-O2"] "cc"

@[default_target]
lean_exe second where
  root := `Main
  moreLinkObjs := #[sdlObject]
  moreLinkArgs := run_io sdlLinkArgs

@[test_driver]
lean_exe tests where
  root := `Tests
