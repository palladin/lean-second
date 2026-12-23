import Lake
open System Lake DSL

package second where
  version := v!"0.1.0"
  license := "MIT"

lean_lib Second

-- include_str reads UTF-8. Preserve each input byte as one Unicode scalar.
target sourceBytes pkg : Array FilePath := do
  let dir := pkg.buildDir / "sourceBytes"
  let names : Array FilePath := #[
    "SRTITLE.UP", "PIC.UH", "TUNNEL.DAT", "SINIT.DAT", "LENSPIC.BBK", "LENS.EXP", "MUSIC1.S3M",
    "FC.UH", "PIC.EGA", "CIRCLE2.EGA", "TROLL.UP", "ICEKNGDM.UP",
    "MUSIC0.S3M", "HOI.U", "FONA.UH", "OUT.ANI", "PAL.PAL", "U2ABG.UH",
    "U2A.001", "U2A.002", "U2A.003", "U2A.00M", "U2A.0AA", "U2A.0AB",
    "HILLBACK.CLX", "O2.SCI", "POS1.DAT", "POS2.DAT", "POS3.DAT",
    "BKG.CLX", "MIEKKA.SCI", "WAT1.DAT", "WAT2.DAT", "WAT3.DAT",
    "LENS.EX0", "LENS.EX1", "LENS.EX2", "LENS.EX3", "LENS.EX4",
    "PLZPART.srd", "W1DTA.BIN", "W2DTA.BIN", "CRED.srd", "ENDSCRL.srd",
    "ENDSCROL.TXT", "TEXTS.16", "U2E.00M", "U2E.0AA", "U2E.0AB"]
  let city : Array FilePath := (Array.range 42).map fun i =>
    FilePath.mk ("U2E." ++ ((toString (1001+i)).drop 1).toString)
  let jobs ← (names ++ city).mapM fun name => do
    let input ← inputBinFile (pkg.dir / "assets" / name)
    buildFileAfterDep (dir / name) input fun file => do
      let data ← IO.FS.readBinFile file
      let packed := data.data.foldl (fun (s : String) b => s.push (Char.ofNat (32 + b.toNat))) ""
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / name) packed
  return Job.collectArray jobs

target textInputs pkg : Array FilePath := do
  let names : Array FilePath := #["LSINI4.INC", "LSINI16.INC", "PSINI.INC", "PTAU.INC", "SPLINE.INC"]
  let assets ← names.mapM fun name => inputTextFile (pkg.dir / "assets" / name)
  let timing ← (#["U2A.txt", "U2E.txt", "PLZPART.txt", "TUNNELI.txt", "MINVBALL.txt",
      "GLENZ.txt", "LNSZOOM.txt", "MNTSCRL.txt", "RAYSCRL.txt", "WATERDAC.txt"] : Array FilePath).mapM fun name =>
    inputTextFile (pkg.dir / "timing" / name)
  return Job.collectArray (assets ++ timing)

lean_lib AssetCompiler where
  globs := #[.submodules `AssetCompiler]
  needs := #[sourceBytes, textInputs]

lean_exe assetc where
  root := `CompileAssets

-- The compiler contains the certified inputs. Only the resulting pictures,
-- motion tables and score are linked into the player.
target compiledAssets pkg : FilePath := do
  let compiler ← assetc.fetch
  let dir := pkg.buildDir / "generated"
  let out := dir / "ShowAssets.lean"
  buildFileAfterDep out compiler fun exe => do
    IO.FS.createDirAll dir
    let contents ← IO.Process.run { cmd := exe.toString }
    -- Keep the module timestamp stable when a rebuilt compiler emits the same data.
    if ← out.pathExists then
      if (← IO.FS.readFile out) == contents then return
    IO.FS.writeFile out contents

lean_lib ShowAssets where
  srcDir := ".lake/build/generated"
  needs := #[compiledAssets]

private def sdlFlags (options : Array String) : IO (Array String) := do
  let flags ← IO.Process.run { cmd := "pkg-config", args := options.push "sdl2" }
  return (flags.trimAscii.toString.splitOn " ").filter (· != "") |>.toArray

-- Lake defaults to a deployment target of 99.0. Give the player the
-- actual SDK version and target the build host's major and minor version.
private def macOSPlatform : IO String := do
  let host ← IO.Process.run { cmd := "sw_vers", args := #["-productVersion"] }
  let version := String.intercalate "." ((host.trimAscii.toString.splitOn ".").take 2)
  let minimum := (← IO.getEnv "MACOSX_DEPLOYMENT_TARGET").getD version
  let sdk ← IO.Process.run { cmd := "xcrun", args := #["--show-sdk-version"] }
  return s!"-Wl,-platform_version,macos,{minimum},{sdk.trimAscii}"

private def sdlLibrary (name : String) : IO FilePath := do
  let dir ← IO.Process.run { cmd := "pkg-config", args := #["--variable=libdir", "sdl2"] }
  return FilePath.mk dir.trimAscii.toString / name

-- Lean's linker uses its own sysroot. Select SDL directly without putting
-- the host's compiler runtime ahead of the libraries bundled with Lean.
private def sdlLinkArgs : IO (Array String) := do
  if Platform.isLinux then
    let shared ← sdlLibrary "libSDL2.so"
    if ← shared.pathExists then return #[shared.toString]
  if Platform.isOSX then
    let platform ← macOSPlatform
    let archive ← sdlLibrary "libSDL2.a"
    let libs ← if ← archive.pathExists then do
        let flags ← sdlFlags #["--static", "--libs-only-l", "--libs-only-other"]
        pure <| flags.map fun arg => if arg == "-lSDL2" then archive.toString else arg
      else sdlFlags #["--libs"]
    -- Both static SDL2 and the shared compatibility library can request Cocoa.
    let sdk ← IO.Process.run { cmd := "xcrun", args := #["--show-sdk-path"] }
    let root := sdk.trimAscii.toString
    return libs ++ #["-F" ++ root ++ "/System/Library/Frameworks", "-L" ++ root ++ "/usr/lib", platform]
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

/-- Package the native player and test it outside the checkout. -/
script app do
  unless Platform.isOSX || Platform.isLinux do
    IO.eprintln "Packaging supports macOS and Linux x86-64."
    return 1
  let pkg ← getRootPackage
  let player ← runBuild second.fetch
  let packager := if Platform.isOSX then "package_macos.py" else "package_linux.py"
  env "python3" #["-B", (pkg.dir / "tools" / packager).toString,
    player.toString, toString pkg.version]

@[test_driver]
lean_exe tests where
  root := `Tests

-- Optional comparison sink. The player and tests never read a recording.
lean_exe frames where
  srcDir := "tools"
  root := `Frames
