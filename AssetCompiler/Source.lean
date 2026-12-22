import Second.Embedded

open Second

namespace AssetCompiler.Source

-- Names keep binary literals out of diagnostics when a length proof fails.
private def srTitle := include_str "../.lake/build/sourceBytes/SRTITLE.UP"
private def pic     := include_str "../.lake/build/sourceBytes/PIC.UH"
private def points  := include_str "../.lake/build/sourceBytes/TUNNEL.DAT"
private def sinit   := include_str "../.lake/build/sourceBytes/SINIT.DAT"
private def lensExb := include_str "../.lake/build/sourceBytes/LENS.EXB"
private def lensExp := include_str "../.lake/build/sourceBytes/LENS.EXP"
private def music1  := include_str "../.lake/build/sourceBytes/MUSIC1.S3M"

def title  := Embedded.bytes 44575 srTitle
def logo   := Embedded.bytes 45884 pic
def tunnel := Embedded.bytes (138 * 64 * 4) points
def path   := Embedded.bytes (2 * (4097 + 2049)) sinit
def image  := Embedded.bytes (16 + 768 + 320*200) lensExb
def track  := Embedded.bytes (4 + 2*1430 + 8*2000) lensExp
def music  := Embedded.bytes 600860 music1

end AssetCompiler.Source
