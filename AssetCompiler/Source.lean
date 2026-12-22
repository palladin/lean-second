import Second.Embedded

open Second

namespace AssetCompiler.Source

-- Names keep binary literals out of diagnostics when a length proof fails.
private def srTitle := include_str "../.lake/build/sourceBytes/SRTITLE.UP"
private def pic     := include_str "../.lake/build/sourceBytes/PIC.UH"
private def points  := include_str "../.lake/build/sourceBytes/TUNNEL.DAT"
private def sinit   := include_str "../.lake/build/sourceBytes/SINIT.DAT"
private def lensPic := include_str "../.lake/build/sourceBytes/LENSPIC.BBK"
private def lensExp := include_str "../.lake/build/sourceBytes/LENS.EXP"
private def music1  := include_str "../.lake/build/sourceBytes/MUSIC1.S3M"

def title  := Embedded.bytes 44575 srTitle
def logo   := Embedded.bytes 45884 pic
def tunnel := Embedded.bytes (138 * 64 * 4) points
def path   := Embedded.bytes (2 * (4097 + 2049)) sinit
def image  := Embedded.bytes 26594 lensPic
def track  := Embedded.bytes (4 + 2*1430 + 8*2000) lensExp
def music  := Embedded.bytes 600860 music1

private def fc := include_str "../.lake/build/sourceBytes/FC.UH"
private def picEga := include_str "../.lake/build/sourceBytes/PIC.EGA"
private def circle2 := include_str "../.lake/build/sourceBytes/CIRCLE2.EGA"
private def trollUp := include_str "../.lake/build/sourceBytes/TROLL.UP"
private def iceKngdm := include_str "../.lake/build/sourceBytes/ICEKNGDM.UP"

def platform := Embedded.bytes (16 + 768 + 320*200) fc
def rings := Embedded.bytes (3*40*200) picEga
def mask := Embedded.bytes (40*200) circle2
def troll := Embedded.bytes 70718 trollUp
def ice := Embedded.bytes 58566 iceKngdm

private def music0 := include_str "../.lake/build/sourceBytes/MUSIC0.S3M"
private def sky := include_str "../.lake/build/sourceBytes/HOI.U"
private def script := include_str "../.lake/build/sourceBytes/FONA.UH"
private def explosion := include_str "../.lake/build/sourceBytes/OUT.ANI"
private def colors := include_str "../.lake/build/sourceBytes/PAL.PAL"
private def background := include_str "../.lake/build/sourceBytes/U2ABG.UH"
private def hull := include_str "../.lake/build/sourceBytes/U2A.001"
private def wing := include_str "../.lake/build/sourceBytes/U2A.002"
private def detail := include_str "../.lake/build/sourceBytes/U2A.003"
private def master := include_str "../.lake/build/sourceBytes/U2A.00M"
private def list := include_str "../.lake/build/sourceBytes/U2A.0AA"
private def motion := include_str "../.lake/build/sourceBytes/U2A.0AB"

def prelude := Embedded.bytes 391312 music0
def horizon := Embedded.bytes (784 + 640*200) sky
def font := Embedded.bytes (784 + 1500*30) script
def packets := Embedded.bytes 324625 explosion
def fire := Embedded.bytes 768 colors
def landing := Embedded.bytes (784 + 320*200) background
def model1 := Embedded.bytes 8928 hull
def model2 := Embedded.bytes 7684 wing
def model3 := Embedded.bytes 2032 detail
def objects := Embedded.bytes 796 master
def scenes := Embedded.bytes 8 list
def flight := Embedded.bytes 16081 motion

end AssetCompiler.Source
