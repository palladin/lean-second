import ShowAssets
import Second.Show

namespace Second

/-- All source formats have been resolved before the player is compiled. -/
def demo : Show where
  opening := Embedded.title
  tunnel := Tunnel.scene Embedded.path Embedded.tunnel
  zoom := Zoom.scene Embedded.portrait
  closing := Embedded.logo
  song := Embedded.song
  covered := by decide +kernel

end Second
