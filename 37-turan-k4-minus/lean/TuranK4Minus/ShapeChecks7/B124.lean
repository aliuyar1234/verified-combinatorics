import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B124
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11904 : run (FastGram.check) 11904 4 = true := by decide +kernel
private theorem five11908 : run (FastGram.check) 11908 4 = true := by decide +kernel
private theorem five11912 : run (FastGram.check) 11912 4 = true := by decide +kernel
private theorem five11916 : run (FastGram.check) 11916 4 = true := by decide +kernel
private theorem five11920 : run (FastGram.check) 11920 4 = true := by decide +kernel
private theorem five11924 : run (FastGram.check) 11924 4 = true := by decide +kernel
private theorem five11928 : run (FastGram.check) 11928 4 = true := by decide +kernel
private theorem five11932 : run (FastGram.check) 11932 4 = true := by decide +kernel
private theorem five11936 : run (FastGram.check) 11936 4 = true := by decide +kernel
private theorem five11940 : run (FastGram.check) 11940 4 = true := by decide +kernel
private theorem five11944 : run (FastGram.check) 11944 4 = true := by decide +kernel
private theorem five11948 : run (FastGram.check) 11948 4 = true := by decide +kernel
private theorem five11952 : run (FastGram.check) 11952 4 = true := by decide +kernel
private theorem five11956 : run (FastGram.check) 11956 4 = true := by decide +kernel
private theorem five11960 : run (FastGram.check) 11960 4 = true := by decide +kernel
private theorem five11964 : run (FastGram.check) 11964 4 = true := by decide +kernel
private theorem five11968 : run (FastGram.check) 11968 4 = true := by decide +kernel
private theorem five11972 : run (FastGram.check) 11972 4 = true := by decide +kernel
private theorem five11976 : run (FastGram.check) 11976 4 = true := by decide +kernel
private theorem five11980 : run (FastGram.check) 11980 4 = true := by decide +kernel
private theorem five11984 : run (FastGram.check) 11984 4 = true := by decide +kernel
private theorem five11988 : run (FastGram.check) 11988 4 = true := by decide +kernel
private theorem five11992 : run (FastGram.check) 11992 4 = true := by decide +kernel
private theorem five11996 : run (FastGram.check) 11996 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11904 12000 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11904) (join (sound five11908) (sound five11912))) (join (sound five11916) (join (sound five11920) (sound five11924)))) (join (join (sound five11928) (join (sound five11932) (sound five11936))) (join (sound five11940) (join (sound five11944) (sound five11948))))) (join (join (join (sound five11952) (join (sound five11956) (sound five11960))) (join (sound five11964) (join (sound five11968) (sound five11972)))) (join (join (sound five11976) (join (sound five11980) (sound five11984))) (join (sound five11988) (join (sound five11992) (sound five11996)))))) : Span (FastGram.check) 11904 12000) i lo hi
end TuranK4Minus.ShapeChecks7.B124
