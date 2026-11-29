import MMSConjecture.SignBlock35P14Part0014
import MMSConjecture.SignBlock35P14Part0018
import MMSConjecture.SignBlock35P14Part0024
import MMSConjecture.SignBlock35P14Part0025
namespace MMSConjecture.SignBlockN35P14
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e525 (.split e650 (.split e592 (.split e9 .stored (.split e241 (.split e92 (.split e135 (.leaf [⟨2,e491⟩,⟨10,e654⟩,⟨1,e701⟩,⟨2,e717⟩] []) (.leaf [⟨1,e46⟩,⟨1,e96⟩,⟨2,e135⟩,⟨1,e339⟩,⟨1,e419⟩,⟨1,e605⟩,⟨2,e658⟩] [])) (.split e371 (.split e563 (.split e713 (.split e646 (.leaf [⟨2,e90⟩,⟨4,e128⟩,⟨1,e131⟩,⟨1,e356⟩,⟨4,e373⟩,⟨1,e390⟩,⟨3,e437⟩,⟨1,e441⟩,⟨2,e471⟩,⟨6,e623⟩,⟨6,e662⟩] []) (.leaf [⟨1,e91⟩,⟨1,e96⟩,⟨1,e130⟩,⟨1,e147⟩,⟨1,e161⟩,⟨1,e617⟩,⟨2,e646⟩,⟨1,e663⟩] [])) (.leaf [⟨1,e150⟩,⟨1,e713⟩] [⟨2,e371⟩])) (.leaf [⟨1,e92⟩,⟨1,e162⟩,⟨1,e563⟩,⟨1,e664⟩] [])) (.split e653 (.split e663 (.leaf [⟨1,e126⟩,⟨1,e218⟩,⟨5,e306⟩,⟨4,e658⟩] []) (.leaf [⟨1,e4⟩,⟨1,e15⟩,⟨1,e130⟩,⟨1,e266⟩,⟨1,e320⟩,⟨1,e364⟩,⟨1,e393⟩,⟨2,e663⟩] [])) .stored))) (.leaf [⟨1,e9⟩,⟨2,e241⟩,⟨1,e665⟩] []))) (.split e91 (.split e527 (.split e646 (.split e599 (.split e508 (.split e260 (.split e267 (.split e3 (.leaf [⟨1,e128⟩,⟨1,e301⟩,⟨1,e349⟩,⟨1,e400⟩,⟨1,e416⟩,⟨2,e471⟩,⟨1,e592⟩,⟨1,e639⟩,⟨2,e647⟩] []) (.leaf [⟨2,e3⟩,⟨1,e133⟩,⟨1,e304⟩,⟨1,e352⟩,⟨1,e389⟩,⟨1,e455⟩,⟨1,e592⟩,⟨1,e617⟩] [])) (.leaf [⟨1,e17⟩,⟨1,e267⟩,⟨1,e406⟩,⟨1,e592⟩] [])) (.leaf [⟨1,e19⟩,⟨1,e260⟩,⟨1,e372⟩,⟨1,e617⟩] [])) (.leaf [⟨1,e20⟩,⟨1,e475⟩,⟨2,e508⟩] [])) (.leaf [⟨1,e93⟩,⟨1,e191⟩,⟨1,e592⟩,⟨1,e599⟩] [])) (.split e509 (.split e533 (.split e127 (.split e278 (.split e538 (.split e135 (.split e599 (.split e161 (.leaf [⟨2,e539⟩,⟨2,e555⟩,⟨2,e592⟩,⟨6,e654⟩,⟨3,e714⟩] []) (.leaf [⟨1,e93⟩,⟨1,e161⟩,⟨1,e581⟩,⟨1,e646⟩] [])) (.leaf [⟨1,e93⟩,⟨1,e187⟩,⟨1,e592⟩,⟨1,e599⟩] [])) (.leaf [⟨1,e97⟩,⟨1,e135⟩,⟨1,e617⟩,⟨1,e646⟩] [])) (.leaf [⟨1,e98⟩,⟨1,e162⟩,⟨1,e538⟩,⟨1,e641⟩] [])) (.leaf [⟨1,e162⟩,⟨1,e278⟩,⟨1,e592⟩,⟨1,e646⟩] [])) (.leaf [⟨2,e103⟩,⟨1,e108⟩,⟨4,e127⟩,⟨1,e162⟩,⟨1,e424⟩,⟨1,e443⟩,⟨1,e477⟩,⟨4,e592⟩,⟨4,e646⟩] [])) (.leaf [⟨1,e98⟩,⟨1,e162⟩,⟨1,e533⟩,⟨1,e646⟩] [])) (.leaf [⟨1,e98⟩,⟨1,e177⟩,⟨1,e509⟩,⟨1,e646⟩] []))) (.leaf [⟨1,e104⟩,⟨1,e177⟩,⟨1,e527⟩,⟨1,e592⟩] [])) (.split e562 (.split e599 .stored (.leaf [⟨1,e91⟩,⟨1,e195⟩,⟨1,e592⟩,⟨1,e599⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e210⟩,⟨2,e562⟩] [])))) .stored) (.leaf [⟨1,e104⟩,⟨1,e175⟩,⟨2,e525⟩] []))
private def table : List (Entry scheme) := [m3,m4,m9,m15,m17,m19,m20,m46,m90,m91,m92,m93,m96,m97,m98,m103,m104,m108,m126,m127,m128,m130,m131,m133,m135,m147,m150,m161,m162,m175,m177,m187,m191,m195,m210,m218,m241,m260,m266,m267,m278,m301,m304,m306,m320,m339,m349,m352,m356,m364,m371,m372,m373,m389,m390,m393,m400,m406,m416,m419,m424,m437,m441,m443,m455,m471,m475,m477,m491,m508,m509,m525,m527,m533,m538,m539,m555,m562,m563,m581,m592,m599,m605,m617,m623,m639,m641,m646,m647,m650,m653,m654,m658,m662,m663,m664,m665,m701,m713,m714,m717]
theorem region26 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e525],[e650]⟩,⟨[e599,e562,e650,e525],[e91,e592]⟩,⟨[e241,e592,e650,e525],[e653,e371,e92,e9]⟩,⟨[e9,e592,e650,e525],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact region14
    · exact region18
    · exact region24
    · exact region25
  · decide +kernel

end MMSConjecture.SignBlockN35P14
