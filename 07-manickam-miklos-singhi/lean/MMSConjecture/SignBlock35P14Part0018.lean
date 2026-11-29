import MMSConjecture.SignBlock35P14Part0016
import MMSConjecture.SignBlock35P14Part0017
namespace MMSConjecture.SignBlockN35P14
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e9 (.split e611 (.split e258 .stored (.leaf [⟨1,e26⟩,⟨2,e258⟩,⟨1,e592⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e177⟩,⟨1,e592⟩,⟨1,e611⟩] [])) (.split e259 (.split e633 (.split e143 (.split e18 (.split e611 (.split e689 (.split e497 (.split e509 (.split e260 (.split e521 (.split e587 (.split e659 (.leaf [⟨1,e27⟩,⟨2,e532⟩,⟨2,e660⟩,⟨1,e692⟩] []) (.leaf [⟨1,e90⟩,⟨1,e161⟩,⟨1,e201⟩,⟨1,e299⟩,⟨1,e388⟩,⟨1,e456⟩,⟨2,e592⟩,⟨2,e659⟩] [])) (.leaf [⟨1,e51⟩,⟨1,e90⟩,⟨1,e136⟩,⟨1,e162⟩,⟨1,e437⟩,⟨1,e439⟩,⟨2,e587⟩,⟨1,e592⟩] [])) (.leaf [⟨2,e9⟩,⟨1,e191⟩,⟨2,e370⟩,⟨1,e404⟩,⟨1,e419⟩,⟨2,e521⟩] [])) (.leaf [⟨1,e24⟩,⟨1,e260⟩,⟨1,e406⟩,⟨1,e592⟩] [])) (.leaf [⟨1,e9⟩,⟨1,e353⟩,⟨1,e457⟩,⟨1,e509⟩] [])) (.leaf [⟨2,e9⟩,⟨1,e191⟩,⟨1,e422⟩,⟨1,e424⟩,⟨1,e442⟩,⟨1,e455⟩,⟨2,e497⟩] [])) (.leaf [⟨1,e9⟩,⟨1,e165⟩,⟨1,e592⟩,⟨1,e689⟩] [])) (.leaf [⟨1,e92⟩,⟨1,e177⟩,⟨1,e592⟩,⟨1,e611⟩] [])) (.split e260 (.split e689 (.split e187 (.split e521 (.split e635 (.leaf [⟨1,e299⟩,⟨1,e418⟩,⟨1,e456⟩,⟨1,e592⟩,⟨1,e647⟩] []) (.leaf [⟨1,e91⟩,⟨1,e165⟩,⟨1,e592⟩,⟨1,e635⟩] [])) (.leaf [⟨1,e18⟩,⟨1,e355⟩,⟨1,e422⟩,⟨1,e521⟩] [])) (.split e645 (.split e508 (.split e611 (.split e277 (.split e244 (.split e325 (.split e716 (.split e635 (.split e692 (.split e497 (.split e520 (.split e654 (.split e586 (.split e249 (.split e656 (.split e385 (.split e389 (.leaf [⟨2,e539⟩,⟨10,e660⟩,⟨3,e702⟩] []) (.leaf [⟨1,e16⟩,⟨1,e90⟩,⟨1,e130⟩,⟨1,e161⟩,⟨1,e389⟩,⟨1,e441⟩,⟨2,e592⟩,⟨1,e659⟩] [])) (.leaf [⟨1,e18⟩,⟨1,e287⟩,⟨1,e385⟩,⟨1,e592⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e173⟩,⟨1,e592⟩,⟨1,e617⟩,⟨1,e656⟩] [])) (.leaf [⟨1,e17⟩,⟨1,e249⟩,⟨1,e442⟩,⟨1,e592⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e162⟩,⟨1,e586⟩,⟨1,e641⟩] [])) (.leaf [⟨1,e91⟩,⟨2,e162⟩,⟨1,e305⟩,⟨1,e394⟩,⟨2,e592⟩,⟨3,e654⟩] [])) (.leaf [⟨1,e18⟩,⟨1,e19⟩,⟨1,e96⟩,⟨1,e202⟩,⟨1,e422⟩,⟨4,e520⟩] [])) (.leaf [⟨1,e18⟩,⟨1,e392⟩,⟨1,e475⟩,⟨1,e497⟩] [])) (.leaf [⟨1,e18⟩,⟨1,e187⟩,⟨1,e592⟩,⟨1,e629⟩,⟨1,e692⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e165⟩,⟨1,e592⟩,⟨1,e635⟩] [])) (.leaf [⟨1,e18⟩,⟨1,e137⟩,⟨1,e592⟩,⟨1,e716⟩] [])) (.leaf [⟨2,e18⟩,⟨2,e139⟩,⟨1,e187⟩,⟨4,e325⟩,⟨2,e592⟩] [⟨2,e143⟩])) (.leaf [⟨1,e24⟩,⟨1,e187⟩,⟨2,e244⟩,⟨1,e592⟩] [⟨1,e143⟩])) (.leaf [⟨1,e18⟩,⟨1,e277⟩,⟨1,e395⟩,⟨1,e592⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e180⟩,⟨1,e592⟩,⟨1,e611⟩] [])) (.leaf [⟨2,e18⟩,⟨1,e102⟩,⟨1,e187⟩,⟨1,e476⟩,⟨3,e508⟩,⟨1,e592⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e187⟩,⟨2,e592⟩,⟨1,e645⟩] []))) (.leaf [⟨1,e18⟩,⟨1,e160⟩,⟨1,e592⟩,⟨1,e689⟩] [])) (.leaf [⟨1,e18⟩,⟨1,e260⟩,⟨1,e412⟩,⟨1,e592⟩] []))) (.split e635 (.split e656 (.split e689 (.split e476 (.split e627 (.leaf [⟨3,e126⟩,⟨6,e645⟩,⟨1,e686⟩,⟨1,e703⟩,⟨1,e708⟩] []) (.leaf [⟨1,e17⟩,⟨1,e285⟩,⟨1,e337⟩,⟨1,e627⟩] [])) .stored) (.leaf [⟨1,e9⟩,⟨1,e143⟩,⟨1,e592⟩,⟨1,e689⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e143⟩,⟨2,e592⟩,⟨1,e656⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e143⟩,⟨1,e592⟩,⟨1,e635⟩] []))) (.leaf [⟨1,e91⟩,⟨1,e149⟩,⟨1,e592⟩,⟨1,e633⟩] [])) (.leaf [⟨1,e9⟩,⟨2,e259⟩,⟨1,e592⟩] [])))
private def table : List (Entry scheme) := [m9,m16,m17,m18,m19,m24,m26,m27,m51,m90,m91,m92,m96,m102,m126,m130,m136,m137,m139,m143,m149,m160,m161,m162,m165,m173,m177,m180,m187,m191,m201,m202,m244,m249,m258,m259,m260,m277,m285,m287,m299,m305,m325,m337,m353,m355,m370,m385,m388,m389,m392,m394,m395,m404,m406,m412,m418,m419,m422,m424,m437,m439,m441,m442,m455,m456,m457,m475,m476,m497,m508,m509,m520,m521,m525,m532,m539,m562,m586,m587,m592,m599,m611,m617,m627,m629,m633,m635,m641,m645,m647,m650,m654,m656,m659,m660,m686,m689,m692,m702,m703,m708,m716]
theorem region18 : Excludes (model scheme) [e599,e562,e650,e525] [e91,e592] := by
  refine verify_initial scheme table [⟨[e689,e656,e635,e633,e259,e599,e562,e650,e525],[e476,e143,e9,e91,e592]⟩,⟨[e258,e611,e9,e599,e562,e650,e525],[e91,e592]⟩] ?_ [e599,e562,e650,e525] [e91,e592] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact region16
    · exact region17
  · decide +kernel

end MMSConjecture.SignBlockN35P14
