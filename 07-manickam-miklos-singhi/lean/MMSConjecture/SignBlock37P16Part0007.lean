import MMSConjecture.SignBlock37P16Part0004
import MMSConjecture.SignBlock37P16Part0005
import MMSConjecture.SignBlock37P16Part0006
namespace MMSConjecture.SignBlockN37P16
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e187 (.split e192 (.split e268 (.split e591 (.split e569 (.split e333 (.split e661 (.split e420 (.leaf [⟨1,e185⟩,⟨1,e366⟩,⟨1,e593⟩,⟨1,e604⟩,⟨2,e678⟩] []) (.leaf [⟨1,e191⟩,⟨1,e420⟩,⟨1,e611⟩,⟨1,e664⟩] [])) (.leaf [⟨1,e194⟩,⟨1,e393⟩,⟨1,e645⟩,⟨1,e661⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e197⟩,⟨1,e333⟩,⟨1,e640⟩,⟨1,e680⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e203⟩,⟨1,e569⟩,⟨1,e646⟩,⟨1,e680⟩] [])) (.leaf [⟨1,e135⟩,⟨1,e197⟩,⟨2,e591⟩,⟨1,e680⟩] [])) (.leaf [⟨1,e205⟩,⟨1,e268⟩,⟨1,e646⟩,⟨1,e675⟩] [])) (.split e626 (.split e591 (.split e385 (.split e279 (.split e587 (.split e661 (.split e575 (.split e188 (.leaf [⟨3,e315⟩,⟨2,e630⟩,⟨1,e650⟩] []) (.leaf [⟨1,e188⟩,⟨1,e390⟩,⟨1,e639⟩,⟨1,e659⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e203⟩,⟨1,e575⟩,⟨1,e640⟩,⟨1,e680⟩] [])) (.leaf [⟨1,e191⟩,⟨1,e375⟩,⟨1,e646⟩,⟨2,e661⟩] [])) (.leaf [⟨1,e192⟩,⟨1,e458⟩,⟨1,e587⟩,⟨1,e675⟩] [])) (.leaf [⟨1,e203⟩,⟨1,e279⟩,⟨1,e646⟩,⟨1,e665⟩] [])) (.split e661 (.split e267 (.split e574 (.split e657 (.split e332 (.split e617 (.split e608 (.split e679 (.leaf [⟨1,e317⟩,⟨1,e487⟩,⟨1,e489⟩,⟨1,e599⟩,⟨1,e628⟩,⟨1,e674⟩] []) (.leaf [⟨1,e6⟩,⟨1,e323⟩,⟨1,e385⟩,⟨1,e640⟩,⟨1,e679⟩] [])) (.leaf [⟨1,e192⟩,⟨1,e413⟩,⟨1,e608⟩,⟨1,e675⟩] [])) (.leaf [⟨1,e193⟩,⟨1,e385⟩,⟨1,e617⟩,⟨1,e681⟩] [])) (.leaf [⟨1,e192⟩,⟨1,e332⟩,⟨1,e641⟩,⟨1,e681⟩] [])) (.leaf [⟨1,e192⟩,⟨1,e385⟩,⟨1,e641⟩,⟨1,e657⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e220⟩,⟨1,e385⟩,⟨1,e494⟩,⟨2,e574⟩] [⟨1,e187⟩])) (.leaf [⟨1,e267⟩,⟨1,e385⟩,⟨1,e442⟩,⟨1,e676⟩] [])) (.leaf [⟨1,e192⟩,⟨1,e385⟩,⟨1,e647⟩,⟨2,e661⟩] []))) (.leaf [⟨1,e192⟩,⟨1,e511⟩,⟨2,e591⟩] [])) (.leaf [⟨1,e192⟩,⟨1,e377⟩,⟨2,e626⟩] []))) (.split e592 (.split e367 (.split e682 (.leaf [⟨1,e301⟩,⟨1,e406⟩,⟨1,e507⟩,⟨1,e599⟩] []) (.split e460 (.split e640 (.leaf [⟨1,e181⟩,⟨1,e391⟩,⟨1,e629⟩,⟨2,e668⟩,⟨1,e673⟩] []) (.leaf [⟨1,e7⟩,⟨1,e184⟩,⟨1,e611⟩,⟨1,e640⟩,⟨1,e680⟩] [])) (.split e679 (.split e621 (.split e567 (.split e581 (.split e458 (.leaf [⟨1,e181⟩,⟨1,e508⟩,⟨1,e604⟩,⟨1,e645⟩,⟨1,e658⟩,⟨1,e680⟩] []) .stored) (.leaf [⟨1,e187⟩,⟨1,e460⟩,⟨1,e581⟩,⟨1,e682⟩] [])) (.leaf [⟨1,e222⟩,⟨1,e485⟩,⟨2,e567⟩] [])) (.leaf [⟨1,e187⟩,⟨1,e394⟩,⟨2,e621⟩] [])) (.split e604 (.split e199 (.split e593 (.split e625 (.split e627 (.split e660 (.split e337 (.split e628 (.split e638 (.split e401 (.leaf [⟨1,e6⟩,⟨1,e184⟩,⟨1,e317⟩,⟨1,e454⟩,⟨1,e523⟩,⟨2,e611⟩,⟨1,e646⟩,⟨1,e664⟩,⟨2,e674⟩] []) (.leaf [⟨1,e204⟩,⟨1,e320⟩,⟨1,e375⟩,⟨1,e401⟩,⟨1,e675⟩] [⟨1,e199⟩])) (.leaf [⟨1,e6⟩,⟨1,e323⟩,⟨1,e391⟩,⟨1,e638⟩,⟨1,e679⟩] [])) (.leaf [⟨1,e187⟩,⟨1,e376⟩,⟨1,e628⟩,⟨1,e675⟩,⟨1,e679⟩] [])) (.leaf [⟨1,e187⟩,⟨2,e337⟩,⟨1,e459⟩,⟨1,e679⟩] [⟨1,e199⟩])) (.leaf [⟨1,e187⟩,⟨1,e207⟩,⟨1,e392⟩,⟨1,e647⟩,⟨3,e660⟩] [⟨1,e199⟩])) (.leaf [⟨1,e187⟩,⟨1,e394⟩,⟨2,e627⟩,⟨1,e679⟩] [])) (.leaf [⟨1,e187⟩,⟨1,e210⟩,⟨1,e377⟩,⟨2,e625⟩] [⟨1,e199⟩])) (.leaf [⟨1,e187⟩,⟨1,e460⟩,⟨1,e593⟩,⟨1,e676⟩,⟨1,e679⟩] [])) .stored) (.leaf [⟨1,e6⟩,⟨1,e187⟩,⟨2,e604⟩,⟨1,e679⟩] []))))) (.split e628 .stored (.leaf [⟨1,e187⟩,⟨1,e367⟩,⟨2,e628⟩] []))) (.leaf [⟨1,e187⟩,⟨1,e514⟩,⟨2,e592⟩] [])))
private def table : List (Entry scheme) := [m6,m7,m135,m181,m184,m185,m187,m188,m191,m192,m193,m194,m197,m199,m203,m204,m205,m207,m210,m220,m222,m267,m268,m279,m301,m315,m317,m320,m323,m332,m333,m337,m366,m367,m375,m376,m377,m385,m390,m391,m392,m393,m394,m401,m406,m413,m420,m442,m454,m458,m459,m460,m485,m487,m489,m494,m507,m508,m511,m514,m523,m556,m567,m569,m574,m575,m581,m587,m590,m591,m592,m593,m599,m601,m604,m608,m611,m617,m621,m625,m626,m627,m628,m629,m630,m638,m639,m640,m641,m645,m646,m647,m650,m657,m658,m659,m660,m661,m664,m665,m668,m673,m674,m675,m676,m678,m679,m680,m681,m682]
theorem region7 : Excludes (model scheme) [e601,e556,e590] [e6] := by
  refine verify_initial scheme table [⟨[e628,e592,e601,e556,e590],[e367,e187,e6]⟩,⟨[e604,e367,e592,e601,e556,e590],[e199,e679,e460,e682,e187,e6]⟩,⟨[e581,e567,e621,e679,e367,e592,e601,e556,e590],[e458,e460,e682,e187,e6]⟩] ?_ [e601,e556,e590] [e6] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact region4
    · exact region5
    · exact region6
  · decide +kernel

end MMSConjecture.SignBlockN37P16
