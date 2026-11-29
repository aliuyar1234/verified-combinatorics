import MMSConjecture.SignBlock37P16Part0001
import MMSConjecture.SignBlock37P16Part0002
import MMSConjecture.SignBlock37P16Part0003
namespace MMSConjecture.SignBlockN37P16
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e674 (.split e298 (.split e568 .stored (.leaf [⟨1,e6⟩,⟨1,e367⟩,⟨1,e527⟩,⟨2,e568⟩] [])) (.split e607 (.split e330 (.split e617 .stored (.leaf [⟨1,e298⟩,⟨1,e367⟩,⟨1,e516⟩,⟨1,e617⟩] [])) (.leaf [⟨1,e298⟩,⟨2,e330⟩,⟨1,e683⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e298⟩,⟨1,e431⟩,⟨2,e607⟩] []))) (.split e574 (.split e629 (.split e266 (.split e182 (.split e607 (.split e184 (.split e661 (.split e337 (.split e664 (.leaf [⟨1,e6⟩,⟨1,e320⟩,⟨1,e453⟩,⟨1,e611⟩,⟨1,e674⟩] []) (.leaf [⟨1,e187⟩,⟨1,e367⟩,⟨1,e641⟩,⟨1,e664⟩] [])) (.leaf [⟨1,e187⟩,⟨1,e337⟩,⟨1,e647⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e193⟩,⟨1,e367⟩,⟨1,e647⟩,⟨1,e661⟩,⟨1,e674⟩] [])) (.split e610 (.split e569 (.split e269 (.split e275 (.split e433 (.split e663 (.leaf [⟨1,e6⟩,⟨1,e319⟩,⟨1,e383⟩,⟨1,e646⟩,⟨1,e674⟩] []) (.leaf [⟨1,e184⟩,⟨1,e323⟩,⟨1,e367⟩,⟨1,e427⟩,⟨1,e663⟩] [⟨1,e182⟩])) (.split e281 (.split e311 (.split e283 (.split e575 (.split e662 (.split e409 (.leaf [⟨1,e321⟩,⟨1,e369⟩,⟨1,e432⟩,⟨2,e637⟩,⟨1,e658⟩] []) (.leaf [⟨1,e184⟩,⟨1,e323⟩,⟨1,e367⟩,⟨1,e409⟩,⟨1,e675⟩] [⟨1,e182⟩])) (.split e647 (.leaf [⟨2,e298⟩,⟨1,e303⟩,⟨3,e654⟩] []) (.leaf [⟨1,e184⟩,⟨1,e367⟩,⟨1,e647⟩,⟨2,e662⟩] []))) (.leaf [⟨1,e6⟩,⟨1,e367⟩,⟨1,e437⟩,⟨1,e575⟩,⟨1,e675⟩] [])) (.leaf [⟨1,e184⟩,⟨2,e283⟩,⟨1,e367⟩,⟨1,e433⟩,⟨1,e479⟩] [⟨2,e182⟩])) (.leaf [⟨1,e6⟩,⟨2,e311⟩,⟨1,e391⟩,⟨1,e433⟩,⟨1,e675⟩] [⟨1,e182⟩])) (.leaf [⟨1,e184⟩,⟨2,e281⟩,⟨1,e367⟩,⟨1,e433⟩,⟨1,e484⟩] [⟨2,e182⟩]))) (.leaf [⟨2,e275⟩,⟨1,e367⟩,⟨1,e444⟩,⟨1,e484⟩] [⟨1,e182⟩])) (.leaf [⟨1,e269⟩,⟨1,e367⟩,⟨1,e444⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e184⟩,⟨2,e367⟩,⟨1,e482⟩,⟨1,e569⟩] [⟨1,e182⟩])) (.leaf [⟨1,e6⟩,⟨1,e184⟩,⟨2,e610⟩,⟨1,e674⟩] []))) (.leaf [⟨1,e6⟩,⟨1,e191⟩,⟨2,e607⟩,⟨1,e674⟩] [])) (.split e610 (.split e418 (.split e316 (.split e269 (.split e455 (.leaf [⟨1,e182⟩,⟨1,e423⟩,⟨1,e611⟩,⟨1,e640⟩,⟨1,e656⟩,⟨1,e667⟩] []) (.split e575 (.split e639 (.split e643 (.split e646 (.split e317 (.leaf [⟨1,e323⟩,⟨1,e370⟩,⟨1,e441⟩,⟨1,e662⟩,⟨1,e673⟩] []) (.leaf [⟨1,e317⟩,⟨1,e367⟩,⟨1,e429⟩,⟨1,e664⟩] [])) (.leaf [⟨1,e184⟩,⟨1,e367⟩,⟨1,e646⟩,⟨1,e665⟩,⟨1,e675⟩] [])) (.leaf [⟨1,e182⟩,⟨1,e376⟩,⟨1,e480⟩,⟨2,e643⟩,⟨2,e674⟩] [⟨1,e418⟩])) (.leaf [⟨1,e185⟩,⟨1,e367⟩,⟨1,e483⟩,⟨2,e639⟩] [⟨1,e418⟩])) (.leaf [⟨1,e6⟩,⟨1,e367⟩,⟨1,e455⟩,⟨1,e575⟩,⟨1,e676⟩] []))) (.leaf [⟨1,e269⟩,⟨1,e367⟩,⟨1,e462⟩,⟨1,e674⟩] [])) (.split e661 (.split e338 (.split e653 (.split e611 (.split e664 (.leaf [⟨1,e6⟩,⟨1,e319⟩,⟨1,e383⟩,⟨1,e646⟩,⟨1,e674⟩] []) (.leaf [⟨1,e316⟩,⟨1,e367⟩,⟨1,e429⟩,⟨1,e664⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e316⟩,⟨1,e455⟩,⟨1,e611⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e316⟩,⟨1,e367⟩,⟨1,e462⟩,⟨1,e653⟩] [])) (.leaf [⟨1,e316⟩,⟨1,e338⟩,⟨1,e447⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e316⟩,⟨1,e392⟩,⟨1,e447⟩,⟨1,e661⟩,⟨1,e674⟩] []))) (.split e575 .stored (.leaf [⟨1,e6⟩,⟨1,e392⟩,⟨1,e418⟩,⟨1,e575⟩,⟨1,e674⟩] []))) (.leaf [⟨1,e6⟩,⟨1,e182⟩,⟨2,e610⟩,⟨1,e674⟩] []))) (.leaf [⟨1,e266⟩,⟨1,e367⟩,⟨1,e465⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e187⟩,⟨1,e367⟩,⟨1,e629⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e220⟩,⟨2,e574⟩,⟨1,e674⟩] [])))
private def table : List (Entry scheme) := [m6,m182,m184,m185,m187,m191,m193,m220,m266,m269,m275,m281,m283,m298,m303,m311,m316,m317,m319,m320,m321,m323,m330,m337,m338,m367,m369,m370,m376,m383,m391,m392,m409,m418,m423,m427,m429,m431,m432,m433,m437,m441,m444,m447,m453,m455,m462,m465,m479,m480,m482,m483,m484,m516,m527,m556,m568,m569,m574,m575,m590,m592,m601,m607,m610,m611,m617,m628,m629,m637,m639,m640,m641,m643,m646,m647,m653,m654,m656,m658,m661,m662,m663,m664,m665,m667,m673,m674,m675,m676,m683]
theorem region4 : Excludes (model scheme) [e628,e592,e601,e556,e590] [e367,e187,e6] := by
  refine verify_initial scheme table [⟨[e575,e610,e266,e629,e574,e628,e592,e601,e556,e590],[e418,e182,e674,e367,e187,e6]⟩,⟨[e617,e330,e607,e674,e628,e592,e601,e556,e590],[e298,e367,e187,e6]⟩,⟨[e568,e298,e674,e628,e592,e601,e556,e590],[e367,e187,e6]⟩] ?_ [e628,e592,e601,e556,e590] [e367,e187,e6] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact region1
    · exact region2
    · exact region3
  · decide +kernel

end MMSConjecture.SignBlockN37P16
