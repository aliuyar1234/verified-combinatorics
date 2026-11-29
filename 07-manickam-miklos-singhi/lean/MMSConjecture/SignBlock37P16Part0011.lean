import MMSConjecture.SignBlock37P16Part0007
import MMSConjecture.SignBlock37P16Part0010
namespace MMSConjecture.SignBlockN37P16
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e590 (.split e556 (.split e6 (.split e186 (.split e674 (.split e567 (.split e592 (.split e382 (.split e587 (.split e604 (.split e645 (.leaf [⟨1,e262⟩,⟨2,e414⟩,⟨1,e574⟩,⟨1,e616⟩,⟨1,e678⟩] []) (.leaf [⟨1,e319⟩,⟨1,e357⟩,⟨1,e476⟩,⟨1,e645⟩] [])) (.leaf [⟨1,e187⟩,⟨1,e412⟩,⟨1,e604⟩,⟨1,e681⟩] [])) (.leaf [⟨1,e185⟩,⟨1,e459⟩,⟨1,e587⟩,⟨1,e676⟩] [])) (.split e267 (.split e653 (.split e569 (.split e609 (.leaf [⟨1,e299⟩,⟨1,e382⟩,⟨1,e438⟩,⟨1,e665⟩,⟨1,e676⟩] []) (.leaf [⟨1,e187⟩,⟨1,e412⟩,⟨1,e609⟩,⟨1,e676⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e382⟩,⟨1,e528⟩,⟨1,e569⟩,⟨1,e646⟩] [])) (.leaf [⟨1,e190⟩,⟨1,e382⟩,⟨1,e646⟩,⟨1,e653⟩] [])) (.leaf [⟨1,e267⟩,⟨1,e382⟩,⟨1,e425⟩,⟨1,e682⟩] []))) (.leaf [⟨1,e190⟩,⟨1,e511⟩,⟨2,e592⟩] [])) (.leaf [⟨1,e440⟩,⟨1,e484⟩,⟨2,e567⟩] [])) (.split e587 (.split e266 (.split e573 (.split e593 (.split e606 (.split e334 (.split e628 (.split e340 (.split e629 (.split e607 (.split e574 (.split e665 (.leaf [⟨3,e10⟩,⟨1,e184⟩,⟨2,e320⟩,⟨2,e322⟩,⟨2,e369⟩,⟨2,e479⟩,⟨2,e522⟩,⟨3,e605⟩,⟨1,e639⟩,⟨4,e644⟩,⟨1,e674⟩,⟨4,e679⟩] []) (.leaf [⟨1,e185⟩,⟨1,e372⟩,⟨1,e645⟩,⟨1,e665⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e13⟩,⟨1,e20⟩,⟨1,e199⟩,⟨1,e454⟩,⟨1,e456⟩,⟨3,e574⟩,⟨2,e674⟩] [])) (.leaf [⟨1,e11⟩,⟨1,e195⟩,⟨2,e607⟩,⟨1,e675⟩] [])) (.leaf [⟨1,e190⟩,⟨1,e373⟩,⟨1,e629⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e190⟩,⟨1,e340⟩,⟨1,e646⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e191⟩,⟨1,e375⟩,⟨1,e628⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e193⟩,⟨1,e334⟩,⟨1,e646⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e25⟩,⟨1,e193⟩,⟨2,e606⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e193⟩,⟨1,e442⟩,⟨1,e593⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e14⟩,⟨1,e219⟩,⟨2,e573⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e207⟩,⟨1,e266⟩,⟨1,e647⟩,⟨1,e674⟩] [])) (.leaf [⟨1,e193⟩,⟨1,e460⟩,⟨1,e587⟩,⟨1,e674⟩] []))) (.split e600 .stored (.leaf [⟨1,e44⟩,⟨1,e186⟩,⟨3,e600⟩] []))) (.split e601 .stored (.leaf [⟨1,e6⟩,⟨1,e197⟩,⟨3,e601⟩] []))) (.leaf [⟨1,e223⟩,⟨1,e514⟩,⟨2,e556⟩] [])) (.leaf [⟨1,e197⟩,⟨1,e516⟩,⟨2,e590⟩] []))
private def table : List (Entry scheme) := [m6,m8,m10,m11,m13,m14,m20,m25,m44,m184,m185,m186,m187,m190,m191,m193,m195,m197,m199,m207,m219,m223,m262,m266,m267,m299,m319,m320,m322,m334,m340,m357,m369,m372,m373,m375,m382,m412,m414,m425,m438,m440,m442,m454,m456,m459,m460,m476,m479,m484,m511,m514,m516,m522,m528,m556,m567,m569,m573,m574,m587,m590,m592,m593,m600,m601,m604,m605,m606,m607,m609,m616,m628,m629,m639,m644,m645,m646,m647,m653,m665,m674,m675,m676,m678,m679,m681,m682]
theorem region11 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e601,e556,e590],[e6]⟩,⟨[e600,e6,e556,e590],[e186]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact region7
    · exact region10
  · decide +kernel

end MMSConjecture.SignBlockN37P16
