import MMSConjecture.SignMix33P14Rows
namespace MMSConjecture.SignMixN33P14
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e250 (.split e241 (.split e36 (.split e251 (.split e40 (.split e38 (.split e44 (.leaf [⟨1,e149⟩,⟨5,e282⟩] []) (.leaf [⟨1,e44⟩,⟨1,e302⟩,⟨1,e337⟩,⟨1,e344⟩,⟨1,e372⟩] [])) (.leaf [⟨1,e38⟩,⟨1,e182⟩,⟨1,e315⟩,⟨1,e369⟩] [])) (.split e163 (.split e287 (.split e333 (.split e269 (.leaf [⟨1,e38⟩,⟨1,e304⟩,⟨1,e339⟩,⟨1,e372⟩,⟨1,e379⟩] []) (.leaf [⟨1,e47⟩,⟨1,e188⟩,⟨1,e269⟩,⟨1,e370⟩,⟨1,e385⟩] [])) (.leaf [⟨1,e40⟩,⟨1,e75⟩,⟨1,e317⟩,⟨1,e333⟩] [])) (.leaf [⟨1,e40⟩,⟨1,e90⟩,⟨1,e287⟩,⟨1,e351⟩] [])) (.leaf [⟨1,e40⟩,⟨1,e163⟩,⟨1,e351⟩,⟨1,e371⟩] []))) (.leaf [⟨1,e48⟩,⟨1,e61⟩,⟨1,e251⟩,⟨1,e375⟩] [])) (.split e344 (.split e299 (.split e356 (.split e310 (.split e358 (.split e368 (.split e264 (.split e311 (.split e359 (.split e371 (.split e382 (.split e253 (.split e383 (.split e1 (.split e6 (.leaf [⟨1,e11⟩,⟨1,e256⟩,⟨1,e291⟩,⟨1,e349⟩] []) (.leaf [⟨1,e6⟩,⟨1,e269⟩,⟨1,e292⟩,⟨1,e338⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e269⟩,⟨1,e315⟩,⟨1,e328⟩,⟨1,e385⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e46⟩,⟨1,e328⟩,⟨1,e383⟩] [])) (.leaf [⟨1,e11⟩,⟨2,e253⟩,⟨1,e328⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e46⟩,⟨1,e329⟩,⟨1,e382⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e46⟩,⟨1,e340⟩,⟨1,e371⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e61⟩,⟨1,e316⟩,⟨1,e359⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e61⟩,⟨1,e311⟩,⟨1,e364⟩] [])) (.leaf [⟨1,e11⟩,⟨3,e264⟩,⟨1,e364⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e47⟩,⟨1,e341⟩,⟨1,e368⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e61⟩,⟨1,e317⟩,⟨1,e358⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e76⟩,⟨1,e310⟩,⟨1,e341⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e48⟩,⟨1,e352⟩,⟨1,e356⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e76⟩,⟨1,e299⟩,⟨1,e352⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e48⟩,⟨1,e344⟩,⟨1,e365⟩] []))) (.leaf [⟨1,e14⟩,⟨3,e241⟩] [])) (.leaf [⟨1,e62⟩,⟨1,e80⟩,⟨2,e250⟩] []))
private def table : List (Entry scheme) := [m1,m6,m11,m14,m36,m37,m38,m40,m44,m46,m47,m48,m61,m62,m75,m76,m80,m90,m149,m163,m182,m188,m241,m250,m251,m253,m256,m264,m269,m282,m287,m291,m292,m299,m302,m304,m310,m311,m315,m316,m317,m328,m329,m333,m337,m338,m339,m340,m341,m344,m349,m351,m352,m356,m358,m359,m364,m365,m368,m369,m370,m371,m372,m375,m379,m382,m383,m385]
theorem region1 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [] ?_ [] [] tree ?_
  · simp
  · decide +kernel

end MMSConjecture.SignMixN33P14
