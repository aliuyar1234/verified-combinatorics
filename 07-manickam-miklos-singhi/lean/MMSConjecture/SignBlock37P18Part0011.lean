import MMSConjecture.SignBlock37P18Part0005
import MMSConjecture.SignBlock37P18Part0006
import MMSConjecture.SignBlock37P18Part0010
namespace MMSConjecture.SignBlockN37P18
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e592 (.split e758 (.split e105 (.split e190 (.split e389 (.split e777 (.split e378 (.split e374 (.split e563 (.split e410 (.split e518 (.leaf [⟨1,e261⟩,⟨1,e403⟩,⟨1,e428⟩,⟨1,e540⟩,⟨1,e623⟩,⟨1,e652⟩] []) (.leaf [⟨2,e48⟩,⟨1,e51⟩,⟨2,e61⟩,⟨1,e292⟩,⟨2,e304⟩,⟨1,e452⟩,⟨2,e518⟩,⟨1,e534⟩,⟨1,e570⟩,⟨1,e589⟩,⟨1,e629⟩] [⟨1,e105⟩])) (.leaf [⟨1,e61⟩,⟨1,e310⟩,⟨1,e410⟩,⟨1,e523⟩,⟨1,e582⟩] [])) (.leaf [⟨2,e48⟩,⟨1,e51⟩,⟨1,e61⟩,⟨1,e234⟩,⟨2,e322⟩,⟨1,e487⟩,⟨3,e512⟩,⟨3,e563⟩] [])) (.leaf [⟨4,e61⟩,⟨1,e258⟩,⟨2,e328⟩,⟨3,e374⟩,⟨1,e535⟩,⟨2,e571⟩,⟨1,e594⟩] [])) (.leaf [⟨1,e269⟩,⟨2,e378⟩,⟨1,e578⟩] [])) (.leaf [⟨1,e52⟩,⟨1,e61⟩,⟨1,e524⟩,⟨1,e594⟩,⟨1,e777⟩] [])) (.leaf [⟨1,e253⟩,⟨2,e389⟩,⟨1,e590⟩] [])) (.leaf [⟨1,e61⟩,⟨1,e190⟩,⟨1,e535⟩,⟨1,e590⟩,⟨1,e594⟩] [])) .stored) (.split e576 (.split e374 (.split e779 (.split e658 (.split e588 (.split e624 (.split e398 (.split e47 (.split e554 (.split e558 (.split e51 (.leaf [⟨1,e356⟩,⟨1,e529⟩,⟨4,e651⟩,⟨1,e714⟩] []) (.leaf [⟨1,e51⟩,⟨1,e61⟩,⟨1,e535⟩,⟨1,e626⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e48⟩,⟨1,e65⟩,⟨1,e558⟩,⟨1,e662⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e48⟩,⟨1,e61⟩,⟨1,e554⟩,⟨1,e654⟩,⟨1,e758⟩] [])) (.split e578 (.split e590 (.split e614 (.split e37 (.split e661 (.split e662 (.split e700 (.leaf [⟨1,e43⟩,⟨1,e60⟩,⟨1,e391⟩,⟨1,e533⟩,⟨1,e754⟩] []) (.leaf [⟨1,e44⟩,⟨1,e75⟩,⟨1,e474⟩,⟨1,e593⟩,⟨1,e700⟩] [])) (.leaf [⟨2,e46⟩,⟨1,e75⟩,⟨1,e463⟩,⟨1,e486⟩,⟨1,e511⟩,⟨1,e522⟩,⟨2,e662⟩,⟨2,e760⟩] [])) (.leaf [⟨1,e47⟩,⟨1,e61⟩,⟨1,e512⟩,⟨1,e661⟩,⟨1,e758⟩] [])) (.split e378 (.split e688 (.split e449 (.split e626 (.split e722 (.split e368 (.split e557 (.split e659 (.split e452 (.leaf [⟨1,e33⟩,⟨1,e416⟩,⟨1,e534⟩,⟨1,e593⟩,⟨1,e652⟩,⟨1,e734⟩] []) (.leaf [⟨1,e37⟩,⟨1,e46⟩,⟨1,e452⟩,⟨1,e582⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e47⟩,⟨1,e250⟩,⟨1,e487⟩,⟨1,e524⟩,⟨1,e659⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e47⟩,⟨1,e476⟩,⟨1,e557⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e61⟩,⟨1,e368⟩,⟨1,e618⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e47⟩,⟨1,e524⟩,⟨1,e665⟩,⟨1,e722⟩] [])) (.leaf [⟨1,e47⟩,⟨1,e61⟩,⟨1,e583⟩,⟨1,e626⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e47⟩,⟨1,e449⟩,⟨1,e524⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e61⟩,⟨1,e572⟩,⟨1,e630⟩,⟨1,e688⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e61⟩,⟨1,e378⟩,⟨1,e583⟩,⟨1,e758⟩] []))) (.leaf [⟨1,e51⟩,⟨1,e61⟩,⟨1,e595⟩,⟨1,e614⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e47⟩,⟨1,e65⟩,⟨1,e590⟩,⟨1,e619⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e47⟩,⟨1,e61⟩,⟨1,e578⟩,⟨1,e631⟩,⟨1,e758⟩] []))) (.leaf [⟨1,e66⟩,⟨1,e91⟩,⟨1,e398⟩,⟨1,e631⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e48⟩,⟨1,e61⟩,⟨1,e584⟩,⟨1,e624⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e48⟩,⟨1,e61⟩,⟨1,e588⟩,⟨1,e620⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e658⟩,⟨1,e758⟩] [⟨1,e592⟩,⟨1,e779⟩])) (.split e510 .stored (.leaf [⟨1,e48⟩,⟨1,e61⟩,⟨2,e510⟩,⟨1,e779⟩] []))) (.leaf [⟨1,e61⟩,⟨1,e92⟩,⟨1,e374⟩,⟨1,e667⟩,⟨1,e758⟩] [])) (.leaf [⟨1,e48⟩,⟨1,e61⟩,⟨2,e576⟩,⟨1,e758⟩] []))) (.split e755 (.split e456 .stored (.leaf [⟨1,e48⟩,⟨1,e266⟩,⟨1,e456⟩,⟨2,e592⟩] [])) (.leaf [⟨1,e48⟩,⟨1,e68⟩,⟨2,e592⟩,⟨1,e755⟩] [])))
private def table : List (Entry scheme) := [m33,m37,m43,m44,m46,m47,m48,m51,m52,m60,m61,m65,m66,m68,m75,m91,m92,m105,m190,m234,m250,m253,m258,m261,m266,m269,m292,m304,m310,m322,m328,m356,m360,m368,m374,m378,m389,m391,m398,m403,m410,m416,m428,m449,m452,m456,m463,m466,m474,m476,m486,m487,m510,m511,m512,m518,m522,m523,m524,m529,m533,m534,m535,m540,m554,m557,m558,m563,m570,m571,m572,m576,m578,m582,m583,m584,m588,m589,m590,m592,m593,m594,m595,m614,m618,m619,m620,m623,m624,m626,m629,m630,m631,m651,m652,m654,m658,m659,m661,m662,m665,m667,m688,m700,m714,m722,m734,m754,m755,m758,m760,m777,m779]
theorem region11 : Excludes (model scheme) [e466,e360] [e48,e61] := by
  refine verify_initial scheme table [⟨[e456,e755,e466,e360],[e592,e48,e61]⟩,⟨[e510,e374,e576,e592,e466,e360],[e779,e758,e48,e61]⟩,⟨[e758,e592,e466,e360],[e105,e48,e61]⟩] ?_ [e466,e360] [e48,e61] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact region5
    · exact region6
    · exact region10
  · decide +kernel

end MMSConjecture.SignBlockN37P18
