import MMSConjecture.SignBlock37P18Part0011
import MMSConjecture.SignBlock37P18Part0012
import MMSConjecture.SignBlock37P18Part0013
import MMSConjecture.SignBlock37P18Part0014
namespace MMSConjecture.SignBlockN37P18
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e61 (.split e52 (.split e680 (.split e703 (.split e75 (.split e178 (.split e392 (.split e53 (.leaf [⟨1,e181⟩,⟨1,e446⟩,⟨1,e462⟩,⟨3,e591⟩] []) (.leaf [⟨1,e53⟩,⟨1,e237⟩,⟨1,e523⟩,⟨1,e593⟩,⟨1,e612⟩] [])) (.leaf [⟨1,e66⟩,⟨1,e261⟩,⟨1,e392⟩,⟨1,e589⟩,⟨1,e629⟩] [])) (.leaf [⟨1,e77⟩,⟨1,e178⟩,⟨1,e488⟩,⟨1,e629⟩,⟨1,e637⟩] [])) (.split e708 (.split e726 (.split e170 (.split e740 (.split e203 (.split e487 (.leaf [⟨1,e193⟩,⟨1,e458⟩,⟨1,e508⟩,⟨2,e515⟩,⟨1,e567⟩] []) (.leaf [⟨1,e53⟩,⟨1,e279⟩,⟨1,e487⟩,⟨1,e522⟩,⟨1,e623⟩] [])) (.leaf [⟨1,e75⟩,⟨1,e203⟩,⟨1,e488⟩,⟨1,e570⟩,⟨1,e613⟩] [])) (.leaf [⟨1,e56⟩,⟨1,e75⟩,⟨1,e589⟩,⟨1,e606⟩,⟨1,e740⟩] [])) (.leaf [⟨1,e75⟩,⟨1,e170⟩,⟨1,e582⟩,⟨1,e629⟩,⟨1,e648⟩] [])) (.leaf [⟨1,e58⟩,⟨1,e75⟩,⟨1,e625⟩,⟨1,e629⟩,⟨1,e726⟩] [])) (.leaf [⟨1,e70⟩,⟨1,e75⟩,⟨1,e590⟩,⟨1,e618⟩,⟨1,e708⟩] []))) (.leaf [⟨1,e64⟩,⟨2,e70⟩,⟨2,e77⟩,⟨1,e91⟩,⟨1,e120⟩,⟨1,e536⟩,⟨1,e572⟩,⟨1,e583⟩,⟨1,e642⟩,⟨3,e703⟩] [])) (.leaf [⟨1,e81⟩,⟨1,e91⟩,⟨1,e619⟩,⟨1,e626⟩,⟨1,e680⟩] [])) (.split e225 (.split e90 (.split e120 (.leaf [⟨1,e51⟩,⟨1,e285⟩,⟨1,e440⟩,⟨1,e529⟩,⟨1,e653⟩] []) (.split e47 (.split e759 (.split e356 (.split e457 (.leaf [⟨1,e49⟩,⟨1,e204⟩,⟨1,e285⟩,⟨2,e487⟩,⟨1,e500⟩,⟨1,e534⟩,⟨2,e623⟩,⟨2,e652⟩] []) (.leaf [⟨1,e49⟩,⟨1,e286⟩,⟨1,e457⟩,⟨1,e546⟩,⟨1,e629⟩] [])) (.leaf [⟨1,e66⟩,⟨3,e106⟩,⟨1,e120⟩,⟨1,e234⟩,⟨1,e281⟩,⟨1,e292⟩,⟨1,e304⟩,⟨4,e356⟩,⟨2,e487⟩,⟨2,e577⟩,⟨2,e648⟩] [])) (.leaf [⟨1,e52⟩,⟨1,e106⟩,⟨1,e464⟩,⟨1,e594⟩,⟨1,e759⟩] [])) (.split e775 (.split e378 (.split e434 (.split e623 (.leaf [⟨2,e47⟩,⟨1,e262⟩,⟨1,e291⟩,⟨1,e452⟩,⟨1,e482⟩,⟨1,e511⟩,⟨1,e577⟩,⟨2,e653⟩] []) (.leaf [⟨1,e47⟩,⟨1,e292⟩,⟨1,e476⟩,⟨1,e523⟩,⟨1,e623⟩] [])) (.leaf [⟨3,e47⟩,⟨1,e120⟩,⟨2,e299⟩,⟨1,e310⟩,⟨3,e434⟩,⟨3,e535⟩,⟨1,e665⟩] [])) (.leaf [⟨1,e120⟩,⟨1,e287⟩,⟨2,e378⟩,⟨1,e542⟩] [])) (.leaf [⟨1,e47⟩,⟨1,e95⟩,⟨1,e488⟩,⟨1,e535⟩,⟨1,e775⟩] [])))) .stored) (.split e539 .stored (.leaf [⟨1,e52⟩,⟨1,e225⟩,⟨2,e539⟩,⟨1,e620⟩] [])))) (.split e48 (.split e697 (.split e55 (.split e704 (.split e386 (.split e178 (.split e56 (.split e199 (.split e59 (.leaf [⟨1,e206⟩,⟨1,e471⟩,⟨2,e492⟩,⟨2,e496⟩] []) (.leaf [⟨1,e59⟩,⟨1,e255⟩,⟨1,e474⟩,⟨1,e580⟩,⟨1,e587⟩] [])) (.leaf [⟨1,e61⟩,⟨1,e199⟩,⟨1,e542⟩,⟨1,e570⟩,⟨1,e628⟩] [])) (.split e471 (.split e735 (.split e519 (.split e392 (.split e202 (.split e748 (.split e200 (.leaf [⟨1,e56⟩,⟨1,e285⟩,⟨1,e463⟩,⟨1,e510⟩,⟨1,e646⟩] []) (.leaf [⟨1,e61⟩,⟨1,e200⟩,⟨1,e523⟩,⟨1,e588⟩,⟨1,e628⟩] [])) (.leaf [⟨1,e56⟩,⟨1,e62⟩,⟨1,e613⟩,⟨1,e652⟩,⟨1,e748⟩] [])) (.leaf [⟨1,e61⟩,⟨1,e202⟩,⟨1,e546⟩,⟨1,e571⟩,⟨1,e614⟩] [])) (.leaf [⟨1,e61⟩,⟨1,e268⟩,⟨1,e392⟩,⟨1,e582⟩,⟨1,e625⟩] [])) (.leaf [⟨1,e56⟩,⟨1,e240⟩,⟨2,e519⟩,⟨1,e625⟩] [])) (.leaf [⟨1,e56⟩,⟨1,e105⟩,⟨1,e547⟩,⟨1,e594⟩,⟨1,e735⟩] [])) (.leaf [⟨1,e56⟩,⟨1,e276⟩,⟨2,e471⟩,⟨1,e649⟩] []))) (.leaf [⟨1,e61⟩,⟨1,e178⟩,⟨1,e547⟩,⟨1,e618⟩,⟨1,e626⟩] [])) (.leaf [⟨1,e61⟩,⟨1,e286⟩,⟨1,e386⟩,⟨1,e547⟩,⟨1,e594⟩] [])) (.leaf [⟨2,e61⟩,⟨1,e583⟩,⟨1,e650⟩,⟨1,e704⟩] [])) (.split e513 .stored (.leaf [⟨1,e55⟩,⟨1,e242⟩,⟨3,e513⟩] []))) (.leaf [⟨2,e61⟩,⟨1,e620⟩,⟨1,e631⟩,⟨1,e697⟩] [])) (.split e466 .stored (.leaf [⟨1,e48⟩,⟨1,e284⟩,⟨3,e466⟩] []))))
private def table : List (Entry scheme) := [m47,m48,m49,m51,m52,m53,m55,m56,m58,m59,m61,m62,m64,m66,m70,m75,m77,m81,m90,m91,m95,m105,m106,m120,m170,m178,m181,m193,m199,m200,m202,m203,m204,m206,m225,m234,m237,m240,m242,m255,m261,m262,m268,m276,m279,m281,m284,m285,m286,m287,m291,m292,m299,m304,m310,m356,m360,m378,m386,m392,m434,m440,m446,m452,m457,m458,m462,m463,m464,m466,m471,m474,m476,m482,m487,m488,m492,m496,m500,m508,m510,m511,m513,m515,m519,m522,m523,m529,m534,m535,m536,m539,m542,m546,m547,m567,m570,m571,m572,m577,m580,m582,m583,m587,m588,m589,m590,m591,m593,m594,m606,m612,m613,m614,m618,m619,m620,m623,m625,m626,m628,m629,m631,m637,m642,m646,m648,m649,m650,m652,m653,m665,m680,m697,m703,m704,m708,m726,m735,m740,m748,m759,m775]
theorem region15 : Excludes (model scheme) [e360] [] := by
  refine verify_initial scheme table [⟨[e466,e360],[e48,e61]⟩,⟨[e513,e697,e48,e360],[e55,e61]⟩,⟨[e539,e61,e360],[e225,e52]⟩,⟨[e225,e61,e360],[e90,e52]⟩] ?_ [e360] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact region11
    · exact region12
    · exact region13
    · exact region14
  · decide +kernel

end MMSConjecture.SignBlockN37P18
