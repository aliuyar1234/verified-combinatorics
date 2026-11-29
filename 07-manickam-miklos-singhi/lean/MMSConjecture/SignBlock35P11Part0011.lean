import MMSConjecture.SignBlock35P11Part0001
import MMSConjecture.SignBlock35P11Part0005
import MMSConjecture.SignBlock35P11Part0010
namespace MMSConjecture.SignBlockN35P11
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e538 (.split e551 (.split e583 (.split e587 .stored (.split e596 (.split e539 (.split e231 (.split e554 (.split e612 (.split e569 (.split e594 (.split e368 (.split e542 (.split e584 (.split e458 (.leaf [⟨2,e154⟩,⟨1,e173⟩,⟨1,e543⟩,⟨1,e616⟩] []) (.leaf [⟨1,e4⟩,⟨1,e175⟩,⟨1,e458⟩,⟨1,e559⟩,⟨1,e618⟩] [⟨1,e231⟩])) (.leaf [⟨1,e180⟩,⟨1,e184⟩,⟨1,e185⟩,⟨1,e204⟩,⟨2,e207⟩,⟨3,e573⟩,⟨3,e584⟩,⟨1,e587⟩] [])) (.leaf [⟨2,e5⟩,⟨1,e263⟩,⟨4,e542⟩,⟨1,e573⟩,⟨1,e619⟩] [])) (.leaf [⟨1,e180⟩,⟨1,e368⟩,⟨1,e462⟩,⟨1,e587⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e463⟩,⟨1,e587⟩,⟨1,e594⟩] [])) (.leaf [⟨1,e180⟩,⟨1,e218⟩,⟨1,e569⟩,⟨1,e587⟩] [])) (.split e541 (.split e564 (.split e309 (.split e569 (.split e91 (.split e427 (.split e558 (.split e599 (.leaf [⟨1,e2⟩,⟨1,e5⟩,⟨1,e83⟩,⟨1,e115⟩,⟨1,e178⟩,⟨2,e179⟩,⟨1,e182⟩,⟨3,e574⟩,⟨6,e612⟩] [⟨1,e231⟩]) (.leaf [⟨2,e6⟩,⟨1,e212⟩,⟨2,e587⟩,⟨2,e599⟩,⟨1,e613⟩] [])) (.split e101 (.split e115 (.leaf [⟨3,e6⟩,⟨1,e9⟩,⟨1,e206⟩,⟨1,e263⟩,⟨4,e558⟩,⟨4,e604⟩,⟨3,e612⟩] []) (.leaf [⟨1,e115⟩,⟨1,e180⟩,⟨1,e558⟩,⟨1,e612⟩] [])) (.leaf [⟨1,e101⟩,⟨1,e194⟩,⟨1,e558⟩,⟨1,e612⟩] []))) (.leaf [⟨1,e181⟩,⟨1,e189⟩,⟨1,e208⟩,⟨2,e427⟩,⟨2,e587⟩,⟨1,e612⟩] [])) (.leaf [⟨1,e91⟩,⟨1,e612⟩] [⟨1,e583⟩,⟨1,e231⟩])) (.leaf [⟨1,e189⟩,⟨1,e210⟩,⟨1,e569⟩,⟨1,e587⟩] [])) (.leaf [⟨1,e239⟩,⟨1,e309⟩,⟨1,e587⟩,⟨1,e612⟩] [])) (.leaf [⟨1,e190⟩,⟨1,e191⟩,⟨1,e210⟩,⟨1,e267⟩,⟨2,e564⟩,⟨1,e587⟩,⟨1,e612⟩] [])) (.leaf [⟨2,e17⟩,⟨1,e191⟩,⟨3,e541⟩,⟨2,e612⟩] []))) (.leaf [⟨1,e190⟩,⟨1,e239⟩,⟨1,e554⟩,⟨1,e587⟩] [])) (.split e554 .stored (.leaf [⟨1,e192⟩,⟨1,e231⟩,⟨1,e554⟩,⟨1,e587⟩] []))) (.leaf [⟨1,e214⟩,⟨1,e239⟩,⟨1,e539⟩,⟨1,e587⟩] [])) (.leaf [⟨1,e19⟩,⟨1,e587⟩,⟨2,e596⟩] []))) (.split e374 (.split e596 .stored (.leaf [⟨1,e19⟩,⟨1,e33⟩,⟨1,e36⟩,⟨1,e149⟩,⟨2,e583⟩,⟨6,e596⟩] [])) (.leaf [⟨1,e199⟩,⟨2,e374⟩,⟨1,e583⟩] []))) (.leaf [⟨1,e199⟩,⟨1,e248⟩,⟨2,e551⟩] [])) (.leaf [⟨1,e240⟩,⟨1,e273⟩,⟨2,e538⟩] []))
private def table : List (Entry scheme) := [m2,m4,m5,m6,m9,m17,m19,m33,m36,m83,m91,m101,m115,m149,m154,m173,m175,m178,m179,m180,m181,m182,m184,m185,m189,m190,m191,m192,m194,m199,m204,m206,m207,m208,m210,m212,m214,m218,m231,m239,m240,m248,m263,m267,m273,m309,m368,m374,m427,m458,m462,m463,m538,m539,m541,m542,m543,m551,m554,m558,m559,m564,m569,m573,m574,m583,m584,m587,m594,m596,m599,m604,m612,m613,m616,m618,m619]
theorem region11 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e596,e374,e551,e538],[e583]⟩,⟨[e554,e539,e596,e583,e551,e538],[e231,e587]⟩,⟨[e587,e583,e551,e538],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact region1
    · exact region5
    · exact region10
  · decide +kernel

end MMSConjecture.SignBlockN35P11
