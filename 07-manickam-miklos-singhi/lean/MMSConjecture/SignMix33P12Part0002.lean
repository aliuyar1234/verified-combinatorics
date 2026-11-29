import MMSConjecture.SignMix33P12Part0001
namespace MMSConjecture.SignMixN33P12
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e115 .stored (.leaf [⟨1,e67⟩,⟨1,e79⟩,⟨2,e115⟩] []))
private def table : List (Entry scheme) := [m67,m79,m115]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e115],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P12
