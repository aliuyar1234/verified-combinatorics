import MMSConjecture.SignMix33P21Part0001
namespace MMSConjecture.SignMixN33P21
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e152 (.split e180 (.split e148 (.split e165 .stored (.leaf [⟨3,e165⟩,⟨1,e209⟩,⟨1,e213⟩] [])) (.leaf [⟨1,e81⟩,⟨2,e148⟩,⟨1,e237⟩] [])) (.leaf [⟨1,e19⟩,⟨3,e180⟩] [])) (.leaf [⟨1,e101⟩,⟨3,e152⟩] []))
private def table : List (Entry scheme) := [m19,m81,m101,m148,m152,m165,m180,m209,m213,m237]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e165,e148,e180,e152],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P21
