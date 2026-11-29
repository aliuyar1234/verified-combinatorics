import MMSConjecture.SignMix33P11Part0001
namespace MMSConjecture.SignMixN33P11
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e78 (.split e11 (.leaf [⟨2,e91⟩,⟨1,e99⟩,⟨1,e126⟩,⟨1,e151⟩] []) .stored) (.leaf [⟨2,e78⟩,⟨1,e107⟩,⟨1,e120⟩] []))
private def table : List (Entry scheme) := [m11,m78,m91,m99,m107,m120,m126,m151]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e78],[e11]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P11
