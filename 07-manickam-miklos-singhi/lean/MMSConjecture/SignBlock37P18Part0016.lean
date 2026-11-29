import MMSConjecture.SignBlock37P18Part0015
namespace MMSConjecture.SignBlockN37P18
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e360 .stored (.leaf [⟨1,e323⟩,⟨3,e360⟩] []))
private def table : List (Entry scheme) := [m323,m360]
theorem region16 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e360],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region15
  · decide +kernel

end MMSConjecture.SignBlockN37P18
