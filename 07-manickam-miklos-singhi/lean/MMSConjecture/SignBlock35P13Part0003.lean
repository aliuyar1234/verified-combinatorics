import MMSConjecture.SignBlock35P13Part0002
namespace MMSConjecture.SignBlockN35P13
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e368 (.split e352 .stored (.leaf [⟨1,e20⟩,⟨3,e352⟩] [])) (.leaf [⟨1,e196⟩,⟨3,e368⟩] []))
private def table : List (Entry scheme) := [m20,m196,m352,m368]
theorem region3 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e352,e368],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region2
  · decide +kernel

end MMSConjecture.SignBlockN35P13
