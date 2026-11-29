import MMSConjecture.SignBlock37P22Part0001
namespace MMSConjecture.SignBlockN37P22
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e90 (.split e77 (.split e106 (.leaf [⟨3,e78⟩,⟨1,e94⟩,⟨1,e108⟩,⟨1,e118⟩] []) (.leaf [⟨1,e83⟩,⟨1,e95⟩,⟨1,e106⟩,⟨1,e123⟩] [])) .stored) (.leaf [⟨1,e83⟩,⟨3,e90⟩] []))
private def table : List (Entry scheme) := [m77,m78,m83,m90,m94,m95,m106,m108,m118,m123]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e90],[e77]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignBlockN37P22
