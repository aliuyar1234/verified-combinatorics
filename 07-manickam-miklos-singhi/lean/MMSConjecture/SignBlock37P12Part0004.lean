import MMSConjecture.SignBlock37P12Part0003
namespace MMSConjecture.SignBlockN37P12
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e381 (.split e384 (.split e327 (.leaf [⟨1,e300⟩,⟨1,e406⟩,⟨1,e412⟩,⟨1,e415⟩,⟨1,e419⟩] []) (.split e394 .stored (.leaf [⟨1,e327⟩,⟨3,e394⟩] []))) (.leaf [⟨1,e49⟩,⟨1,e368⟩,⟨2,e384⟩] [])) (.leaf [⟨1,e118⟩,⟨1,e365⟩,⟨2,e381⟩] []))
private def table : List (Entry scheme) := [m49,m118,m300,m327,m365,m368,m381,m384,m394,m406,m412,m415,m419]
theorem region4 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e394,e384,e381],[e327]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region3
  · decide +kernel

end MMSConjecture.SignBlockN37P12
