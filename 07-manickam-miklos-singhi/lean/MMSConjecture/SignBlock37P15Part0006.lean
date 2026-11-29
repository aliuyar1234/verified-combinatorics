import MMSConjecture.SignBlock37P15Part0005
namespace MMSConjecture.SignBlockN37P15
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e424 (.split e408 .stored (.leaf [⟨1,e20⟩,⟨3,e408⟩] [])) (.leaf [⟨1,e191⟩,⟨1,e237⟩,⟨2,e424⟩,⟨1,e608⟩] []))
private def table : List (Entry scheme) := [m20,m191,m237,m408,m424,m608]
theorem region6 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e408,e424],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region5
  · decide +kernel

end MMSConjecture.SignBlockN37P15
