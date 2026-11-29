import MMSConjecture.SignMix35P12Part0002
namespace MMSConjecture.SignMixN35P12
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e97 (.split e111 (.split e161 .stored (.leaf [⟨1,e44⟩,⟨2,e161⟩,⟨1,e283⟩] [])) (.leaf [⟨1,e4⟩,⟨2,e111⟩,⟨1,e283⟩] [])) (.leaf [⟨1,e11⟩,⟨2,e97⟩,⟨1,e279⟩] []))
private def table : List (Entry scheme) := [m4,m11,m44,m97,m111,m161,m279,m283]
theorem region3 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e161,e111,e97],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region2
  · decide +kernel

end MMSConjecture.SignMixN35P12
