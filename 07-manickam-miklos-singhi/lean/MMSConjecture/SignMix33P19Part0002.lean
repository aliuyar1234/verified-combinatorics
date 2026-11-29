import MMSConjecture.SignMix33P19Part0001
namespace MMSConjecture.SignMixN33P19
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e59 (.split e72 (.split e111 .stored (.leaf [⟨1,e47⟩,⟨1,e52⟩,⟨2,e111⟩] [])) (.split e109 (.split e141 (.split e49 (.leaf [⟨2,e50⟩,⟨1,e61⟩,⟨1,e66⟩,⟨1,e180⟩,⟨1,e183⟩] []) (.split e189 (.split e221 (.split e75 (.leaf [⟨1,e24⟩,⟨1,e49⟩,⟨2,e64⟩,⟨1,e235⟩] []) (.leaf [⟨1,e48⟩,⟨1,e49⟩,⟨1,e69⟩,⟨1,e72⟩,⟨1,e75⟩] [])) (.leaf [⟨1,e49⟩,⟨1,e50⟩,⟨1,e72⟩,⟨1,e221⟩] [])) (.leaf [⟨1,e49⟩,⟨1,e52⟩,⟨1,e72⟩,⟨1,e189⟩] []))) (.leaf [⟨1,e51⟩,⟨1,e52⟩,⟨1,e72⟩,⟨1,e141⟩] [])) (.leaf [⟨1,e51⟩,⟨1,e54⟩,⟨1,e72⟩,⟨1,e109⟩] []))) (.leaf [⟨2,e54⟩,⟨3,e59⟩] []))
private def table : List (Entry scheme) := [m24,m47,m48,m49,m50,m51,m52,m54,m59,m61,m64,m66,m69,m72,m75,m109,m111,m141,m180,m183,m189,m221,m235]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e111,e72,e59],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P19
