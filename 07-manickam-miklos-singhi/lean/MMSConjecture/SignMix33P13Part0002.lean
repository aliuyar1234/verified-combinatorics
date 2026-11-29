import MMSConjecture.SignMix33P13Part0001
namespace MMSConjecture.SignMixN33P13
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e285 (.split e295 (.split e286 .stored (.leaf [⟨1,e36⟩,⟨1,e76⟩,⟨2,e286⟩] [])) (.leaf [⟨1,e47⟩,⟨4,e295⟩] [])) (.leaf [⟨1,e33⟩,⟨1,e65⟩,⟨2,e285⟩] []))
private def table : List (Entry scheme) := [m33,m36,m47,m65,m76,m285,m286,m295]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e286,e295,e285],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P13
