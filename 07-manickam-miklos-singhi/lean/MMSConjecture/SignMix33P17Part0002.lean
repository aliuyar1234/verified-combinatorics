import MMSConjecture.SignMix33P17Part0001
namespace MMSConjecture.SignMixN33P17
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e226 (.leaf [⟨1,e6⟩,⟨7,e12⟩,⟨1,e60⟩,⟨1,e76⟩,⟨1,e108⟩,⟨1,e238⟩,⟨1,e249⟩,⟨1,e251⟩,⟨2,e260⟩,⟨2,e263⟩] []) (.split e269 (.split e115 (.leaf [⟨2,e12⟩,⟨1,e118⟩,⟨1,e130⟩] []) (.leaf [⟨2,e12⟩,⟨1,e115⟩,⟨1,e238⟩] [])) (.split e11 (.split e117 (.leaf [⟨4,e12⟩,⟨2,e121⟩,⟨2,e198⟩,⟨1,e212⟩] []) (.leaf [⟨1,e13⟩,⟨1,e14⟩,⟨1,e117⟩,⟨1,e236⟩] [])) (.split e143 (.split e15 (.leaf [⟨2,e11⟩,⟨2,e16⟩,⟨2,e161⟩,⟨2,e170⟩,⟨1,e242⟩] []) .stored) (.leaf [⟨1,e11⟩,⟨1,e20⟩,⟨2,e143⟩] [])))))
private def table : List (Entry scheme) := [m6,m11,m12,m13,m14,m15,m16,m20,m60,m76,m108,m115,m117,m118,m121,m130,m143,m161,m170,m198,m212,m226,m236,m238,m242,m249,m251,m260,m263,m269]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e143],[e15,e11,e269,e226]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P17
