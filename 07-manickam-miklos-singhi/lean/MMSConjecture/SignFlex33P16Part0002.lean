import MMSConjecture.SignFlex33P16Part0001
namespace MMSConjecture.SignFlexN33P16
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e149 (.split e161 (.split e142 (.leaf [⟨1,e124⟩,⟨1,e126⟩,⟨1,e150⟩,⟨1,e230⟩,⟨1,e231⟩] []) (.split e123 (.split e128 (.leaf [⟨1,e13⟩,⟨1,e22⟩,⟨1,e133⟩,⟨2,e135⟩,⟨1,e150⟩,⟨1,e190⟩,⟨1,e211⟩,⟨1,e228⟩] []) (.split e169 (.split e32 (.split e151 (.leaf [⟨4,e121⟩,⟨2,e135⟩,⟨2,e188⟩,⟨3,e225⟩] []) (.leaf [⟨2,e125⟩,⟨2,e133⟩,⟨2,e139⟩,⟨2,e151⟩,⟨1,e231⟩] [])) (.split e162 (.split e64 (.leaf [⟨3,e121⟩,⟨4,e128⟩,⟨5,e151⟩,⟨2,e173⟩,⟨2,e187⟩,⟨2,e226⟩,⟨4,e228⟩] []) (.split e133 (.leaf [⟨3,e128⟩,⟨1,e150⟩,⟨8,e151⟩,⟨2,e175⟩,⟨1,e184⟩,⟨7,e195⟩] []) (.split e179 (.split e152 (.leaf [⟨1,e122⟩,⟨1,e124⟩,⟨3,e132⟩,⟨1,e150⟩,⟨1,e192⟩,⟨1,e219⟩,⟨2,e226⟩,⟨1,e228⟩] []) (.split e182 (.split e126 (.split e129 (.split e173 (.split e125 (.leaf [⟨4,e128⟩,⟨1,e130⟩,⟨4,e132⟩,⟨3,e152⟩,⟨8,e186⟩,⟨2,e205⟩] []) (.split e151 (.leaf [⟨2,e124⟩,⟨2,e135⟩,⟨2,e150⟩,⟨1,e203⟩,⟨2,e209⟩,⟨2,e225⟩] []) (.leaf [⟨1,e125⟩,⟨1,e133⟩,⟨1,e142⟩,⟨1,e151⟩] []))) (.leaf [⟨1,e64⟩,⟨1,e128⟩,⟨1,e152⟩,⟨1,e173⟩] [])) (.leaf [⟨1,e128⟩,⟨1,e129⟩,⟨1,e142⟩,⟨1,e152⟩] [])) (.leaf [⟨1,e126⟩,⟨1,e131⟩,⟨1,e142⟩,⟨1,e152⟩] [])) (.leaf [⟨1,e32⟩,⟨1,e128⟩,⟨1,e152⟩,⟨1,e182⟩] []))) (.leaf [⟨1,e128⟩,⟨1,e133⟩,⟨2,e179⟩] [])))) (.leaf [⟨1,e32⟩,⟨1,e136⟩,⟨1,e153⟩,⟨1,e162⟩] []))) (.leaf [⟨1,e128⟩,⟨1,e136⟩,⟨2,e169⟩] []))) (.leaf [⟨2,e123⟩,⟨1,e142⟩,⟨1,e153⟩] []))) (.leaf [⟨1,e134⟩,⟨2,e136⟩,⟨1,e153⟩,⟨3,e161⟩] [])) (.split e123 (.split e199 (.split e36 (.split e172 (.split e127 (.leaf [⟨1,e44⟩,⟨1,e128⟩,⟨1,e148⟩,⟨1,e223⟩] []) (.leaf [⟨1,e127⟩,⟨1,e131⟩,⟨1,e141⟩,⟨1,e151⟩] [])) (.leaf [⟨1,e20⟩,⟨1,e136⟩,⟨2,e172⟩] [⟨1,e36⟩])) .stored) (.leaf [⟨1,e137⟩,⟨1,e149⟩,⟨2,e199⟩] [])) (.leaf [⟨2,e123⟩,⟨1,e147⟩,⟨1,e149⟩] [])))
private def table : List (Entry scheme) := [m13,m20,m22,m32,m36,m44,m64,m121,m122,m123,m124,m125,m126,m127,m128,m129,m130,m131,m132,m133,m134,m135,m136,m137,m139,m141,m142,m147,m148,m149,m150,m151,m152,m153,m161,m162,m169,m172,m173,m175,m179,m182,m184,m186,m187,m188,m190,m192,m195,m199,m203,m205,m209,m211,m219,m223,m225,m226,m228,m230,m231]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e199,e123],[e36,e149]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignFlexN33P16
