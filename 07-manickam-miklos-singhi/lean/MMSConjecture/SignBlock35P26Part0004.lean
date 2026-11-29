import MMSConjecture.SignBlock35P26Part0003
namespace MMSConjecture.SignBlockN35P26
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e13 (.split e60 (.split e153 (.split e55 (.split e168 (.split e145 (.split e66 (.split e53 (.split e137 (.split e158 (.split e65 (.leaf [⟨1,e5⟩,⟨1,e120⟩,⟨1,e191⟩,⟨1,e237⟩,⟨1,e253⟩] []) (.leaf [⟨1,e65⟩,⟨1,e100⟩,⟨1,e197⟩,⟨1,e259⟩,⟨1,e261⟩] [])) (.leaf [⟨1,e98⟩,⟨1,e112⟩,⟨1,e158⟩,⟨1,e208⟩,⟨1,e279⟩] [])) (.leaf [⟨1,e98⟩,⟨1,e112⟩,⟨1,e137⟩,⟨1,e277⟩,⟨1,e291⟩] [])) (.leaf [⟨1,e27⟩,⟨2,e53⟩,⟨1,e254⟩,⟨1,e289⟩,⟨1,e291⟩] [⟨1,e13⟩])) (.leaf [⟨2,e66⟩,⟨1,e107⟩,⟨1,e232⟩,⟨1,e260⟩] [])) (.leaf [⟨1,e98⟩,⟨1,e121⟩,⟨2,e145⟩] [])) (.leaf [⟨1,e110⟩,⟨1,e121⟩,⟨2,e168⟩,⟨1,e227⟩] [])) (.leaf [⟨2,e55⟩,⟨1,e238⟩,⟨1,e272⟩] [])) (.leaf [⟨1,e39⟩,⟨1,e101⟩,⟨2,e153⟩,⟨1,e260⟩] [])) (.leaf [⟨2,e60⟩,⟨1,e101⟩,⟨1,e238⟩,⟨1,e278⟩] [])) .stored)
private def table : List (Entry scheme) := [m5,m13,m27,m39,m53,m55,m60,m65,m66,m98,m100,m101,m107,m110,m112,m120,m121,m137,m145,m153,m158,m168,m191,m197,m208,m227,m232,m237,m238,m253,m254,m259,m260,m261,m272,m277,m278,m279,m289,m291]
theorem region4 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[],[e13]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region3
  · decide +kernel

end MMSConjecture.SignBlockN35P26
