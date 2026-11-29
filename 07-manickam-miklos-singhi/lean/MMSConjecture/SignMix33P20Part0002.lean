import MMSConjecture.SignMix33P20Part0001
namespace MMSConjecture.SignMixN33P20
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e143 (.split e195 .stored (.split e109 (.split e157 (.split e125 (.leaf [⟨2,e165⟩,⟨3,e195⟩,⟨1,e207⟩,⟨1,e210⟩,⟨1,e214⟩] []) (.split e229 (.leaf [⟨3,e111⟩,⟨3,e163⟩,⟨1,e214⟩] []) (.split e110 (.split e162 (.split e11 (.split e187 (.leaf [⟨1,e12⟩,⟨2,e111⟩,⟨2,e199⟩] []) (.leaf [⟨1,e17⟩,⟨1,e118⟩,⟨1,e123⟩,⟨1,e187⟩,⟨1,e218⟩] [])) (.split e178 (.split e124 (.split e119 (.leaf [⟨1,e1⟩,⟨1,e125⟩,⟨1,e185⟩,⟨1,e203⟩] []) (.leaf [⟨1,e8⟩,⟨1,e119⟩,⟨1,e196⟩,⟨1,e211⟩] [])) (.split e14 (.split e117 (.leaf [⟨1,e10⟩,⟨1,e118⟩,⟨1,e187⟩,⟨1,e218⟩] []) (.leaf [⟨1,e11⟩,⟨1,e116⟩,⟨1,e117⟩,⟨1,e195⟩,⟨1,e242⟩] [])) (.split e117 (.split e179 (.split e228 (.leaf [⟨2,e120⟩,⟨1,e125⟩,⟨1,e163⟩,⟨2,e191⟩,⟨1,e214⟩] []) (.split e115 (.split e205 (.leaf [⟨1,e2⟩,⟨1,e119⟩,⟨1,e124⟩,⟨1,e195⟩,⟨1,e212⟩] []) (.split e212 (.leaf [⟨1,e113⟩,⟨1,e120⟩,⟨1,e124⟩,⟨1,e164⟩,⟨1,e201⟩,⟨1,e227⟩,⟨1,e230⟩] []) (.split e118 (.split e186 (.split e122 (.leaf [⟨2,e124⟩,⟨1,e164⟩,⟨1,e184⟩,⟨1,e203⟩,⟨1,e210⟩] []) (.split e7 (.leaf [⟨1,e4⟩,⟨1,e119⟩,⟨1,e124⟩,⟨1,e188⟩,⟨1,e218⟩] []) (.leaf [⟨1,e7⟩,⟨1,e122⟩,⟨1,e195⟩,⟨1,e205⟩] []))) (.leaf [⟨1,e15⟩,⟨1,e124⟩,⟨1,e186⟩,⟨1,e205⟩] [])) (.leaf [⟨1,e14⟩,⟨1,e118⟩,⟨1,e195⟩,⟨1,e212⟩] [])))) (.leaf [⟨1,e14⟩,⟨1,e115⟩,⟨1,e195⟩,⟨1,e228⟩] []))) (.leaf [⟨1,e14⟩,⟨1,e124⟩,⟨2,e179⟩] [])) (.leaf [⟨1,e14⟩,⟨2,e117⟩,⟨2,e195⟩] [])))) (.leaf [⟨1,e11⟩,⟨1,e125⟩,⟨2,e178⟩] []))) (.leaf [⟨1,e125⟩,⟨1,e162⟩,⟨1,e195⟩,⟨1,e220⟩,⟨1,e229⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e110⟩,⟨1,e195⟩,⟨1,e229⟩] [])))) (.split e119 (.split e200 (.split e230 (.split e121 (.split e162 (.split e145 (.split e125 (.leaf [⟨1,e163⟩,⟨1,e185⟩,⟨1,e208⟩,⟨1,e218⟩] []) (.leaf [⟨1,e1⟩,⟨1,e125⟩,⟨1,e181⟩,⟨1,e211⟩] [])) (.leaf [⟨1,e145⟩,⟨1,e188⟩,⟨1,e219⟩] [])) (.leaf [⟨1,e162⟩,⟨1,e188⟩,⟨1,e219⟩,⟨1,e233⟩] [])) (.leaf [⟨1,e13⟩,⟨1,e121⟩,⟨1,e195⟩,⟨1,e205⟩] [])) (.leaf [⟨1,e157⟩,⟨2,e195⟩,⟨1,e230⟩] [])) (.leaf [⟨1,e157⟩,⟨1,e195⟩,⟨1,e200⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e119⟩,⟨1,e157⟩,⟨1,e195⟩] []))) (.leaf [⟨1,e37⟩,⟨2,e109⟩,⟨2,e195⟩] []))) (.leaf [⟨3,e143⟩] []))
private def table : List (Entry scheme) := [m1,m2,m4,m7,m8,m10,m11,m12,m13,m14,m15,m17,m37,m109,m110,m111,m113,m115,m116,m117,m118,m119,m120,m121,m122,m123,m124,m125,m143,m145,m157,m162,m163,m164,m165,m178,m179,m181,m184,m185,m186,m187,m188,m191,m195,m196,m199,m200,m201,m203,m205,m207,m208,m210,m211,m212,m214,m218,m219,m220,m227,m228,m229,m230,m233,m242]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e195,e143],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P20
