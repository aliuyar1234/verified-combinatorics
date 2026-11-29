import MMSConjecture.SignMix33P22Part0001
namespace MMSConjecture.SignMixN33P22
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e81 (.split e136 .stored (.split e82 (.split e12 (.split e180 (.split e90 (.split e6 (.split e195 (.leaf [⟨1,e23⟩,⟨1,e98⟩,⟨1,e117⟩,⟨1,e146⟩] []) (.leaf [⟨1,e99⟩,⟨1,e122⟩,⟨1,e133⟩,⟨1,e151⟩,⟨1,e195⟩] [])) (.split e120 (.split e83 (.split e145 (.split e190 (.split e112 (.leaf [⟨1,e31⟩,⟨1,e40⟩,⟨1,e94⟩,⟨1,e98⟩,⟨1,e109⟩,⟨1,e122⟩,⟨1,e133⟩,⟨1,e136⟩] []) (.leaf [⟨1,e32⟩,⟨1,e99⟩,⟨1,e112⟩,⟨1,e136⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e118⟩,⟨1,e136⟩,⟨1,e190⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e123⟩,⟨1,e137⟩,⟨1,e145⟩] [])) (.leaf [⟨1,e61⟩,⟨2,e83⟩,⟨1,e136⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e120⟩,⟨1,e136⟩,⟨1,e148⟩] []))) (.leaf [⟨1,e27⟩,⟨2,e90⟩,⟨1,e134⟩] [])) (.leaf [⟨1,e123⟩,⟨1,e134⟩,⟨1,e136⟩,⟨1,e162⟩,⟨1,e180⟩] [])) (.split e89 (.split e180 (.split e9 (.leaf [⟨1,e21⟩,⟨1,e99⟩,⟨1,e113⟩,⟨1,e150⟩] []) (.split e110 (.split e183 (.split e124 (.leaf [⟨1,e0⟩,⟨3,e125⟩,⟨1,e185⟩] []) (.split e149 (.leaf [⟨1,e97⟩,⟨3,e121⟩,⟨1,e140⟩,⟨1,e195⟩] []) (.split e97 (.split e8 (.leaf [⟨1,e99⟩,⟨1,e111⟩,⟨2,e126⟩,⟨1,e145⟩,⟨1,e189⟩] []) (.split e170 (.split e1 (.split e3 (.leaf [⟨1,e20⟩,⟨1,e99⟩,⟨2,e107⟩,⟨1,e192⟩] []) (.leaf [⟨1,e3⟩,⟨1,e118⟩,⟨1,e132⟩,⟨1,e156⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e123⟩,⟨1,e136⟩,⟨1,e149⟩] [])) (.split e106 (.split e148 (.leaf [⟨1,e2⟩,⟨1,e122⟩,⟨1,e141⟩,⟨1,e149⟩,⟨1,e195⟩] []) (.split e1 (.split e120 (.split e185 (.split e123 (.leaf [⟨1,e2⟩,⟨1,e124⟩,⟨2,e136⟩,⟨1,e190⟩] []) (.split e145 (.split e107 (.split e190 (.split e114 (.leaf [⟨1,e98⟩,⟨2,e117⟩,⟨2,e150⟩,⟨1,e192⟩] []) (.split e155 (.split e3 (.leaf [⟨1,e93⟩,⟨3,e111⟩,⟨1,e170⟩,⟨1,e188⟩] []) (.leaf [⟨1,e3⟩,⟨1,e122⟩,⟨1,e136⟩,⟨1,e148⟩] [])) (.leaf [⟨1,e7⟩,⟨1,e114⟩,⟨1,e136⟩,⟨1,e155⟩] []))) (.leaf [⟨1,e8⟩,⟨1,e123⟩,⟨1,e136⟩,⟨1,e170⟩,⟨1,e190⟩] [])) (.leaf [⟨1,e6⟩,⟨2,e107⟩,⟨1,e170⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e123⟩,⟨1,e136⟩,⟨1,e145⟩] []))) (.leaf [⟨1,e8⟩,⟨1,e136⟩,⟨1,e148⟩,⟨1,e170⟩,⟨1,e185⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e120⟩,⟨1,e136⟩,⟨1,e148⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e124⟩,⟨1,e136⟩,⟨1,e148⟩] []))) (.leaf [⟨1,e8⟩,⟨2,e106⟩,⟨1,e170⟩] [])))) (.leaf [⟨1,e12⟩,⟨1,e97⟩,⟨1,e136⟩,⟨1,e149⟩] [])))) (.leaf [⟨1,e9⟩,⟨1,e136⟩,⟨1,e157⟩,⟨1,e183⟩] [])) (.leaf [⟨1,e9⟩,⟨3,e110⟩] []))) (.leaf [⟨1,e12⟩,⟨1,e136⟩,⟨2,e157⟩,⟨1,e180⟩] [])) (.leaf [⟨1,e12⟩,⟨1,e89⟩,⟨2,e136⟩] []))) (.leaf [⟨1,e62⟩,⟨2,e82⟩,⟨1,e136⟩] []))) (.leaf [⟨1,e53⟩,⟨3,e81⟩] []))
private def table : List (Entry scheme) := [m0,m1,m2,m3,m6,m7,m8,m9,m12,m20,m21,m23,m27,m31,m32,m40,m53,m61,m62,m81,m82,m83,m89,m90,m93,m94,m97,m98,m99,m106,m107,m109,m110,m111,m112,m113,m114,m117,m118,m120,m121,m122,m123,m124,m125,m126,m132,m133,m134,m136,m137,m140,m141,m145,m146,m148,m149,m150,m151,m155,m156,m157,m162,m170,m180,m183,m185,m188,m189,m190,m192,m195]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e136,e81],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P22
