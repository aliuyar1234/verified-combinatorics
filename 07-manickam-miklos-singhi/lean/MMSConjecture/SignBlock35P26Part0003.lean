import MMSConjecture.SignBlock35P26Part0001
import MMSConjecture.SignBlock35P26Part0002
namespace MMSConjecture.SignBlockN35P26
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e94 (.split e147 (.split e297 (.split e84 (.split e187 (.leaf [⟨1,e68⟩,⟨1,e109⟩,⟨1,e120⟩,⟨1,e200⟩,⟨1,e226⟩] []) (.leaf [⟨1,e98⟩,⟨1,e112⟩,⟨1,e161⟩,⟨1,e187⟩] [])) (.leaf [⟨2,e84⟩,⟨1,e107⟩,⟨1,e167⟩,⟨1,e277⟩] [])) (.split e5 (.split e161 (.leaf [⟨1,e89⟩,⟨1,e108⟩,⟨1,e115⟩,⟨1,e172⟩,⟨1,e204⟩,⟨1,e219⟩] []) (.leaf [⟨1,e13⟩,⟨1,e121⟩,⟨1,e161⟩,⟨1,e202⟩,⟨1,e261⟩] [])) (.split e209 (.leaf [⟨4,e64⟩,⟨2,e81⟩,⟨3,e211⟩,⟨3,e297⟩] []) (.split e27 (.leaf [⟨2,e82⟩,⟨1,e114⟩,⟨1,e168⟩,⟨1,e186⟩,⟨1,e209⟩] []) .stored)))) (.leaf [⟨2,e13⟩,⟨3,e33⟩,⟨2,e131⟩,⟨8,e147⟩,⟨2,e233⟩,⟨2,e290⟩] [])) (.split e171 (.split e151 (.split e11 (.leaf [⟨2,e73⟩,⟨1,e90⟩,⟨2,e172⟩,⟨1,e252⟩] []) (.split e209 (.split e66 (.split e218 (.leaf [⟨1,e68⟩,⟨1,e82⟩,⟨1,e111⟩,⟨1,e239⟩,⟨1,e277⟩,⟨1,e279⟩] []) (.leaf [⟨1,e4⟩,⟨1,e85⟩,⟨1,e218⟩,⟨1,e256⟩,⟨1,e291⟩] [])) (.leaf [⟨1,e66⟩,⟨1,e80⟩,⟨1,e97⟩,⟨1,e262⟩,⟨1,e278⟩] [])) (.split e5 (.split e67 (.split e167 (.split e68 (.leaf [⟨3,e75⟩,⟨1,e173⟩,⟨2,e216⟩] []) (.leaf [⟨1,e68⟩,⟨1,e82⟩,⟨1,e114⟩,⟨2,e223⟩,⟨1,e225⟩] [])) (.leaf [⟨1,e19⟩,⟨1,e94⟩,⟨1,e167⟩,⟨1,e208⟩,⟨1,e279⟩] [])) (.leaf [⟨1,e25⟩,⟨2,e67⟩,⟨1,e86⟩,⟨1,e227⟩,⟨1,e256⟩] [⟨1,e5⟩])) (.split e280 (.leaf [⟨1,e61⟩,⟨1,e73⟩,⟨1,e78⟩,⟨1,e206⟩,⟨1,e298⟩] []) (.split e229 .stored (.split e59 (.split e66 (.split e137 (.split e245 (.split e279 (.leaf [⟨1,e64⟩,⟨2,e72⟩,⟨2,e193⟩,⟨1,e285⟩] []) (.leaf [⟨1,e4⟩,⟨1,e94⟩,⟨1,e209⟩,⟨1,e229⟩,⟨1,e279⟩] [])) (.split e9 (.split e84 (.split e4 (.leaf [⟨1,e24⟩,⟨1,e94⟩,⟨1,e173⟩,⟨1,e196⟩,⟨1,e237⟩] []) (.leaf [⟨1,e4⟩,⟨1,e94⟩,⟨1,e209⟩,⟨1,e229⟩,⟨1,e279⟩] [])) (.leaf [⟨2,e5⟩,⟨3,e84⟩,⟨1,e94⟩,⟨2,e229⟩,⟨1,e245⟩,⟨1,e268⟩] [⟨1,e9⟩])) (.split e190 (.split e1 (.split e96 (.split e173 (.leaf [⟨1,e4⟩,⟨1,e85⟩,⟨1,e224⟩,⟨1,e249⟩,⟨1,e280⟩] []) (.leaf [⟨1,e9⟩,⟨1,e94⟩,⟨1,e173⟩,⟨1,e229⟩,⟨1,e279⟩] [])) (.split e267 (.split e173 (.leaf [⟨1,e4⟩,⟨1,e79⟩,⟨1,e235⟩,⟨1,e250⟩,⟨1,e261⟩] []) (.leaf [⟨1,e86⟩,⟨1,e96⟩,⟨1,e115⟩,⟨1,e173⟩,⟨1,e229⟩] [])) (.leaf [⟨1,e5⟩,⟨1,e96⟩,⟨1,e209⟩,⟨1,e229⟩,⟨1,e267⟩] []))) (.split e279 (.split e155 (.split e173 (.leaf [⟨1,e68⟩,⟨1,e88⟩,⟨1,e93⟩,⟨1,e209⟩,⟨1,e235⟩] []) (.leaf [⟨1,e85⟩,⟨1,e92⟩,⟨1,e123⟩,⟨1,e173⟩,⟨1,e229⟩] [])) (.leaf [⟨1,e86⟩,⟨1,e97⟩,⟨1,e126⟩,⟨1,e155⟩,⟨1,e229⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e94⟩,⟨1,e209⟩,⟨1,e229⟩,⟨1,e279⟩] []))) (.split e170 (.split e68 (.split e297 (.leaf [⟨1,e77⟩,⟨1,e94⟩,⟨1,e105⟩,⟨1,e173⟩,⟨1,e229⟩] []) (.split e4 (.leaf [⟨1,e5⟩,⟨1,e126⟩,⟨1,e190⟩,⟨1,e230⟩,⟨1,e261⟩] []) (.leaf [⟨1,e4⟩,⟨1,e94⟩,⟨1,e190⟩,⟨1,e229⟩,⟨1,e297⟩] []))) (.leaf [⟨1,e68⟩,⟨1,e94⟩,⟨1,e190⟩,⟨1,e229⟩] [])) (.leaf [⟨2,e94⟩,⟨1,e170⟩,⟨1,e190⟩] []))))) (.leaf [⟨2,e94⟩,⟨1,e137⟩,⟨1,e229⟩] [])) (.leaf [⟨1,e66⟩,⟨2,e94⟩,⟨1,e209⟩,⟨1,e229⟩] [])) (.leaf [⟨1,e59⟩,⟨1,e94⟩,⟨1,e209⟩,⟨1,e229⟩] []))))))) (.leaf [⟨2,e94⟩,⟨2,e151⟩] [])) (.leaf [⟨1,e13⟩,⟨1,e94⟩,⟨2,e171⟩,⟨1,e275⟩] [])))
private def table : List (Entry scheme) := [m1,m4,m5,m9,m11,m13,m19,m24,m25,m27,m33,m59,m61,m64,m66,m67,m68,m72,m73,m75,m77,m78,m79,m80,m81,m82,m84,m85,m86,m88,m89,m90,m92,m93,m94,m96,m97,m98,m105,m107,m108,m109,m111,m112,m114,m115,m120,m121,m123,m126,m131,m137,m147,m151,m155,m161,m167,m168,m170,m171,m172,m173,m186,m187,m190,m193,m196,m200,m202,m204,m206,m208,m209,m211,m216,m218,m219,m223,m224,m225,m226,m227,m229,m230,m233,m235,m237,m239,m245,m249,m250,m252,m256,m261,m262,m267,m268,m275,m277,m278,m279,m280,m285,m290,m291,m297,m298]
theorem region3 : Excludes (model scheme) [] [e13] := by
  refine verify_initial scheme table [⟨[e229,e151,e171],[e280,e5,e209,e11,e94,e13]⟩,⟨[e147,e94],[e27,e209,e5,e297,e13]⟩] ?_ [] [e13] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact region1
    · exact region2
  · decide +kernel

end MMSConjecture.SignBlockN35P26
