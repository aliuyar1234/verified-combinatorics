import MMSConjecture.SignBlock35P19Part0001
import MMSConjecture.SignBlock35P19Part0002
import MMSConjecture.SignBlock35P19Part0003
import MMSConjecture.SignBlock35P19Part0005
namespace MMSConjecture.SignBlockN35P19
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e171 .stored (.split e1172 (.split e1228 (.split e349 (.split e1115 (.split e1027 (.split e363 (.split e1147 (.leaf [⟨9,e130⟩,⟨9,e170⟩,⟨2,e199⟩,⟨5,e353⟩,⟨11,e366⟩,⟨14,e372⟩,⟨6,e377⟩,⟨11,e1126⟩,⟨18,e1174⟩,⟨22,e1180⟩,⟨3,e1186⟩,⟨31,e1192⟩,⟨13,e1251⟩,⟨6,e1265⟩,⟨6,e1270⟩,⟨6,e1271⟩] []) (.leaf [⟨1,e171⟩,⟨1,e282⟩,⟨1,e1147⟩,⟨1,e1252⟩,⟨1,e1267⟩] [])) (.split e1094 (.split e1116 (.split e1251 (.split e1256 (.leaf [⟨1,e353⟩,⟨1,e441⟩,⟨1,e1153⟩,⟨1,e1173⟩,⟨1,e1192⟩,⟨1,e1266⟩] []) (.leaf [⟨1,e221⟩,⟨1,e356⟩,⟨1,e363⟩,⟨1,e421⟩,⟨1,e1154⟩,⟨1,e1174⟩,⟨2,e1256⟩] [])) (.split e1139 (.split e1154 (.leaf [⟨1,e165⟩,⟨1,e353⟩,⟨2,e363⟩,⟨2,e1180⟩,⟨3,e1192⟩,⟨2,e1248⟩] []) (.leaf [⟨1,e187⟩,⟨1,e1154⟩,⟨1,e1187⟩,⟨1,e1251⟩,⟨1,e1272⟩] [])) (.leaf [⟨1,e149⟩,⟨1,e172⟩,⟨1,e214⟩,⟨2,e291⟩,⟨3,e1139⟩,⟨3,e1251⟩,⟨1,e1268⟩,⟨2,e1274⟩] []))) (.leaf [⟨1,e363⟩,⟨1,e402⟩,⟨2,e1116⟩,⟨1,e1182⟩] [])) (.leaf [⟨1,e171⟩,⟨1,e363⟩,⟨1,e1094⟩,⟨1,e1175⟩,⟨1,e1268⟩] []))) (.leaf [⟨2,e377⟩,⟨1,e382⟩,⟨1,e443⟩,⟨4,e1027⟩,⟨2,e1194⟩,⟨1,e1268⟩,⟨1,e1274⟩] [])) (.leaf [⟨2,e1115⟩] [⟨1,e349⟩])) (.split e1145 .stored (.leaf [⟨1,e349⟩,⟨1,e444⟩,⟨2,e1145⟩] []))) .stored) (.split e1223 (.split e349 (.split e1061 .stored (.leaf [⟨1,e386⟩,⟨2,e1061⟩,⟨1,e1172⟩] [])) (.split e358 (.split e1147 (.split e1154 (.split e1059 (.split e383 (.split e377 (.split e162 (.split e1184 (.leaf [⟨2,e364⟩,⟨2,e973⟩,⟨3,e1124⟩,⟨1,e1159⟩,⟨2,e1171⟩,⟨2,e1261⟩] []) (.leaf [⟨1,e354⟩,⟨1,e386⟩,⟨1,e1172⟩,⟨1,e1184⟩,⟨1,e1275⟩] [])) (.split e344 (.split e1184 (.leaf [⟨1,e368⟩,⟨1,e906⟩,⟨1,e1123⟩,⟨1,e1160⟩,⟨1,e1185⟩,⟨1,e1243⟩] []) (.leaf [⟨1,e349⟩,⟨1,e392⟩,⟨1,e1172⟩,⟨1,e1184⟩,⟨1,e1275⟩] [])) (.split e1178 (.split e386 (.leaf [⟨1,e387⟩,⟨2,e1034⟩,⟨2,e1093⟩,⟨1,e1169⟩,⟨1,e1237⟩] []) (.leaf [⟨1,e344⟩,⟨1,e386⟩,⟨1,e1172⟩,⟨1,e1187⟩,⟨1,e1275⟩] [])) (.leaf [⟨1,e344⟩,⟨1,e398⟩,⟨1,e1172⟩,⟨1,e1178⟩] [])))) (.leaf [⟨1,e349⟩,⟨1,e377⟩,⟨2,e1172⟩,⟨1,e1276⟩] [])) (.split e1260 (.split e1177 (.split e1180 (.leaf [⟨1,e341⟩,⟨1,e375⟩,⟨1,e1172⟩,⟨1,e1186⟩,⟨1,e1192⟩,⟨1,e1268⟩] []) (.leaf [⟨1,e349⟩,⟨1,e378⟩,⟨1,e1172⟩,⟨1,e1180⟩] [])) (.leaf [⟨1,e353⟩,⟨1,e383⟩,⟨1,e1172⟩,⟨1,e1177⟩] [])) (.leaf [⟨1,e349⟩,⟨1,e383⟩,⟨1,e1172⟩,⟨1,e1260⟩] []))) (.leaf [⟨1,e398⟩,⟨2,e1059⟩,⟨1,e1172⟩] [])) (.leaf [⟨1,e349⟩,⟨1,e484⟩,⟨1,e1154⟩,⟨2,e1172⟩] [])) (.leaf [⟨1,e349⟩,⟨1,e454⟩,⟨1,e1147⟩,⟨1,e1172⟩] [])) (.leaf [⟨1,e349⟩,⟨1,e358⟩,⟨3,e1172⟩] []))) (.leaf [⟨1,e171⟩,⟨2,e1172⟩,⟨2,e1223⟩] []))))
private def table : List (Entry scheme) := [m130,m149,m162,m165,m170,m171,m172,m187,m199,m214,m221,m282,m291,m341,m344,m349,m353,m354,m356,m358,m363,m364,m366,m368,m372,m375,m377,m378,m382,m383,m386,m387,m392,m398,m402,m421,m441,m443,m444,m454,m484,m906,m973,m1027,m1034,m1059,m1061,m1093,m1094,m1115,m1116,m1123,m1124,m1126,m1139,m1145,m1147,m1153,m1154,m1159,m1160,m1169,m1171,m1172,m1173,m1174,m1175,m1177,m1178,m1180,m1182,m1184,m1185,m1186,m1187,m1192,m1194,m1223,m1228,m1237,m1243,m1248,m1251,m1252,m1256,m1260,m1261,m1265,m1266,m1267,m1268,m1270,m1271,m1272,m1274,m1275,m1276]
theorem region6 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e1061,e349,e1223],[e1172,e171]⟩,⟨[e1172],[e1228,e171]⟩,⟨[e1145,e1228,e1172],[e349,e171]⟩,⟨[e171],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact region1
    · exact region2
    · exact region3
    · exact region5
  · decide +kernel

end MMSConjecture.SignBlockN35P19
