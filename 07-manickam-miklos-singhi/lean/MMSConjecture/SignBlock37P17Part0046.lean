import MMSConjecture.SignBlock37P17Part0001
import MMSConjecture.SignBlock37P17Part0038
import MMSConjecture.SignBlock37P17Part0040
import MMSConjecture.SignBlock37P17Part0042
import MMSConjecture.SignBlock37P17Part0043
import MMSConjecture.SignBlock37P17Part0045
namespace MMSConjecture.SignBlockN37P17
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e744 .stored (.split e864 (.split e727 (.split e1218 (.split e399 (.split e1007 (.split e1575 (.split e1066 (.split e1234 (.split e838 (.split e417 (.split e373 (.split e429 (.leaf [⟨1,e720⟩,⟨1,e740⟩,⟨1,e844⟩,⟨6,e1579⟩] []) (.leaf [⟨2,e429⟩,⟨2,e730⟩,⟨1,e766⟩,⟨1,e789⟩,⟨1,e1308⟩,⟨1,e1329⟩,⟨1,e1379⟩] [])) (.leaf [⟨2,e373⟩,⟨2,e736⟩,⟨2,e773⟩,⟨2,e1330⟩,⟨1,e1364⟩] [])) (.leaf [⟨2,e417⟩,⟨2,e731⟩,⟨1,e745⟩,⟨1,e790⟩,⟨1,e1334⟩,⟨1,e1362⟩,⟨1,e1385⟩] [])) (.leaf [⟨1,e254⟩,⟨1,e744⟩,⟨1,e838⟩,⟨1,e1381⟩,⟨1,e1385⟩] [])) (.leaf [⟨1,e432⟩,⟨1,e774⟩,⟨1,e790⟩,⟨2,e1234⟩] [])) (.leaf [⟨2,e737⟩,⟨1,e744⟩,⟨2,e774⟩,⟨1,e791⟩,⟨2,e1066⟩,⟨1,e1334⟩] [])) (.leaf [⟨1,e738⟩,⟨1,e744⟩,⟨1,e774⟩,⟨2,e1575⟩] [])) (.leaf [⟨2,e738⟩,⟨2,e744⟩,⟨1,e798⟩,⟨1,e814⟩,⟨2,e1007⟩,⟨1,e1389⟩] [])) (.split e1214 (.split e1235 (.split e1295 (.split e1371 (.split e1246 (.split e919 (.split e1118 (.split e733 (.split e416 (.leaf [⟨3,e134⟩,⟨11,e399⟩,⟨2,e749⟩,⟨2,e756⟩,⟨10,e765⟩,⟨1,e772⟩,⟨4,e812⟩,⟨9,e859⟩,⟨1,e1228⟩,⟨13,e1254⟩,⟨10,e1330⟩,⟨2,e1380⟩,⟨1,e1384⟩,⟨4,e1403⟩] []) (.leaf [⟨2,e416⟩,⟨2,e731⟩,⟨2,e744⟩,⟨1,e1365⟩,⟨1,e1386⟩,⟨1,e1413⟩] [])) (.leaf [⟨2,e399⟩,⟨2,e733⟩,⟨1,e744⟩,⟨1,e768⟩,⟨1,e1313⟩,⟨1,e1387⟩,⟨1,e1414⟩] [])) (.leaf [⟨2,e737⟩,⟨2,e744⟩,⟨1,e774⟩,⟨1,e797⟩,⟨2,e1118⟩,⟨1,e1368⟩] [])) (.leaf [⟨1,e744⟩,⟨1,e758⟩,⟨1,e775⟩,⟨1,e781⟩,⟨1,e797⟩,⟨1,e814⟩,⟨2,e919⟩,⟨1,e1418⟩] [])) (.leaf [⟨2,e399⟩,⟨2,e744⟩,⟨2,e781⟩,⟨2,e1246⟩,⟨1,e1369⟩] [])) (.leaf [⟨1,e399⟩,⟨1,e739⟩,⟨1,e744⟩,⟨2,e1371⟩] [])) (.leaf [⟨1,e399⟩,⟨1,e739⟩,⟨2,e1295⟩] [])) (.leaf [⟨1,e399⟩,⟨1,e744⟩,⟨1,e781⟩,⟨2,e1235⟩] [])) (.leaf [⟨2,e399⟩,⟨2,e744⟩,⟨2,e782⟩,⟨2,e1214⟩,⟨1,e1393⟩] []))) (.split e418 (.split e1124 (.split e401 (.split e1567 (.split e429 (.split e104 (.leaf [⟨2,e720⟩,⟨1,e838⟩,⟨2,e1174⟩,⟨1,e1521⟩,⟨1,e1536⟩] []) (.leaf [⟨1,e104⟩,⟨1,e115⟩,⟨1,e744⟩,⟨1,e766⟩,⟨2,e865⟩,⟨1,e1195⟩,⟨1,e1218⟩,⟨1,e1296⟩] [])) (.leaf [⟨2,e429⟩,⟨2,e744⟩,⟨1,e768⟩,⟨1,e797⟩,⟨2,e1218⟩,⟨1,e1380⟩] [])) (.leaf [⟨1,e157⟩,⟨1,e752⟩,⟨1,e1218⟩,⟨1,e1567⟩] [])) (.leaf [⟨2,e401⟩,⟨2,e744⟩,⟨2,e781⟩,⟨2,e1218⟩,⟨1,e1413⟩] [])) (.leaf [⟨1,e744⟩,⟨1,e782⟩,⟨1,e1124⟩,⟨1,e1218⟩] [])) (.leaf [⟨2,e418⟩,⟨2,e744⟩,⟨1,e755⟩,⟨1,e822⟩,⟨3,e1218⟩] []))) (.split e1576 (.split e1011 .stored (.leaf [⟨2,e727⟩,⟨2,e744⟩,⟨2,e806⟩,⟨2,e1011⟩,⟨1,e1422⟩] [])) (.leaf [⟨2,e727⟩,⟨1,e744⟩,⟨2,e1576⟩] []))) (.split e727 (.split e1184 .stored (.leaf [⟨1,e170⟩,⟨1,e864⟩,⟨2,e1184⟩] [])) (.split e1576 (.split e1278 (.split e847 (.split e1067 .stored (.leaf [⟨2,e727⟩,⟨2,e744⟩,⟨2,e782⟩,⟨2,e1067⟩,⟨1,e1424⟩] [])) .stored) (.split e39 (.split e1078 .stored (.leaf [⟨2,e727⟩,⟨2,e744⟩,⟨2,e864⟩,⟨2,e1078⟩,⟨1,e1278⟩] [])) (.leaf [⟨2,e39⟩,⟨2,e727⟩,⟨2,e864⟩,⟨3,e1278⟩] []))) (.leaf [⟨1,e727⟩,⟨2,e744⟩,⟨2,e1576⟩] [])))))
private def table : List (Entry scheme) := [m39,m104,m115,m134,m157,m170,m254,m373,m399,m401,m416,m417,m418,m429,m432,m720,m727,m730,m731,m733,m736,m737,m738,m739,m740,m744,m745,m749,m752,m755,m756,m758,m765,m766,m768,m772,m773,m774,m775,m781,m782,m789,m790,m791,m797,m798,m806,m812,m814,m822,m838,m844,m847,m859,m864,m865,m919,m1007,m1011,m1066,m1067,m1078,m1118,m1124,m1174,m1184,m1195,m1214,m1218,m1228,m1234,m1235,m1246,m1254,m1278,m1295,m1296,m1308,m1313,m1329,m1330,m1334,m1362,m1364,m1365,m1368,m1369,m1371,m1379,m1380,m1381,m1384,m1385,m1386,m1387,m1389,m1393,m1403,m1413,m1414,m1418,m1422,m1424,m1521,m1536,m1567,m1575,m1576,m1579]
theorem region46 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e1078,e39,e1576],[e1278,e727,e864,e744]⟩,⟨[e1278,e1576],[e847,e727,e864,e744]⟩,⟨[e1067,e847,e1278,e1576],[e727,e864,e744]⟩,⟨[e1184,e727],[e864,e744]⟩,⟨[e1011,e1576,e864],[e727,e744]⟩,⟨[e744],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact region1
    · exact region38
    · exact region40
    · exact region42
    · exact region43
    · exact region45
  · decide +kernel

end MMSConjecture.SignBlockN37P17
