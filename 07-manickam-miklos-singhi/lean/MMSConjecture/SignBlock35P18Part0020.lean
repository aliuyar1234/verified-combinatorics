import MMSConjecture.SignBlock35P18Part0014
import MMSConjecture.SignBlock35P18Part0018
import MMSConjecture.SignBlock35P18Part0019
namespace MMSConjecture.SignBlockN35P18
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e1684 (.split e1873 (.split e1072 (.split e1606 (.split e8 (.split e1805 (.split e63 (.split e1567 (.split e1678 (.split e1964 (.split e548 (.split e1607 (.split e743 (.split e1759 (.split e525 (.split e555 (.split e1853 (.split e2088 (.split e2089 (.split e1823 (.leaf [⟨1,e27⟩,⟨1,e1289⟩,⟨1,e1895⟩,⟨1,e1998⟩,⟨1,e2092⟩] []) (.leaf [⟨1,e30⟩,⟨1,e37⟩,⟨1,e985⟩,⟨1,e1290⟩,⟨1,e1379⟩,⟨2,e1823⟩,⟨1,e2014⟩,⟨1,e2140⟩] [])) (.leaf [⟨1,e40⟩,⟨1,e985⟩,⟨1,e1903⟩,⟨2,e2089⟩] [])) (.leaf [⟨1,e40⟩,⟨1,e888⟩,⟨1,e1999⟩,⟨2,e2088⟩] [])) (.leaf [⟨1,e14⟩,⟨1,e25⟩,⟨1,e1162⟩,⟨1,e1185⟩,⟨1,e1374⟩,⟨4,e1853⟩] [])) (.leaf [⟨1,e555⟩,⟨1,e829⟩,⟨1,e1296⟩,⟨1,e2093⟩] [])) (.leaf [⟨3,e525⟩,⟨2,e996⟩,⟨1,e1041⟩,⟨1,e1130⟩,⟨1,e1213⟩,⟨2,e1263⟩,⟨1,e1491⟩,⟨1,e2101⟩,⟨1,e2141⟩] [])) (.leaf [⟨4,e28⟩,⟨1,e280⟩,⟨1,e1152⟩,⟨2,e1269⟩,⟨2,e1291⟩,⟨4,e1759⟩,⟨3,e2101⟩] [])) (.leaf [⟨1,e14⟩,⟨2,e743⟩,⟨1,e1269⟩,⟨1,e2172⟩] [⟨1,e63⟩])) (.leaf [⟨3,e65⟩,⟨4,e83⟩,⟨1,e1152⟩,⟨2,e1218⟩,⟨2,e1269⟩,⟨1,e1291⟩,⟨2,e1329⟩,⟨2,e1347⟩,⟨1,e1380⟩,⟨7,e1607⟩,⟨4,e2078⟩,⟨2,e2141⟩] [])) (.leaf [⟨5,e548⟩,⟨1,e852⟩,⟨1,e1180⟩,⟨3,e1291⟩,⟨1,e1408⟩,⟨2,e2141⟩] [])) (.leaf [⟨1,e38⟩,⟨1,e852⟩,⟨2,e1964⟩] [])) (.leaf [⟨1,e138⟩,⟨1,e1158⟩,⟨2,e1678⟩] [])) (.leaf [⟨1,e138⟩,⟨1,e230⟩,⟨2,e1000⟩,⟨1,e1047⟩,⟨1,e1125⟩,⟨3,e1163⟩,⟨1,e1264⟩,⟨2,e1297⟩,⟨1,e1375⟩,⟨4,e1567⟩] [])) .stored) (.leaf [⟨1,e39⟩,⟨1,e1409⟩,⟨2,e1805⟩] [])) (.split e1798 .stored (.leaf [⟨1,e8⟩,⟨1,e1474⟩,⟨2,e1798⟩] []))) (.leaf [⟨1,e231⟩,⟨1,e1363⟩,⟨2,e1606⟩] [])) (.split e1678 .stored (.leaf [⟨1,e171⟩,⟨3,e1072⟩,⟨1,e1366⟩,⟨4,e1678⟩] []))) (.leaf [⟨1,e55⟩,⟨4,e1873⟩] [])) (.leaf [⟨1,e469⟩,⟨1,e1182⟩,⟨3,e1684⟩] []))
private def table : List (Entry scheme) := [m8,m14,m25,m27,m28,m30,m37,m38,m39,m40,m55,m63,m65,m83,m138,m171,m230,m231,m280,m469,m525,m548,m555,m743,m829,m852,m888,m985,m996,m1000,m1041,m1047,m1072,m1125,m1130,m1152,m1158,m1162,m1163,m1180,m1182,m1185,m1213,m1218,m1263,m1264,m1269,m1289,m1290,m1291,m1296,m1297,m1329,m1347,m1363,m1366,m1374,m1375,m1379,m1380,m1408,m1409,m1474,m1491,m1567,m1606,m1607,m1678,m1684,m1759,m1798,m1805,m1823,m1853,m1873,m1895,m1903,m1964,m1998,m1999,m2014,m2078,m2088,m2089,m2092,m2093,m2101,m2140,m2141,m2172]
theorem region20 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e1678,e1873,e1684],[e1072]⟩,⟨[e1798,e1606,e1072,e1873,e1684],[e8]⟩,⟨[e1805,e8,e1606,e1072,e1873,e1684],[e63]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact region14
    · exact region18
    · exact region19
  · decide +kernel

end MMSConjecture.SignBlockN35P18
