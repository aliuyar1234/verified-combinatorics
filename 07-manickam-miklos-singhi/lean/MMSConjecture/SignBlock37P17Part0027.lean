import MMSConjecture.SignBlock37P17Part0014
import MMSConjecture.SignBlock37P17Part0015
import MMSConjecture.SignBlock37P17Part0016
import MMSConjecture.SignBlock37P17Part0017
import MMSConjecture.SignBlock37P17Part0018
import MMSConjecture.SignBlock37P17Part0019
import MMSConjecture.SignBlock37P17Part0020
import MMSConjecture.SignBlock37P17Part0021
import MMSConjecture.SignBlock37P17Part0026
namespace MMSConjecture.SignBlockN37P17
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e665 (.split e1142 (.split e1039 (.split e705 (.leaf [⟨1,e486⟩,⟨2,e836⟩,⟨1,e847⟩,⟨1,e1095⟩] []) (.split e1044 .stored (.leaf [⟨1,e705⟩,⟨1,e840⟩,⟨2,e845⟩,⟨1,e1044⟩] []))) (.leaf [⟨1,e710⟩,⟨1,e838⟩,⟨2,e845⟩,⟨1,e1039⟩] [])) (.split e607 (.split e1052 (.split e1080 (.split e515 (.split e1012 (.split e1104 (.split e555 (.split e614 (.split e1081 .stored (.leaf [⟨1,e668⟩,⟨1,e839⟩,⟨2,e842⟩,⟨1,e1081⟩] [])) (.leaf [⟨1,e614⟩,⟨2,e839⟩,⟨1,e847⟩,⟨1,e1135⟩] [])) (.leaf [⟨1,e555⟩,⟨1,e972⟩] [⟨1,e515⟩,⟨1,e1012⟩])) (.leaf [⟨1,e645⟩,⟨1,e837⟩,⟨1,e842⟩,⟨1,e847⟩,⟨1,e1104⟩] [])) (.split e681 (.split e1021 (.split e1100 (.split e617 .stored (.split e1132 (.split e1077 (.split e1123 (.split e570 (.leaf [⟨1,e666⟩,⟨3,e836⟩,⟨1,e1083⟩] []) (.split e1133 (.split e696 (.leaf [⟨1,e667⟩,⟨3,e836⟩,⟨1,e1026⟩] []) (.split e1053 (.split e1083 (.split e1109 (.split e1139 (.split e639 (.leaf [⟨1,e663⟩,⟨3,e836⟩,⟨1,e918⟩] []) (.leaf [⟨1,e639⟩,⟨3,e836⟩,⟨1,e1110⟩] [])) (.leaf [⟨1,e584⟩,⟨3,e836⟩,⟨1,e1022⟩,⟨1,e1139⟩] [⟨1,e515⟩])) (.leaf [⟨1,e640⟩,⟨3,e836⟩,⟨1,e1109⟩] [])) (.leaf [⟨1,e696⟩,⟨2,e836⟩,⟨1,e847⟩,⟨1,e1012⟩,⟨1,e1083⟩] [⟨1,e515⟩])) (.leaf [⟨1,e696⟩,⟨3,e836⟩,⟨1,e1053⟩] []))) (.leaf [⟨1,e570⟩,⟨1,e617⟩,⟨2,e836⟩,⟨1,e847⟩,⟨1,e1133⟩] [⟨1,e515⟩]))) (.leaf [⟨1,e626⟩,⟨2,e836⟩,⟨1,e847⟩,⟨1,e1123⟩] [])) (.leaf [⟨1,e585⟩,⟨2,e836⟩,⟨1,e847⟩,⟨2,e1077⟩] [⟨1,e515⟩])) (.leaf [⟨1,e617⟩,⟨1,e837⟩,⟨1,e842⟩,⟨1,e847⟩,⟨1,e1132⟩] []))) (.leaf [⟨1,e649⟩,⟨1,e839⟩,⟨2,e842⟩,⟨1,e1100⟩] [])) (.leaf [⟨1,e682⟩,⟨3,e839⟩,⟨2,e1021⟩] [⟨1,e515⟩])) (.leaf [⟨1,e681⟩,⟨3,e839⟩,⟨1,e1012⟩] []))) (.split e1122 (.split e613 (.split e1134 (.leaf [⟨1,e668⟩,⟨2,e836⟩,⟨1,e847⟩,⟨1,e1081⟩] []) (.leaf [⟨1,e615⟩,⟨3,e836⟩,⟨1,e1134⟩] [])) (.split e473 (.split e1076 .stored (.leaf [⟨1,e515⟩,⟨2,e839⟩,⟨1,e847⟩,⟨2,e1076⟩] [⟨1,e473⟩])) (.split e966 (.split e624 (.split e611 (.split e569 .stored (.split e1124 .stored (.leaf [⟨1,e569⟩,⟨2,e837⟩,⟨1,e839⟩,⟨1,e1124⟩] []))) (.split e1138 .stored (.leaf [⟨1,e611⟩,⟨3,e839⟩,⟨1,e1138⟩] []))) (.split e1125 (.split e1076 (.split e1077 .stored (.leaf [⟨1,e672⟩,⟨2,e837⟩,⟨1,e839⟩,⟨1,e1077⟩] [])) (.leaf [⟨1,e673⟩,⟨1,e837⟩,⟨1,e839⟩,⟨1,e847⟩,⟨1,e1076⟩] [])) (.leaf [⟨1,e624⟩,⟨2,e837⟩,⟨1,e839⟩,⟨1,e1125⟩] []))) (.split e671 .stored (.leaf [⟨1,e671⟩,⟨1,e840⟩,⟨2,e845⟩,⟨1,e966⟩] []))))) (.leaf [⟨1,e515⟩,⟨1,e840⟩,⟨2,e845⟩,⟨1,e1122⟩] []))) (.leaf [⟨1,e669⟩,⟨1,e838⟩,⟨2,e845⟩,⟨1,e1080⟩] [])) (.leaf [⟨1,e697⟩,⟨1,e840⟩,⟨2,e845⟩,⟨1,e1052⟩] [])) (.leaf [⟨1,e607⟩,⟨1,e840⟩,⟨2,e845⟩,⟨1,e1142⟩] []))) (.leaf [⟨1,e665⟩,⟨1,e841⟩,⟨2,e851⟩,⟨1,e972⟩] []))
private def table : List (Entry scheme) := [m28,m473,m486,m515,m555,m569,m570,m584,m585,m606,m607,m611,m613,m614,m615,m617,m624,m626,m639,m640,m645,m649,m663,m665,m666,m667,m668,m669,m671,m672,m673,m681,m682,m696,m697,m705,m710,m727,m744,m836,m837,m838,m839,m840,m841,m842,m845,m847,m851,m864,m918,m966,m972,m994,m1009,m1012,m1021,m1022,m1026,m1039,m1044,m1052,m1053,m1076,m1077,m1080,m1081,m1083,m1095,m1100,m1104,m1109,m1110,m1122,m1123,m1124,m1125,m1131,m1132,m1133,m1134,m1135,m1138,m1139,m1142,m1143,m1225,m1254,m1278,m1312,m1341,m1358,m1381,m1393,m1394,m1414,m1418,m1423,m1425,m1576]
theorem region27 : Excludes (model scheme) [e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576] [e972,e1143,e28,e847,e727,e864,e744] := by
  refine verify_initial scheme table [⟨[e671,e1122,e1080,e1052,e607,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e966,e473,e613,e515,e1142,e972,e1143,e28,e847,e727,e864,e744]⟩,⟨[e1077,e1076,e1125,e966,e1122,e1080,e1052,e607,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e624,e473,e613,e515,e1142,e972,e1143,e28,e847,e727,e864,e744]⟩,⟨[e1138,e624,e966,e1122,e1080,e1052,e607,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e611,e473,e613,e515,e1142,e972,e1143,e28,e847,e727,e864,e744]⟩,⟨[e1124,e611,e624,e966,e1122,e1080,e1052,e607,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e569,e473,e613,e515,e1142,e972,e1143,e28,e847,e727,e864,e744]⟩,⟨[e569,e611,e624,e966,e1122,e1080,e1052,e607,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e473,e613,e515,e1142,e972,e1143,e28,e847,e727,e864,e744]⟩,⟨[e1076,e473,e1122,e1080,e1052,e607,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e613,e515,e1142,e972,e1143,e28,e847,e727,e864,e744]⟩,⟨[e617,e1100,e1021,e681,e515,e1080,e1052,e607,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e1012,e1142,e972,e1143,e28,e847,e727,e864,e744]⟩,⟨[e1081,e614,e555,e1104,e1012,e515,e1080,e1052,e607,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e1142,e972,e1143,e28,e847,e727,e864,e744]⟩,⟨[e1044,e1039,e1142,e665,e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576],[e705,e972,e1143,e28,e847,e727,e864,e744]⟩] ?_ [e606,e1425,e1423,e1341,e1131,e1418,e1394,e1009,e1414,e1312,e1393,e994,e1254,e1225,e1358,e1381,e1278,e1576] [e972,e1143,e28,e847,e727,e864,e744] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact region14
    · exact region15
    · exact region16
    · exact region17
    · exact region18
    · exact region19
    · exact region20
    · exact region21
    · exact region26
  · decide +kernel

end MMSConjecture.SignBlockN37P17
