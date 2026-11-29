import MMSConjecture.SignBlock35P25Part0001
import MMSConjecture.SignBlock35P25Part0002
import MMSConjecture.SignBlock35P25Part0003
import MMSConjecture.SignBlock35P25Part0004
import MMSConjecture.SignBlock35P25Part0005
namespace MMSConjecture.SignBlockN35P25
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e73 (.split e170 (.split e193 (.leaf [⟨2,e42⟩,⟨2,e80⟩,⟨2,e136⟩] []) (.split e18 (.leaf [⟨1,e58⟩,⟨1,e89⟩,⟨2,e108⟩,⟨1,e147⟩,⟨1,e192⟩] []) (.split e7 (.split e112 (.leaf [⟨1,e47⟩,⟨1,e66⟩,⟨2,e116⟩,⟨1,e156⟩,⟨1,e163⟩] []) (.leaf [⟨1,e10⟩,⟨1,e90⟩,⟨1,e103⟩,⟨1,e112⟩,⟨1,e153⟩] [])) (.split e98 (.leaf [⟨1,e43⟩,⟨3,e100⟩,⟨2,e134⟩] []) (.split e11 (.leaf [⟨1,e54⟩,⟨1,e82⟩,⟨1,e85⟩,⟨1,e104⟩,⟨1,e151⟩,⟨1,e176⟩] []) (.split e14 (.leaf [⟨2,e80⟩,⟨2,e98⟩,⟨1,e121⟩,⟨1,e154⟩] []) (.split e9 (.split e50 (.split e85 (.leaf [⟨1,e55⟩,⟨1,e97⟩,⟨1,e102⟩,⟨1,e112⟩,⟨1,e153⟩,⟨1,e186⟩] []) (.leaf [⟨1,e12⟩,⟨1,e71⟩,⟨1,e85⟩,⟨1,e116⟩,⟨1,e185⟩] [])) (.leaf [⟨1,e18⟩,⟨2,e50⟩,⟨1,e173⟩,⟨1,e187⟩] [⟨1,e9⟩])) (.split e79 (.leaf [⟨2,e89⟩,⟨1,e102⟩,⟨1,e108⟩,⟨1,e133⟩,⟨1,e156⟩] []) (.split e107 (.leaf [⟨1,e4⟩,⟨5,e59⟩,⟨1,e75⟩,⟨3,e78⟩,⟨2,e94⟩,⟨4,e97⟩,⟨2,e113⟩,⟨6,e116⟩,⟨1,e133⟩,⟨1,e147⟩,⟨1,e156⟩,⟨4,e183⟩,⟨4,e192⟩] []) (.split e157 (.split e1 (.leaf [⟨1,e55⟩,⟨1,e74⟩,⟨1,e96⟩,⟨1,e105⟩,⟨1,e187⟩,⟨1,e196⟩] []) (.leaf [⟨1,e1⟩,⟨1,e59⟩,⟨1,e78⟩,⟨1,e97⟩,⟨1,e198⟩] [])) .stored)))))))))) (.split e93 (.split e122 .stored (.leaf [⟨1,e99⟩,⟨1,e118⟩,⟨2,e122⟩] [])) (.split e133 .stored (.split e63 (.split e142 (.split e100 (.split e16 (.split e186 (.leaf [⟨1,e74⟩,⟨1,e103⟩,⟨2,e112⟩,⟨1,e137⟩,⟨1,e170⟩] []) (.leaf [⟨1,e75⟩,⟨1,e90⟩,⟨1,e113⟩,⟨1,e133⟩,⟨1,e186⟩] [])) (.split e102 (.split e79 (.leaf [⟨1,e8⟩,⟨1,e93⟩,⟨1,e107⟩,⟨1,e109⟩,⟨1,e147⟩] []) (.split e182 (.split e146 (.split e0 (.split e123 (.split e7 (.leaf [⟨1,e67⟩,⟨3,e92⟩,⟨1,e133⟩,⟨1,e186⟩] []) (.split e56 (.split e110 (.leaf [⟨1,e83⟩,⟨3,e92⟩,⟨2,e130⟩] []) (.split e186 (.split e103 (.split e127 (.split e59 (.leaf [⟨1,e67⟩,⟨1,e88⟩,⟨2,e93⟩,⟨1,e134⟩,⟨1,e145⟩] []) (.split e183 (.leaf [⟨1,e3⟩,⟨1,e59⟩,⟨1,e78⟩,⟨1,e116⟩,⟨1,e170⟩] []) (.leaf [⟨1,e59⟩,⟨1,e78⟩,⟨1,e113⟩,⟨1,e170⟩,⟨1,e183⟩] []))) (.leaf [⟨1,e79⟩,⟨1,e110⟩,⟨1,e117⟩,⟨1,e127⟩,⟨1,e170⟩] [])) (.leaf [⟨1,e16⟩,⟨1,e93⟩,⟨1,e103⟩,⟨1,e110⟩,⟨1,e133⟩] [])) (.leaf [⟨1,e79⟩,⟨1,e93⟩,⟨1,e110⟩,⟨1,e133⟩,⟨1,e186⟩] []))) (.leaf [⟨1,e7⟩,⟨2,e56⟩,⟨1,e117⟩,⟨1,e170⟩] []))) (.leaf [⟨1,e79⟩,⟨1,e93⟩,⟨1,e114⟩,⟨1,e123⟩,⟨1,e170⟩] [])) (.leaf [⟨1,e0⟩,⟨1,e79⟩,⟨2,e93⟩,⟨1,e133⟩] [])) (.leaf [⟨1,e93⟩,⟨1,e111⟩,⟨1,e118⟩,⟨1,e133⟩,⟨1,e146⟩] [])) (.leaf [⟨1,e79⟩,⟨1,e93⟩,⟨1,e118⟩,⟨1,e133⟩,⟨1,e182⟩] []))) (.leaf [⟨1,e16⟩,⟨1,e93⟩,⟨2,e102⟩,⟨1,e133⟩] []))) (.leaf [⟨1,e20⟩,⟨1,e93⟩,⟨2,e100⟩,⟨1,e133⟩] [])) (.leaf [⟨2,e93⟩,⟨1,e115⟩,⟨1,e133⟩,⟨1,e142⟩] [])) (.leaf [⟨1,e63⟩,⟨2,e93⟩,⟨1,e133⟩,⟨1,e170⟩] []))))) (.split e158 (.split e41 .stored (.leaf [⟨1,e32⟩,⟨3,e41⟩,⟨1,e199⟩] [])) (.split e80 .stored (.leaf [⟨1,e15⟩,⟨3,e80⟩,⟨1,e158⟩] []))))
private def table : List (Entry scheme) := [m0,m1,m3,m4,m7,m8,m9,m10,m11,m12,m14,m15,m16,m18,m20,m32,m41,m42,m43,m47,m50,m54,m55,m56,m58,m59,m63,m66,m67,m71,m73,m74,m75,m78,m79,m80,m82,m83,m85,m88,m89,m90,m92,m93,m94,m96,m97,m98,m99,m100,m102,m103,m104,m105,m107,m108,m109,m110,m111,m112,m113,m114,m115,m116,m117,m118,m121,m122,m123,m127,m130,m133,m134,m136,m137,m142,m145,m146,m147,m151,m153,m154,m156,m157,m158,m163,m170,m173,m176,m182,m183,m185,m186,m187,m192,m193,m196,m198,m199]
theorem region6 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e80],[e158,e73]⟩,⟨[e41,e158],[e73]⟩,⟨[e133,e73],[e93,e170]⟩,⟨[e122,e93,e73],[e170]⟩,⟨[e170,e73],[e157,e107,e79,e9,e14,e11,e98,e7,e18,e193]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact region1
    · exact region2
    · exact region3
    · exact region4
    · exact region5
  · decide +kernel

end MMSConjecture.SignBlockN35P25
