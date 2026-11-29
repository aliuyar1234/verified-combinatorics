import MMSConjecture.SignBlock35P20Rows
namespace MMSConjecture.SignBlockN35P20
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e55 (.split e11 (.leaf [⟨2,e12⟩,⟨1,e71⟩,⟨2,e138⟩,⟨1,e155⟩] []) (.split e104 (.split e86 (.split e3 (.split e164 (.split e146 (.split e166 (.leaf [⟨1,e9⟩,⟨1,e10⟩,⟨1,e100⟩,⟨1,e129⟩,⟨1,e158⟩] []) (.leaf [⟨1,e11⟩,⟨1,e12⟩,⟨1,e110⟩,⟨1,e159⟩,⟨1,e166⟩] [])) (.leaf [⟨1,e11⟩,⟨1,e12⟩,⟨1,e140⟩,⟨1,e146⟩] [])) (.leaf [⟨1,e11⟩,⟨1,e12⟩,⟨1,e141⟩,⟨1,e160⟩,⟨1,e164⟩] [])) (.split e98 (.split e154 (.split e145 (.split e107 (.split e129 (.split e6 (.split e156 (.leaf [⟨2,e10⟩,⟨2,e11⟩,⟨1,e80⟩,⟨7,e157⟩,⟨2,e164⟩] []) (.leaf [⟨2,e10⟩,⟨1,e140⟩,⟨1,e156⟩,⟨1,e169⟩] [])) (.split e100 (.split e158 (.split e135 (.split e109 (.split e116 (.split e120 (.split e139 (.split e155 (.split e156 (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e41⟩,⟨1,e163⟩,⟨3,e167⟩] []) (.split e130 (.split e169 (.leaf [⟨2,e10⟩,⟨2,e11⟩,⟨1,e31⟩,⟨1,e150⟩,⟨1,e156⟩,⟨1,e165⟩] []) (.split e140 (.split e160 (.leaf [⟨2,e10⟩,⟨1,e41⟩,⟨1,e163⟩,⟨1,e167⟩,⟨2,e169⟩] []) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e136⟩,⟨1,e160⟩,⟨1,e169⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e140⟩,⟨1,e156⟩,⟨1,e169⟩] []))) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e130⟩,⟨1,e156⟩] []))) (.leaf [⟨2,e10⟩,⟨1,e131⟩,⟨1,e155⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨2,e139⟩,⟨1,e166⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e120⟩,⟨1,e166⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e116⟩,⟨1,e170⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e10⟩,⟨2,e109⟩,⟨1,e151⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e135⟩,⟨1,e151⟩] [])) (.split e136 (.split e165 (.split e5 (.leaf [⟨2,e10⟩,⟨1,e138⟩,⟨2,e149⟩,⟨1,e157⟩,⟨1,e166⟩] []) (.leaf [⟨1,e5⟩,⟨1,e10⟩,⟨1,e111⟩,⟨1,e140⟩,⟨1,e158⟩,⟨1,e159⟩] [])) (.leaf [⟨2,e10⟩,⟨1,e141⟩,⟨1,e158⟩,⟨1,e165⟩,⟨1,e169⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e136⟩,⟨2,e158⟩,⟨1,e170⟩] []))) (.split e156 (.split e159 (.split e169 (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e40⟩,⟨1,e166⟩] []) (.leaf [⟨1,e1⟩,⟨1,e11⟩,⟨1,e91⟩,⟨1,e130⟩,⟨1,e169⟩] [])) (.leaf [⟨1,e6⟩,⟨1,e10⟩,⟨1,e100⟩,⟨1,e111⟩,⟨1,e159⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e11⟩,⟨1,e100⟩,⟨1,e156⟩] [])))) (.split e166 (.split e6 (.leaf [⟨1,e3⟩,⟨1,e10⟩,⟨1,e109⟩,⟨1,e120⟩,⟨1,e158⟩] []) (.leaf [⟨1,e6⟩,⟨1,e10⟩,⟨1,e111⟩,⟨2,e129⟩] [])) (.leaf [⟨1,e11⟩,⟨1,e12⟩,⟨2,e129⟩,⟨1,e166⟩] []))) (.leaf [⟨1,e3⟩,⟨1,e11⟩,⟨4,e107⟩] [])) (.leaf [⟨1,e11⟩,⟨1,e12⟩,⟨1,e141⟩,⟨1,e145⟩] [])) (.leaf [⟨1,e11⟩,⟨1,e12⟩,⟨1,e141⟩,⟨1,e154⟩,⟨1,e170⟩] [])) (.leaf [⟨1,e3⟩,⟨1,e11⟩,⟨2,e98⟩,⟨1,e141⟩] []))) (.leaf [⟨1,e11⟩,⟨1,e14⟩,⟨1,e86⟩,⟨1,e170⟩] [])) (.leaf [⟨1,e11⟩,⟨1,e14⟩,⟨1,e104⟩,⟨1,e141⟩,⟨1,e170⟩] []))) (.leaf [⟨1,e13⟩,⟨1,e16⟩,⟨2,e55⟩] []))
private def table : List (Entry scheme) := [m1,m3,m5,m6,m9,m10,m11,m12,m13,m14,m16,m31,m40,m41,m55,m71,m80,m86,m91,m98,m100,m104,m107,m109,m110,m111,m116,m120,m129,m130,m131,m135,m136,m138,m139,m140,m141,m145,m146,m149,m150,m151,m154,m155,m156,m157,m158,m159,m160,m163,m164,m165,m166,m167,m169,m170]
theorem region1 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [] ?_ [] [] tree ?_
  · simp
  · decide +kernel

end MMSConjecture.SignBlockN35P20
