import MMSConjecture.SignBlock35P21Rows
namespace MMSConjecture.SignBlockN35P21
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e231 (.split e259 (.split e232 (.split e241 (.split e221 (.split e1 (.split e233 (.split e243 (.split e270 (.split e3 (.split e255 (.split e7 (.leaf [⟨1,e17⟩,⟨1,e274⟩,⟨1,e290⟩,⟨1,e303⟩] []) (.leaf [⟨1,e7⟩,⟨1,e275⟩,⟨1,e297⟩,⟨1,e308⟩,⟨1,e325⟩] [])) (.leaf [⟨1,e23⟩,⟨2,e255⟩,⟨1,e331⟩] [])) (.leaf [⟨2,e3⟩,⟨1,e120⟩,⟨2,e275⟩,⟨1,e292⟩,⟨1,e297⟩,⟨1,e304⟩,⟨1,e309⟩] [])) (.leaf [⟨1,e23⟩,⟨2,e270⟩,⟨2,e309⟩] [])) (.leaf [⟨1,e121⟩,⟨1,e243⟩,⟨1,e275⟩,⟨1,e292⟩,⟨1,e314⟩] [])) (.leaf [⟨1,e36⟩,⟨1,e43⟩,⟨1,e151⟩,⟨2,e233⟩,⟨1,e292⟩,⟨1,e297⟩,⟨2,e314⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e275⟩,⟨1,e297⟩,⟨1,e310⟩,⟨1,e326⟩] [])) (.leaf [⟨1,e37⟩,⟨1,e43⟩,⟨1,e44⟩,⟨1,e92⟩,⟨1,e151⟩,⟨3,e221⟩,⟨1,e310⟩,⟨1,e315⟩,⟨1,e321⟩,⟨2,e326⟩] [])) (.leaf [⟨1,e64⟩,⟨1,e241⟩,⟨1,e275⟩,⟨1,e310⟩,⟨1,e326⟩] [])) (.leaf [⟨1,e71⟩,⟨2,e232⟩,⟨1,e315⟩] [])) (.leaf [⟨1,e29⟩,⟨2,e259⟩,⟨1,e315⟩] [])) (.leaf [⟨1,e93⟩,⟨3,e231⟩] []))
private def table : List (Entry scheme) := [m1,m3,m7,m17,m23,m29,m36,m37,m43,m44,m64,m71,m92,m93,m120,m121,m151,m221,m231,m232,m233,m241,m243,m255,m259,m270,m274,m275,m290,m292,m297,m303,m304,m308,m309,m310,m314,m315,m321,m325,m326,m331]
theorem region1 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [] ?_ [] [] tree ?_
  · simp
  · decide +kernel

end MMSConjecture.SignBlockN35P21
