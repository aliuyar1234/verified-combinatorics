import MMSConjecture.SignBlock35P10Rows
namespace MMSConjecture.SignBlockN35P10
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e205 (.split e210 (.split e423 (.split e220 (.leaf [⟨3,e2⟩,⟨8,e234⟩,⟨4,e266⟩,⟨2,e284⟩,⟨2,e288⟩,⟨3,e310⟩,⟨3,e338⟩,⟨4,e343⟩,⟨30,e424⟩] []) (.leaf [⟨1,e64⟩,⟨1,e220⟩,⟨1,e323⟩,⟨1,e426⟩] [])) (.split e289 (.split e184 (.split e233 (.split e421 (.split e10 (.split e220 (.leaf [⟨2,e12⟩,⟨2,e31⟩,⟨4,e247⟩,⟨1,e269⟩,⟨3,e292⟩,⟨2,e341⟩,⟨1,e346⟩,⟨2,e367⟩,⟨5,e422⟩,⟨9,e423⟩] []) (.leaf [⟨1,e43⟩,⟨1,e220⟩,⟨1,e375⟩,⟨1,e423⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e304⟩,⟨1,e380⟩,⟨1,e423⟩] [])) (.split e216 (.split e164 (.split e213 (.split e192 (.split e294 (.split e268 (.split e220 (.split e167 (.split e302 (.split e351 (.split e13 (.split e357 (.leaf [⟨2,e221⟩,⟨1,e276⟩,⟨2,e309⟩,⟨2,e421⟩,⟨4,e423⟩] []) (.leaf [⟨1,e22⟩,⟨1,e324⟩,⟨1,e357⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e13⟩,⟨1,e331⟩,⟨1,e362⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e23⟩,⟨1,e329⟩,⟨1,e351⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e21⟩,⟨1,e302⟩,⟨1,e380⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e97⟩,⟨1,e167⟩,⟨1,e386⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e43⟩,⟨1,e220⟩,⟨1,e384⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e24⟩,⟨1,e268⟩,⟨1,e411⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e26⟩,⟨2,e294⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e47⟩,⟨1,e192⟩,⟨1,e408⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e47⟩,⟨1,e213⟩,⟨1,e384⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e71⟩,⟨1,e164⟩,⟨1,e412⟩,⟨1,e421⟩] [])) (.leaf [⟨1,e71⟩,⟨1,e216⟩,⟨1,e332⟩,⟨1,e421⟩] []))) (.leaf [⟨2,e233⟩,⟨1,e363⟩,⟨1,e423⟩] [])) (.leaf [⟨1,e94⟩,⟨1,e184⟩,⟨1,e332⟩,⟨1,e423⟩] [])) (.leaf [⟨1,e27⟩,⟨2,e289⟩,⟨1,e423⟩] []))) (.leaf [⟨1,e68⟩,⟨2,e210⟩,⟨1,e426⟩] [])) (.leaf [⟨1,e48⟩,⟨2,e205⟩,⟨1,e427⟩] []))
private def table : List (Entry scheme) := [m2,m10,m12,m13,m21,m22,m23,m24,m26,m27,m31,m43,m47,m48,m64,m68,m71,m94,m97,m164,m167,m184,m192,m205,m210,m213,m216,m220,m221,m233,m234,m247,m266,m268,m269,m276,m284,m288,m289,m292,m294,m302,m304,m309,m310,m323,m324,m329,m331,m332,m338,m341,m343,m346,m351,m357,m362,m363,m367,m375,m380,m384,m386,m408,m411,m412,m421,m422,m423,m424,m426,m427]
theorem region1 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [] ?_ [] [] tree ?_
  · simp
  · decide +kernel

end MMSConjecture.SignBlockN35P10
