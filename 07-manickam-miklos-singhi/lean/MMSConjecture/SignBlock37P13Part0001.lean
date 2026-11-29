import MMSConjecture.SignBlock37P13Rows
namespace MMSConjecture.SignBlockN37P13
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e143 (.split e146 (.split e180 (.split e14 (.split e100 (.leaf [⟨1,e82⟩,⟨1,e144⟩,⟨2,e147⟩,⟨1,e166⟩] []) (.leaf [⟨1,e19⟩,⟨1,e100⟩,⟨1,e157⟩,⟨1,e187⟩,⟨1,e191⟩] [])) (.split e151 (.split e94 (.leaf [⟨1,e8⟩,⟨1,e99⟩,⟨1,e172⟩,⟨1,e186⟩,⟨1,e195⟩] []) (.split e27 (.leaf [⟨1,e152⟩,⟨1,e163⟩,⟨1,e167⟩,⟨2,e190⟩] []) (.split e108 (.leaf [⟨1,e85⟩,⟨1,e144⟩,⟨3,e185⟩] []) (.split e159 (.split e176 (.leaf [⟨1,e1⟩,⟨1,e84⟩,⟨3,e162⟩] []) (.leaf [⟨1,e41⟩,⟨1,e94⟩,⟨1,e176⟩,⟨1,e184⟩,⟨1,e187⟩] [])) (.split e166 (.split e162 (.split e185 (.split e107 (.leaf [⟨1,e20⟩,⟨1,e144⟩,⟨1,e147⟩,⟨2,e181⟩] []) (.split e192 (.leaf [⟨1,e2⟩,⟨1,e108⟩,⟨1,e156⟩,⟨2,e168⟩] []) (.split e144 (.split e155 (.split e163 (.split e93 (.leaf [⟨1,e20⟩,⟨1,e94⟩,⟨2,e167⟩,⟨1,e181⟩] []) (.split e181 (.split e173 (.leaf [⟨1,e81⟩,⟨1,e164⟩,⟨3,e186⟩] []) (.split e182 (.split e147 (.split e149 (.split e1 (.split e171 (.leaf [⟨1,e7⟩,⟨1,e120⟩,⟨1,e158⟩,⟨1,e169⟩,⟨1,e192⟩] []) (.leaf [⟨1,e11⟩,⟨1,e120⟩,⟨1,e159⟩,⟨1,e171⟩,⟨1,e188⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e90⟩,⟨1,e173⟩,⟨1,e189⟩,⟨1,e196⟩] [])) (.leaf [⟨1,e11⟩,⟨1,e149⟩,⟨1,e173⟩,⟨1,e196⟩] [])) (.leaf [⟨1,e17⟩,⟨2,e147⟩,⟨1,e196⟩] [])) (.leaf [⟨1,e27⟩,⟨1,e159⟩,⟨1,e173⟩,⟨1,e182⟩] []))) (.leaf [⟨1,e62⟩,⟨1,e93⟩,⟨1,e174⟩,⟨2,e181⟩] []))) (.leaf [⟨1,e27⟩,⟨1,e159⟩,⟨1,e163⟩,⟨1,e192⟩] [])) (.leaf [⟨1,e14⟩,⟨2,e155⟩,⟨1,e189⟩,⟨1,e192⟩] [])) (.leaf [⟨1,e27⟩,⟨1,e144⟩,⟨1,e178⟩,⟨1,e192⟩] [])))) (.leaf [⟨1,e14⟩,⟨1,e109⟩,⟨1,e159⟩,⟨2,e185⟩] [])) (.leaf [⟨1,e46⟩,⟨1,e159⟩,⟨2,e162⟩] [])) (.leaf [⟨1,e14⟩,⟨1,e159⟩,⟨2,e166⟩] [])))))) (.leaf [⟨1,e14⟩,⟨2,e151⟩,⟨1,e189⟩] []))) (.leaf [⟨1,e99⟩,⟨1,e178⟩,⟨3,e180⟩] [])) (.leaf [⟨1,e19⟩,⟨3,e146⟩] [])) (.leaf [⟨1,e46⟩,⟨2,e143⟩,⟨1,e197⟩] []))
private def table : List (Entry scheme) := [m1,m2,m7,m8,m11,m14,m17,m19,m20,m27,m41,m46,m62,m81,m82,m84,m85,m90,m93,m94,m99,m100,m107,m108,m109,m120,m143,m144,m146,m147,m149,m151,m152,m155,m156,m157,m158,m159,m162,m163,m164,m166,m167,m168,m169,m171,m172,m173,m174,m176,m178,m180,m181,m182,m184,m185,m186,m187,m188,m189,m190,m191,m192,m195,m196,m197]
theorem region1 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [] ?_ [] [] tree ?_
  · simp
  · decide +kernel

end MMSConjecture.SignBlockN37P13
