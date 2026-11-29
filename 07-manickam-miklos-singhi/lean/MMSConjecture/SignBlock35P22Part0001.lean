import MMSConjecture.SignBlock35P22Rows
namespace MMSConjecture.SignBlockN35P22
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e111 (.split e135 (.split e103 (.split e1 (.leaf [⟨1,e8⟩,⟨1,e20⟩,⟨1,e138⟩,⟨1,e166⟩,⟨1,e180⟩] []) (.leaf [⟨1,e1⟩,⟨1,e73⟩,⟨1,e157⟩,⟨1,e167⟩,⟨1,e181⟩] [])) (.leaf [⟨1,e15⟩,⟨1,e21⟩,⟨1,e103⟩,⟨1,e172⟩,⟨1,e186⟩] [])) (.leaf [⟨1,e9⟩,⟨1,e30⟩,⟨2,e135⟩,⟨1,e177⟩] [])) (.leaf [⟨1,e21⟩,⟨1,e79⟩,⟨2,e111⟩,⟨1,e168⟩] []))
private def table : List (Entry scheme) := [m1,m8,m9,m15,m20,m21,m30,m73,m79,m103,m111,m135,m138,m157,m166,m167,m168,m172,m177,m180,m181,m186]
theorem region1 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [] ?_ [] [] tree ?_
  · simp
  · decide +kernel

end MMSConjecture.SignBlockN35P22
