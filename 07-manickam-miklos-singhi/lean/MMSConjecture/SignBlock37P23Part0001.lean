import MMSConjecture.SignBlock37P23Rows
namespace MMSConjecture.SignBlockN37P23
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e116 (.split e122 (.split e134 (.split e141 (.split e161 (.split e8 (.split e118 (.split e176 (.split e10 (.leaf [⟨1,e15⟩,⟨1,e137⟩,⟨1,e163⟩,⟨1,e171⟩,⟨1,e204⟩] []) (.leaf [⟨1,e10⟩,⟨1,e24⟩,⟨1,e159⟩,⟨1,e185⟩,⟨1,e205⟩] [])) (.leaf [⟨1,e17⟩,⟨1,e25⟩,⟨1,e165⟩,⟨1,e176⟩,⟨1,e205⟩] [])) (.leaf [⟨1,e25⟩,⟨1,e44⟩,⟨1,e118⟩,⟨1,e185⟩,⟨1,e205⟩] [])) (.split e163 (.split e177 (.split e143 (.split e196 (.split e117 (.split e1 (.split e159 (.leaf [⟨1,e42⟩,⟨1,e125⟩,⟨1,e145⟩,⟨1,e165⟩,⟨1,e192⟩,⟨1,e198⟩] []) (.leaf [⟨1,e8⟩,⟨1,e64⟩,⟨1,e146⟩,⟨1,e159⟩,⟨1,e206⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e28⟩,⟨1,e167⟩,⟨1,e186⟩,⟨1,e200⟩] [])) (.leaf [⟨1,e44⟩,⟨1,e69⟩,⟨2,e117⟩,⟨1,e207⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e32⟩,⟨1,e167⟩,⟨1,e187⟩,⟨1,e196⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e85⟩,⟨2,e143⟩,⟨1,e181⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e25⟩,⟨1,e167⟩,⟨2,e177⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e26⟩,⟨2,e163⟩,⟨1,e201⟩] []))) (.leaf [⟨1,e17⟩,⟨1,e33⟩,⟨2,e161⟩,⟨1,e201⟩] [])) (.leaf [⟨1,e19⟩,⟨3,e141⟩,⟨1,e201⟩] [])) (.leaf [⟨1,e20⟩,⟨1,e65⟩,⟨3,e134⟩] [])) (.leaf [⟨1,e69⟩,⟨3,e122⟩,⟨1,e202⟩] [])) (.leaf [⟨1,e49⟩,⟨1,e85⟩,⟨2,e116⟩,⟨1,e167⟩] []))
private def table : List (Entry scheme) := [m1,m8,m10,m15,m17,m19,m20,m24,m25,m26,m28,m32,m33,m42,m44,m49,m64,m65,m69,m85,m116,m117,m118,m122,m125,m134,m137,m141,m143,m145,m146,m159,m161,m163,m165,m167,m171,m176,m177,m181,m185,m186,m187,m192,m196,m198,m200,m201,m202,m204,m205,m206,m207]
theorem region1 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [] ?_ [] [] tree ?_
  · simp
  · decide +kernel

end MMSConjecture.SignBlockN37P23
