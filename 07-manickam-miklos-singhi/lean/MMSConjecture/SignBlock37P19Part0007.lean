import MMSConjecture.SignBlock37P19Part0001
import MMSConjecture.SignBlock37P19Part0002
import MMSConjecture.SignBlock37P19Part0006
namespace MMSConjecture.SignBlockN37P19
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e167 (.leaf [⟨1,e455⟩,⟨6,e705⟩,⟨1,e712⟩] []) (.split e782 (.split e504 (.split e461 (.leaf [⟨1,e486⟩,⟨1,e493⟩,⟨1,e534⟩,⟨1,e538⟩,⟨1,e557⟩,⟨1,e565⟩,⟨1,e583⟩,⟨1,e643⟩,⟨2,e687⟩] []) (.leaf [⟨1,e461⟩,⟨1,e566⟩,⟨1,e585⟩,⟨1,e616⟩,⟨1,e703⟩] [])) (.leaf [⟨1,e494⟩,⟨2,e504⟩,⟨1,e612⟩,⟨1,e743⟩] [])) (.split e755 (.split e684 .stored (.leaf [⟨1,e79⟩,⟨3,e684⟩] [])) (.split e170 (.split e684 (.split e513 (.split e685 .stored (.leaf [⟨1,e85⟩,⟨2,e685⟩,⟨1,e755⟩] [])) (.leaf [⟨1,e191⟩,⟨1,e288⟩,⟨1,e513⟩,⟨2,e755⟩] [])) (.leaf [⟨1,e89⟩,⟨2,e684⟩,⟨1,e755⟩] [])) (.split e618 (.split e523 .stored (.leaf [⟨1,e170⟩,⟨1,e297⟩,⟨1,e523⟩,⟨2,e755⟩] [])) (.leaf [⟨1,e167⟩,⟨1,e170⟩,⟨1,e618⟩,⟨2,e755⟩] []))))))
private def table : List (Entry scheme) := [m79,m85,m89,m167,m170,m191,m288,m297,m455,m461,m486,m493,m494,m504,m513,m523,m534,m538,m557,m565,m566,m583,m585,m612,m616,m618,m643,m684,m685,m687,m703,m705,m712,m743,m755,m782]
theorem region7 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e523,e618],[e170,e755,e782,e167]⟩,⟨[e685,e513,e684,e170],[e755,e782,e167]⟩,⟨[e684,e755],[e782,e167]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact region1
    · exact region2
    · exact region6
  · decide +kernel

end MMSConjecture.SignBlockN37P19
