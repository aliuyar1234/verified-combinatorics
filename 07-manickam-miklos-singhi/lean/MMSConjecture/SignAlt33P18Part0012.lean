import MMSConjecture.SignAlt33P18Part0011
namespace MMSConjecture.SignAltN33P18
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e533 .stored (.leaf [⟨1,e125⟩,⟨4,e533⟩] []))
private def table : List (Entry scheme) := [m125,m533]
theorem region12 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e533],[]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region11
  · decide +kernel

end MMSConjecture.SignAltN33P18
