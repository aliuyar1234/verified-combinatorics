import MMSConjecture.SignBlock35P23Part0001
namespace MMSConjecture.SignBlockN35P23
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e81 (.split e34 (.split e151 (.split e0 (.leaf [⟨1,e4⟩,⟨1,e103⟩,⟨1,e112⟩,⟨1,e126⟩,⟨1,e145⟩] []) (.leaf [⟨1,e0⟩,⟨1,e104⟩,⟨1,e113⟩,⟨1,e127⟩,⟨1,e141⟩] [])) (.leaf [⟨1,e40⟩,⟨1,e46⟩,⟨1,e129⟩,⟨1,e151⟩,⟨1,e158⟩] [])) (.split e159 (.leaf [⟨1,e1⟩,⟨3,e97⟩,⟨1,e140⟩] []) (.split e100 .stored (.leaf [⟨1,e34⟩,⟨3,e100⟩,⟨1,e159⟩] [])))) (.leaf [⟨1,e15⟩,⟨3,e81⟩,⟨1,e149⟩] []))
private def table : List (Entry scheme) := [m0,m1,m4,m15,m34,m40,m46,m81,m97,m100,m103,m104,m112,m113,m126,m127,m129,m140,m141,m145,m149,m151,m158,m159]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e100,e81],[e159,e34]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignBlockN35P23
