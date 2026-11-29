import MMSConjecture.SignBlock35P15Part0001
namespace MMSConjecture.SignBlockN35P15
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e538 (.split e439 (.split e406 (.split e611 (.split e473 (.split e528 (.split e408 (.split e670 (.leaf [⟨2,e428⟩,⟨1,e457⟩,⟨9,e585⟩,⟨2,e695⟩] []) (.leaf [⟨1,e228⟩,⟨1,e410⟩,⟨1,e594⟩,⟨1,e653⟩,⟨1,e670⟩] [])) (.split e551 (.split e628 (.split e651 (.split e200 (.split e574 (.split e463 (.split e440 (.split e452 (.split e187 (.split e476 (.split e505 (.leaf [⟨1,e407⟩,⟨1,e588⟩,⟨1,e630⟩,⟨1,e638⟩,⟨1,e676⟩] []) (.leaf [⟨1,e229⟩,⟨1,e412⟩,⟨1,e505⟩,⟨1,e654⟩,⟨1,e671⟩] [])) (.leaf [⟨2,e6⟩,⟨1,e335⟩,⟨1,e412⟩,⟨2,e476⟩,⟨1,e594⟩,⟨1,e666⟩,⟨1,e683⟩] [])) (.leaf [⟨1,e187⟩,⟨1,e408⟩,⟨1,e578⟩,⟨1,e683⟩] [])) (.leaf [⟨1,e291⟩,⟨1,e452⟩,⟨1,e583⟩,⟨1,e683⟩] [])) (.leaf [⟨2,e302⟩,⟨1,e346⟩,⟨1,e413⟩,⟨1,e418⟩,⟨2,e440⟩,⟨1,e595⟩,⟨1,e667⟩] [])) (.leaf [⟨1,e233⟩,⟨1,e413⟩,⟨1,e463⟩,⟨1,e672⟩] [])) (.leaf [⟨1,e244⟩,⟨1,e408⟩,⟨2,e574⟩,⟨1,e655⟩] [])) (.leaf [⟨1,e200⟩,⟨1,e408⟩,⟨1,e595⟩,⟨1,e650⟩] [])) (.leaf [⟨1,e236⟩,⟨1,e408⟩,⟨1,e595⟩,⟨2,e651⟩] [])) (.leaf [⟨1,e288⟩,⟨1,e408⟩,⟨1,e584⟩,⟨2,e628⟩] [])) (.leaf [⟨1,e248⟩,⟨1,e408⟩,⟨2,e551⟩] []))) (.leaf [⟨1,e350⟩,⟨1,e410⟩,⟨2,e528⟩] [])) (.leaf [⟨1,e16⟩,⟨2,e473⟩,⟨1,e667⟩] [])) (.leaf [⟨1,e410⟩,⟨1,e601⟩,⟨2,e611⟩] [])) (.split e529 (.split e466 .stored (.leaf [⟨1,e29⟩,⟨3,e466⟩] [])) (.leaf [⟨1,e351⟩,⟨1,e406⟩,⟨2,e529⟩] []))) (.leaf [⟨1,e351⟩,⟨1,e413⟩,⟨2,e439⟩] [])) (.leaf [⟨1,e363⟩,⟨1,e410⟩,⟨3,e538⟩] []))
private def table : List (Entry scheme) := [m6,m16,m29,m187,m200,m228,m229,m233,m236,m244,m248,m288,m291,m302,m335,m346,m350,m351,m363,m406,m407,m408,m410,m412,m413,m418,m428,m439,m440,m452,m457,m463,m466,m473,m476,m505,m528,m529,m538,m551,m574,m578,m583,m584,m585,m588,m594,m595,m601,m611,m628,m630,m638,m650,m651,m653,m654,m655,m666,m667,m670,m671,m672,m676,m683,m695]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e466,e529,e439,e538],[e406]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignBlockN35P15
