import MMSConjecture.SignBlock37P14Part0001
namespace MMSConjecture.SignBlockN37P14
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e375 (.split e1 (.split e387 (.split e373 (.split e425 (.split e374 (.split e422 (.split e2 (.leaf [⟨1,e67⟩,⟨1,e378⟩,⟨3,e405⟩] []) (.leaf [⟨1,e2⟩,⟨1,e389⟩,⟨1,e403⟩,⟨1,e431⟩,⟨1,e440⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e393⟩,⟨1,e404⟩,⟨1,e422⟩,⟨1,e436⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e374⟩,⟨1,e412⟩,⟨1,e428⟩,⟨1,e436⟩] [])) (.leaf [⟨1,e3⟩,⟨1,e394⟩,⟨1,e412⟩,⟨2,e425⟩] [])) (.leaf [⟨1,e15⟩,⟨1,e373⟩,⟨1,e404⟩,⟨1,e432⟩,⟨1,e436⟩] [])) (.split e425 (.split e39 (.split e10 (.leaf [⟨1,e20⟩,⟨1,e383⟩,⟨1,e411⟩,⟨1,e424⟩,⟨1,e427⟩] []) (.split e398 (.split e423 (.split e51 (.split e415 (.split e424 (.leaf [⟨1,e2⟩,⟨2,e377⟩,⟨2,e435⟩] []) (.leaf [⟨1,e10⟩,⟨1,e387⟩,⟨1,e403⟩,⟨1,e424⟩,⟨1,e431⟩] [])) (.split e378 (.split e3 (.leaf [⟨1,e84⟩,⟨1,e380⟩,⟨3,e401⟩] []) (.leaf [⟨1,e3⟩,⟨1,e387⟩,⟨1,e415⟩,⟨1,e429⟩,⟨1,e431⟩] [])) (.leaf [⟨1,e4⟩,⟨1,e378⟩,⟨1,e415⟩,⟨1,e432⟩,⟨1,e436⟩] []))) (.leaf [⟨1,e51⟩,⟨1,e355⟩,⟨1,e387⟩,⟨1,e416⟩,⟨1,e429⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e387⟩,⟨1,e416⟩,⟨1,e423⟩,⟨1,e429⟩] [])) (.leaf [⟨1,e10⟩,⟨1,e387⟩,⟨2,e398⟩,⟨1,e441⟩] []))) (.leaf [⟨1,e39⟩,⟨1,e387⟩,⟨1,e408⟩,⟨1,e441⟩] [])) (.leaf [⟨1,e4⟩,⟨2,e387⟩,⟨2,e425⟩] []))) (.split e5 (.split e385 (.split e390 (.split e15 (.split e20 (.leaf [⟨1,e321⟩,⟨1,e356⟩,⟨2,e377⟩,⟨1,e421⟩] []) (.leaf [⟨1,e20⟩,⟨1,e379⟩,⟨1,e411⟩,⟨1,e423⟩,⟨1,e431⟩] [])) (.split e373 (.split e421 (.split e201 (.split e415 (.split e435 (.split e423 (.split e84 (.leaf [⟨2,e1⟩,⟨1,e288⟩,⟨2,e307⟩,⟨1,e374⟩,⟨6,e376⟩,⟨3,e440⟩] []) (.leaf [⟨1,e84⟩,⟨1,e382⟩,⟨1,e402⟩,⟨1,e406⟩] [])) (.leaf [⟨1,e15⟩,⟨1,e384⟩,⟨1,e416⟩,⟨1,e423⟩,⟨1,e427⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e393⟩,⟨1,e404⟩,⟨1,e432⟩,⟨1,e435⟩] [])) (.leaf [⟨1,e1⟩,⟨1,e389⟩,⟨1,e415⟩,⟨1,e428⟩,⟨1,e432⟩] [])) (.leaf [⟨1,e201⟩,⟨1,e343⟩,⟨1,e394⟩,⟨1,e432⟩] [])) (.leaf [⟨1,e15⟩,⟨1,e394⟩,⟨1,e408⟩,⟨2,e421⟩] [])) (.leaf [⟨1,e15⟩,⟨2,e373⟩,⟨1,e432⟩,⟨1,e441⟩] []))) (.leaf [⟨1,e1⟩,⟨1,e390⟩,⟨1,e413⟩,⟨1,e429⟩,⟨1,e432⟩] [])) (.leaf [⟨1,e1⟩,⟨2,e385⟩,⟨1,e429⟩,⟨1,e433⟩] [])) .stored)) (.leaf [⟨1,e4⟩,⟨3,e375⟩,⟨1,e433⟩] []))
private def table : List (Entry scheme) := [m1,m2,m3,m4,m5,m10,m15,m20,m39,m51,m67,m84,m201,m288,m307,m321,m343,m355,m356,m373,m374,m375,m376,m377,m378,m379,m380,m382,m383,m384,m385,m387,m389,m390,m393,m394,m398,m401,m402,m403,m404,m405,m406,m408,m411,m412,m413,m415,m416,m421,m422,m423,m424,m425,m427,m428,m429,m431,m432,m433,m435,m436,m440,m441]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e375],[e5,e1]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignBlockN37P14
