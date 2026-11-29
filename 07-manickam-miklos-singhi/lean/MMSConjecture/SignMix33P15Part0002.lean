import MMSConjecture.SignMix33P15Part0001
namespace MMSConjecture.SignMixN33P15
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e122 (.split e13 (.split e138 (.split e16 (.leaf [⟨2,e2⟩,⟨2,e17⟩,⟨2,e229⟩,⟨1,e308⟩,⟨1,e389⟩,⟨1,e478⟩] []) (.split e213 (.split e69 (.split e197 (.split e317 (.split e187 (.split e422 (.split e232 (.leaf [⟨2,e0⟩,⟨2,e14⟩,⟨2,e248⟩,⟨1,e374⟩,⟨1,e434⟩,⟨1,e466⟩] []) (.leaf [⟨1,e1⟩,⟨1,e6⟩,⟨1,e15⟩,⟨1,e16⟩,⟨2,e232⟩,⟨1,e353⟩,⟨1,e479⟩,⟨1,e482⟩] [])) (.leaf [⟨1,e2⟩,⟨1,e15⟩,⟨1,e235⟩,⟨1,e422⟩] [])) (.leaf [⟨1,e7⟩,⟨1,e16⟩,⟨1,e187⟩,⟨1,e383⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e16⟩,⟨1,e250⟩,⟨1,e317⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e16⟩,⟨1,e197⟩,⟨1,e370⟩] [])) (.leaf [⟨1,e8⟩,⟨1,e16⟩,⟨1,e69⟩,⟨1,e528⟩] [])) (.leaf [⟨1,e9⟩,⟨1,e16⟩,⟨1,e213⟩,⟨1,e352⟩] []))) (.leaf [⟨1,e9⟩,⟨1,e20⟩,⟨1,e138⟩,⟨1,e352⟩] [])) .stored) (.leaf [⟨1,e11⟩,⟨1,e24⟩,⟨2,e122⟩] []))
private def table : List (Entry scheme) := [m0,m1,m2,m6,m7,m8,m9,m11,m13,m14,m15,m16,m17,m20,m24,m69,m122,m138,m187,m197,m213,m229,m232,m235,m248,m250,m308,m317,m352,m353,m370,m374,m383,m389,m422,m434,m466,m478,m479,m482,m528]
theorem region2 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e122],[e13]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z; exact region1
  · decide +kernel

end MMSConjecture.SignMixN33P15
