import MMSConjecture.GroupSchemeCertificate

namespace MMSConjecture.Grouped.N39
open MMSConjecture.GroupScheme

def scheme : Design := ⟨16,7,43680,14,[⟨4,0,33⟩,⟨3,2,13⟩]⟩

theorem admissible : Admissible scheme := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro c hc
    simp only [scheme,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide

end MMSConjecture.Grouped.N39
