import AharoniBerger.LeftDefs

namespace AharoniBerger.Shape5

/-- Incidence mask after a relabeling of the five colors. -/
def rename (p : Fin 5 → Fin 5) (x : Nat) : Nat :=
  (if x.testBit (0:Fin 5).val then 2^(p 0).val else 0) |||
  (if x.testBit (1:Fin 5).val then 2^(p 1).val else 0) |||
  (if x.testBit (2:Fin 5).val then 2^(p 2).val else 0) |||
  (if x.testBit (3:Fin 5).val then 2^(p 3).val else 0) |||
  (if x.testBit (4:Fin 5).val then 2^(p 4).val else 0)

private theorem part (p : Fin 5 → Fin 5) (hp : ∀ a b, p a = p b → a=b)
    (x : Nat) (c i : Fin 5) :
    (if x.testBit i.val then 2^(p i).val else 0).testBit (p c).val =
      (x.testBit i.val && decide (i=c)) := by
  have h : (p i).val = (p c).val ↔ i=c := ⟨fun h => hp _ _ (Fin.ext h), fun h => h ▸ rfl⟩
  split <;> simp_all [Nat.testBit_two_pow]

theorem rename_bit (p : Fin 5 → Fin 5) (hp : ∀ a b, p a = p b → a=b)
    (x : Nat) (c : Fin 5) :
    x.testBit c.val = (rename p x).testBit (p c).val := by
  simp only [rename, Nat.testBit_or]
  rw [part p hp x c 0, part p hp x c 1, part p hp x c 2, part p hp x c 3, part p hp x c 4]
  have h : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
  rcases h with h|h|h|h|h <;> subst c <;> simp +decide

end AharoniBerger.Shape5
