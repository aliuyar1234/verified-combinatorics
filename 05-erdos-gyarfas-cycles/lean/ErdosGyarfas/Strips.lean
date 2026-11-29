import ErdosGyarfas.Local

namespace ErdosGyarfas.Strips

open Local
variable {n : Nat} {G : FinGraph n}
abbrev V (n : Nat) := Fin n

/-- The list includes each departing vertex and omits the final arrival. -/
inductive Walk (G : FinGraph n) : V n → List (V n) → V n → Prop where
  | nil (x) : Walk G x [] x
  | step {x y z xs} : Edge G x y → Walk G y xs z → Walk G x (x::xs) z

private theorem nextEdge {x xs z} (w : Walk G x xs z) (i : Nat) (hi : i < xs.length) :
    Edge G xs[i] (xs[i+1]?.getD z) := by
  induction w generalizing i with
  | nil => simp at hi
  | @step a b c rs ab rest ih =>
    cases i with
    | zero =>
      cases rest <;> simpa using ab
    | succ j =>
      simpa using ih j (by simpa using hi)

theorem walkCycle {x xs} (w : Walk G x xs x) (nd : xs.Nodup) (h : 3 ≤ xs.length) :
    G.HasCycleOfLen xs.length := by
  apply cycleFromList xs h nd
  intro i
  have e := nextEdge w i.val i.isLt
  by_cases hl : i.val + 1 < xs.length
  · simpa [Nat.mod_eq_of_lt hl, hl] using e
  · have eq : i.val + 1 = xs.length := by omega
    have head : xs[0] = x := by cases w <;> simp_all
    simpa [eq, head, List.get_eq_getElem] using e

/-- Each listed base can reach the next base directly or via its spare vertex. -/
inductive Strip (G : FinGraph n) : V n → List (V n × V n) → V n → Prop where
  | nil (x) : Strip G x [] x
  | step {x y s z bs} : Edge G x y → Edge G x s → Edge G s y →
      Strip G y bs z → Strip G x ((x,s)::bs) z

def vertices {α} (bs : List (α × α)) := bs.flatMap fun (x,s) => [x,s]

theorem realize {x bs z} (s : Strip G x bs z) {t : Nat} (ht : t ≤ bs.length) :
    ∃ xs, Walk G x xs z ∧ xs.Sublist (vertices bs) ∧ xs.length = bs.length + t := by
  induction s generalizing t with
  | nil =>
    have : t = 0 := by simpa using ht
    subst t
    exact ⟨[], .nil _, .slnil, rfl⟩
  | @step a b spare z tail ab asp spb rest ih =>
    cases t with
    | zero =>
      obtain ⟨xs, w, sub, len⟩ := ih (Nat.zero_le _)
      exact ⟨a::xs, .step ab w, (sub.cons spare).cons_cons a, by simp [len]⟩
    | succ u =>
      obtain ⟨xs, w, sub, len⟩ := ih (show u ≤ tail.length by simpa using ht)
      exact ⟨a::spare::xs, .step asp (.step spb w), (sub.cons_cons spare).cons_cons a,
        by simp [len]; omega⟩

theorem powerInInterval {m : Nat} (h : 2 ≤ m) :
    ∃ k, 2 ≤ k ∧ m ≤ 2^k ∧ 2^k ≤ 2*m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases base : m < 2
    · exact ⟨2, by decide, by omega, by omega⟩
    obtain ⟨k, hk, lower, upper⟩ := ih (by omega)
    by_cases eq : 2^k = m
    · exact ⟨k+1, by omega, by rw [Nat.pow_succ, eq]; omega,
          by rw [Nat.pow_succ, eq]; omega⟩
    exact ⟨k, hk, by omega, by omega⟩

theorem closedStrip {x bs} (s : Strip G x bs x) (nd : (vertices bs).Nodup)
    (hl : 2 ≤ bs.length) : G.HasPow2Cycle := by
  obtain ⟨k, hk, lower, upper⟩ := powerInInterval hl
  obtain ⟨xs, w, sub, len⟩ := realize s (t := 2^k - bs.length) (by omega)
  have eq : xs.length = 2^k := by omega
  have big : 4 ≤ 2^k := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  exact ⟨xs.length, ⟨k, hk, eq⟩, walkCycle w (nd.sublist sub) (by omega)⟩

end ErdosGyarfas.Strips
