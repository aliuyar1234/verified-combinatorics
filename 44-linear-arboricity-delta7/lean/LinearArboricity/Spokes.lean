import LinearArboricity.Segments

namespace LinearArboricity.Solution

private def matchingIndex (i j : Fin 4) : Fin 3 := ⟨((i.val ^^^ j.val) - 1)%3, by omega⟩
private theorem exchange (i j k l : Fin 4) (ij : i ≠ j) (kl : k ≠ l)
    (sep : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) : matchingIndex i j = matchingIndex k l := by
  exact (by decide : ∀ i j k l : Fin 4, i ≠ j → k ≠ l → i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l →
    matchingIndex i j = matchingIndex k l) i j k l ij kl sep

private theorem symmetric_index : ∀ i j, matchingIndex i j = matchingIndex j i := by decide

private theorem matchingCover (R : Fin 4 → Fin 4 → Prop)
    (ne : ∀ i j, R i j → i ≠ j) (sym : ∀ i j, R i j → R j i)
    (unique : ∀ i j k, R i j → R i k → j = k) :
    ∃ m, ∀ i j, R i j → matchingIndex i j = m := by
  classical
  by_cases h : ∃ i j, R i j
  · obtain ⟨p,q,pq⟩ := h
    refine ⟨matchingIndex p q, fun i j ij => ?_⟩
    by_cases ip : i = p
    · subst i; rw [unique p j q ij pq]
    by_cases iq : i = q
    · subst i; rw [unique q j p ij (sym _ _ pq), symmetric_index]
    by_cases jp : j = p
    · subst j; rw [unique p i q (sym _ _ ij) pq, symmetric_index]
    by_cases jq : j = q
    · subst j; rw [unique q i p (sym _ _ ij) (sym _ _ pq)]
    exact exchange _ _ _ _ (ne _ _ ij) (ne _ _ pq) ⟨ip,iq,jp,jq⟩
  · exact ⟨0, by grind⟩

private def digit (code : Nat) (i : Nat) : Fin 3 := ⟨(code / 3^i)%3, by omega⟩
private def encode4 (f : Fin 4 → Fin 3) := (f 0).val + 3*(f 1).val + 9*(f 2).val + 27*(f 3).val
private def encode3 (f : Fin 3 → Fin 3) := (f 0).val + 3*(f 1).val + 9*(f 2).val

private theorem decode4 (f : Fin 4 → Fin 3) (i : Fin 4) : digit (encode4 f) i.val = f i := by
  apply Fin.ext
  match i with
  | 0 | 1 | 2 => dsimp [digit, encode4]; omega
  | 3 => change ((encode4 f / 27) % 3) = (f 3).val; unfold encode4; omega
private theorem decode3 (f : Fin 3 → Fin 3) (i : Fin 3) : digit (encode3 f) i.val = f i := by
  apply Fin.ext
  match i with
  | 0 | 1 | 2 => dsimp [digit, encode3]; omega

private def Good (b m z : Nat) : Prop :=
  (∀ i : Fin 4, digit z i.val ≠ digit b i.val) ∧
  (∀ i j : Fin 4, i ≠ j → digit z i.val = digit z j.val →
      matchingIndex i j ≠ digit m (digit z i.val).val) ∧
  (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      digit z i.val = digit z j.val → digit z i.val ≠ digit z k.val)
private instance (b m z) : Decidable (Good b m z) := inferInstanceAs (Decidable (_ ∧ _))

-- The four slots each exclude one color. For each of the three colors,
-- one perfect matching contains every pair of slots on the same old path.
private theorem fourSpokes : ∀ b : Fin 81, ∀ m : Fin 27, ∃ z : Fin 81, Good b m z := by
  decide +kernel

theorem selectSpokes {n} (S : Fin 3 → Segments n) (w : Fin 4 → Fin n)
    (inj : ∀ i j, w i = w j → i = j)
    (cap : ∀ i, (S 0).used (w i) + (S 1).used (w i) + (S 2).used (w i) ≤ 3) :
    ∃ col : Fin 4 → Fin 3, (∀ i, (S (col i)).used (w i) ≤ 1) ∧
      (∀ i j, i ≠ j → col i = col j → (S (col i)).row (w i) ≠ (S (col i)).row (w j)) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → col i = col j → col i ≠ col k) := by
  classical
  have blocked (i) : ∃ b : Fin 3, ∀ c : Fin 3, c ≠ b → (S c).used (w i) ≤ 1 := by
    have := cap i
    by_cases h : (S 0).used (w i) > 1
    · exact ⟨0, by intro c ne; match c with | 0 | 1 | 2 => first | exact False.elim (ne rfl) | omega⟩
    by_cases hh : (S 1).used (w i) > 1
    · exact ⟨1, by intro c ne; match c with | 0 | 1 | 2 => first | exact False.elim (ne rfl) | omega⟩
    exact ⟨2, by intro c ne; match c with | 0 | 1 | 2 => first | exact False.elim (ne rfl) | omega⟩
  let b i := (blocked i).choose
  let R (c : Fin 3) (i j : Fin 4) := i ≠ j ∧ (S c).used (w i) ≤ 1 ∧
    (S c).used (w j) ≤ 1 ∧ (S c).row (w i) = (S c).row (w j)
  have excluded (c) : ∃ m, ∀ i j, R c i j → matchingIndex i j = m := by
    apply matchingCover _ (fun _ _ h => h.1) (by unfold R; grind)
    rintro i j k ⟨ij,hi,hj,rj⟩ ⟨ik,_,hk,rk⟩
    exact inj _ _ ((S c).endpointPair (fun e => ij (inj _ _ e)) (fun e => ik (inj _ _ e))
      rj.symm rk.symm hi hj hk)
  let m c := (excluded c).choose
  obtain ⟨z, good⟩ := fourSpokes ⟨encode4 b, by unfold encode4; omega⟩ ⟨encode3 m, by unfold encode3; omega⟩
  let col (i : Fin 4) := digit z i.val
  have allowed (i) : (S (col i)).used (w i) ≤ 1 := (blocked i).choose_spec _ (by
    change col i ≠ b i
    rw [← decode4 b i]; exact good.1 i)
  refine ⟨col, allowed, ?_, good.2.2⟩
  intro i j ij eq he
  have h : R (col i) i j := ⟨ij, allowed i, eq ▸ allowed j, he⟩
  exact good.2.1 _ _ ij eq ((excluded _).choose_spec _ _ h |>.trans (decode3 m _).symm)

end LinearArboricity.Solution
