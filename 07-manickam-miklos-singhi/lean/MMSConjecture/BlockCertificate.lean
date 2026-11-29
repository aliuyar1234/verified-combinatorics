import MMSConjecture.SignCertificate
import MMSConjecture.BlockPopulation

namespace MMSConjecture.SignCertificate

private theorem encoding_eq_digits (bs : List Bool) : binaryEncoding bs=Packed.digits 1 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change binaryEncoding bs <<< 1 ||| b.toNat=Packed.digits 1 bs <<< 1 ||| b.toNat
    rw [ih]

def Tree.checkCount (count : Nat → Nat) (k threshold mask : Nat) (pos neg : List (Box n)) : Tree n → Bool
  | .split s left right => decide (s.length=k+1) &&
      left.checkCount count k threshold (fullMask 1 s ||| mask) (s::pos) neg &&
      right.checkCount count k threshold mask pos (s::neg)
  | .leaf ns ps b => ns.all (fun r => neg.contains r.2 ||
      (decide (r.2.length=k+1) && (decide (threshold≤dominanceCount [r.2]) || decide (threshold ≤ count (fullMask 1 r.2 ||| mask))))) &&
    ps.all (fun r => pos.contains r.2) && ns.any (fun r => decide (0<r.1)) && dualOK ns ps b

private theorem soundCount {n k threshold : Nat} (count : Nat → Nat)
    (valid : ∀ bs, count (binaryEncoding bs)≤bs.countP id) (w : Fin (n+1) → Int)
    (hs : ∀ i j, i≤j → w j≤w i) (ht : 0≤totalSum w)
    (hno : ¬ binom n k≤nonnegKSubsetCount (k+1) w)
    (goal : binom n k≤threshold) (tree : Tree (n+1))
    (pos neg : List (Box (n+1))) (hp : ∀ s ∈ pos, s.length=k+1 ∧ 0≤subsetSum w s)
    (hn : ∀ s ∈ neg, subsetSum w s<0) (ok : tree.checkCount count k threshold (fullUnion 1 pos) pos neg) : False := by
  induction tree generalizing pos neg with
  | split s l r hl hr =>
    simp only [Tree.checkCount,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : 0≤subsetSum w s
    · refine hl (s::pos) neg ?_ hn ?_
      · intro t hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | exact ⟨ok.1.1,h⟩ | exact hp t hm
      · exact ok.1.2
    · apply hr pos (s::neg) hp _ ok.2
      intro t hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | exact Int.lt_of_not_ge h | exact hn t hm
  | leaf ns ps b =>
    simp only [Tree.checkCount,Bool.and_eq_true,List.all_eq_true] at ok
    apply dual_contradiction hs ht ns ps b _ _ ok.1.2 ok.2
    · intro r hr
      have h := ok.1.1.1 r hr
      simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
      rcases h with h|⟨len,cnt⟩
      · exact hn _ h
      · rcases cnt with root|union
        · apply dominance_negative (n:=n+1) (k:=k+1) hs (by simpa using hno) r.2 [] (by simp)
          · simpa using len
          · simpa using Nat.le_trans goal root
        · apply full_negative_via_count (n:=n+1) (k:=k+1) count valid hs (by simpa using hno) r.2 pos len hp
          · simpa using Nat.le_trans goal union
    · intro r hr; exact hp _ (List.contains_iff_mem.mp (ok.1.1.2 r hr)) |>.2

theorem provesBlocks {n k threshold pairs steps : Nat} (tree : Tree (n+1))
    (goal : binom n k≤threshold)
    (ok : tree.checkCount (Packed.blockPopulation 1 pairs steps) k threshold 0 [] []) :
    MMSHolds (n+1) (k+1) := by
  apply sorted_indices; intro w hs ht; apply Classical.byContradiction; intro hno
  apply soundCount (Packed.blockPopulation 1 pairs steps) _ w hs ht hno goal tree [] [] (by simp) (by simp) ok
  intro bs; rw [encoding_eq_digits]; exact Packed.blockPopulation_le pairs steps bs

/-- A sign assignment is impossible in any sorted counterexample. -/
def Excludes (n k : Nat) (pos neg : List (Box (n+1))) : Prop :=
  ∀ (w : Fin (n+1) → Int), (∀ i j, i≤j → w j≤w i) → 0≤totalSum w →
    ¬ binom n k≤nonnegKSubsetCount (k+1) w →
    (∀ s∈pos, s.length=k+1 ∧ 0≤subsetSum w s) → (∀ s∈neg, subsetSum w s<0) → False

theorem excludesBlocks {n k threshold pairs steps mask : Nat} {pos neg : List (Box (n+1))}
    (tree : Tree (n+1)) (goal : binom n k≤threshold) (eqMask : fullUnion 1 pos=mask)
    (ok : tree.checkCount (Packed.blockPopulation 1 pairs steps) k threshold mask pos neg) :
    Excludes n k pos neg := by
  intro w hs ht hno hp hn
  apply soundCount (Packed.blockPopulation 1 pairs steps) _ w hs ht hno goal tree pos neg hp hn
  · simpa only [eqMask] using ok
  · intro bs; rw [encoding_eq_digits]; exact Packed.blockPopulation_le pairs steps bs

theorem splitExcludes {n k : Nat} {pos neg : List (Box (n+1))} (s : Box (n+1))
    (len : s.length=k+1) (left : Excludes n k (s::pos) neg) (right : Excludes n k pos (s::neg)) :
    Excludes n k pos neg := by
  intro w hs ht hno hp hn
  by_cases h : 0≤subsetSum w s
  · apply left w hs ht hno _ hn
    intro t hm; rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨len,h⟩
    · exact hp _ hm
  · apply right w hs ht hno hp
    intro t hm; rcases List.mem_cons.mp hm with rfl|hm
    · exact Int.lt_of_not_ge h
    · exact hn _ hm

theorem provesExcludes {n k : Nat} (closed : Excludes n k [] []) : MMSHolds (n+1) (k+1) := by
  apply sorted_indices; intro w hs ht; apply Classical.byContradiction; intro hno
  exact closed w hs ht hno (by simp) (by simp)

end MMSConjecture.SignCertificate
