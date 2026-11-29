import MMSConjecture.SignCertificate
import MMSConjecture.BinaryPopulation

namespace MMSConjecture.SignCertificate

private theorem encoding_eq_digits (bs : List Bool) : binaryEncoding bs=Packed.digits 1 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change binaryEncoding bs <<< 1 ||| b.toNat=Packed.digits 1 bs <<< 1 ||| b.toNat
    rw [ih]

def Tree.checkBinary (k threshold d columns mask : Nat) (pos neg : List (Box n)) : Tree n → Bool
  | .split s left right => decide (s.length=k+1) &&
      left.checkBinary k threshold d columns (fullMask 1 s ||| mask) (s::pos) neg &&
      right.checkBinary k threshold d columns mask pos (s::neg)
  | .leaf ns ps b => ns.all (fun r => neg.contains r.2 ||
      (decide (r.2.length=k+1) && (decide (threshold≤dominanceCount [r.2]) || decide (threshold ≤ Packed.population d columns (fullMask 1 r.2 ||| mask))))) &&
    ps.all (fun r => pos.contains r.2) && ns.any (fun r => decide (0<r.1)) && dualOK ns ps b

private theorem soundBinary {n k threshold d columns : Nat} (hd : 0<d) (w : Fin (n+1) → Int)
    (hs : ∀ i j, i≤j → w j≤w i) (ht : 0≤totalSum w)
    (hno : ¬ binom n k≤nonnegKSubsetCount (k+1) w)
    (goal : binom n k≤threshold) (tree : Tree (n+1))
    (pos neg : List (Box (n+1))) (hp : ∀ s ∈ pos, s.length=k+1 ∧ 0≤subsetSum w s)
    (hn : ∀ s ∈ neg, subsetSum w s<0) (ok : tree.checkBinary k threshold d columns (fullUnion 1 pos) pos neg) : False := by
  induction tree generalizing pos neg with
  | split s l r hl hr =>
    simp only [Tree.checkBinary,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : 0≤subsetSum w s
    · refine hl (s::pos) neg ?_ hn ?_
      · intro t hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | exact ⟨ok.1.1,h⟩ | exact hp t hm
      · exact ok.1.2
    · apply hr pos (s::neg) hp _ ok.2
      intro t hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | exact Int.lt_of_not_ge h | exact hn t hm
  | leaf ns ps b =>
    simp only [Tree.checkBinary,Bool.and_eq_true,List.all_eq_true] at ok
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
        · apply full_negative_via_count (n:=n+1) (k:=k+1) (Packed.population d columns) _ hs (by simpa using hno) r.2 pos len hp
          · simpa using Nat.le_trans goal union
          · intro bs
            rw [encoding_eq_digits]; exact Packed.population_le hd columns bs
    · intro r hr; exact hp _ (List.contains_iff_mem.mp (ok.1.1.2 r hr)) |>.2

theorem provesBinary {n k threshold d columns : Nat} (tree : Tree (n+1)) (hd : 0<d) (goal : binom n k≤threshold)
    (ok : tree.checkBinary k threshold d columns 0 [] []) : MMSHolds (n+1) (k+1) := by
  apply sorted_indices; intro w hs ht; apply Classical.byContradiction; intro hno
  apply soundBinary hd w hs ht hno goal tree [] [] (by simp) (by simp)
  exact ok

end MMSConjecture.SignCertificate
