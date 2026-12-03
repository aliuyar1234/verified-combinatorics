import InducibilityP4.SevenObjective
import InducibilityP4.Canon7

namespace InducibilityP4.SevenObjective
open Canon Flags

/-- A correction that is nonnegative in iid expectation may be added to the local score.
The host test uses the same normalization as the seven-vertex integer certificate. -/
theorem upper_of_correction {p q : Nat} (hq : 0 < q)
    (corr : {n : Nat} → FinGraph n → List (Fin n) → Int)
    (map_corr : ∀ {n m} (G : FinGraph n) (f : Fin m → Fin n) xs,
      corr G (xs.map f) = corr (G.pullback f) xs)
    (mean : ∀ n (G : FinGraph n), 0 ≤ sample (List.finRange n) 7 (corr G))
    (hosts : ∀ H : FinGraph 7,
      144 * (q : Int) * subsetCount H +
        symmetrize (orders 7) (corr H) (List.finRange 7) ≤ 5040 * (p : Int)) :
    Target_InducibilityP4_AllOrders p q := by
  refine ⟨hq, ?_⟩
  intro n G
  cases n with
  | zero => simp [FinGraph.p4DirectedCount, FinGraph.sumFin_eq_sum]
  | succ k =>
    let n := k+1
    let V := List.finRange n
    let S {m : Nat} (H : FinGraph m) := fun xs =>
      ((q : Int)*12) * directedPath H xs + corr H xs
    have check (H : FinGraph 7) :
        symmetrize (orders 7) (S H) (List.finRange 7) ≤ 5040*(p : Int) := by
      let w := orders 7
      let l := List.finRange 7
      change total w (fun a => (q*12 : Int)*directedPath H (reorder a l) + corr H (reorder a l)) ≤ _
      rw [total_add, total_mul, Int.mul_assoc, Int.mul_comm 12]
      change (q : Int)*(symmetrize (orders 7) (directedPath H) (List.finRange 7)*12) + _ ≤ _
      rw [normalized, ← Int.mul_assoc, Int.mul_comm (q : Int) 144]
      exact hosts H
    have localBound (xs : List (Fin n)) (hx : xs.length = 7) :
        symmetrize (orders 7) (S G) xs ≤ 5040*(p : Int) := by
      let f (i : Fin 7) := xs[i.val]'(by rw [hx];exact i.isLt)
      have he : (List.finRange 7).map f = xs := by
        apply List.ext_getElem
        · simp [hx]
        · intro i hi hj
          simp [f]
      have mapped := check (G.pullback f)
      conv => lhs; rw [←he]
      simpa only [symmetrize,S,reorder_map,directed_map,map_corr] using mapped
    have h := sample_mono V 7 _ _ localBound
    rw [sample_symmetrize, sample_const, length_orders_seven] at h
    have hV : V.length = n := List.length_finRange
    rw [hV] at h
    change 5040 * sample V 7 (S G) ≤ (n : Int)^7 * (5040*p) at h
    have h1 : sample V 7 (S G) ≤ (n : Int)^7 * p := by
      rw [Int.mul_left_comm ((n : Int)^7) 5040 (p : Int)] at h
      exact Int.le_of_mul_le_mul_left h (by decide)
    change sample V 7 (fun xs => ((q : Int)*12)*directedPath G xs + corr G xs) ≤ _ at h1
    rw [sample_add, sample_mul] at h1
    have h2 := Int.le_trans (Int.le_add_of_nonneg_right (mean n G)) h1
    have hpath := sample_path G 3
    change sample V 7 (directedPath G) = (n : Int)^3*G.p4DirectedCount at hpath
    rw [hpath] at h2
    have he7 : (n : Int)^7 = (n : Int)^3 * (n : Int)^4 := Int.pow_add _ 3 4
    rw [he7] at h2
    have h3 : (n : Int)^3 * (q * (12 * (G.p4DirectedCount : Int))) ≤
        (n : Int)^3 * (p * (n : Int)^4) := by
      simpa only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using h2
    have hn : (0 : Int) < n := by dsimp [n];omega
    have h4 := Int.le_of_mul_le_mul_left h3 (Int.pow_pos hn)
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_mul, Int.natCast_pow, show ((12 : Nat) : Int) = 12 by decide] using h4


private theorem adjacent_perm (j : Nat) (xs : List α) : (swapAt j xs).Perm xs := by
  induction j generalizing xs with
  | zero =>
    rcases xs with _|⟨a,_|⟨b,bs⟩⟩ <;> first | exact .rfl | exact .swap a b bs
  | succ j ih =>
    cases xs with
    | nil => exact .rfl
    | cons a as => exact (ih as).cons a

private theorem word_perm (w : List Nat) (xs : List α) : (reorder w xs).Perm xs := by
  induction w generalizing xs with
  | nil => exact .refl _
  | cons j w ih => exact (ih (swapAt j xs)).trans (adjacent_perm j xs)

/-- Only distinct complete orders occur in the host symmetrization. -/
theorem sym_of_on_permutations (f g : List (Fin 7) → Int)
    (h : ∀ xs, xs.Perm (List.finRange 7) → f xs = g xs) :
    symmetrize (orders 7) f (List.finRange 7) =
      symmetrize (orders 7) g (List.finRange 7) := by
  unfold symmetrize total
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  exact h _ (word_perm w _)

private theorem equivalent_score (f : FinGraph 7 → List (Fin 7) → Int)
    (natural : ∀ X (u : Fin 7 → Fin 7) xs, f X (xs.map u) = f (X.pullback u) xs)
    (flip : ∀ X, symmetrize (orders 7) (f X.complement) (List.finRange 7) =
      symmetrize (orders 7) (f X) (List.finRange 7))
    {G H : FinGraph 7} (h : HostCover.Equivalent G H) :
    symmetrize (orders 7) (f G) (List.finRange 7) =
      symmetrize (orders 7) (f H) (List.finRange 7) := by
  let A (X : FinGraph 7) := symmetrize (orders 7) (f X) (List.finRange 7)
  have hs (X : FinGraph 7) : symmetrize (orders 7) (fun xs => f X xs + f X.complement xs)
      (List.finRange 7) = A X + A X.complement := total_add _ _ _
  have v := symmetrize_complements G H h f natural
  rw [hs,hs] at v
  change A G = A H
  have g0 : A G.complement = A G := flip G
  have h0 : A H.complement = A H := flip H
  omega

/-- It suffices to check the complement representatives in the certified seven-host catalogue. -/
theorem upper_of_catalogue_correction {p q : Nat} (hq : 0 < q)
    (corr : {n : Nat} → FinGraph n → List (Fin n) → Int)
    (map_corr : ∀ {n m} (G : FinGraph n) (f : Fin m → Fin n) xs,
      corr G (xs.map f) = corr (G.pullback f) xs)
    (mean : ∀ n (G : FinGraph n), 0 ≤ sample (List.finRange n) 7 (corr G))
    (comp : ∀ H : FinGraph 7, symmetrize (orders 7) (corr H.complement) (List.finRange 7) =
      symmetrize (orders 7) (corr H) (List.finRange 7))
    (reps : ∀ i, let H := hosts7.host i
      144 * (q : Int) * subsetCount H +
        symmetrize (orders 7) (corr H) (List.finRange 7) ≤ 5040 * (p : Int)) :
    Target_InducibilityP4_AllOrders p q := by
  apply upper_of_correction hq (@corr) map_corr mean
  intro G
  obtain ⟨i, hi⟩ := cover7 G
  let H := hosts7.host i
  have hc := equivalent_score (fun X => corr X) (fun X u xs => map_corr X u xs) comp hi
  have hd := equivalent_score directedPath directed_map symmetrize_complement_path hi
  have hpath : subsetCount G = subsetCount H := by
    have eq' : 144 * subsetCount G = 144 * subsetCount H :=
      (normalized G).symm.trans ((congrArg (· * 12) hd).trans (normalized H))
    omega
  rw [hpath, hc]
  exact reps i

end InducibilityP4.SevenObjective
