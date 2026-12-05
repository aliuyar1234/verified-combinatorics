import Folkman.OrbitPositive

namespace Folkman.Solution.OrbitMatrix
open Gram Triangular PackedLanes PackedPositive

def checkedProduct (w n i : Nat) (v e pivot : Int) :=
  rowOK w n i v e pivot && (pivotValue w n i v == pivot)

/-- The factor data use one packed row per offset and per edge orbit. The
thirteen diagonal coefficients are recovered from the same exact products. -/
theorem certificate (n w bias scale : Nat) (e μ c limit : Int) (r : Rows) (cls : Nat → Nat)
    (raw : Raw) (sums : Nat → Int) (piv : Nat → Shift → Int)
    (hw : 1 < 2^w) (hh : 2^(w-1) < 2^w) (hb : 0 < bias) (hd : 0 < scale)
    (he : 0 ≤ e) (hlim : 2*bias ≤ 2^w)
    (target : ∀ i<n, ∀ t ∈ r i, t.target<n)
    (sym : ∀ i < 13*n, ∀ j < 13*n, matrix r cls c i j = matrix r cls c j i)
    (entries : ∀ i < 13*n, ∀ j < 13*n, -limit ≤ matrix r cls c i j ∧ matrix r cls c i j ≤ limit)
    (size : 0 ≤ limit ∧ (13*n : Nat)*(limit*bias)+e < (2^(w-1) : Nat) ∧
      (13*n : Nat)*(limit*bias)+e+(2^(w-1) : Nat) < (2^w : Nat))
    (sums_ok : ∀ i<n, sums (cls i) = packedGroup n cls raw (cls i))
    (factors : ∀ i<n, ∀ s, factorOK w n bias (if s=0 then scale else 0) i (raw s i) = true)
    (products : ∀ i<n, ∀ s, checkedProduct w n i (packedProduct r c raw (sums (cls i)) i s) e (piv i s) = true)
    (lower : ∀ i<n, ∀ y, μ*total shifts (fun s => y s*y s) ≤ localForm piv i y)
    (budget : (13*n : Nat)*((13*n : Nat)*((bias : Int)*e)) ≤ scale*μ) (x : Nat → Int) :
    0 ≤ form (List.range (13*n)) (matrix r cls c) x := by
  let v : Values := fun s i => value w n bias (raw s i)
  have fac (i : Nat) (hi : i<n) (s : Shift) := factor_sound w n bias _ i (raw s i) hw hb hlim (factors i hi s)
  have eq (i : Nat) (hi : i<n) (s : Shift) : pack (2^w : Nat) n (product n r cls c v i s) = packedProduct r c raw (sums (cls i)) i s := by
    rw [sums_ok i hi]; exact pack_product n w r cls c v raw target (fun s j hj => (fac j hj s).1) i hi s
  have range (i : Nat) (a : Shift) (hi : i<n) : index i a < 13*n := by dsimp [index]; have := a.isLt; omega
  have broad (i : Nat) (hi : i<n) (s : Shift) (j : Nat) (hj : j<n) :
      -((13*n : Nat)*(limit*bias)) ≤ product n r cls c v i s j ∧
      product n r cls c v i s j ≤ (13*n : Nat)*(limit*bias) := by
    have bound := abs_total (List.range (13*n)) (fun k => matrix r cls c (index i 0) k * lift v k (index j s)) (limit*bias) (by
      intro k hk; have kn := List.mem_range.mp hk
      apply abs_prod size.1 (by omega) (entries _ (range i 0 hi) _ kn)
      simp only [lift,phase_index,orbit_index]
      exact (fac (orbit k) (by dsimp [orbit]; omega) _).2.2.2 j hj)
    rw [List.length_range] at bound
    change _ ≤ action (13*n) _ _ _ _ ∧ action (13*n) _ _ _ _ ≤ _ at bound
    simpa only [action_eq _ _ _ _ _ _ _ _ _ (target i hi),diff_zero] using bound
  have checks (i : Nat) (hi : i<n) (s : Shift) : rowOK w n i (packedProduct r c raw (sums (cls i)) i s) e (piv i s) = true ∧
      pivotValue w n i (packedProduct r c raw (sums (cls i)) i s) = piv i s := by
    simpa only [checkedProduct,Bool.and_eq_true,beq_iff_eq] using products i hi s
  have get i hi s := row_sound w n i (product n r cls c v i s) _ e (piv i s) hw hh he hi (eq i hi s) (by
    intro j hj; have h := broad i hi s j hj; dsimp only; omega) (checks i hi s).1
  refine positive n r cls c v scale bias e μ (by omega) (by omega) he sym target ?_ ?_ piv ?_ lower budget x
  · intro s i hi; have h := fac i hi s
    by_cases z : s=0 <;> simpa [z,v] using h.2
  · exact fun i hi s j hj h => (get i hi s).2 j hj h
  · intro i hi s
    have t := digit_pack (2^w) n hw (fun j => product n r cls c v i s j+(2^(w-1) : Nat)) (by
      intro j hj; have h := broad i hi s j hj; omega) i hi
    rw [pack_add,pack_const _ _ hw,eq i hi s] at t
    have check := (checks i hi s).2
    unfold pivotValue at check; dsimp only at check; rw [Int.natCast_mul] at check; omega

end Folkman.Solution.OrbitMatrix
