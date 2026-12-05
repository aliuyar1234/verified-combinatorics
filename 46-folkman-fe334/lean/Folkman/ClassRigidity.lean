import Folkman.OrbitEnergy

namespace Folkman.Solution.OrbitMatrix
open Gram Triangular

private theorem twice_le (n : Nat) (f : Nat → Int) (nn : ∀ i<n, 0 ≤ f i)
    {i j : Nat} (hi : i<n) (hj : j<n) (ne : i≠j) : f i+f j ≤ total (List.range n) f := by
  have h := sum_mono (List.range n) (f := fun k => (if i=k then f i else 0)+(if j=k then f j else 0))
    (g := f) (by
      intro k hk; have nonneg := nn k (List.mem_range.mp hk)
      by_cases a : i=k <;> by_cases b : j=k <;> simp_all)
  simpa only [sum_add,point_mass _ _ _ List.nodup_range,List.mem_range.mpr hi,List.mem_range.mpr hj,↓reduceIte] using h

/-- On signs the class correction is a sum of nonnegative deficits. Two
opposite signs in a class of size `b` contribute exactly `2*b` between them. -/
theorem sign_agreement (n nt : Nat) (tri : Nat → Tri) (slots : Nat → List Nat)
    (cls : Nat → Nat) (count : Nat → Int) (x : Nat → Int)
    (sg : ∀ i<13*n, x i=1 ∨ x i= -1)
    (sizes : ∀ i<n, count (cls i) = total (List.range n) (fun j => if cls i=cls j then 13 else 0))
    (gap : ∀ i<n, 2*(13*n : Nat) < 98*count (cls i))
    (zero : ∀ t<nt, ∀ a, triangleEnergy x (tri t) a = 0)
    (small : ∀ i<n, ∀ t∈energyRows tri slots (fun i => 2-49*count (cls i)) i, t.target<n)
    (owner : ∀ i<n, ∀ a∈slots i, ((tri (slotTri a)).corner (slotPos a)).edge=i)
    (perm : ((List.range n).flatMap slots).Perm ((List.range nt).flatMap fun t => corners.map (fun p => 3*t+p.val)))
    (positive : 0 ≤ form (List.range (13*n)) (matrix (energyRows tri slots (fun i => 2-49*count (cls i))) cls 49) x)
    {i j : Nat} (hi : i<13*n) (hj : j<13*n) (hc : cls (orbit i)=cls (orbit j)) : x i=x j := by
  let N := 13*n
  let S := fun g => total (List.range n) (fun k => if g=cls k then total shifts (fun a => x (index k a)) else 0)
  let deficit := fun k => count (cls (orbit k))-x k*S (cls (orbit k))
  have orbit_lt {k : Nat} (hk : k<N) : orbit k<n := by dsimp [orbit,N] at *; omega
  have absS (k : Nat) (hk : k<n) : -count (cls k) ≤ S (cls k) ∧ S (cls k) ≤ count (cls k) := by
    have bound (l : Nat) (hl : l<n) : -13 ≤ total shifts (fun a => x (index l a)) ∧ total shifts (fun a => x (index l a)) ≤ 13 := by
      have h := abs_total shifts (fun a => x (index l a)) 1 (by
        intro a _; have := sg (index l a) (by dsimp [index]; have := a.isLt; omega); omega)
      simpa [shifts] using h
    rw [sizes k hk]; unfold S
    constructor
    · have h := sum_mono (List.range n) (f := fun l => (-1)*(if cls k=cls l then 13 else 0))
        (g := fun l => if cls k=cls l then total shifts (fun a => x (index l a)) else 0) (by
          intro l hl; have := bound l (List.mem_range.mp hl); split <;> omega)
      rw [sum_mul,Int.neg_one_mul] at h; exact h
    · apply sum_mono; intro l hl; have := bound l (List.mem_range.mp hl); split <;> omega
  have nn (k : Nat) (hk : k<N) : 0 ≤ deficit k := by
    have h := absS (orbit k) (orbit_lt hk)
    unfold deficit; rcases sg k hk with e|e <;> rw [e] <;> grind
  have sq (k : Nat) (a : Shift) (hk : k<n) : (x (index k a))^2 = 1 := by
    rcases sg (index k a) (by dsimp [index]; have := a.isLt; omega) with z|z <;> rw [z] <;> decide
  rw [form_energy _ _ _ _ _ _ _ _ small owner perm] at positive
  have z : total (List.range nt) (fun t => total shifts (triangleEnergy x (tri t))) = 0 := by
    rw [total_congr _ (g := fun _ => 0) (fun t ht => by
      rw [total_congr _ (g := fun _ => 0) (fun a _ => zero t (List.mem_range.mp ht) a),sum_const,Int.mul_zero]),sum_const,Int.mul_zero]
  rw [z,Int.zero_add] at positive
  let A := fun k a => (2-49*count (cls k))*(x (index k a))^2
  let B := fun k a => x (index k a)*S (cls k)
  change 0 ≤ total (List.range n) (fun k => total shifts (A k)) + 49*total (List.range n) (fun k => total shifts (B k)) at positive
  have line (k : Nat) (hk : k<n) (a : Shift) : A k a + 49*B k a = 2+(-49)*deficit (index k a) := by
    simp only [A,B,deficit,orbit_index,sq k a hk]; grind
  have h : 0 ≤ total (List.range N) (fun k => 2+(-49)*deficit k) := by
    change 0 ≤ total (List.range (13*n)) _; rw [sum_indices]
    have eq := total_congr (List.range n) (f := fun k => total shifts (fun a => A k a+49*B k a))
      (g := fun k => total shifts (fun a => 2+(-49)*deficit (index k a)))
      (fun k hk => total_congr _ (fun a _ => line k (List.mem_range.mp hk) a))
    rw [← eq]; simpa only [sum_add,sum_mul] using positive
  rw [sum_add,sum_const,sum_mul,List.length_range] at h
  apply Classical.byContradiction
  intro ne
  have ij : i≠j := fun e => ne (congrArg x e)
  have pair := twice_le N deficit nn hi hj ij
  have sum : deficit i+deficit j=2*count (cls (orbit i)) := by
    unfold deficit; rw [← hc]; rcases sg i hi with a|a <;> rcases sg j hj with b|b <;> grind
  rw [sum] at pair; have := gap (orbit i) (orbit_lt hi); dsimp [N] at h pair; omega

end Folkman.Solution.OrbitMatrix
