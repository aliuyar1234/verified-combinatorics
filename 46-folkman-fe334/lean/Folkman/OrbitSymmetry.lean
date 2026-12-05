import Folkman.OrbitEnergy

namespace Folkman.Solution.OrbitMatrix
open Gram Triangular

@[simp] theorem slot_tri (t : Nat) (p : Fin 3) : slotTri (3*t+p.val) = t := by dsimp [slotTri]; have := p.isLt; omega
@[simp] theorem slot_pos (t : Nat) (p : Fin 3) : slotPos (3*t+p.val) = p := by apply Fin.ext; dsimp [slotPos]; have := p.isLt; omega

def slotOrder (nt : Nat) := (List.range nt).flatMap fun t => corners.map (fun p => 3*t+p.val)

theorem slot_order (nt : Nat) : slotOrder nt = List.range (3*nt) := by
  induction nt with
  | zero => rfl
  | succ n ih =>
    unfold slotOrder at ih ⊢; rw [List.range_succ (n := n),List.flatMap_append,ih,Nat.mul_succ,List.range_add]
    congr 1

private theorem gather (n nt : Nat) (tri : Nat → Tri) (slots : Nat → List Nat)
    (owner : ∀ i<n, ∀ a∈slots i, ((tri (slotTri a)).corner (slotPos a)).edge=i)
    (perm : ((List.range n).flatMap slots).Perm (slotOrder nt))
    (i : Nat) (hi : i<n) (f : Nat → Int) :
    total (slots i) f = total (List.range nt) (fun t => total corners (fun p =>
      if ((tri t).corner p).edge = i then f (3*t+p.val) else 0)) := by
  let g (s : Nat) := if ((tri (slotTri s)).corner (slotPos s)).edge=i then f s else 0
  have one k (hk : k ∈ List.range n) : total (slots k) g = if i=k then total (slots i) f else 0 := by
    by_cases h : i=k
    · subst k; simp only [↓reduceIte]; apply total_congr; intro s hs; simp [g,owner i hi s hs]
    · simp only [h,↓reduceIte]; rw [total_congr _ (g := fun _ => 0) (fun s hs => by simp [g,owner k (List.mem_range.mp hk) s hs,Ne.symm h]),sum_const,Int.mul_zero]
  have all := total_congr (List.range n) one
  rw [point_mass _ i _ List.nodup_range] at all; simp only [List.mem_range.mpr hi,↓reduceIte] at all
  rw [← all,← total_flat,total_perm perm]; unfold slotOrder; rw [total_flat]; apply total_congr
  intro t _; rw [total_map]; simp only [g,slot_tri,slot_pos]

private def diagTerm (t : Tri) (i j : Nat) (d : Shift) (p : Fin 3) : Int :=
  if (t.corner p).edge=i ∧ (t.corner p).edge=j ∧ 0=d then -t.weight else 0
private def crossTerm (t : Tri) (i j : Nat) (d : Shift) (p q : Fin 3) : Int :=
  if (t.corner p).edge=i ∧ (t.corner q).edge=j ∧ difference (t.corner p).rot (t.corner q).rot=d then 3*t.weight else 0
private def contribution (t : Tri) (i j : Nat) (d : Shift) :=
  total corners (diagTerm t i j d) + total corners (fun p => total corners (crossTerm t i j d p))

private theorem row_eq (n nt : Nat) (tri : Nat → Tri) (slots : Nat → List Nat) (adj : Nat → Int)
    (owner : ∀ i<n, ∀ a∈slots i, ((tri (slotTri a)).corner (slotPos a)).edge=i)
    (perm : ((List.range n).flatMap slots).Perm (slotOrder nt)) (i j : Nat) (hi : i<n) (d : Shift) :
    coeff (energyRows tri slots adj i) j d = (if i=j ∧ 0=d then adj i else 0) + total (List.range nt) (fun t => contribution (tri t) i j d) := by
  change (if i=j ∧ 0=d then adj i else 0) + total ((slots i).flatMap _) _ = _
  rw [total_flat,gather n nt tri slots owner perm i hi]; congr 1; apply total_congr; intro t _
  unfold contribution; rw [← sum_add]; apply total_congr; intro p _
  simp only [slot_tri,slot_pos]
  by_cases h : ((tri t).corner p).edge=i
  · simp only [h,↓reduceIte]
    have cons {α : Type} (a : α) (xs : List α) (f : α → Int) : total (a::xs) f = f a+total xs f := rfl
    unfold crossTerm; simp only [localTerms,cons,total_map,diagTerm,h,true_and]
  · unfold crossTerm; simp [h,diagTerm,sum_const]

private theorem inverse_offset (a b r s : Shift) : difference a b=difference r s ↔ difference b a=difference s r := by decide +kernel +revert
private theorem inverse_zero (r s : Shift) : (0 : Shift)=difference r s ↔ 0=difference s r := by decide +kernel +revert

private theorem flip_contribution (t : Tri) (i j : Nat) (r s : Shift) :
    contribution t i j (difference r s) = contribution t j i (difference s r) := by
  unfold contribution; congr 1
  · apply total_congr; intro p _; unfold diagTerm
    simp only [inverse_zero r s]; by_cases a : (t.corner p).edge=i <;> by_cases b : (t.corner p).edge=j <;> simp [a,b]
  · rw [sum_swap]; apply total_congr; intro p _; apply total_congr; intro q _
    unfold crossTerm; simp only [inverse_offset (t.corner q).rot (t.corner p).rot r s]; by_cases a : (t.corner q).edge=i <;> by_cases b : (t.corner p).edge=j <;> simp [a,b]

theorem energy_symmetric (n nt : Nat) (tri : Nat → Tri) (slots : Nat → List Nat) (adj : Nat → Int)
    (cls : Nat → Nat) (c : Int)
    (owner : ∀ i<n, ∀ a∈slots i, ((tri (slotTri a)).corner (slotPos a)).edge=i)
    (perm : ((List.range n).flatMap slots).Perm (slotOrder nt)) :
    ∀ i<13*n, ∀ j<13*n, matrix (energyRows tri slots adj) cls c i j = matrix (energyRows tri slots adj) cls c j i := by
  intro i hi j hj
  have il : orbit i<n := by dsimp [orbit]; omega
  have jl : orbit j<n := by dsimp [orbit]; omega
  unfold matrix; rw [row_eq _ _ _ _ _ owner perm _ _ il,row_eq _ _ _ _ _ owner perm _ _ jl]
  rw [total_congr _ (fun t _ => flip_contribution (tri t) (orbit i) (orbit j) (phase i) (phase j))]
  simp only [inverse_zero (phase i) (phase j)]
  by_cases eq : orbit i=orbit j <;> by_cases h : cls (orbit i)=cls (orbit j) <;> simp [eq,h,Ne.symm]

end Folkman.Solution.OrbitMatrix
