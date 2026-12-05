import Folkman.Record.GraphEvidence
import Folkman.OrbitSymmetry
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Triangular
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure TableChecks : Prop where
  allRow : ∀ i<n, (rowTest i && coeffTest i)=true
  allTriangle : ∀ i<nt, triTest i=true
  allCover : ∀ i<3*nt, found i=true

theorem coefficients (checks : TableChecks) (i : Nat) (hi : i<n) : (rows i).length ≤ 100 ∧ ∀ t∈rows i,
    t.target<n ∧ -(2^41) ≤ t.weight ∧ t.weight ≤ 2^41 := by
  have h := checks.allRow i hi
  simpa only [coeffTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using (show coeffTest i = true by simpa only [Bool.and_eq_true] using (Bool.and_eq_true_iff.mp h).2)

theorem small (checks : TableChecks) (i : Nat) (hi : i<n) (t : Term) (ht : t∈rows i) : t.target<n := ((coefficients checks i hi).2 t ht).1

theorem owner (checks : TableChecks) (i : Nat) (hi : i<n) (a : Nat) (ha : a∈slots i) : ((tri (slotTri a)).corner (slotPos a)).edge=i := by
  have h := checks.allRow i hi
  have h' : rowTest i = true := (Bool.and_eq_true_iff.mp h).1
  exact (of_decide_eq_true (List.all_eq_true.mp h' a ha)).2

theorem triBounds (checks : TableChecks) (t : Nat) (ht : t<nt) : connected (tri t) ∧ ∀ p : Fin 3, ((tri t).corner p).edge<n := by
  have h := checks.allTriangle t ht
  simpa only [triTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,corners,List.mem_finRange,true_implies] using h

private theorem perm_of_cover {xs ys : List Nat} (nd : xs.Nodup) (cover : ∀ a∈xs, a∈ys) (length : xs.length=ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys=[] := List.length_eq_zero_iff.mp length.symm
    subst ys; exact .nil
  | cons a xs ih =>
    have h := cover a (by simp)
    have p := List.perm_cons_erase h
    have hl := p.length_eq
    have same : xs.length=(ys.erase a).length := by simp only [List.length_cons] at length hl; omega
    apply List.Perm.trans _ p.symm; apply List.Perm.cons a; apply ih (List.nodup_cons.mp nd).2 _ same
    intro b hb
    have mem := p.mem_iff.mp (cover b (by simp [hb]))
    have ne : b≠a := by intro e; subst b; exact (List.nodup_cons.mp nd).1 hb
    simpa [ne] using mem

private theorem slot_count : ((List.range n).flatMap slots).length=3*nt := by decide +kernel

theorem complete (checks : TableChecks) : ((List.range n).flatMap slots).Perm (slotOrder nt) := by
  rw [slot_order]; apply List.Perm.symm; apply perm_of_cover List.nodup_range _ (by rw [List.length_range,slot_count])
  intro a ha; have al := List.mem_range.mp ha
  have h := of_decide_eq_true (checks.allCover a al)
  have t : slotTri a < nt := by dsimp [slotTri]; omega
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr ((triBounds checks (slotTri a) t).2 (slotPos a)),h⟩

private theorem size_test : ∀ g : Fin 10, (count g.val : Int) = total (List.range n) (fun j => if g.val=cls j then 13 else 0) := by decide +kernel
private theorem crange : ∀ i : Fin n, cls i < 10 := by decide +kernel
theorem sizes (i : Nat) (hi : i<n) : (count (cls i) : Int) = total (List.range n) (fun j => if cls i=cls j then 13 else 0) :=
  size_test ⟨cls i,crange ⟨i,hi⟩⟩

theorem clearance (i : Nat) (hi : i<n) : 2*(13*n : Nat) < (98 : Int)*count (cls i) :=
  (by decide +kernel : ∀ k : Fin 10, (2*(13*n : Nat) : Int) < 98*count k.val) ⟨cls i,crange ⟨i,hi⟩⟩

theorem entries (checks : TableChecks) (i : Nat) (hi : i<13*n) (j : Nat) (_hj : j<13*n) :
    -(2^49) ≤ matrix rows cls 49 i j ∧ matrix rows cls 49 i j ≤ 2^49 := by
  have il : orbit i<n := by dsimp [orbit]; omega
  have h := coefficients checks (orbit i) il
  let r := rows (orbit i)
  let f := fun t : Term => if t.target=orbit j ∧ t.offset=difference (phase i) (phase j) then t.weight else 0
  have raw := abs_total r f (2^41) (by intro t ht; have z := (h.2 t ht).2; unfold f; split <;> omega)
  change -2^49 ≤ total r f + _ ∧ total r f + _ ≤ 2^49
  have sz : r.length ≤ 100 := h.1
  by_cases eq : cls (orbit i)=cls (orbit j) <;> simp only [eq,↓reduceIte] <;> omega

end Folkman.Solution.RoundTwo.Record
