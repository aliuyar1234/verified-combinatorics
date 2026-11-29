import TuranK4Minus.FlagBound

namespace TuranK4Minus
namespace Codegree
open FlagBound (s s_add s_mul s_mul_right s_const s_comm s_nonneg)

def edge (H : Hypergraph3 n) (a b c : Fin n) : Int := if H.edge a b c then 1 else 0
private theorem e12 (H : Hypergraph3 n) (a b c : Fin n) :
    edge H a b c = edge H b a c := by simp only [edge,H.symm12 a b c]
private theorem e23 (H : Hypergraph3 n) (a b c : Fin n) :
    edge H a b c = edge H a c b := by simp only [edge,H.symm23 a b c]

private theorem local_le (H : Hypergraph3 n) (free : H.K4MinusFree) (a b c d : Fin n) :
    edge H a b c * (edge H a b d + edge H a c d + edge H b c d) ≤ edge H a b c := by
  have x := free a b c d
  have y := free b a c d
  have z := free c a b d
  rw [← H.symm12 a b c, ← H.symm12 a b d] at y
  rw [← H.symm12 a c b, ← H.symm23 a b c, ← H.symm12 a c d, ← H.symm12 b c d] at z
  unfold edge
  split <;> split <;> split <;> split <;> simp_all

private def total4 (l : List α) (f : α → α → α → α → Int) :=
  s l fun a => s l fun b => s l fun c => s l fun d => f a b c d

private theorem mono (l : List α) (f g : α → Int) (h : ∀ a, f a ≤ g a) : s l f ≤ s l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a _ ih => exact Int.add_le_add (h a) ih

theorem count (H : Hypergraph3 n) :
    s (List.finRange n) (fun a => s (List.finRange n) (fun b => s (List.finRange n) (edge H a b)))
      = (H.orderedEdgeCount : Int) := by
  have fil (l : List (Fin n)) (a b) : s l (edge H a b) = ((l.filter (H.edge a b)).length : Int) := by
    induction l with
    | nil => rfl
    | cons x xs ih => cases h : H.edge a b x <;> simp [s,edge,h] at * <;> omega
  have flat {α β : Type} (l : List α) (f : α → List β) :
      s l (fun a => ((f a).length : Int)) = ((l.flatMap f).length : Int) := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [s] at *; omega
  simp only [fil,flat,Hypergraph3.orderedEdgeCount]

/-- The elementary codegree bound, obtained by summing over quadruples. -/
theorem one_third : Target_Turan_K4Minus 1 3 := by
  intro n H free
  cases n with
  | zero => simp [Hypergraph3.orderedEdgeCount]
  | succ n =>
    let l := List.finRange (n+1)
    let E := edge H
    let D := fun a b => s l (E a b)
    let S := s l fun a => s l fun b => D a b * D a b
    let m : Int := n+1
    have hl : (l.length : Int) = m := by simp [l,m]
    have cnt : s l (fun a => s l fun b => D a b) = (H.orderedEdgeCount : Int) := count H
    have id1 : total4 l (fun a b c d => E a b c * E a b d) = S := by
      simp only [total4,s_mul,s_mul_right]; rfl
    have id2 : total4 l (fun a b c d => E a b c * E a c d) = S := by
      rw [← id1]
      unfold total4
      congr 1; funext a
      rw [s_comm]
      congr 1; funext c; congr 1; funext b
      simp only [E,e23 H a b c]
    have id3 : total4 l (fun a b c d => E a b c * E b c d) = S := by
      rw [← id2]
      unfold total4
      rw [s_comm]
      congr 1; funext b; congr 1; funext a
      simp only [E,e12 H a b]
    have hloc : total4 l (fun a b c d => E a b c * (E a b d + E a c d + E b c d)) ≤
        total4 l (fun a b c _ => E a b c) := by
      unfold total4
      iterate 4 (apply mono; intro)
      apply local_le H free
    have add (f g : Fin (n+1) → Fin (n+1) → Fin (n+1) → Fin (n+1) → Int) :
        total4 l (fun a b c d => f a b c d + g a b c d) = total4 l f + total4 l g := by
      simp only [total4,s_add]
    simp only [Int.mul_add,add,id1,id2,id3] at hloc
    have rhs : total4 l (fun a b c _ => E a b c) = m * H.orderedEdgeCount := by
      simp only [total4,s_const,hl,s_mul]; rw [← cnt]
    rw [rhs] at hloc
    have sq : 0 ≤ s l (fun a => s l fun b =>
        9*(D a b * D a b) + (-6*m)*D a b + m*m) := by
      apply s_nonneg; intro a; apply s_nonneg; intro b
      have h := Int.sq_nonneg (3*D a b - m)
      grind only
    simp only [s_add,s_mul,s_const,hl,cnt] at sq
    change 0 ≤ 9*S + (-6*m)*(H.orderedEdgeCount : Int) + m*(m*(m*m)) at sq
    have bound : m*(3*(H.orderedEdgeCount : Int)) ≤ m*(m*m*m) := by grind only
    have h := Int.le_of_mul_le_mul_left bound (show 0 < m by dsimp [m]; omega)
    change 3 * H.orderedEdgeCount ≤ 1 * ((n+1)*(n+1)*(n+1))
    simp only [Nat.one_mul]
    dsimp [m] at h
    exact_mod_cast h
end Codegree
end TuranK4Minus
