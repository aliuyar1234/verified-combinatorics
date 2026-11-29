import AharoniBerger.CoverOrbit
import AharoniBerger.CoverFamily

namespace AharoniBerger.CoverAnchors
open CoverOrbit CoverNormalize CoverCert

structure Anchor (k m : Nat) where
  a : Fin k → Edge
  d : Fin m → Edge
  al : Function.Injective (fun i => (a i).1)
  ar : Function.Injective (fun i => (a i).2)
  dl : Function.Injective (fun i => (d i).1)
  dr : Function.Injective (fun i => (d i).2)

private noncomputable def slot (d : Fin m → Nat) (x : Nat) : Option (Fin m) := by
  classical
  exact if h : ∃ i, d i = x then some h.choose else none

private theorem slot_eq (hi : Function.Injective d) :
    slot d x = some j ↔ x = d j := by
  classical
  unfold slot
  split
  next h =>
    have eq := h.choose_spec
    simp only [Option.some.injEq]
    exact ⟨fun hj => hj ▸ eq.symm,fun hx => hi (eq.trans hx)⟩
  next h => exact ⟨by simp,fun eq => False.elim (h ⟨j,eq.symm⟩)⟩

private theorem decode_eq {q : Fin m → Fin m} (hq : Function.Injective q) :
    decode q x = some (q j) ↔ x = j.val := by
  unfold decode
  split
  next h =>
    simp only [Option.some.injEq]
    exact ⟨fun eq => congrArg Fin.val (hq eq),fun eq => congrArg q (Fin.ext eq)⟩
  next h => exact ⟨by simp,fun eq => False.elim (h (eq ▸ j.isLt))⟩

structure Description (A : Anchor k m) (v : List Nat) (q : Fin m → Fin m) : Prop where
  len : v.length = 2*k
  valid : Valid m 0 v
  bounded : ∀ i, i < 2*k → digit v i ≤ m
  left : ∀ i j, (A.a i).1 = (A.d (q j)).1 ↔ digit v i = j.val
  right : ∀ i j, (A.a i).2 = (A.d (q j)).2 ↔ digit v (k+i) = j.val

private theorem digits_le (h : Valid m t xs) : ∀ x ∈ xs, x ≤ m := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · have := h.1; omega
    · exact ih h.2 _ hy

theorem describe (A : Anchor k m) :
    ∃ v q, Function.Injective q ∧ Description A v q := by
  let ls := List.ofFn (fun i => slot (fun j => (A.d j).1) (A.a i).1)
  let rs := List.ofFn (fun i => slot (fun j => (A.d j).2) (A.a i).2)
  obtain ⟨v,q,qi,_,valid,eq⟩ := normalize (ls++rs) 0 id (fun {_ _} h => h)
  have len := congrArg List.length eq
  simp [ls,rs] at len
  have len' : v.length = 2*k := by omega
  have read (i : Nat) (hi : i < 2*k) : (ls++rs)[i]? = some (decode q (digit v i)) := by
    rw [← eq,List.getElem?_map]
    simp [digit,List.getElem?_eq_getElem (show i < v.length by omega)]
  refine ⟨v,q,qi,len',valid,?_,?_,?_⟩
  · intro i hi
    simpa [digit,List.getElem?_eq_getElem (show i < v.length by omega)] using
      digits_le valid v[i] (List.getElem_mem (l := v) (by omega : i < v.length))
  · intro i j
    have hr := read i (by have := i.isLt; omega)
    simp [ls,rs,List.getElem?_append_left (show i.val < ls.length by simpa [ls] using i.isLt),
      List.getElem?_ofFn,i.isLt] at hr
    rw [← slot_eq A.dl,hr,decode_eq qi]
  · intro i j
    have hr := read (k+i) (by have := i.isLt; omega)
    simp [ls,rs,List.getElem?_append_right (show ls.length ≤ k+i.val by simp [ls]),
      List.getElem?_ofFn,i.isLt] at hr
    rw [← slot_eq A.dr,hr,decode_eq qi]

def Strikes (A : Anchor k m) := ∀ j, ∃ i, (A.a i).1 = (A.d j).1 ∨ (A.a i).2 = (A.d j).2

def Mode (b : Bool) (A : Anchor k m) :=
  if b then ∀ i j, A.a i ≠ A.d j else ∃ i,
    (∀ j, (A.a i).1 ≠ (A.d j).1) ∨ (∀ j, (A.a i).2 ≠ (A.d j).2)

theorem classify (A : Anchor k m) (strike : Strikes A) (hm : Mode b A)
    (cl : Classifies cat k m b) :
    ∃ v q, Function.Injective q ∧ Description A v q ∧ Covered cat k m v := by
  obtain ⟨v,q,qi,h⟩ := describe A
  have il (i : Fin k) : i.val < 2*k := by have := i.isLt; omega
  have ir (i : Fin k) : k+i.val < 2*k := by have := i.isLt; omega
  have mem {i : Nat} (hi : i < 2*k) : digit v i ∈ v := by
    have hi' : i < v.length := h.len ▸ hi
    simpa [digit,List.getElem?_eq_getElem hi'] using List.getElem_mem (l := v) hi'
  refine ⟨v,q,qi,h,cl v h.len h.valid ?_ ?_⟩
  · intro z
    obtain ⟨i,hl|hr⟩ := strike (q z)
    · exact (h.left i z |>.mp hl) ▸ mem (il i)
    · exact (h.right i z |>.mp hr) ▸ mem (ir i)
  constructor
  · intro i j ne
    constructor
    · by_cases e : digit v i = m
      · exact Or.inl e
      · refine Or.inr fun eq => ne (A.al ?_)
        let z : Fin m := ⟨digit v i,by have := h.bounded _ (il i); omega⟩
        exact ((h.left i z).mpr rfl).trans ((h.left j z).mpr eq.symm).symm
    · by_cases e : digit v (k+i) = m
      · exact Or.inl e
      · refine Or.inr fun eq => ne (A.ar ?_)
        let z : Fin m := ⟨digit v (k+i),by have := h.bounded _ (ir i); omega⟩
        exact ((h.right i z).mpr rfl).trans ((h.right j z).mpr eq.symm).symm
  · cases b with
    | true =>
      intro i
      by_cases e : digit v i = m
      · exact Or.inl e
      · refine Or.inr fun eq => ?_
        let z : Fin m := ⟨digit v i,by have := h.bounded _ (il i); omega⟩
        exact hm i (q z) (Prod.ext ((h.left i z).mpr rfl) ((h.right i z).mpr eq.symm))
    | false =>
      obtain ⟨i,left|right⟩ := hm
      · refine ⟨i,Or.inl (Classical.byContradiction fun ne => ?_)⟩
        let z : Fin m := ⟨digit v i,by have := h.bounded _ (il i); omega⟩
        exact left (q z) ((h.left i z).mpr rfl)
      · refine ⟨i,Or.inr (Classical.byContradiction fun ne => ?_)⟩
        let z : Fin m := ⟨digit v (k+i),by have := h.bounded _ (ir i); omega⟩
        exact right (q z) ((h.right i z).mpr rfl)

end AharoniBerger.CoverAnchors
