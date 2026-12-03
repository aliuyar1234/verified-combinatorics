import InducibilityP4.HostCover
import InducibilityP4.Flags

namespace InducibilityP4.Canon
open Flags HostCover

/-- Bring the vertex at position i to the front by adjacent swaps. -/
private def front : Nat → List Nat
  | 0 => []
  | i+1 => (front i).map Nat.succ ++ [0]

/-- Enumerate swap words by choosing the first label, then ordering the remainder. -/
def orders : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.finRange (n+1)).flatMap fun i =>
      (orders n).map fun w => front i.val ++ w.map Nat.succ

theorem length_orders_succ (k : Nat) : (orders (k+1)).length = (k+1) * (orders k).length := by
  simp only [orders, List.length_flatMap, List.length_map, List.map_const',
    List.length_finRange, List.sum_replicate_nat]

theorem length_orders_seven : (orders 7).length = 5040 := by
  simp only [length_orders_succ]
  rfl

/-- The corresponding list of vertex orders, enumerated without replacement. -/
def arrangements [DecidableEq α] (k : Nat) (l : List α) : List (List α) :=
  match k with
  | 0 => [[]]
  | k+1 => l.flatMap fun x => (arrangements k (l.erase x)).map (x::·)

private theorem reorder_append (a b : List Nat) (xs : List α) :
    reorder (a++b) xs = reorder b (reorder a xs) := List.foldl_append

private theorem reorder_tail (a : α) (w : List Nat) (xs : List α) :
    reorder (w.map Nat.succ) (a::xs) = a::reorder w xs := by
  induction w generalizing xs with
  | nil => rfl
  | cons i w ih => exact ih (swapAt i xs)

private theorem reorder_front {i : Nat} (xs : List α) (hi : i < xs.length) :
    reorder (front i) xs = xs[i] :: xs.eraseIdx i := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ hi)
    | cons x xs => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      rw [front, reorder_append, reorder_tail, ih xs (by simpa using hi)]
      rfl

private theorem get_map_fin {α} (xs : List α) {k : Nat} (h : xs.length = k) :
    (List.finRange k).map (fun i => xs[i.val]'(h ▸ i.isLt)) = xs := by
  subst k
  rw [List.finRange, List.map_ofFn]
  exact List.ofFn_getElem

theorem reorder_orders [DecidableEq α] (k : Nat) (xs : List α) (hs : xs.length = k)
    (hn : xs.Nodup) :
    ((orders k).map fun w => reorder w xs) = arrangements k xs := by
  induction k generalizing xs with
  | zero => have hz : xs = [] := List.length_eq_zero_iff.mp hs; subst xs; rfl
  | succ k ih =>
    rw [orders, List.map_flatMap, arrangements]
    let get (i : Fin (k+1)) := xs[i.val]'(by omega)
    have hm : (List.finRange (k+1)).map get = xs := get_map_fin xs hs
    conv => rhs; arg 2; rw [←hm]
    rw [List.flatMap_map]
    apply congrArg (fun f => (List.finRange (k+1)).flatMap f)
    funext i
    have hh : i.val < xs.length := by omega
    have he : xs.erase (get i) = xs.eraseIdx i.val :=
      List.erase_eq_eraseIdx_of_idxOf (hn.idxOf_getElem i.val hh)
    simp only [List.map_map, Function.comp_def, reorder_append, reorder_front xs hh, reorder_tail, he]
    rw [←ih (xs.eraseIdx i.val) (by rw [List.length_eraseIdx_of_lt hh, hs]; rfl)
      (hn.eraseIdx i.val), List.map_map]
    rfl

theorem symmetrize_eq_arrangements [DecidableEq α] (k : Nat) (xs : List α) (hs : xs.length = k)
    (hn : xs.Nodup) (f : List α → Int) :
    symmetrize (orders k) f xs = total (arrangements k xs) f := by
  rw [←reorder_orders k xs hs hn]
  simp [symmetrize, total, List.map_map, Function.comp_def]

private theorem mapChunks {l : List α} (f g : α → List β)
    (h : ∀ x, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact (h x).append ih

private theorem arrangements_perm [DecidableEq α] (k : Nat) {l m : List α} (h : l.Perm m) :
    (arrangements k l).Perm (arrangements k m) := by
  induction k generalizing l m with
  | zero => exact .refl _
  | succ k ih =>
    unfold arrangements
    apply List.Perm.trans (List.Perm.flatMap_right _ h)
    apply mapChunks
    intro x
    exact (ih (h.erase x)).map (x::·)

theorem total_perm {l m : List α} (h : l.Perm m) (f : α → Int) : total l f = total m f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [total] at ih ⊢; rw [ih]
  | swap a b l => simp [total, Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem map_finRange_perm {n : Nat} (s : Relabeling n)
    (sl : ∀ x, s.backward (s.forward x) = x) (sr : ∀ x, s.forward (s.backward x) = x) :
    ((List.finRange n).map s.forward).Perm (List.finRange n) := by
  have inj {a b} (h : s.forward a = s.forward b) : a = b := by
    simpa only [sl] using congrArg s.backward h
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map s.forward
    (fun _ _ h e => h (inj e))) (List.nodup_finRange n)).mpr
  intro x
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨s.backward x, sr x⟩

/-- A full permutation average is invariant under relabeling of its vertices.
The functions can include complementary graphs whenever the local score has that symmetry. -/
theorem symmetrize_relabel {k : Nat} (s : Relabeling k)
    (sl : ∀ x, s.backward (s.forward x) = x) (sr : ∀ x, s.forward (s.backward x) = x)
    (f g : List (Fin k) → Int) (hg : ∀ xs, f xs = g (xs.map s.forward)) :
    symmetrize (orders k) f (List.finRange k) = symmetrize (orders k) g (List.finRange k) := by
  let l := List.finRange k
  have p := map_finRange_perm s sl sr
  calc
    symmetrize (orders k) f l = symmetrize (orders k) g (l.map s.forward) := by
      simp [symmetrize, hg, reorder_map]
    _ = total (arrangements k (l.map s.forward)) g := symmetrize_eq_arrangements k _ (by simp)
      (p.nodup_iff.mpr (List.nodup_finRange k)) g
    _ = total (arrangements k l) g := total_perm (arrangements_perm k p) g
    _ = _ := (symmetrize_eq_arrangements k l (by simp [l]) (List.nodup_finRange k) g).symm

private theorem graph_ext {n : Nat} {G H : FinGraph n}
    (h : ∀ x y, G.adj x y = H.adj x y) : G = H := by
  cases G
  cases H
  congr
  exact funext fun x => funext fun y => h x y

/-- On distinct labels, a validated witness transports either the graph or its complement. -/
theorem pullback_relabel {n : Nat} {G H : FinGraph n} {s : Relabeling n} (v : Valid G H s) :
    H.pullback s.forward = (if s.flip then G.complement else G) ∧
    H.complement.pullback s.forward = (if s.flip then G else G.complement) := by
  obtain ⟨sl, _, he⟩ := v
  have inj {x y} (h : s.forward x = s.forward y) : x = y := by
    simpa only [sl] using congrArg s.backward h
  constructor <;> apply graph_ext <;> intro x y
  all_goals
    by_cases h : x = y
    · subst y
      cases s.flip <;> simp [FinGraph.irrefl]
    · have ne : s.forward x ≠ s.forward y := fun e => h (inj e)
      have edge := he x y h
      cases hf : s.flip <;>
        simp [FinGraph.pullback, FinGraph.complement, h, ne, hf, edge]

/-- A score added to its complementary score descends to complement representatives. -/
theorem symmetrize_complements {k : Nat} (G H : FinGraph k) (h : Equivalent G H)
    (f : FinGraph k → List (Fin k) → Int)
    (natural : ∀ X (p : Fin k → Fin k) xs, f X (xs.map p) = f (X.pullback p) xs) :
    symmetrize (orders k) (fun xs => f G xs + f G.complement xs) (List.finRange k) =
    symmetrize (orders k) (fun xs => f H xs + f H.complement xs) (List.finRange k) := by
  obtain ⟨s,v⟩ := h
  apply symmetrize_relabel s v.1 v.2.1
  intro xs
  obtain ⟨h₁,h₂⟩ := pullback_relabel v
  rw [natural, natural, h₁, h₂]
  cases s.flip <;> simp [Int.add_comm]

end InducibilityP4.Canon
