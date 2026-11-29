import CaccettaHaggkvist.Score6
import CaccettaHaggkvist.WitnessProducts6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate

structure ParentSet (r : Nat) where
  parents : List (Fin r)
  witness : Fin r

def ParentSet.term {r} (row : ParentSet r) (p q : Nat)
    (edge : Fin r → Fin r → Bool) (outgoing incoming : Fin r → Bool) : Int :=
  if !row.parents.isEmpty && row.parents.all (fun i => i == row.witness || edge i row.witness) then
    if row.parents.all outgoing then 0
    else (q : Int) * indicator (row.parents.all (fun i => !(incoming i))) - p
  else 0

abbrev WitnessHyp {n} (G : OrientedGraph n) (p q : Nat) :=
  ∀ (parents : List (Fin n)), parents ≠ [] → ∀ w,
    (∀ t ∈ parents, t = w ∨ G.arc t w = true) →
    0 ≤ s (List.finRange n) (locTerm G p q parents)

theorem ParentSet.nonneg {n r p q} (row : ParentSet r) (G : OrientedGraph n)
    (hw : WitnessHyp G p q) (root : Fin r → Fin n) :
    0 ≤ s (List.finRange n) (fun z => row.term p q
      (fun i j => G.arc (root i) (root j)) (fun i => G.arc (root i) z)
      (fun i => G.arc z (root i))) := by
  unfold ParentSet.term
  split
  · rename_i h
    obtain ⟨ne, active⟩ := Bool.and_eq_true_iff.mp h
    have hn : row.parents ≠ [] := by intro he; simp [he] at ne
    have bound := hw (row.parents.map root) (by simpa using hn) (root row.witness) (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp active i hi) with hi | hi
      · exact Or.inl (congrArg root (beq_iff_eq.mp hi))
      · exact Or.inr hi)
    change 0 ≤ s (List.finRange n) (fun z => locTerm G p q (row.parents.map root) z) at bound
    simpa only [locTerm, inside, allowed, List.all_map, Function.comp_def] using bound
  · simp [s_const]


def sampleLists (l : List α) : Nat → (List α → Int) → Int
  | 0, f => f []
  | k+1, f => s l (fun x => sampleLists l k (fun xs => f (x :: xs)))

private theorem samples_congr (l : List α) (k) (f g : List α → Int)
    (h : ∀ xs, xs.length = k → f xs = g xs) :
    sampleLists l k f = sampleLists l k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih => unfold sampleLists; congr 1; funext x
                 exact ih _ _ (fun xs he => h _ (by simp [he]))

private theorem samples_nonneg (l : List α) (k) (f : List α → Int)
    (h : ∀ xs, xs.length = k → 0 ≤ f xs) : 0 ≤ sampleLists l k f := by
  induction k generalizing f with
  | zero => exact h [] rfl
  | succ k ih => apply s_nonneg; intro x
                 exact ih _ (fun xs he => h _ (by simp [he]))

private theorem samples_append (l : List α) (i j) (f : List α → Int) :
    sampleLists l (i+j) f =
    sampleLists l i (fun xs => sampleLists l j (fun ys => f (xs++ys))) := by
  induction i generalizing f with
  | zero => simp [sampleLists]
  | succ i ih =>
    rw [Nat.succ_add]
    unfold sampleLists
    congr 1; funext x
    exact ih _

private theorem samples_mul (l : List α) (k) (a : Int) (f : List α → Int) :
    sampleLists l k (fun xs => a*f xs) = a*sampleLists l k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [sampleLists, ih, s_mul]

private theorem samples_mul_right (l : List α) (k) (a : Int) (f : List α → Int) :
    sampleLists l k (fun xs => f xs*a) = sampleLists l k f*a := by
  simp only [Int.mul_comm _ a, samples_mul]

def pairedProduct (f : β → α → Int) : List β → List α → Int
  | b :: bs, a :: tail => f b a * pairedProduct f bs tail
  | _, _ => 1

private theorem samples_product (l : List α) (bs : List β) (f : β → α → Int)
    (h : ∀ b, 0 ≤ s l (f b)) : 0 ≤ sampleLists l bs.length (pairedProduct f bs) := by
  induction bs with
  | nil => exact (by decide : (0 : Int) ≤ 1)
  | cons b bs ih =>
    change 0 ≤ s l (fun x => sampleLists l bs.length (fun xs => f b x * pairedProduct f bs xs))
    simp only [samples_mul, s_mul_right]
    exact Int.mul_nonneg (h b) ih

def rootsDiagram (R : α → α → E) (xs : List α) : Matrix :=
  xs.map fun x => xs.map (R x)

private theorem diagram_map (R : β → β → E) (f : α → β) (xs : List α) :
    rootsDiagram R (xs.map f) = rootsDiagram (fun x y => R (f x) (f y)) xs := by
  simp [rootsDiagram, List.map_map, Function.comp_def]

structure ProductBlock (r : Nat) where
  extension : Nat
  parents : List (ParentSet r)
  enabled : Matrix → Bool
  index : Matrix → Nat
  gram : Gram
  weight : Nat

def rootTerm (R : α → α → E) (xs : List α) (p q : Nat) (row : ParentSet r) (z : α) : Int :=
  row.term p q (fun i j => cell (rootsDiagram R xs) i j == .f)
    (fun i => ((xs.map (fun x => R x z))[i.val]?.getD .z) == .f)
    (fun i => ((xs.map (fun x => R z x))[i.val]?.getD .z) == .f)

private theorem edge_bool {n} (G : OrientedGraph n) (a b) : (rel G a b == .f) = G.arc a b := by
  apply Bool.eq_iff_iff.mpr; simp [rel_f]

private theorem rootTerm_nonneg {n p q r} (G : OrientedGraph n) (hw : WitnessHyp G p q)
    (xs : List (Fin n)) (hlen : xs.length = r) (row : ParentSet r) :
    0 ≤ s (List.finRange n) (rootTerm (rel G) xs p q row) := by
  let root (i : Fin r) := xs[i.val]'(hlen ▸ i.isLt)
  have hi (i : Fin r) : i.val < xs.length := hlen ▸ i.isLt
  change 0 ≤ s (List.finRange n) (fun z => rootTerm (rel G) xs p q row z)
  simpa only [rootTerm, rootsDiagram, cell, List.getElem?_map, List.getElem?_eq_getElem (hi _),
    Option.map_some, Option.getD_some, edge_bool, root] using row.nonneg G hw root

def ProductBlock.parts (b : ProductBlock r) (p q : Nat) (R : α → α → E)
    (roots left right tests : List α) : Int :=
  if b.enabled (rootsDiagram R roots) then
    (b.weight : Int) * (b.gram.dot 0 (b.index (rootsDiagram R (roots++left)))
      (b.index (rootsDiagram R (roots++right))) * pairedProduct (rootTerm R roots p q) b.parents tests)
  else 0

def ProductBlock.eval (b : ProductBlock r) (p q : Nat) (R : α → α → E) (xs : List α) : Int :=
  let ys := xs.drop r
  let zs := ys.drop b.extension
  b.parts p q R (xs.take r) (ys.take b.extension) (zs.take b.extension) (zs.drop b.extension)

private theorem product_map (f : β → α → Int) (g : γ → α) (bs : List β) (xs : List γ) :
    pairedProduct f bs (xs.map g) = pairedProduct (fun b x => f b (g x)) bs xs := by
  induction bs generalizing xs with
  | nil => rfl
  | cons b bs ih => cases xs <;> simp [pairedProduct, ih]

theorem ProductBlock.eval_map (b : ProductBlock r) (p q : Nat) (R : β → β → E)
    (f : α → β) (xs : List α) : b.eval p q R (xs.map f) =
      b.eval p q (fun x y => R (f x) (f y)) xs := by
  simp only [ProductBlock.eval, ProductBlock.parts, ← List.map_drop, ← List.map_take,
    ← List.map_append, diagram_map, product_map]
  unfold rootTerm
  simp only [diagram_map, List.map_map, Function.comp_def]


private theorem samples_rows (l : List α) (n) (rows : List β) (f : β → List α → Int) :
    sampleLists l n (fun xs => s rows (fun j => f j xs)) =
      s rows (fun j => sampleLists l n (f j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sampleLists, ih]
    exact s_comm l rows _

private theorem gram_samples (g : Gram) (l : List α) (n) (f : List α → Nat) :
    0 ≤ sampleLists l n (fun xs => sampleLists l n (fun ys => g.dot 0 (f xs) (f ys))) := by
  simp only [g.correct, samples_rows, samples_mul, samples_mul_right]
  apply s_nonneg; intro k
  let a := sampleLists l n (fun xs => g.coeff 0 (f xs) k)
  change 0 ≤ a*a
  cases a <;> simp [Int.negSucc_mul_negSucc] <;> apply Int.mul_nonneg <;> omega

private theorem ProductBlock.fixedRoot_nonneg {n p q r} (b : ProductBlock r) (G : OrientedGraph n)
    (hw : WitnessHyp G p q) (roots : List (Fin n)) (hr : roots.length = r) :
    0 ≤ sampleLists (List.finRange n) (b.extension+(b.extension+b.parents.length))
      (fun tail => b.eval p q (rel G) (roots++tail)) := by
  let l := List.finRange n
  rw [samples_append]
  have hsplit (left right tests : List (Fin n)) (hl : left.length = b.extension)
      (hy : right.length = b.extension) : b.eval p q (rel G) (roots++(left++(right++tests))) =
        b.parts p q (rel G) roots left right tests := by
    simp only [ProductBlock.eval, List.take_left' hr, List.drop_left' hr, List.take_left' hl,
      List.drop_left' hl, List.take_left' hy, List.drop_left' hy]
  have eq : sampleLists l b.extension (fun left =>
      sampleLists l (b.extension+b.parents.length) (fun tail => b.eval p q (rel G) (roots++(left++tail)))) =
      sampleLists l b.extension (fun left => sampleLists l b.extension (fun right =>
        sampleLists l b.parents.length (fun tests => b.parts p q (rel G) roots left right tests))) := by
    apply samples_congr; intro left hl
    rw [samples_append]
    apply samples_congr; intro right hy
    apply samples_congr; intro tests _
    exact hsplit left right tests hl hy
  rw [eq]
  by_cases he : b.enabled (rootsDiagram (rel G) roots) = true
  · simp only [ProductBlock.parts, he, ↓reduceIte, samples_mul, samples_mul_right]
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg (gram_samples b.gram l b.extension _)
      (samples_product l b.parents _ (rootTerm_nonneg G hw roots hr)))
  · apply samples_nonneg; intro left _
    apply samples_nonneg; intro right _
    apply samples_nonneg; intro tests _
    simp [ProductBlock.parts, he]

def groupEval (blocks : Matrix → List (ProductBlock r)) (p q : Nat) (R : α → α → E)
    (xs : List α) : Int := s (blocks (rootsDiagram R (xs.take r))) fun b =>
  if r + (b.extension+(b.extension+b.parents.length)) = 6 ∧ b.parents ≠ [] then b.eval p q R xs else 0

def groupScore (blocks : Matrix → List (ProductBlock r)) (p q : Nat) (g : Matrix) : Int :=
  groupEval blocks p q (fun (i j : Fin 6) => cell g i j) (List.finRange 6)

theorem group_nonneg {n p q r} (hr₆ : r ≤ 6) (blocks : Matrix → List (ProductBlock r))
    (G : OrientedGraph n) (hw : WitnessHyp G p q) :
    0 ≤ sampleTotal (List.finRange n) (fun xs => groupScore blocks p q (sampled G xs)) := by
  let l := List.finRange n
  change 0 ≤ sampleLists l 6 (fun xs => groupScore blocks p q (sampled G xs))
  have transfer : sampleLists l 6 (fun xs => groupScore blocks p q (sampled G xs)) =
      sampleLists l 6 (groupEval blocks p q (rel G)) := by
    apply samples_congr; intro xs hx
    let f (i : Fin 6) := xs[i.val]'(by rw [hx]; exact i.isLt)
    have hm : (List.finRange 6).map f = xs := by apply List.ext_getElem <;> simp [f,hx]
    have edges (i j : Fin 6) : cell (sampled G xs) i j = rel G (f i) (f j) := by
      simp [sampled, cell, f, List.getElem?_eq_getElem (show i.val < xs.length by rw [hx]; exact i.isLt),
        List.getElem?_eq_getElem (show j.val < xs.length by rw [hx]; exact j.isLt)]
    unfold groupScore groupEval
    simp only [edges]
    conv => rhs; rw [← hm]
    simp only [← List.map_take, diagram_map, ProductBlock.eval_map]
  rw [transfer, show 6 = r+(6-r) by omega, samples_append]
  apply samples_nonneg; intro roots hr
  simp only [groupEval, List.take_left' hr, samples_rows]
  apply s_nonneg; intro b
  by_cases h : r + (b.extension+(b.extension+b.parents.length)) = 6 ∧ b.parents ≠ []
  · simp only [h, ↓reduceIte]
    rw [show 6-r = b.extension+(b.extension+b.parents.length) by omega]
    simpa [h.1,h.2] using b.fixedRoot_nonneg G hw roots hr
  · apply samples_nonneg; intro xs _; simp [h]

end CaccettaHaggkvist.Canon6
