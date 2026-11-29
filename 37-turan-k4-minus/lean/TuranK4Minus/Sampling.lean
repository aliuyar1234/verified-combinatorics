import TuranK4Minus.Orders
import TuranK4Minus.Weighted
import TuranK4Minus.Maximizer

namespace TuranK4Minus.Sampling
open FlagBound Orders Variations

set_option maxHeartbeats 2500000 in
theorem nonpos_of_local (sample : List α) (F : List α → Int)
    (localScore : ∀ v : Fin 7 → α,
      s (arrangements 7 labels) (fun p => F (p.map v)) ≤ 0) :
    listTotal sample F ≤ 0 := by
  let ps := arrangements 7 labels
  let word (p : {l // l ∈ ps}) := Classical.choose (to_word (arranged_perm 7 labels p.val rfl p.property))
  have word_ok (p : {l // l ∈ ps}) : moves (word p) labels = p.val :=
    Classical.choose_spec (to_word (arranged_perm 7 labels p.val rfl p.property))
  have commute (ls : List {l // l ∈ ps}) :
      listTotal sample (fun xs => s ls (fun p => F (moves (word p) xs))) =
      (ls.length : Int)*listTotal sample F := by
    induction ls with
    | nil =>
      change total sample (fun _ _ _ _ _ _ _ => 0) = 0 * _
      simp only [total,s_const,Int.mul_zero,Int.zero_mul]
    | cons p l ih =>
      change listTotal sample (fun xs => F (moves (word p) xs) + s l _) = _
      have add (A B : List α → Int) :
          listTotal sample (fun xs => A xs + B xs) = listTotal sample A + listTotal sample B := by
        simp only [listTotal,total,s_add]
      rw [add,moves_total,ih]; simp [Int.add_mul]; omega
  have upper : listTotal sample (fun xs => s ps.attach (fun p => F (moves (word p) xs))) ≤ 0 := by
    have nonpos (ls : List α) (f : α → Int) (h : ∀ i, f i ≤ 0) : s ls f ≤ 0 := by
      induction ls with
      | nil => exact Int.le_refl 0
      | cons i _ ih => exact Int.add_nonpos (h i) ih
    unfold listTotal total
    iterate 7 (apply nonpos; intro)
    rename_i a b c d e f g
    let v := #v[a,b,c,d,e,f,g].get
    change s ps.attach (fun p => F (moves (word p) (labels.map v))) ≤ 0
    simp only [← move_map,word_ok,s,List.map_subtype,List.unattach_attach]
    exact localScore v
  rw [commute] at upper
  have mem : labels ∈ ps := ordered_mem labels
  have ne := List.ne_nil_of_mem mem
  have pos : (0 : Int) < ps.attach.length := by simp; exact_mod_cast List.length_pos_iff.mpr ne
  exact Int.le_of_not_gt (fun h => (Int.not_lt.mpr upper) (Int.mul_pos pos h))

/-- Only the first five sampled vertices select the signed multiplier. -/
structure DegreeRow where
  multiplier : Hypergraph3 5 → Int
  limit : Nat
  bounded : ∀ G, -(limit : Int) ≤ multiplier G ∧ multiplier G ≤ limit

def DegreeRow.term (r : DegreeRow) (H : Hypergraph3 n) (a b c d e f g : Fin n) :=
  r.multiplier (H.pullback #v[a,b,c,d,e].get) *
    (Codegree.edge H a f g - Codegree.edge H b f g)

private theorem sum_lower (l : List α) (F : α → Int) (lb : Int)
    (h : ∀ i ∈ l, lb ≤ F i) : (l.length : Int)*lb ≤ s l F := by
  induction l with
  | nil => simp [s]
  | cons i l ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hh := h i (by simp)
    change _ ≤ F i + s l F
    simp only [List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,Int.add_mul,Int.one_mul]
    omega

theorem degree_error (row : DegreeRow) (H : Hypergraph3 n) (v : Fin n → Nat)
    (hf : Feasible M (fun i => (v i : Int)))
    (best : ∀ z, Feasible M z → cubic H z ≤ cubic H (fun i => (v i : Int))) :
    let xs := Weighted.clones (List.finRange n) v;
    -2*(row.limit : Int)*M^6 ≤ total xs (row.term H) := by
  let xs := Weighted.clones (List.finRange n) v
  let w : Weights n := fun i => v i
  have hm : (xs.length : Int) = M := by
    have h := Weighted.sum_clones (List.finRange n) v (fun _ => (1 : Int))
    simpa only [s_const,Int.mul_one,hf.2] using h
  have pos : 0 ≤ M := hm ▸ Int.natCast_nonneg _
  have supp (i) (hi : i ∈ xs) : 0 < w i := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨hj,eq⟩ := List.mem_replicate.mp hj
    subst i; simp [w]; omega
  have link (a) : s xs (fun f => s xs (Codegree.edge H a f)) = tri H (point a) w w := by
    rw [tri_point,Weighted.sum_clones]
    congr 1; funext b; rw [Weighted.sum_clones,← s_mul]
    simp [w,Codegree.edge,Int.mul_assoc]
  let cost : Int := -2*row.limit*M
  have bound (a b c d e : Fin n) (ha : a ∈ xs) (hb : b ∈ xs) :
      cost ≤ s xs (fun f => s xs (fun g => row.term H a b c d e f g)) := by
    have ab := link_gap H hf best a b (supp a ha)
    have ba := link_gap H hf best b a (supp b hb)
    have limits := row.bounded (H.pullback #v[a,b,c,d,e].get)
    simp only [DegreeRow.term,s_mul,Int.sub_eq_add_neg,s_add,s_neg,link]
    dsimp [cost]
    have box {x y t l : Int} (ht : 0 ≤ t) (hl : 0 ≤ l) (hx : -l ≤ x ∧ x ≤ l)
        (hy : -t ≤ y ∧ y ≤ t) : -(l*t) ≤ x*y := by
      by_cases h : 0 ≤ x
      · have h₁ := Int.mul_le_mul_of_nonneg_left hy.1 h
        have h₂ := Int.mul_le_mul_of_nonneg_right hx.2 ht
        grind only
      · have h₁ := Int.mul_le_mul_of_nonpos_left (by omega : x ≤ 0) hy.2
        have h₂ := Int.mul_le_mul_of_nonneg_right hx.1 ht
        grind only
    have hh := box (t := 2*M) (by omega) (Int.natCast_nonneg row.limit) limits
      (y := tri H (point a) w w + -tri H (point b) w w) (by dsimp [w] at *; omega)
    grind only
  change -2*(row.limit : Int)*M^6 ≤ total xs (row.term H)
  have lift {F : Fin n → Int} {z : Int} (h : ∀ i ∈ xs, z ≤ F i) : M*z ≤ s xs F :=
    hm ▸ sum_lower xs F z h
  have est : M*(M*(M*(M*(M*cost)))) ≤ total xs (row.term H) := by
    unfold total
    iterate 5 (apply lift; intro _ _)
    apply bound <;> assumption
  simpa only [cost,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using est

end TuranK4Minus.Sampling
