import AharoniBerger.Left
import AharoniBerger.Reindex
import AharoniBerger.Shape

namespace AharoniBerger.Shape5

/-- Base-seven digits are the occurrence counts, with lower mask values first. -/
def score (s : List Nat) : Nat :=
  (List.range 31).foldl (fun a i => a * 7 + s.count (i+1)) 0

private theorem score_perm {s t : List Nat} (h : s.Perm t) : score s = score t := by
  unfold score
  congr 1
  funext a i
  rw [h.count_eq]

private theorem score_bounded (s : List Nat) : score s ≤
    (List.range 31).foldl (fun a _ => a * 7 + s.length) 0 := by
  unfold score
  generalize List.range 31 = xs
  suffices H : ∀ a b : Nat, a ≤ b →
      xs.foldl (fun k i => k * 7 + s.count (i+1)) a ≤
      xs.foldl (fun k _ => k * 7 + s.length) b from H _ _ (Nat.le_refl 0)
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro a b h
    apply ih
    have := List.count_le_length (a := x+1) (l := s)
    change a * 7 + s.count (x+1) ≤ b * 7 + s.length
    omega

private theorem maximum {α : Type} (w : α → Nat) (B : Nat) (hb : ∀ x, w x ≤ B) (a : α) :
    ∃ x, ∀ y, w y ≤ w x := by
  classical
  by_cases h : ∀ y, w y ≤ w a
  · exact ⟨a,h⟩
  · simp only [Classical.not_forall, Nat.not_le] at h
    obtain ⟨y,hy⟩ := h
    exact maximum w B hb y
termination_by B - w a
decreasing_by have := hb y; omega

private theorem high_bit (p : Fin 5 → Fin 5) (x i : Nat) (hi : 5 ≤ i) :
    (rename p x).testBit i = false := by
  have term (k : Fin 5) : (if x.testBit k.val then 2^(p k).val else 0).testBit i = false := by
    have hne : (p k).val ≠ i := by have := (p k).isLt; omega
    split <;> simp [hne]
  simp only [rename, Nat.testBit_or, term, Bool.or_self]

theorem rename_compose (p q : Fin 5 → Fin 5)
    (hp : Function.Injective p) (hq : Function.Injective q) (x : Nat) :
    rename q (rename p x) = rename (q ∘ p) x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · obtain ⟨c,hc⟩ := Left.fin_onto (hq.comp hp) ⟨i,hi⟩
    have eqi : i = (q (p c)).val := (congrArg Fin.val hc).symm
    rw [eqi, ← rename_bit q (fun _ _ h => hq h) _ (p c), ← rename_bit p (fun _ _ h => hp h) _ c]
    exact rename_bit (q ∘ p) (fun _ _ h => hp (hq h)) x c
  · rw [high_bit _ _ _ (by omega), high_bit _ _ _ (by omega)]

/-- Every shape has a sorted member of its colour orbit whose incidence counts
are lexicographically greatest when every multiplicity is at most six. -/
theorem exists_max_rename (s : List Nat) :
    ∃ p : Fin 5 → Fin 5, Function.Injective p ∧
      ∃ t : List Nat, t.Pairwise (· ≤ ·) ∧ t.Perm (s.map (rename p)) ∧
        ∀ q : Fin 5 → Fin 5, Function.Injective q → score (t.map (rename q)) ≤ score t := by
  let T := {p : Fin 5 → Fin 5 // Function.Injective p}
  let w (p : T) := score (s.map (rename p.val))
  let B := (List.range 31).foldl (fun a _ => a * 7 + s.length) 0
  have hb (p : T) : w p ≤ B := by simpa [B,w] using score_bounded (s.map (rename p.val))
  obtain ⟨⟨p,hp⟩,hmax⟩ := maximum w B hb (⟨id, fun {a b} h => h⟩ : T)
  let t := (s.map (rename p)).mergeSort (fun a b => decide (a ≤ b))
  have hperm : t.Perm (s.map (rename p)) := List.mergeSort_perm _ _
  have hsort : t.Pairwise (· ≤ ·) := by
    simpa [t] using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) (s.map (rename p))
  refine ⟨p,hp,t,hsort,hperm,?_⟩
  intro q hq
  have heq := score_perm (hperm.map (rename q))
  rw [heq, score_perm hperm, List.map_map]
  have hcomp : rename q ∘ rename p = rename (q ∘ p) := funext (rename_compose p q hp hq)
  rw [hcomp]
  exact hmax ⟨q ∘ p,hq.comp hp⟩

private theorem short_bit {x i : Nat} (hx : x < 32) (hi : x.testBit i) : i < 5 := by
  have h := Nat.ge_two_pow_of_testBit hi
  apply Classical.byContradiction
  intro hge
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 5 ≤ i by omega)
  omega

theorem rename_preserves_conditions (p : Fin 5 → Fin 5) (hp : Function.Injective p)
    {s t : List Nat} (ht : t.Perm (s.map (rename p)))
    (hb : ∀ x ∈ s, 0 < x ∧ x < 32)
    (hi : s.Pairwise (fun x y => x &&& y ≠ 0))
    (hc : ∀ c : Fin 5, s.countP (fun x => x.testBit c.val) = m) :
    (∀ x ∈ t, 0 < x ∧ x < 32) ∧
    t.Pairwise (fun x y => x &&& y ≠ 0) ∧
    ∀ c : Fin 5, t.countP (fun x => x.testBit c.val) = m := by
  have bits := rename_bit p (fun _ _ h => hp h)
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (ht.mem_iff.mp hy)
    refine ⟨?_,Nat.lt_pow_two_of_testBit _ (high_bit p x)⟩
    obtain ⟨i,hei⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_gt (hb x hx).1)
    let c : Fin 5 := ⟨i,short_bit (hb x hx).2 hei⟩
    have h := bits x c
    have hv : x.testBit c.val = true := hei
    rw [hv] at h
    exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.ge_two_pow_of_testBit h.symm)
  constructor
  · apply (ht.pairwise_iff (R := fun x y => x &&& y ≠ 0)
      (fun {x y} h => by rwa [Nat.and_comm])).mpr
    apply List.pairwise_map.mpr
    refine hi.imp_of_mem (fun {x y} hx _ h => ?_)
    obtain ⟨i,he⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at he
    let c : Fin 5 := ⟨i,short_bit (hb x hx).2 he.1⟩
    have ha : (rename p x).testBit (p c).val = true := (bits x c).symm.trans he.1
    have hb' : (rename p y).testBit (p c).val = true := (bits y c).symm.trans he.2
    intro eq
    have := congrArg (fun z : Nat => z.testBit (p c).val) eq
    simp [Nat.testBit_and,ha,hb'] at this
  · intro d
    obtain ⟨c,rfl⟩ := Left.fin_onto hp d
    rw [ht.countP_eq, List.countP_map, ← hc c]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply, ← bits x c]

/-- A proof for each maximum-score compressed shape transfers to arbitrary families. -/
theorem of_max_shape_good (hm : 0 < m)
    (solve : ∀ t : List Nat, t.Pairwise (· ≤ ·) →
      (∀ x ∈ t, 0 < x ∧ x < 32) → t.Pairwise (fun x y => x &&& y ≠ 0) →
      (∀ c : Fin 5, t.countP (fun x => x.testBit c.val) = m) →
      (∀ q : Fin 5 → Fin 5, Function.Injective q → score (t.map (rename q)) ≤ score t) →
      Left.ShapeGood 5 m t) : AharoniBergerAt 5 m := by
  apply Left.of_shapeGood (by decide) hm
  intro s _ hb hi hc
  obtain ⟨p,hp,t,hs,ht,hmax⟩ := exists_max_rename s
  obtain ⟨hb',hi',hc'⟩ := rename_preserves_conditions p hp ht hb hi hc
  exact Left.shapeGood_of_rename p hp _ (fun x _ c => rename_bit p (fun _ _ h => hp h) x c)
    ht (fun c => (Left.shapeRow_length s c).trans (hc c))
    (fun c => (Left.shapeRow_length t c).trans (hc' c))
    (solve t hs hb' hi' hc' hmax)

end AharoniBerger.Shape5
