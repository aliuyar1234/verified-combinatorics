import AharoniBerger.Targets
import Std

namespace AharoniBerger.Incidence

abbrev Rel (m n : Nat) := Fin m → Fin n → Bool

def coincides [DecidableEq α] {m n : Nat} (x : Fin m → α) (y : Fin n → α) : Rel m n :=
  fun i j => decide (x i = y j)

def Independent {m n : Nat} (a : Rel m n) : Prop :=
  (∀ i j k, j ≠ k → ¬ (a i j = true ∧ a i k = true)) ∧
  (∀ i j k, j ≠ k → ¬ (a j i = true ∧ a k i = true))

def Consistent {m n p : Nat} (a : Rel m n) (b : Rel m p) (c : Rel n p) : Prop :=
  ∀ i j k, (a i j = true → b i k = c j k) ∧
            (b i k = true → a i j = c j k)

theorem independent_coincides [DecidableEq α] {m n : Nat} (x : Fin m → α) (y : Fin n → α)
    (hx : ∀ i j, i ≠ j → x i ≠ x j) (hy : ∀ i j, i ≠ j → y i ≠ y j) :
    Independent (coincides x y) := by
  constructor <;> intro i j k h <;> simp only [coincides, decide_eq_true_eq]
  · exact fun ⟨h₁,h₂⟩ => hy j k h (h₁.symm.trans h₂)
  · exact fun ⟨h₁,h₂⟩ => hx j k h (h₁.trans h₂.symm)

theorem consistent_coincides [DecidableEq α] {m n p : Nat}
    (x : Fin m → α) (y : Fin n → α) (z : Fin p → α) :
    Consistent (coincides x y) (coincides x z) (coincides y z) := by
  intro i j k
  simp only [coincides, decide_eq_true_eq]
  constructor
  · intro h
    rw [h]
  · intro h
    simp only [h, @eq_comm _ (z k) (y j)]

def Covered {m n p : Nat} (a : Rel m n) (b : Rel m p) (c : Rel n p)
    (d : Rel m n) (e : Rel m p) (f : Rel n p) : Prop :=
  ∀ i j k, a i j || b i k || c j k || d i j || e i k || f j k

private def OnePerRow {m} (x : Fin m → Bool) := ∀ i j, i ≠ j → ¬(x i = true ∧ x j = true)

theorem escape_two (x y : Fin 3 → Bool) (hx : OnePerRow x) (hy : OnePerRow y) :
    ∃ i, x i = false ∧ y i = false := by
  simp +decide only [OnePerRow, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.forall_fin_zero,
    Fin.exists_fin_zero, and_true, or_false, false_implies, true_implies] at *
  grind (splits := 10)

private theorem four_rows (a b c d : Fin 4 → Bool)
    (ha : OnePerRow a) (hb : OnePerRow b) (hc : OnePerRow c) (hd : OnePerRow d)
    (h : ∀ k, a k || b k || c k || d k) :
    (∃ k, a k = true) ∧ (∃ k, b k = true) ∧ (∃ k, c k = true) ∧ (∃ k, d k = true) := by
  classical
  have singleton (x : Fin 4 → Bool) (hx : OnePerRow x) :
      ∃ t, ∀ k, x k = true → k = t := by
    by_cases hh : ∃ t, x t = true
    · obtain ⟨t, ht⟩ := hh
      exact ⟨t, fun k hk => Classical.byContradiction (fun hn => hx k t hn ⟨hk,ht⟩)⟩
    · exact ⟨0, fun k hk => False.elim (hh ⟨k,hk⟩)⟩
  obtain ⟨i,hi⟩ := singleton a ha
  obtain ⟨j,hj⟩ := singleton b hb
  obtain ⟨k,hk⟩ := singleton c hc
  obtain ⟨t,ht⟩ := singleton d hd
  have spare (i j k : Fin 4) : ∃ s : Fin 4, s ≠ i ∧ s ≠ j ∧ s ≠ k := by decide +revert
  have h₁ := spare j k t
  have h₂ := spare i k t
  have h₃ := spare i j t
  have h₄ := spare i j k
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨w,hw⟩ := h₃
  obtain ⟨x,hx⟩ := h₄
  refine ⟨⟨u,?_⟩,⟨v,?_⟩,⟨w,?_⟩,⟨x,?_⟩⟩
  · have := h u
    grind
  · have := h v
    grind
  · have := h w
    grind
  · have := h x
    grind

private abbrev Triple := Fin 3 → Fin 4

private def different (t : Triple) : Prop := ∀ i j, i ≠ j → t i ≠ t j

private def extension (x y z w : Triple) : Prop :=
  ∃ i j k, x i ≠ z j ∧ y i ≠ w j ∧ x i ≠ k ∧ z j ≠ k ∧ y i ≠ k ∧ w j ≠ k

private def triples : List Triple := (List.finRange 4).flatMap fun i =>
  ((List.finRange 4).filter (· != i)).flatMap fun j =>
    ((List.finRange 4).filter fun k => k != i && k != j).map fun k =>
      fun s => match s with | 0 => i | 1 => j | 2 => k

private theorem mem_triples (t : Triple) (h : different t) : t ∈ triples := by
  simp only [triples, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, Bool.and_eq_true, bne_iff_ne]
  refine ⟨t 0, t 1, h 1 0 (by decide), t 2, ⟨h 2 0 (by decide),h 2 1 (by decide)⟩,?_⟩
  funext s
  match s with | 0 | 1 | 2 => rfl

private def extendable (x y z w : Triple) : Bool :=
  (List.finRange 3).any fun i => (List.finRange 3).any fun j =>
    x i != z j && y i != w j && (List.finRange 4).any fun k =>
      x i != k && z j != k && y i != k && w j != k

private theorem extendable_spec (x y z w : Triple) : extendable x y z w = true ↔ extension x y z w := by
  simp only [extendable, extension, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    bne_iff_ne]
  grind

private theorem unit_extension : triples.all (fun y => triples.all (fun z =>
    triples.all (fun w => extendable (fun i => i.castSucc) y z w))) = true := by
  decide +kernel

private def label (a b c t : Fin 4) : Fin 4 :=
  if t = a then 0 else if t = b then 1 else if t = c then 2 else 3

private theorem label_injective (a b c i j : Fin 4) :
    a ≠ b → a ≠ c → b ≠ c → label a b c i = label a b c j → i = j := by
  decide +revert +kernel

private theorem label_surjective (a b c k : Fin 4) :
    a ≠ b → a ≠ c → b ≠ c → ∃ t, label a b c t = k := by
  decide +revert +kernel

private theorem fourth_from_unit (x y z w : Triple) (hx : different x) (hy : different y)
    (hz : different z) (hw : different w) : extension x y z w := by
  -- Use the three distinct values of x as the first three labels of the palette.
  let rename := label (x 0) (x 1) (x 2)
  have hind (i : Fin 3) : rename (x i) = i.castSucc := by
    have h10 := hx 1 0 (by decide)
    have h20 := hx 2 0 (by decide)
    have h21 := hx 2 1 (by decide)
    match i with | 0 | 1 | 2 => simp [rename, label, *] <;> rfl
  have hi (i j : Fin 4) (he : rename i = rename j) : i = j :=
    label_injective _ _ _ _ _ (hx 0 1 (by decide)) (hx 0 2 (by decide)) (hx 1 2 (by decide)) he
  have diff (v : Triple) (hv : different v) : different (rename ∘ v) :=
    fun i j hij he => hv _ _ hij (hi _ _ he)
  have h := unit_extension
  simp only [List.all_eq_true] at h
  obtain ⟨i,j,k,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (extendable_spec ..).mp
    (h _ (mem_triples _ (diff _ hy)) _ (mem_triples _ (diff _ hz)) _ (mem_triples _ (diff _ hw)))
  have hsur : ∃ t, rename t = k :=
    label_surjective _ _ _ _ (hx 0 1 (by decide)) (hx 0 2 (by decide)) (hx 1 2 (by decide))
  obtain ⟨t,ht⟩ := hsur
  refine ⟨i,j,t,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [Function.comp_apply] at * <;> grind

/-- Two matchings of size three and one matching of size four always have a transversal. -/
theorem uncover_three_three_four (a : Rel 3 3) (b c : Rel 3 4)
    (d : Rel 3 3) (e f : Rel 3 4)
    (ha : Independent a) (hb : Independent b) (hc : Independent c)
    (hd : Independent d) (he : Independent e) (hf : Independent f)
    (hl : Consistent a b c) (hr : Consistent d e f) : ¬ Covered a b c d e f := by
  classical
  intro hn
  have row i j (hij : a i j = false ∧ d i j = false) :=
    four_rows (b i) (c j) (e i) (f j) (hb.1 i) (hc.1 j) (he.1 i) (hf.1 j)
      (fun k => by simpa only [hij.1, hij.2, Bool.false_or, Bool.or_false] using hn i j k)
  have first i := row i _ (Classical.choose_spec (escape_two (a i) (d i) (ha.1 i) (hd.1 i)))
  have second j := row _ j (Classical.choose_spec (escape_two (fun i => a i j) (fun i => d i j)
    (ha.2 j) (hd.2 j)))
  let x : Triple := fun i => (first i).1.choose
  let y : Triple := fun i => (first i).2.2.1.choose
  let z : Triple := fun j => (second j).2.1.choose
  let w : Triple := fun j => (second j).2.2.2.choose
  have hx (i) : b i (x i) = true := (first i).1.choose_spec
  have hy (i) : e i (y i) = true := (first i).2.2.1.choose_spec
  have hz (j) : c j (z j) = true := (second j).2.1.choose_spec
  have hw (j) : f j (w j) = true := (second j).2.2.2.choose_spec
  have diff (r : Rel 3 4) (h : Independent r) (t : Triple) (ht : ∀ i, r i (t i) = true) :
      different t := by
    intro i j hne eq
    exact h.2 _ _ _ hne ⟨(eq ▸ ht i), ht j⟩
  obtain ⟨i,j,k,hxz,hyw,hxk,hzk,hyk,hwk⟩ := fourth_from_unit x y z w
    (diff b hb x hx) (diff e he y hy) (diff c hc z hz) (diff f hf w hw)
  have miss (r : Rel 3 4) (h : Independent r) i p q (hp : r i p = true) (hne : p ≠ q) :
      r i q = false := by
    cases hh : r i q <;> grind [Independent]
  have hab : a i j = false := by
    cases hh : a i j <;> try rfl
    have h := (hl i j (x i)).1 hh
    grind [miss c hc j (z j) (x i) (hz j) (Ne.symm hxz)]
  have hde : d i j = false := by
    cases hh : d i j <;> try rfl
    have h := (hr i j (y i)).1 hh
    grind [miss f hf j (w j) (y i) (hw j) (Ne.symm hyw)]
  have := hn i j k
  simp [hab,hde,miss b hb i _ _ (hx i) hxk, miss c hc j _ _ (hz j) hzk,
    miss e he i _ _ (hy i) hyk, miss f hf j _ _ (hw j) hwk] at this

def left {n m L R} (F : MatchingFamily n m L R) (c : Fin n) (i : Fin m) :=
  (F.edge c i).1

def right {n m L R} (F : MatchingFamily n m L R) (c : Fin n) (i : Fin m) :=
  (F.edge c i).2

def leftRel {n m L R} (F : MatchingFamily n m L R) (c d : Fin n) : Rel m m :=
  coincides (left F c) (left F d)

def rightRel {n m L R} (F : MatchingFamily n m L R) (c d : Fin n) : Rel m m :=
  coincides (right F c) (right F d)

theorem leftIndependent {n m L R} (F : MatchingFamily n m L R) (c d : Fin n) :
    Independent (leftRel F c d) :=
  independent_coincides _ _ (F.left_inj c) (F.left_inj d)

theorem rightIndependent {n m L R} (F : MatchingFamily n m L R) (c d : Fin n) :
    Independent (rightRel F c d) :=
  independent_coincides _ _ (F.right_inj c) (F.right_inj d)

private theorem coincides_true [DecidableEq α] {m n} (x : Fin m → α) (y : Fin n → α)
    (i : Fin m) (j : Fin n) : coincides x y i j = true ↔ x i = y j := decide_eq_true_iff

theorem no_rainbow_iff_covered {m L R} (F : MatchingFamily 3 m L R) :
    ¬ F.HasRainbowMatching ↔ Covered (leftRel F 0 1) (leftRel F 0 2) (leftRel F 1 2)
      (rightRel F 0 1) (rightRel F 0 2) (rightRel F 1 2) := by
  classical
  constructor
  · intro h i j k
    apply Classical.byContradiction
    intro hfree
    simp only [leftRel, rightRel, coincides_true, left, right, Bool.or_eq_true, not_or] at hfree
    obtain ⟨⟨⟨⟨⟨hl₁,hl₂⟩,hl₃⟩,hr₁⟩,hr₂⟩,hr₃⟩ := hfree
    apply h
    refine ⟨fun c => [i,j,k][c.val]'(by exact c.isLt), ?_⟩
    intro c d hne
    revert hne
    match c, d with
    | 0, 0 | 1, 1 | 2, 2 => simp
    | 0, 1 => exact fun _ => ⟨hl₁,hr₁⟩
    | 0, 2 => exact fun _ => ⟨hl₂,hr₂⟩
    | 1, 2 => exact fun _ => ⟨hl₃,hr₃⟩
    | 1, 0 => exact fun _ => ⟨Ne.symm hl₁,Ne.symm hr₁⟩
    | 2, 0 => exact fun _ => ⟨Ne.symm hl₂,Ne.symm hr₂⟩
    | 2, 1 => exact fun _ => ⟨Ne.symm hl₃,Ne.symm hr₃⟩
  · intro h ⟨pick,hpick⟩
    have blocked := h (pick 0) (pick 1) (pick 2)
    have h01 := hpick 0 1 (by decide)
    have h02 := hpick 0 2 (by decide)
    have h12 := hpick 1 2 (by decide)
    simp only [leftRel, rightRel, coincides_true, left, right, Bool.or_eq_true] at blocked
    rcases blocked with (((((h|h)|h)|h)|h)|h)
    · exact h01.1 h
    · exact h02.1 h
    · exact h12.1 h
    · exact h01.2 h
    · exact h02.2 h
    · exact h12.2 h

end AharoniBerger.Incidence

namespace AharoniBerger.Solution
open Incidence

theorem ab_n2 : Target_AB_n2 := by
  intro L R F
  let a := leftRel F 0 1
  let b := rightRel F 0 1
  have hleft : Independent a := leftIndependent F 0 1
  have hright : Independent b := rightIndependent F 0 1
  obtain ⟨j,hL,hR⟩ := escape_two (a 0) (b 0) (hleft.1 0) (hright.1 0)
  have h₁ := of_decide_eq_false hL
  have h₂ := of_decide_eq_false hR
  refine ⟨fun c => if c = 0 then 0 else j, ?_⟩
  intro c d hne
  revert hne
  match c, d with
  | 0, 0 | 1, 1 => simp
  | 0, 1 => simpa [left, right] using And.intro h₁ h₂
  | 1, 0 => simpa [left, right] using And.intro (Ne.symm h₁) (Ne.symm h₂)

theorem ab_n3 : Target_AB_n3 := by
  intro L R F
  apply Classical.byContradiction
  intro hh
  have h := (no_rainbow_iff_covered F).mp hh
  let x := fun (s : Fin 3) => left F 0 s.castSucc
  let y := fun (s : Fin 3) => left F 1 s.castSucc
  let z := left F 2
  let u := fun (s : Fin 3) => right F 0 s.castSucc
  let v := fun (s : Fin 3) => right F 1 s.castSucc
  let w := right F 2
  have l₀ : ∀ i j, i ≠ j → x i ≠ x j := fun i j hij =>
    F.left_inj 0 _ _ (fun eq => hij (Fin.ext (congrArg (Fin.val (n := 4)) eq)))
  have l₁ : ∀ i j, i ≠ j → y i ≠ y j := fun i j hij =>
    F.left_inj 1 _ _ (fun eq => hij (Fin.ext (congrArg (Fin.val (n := 4)) eq)))
  have r₀ : ∀ i j, i ≠ j → u i ≠ u j := fun i j hij =>
    F.right_inj 0 _ _ (fun eq => hij (Fin.ext (congrArg (Fin.val (n := 4)) eq)))
  have r₁ : ∀ i j, i ≠ j → v i ≠ v j := fun i j hij =>
    F.right_inj 1 _ _ (fun eq => hij (Fin.ext (congrArg (Fin.val (n := 4)) eq)))
  apply uncover_three_three_four (coincides x y) (coincides x z) (coincides y z)
    (coincides u v) (coincides u w) (coincides v w)
    (independent_coincides _ _ l₀ l₁) (independent_coincides _ _ l₀ (F.left_inj 2))
    (independent_coincides _ _ l₁ (F.left_inj 2))
    (independent_coincides _ _ r₀ r₁) (independent_coincides _ _ r₀ (F.right_inj 2))
    (independent_coincides _ _ r₁ (F.right_inj 2))
    (consistent_coincides _ _ _) (consistent_coincides _ _ _)
  exact fun i j k => h i.castSucc j.castSucc k

end AharoniBerger.Solution
