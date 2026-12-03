import ArnouxRauzy.Runs
import ArnouxRauzy.Combinatorial
import ArnouxRauzy.Bounded

-- Use the header convention of this project for its exported proof module.
set_option linter.style.header false

/-! An exact finite obstruction for the S-adic conjecture. -/

namespace ArnouxRauzy

variable {d : Nat}

def prependDirective (ds : List (Fin d)) (Δ : Nat → Fin d) : Nat → Fin d :=
  match ds with
  | [] => Δ
  | c :: rest => fun n ↦ match n with
    | 0 => c
    | i + 1 => prependDirective rest Δ i

theorem valid_prepend (ds : List (Fin d)) {Δ : Nat → Fin d} (h : ValidDirective Δ) :
    ValidDirective (prependDirective ds Δ) := by
  induction ds with
  | nil => exact h
  | cons a ds ih =>
    intro c N
    obtain ⟨j, hj, hc⟩ := ih c N
    exact ⟨j + 1, by omega, hc⟩

theorem prefix_prepend (ds : List (Fin d)) (Δ : Nat → Fin d) :
    arPrefix (prependDirective ds Δ) ds.length = arCompose ds [Δ 0] := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simpa [arPrefix, prependDirective, List.range_succ_eq_map, arCompose, Function.comp_def]
      using congrArg (arMorph a) ih

/-- The cycle after the given finite prefix supplies all letters infinitely often. -/
theorem realize_compose (hd : 0 < d) (ds : List (Fin d)) (seed : Fin d) :
    ∃ Δ, ValidDirective Δ ∧ arPrefix Δ ds.length = arCompose ds [seed] := by
  let cycle := fun n : Nat ↦ (⟨n % d, Nat.mod_lt _ hd⟩ : Fin d)
  have valid : ValidDirective cycle := by
    intro c N
    have hn : N ≤ d * N := by
      simpa using (Nat.mul_le_mul_right N (show 1 ≤ d from hd))
    exact ⟨d * N + c.val, by omega, Fin.ext (by simp [cycle, Nat.add_mod, Nat.mod_eq_of_lt c.isLt])⟩
  let tailD := prependDirective [seed] cycle
  exact ⟨prependDirective ds tailD, valid_prepend ds (valid_prepend [seed] valid),
    prefix_prepend ds tailD⟩

theorem lrr_iff_finite : LRRConjecture ↔ ∀ d, 2 ≤ d → ∀ (ds : List (Fin d)) (c : Fin d) u v,
    u <:+: arCompose ds [c] → v <:+: arCompose ds [c] → BinomEquiv 2 u v → u = v := by
  constructor
  · intro lrr d hd ds c u v hu hv h
    obtain ⟨Δ, valid, eq⟩ := realize_compose (by omega) ds c
    exact lrr d hd Δ valid u v ⟨ds.length, eq ▸ hu⟩ ⟨ds.length, eq ▸ hv⟩ h
  · intro finite d hd Δ _ u v hu hv h
    obtain ⟨m, hm, hn⟩ := common_prefix_level hu hv
    exact finite d hd _ _ u v hm hn h

private theorem pad_fixed (a : Fin d) (u : List (Fin d)) :
    arMorph a (leftPad a u) = leftPad a u ∧ arMorph a (rightPad a u) = rightPad a u := by
  rcases leftPad_cases a u with l | l <;> rcases rightPad_cases a u with r | r <;> simp [l, r]

private theorem pads_commute (a : Fin d) (u v : List (Fin d)) :
    leftPad a u ++ leftPad a v = leftPad a v ++ leftPad a u := by
  rcases leftPad_cases a u with l | l <;> rcases leftPad_cases a v with r | r <;> simp [l, r]

private theorem padded_image (a : Fin d) (u v x : List (Fin d))
    (ex : leftPad a u ++ u = arMorph a x ++ rightPad a u) :
    arMorph a (leftPad a v ++ x ++ rightPad a u) = (leftPad a v ++ leftPad a u) ++ u := by
  simp only [arMorph_append, (pad_fixed a v).1, (pad_fixed a u).2, List.append_assoc, ← ex]

/-- An exact equivalence, valid also when the two boundary choices disagree. -/
theorem ancestral_iff (a : Fin d) {u v x y : List (Fin d)}
    (ex : leftPad a u ++ u = arMorph a x ++ rightPad a u)
    (ey : leftPad a v ++ v = arMorph a y ++ rightPad a v) :
    BinomEquiv 2 (leftPad a v ++ x ++ rightPad a u) (leftPad a u ++ y ++ rightPad a v) ↔
      BinomEquiv 2 u v := by
  rw [← two_morph_iff a, padded_image a u v x ex, padded_image a v u y ey, pads_commute a u v]
  simpa only [List.append_nil] using two_cancel (leftPad a v ++ leftPad a u) [] u v

private theorem ancestral_ne (a : Fin d) {u v x y : List (Fin d)}
    (ex : leftPad a u ++ u = arMorph a x ++ rightPad a u)
    (ey : leftPad a v ++ v = arMorph a y ++ rightPad a v) (ne : u ≠ v) :
    leftPad a v ++ x ++ rightPad a u ≠ leftPad a u ++ y ++ rightPad a v := by
  intro eq
  have h := congrArg (arMorph a) eq
  rw [padded_image a u v x ex, padded_image a v u y ey, pads_commute a u v] at h
  exact ne (List.append_cancel_left h)

/-- The mixed pair counts of the ancestors have exact, signed boundary corrections,
    displayed as equalities of naturals to avoid subtraction. -/
theorem ancestral_equations (a : Fin d) {u v x y : List (Fin d)}
    (ex : leftPad a u ++ u = arMorph a x ++ rightPad a u)
    (ey : leftPad a v ++ v = arMorph a y ++ rightPad a v) (h : BinomEquiv 2 u v) :
    (leftPad a v).length + x.length + (rightPad a u).length =
      (leftPad a u).length + y.length + (rightPad a v).length ∧
    (∀ b, b ≠ a → wordBinom x [b] = wordBinom y [b] ∧
      wordBinom x [a, b] + (leftPad a v).length * wordBinom x [b] =
        wordBinom y [a, b] + (leftPad a u).length * wordBinom y [b] ∧
      wordBinom x [b, a] + wordBinom x [b] * (rightPad a u).length =
        wordBinom y [b, a] + wordBinom y [b] * (rightPad a v).length) ∧
    ∀ b c, b ≠ a → c ≠ a → wordBinom x [b, c] = wordBinom y [b, c] := by
  have eq := (ancestral_iff a ex ey).mpr h
  refine ⟨by simpa only [List.length_append] using length_of_two eq, ?_, ?_⟩
  · intro b hb
    have s := (two_iff.mp eq).1 b
    have p := (two_iff.mp eq).2 a b
    have q := (two_iff.mp eq).2 b a
    rcases leftPad_cases a u with l | l <;> rcases leftPad_cases a v with m | m <;>
      rcases rightPad_cases a u with r | r <;> rcases rightPad_cases a v with t | t <;>
      simpa [l, m, r, t, pair_append, single_append, wordBinom, Ne.symm hb, Nat.add_comm]
        using And.intro s (And.intro p q)
  · intro b c hb hc
    have p := (two_iff.mp eq).2 b c
    rcases leftPad_cases a u with l | l <;> rcases leftPad_cases a v with m | m <;>
      rcases rightPad_cases a u with r | r <;> rcases rightPad_cases a v with t | t <;>
      simpa [l, m, r, t, pair_append, single_append, wordBinom, Ne.symm hb, Ne.symm hc] using p

def Clash (w u v : List (Fin d)) : Prop := u <:+: w ∧ v <:+: w ∧ BinomEquiv 2 u v ∧ u ≠ v

/-- Minimality compares all alphabets and all finite directive prefixes. -/
def Shortest (n : Nat) : Prop :=
  ∀ D, 2 ≤ D → ∀ (ds : List (Fin D)) (c : Fin D) p q, Clash (arCompose ds [c]) p q → n ≤ p.length

private theorem minimal_ends {w u v : List (Fin d)} (cl : Clash w u v)
    (short : ∀ p q, Clash w p q → u.length ≤ p.length) :
    u.head? ≠ v.head? ∧ u.getLast? ≠ v.getLast? := by
  obtain ⟨hu, hv, h, ne⟩ := cl
  have len := length_of_two h
  have un : u ≠ [] := by
    intro e
    have ev : v = [] := List.length_eq_zero_iff.mp (by simpa [e] using len.symm)
    exact ne (e.trans ev.symm)
  constructor
  · obtain ⟨i, p, rfl⟩ := List.exists_cons_of_ne_nil un
    intro he
    obtain ⟨q, eq⟩ := List.head?_eq_some_iff.mp he.symm
    subst v
    have sub := (two_cancel [i] [] p q).mp (by simpa using h)
    have bad := short p q ⟨(List.suffix_cons i p).isInfix.trans hu,
      (List.suffix_cons i q).isInfix.trans hv, sub, fun e ↦ ne (by rw [e])⟩
    simp at bad
  · rcases List.eq_nil_or_concat u with empty | ⟨p, i, eq⟩
    · exact (un empty).elim
    have ep : u = p ++ [i] := by simpa using eq
    clear eq
    subst u
    intro he
    have ev : v.getLast? = some i := by simpa using he.symm
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp ev
    have sub := (two_cancel [] [i] p q).mp (by simpa using h)
    have bad := short p q ⟨List.infix_append_left.trans hu, List.infix_append_left.trans hv,
      sub, fun e ↦ ne (by rw [e])⟩
    simp at bad

/-- Everything in this obstruction is required simultaneously. Ancestors x and y
    occur in the same shorter-level word. At least one indicated padding fails there. -/
structure ReducedObstruction (tail : List (Fin d)) (a seed : Fin d)
    (u v x y : List (Fin d)) : Prop where
  clash : Clash (arCompose (a :: tail) [seed]) u v
  shortest : Shortest u.length
  heads : u.head? ≠ v.head?
  ends : u.getLast? ≠ v.getLast?
  active : ∀ b c, u.map (mask b c) ≠ v.map (mask b c)
  repeated : ∀ b c, ∃ z, z ≠ b ∧ z ≠ c ∧ 2 ≤ wordBinom u [z]
  leftAncestor : x <:+: arCompose tail [seed]
  rightAncestor : y <:+: arCompose tail [seed]
  leftParse : leftPad a u ++ u = arMorph a x ++ rightPad a u
  rightParse : leftPad a v ++ v = arMorph a y ++ rightPad a v
  asymmetric : leftPad a u ≠ leftPad a v ∨ rightPad a u ≠ rightPad a v
  shorter : (leftPad a v ++ x ++ rightPad a u).length + 2 ≤ u.length
  paddedEquiv : BinomEquiv 2 (leftPad a v ++ x ++ rightPad a u) (leftPad a u ++ y ++ rightPad a v)
  paddedNe : leftPad a v ++ x ++ rightPad a u ≠ leftPad a u ++ y ++ rightPad a v
  missing : ¬ ((leftPad a v ++ x ++ rightPad a u) <:+: arCompose tail [seed] ∧
    (leftPad a u ++ y ++ rightPad a v) <:+: arCompose tail [seed])

theorem lrr_reduced_iff : ¬ LRRConjecture ↔ ∃ d, 3 ≤ d ∧ ∃ (tail : List (Fin d)), ∃ a seed u v x y,
    ReducedObstruction tail a seed u v x y := by
  classical
  constructor
  · intro fail
    let P := fun n ↦ ∃ d, 2 ≤ d ∧ ∃ (ds : List (Fin d)) (c : Fin d) (u v : List (Fin d)),
      u.length = n ∧ Clash (arCompose ds [c]) u v
    have witness : ∃ n, P n := by
      by_contra none
      apply fail
      refine lrr_iff_finite.mpr fun d hd ds c u v hu hv h ↦ ?_
      by_contra neq
      exact none ⟨u.length, d, hd, ds, c, u, v, rfl, hu, hv, h, neq⟩
    obtain ⟨d, hd, ds, c, u, v, nu, cl⟩ := Nat.find_spec witness
    have short : Shortest u.length := by
      intro D hD ss z p q bad
      rw [nu]
      exact Nat.find_min' witness ⟨D, hD, ss, z, p, q, rfl, bad⟩
    obtain ⟨Δ, _, eq⟩ := realize_compose (by omega) ds c
    have hu : IsARFactor Δ u := ⟨ds.length, eq ▸ cl.1⟩
    have hv : IsARFactor Δ v := ⟨ds.length, eq ▸ cl.2.1⟩
    have h := cl.2.2.1
    have ne := cl.2.2.2
    have three : 3 ≤ d := by
      by_contra! low
      obtain rfl : d = 2 := by omega
      exact ne (lrr_binary Δ u v hu hv h)
    have act (b c : Fin d) : u.map (mask b c) ≠ v.map (mask b c) :=
      fun e ↦ ne (two_active_ar b c hu hv e h)
    have rep (b c : Fin d) : ∃ z, z ≠ b ∧ z ≠ c ∧ 2 ≤ wordBinom u [z] := by
      by_contra! all
      exact ne (two_repeated_ar b c hu hv (fun z hb hc ↦ by have := all z hb hc; omega) h)
    have few (a : Fin d) : 4 ≤ otherCount a u := by
      by_contra! low
      exact ne (small_other_separation hu hv (by omega : otherCount a u ≤ 3) h)
    cases ds with
    | nil =>
      have low := cl.1.length_le
      change u.length ≤ 1 at low
      have high := few c
      unfold otherCount at high
      omega
    | cons a tail =>
      obtain ⟨head, last⟩ := minimal_ends cl (short d hd (a :: tail) c)
      obtain ⟨x, hx, ex⟩ := parse_factor a cl.1
      obtain ⟨y, hy, ey⟩ := parse_factor a cl.2.1
      have padded := (ancestral_iff a ex ey).mpr h
      have diff := ancestral_ne a ex ey ne
      have smaller : (leftPad a v ++ x ++ rightPad a u).length + 2 ≤ u.length := by
        have e := (decoded_counts ex).1
        have lbound (w : List (Fin d)) : (leftPad a w).length ≤ 1 := by
          rcases leftPad_cases a w with l | l <;> simp [l]
        have lu := lbound u
        have lv := lbound v
        have count := few a
        simp only [List.length_append]
        unfold otherCount at count
        omega
      have cuts : leftPad a u ≠ leftPad a v ∨ rightPad a u ≠ rightPad a v := by
        by_contra! same
        have s : BinomEquiv 2 x y := (two_cancel (leftPad a v) (rightPad a u) x y).mp
          (by simpa only [same.1, ← same.2] using padded)
        have xy : x ≠ y := by intro e; exact diff (by rw [same.1, same.2, e])
        have bound := short d hd tail c x y ⟨hx, hy, s, xy⟩
        simp only [List.length_append] at smaller
        omega
      exact ⟨d, three, tail, a, c, u, v, x, y, cl, short, head, last, act, rep, hx, hy,
        ex, ey, cuts, smaller,
        padded, diff, fun ⟨px, py⟩ ↦ by
          have bound := short d hd tail c _ _ ⟨px, py, padded, diff⟩
          omega⟩
  · rintro ⟨d, hd, tail, a, c, u, v, x, y, h⟩ lrr
    exact h.clash.2.2.2 (lrr_iff_finite.mp lrr d (by omega) (a :: tail) c u v
      h.clash.1 h.clash.2.1 h.clash.2.2.1)

/-- Even changing the directive cannot place both padded ancestors in one AR language. -/
theorem reduced_ancestors_incompatible {tail : List (Fin d)} {a seed : Fin d}
    {u v x y : List (Fin d)} (hd : 2 ≤ d) (r : ReducedObstruction tail a seed u v x y)
    (Γ : Nat → Fin d) :
    ¬ (IsARFactor Γ (leftPad a v ++ x ++ rightPad a u) ∧
      IsARFactor Γ (leftPad a u ++ y ++ rightPad a v)) := by
  rintro ⟨hu, hv⟩
  obtain ⟨m, hm, hn⟩ := common_prefix_level hu hv
  have bound := r.shortest d hd ((List.range m).map Γ) (Γ m) _ _
    ⟨hm, hn, r.paddedEquiv, r.paddedNe⟩
  have := r.shorter
  omega

/-- Whole images of tail factors occur in the original S-adic language. -/
theorem lift_tail_factor {Δ : Nat → Fin d} (k : Nat) {x : List (Fin d)}
    (hx : IsARFactor (fun i ↦ Δ (k + i)) x) :
    IsARFactor Δ (arCompose ((List.range k).map Δ) x) := by
  obtain ⟨j, p, s, eq⟩ := hx
  refine ⟨k + j, ?_⟩
  rw [arPrefix_split, ← eq]
  exact ⟨arCompose ((List.range k).map Δ) p, arCompose ((List.range k).map Δ) s,
    by simp only [compose_append_word]⟩

theorem arFactor_extend_right {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    {x : List (Fin d)} (hx : IsARFactor Δ x) : ∃ b, IsARFactor Δ (x ++ [b]) := by
  obtain ⟨i, p, s, he⟩ := hx
  obtain ⟨j, t, nt, eq⟩ := arPrefix_strict_extension hd valid i
  obtain ⟨b, rest, er⟩ := List.exists_cons_of_ne_nil (show s ++ t ≠ [] by simp [nt])
  refine ⟨b, j, p, rest, ?_⟩
  rw [eq, ← he]
  simp only [List.append_assoc, List.singleton_append, er]

private theorem image_with_pad {Δ : Nat → Fin d} (hd : 2 ≤ d) (valid : ValidDirective Δ)
    (a : Fin d) {x r : List (Fin d)} (hx : IsARFactor Δ x) (pr : r = [] ∨ r = [a]) :
    IsARFactor (prependDirective [a] Δ) (arMorph a x ++ r) := by
  obtain ⟨b, hb⟩ := arFactor_extend_right hd valid hx
  have whole : IsARFactor (prependDirective [a] Δ) (arMorph a (x ++ [b])) := by
    have shift : (fun i ↦ prependDirective [a] Δ (1 + i)) = Δ := by
      funext i
      rw [Nat.add_comm]
      rfl
    exact lift_tail_factor (Δ := prependDirective [a] Δ) 1 (by rw [shift]; exact hb)
  obtain ⟨j, hj⟩ := whole
  refine ⟨j, ?_⟩
  rw [arMorph_append] at hj
  have pref : r <+: arMorph a [b] := by
    rcases pr with rfl | rfl
    · simp
    · by_cases e : b = a <;> simp [e]
  exact ((List.prefix_append_right_inj (arMorph a x)).mpr pref).isInfix.trans hj

/-- A test stated only in terms of admissible ancestors and four optional copies of a.
    The prefix conditions say that the requested left cuts can actually be taken. -/
theorem lrr_iff_padded_ancestors : LRRConjecture ↔
    ∀ D, 2 ≤ D → ∀ (ds : List (Fin D)) (a c : Fin D) (x y lX lY rX rY : List (Fin D)),
    x <:+: arCompose ds [c] → y <:+: arCompose ds [c] →
    (lX = [] ∨ lX = [a]) → (lY = [] ∨ lY = [a]) → (rX = [] ∨ rX = [a]) → (rY = [] ∨ rY = [a]) →
    lX <+: arMorph a x ++ rX → lY <+: arMorph a y ++ rY →
    BinomEquiv 2 (lY ++ x ++ rX) (lX ++ y ++ rY) → lY ++ x ++ rX = lX ++ y ++ rY := by
  constructor
  · intro lrr D hd ds a c x y lX lY rX rY hx hy plx ply prx pry gX gY equal
    obtain ⟨Δ, valid, prefixEq⟩ := realize_compose (by omega) ds c
    have X := image_with_pad hd valid a (x := x) ⟨ds.length, prefixEq ▸ hx⟩ prx
    have Y := image_with_pad hd valid a (x := y) ⟨ds.length, prefixEq ▸ hy⟩ pry
    obtain ⟨u, ex⟩ := gX
    obtain ⟨v, ey⟩ := gY
    rw [← ex] at X
    rw [← ey] at Y
    obtain ⟨m, hm⟩ := X
    obtain ⟨n, hn⟩ := Y
    have fixed (p : List (Fin D)) (ok : p = [] ∨ p = [a]) : arMorph a p = p := by
      rcases ok with rfl | rfl <;> simp
    have comm : lX ++ lY = lY ++ lX := by
      rcases plx with e | e <;> rcases ply with f | f <;> simp [e, f]
    have imageX : arMorph a (lY ++ x ++ rX) = (lY ++ lX) ++ u := by
      simp only [arMorph_append, fixed lY ply, fixed rX prx, List.append_assoc, ← ex]
    have imageY : arMorph a (lX ++ y ++ rY) = (lY ++ lX) ++ v := by
      rw [← comm]
      simp only [arMorph_append, fixed lX plx, fixed rY pry, List.append_assoc, ← ey]
    have e2 := (two_morph_iff a _ _).mpr equal
    rw [imageX, imageY] at e2
    have uv : BinomEquiv 2 u v := (two_cancel (lY ++ lX) [] u v).mp (by simpa using e2)
    have same := lrr D hd _ (valid_prepend [a] valid) u v
      ⟨m, List.infix_append_right.trans hm⟩ ⟨n, List.infix_append_right.trans hn⟩ uv
    apply morph_injective a
    rw [imageX, imageY, same]
  · intro test
    by_contra fail
    obtain ⟨D, hd, ds, a, c, u, v, x, y, obs⟩ := lrr_reduced_iff.mp fail
    exact obs.paddedNe (test D (by omega) ds a c x y _ _ _ _ obs.leftAncestor obs.rightAncestor
      (leftPad_cases a u) (leftPad_cases a v) (rightPad_cases a u) (rightPad_cases a v)
      ⟨u, obs.leftParse⟩ ⟨v, obs.rightParse⟩ obs.paddedEquiv)

/-- The two-repeated-letter family can be lifted through any number of morphisms.
    The restriction concerns the ancestors, so the images may repeat every letter. -/
theorem aligned_factor_separation {Δ : Nat → Fin d} (k : Nat) (a b : Fin d)
    {x y : List (Fin d)} (hx : IsARFactor (fun i ↦ Δ (k + i)) x)
    (hy : IsARFactor (fun i ↦ Δ (k + i)) y) (small : ∀ c, c ≠ a → c ≠ b → wordBinom x [c] ≤ 1)
    (h : BinomEquiv 2 (arCompose ((List.range k).map Δ) x) (arCompose ((List.range k).map Δ) y)) :
    x = y := two_repeated_ar a b hx hy small ((two_compose_iff _ _ _).mp h)

namespace BoundaryExample

def u : List (Fin 3) := [1, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 1]
def v : List (Fin 3) := [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 2]

/-- The local numeric signature and asymmetric endpoint tests hold for this pair.
    Its first word already violates the two-sided extension condition. -/
theorem local_collision : BinomEquiv 2 u v ∧ u ≠ v ∧ ∀ Δ : Nat → Fin 3, ¬ IsARFactor Δ u := by
  refine ⟨two_iff.mpr (by decide), by decide, ?_⟩
  rintro Δ ⟨k, hk⟩
  have h0 : ([0, 0, 0] : List (Fin 3)) <:+: u := by decide
  have h2 : ([2, 0, 2] : List (Fin 3)) <:+: u := by decide
  have cross := (extension_crossing ((List.range k).map Δ) (Δ k) (t := [0])
    (i := 0) (j := 0) (k := 2) (l := 2) (by decide) (by decide)
    (h0.trans hk) (h2.trans hk)).1
  exact (by decide : ¬ ((0 : Fin 3) = 2 ∨ (2 : Fin 3) = 0)) cross

end BoundaryExample

/-- The combinatorial witness cannot belong to any of the S-adic languages. -/
theorem combinatorial_witness_not_sadic (Δ : Nat → Fin 3) :
    ¬ (IsARFactor Δ AlternatingMarkers.u ∧ IsARFactor Δ AlternatingMarkers.v) := by
  rintro ⟨hu, hv⟩
  obtain ⟨_, _, h, ne⟩ := AlternatingMarkers.actual_collision
  exact ne (two_active_ar 0 1 hu hv (by decide) h)

end ArnouxRauzy
