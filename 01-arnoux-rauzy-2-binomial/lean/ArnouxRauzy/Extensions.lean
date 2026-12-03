import ArnouxRauzy.Reversal
import ArnouxRauzy.Balance

/-! Two-sided extensions of a common factor and separation with two active letters. -/

namespace ArnouxRauzy

variable {d : Nat}

theorem morph_injective (a : Fin d) : Function.Injective (arMorph a) := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v eq
    have h := congrArg (wordBinom · [a]) eq
    simpa only [single_morph_center, List.length_nil, eq_comm, List.length_eq_zero_iff] using h
  | append_singleton u b ih =>
    intro v eq
    have last := congrArg List.getLast? eq
    simp only [last_morph, List.getLast?_append, List.getLast?_singleton, Option.some_or] at last
    obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.mp last.symm
    simp only [arMorph_append] at eq
    rw [ih (List.append_cancel_right eq)]

private theorem morph_length_bound (a : Fin d) (w : List (Fin d)) :
    (arMorph a w).length ≤ 2 * w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    by_cases e : b = a <;> simp [e, Nat.mul_add] <;> omega

theorem morph_neighbor (a b c : Fin d) {w : List (Fin d)} (hu : [b, c] <:+: arMorph a w) :
    b = a ∨ c = a := by
  by_contra! h
  obtain ⟨x, _, he⟩ := parse_factor a hu
  have cen := (decoded_counts he).1
  have len := congrArg List.length he
  simp [leftPad, rightPad, h.1, h.2, wordBinom] at cen len
  have := morph_length_bound a x
  omega

private theorem decode_extensions {a i j : Fin d} {w t z : List (Fin d)}
    (hz : t = arMorph a z ++ [a]) (hi : i :: t ++ [j] <:+: arMorph a w) : i :: z ++ [j] <:+: w := by
  obtain ⟨x, hx, he⟩ := parse_factor a hi
  have blocks : leftPad a (i :: t ++ [j]) ++ (i :: t ++ [j]) =
      arMorph a (i :: z ++ [j]) ++ rightPad a (i :: t ++ [j]) := by
    by_cases h : i = a <;> by_cases k : j = a <;>
      simp [leftPad, rightPad, hz, h, k, arMorph_append, List.append_assoc, List.getLast?_cons]
  exact (morph_injective a (List.append_cancel_right (blocks.symm.trans he))) ▸ hx

/-- With different left extensions and different right extensions, at least one
    letter crosses between the two ends. The common interior is a palindrome. -/
theorem extension_crossing (ds : List (Fin d)) (seed : Fin d) {i k j l : Fin d}
    {t : List (Fin d)} (left : i ≠ k) (right : j ≠ l)
    (u : i :: t ++ [j] <:+: arCompose ds [seed]) (v : k :: t ++ [l] <:+: arCompose ds [seed]) :
    (i = l ∨ k = j) ∧ t.reverse = t := by
  induction ds generalizing t with
  | nil =>
    have h := u.length_le
    simp [arCompose] at h
  | cons a ds ih =>
    let w := arCompose ds [seed]
    change i :: t ++ [j] <:+: arMorph a w at u
    change k :: t ++ [l] <:+: arMorph a w at v
    cases t with
    | nil =>
      have q := morph_neighbor a i j u
      have r := morph_neighbor a k l v
      exact ⟨by grind, rfl⟩
    | cons s p =>
      have si : [i, s] <:+: arMorph a w := (List.infix_append_left (l₁ := [i, s])
        (l₂ := p ++ [j])).trans u
      have sk : [k, s] <:+: arMorph a w := (List.infix_append_left (l₁ := [k, s])
        (l₂ := p ++ [l])).trans v
      have sa : s = a := by
        have q := morph_neighbor a i s si
        have r := morph_neighbor a k s sk
        grind
      obtain ⟨pre, z, ez⟩ : ∃ pre z, s :: p = pre ++ [z] := by
        rcases List.eq_nil_or_concat (s :: p) with e | ⟨pre, z, eq⟩
        · cases e
        · exact ⟨pre, z, by simpa using eq⟩
      have zl {b c : Fin d} (hh : b :: (s :: p) ++ [c] <:+: arMorph a w) :
          [z, c] <:+: arMorph a w := by
        exact (show [z, c] <:+: b :: (s :: p) ++ [c] from
          ⟨b :: pre, [], by simp [ez, List.append_assoc]⟩).trans hh
      have za : z = a := by
        have q := morph_neighbor a z j (zl u)
        have r := morph_neighbor a z l (zl v)
        grind
      have mid : s :: p <:+: arMorph a w := (List.infix_append [i] (s :: p) [j]).trans u
      obtain ⟨x, _, he⟩ := parse_factor a mid
      have ep : s :: p = arMorph a x ++ [a] := by
        have lp : leftPad a (s :: p) = [] := by simp [leftPad, sa]
        have rp : rightPad a (s :: p) = [a] := by simp [rightPad, ez, za]
        simpa only [lp, rp, List.nil_append] using he
      obtain ⟨cross, pal⟩ := ih (decode_extensions ep u) (decode_extensions ep v)
      refine ⟨cross, ?_⟩
      rw [ep, List.reverse_append]
      simpa [pal] using (morph_reverse a x).symm

/-- Collapsing the two named letters preserves every aligned position of all other letters. -/
def mask (a b x : Fin d) : Option (Fin d) := if x = a ∨ x = b then none else some x

private theorem mask_mismatch {a b x y : Fin d} (h : mask a b x = mask a b y) (xy : x ≠ y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold mask at h
  grind

theorem first_difference {u v : List (Fin d)} (len : u.length = v.length) :
    u = v ∨ ∃ t i p j q, i ≠ j ∧ u = t ++ i :: p ∧ v = t ++ j :: q := by
  induction u generalizing v with
  | nil => left; simpa using len.symm
  | cons i u ih =>
    cases v with
    | nil => simp at len
    | cons j v =>
      by_cases ij : i = j
      · subst j
        rcases ih (by simpa using len) with eq | ⟨t, x, p, y, q, he, eu, ev⟩
        · simp [eq]
        · exact Or.inr ⟨i :: t, x, p, y, q, he, by simp [eu], by simp [ev]⟩
      · exact Or.inr ⟨[], i, u, j, v, ij, rfl, rfl⟩

theorem masked_balance (ds : List (Fin d)) (seed a b z : Fin d) {u v : List (Fin d)}
    (hu : u <:+: arCompose ds [seed]) (hv : v <:+: arCompose ds [seed])
    (hm : u.map (mask a b) = v.map (mask a b)) : wordBinom u [z] ≤ wordBinom v [z] + 1 := by
  induction n : u.length using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    cases u with
    | nil => simp [wordBinom]
    | cons i u =>
      cases v with
      | nil => simp at hm
      | cons j v =>
        obtain ⟨m, tail⟩ := List.cons.inj hm
        have us := (List.suffix_cons i u).isInfix.trans hu
        have vs := (List.suffix_cons j v).isInfix.trans hv
        by_cases e : i = j
        · have bound := ih u.length (by simp only [List.length_cons] at n; omega) us vs tail rfl
          simp only [wordBinom, e]
          omega
        have orient := mask_mismatch m e
        have len : u.length = v.length := by simpa using congrArg List.length tail
        rcases first_difference len with same | ⟨t, k, p, l, q, kl, eu, ev⟩
        · subst v
          simp only [wordBinom]
          split <;> split <;> omega
        · subst u v
          have rest : mask a b k = mask a b l ∧ p.map (mask a b) = q.map (mask a b) := by
            simpa using tail
          have second := mask_mismatch rest.1 kl
          have pu : i :: t ++ [k] <:+: arCompose ds [seed] :=
            (show i :: t ++ [k] <:+: i :: (t ++ k :: p) from ⟨[], p, by simp⟩).trans hu
          have pv : j :: t ++ [l] <:+: arCompose ds [seed] :=
            (show j :: t ++ [l] <:+: j :: (t ++ l :: q) from ⟨[], q, by simp⟩).trans hv
          have cross := (extension_crossing ds seed e kl pu pv).1
          have swap : i = l ∧ j = k := by grind
          have sub {i k : Fin d} {p : List (Fin d)} :
              p <:+: i :: (t ++ k :: p) := ⟨i :: t ++ [k], [], by simp⟩
          have decrease : p.length < (i :: t ++ k :: p).length := by simp; omega
          have bound := ih p.length (n ▸ decrease) (sub.trans hu) (sub.trans hv) rest.2 rfl
          simp only [single_append, wordBinom, swap.1, swap.2]
          omega

theorem two_active_separation (ds : List (Fin d)) (seed a b : Fin d) {u v : List (Fin d)}
    (hu : u <:+: arCompose ds [seed]) (hv : v <:+: arCompose ds [seed])
    (hm : u.map (mask a b) = v.map (mask a b)) (h : BinomEquiv 2 u v) : u = v := by
  induction u generalizing v with
  | nil => have eq := length_of_two h; simpa using eq.symm
  | cons i u ih =>
    cases v with
    | nil => simp at hm
    | cons j v =>
      have tail := (List.cons.inj hm).2
      have us := (List.suffix_cons i u).isInfix.trans hu
      have vs := (List.suffix_cons j v).isInfix.trans hv
      by_cases e : i = j
      · subst j
        have sub := (two_cancel [i] [] u v).mp (by simpa using h)
        rw [ih us vs tail sub]
      · obtain ⟨k, _, gap⟩ := first_mismatch e h
        have mask_eq : (v.take k).map (mask a b) = (u.take k).map (mask a b) := by
          simpa only [List.map_take] using congrArg (List.take k) tail.symm
        have le := masked_balance ds seed a b i ((List.take_prefix k v).isInfix.trans vs)
          ((List.take_prefix k u).isInfix.trans us) mask_eq
        omega

theorem two_active_ar {Δ : Nat → Fin d} {u v : List (Fin d)} (a b : Fin d)
    (hu : IsARFactor Δ u) (hv : IsARFactor Δ v) (hm : u.map (mask a b) = v.map (mask a b))
    (h : BinomEquiv 2 u v) : u = v := by
  obtain ⟨m, hm', hn⟩ := common_prefix_level hu hv
  exact two_active_separation _ _ a b hm' hn hm h

private theorem zero_position {x : Fin d} {w : List (Fin d)} (h : wordBinom w [x] = 0) (i : Nat) :
    positionSum x i w = 0 := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih =>
    by_cases e : c = x
    · simp [wordBinom, e] at h
    · simp only [wordBinom, e, ↓reduceIte, Nat.zero_add] at h
      simp [positionSum, e, ih h]

private theorem position_cons (x c : Fin d) (w : List (Fin d)) :
    positionSum x 0 (c :: w) = positionSum x 0 w + wordBinom w [x] := by
  simp [positionSum, positionSum_formula, Nat.add_comm]

private theorem singleton_head {x i j : Fin d} {p q : List (Fin d)}
    (ct : wordBinom (i :: p) [x] = wordBinom (j :: q) [x])
    (small : wordBinom (i :: p) [x] ≤ 1) (pos : positionSum x 0 (i :: p) = positionSum x 0 (j :: q))
    (e : i = x) : j = x := by
  subst i
  have zp : wordBinom p [x] = 0 := by simp [wordBinom] at small; omega
  rw [position_cons, position_cons, zero_position zp, zp] at pos
  by_contra neq
  simp [wordBinom, neq, zp] at ct
  omega

private theorem singleton_mask {a b : Fin d} {u v : List (Fin d)} (len : u.length = v.length)
    (inv : ∀ c, c ≠ a → c ≠ b → wordBinom u [c] = wordBinom v [c] ∧ wordBinom u [c] ≤ 1 ∧
      positionSum c 0 u = positionSum c 0 v) : u.map (mask a b) = v.map (mask a b) := by
  induction u generalizing v with
  | nil =>
    have e : v = [] := by simpa using len.symm
    simp [e]
  | cons i p ih =>
    cases v with
    | nil => simp at len
    | cons j q =>
      have heads (c : Fin d) (ca : c ≠ a) (cb : c ≠ b) : i = c ↔ j = c := by
        obtain ⟨ct, small, pos⟩ := inv c ca cb
        exact ⟨singleton_head ct small pos, singleton_head ct.symm (ct ▸ small) pos.symm⟩
      have same : mask a b i = mask a b j := by
        by_cases ia : i = a ∨ i = b <;> by_cases ja : j = a ∨ j = b
        · simp [mask, ia, ja]
        · have := (heads j (fun e ↦ ja (.inl e)) (fun e ↦ ja (.inr e))).mpr rfl
          grind
        · have := (heads i (fun e ↦ ia (.inl e)) (fun e ↦ ia (.inr e))).mp rfl
          grind
        · have := (heads i (fun e ↦ ia (.inl e)) (fun e ↦ ia (.inr e))).mp rfl
          simp [this]
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨same, ih (by simpa using len) ?_⟩
      intro c ca cb
      obtain ⟨ct, small, pos⟩ := inv c ca cb
      have hh := heads c ca cb
      simp only [wordBinom, hh, Nat.add_left_cancel_iff] at ct
      rw [position_cons, position_cons, ct] at pos
      simp only [wordBinom] at small
      exact ⟨ct, by omega, by omega⟩

/-- Arbitrary alphabet, arbitrary directive, arbitrary length. Only two letters may
    occur more than once. Pair counts locate every remaining letter exactly. -/
theorem two_repeated_ar {Δ : Nat → Fin d} {u v : List (Fin d)} (a b : Fin d)
    (hu : IsARFactor Δ u) (hv : IsARFactor Δ v)
    (small : ∀ c, c ≠ a → c ≠ b → wordBinom u [c] ≤ 1) (h : BinomEquiv 2 u v) : u = v := by
  apply two_active_ar a b hu hv _ h
  exact singleton_mask (length_of_two h) fun c ca cb ↦
    ⟨(two_iff.mp h).1 c, small c ca cb, positions_of_two h c⟩

end ArnouxRauzy
