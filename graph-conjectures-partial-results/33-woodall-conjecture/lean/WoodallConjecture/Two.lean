import WoodallConjecture.Targets
import Std

namespace WoodallConjecture

-- A forward-oriented edge forbids entering the shore. Reversal swaps its ends.
private def step (color x y : Bool) : Prop :=
  if color then ¬ (x = false ∧ y = true) else ¬ (y = false ∧ x = true)

private def closed {n m} (D : FinMultiDigraph n m) (c : Fin m → Bool) (t : Nat)
    (S : Fin n → Bool) : Prop :=
  ∀ a, if a.val < t then step (c a) (S (D.src a)) (S (D.dst a))
       else S (D.src a) = S (D.dst a)

private def balanced {n m} (D : FinMultiDigraph n m) (c : Fin m → Bool) (t : Nat) : Prop :=
  ∀ S, closed D c t S → ∀ a, S (D.src a) = S (D.dst a)

private theorem no_bridge {n m} (D : FinMultiDigraph n m) (h : D.MinDicutAtLeast 2)
    (S : Fin n → Bool) (e : Fin m) (he : S (D.src e) = true) (hf : S (D.dst e) = false)
    (onlyEdge : ∀ a, a ≠ e → S (D.src a) = S (D.dst a)) : False := by
  have cut : D.IsDicutSet S := by
    refine ⟨⟨e, he, hf⟩, ?_⟩
    intro a ha
    by_cases eq : a = e
    · simp_all
    · have := onlyEdge a eq
      simp_all
  have count := h S cut
  have pred : (fun a => S (D.src a) && !S (D.dst a)) = (fun a => a == e) := by
    funext a
    by_cases eq : a = e <;> simp_all
  rw [FinMultiDigraph.dicutSize, pred, ← List.count_eq_length_filter] at count
  have := List.nodup_iff_count.mp (List.nodup_finRange m) e
  omega

private def paint {m} (c : Fin m → Bool) (e : Fin m) (b : Bool) (a : Fin m) :=
  if a = e then b else c a

private instance (c x y) : Decidable (step c x y) := by unfold step; infer_instance

private theorem step_and : ∀ c x y X Y, step c x y → step c X Y → step c (x && X) (y && Y) := by decide
private theorem step_or : ∀ c x y X Y, step c x y → step c X Y → step c (x || X) (y || Y) := by decide
private theorem recover : ∀ c x y X Y, step c x y → step c X Y →
    (x && X) = (y && Y) → (x || X) = (y || Y) → x = y := by decide

private theorem obstruction {n m} {D : FinMultiDigraph n m} {c t} (good : balanced D c t)
    (e : Fin m) (idx : e.val = t) (b : Bool)
    (bad : ¬balanced D (paint c e b) (t+1)) :
    ∃ S, closed D (paint c e b) (t+1) S ∧ S (D.src e) = b ∧ S (D.dst e) = !b := by
  classical
  simp only [balanced, Classical.not_forall] at bad
  obtain ⟨S, cl, a, ha⟩ := bad
  have diff : S (D.src e) ≠ S (D.dst e) := by
    intro eq
    apply ha (good S ?_ a)
    intro f
    by_cases h : f = e
    · subst f
      simpa [idx] using eq
    · have hl : f.val ≠ t := fun hval => h (Fin.ext (hval.trans idx.symm))
      have lt : (f.val < t+1) = (f.val < t) := propext (by omega)
      simpa only [closed, lt, paint, ite_eq_right h] using cl f
  have st := cl e
  simp [idx, paint] at st
  exact ⟨S, cl, by cases b <;> cases hs : S (D.src e) <;> cases ht : S (D.dst e) <;>
    simp_all [step]⟩

private theorem extend {n m} (D : FinMultiDigraph n m) (h : D.MinDicutAtLeast 2)
    {c t} (good : balanced D c t) (ht : t < m) : ∃ c', balanced D c' (t+1) := by
  classical
  let e : Fin m := ⟨t, ht⟩
  by_cases forward : balanced D (paint c e true) (t+1)
  · exact ⟨_, forward⟩
  by_cases backward : balanced D (paint c e false) (t+1)
  · exact ⟨_, backward⟩
  obtain ⟨S, sclosed, ss, st⟩ := obstruction good e rfl true forward
  obtain ⟨T, tclosed, ts, tt⟩ := obstruction good e rfl false backward
  have combine (op : Bool → Bool → Bool)
      (preserve : ∀ b x y X Y, step b x y → step b X Y → step b (op x X) (op y Y))
      (symm : op true false = op false true) :
      closed D c t (fun v => op (S v) (T v)) := by
    intro f
    by_cases eq : f = e
    · subst f
      simpa [e, ss, st, ts, tt] using symm
    · have diff : f.val ≠ t := fun hf => eq (Fin.ext hf)
      have s := sclosed f
      have u := tclosed f
      by_cases lt : f.val < t
      · have lt' : f.val < t+1 := by omega
        simp [lt', paint, eq] at s u
        simpa only [ite_eq_left lt] using preserve _ _ _ _ _ s u
      · have lt' : ¬ f.val < t+1 := by omega
        simp [lt'] at s u
        simp [lt, s, u]
  have inter := good _ (combine (· && ·) step_and rfl)
  have union := good _ (combine (· || ·) step_or rfl)
  apply False.elim (no_bridge D h S e ss st ?_)
  intro f eq
  have s := sclosed f
  have u := tclosed f
  by_cases lt : f.val < t+1
  · simp [lt, paint, eq] at s u
    exact recover _ _ _ _ _ s u (inter f) (union f)
  · simpa [lt] using s

/-- A digraph without a one-arc dicut has two disjoint dijoins. -/
theorem woodall_two : Target_Woodall_k2 := by
  intro n m D h
  have build (t : Nat) (ht : t ≤ m) : ∃ c, balanced D c t := by
    induction t with
    | zero => exact ⟨fun _ => true, fun _ cl a => by simpa using cl a⟩
    | succ t ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      exact extend D h hc (by omega)
  obtain ⟨c, good⟩ := build m (Nat.le_refl m)
  have hits (b : Bool) (S) (cut : D.IsDicutSet S) :
      ∃ a, c a = b ∧ S (D.src a) = true ∧ S (D.dst a) = false := by
    classical
    apply Classical.byContradiction
    intro missed
    let T := fun v => if b then !(S v) else S v
    have cl : closed D c m T := by
      intro a
      have avoid : ¬(c a = b ∧ S (D.src a) = true ∧ S (D.dst a) = false) :=
        fun ha => missed ⟨a, ha⟩
      have enter := cut.2 a
      cases b <;> cases hc : c a <;> cases hs : S (D.src a) <;> cases ht : S (D.dst a) <;>
        simp_all [T, step, a.isLt]
    obtain ⟨a, hs, ht⟩ := cut.1
    have eq := good T cl a
    cases b <;> simp_all [T]
  let label := fun i : Fin 2 => decide (i.val = 0)
  refine ⟨fun i a => decide (c a = label i), ?_, ?_⟩
  · intro i S cut
    obtain ⟨a, ha, hs, ht⟩ := hits (label i) S cut
    exact ⟨a, by simp [ha], hs, ht⟩
  · intro i j a ne hi
    simp only [decide_eq_true_eq] at hi
    simp [hi, label]
    have diff : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    omega

end WoodallConjecture
