import AharoniBerger.Defs

namespace AharoniBerger.Solution

/-- The selected slots all avoid a fixed edge on both sides. -/
def SlotsAway (F : MatchingFamily n m L R) (c : Fin n) (e : Fin L × Fin R) (k : Nat) : Prop :=
  ∃ s : Fin k → Fin m, (∀ a b, a ≠ b → s a ≠ s b) ∧
    ∀ i, e.1 ≠ (F.edge c (s i)).1 ∧ e.2 ≠ (F.edge c (s i)).2

private def skip (p : Fin m) (h : k+1 ≤ m) (i : Fin k) : Fin m :=
  ⟨if i.val < p.val then i.val else i.val+1, by split <;> omega⟩

private theorem skip_ne (p : Fin m) (h : k+1 ≤ m) (i : Fin k) : skip p h i ≠ p := by
  intro eq
  have he := congrArg Fin.val eq
  simp only [skip] at he
  split at he <;> omega

private theorem skip_inj (p : Fin m) (h : k+1 ≤ m) (a b : Fin k) (hne : a ≠ b) :
    skip p h a ≠ skip p h b := by
  intro eq
  apply hne
  apply Fin.ext
  have he := congrArg Fin.val eq
  simp only [skip] at he
  split at he <;> split at he <;> omega

private theorem avoidOne {P : Fin m → Prop} (h : k+1 ≤ m)
    (unique : ∀ a b, ¬P a → ¬P b → a=b) :
    ∃ s : Fin k → Fin m, (∀ a b, a ≠ b → s a ≠ s b) ∧ ∀ a, P (s a) := by
  classical
  by_cases hb : ∃ p, ¬ P p
  · obtain ⟨p, hp⟩ := hb
    exact ⟨skip p h, skip_inj p h, fun a => Classical.byContradiction fun ha =>
      skip_ne p h a (unique _ _ ha hp)⟩
  · exact ⟨fun i => ⟨i.val, by omega⟩, fun _ _ hn he => hn (Fin.ext (congrArg (fun x : Fin m => x.val) he)),
      fun _ => Classical.byContradiction fun ha => hb ⟨_, ha⟩⟩

/-- Each endpoint can forbid at most one slot in another matching. -/
theorem safeSlots_two (F : MatchingFamily n m L R) (c : Fin n) (e : Fin L × Fin R)
    (h : k+2 ≤ m) : SlotsAway F c e k := by
  classical
  obtain ⟨s, hs, hl⟩ := avoidOne (k := k+1) (P := fun i => e.1 ≠ (F.edge c i).1)
    (by omega) (by intro a b ha hb; apply Classical.byContradiction; intro hab; exact F.left_inj c a b hab
                                  ((Classical.not_not.mp ha).symm.trans (Classical.not_not.mp hb)))
  obtain ⟨t, ht, hr⟩ := avoidOne (k := k) (P := fun i => e.2 ≠ (F.edge c (s i)).2)
    (by omega) (by intro a b ha hb; apply Classical.byContradiction; intro hab; exact F.right_inj c _ _ (hs _ _ hab)
                                  ((Classical.not_not.mp ha).symm.trans (Classical.not_not.mp hb)))
  exact ⟨_, fun a b hn => hs _ _ (ht a b hn), fun a => ⟨hl (t a), hr a⟩⟩

/-- Discard the unique conflicting slot, if it exists. -/
theorem safeSlots_single (F : MatchingFamily n m L R) (c : Fin n) (e : Fin L × Fin R)
    (h : k+1 ≤ m)
    (unique : ∀ a b, (e.1 = (F.edge c a).1 ∨ e.2 = (F.edge c a).2) →
      (e.1 = (F.edge c b).1 ∨ e.2 = (F.edge c b).2) → a=b) : SlotsAway F c e k := by
  unfold SlotsAway
  apply avoidOne (P := fun i => e.1 ≠ (F.edge c i).1 ∧ e.2 ≠ (F.edge c i).2) h
  intro a b ha hb
  apply unique a b <;> grind

theorem safeSlots_parallel (F : MatchingFamily n m L R) (c : Fin n) (i : Fin m)
    (h : k+1 ≤ m) : SlotsAway F c (F.edge c i) k :=
  ⟨skip i h, skip_inj i h, fun a =>
    ⟨F.left_inj c _ _ (Ne.symm (skip_ne i h a)), F.right_inj c _ _ (Ne.symm (skip_ne i h a))⟩⟩

theorem rainbow_cons (F : MatchingFamily (n+1) m L R) (j : Fin m) (pick : Fin n → Fin m)
    (hfree : ∀ c, (F.edge 0 j).1 ≠ (F.edge c.succ (pick c)).1 ∧
      (F.edge 0 j).2 ≠ (F.edge c.succ (pick c)).2)
    (hmatch : ∀ a b : Fin n, a ≠ b → (F.edge a.succ (pick a)).1 ≠ (F.edge b.succ (pick b)).1 ∧
      (F.edge a.succ (pick a)).2 ≠ (F.edge b.succ (pick b)).2) : F.HasRainbowMatching := by
  refine ⟨Fin.cases j pick, ?_⟩
  intro a b
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · exact fun h => False.elim (h rfl)
  · exact fun _ => hfree _
  · exact fun _ => ⟨(hfree _).1.symm, (hfree _).2.symm⟩
  · exact fun h => hmatch a b (fun he => h (congrArg Fin.succ he))

/-- Apply a smaller rainbow theorem to a family after reserving the first colour's edge. -/
theorem rainbow_of_safeSlots (F : MatchingFamily (n+1) m L R) (j : Fin m)
    (smaller : AharoniBergerAt n k) (slots : ∀ c : Fin n, SlotsAway F c.succ (F.edge 0 j) k) :
    F.HasRainbowMatching := by
  classical
  let s c := (slots c).choose
  have hinj c := (slots c).choose_spec.1
  let G : MatchingFamily n k L R := {
    edge := fun c i => F.edge c.succ (s c i)
    left_inj := fun c a b h => F.left_inj _ _ _ (hinj c a b h)
    right_inj := fun c a b h => F.right_inj _ _ _ (hinj c a b h) }
  obtain ⟨p, hp⟩ := smaller _ _ G
  exact rainbow_cons F j (fun c => s c (p c)) (fun c => (slots c).choose_spec.2 _) hp

/-- If each remaining colour loses at most one slot, the induction hypothesis applies. -/
theorem rainbow_of_single_hits (F : MatchingFamily (n+1) (k+1) L R) (j : Fin (k+1))
    (smaller : AharoniBergerAt n k)
    (hits : ∀ c : Fin n, ∀ a b : Fin (k+1),
      ((F.edge 0 j).1 = (F.edge c.succ a).1 ∨ (F.edge 0 j).2 = (F.edge c.succ a).2) →
      ((F.edge 0 j).1 = (F.edge c.succ b).1 ∨ (F.edge 0 j).2 = (F.edge c.succ b).2) → a=b) :
    F.HasRainbowMatching := by
  apply rainbow_of_safeSlots F j smaller
  intro c
  exact safeSlots_single F c.succ (F.edge 0 j) (Nat.le_refl _) (hits c)

/-- Taking a submatching in each colour preserves any uniform rainbow guarantee. -/
theorem ab_mono (hm : m ≤ m') (h : AharoniBergerAt n m) : AharoniBergerAt n m' := by
  intro L R F
  let s (i : Fin m) : Fin m' := ⟨i.val, by omega⟩
  have inj : ∀ a b, a ≠ b → s a ≠ s b := fun _ _ hn eq =>
    hn (Fin.ext (congrArg (fun i : Fin m' => i.val) eq))
  let G : MatchingFamily n m L R := {
    edge := fun c i => F.edge c (s i)
    left_inj := fun c a b hn => F.left_inj _ _ _ (inj a b hn)
    right_inj := fun c a b hn => F.right_inj _ _ _ (inj a b hn) }
  obtain ⟨p,hp⟩ := h _ _ G
  exact ⟨fun c => s (p c), hp⟩

/-- Reserving any edge loses at most two slots per remaining colour. -/
theorem ab_greedy (h : 2*n-1 ≤ m) : AharoniBergerAt n m := by
  induction n generalizing m with
  | zero =>
    intro L R F
    exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro L R F
    let j : Fin m := ⟨0, by omega⟩
    by_cases hn : n=0
    · subst n
      exact ⟨fun _ => j, fun a b hab => False.elim (hab (Fin.ext (by omega)))⟩
    · apply rainbow_of_safeSlots F j (ih (m := 2*n-1) (Nat.le_refl _))
      exact fun c => safeSlots_two F c.succ _ (by omega)

end AharoniBerger.Solution
