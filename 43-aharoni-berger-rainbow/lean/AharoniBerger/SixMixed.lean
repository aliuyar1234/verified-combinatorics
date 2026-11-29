import AharoniBerger.SixBoardTransport

namespace AharoniBerger.SixMixed
open Solution

abbrev Width (d c : Fin 5) := if d = c then 6 else 5

/-- The off-board case of the simple six-color problem needs one extra slot
in just one of the five rows left after reserving an edge. -/
def SimpleMixed : Prop :=
  ∀ (L R : Nat) (d : Fin 5) (e : (c : Fin 5) → Fin (Width d c) → Fin L × Fin R),
    (∀ c i j, i ≠ j → (e c i).1 ≠ (e c j).1 ∧ (e c i).2 ≠ (e c j).2) →
    (∀ c t i j, c ≠ t → e c i ≠ e t j) →
    ∃ p : (c : Fin 5) → Fin (Width d c), ∀ a b, a ≠ b →
      (e a (p a)).1 ≠ (e b (p b)).1 ∧ (e a (p a)).2 ≠ (e b (p b)).2

private theorem labels {α : Type} (r s : Fin 7 → α) (hi : Function.Injective r)
    (cover : ∀ x, ∃ y, r x = s y) : ∃ t : Fin 7 → Fin 7, ∀ x, s x = r (t x) := by
  let j x := (cover x).choose
  have eq x : r x = s (j x) := (cover x).choose_spec
  have inj : Function.Injective j := fun {a b} h =>
    hi ((eq a).trans ((congrArg s h).trans (eq b).symm))
  have sur := SixBoard.onto j inj
  exact ⟨fun x => (sur x).choose,fun x => ((congrArg s (sur x).choose_spec.symm).trans (eq (sur x).choose).symm)⟩

theorem reduce (sq : ∀ G : MatchingFamily 6 7 7 7, G.HasRainbowMatching)
    (mixed : SimpleMixed) : Target_AB_Simple_n6 := by
  classical
  intro L R F hs
  by_cases cover : ∀ c i, (∃ j, (F.edge 0 i).1 = (F.edge c j).1) ∧
                           (∃ j, (F.edge 0 i).2 = (F.edge c j).2)
  · have l c := labels (fun i => (F.edge 0 i).1) (fun i => (F.edge c i).1)
        (fun {_ _} eq => Classical.byContradiction fun ne => F.left_inj 0 _ _ ne eq)
        (fun i => (cover c i).1)
    have r c := labels (fun i => (F.edge 0 i).2) (fun i => (F.edge c i).2)
        (fun {_ _} eq => Classical.byContradiction fun ne => F.right_inj 0 _ _ ne eq)
        (fun i => (cover c i).2)
    let G : MatchingFamily 6 7 7 7 := {
      edge c i := ((l c).choose i,(r c).choose i)
      left_inj c a b ne eq := F.left_inj c _ _ ne (((l c).choose_spec a).trans
        ((congrArg (fun i => (F.edge 0 i).1) eq).trans ((l c).choose_spec b).symm))
      right_inj c a b ne eq := F.right_inj c _ _ ne (((r c).choose_spec a).trans
        ((congrArg (fun i => (F.edge 0 i).2) eq).trans ((r c).choose_spec b).symm)) }
    obtain ⟨p,hp⟩ := sq G
    refine ⟨p,fun a b ne => ?_⟩
    obtain ⟨hl,hr⟩ := hp a b ne
    exact ⟨fun eq => F.left_inj 0 _ _ hl (((l a).choose_spec _).symm.trans
        (eq.trans ((l b).choose_spec _))),
      fun eq => F.right_inj 0 _ _ hr (((r a).choose_spec _).symm.trans
        (eq.trans ((r b).choose_spec _)))⟩
  · simp only [Classical.not_forall] at cover
    obtain ⟨c,i,miss⟩ := cover
    cases c using Fin.cases with
    | zero => exact False.elim (miss ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩)
    | succ d =>
      let e := F.edge 0 i
      have slots (c : Fin 5) : SlotsAway F c.succ e (Width d c) := by
        by_cases eq : d = c
        · subst c
          apply safeSlots_single _ _ _ (by simp [Width])
          intro a b ha hb
          rcases ha with h|h <;> rcases hb with k|k
          · exact Classical.byContradiction fun ne => F.left_inj _ _ _ ne (h.symm.trans k)
          · exact False.elim (miss ⟨⟨a,h⟩,⟨b,k⟩⟩)
          · exact False.elim (miss ⟨⟨b,k⟩,⟨a,h⟩⟩)
          · exact Classical.byContradiction fun ne => F.right_inj _ _ _ ne (h.symm.trans k)
        · exact safeSlots_two _ _ _ (by simp [Width,eq])
      let s c := (slots c).choose
      obtain ⟨p,hp⟩ := mixed L R d (fun c j => F.edge c.succ (s c j))
        (fun c a b ne => ⟨F.left_inj _ _ _ ((slots c).choose_spec.1 _ _ ne),
                           F.right_inj _ _ _ ((slots c).choose_spec.1 _ _ ne)⟩)
        (fun c t a b ne => hs _ _ _ _ (fun h => ne (Fin.succ_inj.mp h)))
      exact rainbow_cons F i (fun c => s c (p c)) (fun c => (slots c).choose_spec.2 _) hp

end AharoniBerger.SixMixed
