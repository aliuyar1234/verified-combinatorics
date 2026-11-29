import AharoniBerger.SixBoard
import AharoniBerger.FiveAlign

namespace AharoniBerger.SixLabels

/-- Seven labels suffice on a shore if five rows lie on one seven-vertex
support. The remaining row can use arbitrary new vertices. -/
theorem one_exception {v : Nat} (e : Fin 6 → Fin 7 → Fin v)
    (hi : ∀ c, Function.Injective (e c)) (d : Fin 6) (u : Fin 7 → Fin v)
    (hu : Function.Injective u) (inside : ∀ c, c ≠ d → ∀ i, ∃ j, e c i = u j) :
    ∃ label : Fin v → Fin 7, ∀ c, Function.Injective (label ∘ e c) := by
  classical
  obtain ⟨p,hp,align⟩ := FiveAlign.align u (e d)
    (fun _ _ ne eq => ne (hu eq)) (fun _ _ ne eq => ne (hi d eq)) (Nat.le_refl _)
  have pi : Function.Injective p := fun {_ _} eq => Classical.byContradiction fun ne => hp _ _ ne eq
  let label (z : Fin v) := if h : ∃ i, u i = z then h.choose
    else if h : ∃ i, e d (p i) = z then h.choose else (0 : Fin 7)
  have onU i : label (u i) = i := by
    dsimp [label]
    split
    · next h => exact hu h.choose_spec
    · next no => exact False.elim (no ⟨i,rfl⟩)
  have onD i : label (e d (p i)) = i := by
    dsimp [label]
    split
    · next h => exact Fin.ext (align _ i h.choose_spec).symm
    · split
      · next h => exact pi (hi d h.choose_spec)
      · next no => exact False.elim (no ⟨i,rfl⟩)
  refine ⟨label,fun c i j eq => ?_⟩
  change label (e c i) = label (e c j) at eq
  by_cases same : c = d
  · subst c
    obtain ⟨a,rfl⟩ := SixBoard.onto p pi i
    obtain ⟨b,rfl⟩ := SixBoard.onto p pi j
    exact congrArg p ((onD a).symm.trans (eq.trans (onD b)))
  · obtain ⟨a,ha⟩ := inside c same i
    obtain ⟨b,hb⟩ := inside c same j
    rw [ha,hb,onU,onU] at eq
    exact hi c (ha.trans ((congrArg u eq).trans hb.symm))

end AharoniBerger.SixLabels

namespace AharoniBerger.Solution

theorem rainbow_six_of_labels (F : MatchingFamily 6 7 L R)
    (l : Fin L → Fin 7) (r : Fin R → Fin 7)
    (hl : ∀ c, Function.Injective (fun i => l (F.edge c i).1))
    (hr : ∀ c, Function.Injective (fun i => r (F.edge c i).2)) :
    F.HasRainbowMatching := by
  let G : MatchingFamily 6 7 7 7 := {
    edge c i := (l (F.edge c i).1,r (F.edge c i).2)
    left_inj c _ _ h eq := h (hl c eq)
    right_inj c _ _ h eq := h (hr c eq) }
  obtain ⟨p,hp⟩ := rainbow_six_on_square G
  exact ⟨p,fun a b ne => ⟨fun eq => (hp a b ne).1 (congrArg l eq),
    fun eq => (hp a b ne).2 (congrArg r eq)⟩⟩

/-- Each shore may have its own exceptional color. Its seven vertices are unrestricted. -/
theorem rainbow_six_five_common (F : MatchingFamily 6 7 L R) (a b : Fin 6)
    (u : Fin 7 → Fin L) (v : Fin 7 → Fin R) (hu : Function.Injective u) (hv : Function.Injective v)
    (left : ∀ c, c ≠ a → ∀ i, ∃ j, (F.edge c i).1 = u j)
    (right : ∀ c, c ≠ b → ∀ i, ∃ j, (F.edge c i).2 = v j) : F.HasRainbowMatching := by
  obtain ⟨l,hl⟩ := SixLabels.one_exception (fun c i => (F.edge c i).1)
    (fun c {_ _} eq => Classical.byContradiction fun ne => F.left_inj c _ _ ne eq) a u hu left
  obtain ⟨r,hr⟩ := SixLabels.one_exception (fun c i => (F.edge c i).2)
    (fun c {_ _} eq => Classical.byContradiction fun ne => F.right_inj c _ _ ne eq) b v hv right
  exact rainbow_six_of_labels F l r hl hr

end AharoniBerger.Solution
