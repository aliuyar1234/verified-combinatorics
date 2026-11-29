import AharoniBerger.Forcing
import AharoniBerger.Targets

namespace AharoniBerger.FiveReduction

open Solution

/-- In the four remaining colours, the distinguished matching has one extra slot. -/
abbrev size (d c : Fin 4) := if c = d then 5 else 4

/-- Rainbow existence for simple families with matching sizes 4,4,4,5. -/
def SimpleMixed : Prop :=
  ∀ (L R : Nat) (d : Fin 4) (E : (c : Fin 4) → Fin (size d c) → Fin L × Fin R),
    (∀ c i j, i ≠ j → (E c i).1 ≠ (E c j).1) →
    (∀ c i j, i ≠ j → (E c i).2 ≠ (E c j).2) →
    (∀ a b i j, a ≠ b → E a i ≠ E b j) →
    ∃ p : (c : Fin 4) → Fin (size d c), ∀ a b, a ≠ b →
      (E a (p a)).1 ≠ (E b (p b)).1 ∧ (E a (p a)).2 ≠ (E b (p b)).2

private def swap (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem twice (a b x : Fin n) : swap a b (swap a b x) = x := by
  grind [swap]

private theorem swap_inj (a b i j : Fin n) (hn : i ≠ j) : swap a b i ≠ swap a b j :=
  fun h => hn (by simpa only [twice] using congrArg (swap a b) h)

private def reorder (F : MatchingFamily n m L R) (a b : Fin n) : MatchingFamily n m L R where
  edge c := F.edge (swap a b c)
  left_inj _ := F.left_inj _
  right_inj _ := F.right_inj _

private theorem reorder_simple (F : MatchingFamily n m L R) (h : F.IsSimple) (a b : Fin n) :
    (reorder F a b).IsSimple := fun i j s t hn => h _ _ s t (swap_inj a b i j hn)

private theorem reorder_back (F : MatchingFamily n m L R) (a b : Fin n)
    (h : (reorder F a b).HasRainbowMatching) : F.HasRainbowMatching := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun c => p (swap a b c), fun i j hn => ?_⟩
  simpa only [reorder, twice] using hp _ _ (swap_inj a b i j hn)

private abbrev sameBoards (F : MatchingFamily n m L R) (a : Fin n) :=
  ∀ c i, (∃ j, (F.edge c i).1 = (F.edge a j).1) ∧
         (∃ j, (F.edge c i).2 = (F.edge a j).2)

private theorem compress (F : MatchingFamily n m L R) (a : Fin n) (simple : F.IsSimple)
    (boards : sameBoards F a)
    (square : ∀ G : MatchingFamily n m m m, G.IsSimple → G.HasRainbowMatching) :
    F.HasRainbowMatching := by
  classical
  let u c i := ((boards c i).1).choose
  let v c i := ((boards c i).2).choose
  have hu c i : (F.edge c i).1 = (F.edge a (u c i)).1 := ((boards c i).1).choose_spec
  have hv c i : (F.edge c i).2 = (F.edge a (v c i)).2 := ((boards c i).2).choose_spec
  let G : MatchingFamily n m m m := {
    edge := fun c i => (u c i, v c i)
    left_inj := fun c i j hn he => F.left_inj c i j hn ((hu c i).trans
      ((congrArg (fun t => (F.edge a t).1) he).trans (hu c j).symm))
    right_inj := fun c i j hn he => F.right_inj c i j hn ((hv c i).trans
      ((congrArg (fun t => (F.edge a t).2) he).trans (hv c j).symm)) }
  have hs : G.IsSimple := by
    intro x y i j hn he
    apply simple x y i j hn
    have le : u x i = u y j := congrArg Prod.fst he
    have re : v x i = v y j := congrArg Prod.snd he
    exact Prod.ext ((hu x i).trans (le ▸ (hu y j).symm)) ((hv x i).trans (re ▸ (hv y j).symm))
  obtain ⟨p, hp⟩ := square G hs
  refine ⟨p, fun x y hn => ?_⟩
  obtain ⟨hl,hr⟩ := hp x y hn
  change u x (p x) ≠ u y (p y) at hl
  change v x (p x) ≠ v y (p y) at hr
  exact ⟨fun e => F.left_inj a _ _ hl ((hu x _).symm.trans (e.trans (hu y _))),
         fun e => F.right_inj a _ _ hr ((hv x _).symm.trans (e.trans (hv y _)))⟩

private theorem residual (F : MatchingFamily 5 6 L R) (simple : F.IsSimple)
    (mixed : SimpleMixed) (d : Fin 4) (i : Fin 6)
    (large : SlotsAway F d.succ (F.edge 0 i) 5) : F.HasRainbowMatching := by
  classical
  have avail (c : Fin 4) : SlotsAway F c.succ (F.edge 0 i) (size d c) := by
    by_cases h : c = d
    · subst c
      simpa [size] using large
    · simpa [size, h] using safeSlots_two F c.succ (F.edge 0 i) (k := 4) (by decide)
  let s c := (avail c).choose
  have inj c := (avail c).choose_spec.1
  obtain ⟨p, hp⟩ := mixed L R d (fun c j => F.edge c.succ (s c j))
    (fun c x y hn => F.left_inj _ _ _ (inj c x y hn))
    (fun c x y hn => F.right_inj _ _ _ (inj c x y hn))
    (fun a b i j hn => simple _ _ _ _ (fun h => hn (Fin.succ_inj.mp h)))
  exact rainbow_cons F i (fun c => s c (p c)) (fun c => (avail c).choose_spec.2 _) hp

/-- It suffices to solve the simple mixed four-colour problem and the six-by-six board.
An edge outside one colour's board leaves five available slots in that colour. -/
theorem reduce (mixed : SimpleMixed)
    (square : ∀ G : MatchingFamily 5 6 6 6, G.IsSimple → G.HasRainbowMatching) :
    Target_AB_Simple_n5 := by
  classical
  intro L R F simple
  by_cases h : sameBoards F 0
  · exact compress F 0 simple h square
  · simp only [sameBoards, Classical.not_forall] at h
    obtain ⟨c, i, outside⟩ := h
    have nz : c ≠ 0 := by
      intro hc
      subst c
      exact outside ⟨⟨i,rfl⟩, ⟨i,rfl⟩⟩
    have hs : ∃ d : Fin 4, d.succ = c := ⟨⟨c.val-1, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨d, hd⟩ := hs
    let G := reorder F 0 c
    have head : G.edge 0 i = F.edge c i := by simp [G, reorder, swap]
    have distinguished (j : Fin 6) : G.edge d.succ j = F.edge 0 j := by
      simp [G, reorder, swap, hd, nz]
    apply reorder_back F 0 c
    apply residual G (reorder_simple F simple 0 c) mixed d i
    apply safeSlots_single _ _ _ (by decide)
    intro a b ha hb
    rw [head, distinguished] at ha hb
    have hor : (∀ j, (F.edge c i).1 ≠ (F.edge 0 j).1) ∨ (∀ j, (F.edge c i).2 ≠ (F.edge 0 j).2) := by grind
    rcases hor with ho | ho
    · have e1 := ha.resolve_left (ho a)
      have e2 := hb.resolve_left (ho b)
      exact Classical.byContradiction fun hn => F.right_inj 0 _ _ hn (e1.symm.trans e2)
    · have e1 := ha.resolve_right (ho a)
      have e2 := hb.resolve_right (ho b)
      exact Classical.byContradiction fun hn => F.left_inj 0 _ _ hn (e1.symm.trans e2)

end AharoniBerger.FiveReduction
