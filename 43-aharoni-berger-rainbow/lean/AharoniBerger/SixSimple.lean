import AharoniBerger.Forcing
import AharoniBerger.Global

namespace AharoniBerger.SupportStep
open Solution

/-- In each obstructed square family, any two colors agree on at least one
shore. The choice of shore may depend on the pair. -/
def PairSupport (n : Nat) : Prop :=
  ∀ L R (F : MatchingFamily n n L R), F.IsSimple → ¬ F.HasRainbowMatching →
    ∀ a b, (∀ i, ∃ j, (F.edge a i).1 = (F.edge b j).1) ∨
           (∀ i, ∃ j, (F.edge a i).2 = (F.edge b j).2)

private abbrev Safe (e f : Fin L × Fin R) := e.1 ≠ f.1 ∧ e.2 ≠ f.2

private theorem keep (s : Fin n → Fin m) (h : Function.Injective s)
    (P : Fin m → Prop) (hs : ∀ i, P (s i)) (z : Fin n) (x : Fin m) (hx : P x) :
    ∃ t : Fin n → Fin m, Function.Injective t ∧ (∀ i, P (t i)) ∧
      (∃ i, t i = x) ∧ ∀ i, i ≠ z → t i = s i := by
  classical
  by_cases ex : ∃ i, s i = x
  · exact ⟨s,h,hs,ex,fun _ _ => rfl⟩
  · refine ⟨fun i => if i = z then x else s i, ?_, ?_, ⟨z, by simp⟩, ?_⟩
    · intro i j he
      by_cases hi : i = z <;> by_cases hj : j = z <;> simp [hi,hj] at he ⊢ <;> grind
    · intro i
      by_cases hi : i = z <;> simp [hi,hx,hs]
    · intro i ne
      simp [ne]

private theorem pinPair (s : Fin (k+2) → Fin m) (h : Function.Injective s)
    (P : Fin m → Prop) (hs : ∀ i, P (s i)) (x y : Fin m) (hx : P x) (hy : P y) :
    ∃ t : Fin (k+2) → Fin m, Function.Injective t ∧ (∀ i, P (t i)) ∧
      (∃ i, t i = x) ∧ ∃ j, t j = y := by
  obtain ⟨t,ht,pt,⟨j,hj⟩,_⟩ := keep s h P hs 0 x hx
  have ne : (⟨0,by omega⟩ : Fin (k+2)) ≠ ⟨1,by omega⟩ := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  let z : Fin (k+2) := if j = ⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
  obtain ⟨u,hu,pu,huY,preserve⟩ := keep t ht P pt z y hy
  exact ⟨u,hu,pu,⟨j,(preserve j (by by_cases eq : j = ⟨0,by omega⟩ <;> simp_all [z])).trans hj⟩,huY⟩

private theorem closePair {k L R} (hyp : PairSupport (k+2))
    (F : MatchingFamily (k+3) (k+4) L R) (simple : F.IsSimple) (j : Fin (k+4))
    (a b : Fin (k+2)) (ne : a ≠ b)
    (s : Fin (k+2) → Fin (k+2) → Fin (k+4)) (inj : ∀ c, Function.Injective (s c))
    (safe : ∀ c i, Safe (F.edge 0 j) (F.edge c.succ (s c i)))
    (x y : Fin (k+4)) (hx : Safe (F.edge 0 j) (F.edge b.succ x))
    (hy : Safe (F.edge 0 j) (F.edge b.succ y))
    (hl : ∀ i, (F.edge b.succ x).1 ≠ (F.edge a.succ (s a i)).1)
    (hr : ∀ i, (F.edge b.succ y).2 ≠ (F.edge a.succ (s a i)).2) :
    F.HasRainbowMatching := by
  classical
  obtain ⟨t,ht,st,⟨ix,hix⟩,⟨iy,hiy⟩⟩ :=
    pinPair (s b) (inj b) (fun i => Safe (F.edge 0 j) (F.edge b.succ i)) (safe b) x y hx hy
  let u (c : Fin (k+2)) := if c = b then t else s c
  have ui c : Function.Injective (u c) := by dsimp [u]; split <;> first | exact ht | apply inj
  have us c i : Safe (F.edge 0 j) (F.edge c.succ (u c i)) := by
    by_cases eq : c = b
    · subst c; simpa [u] using st i
    · simpa [u,eq] using safe c i
  let G : MatchingFamily (k+2) (k+2) L R := {
    edge := fun c i => F.edge c.succ (u c i)
    left_inj := fun c i j h => F.left_inj _ _ _ (fun he => h (ui c he))
    right_inj := fun c i j h => F.right_inj _ _ _ (fun he => h (ui c he)) }
  have sg : G.IsSimple := fun c d i j h => simple _ _ _ _ (fun he => h (Fin.succ_inj.mp he))
  by_cases rg : G.HasRainbowMatching
  · obtain ⟨p,hp⟩ := rg
    exact rainbow_cons F j (fun c => u c (p c)) (fun c => us c (p c)) hp
  · rcases hyp _ _ G sg rg b a with left | right
    · obtain ⟨i,hi⟩ := left ix
      exact False.elim (hl i (by simpa [G,u,ne,hix] using hi))
    · obtain ⟨i,hi⟩ := right iy
      exact False.elim (hr i (by simpa [G,u,ne,hiy] using hi))

private abbrev Boards (F : MatchingFamily n m L R) :=
  ∀ c d i, (∃ j, (F.edge c i).1 = (F.edge d j).1) ∧
           (∃ j, (F.edge c i).2 = (F.edge d j).2)

private theorem onBoard {k L R} (hyp : PairSupport (k+2))
    (F : MatchingFamily (k+3) (k+4) L R) (simple : F.IsSimple) (board : Boards F) :
    F.HasRainbowMatching := by
  classical
  let a : Fin (k+2) := ⟨0,by omega⟩
  let b : Fin (k+2) := ⟨1,by omega⟩
  have ab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  have na : (0 : Fin (k+3)) ≠ a.succ := Fin.succ_ne_zero _ |>.symm
  have nab : a.succ ≠ b.succ := fun h => ab (Fin.succ_inj.mp h)
  let e := F.edge 0 0
  obtain ⟨p,hp⟩ := (board 0 a.succ 0).2
  obtain ⟨q,hq⟩ := (board 0 a.succ 0).1
  obtain ⟨x,hx⟩ := (board a.succ b.succ p).1
  obtain ⟨y,hy⟩ := (board a.succ b.succ q).2
  have xp : Safe e (F.edge b.succ x) := ⟨
    fun h => simple _ _ _ _ na (Prod.ext (h.trans hx.symm) hp),
    fun h => simple _ _ _ _ nab (Prod.ext hx (hp.symm.trans h))⟩
  have yp : Safe e (F.edge b.succ y) := ⟨
    fun h => simple _ _ _ _ nab (Prod.ext (hq.symm.trans h) hy),
    fun h => simple _ _ _ _ na (Prod.ext hq (h.trans hy.symm))⟩
  have slots (c : Fin (k+2)) := safeSlots_two F c.succ e (k := k+2) (by omega)
  let s c := (slots c).choose
  have inj c : Function.Injective (s c) := fun _ _ he => Classical.byContradiction fun ne =>
    (slots c).choose_spec.1 _ _ ne he
  have good c i := (slots c).choose_spec.2 i
  apply closePair hyp F simple 0 a b ab s inj good x y xp yp
  · intro i same
    have he : p = s a i := Classical.byContradiction fun hn => F.left_inj _ _ _ hn (hx.trans same)
    exact (good a i).2 (hp.trans (congrArg (fun z => (F.edge a.succ z).2) he))
  · intro i same
    have he : q = s a i := Classical.byContradiction fun hn => F.right_inj _ _ _ hn (hy.trans same)
    exact (good a i).1 (hq.trans (congrArg (fun z => (F.edge a.succ z).1) he))


private theorem coverBack {α : Type} (f g : Fin m → α) (hf : Function.Injective f)
    (cover : ∀ i, ∃ j, f i = g j) (j : Fin m) : ∃ i, g j = f i := by
  classical
  let s i := (cover i).choose
  have hs i : f i = g (s i) := (cover i).choose_spec
  apply Classical.byContradiction
  intro miss
  let t : Fin (m+1) → Fin m := Fin.cases j s
  have hi : Function.Injective t := by
    intro a b he
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · rename_i i
      exact False.elim (miss ⟨i, (congrArg g he).trans (hs i).symm⟩)
    · rename_i i
      exact False.elim (miss ⟨i, (congrArg g he.symm).trans (hs i).symm⟩)
    · rename_i i l
      exact congrArg Fin.succ (hf ((hs i).trans ((congrArg g he).trans (hs l).symm)))
  have := Helpers.fin_le_of_injective t hi
  omega

/-- A support condition on tight simple obstructions at order n suffices for
the simple Aharoni–Berger assertion one order higher, for every n ≥ 2. -/
theorem step (hyp : PairSupport (k+2)) : AharoniBergerSimpleAt (k+3) (k+4) := by
  classical
  intro L R F simple
  by_cases full : ∀ c i, (∃ j, (F.edge 0 i).1 = (F.edge c j).1) ∧
                         (∃ j, (F.edge 0 i).2 = (F.edge c j).2)
  · apply onBoard hyp F simple
    intro c d i
    obtain ⟨p,hp⟩ := coverBack (fun i => (F.edge 0 i).1) (fun j => (F.edge c j).1)
      (fun x y he => Classical.byContradiction fun ne => F.left_inj 0 x y ne he)
      (fun i => (full c i).1) i
    obtain ⟨q,hq⟩ := coverBack (fun i => (F.edge 0 i).2) (fun j => (F.edge c j).2)
      (fun x y he => Classical.byContradiction fun ne => F.right_inj 0 x y ne he)
      (fun i => (full c i).2) i
    obtain ⟨u,hu⟩ := (full d p).1
    obtain ⟨v,hv⟩ := (full d q).2
    exact ⟨⟨u, hp.trans hu⟩, ⟨v,hq.trans hv⟩⟩
  · simp only [Classical.not_forall] at full
    obtain ⟨c,j,out⟩ := full
    cases c using Fin.cases with
    | zero => exact False.elim (out ⟨⟨j,rfl⟩,⟨j,rfl⟩⟩)
    | succ b =>
      let e := F.edge 0 j
      have large : SlotsAway F b.succ e (k+3) := by
        apply safeSlots_single _ _ _ (by omega)
        intro p q hp hq
        rcases hp with h | h <;> rcases hq with h' | h'
        · exact Classical.byContradiction fun ne => F.left_inj _ _ _ ne (h.symm.trans h')
        · exact False.elim (out ⟨⟨p,h⟩,⟨q,h'⟩⟩)
        · exact False.elim (out ⟨⟨q,h'⟩,⟨p,h⟩⟩)
        · exact Classical.byContradiction fun ne => F.right_inj _ _ _ ne (h.symm.trans h')
      let t := large.choose
      have slots (c : Fin (k+2)) := safeSlots_two F c.succ e (k := k+2) (by omega)
      let s c := (slots c).choose
      have inj c : Function.Injective (s c) := fun _ _ he => Classical.byContradiction fun ne =>
        (slots c).choose_spec.1 _ _ ne he
      have good c i := (slots c).choose_spec.2 i
      have ne : (⟨0,by omega⟩ : Fin (k+2)) ≠ ⟨1,by omega⟩ := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
      let a : Fin (k+2) := if b = ⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have ab : a ≠ b := by by_cases eq : b = ⟨0,by omega⟩ <;> simp_all [a] <;> grind
      obtain ⟨x,hx⟩ := Helpers.exists_avoiding (m := k+3) (k := k+2) (by omega)
        (fun u i => (F.edge b.succ (t u)).1 = (F.edge a.succ (s a i)).1)
        (fun i u v h h' => Classical.byContradiction fun ne =>
          F.left_inj b.succ _ _ (large.choose_spec.1 u v ne) (h.trans h'.symm))
      obtain ⟨y,hy⟩ := Helpers.exists_avoiding (m := k+3) (k := k+2) (by omega)
        (fun u i => (F.edge b.succ (t u)).2 = (F.edge a.succ (s a i)).2)
        (fun i u v h h' => Classical.byContradiction fun ne =>
          F.right_inj b.succ _ _ (large.choose_spec.1 u v ne) (h.trans h'.symm))
      exact closePair hyp F simple j a b ab s inj good (t x) (t y)
        (large.choose_spec.2 x) (large.choose_spec.2 y) hx hy

end AharoniBerger.SupportStep

namespace AharoniBerger.Solution

theorem simple_n6_of_pair_support (h : SupportStep.PairSupport 5) : Target_AB_Simple_n6 :=
  SupportStep.step (k := 3) h

end AharoniBerger.Solution
