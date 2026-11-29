import AharoniBerger.SixBoardOrbit

namespace AharoniBerger.SixBoard

private theorem append_inj {n : Nat} {α : Type} (f : Fin n → α) (x : α)
    (hf : Function.Injective f) (hx : ∀ i, x ≠ f i) : Function.Injective (Fin.lastCases x f) := by
  intro a b
  refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
  · simp
  · simp [hx]
  · simp [fun i => Ne.symm (hx i)]
  · exact fun he => congrArg Fin.castSucc (hf (by simpa only [Fin.lastCases_castSucc] using he))

theorem onto {n : Nat} (f : Fin n → Fin n) (hi : Function.Injective f) :
    Function.Surjective f := by
  intro x
  apply Classical.byContradiction
  intro no
  have := Helpers.fin_le_of_injective _ (append_inj f x hi (fun i eq => no ⟨i,eq.symm⟩))
  omega

private noncomputable def inv {n : Nat} (f : Fin n → Fin n) (hi : Function.Injective f) :=
  fun x => (onto f hi x).choose

private theorem cancel {n : Nat} {f : Fin n → Fin n} {hi : Function.Injective f} (x : Fin n) : f (inv f hi x) = x := (onto f hi x).choose_spec

private theorem inv_inj {n f hi} : Function.Injective (@inv n f hi) := fun {a b} h =>
  (cancel (f := f) (hi := hi) a).symm.trans ((congrArg f h).trans (cancel (f := f) (hi := hi) b))

private theorem extend (x : Fin 5 → Fin 7) (hi : Function.Injective x) :
    ∃ g : Fin 7 → Fin 7, Function.Injective g ∧ ∀ c, g (inc c) = x c := by
  obtain ⟨a,ha⟩ := Helpers.exists_outside (by decide : 5 < 7) x
  let k : Fin 6 → Fin 7 := Fin.lastCases a x
  obtain ⟨b,hb⟩ := Helpers.exists_outside (by decide : 6 < 7) k
  exact ⟨Fin.lastCases b k,append_inj k b (append_inj x a hi ha) hb,fun c =>
    (Fin.lastCases_castSucc c.castSucc).trans (Fin.lastCases_castSucc c)⟩

/-- Reversing a simultaneous vertex renaming preserves a diagonal last row.
The first five colors may be reordered independently. -/
private theorem transport (f : Row) (g : Fin 7 → Fin 7) (hg : Function.Injective g)
    (t : Fin 5 → Fin 5) (ht : Function.Injective t)
    (win : Win (fun c x => inv g hg (f (t c) (g x)))) : Win f := by
  obtain ⟨p,z,hp,hy,hz⟩ := win
  let u := inv t ht
  refine ⟨fun c => g (p (u c)),g z,hg.comp (hp.comp inv_inj),?_,?_⟩
  · intro a b eq
    apply (inv_inj (f := t) (hi := ht))
    apply hy
    simpa only [u,cancel] using congrArg (inv g hg) eq
  · intro c
    refine ⟨fun eq => (hz (u c)).1 (hg eq),?_⟩
    intro eq
    apply (hz (u c)).2
    apply hg
    simpa only [u,cancel] using eq

def Classified (p : Fin 5 → Fin 7) :=
  (∃ z, ∀ c, z ≠ inc c ∧ z ≠ p c) ∨ ∃ v ∈ patternList, ∃ w, Places v w p

private theorem real_anchors (v : Nat) (f : Row) (h : ∀ c, f c (inc c) = digit v c) :
    Real (anchors v) f := by
  have step (xs : List (Fin 5)) (s : Nat) (hr : Real s f) :
      Real (xs.foldl (fun t c => add t (c,inc c,digit v c)) s) f := by
    induction xs generalizing s with
    | nil => exact hr
    | cons c cs ih => exact ih _ (real_add hr (h c))
  exact step _ 0 (fun _ he => by simp at he)

private theorem normalized (cases : ∀ v ∈ patternList, Handles (anchors v))
    (classify : ∀ p, Function.Injective p → Classified p)
    (f : Row) (hi : ∀ c, Function.Injective (f c))
    (hp : Function.Injective (fun c => f c (inc c))) : Win f := by
  rcases classify _ hp with ⟨z,hz⟩ | ⟨v,hv,w,hg,hs⟩
  · exact ⟨inc,z,fun {_ _} eq => Fin.ext (congrArg (fun i : Fin 7 => i.val) eq),hp,hz⟩
  · let g := perm w
    let t := short w
    have gi : Function.Injective g := fun {_ _} h => hg _ _ h
    have ti : Function.Injective t := by
      intro a b eq
      exact Fin.ext (congrArg (fun i : Fin 7 => i.val) (gi (((hs a).1.trans (congrArg inc eq)).trans (hs b).1.symm)))
    let row : Row := fun c x => inv g gi (f (t c) (g x))
    have ri c : Function.Injective (row c) := inv_inj.comp ((hi _).comp gi)
    apply transport f g gi t ti
    apply cases v hv row ri (fun c => onto _ (ri c)) (real_anchors v row ?_)
    intro c
    apply gi
    change g (inv g gi (f (t c) (g (inc c)))) = g (digit v c)
    rw [cancel (f := g) (hi := gi)]
    exact (congrArg (f (t c)) (hs c).1).trans (hs c).2.symm

/-- The first five permutations have some five-edge rainbow by the order-five theorem. -/
private theorem permutations_win (cases : ∀ v ∈ patternList, Handles (anchors v))
    (classify : ∀ p, Function.Injective p → Classified p)
    (f : Row) (hi : ∀ c, Function.Injective (f c)) : Win f := by
  let G : MatchingFamily 5 6 7 7 := {
    edge c i := (i.castSucc, f c i.castSucc)
    left_inj _ _ _ hn eq := hn (Fin.ext (congrArg (fun i : Fin 7 => i.val) eq))
    right_inj c _ _ hn eq := hn (Fin.ext (congrArg (fun i : Fin 7 => i.val) (hi c eq))) }
  obtain ⟨p,hp⟩ := Solution.ab_n5 _ _ G
  let x c := (p c).castSucc
  have xi : Function.Injective x := fun {_ _} eq => Classical.byContradiction fun ne =>
    (hp _ _ ne).1 eq
  have yi : Function.Injective (fun c => f c (x c)) := fun {_ _} eq =>
    Classical.byContradiction fun ne => (hp _ _ ne).2 eq
  obtain ⟨g,gi,hg⟩ := extend x xi
  apply transport f g gi id (fun {_ _} h => h)
  apply normalized cases classify _ (fun c => inv_inj.comp ((hi c).comp gi))
  intro a b eq
  apply yi
  simpa only [Function.comp_apply,id_eq,hg] using inv_inj eq

theorem square_of_cases (cases : ∀ v ∈ patternList, Handles (anchors v))
    (classify : ∀ p, Function.Injective p → Classified p)
    (F : MatchingFamily 6 7 7 7) : F.HasRainbowMatching := by
  let left c i := (F.edge c i).1
  let right c i := (F.edge c i).2
  have li c : Function.Injective (left c) := fun {_ _} eq => Classical.byContradiction fun ne =>
    F.left_inj c _ _ ne eq
  have ri c : Function.Injective (right c) := fun {_ _} eq => Classical.byContradiction fun ne =>
    F.right_inj c _ _ ne eq
  let idx (c : Fin 5) (x : Fin 7) := inv (left c.succ) (li _) (left 0 x)
  let f : Row := fun c x => inv (right 0) (ri _) (right c.succ (idx c x))
  have fi c : Function.Injective (f c) :=
    inv_inj.comp ((ri _).comp (inv_inj.comp (li _)))
  obtain ⟨p,z,hp,hy,hz⟩ := permutations_win cases classify f fi
  have hl c : left c.succ (idx c (p c)) = left 0 (p c) := cancel _
  have hr c : right c.succ (idx c (p c)) = right 0 (f c (p c)) := (cancel _).symm
  apply Solution.rainbow_cons F z (fun c => idx c (p c))
  · intro c
    exact ⟨fun eq => (hz c).1 (li 0 (eq.trans (hl c))),
           fun eq => (hz c).2 (ri 0 (eq.trans (hr c)))⟩
  · intro a b ne
    exact ⟨fun eq => ne (hp (li 0 ((hl a).symm.trans (eq.trans (hl b))))),
           fun eq => ne (hy (ri 0 ((hr a).symm.trans (eq.trans (hr b)))))⟩

end AharoniBerger.SixBoard
