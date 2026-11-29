import AharoniBerger.Four
import AharoniBerger.Global
import AharoniBerger.TreeSAT

namespace AharoniBerger.SeparatedPair
private abbrev Edge (L R : Nat) := Fin L × Fin R
private abbrev Apart (a b : Edge L R) := a.1 ≠ b.1 ∧ a.2 ≠ b.2
private theorem rev {a b : Edge L R} (h : Apart a b) : Apart b a := ⟨h.1.symm,h.2.symm⟩
private abbrev Good (f : Fin 3 → Edge L R) := ∀ i j, i ≠ j → Apart (f i) (f j)
private abbrev Cover (a : Fin 5 → Edge L R) (f : Fin 3 → Edge L R) :=
  ∀ i, ∃ j, ¬ Apart (a i) (f j)
private abbrev Inside (e : Edge L R) (a : Fin 5 → Edge L R) :=
  (∃ i, e.1 = (a i).1) ∧ (∃ i, e.2 = (a i).2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem count (l r : Fin 3 → Fin 5 → Bool)
    (lu : ∀ t i j, i ≠ j → ¬(l t i = true ∧ l t j = true))
    (ru : ∀ t i j, i ≠ j → ¬(r t i = true ∧ r t j = true))
    (hit : ∀ i, ∃ t, l t i || r t i) :
    (∀ t, ∃ i, l t i || r t i) ∧
    ∃ t u, t ≠ u ∧ ((∃ i, l t i = true) ∧ (∃ i, r t i = true)) ∧
                   ((∃ i, l u i = true) ∧ (∃ i, r u i = true)) := by
  simp +decide only [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_zero,
    Fin.forall_fin_zero, or_false, and_true, false_implies, true_implies] at *
  kernel_bv_decide

private theorem blocking (a : Fin 5 → Edge L R)
    (inj : ∀ i j, i ≠ j → Apart (a i) (a j)) (f : Fin 3 → Edge L R) (cov : Cover a f) :
    (∀ t, ∃ i, ¬ Apart (a i) (f t)) ∧
    ∃ t u, t ≠ u ∧ Inside (f t) a ∧ Inside (f u) a := by
  let l t i := decide ((f t).1 = (a i).1)
  let r t i := decide ((f t).2 = (a i).2)
  apply (show _ → _ from ?_) (count l r ?_ ?_ ?_)
  · rintro ⟨allHit,pair⟩
    refine ⟨?_,?_⟩
    · intro t
      obtain ⟨i,hi⟩ := allHit t
      refine ⟨i,?_⟩
      simp [l,r] at hi
      intro hn
      rcases hi with h|h
      · exact hn.1 h.symm
      · exact hn.2 h.symm
    · simpa only [l,r,Inside,decide_eq_true_eq] using pair
  · intro t i j ne h
    simp [l] at h
    exact (inj i j ne).1 (h.1.symm.trans h.2)
  · intro t i j ne h
    simp [r] at h
    exact (inj i j ne).2 (h.1.symm.trans h.2)
  · intro i
    obtain ⟨t,ht⟩ := cov i
    refine ⟨t,?_⟩
    simp [l,r]
    grind

private theorem avoid {a : Fin 5 → Edge L R} {f : Fin 3 → Edge L R} (h : ¬ Cover a f) :
    ∃ i, ∀ t, Apart (a i) (f t) := by
  simpa [Cover, Classical.not_forall] using h

private theorem coverEither (F : MatchingFamily 5 5 L R) (no : ¬ F.HasRainbowMatching)
    (ab : ∀ i j, Apart (F.edge 0 i) (F.edge 1 j))
    (p : Fin 3 → Fin 5) (g : Good (fun t => F.edge t.succ.succ (p t))) :
    Cover (F.edge 0) (fun t => F.edge t.succ.succ (p t)) ∨
    Cover (F.edge 1) (fun t => F.edge t.succ.succ (p t)) := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨x,hx⟩ := avoid (fun c => h (Or.inl c))
  obtain ⟨y,hy⟩ := avoid (fun c => h (Or.inr c))
  apply no
  refine ⟨Fin.cases x (Fin.cases y p), fun c d hn => ?_⟩
  cases c using Fin.cases <;> cases d using Fin.cases
  · exact False.elim (hn rfl)
  · rename_i d
    cases d using Fin.cases with
    | zero => exact ab x y
    | succ t => exact hx t
  · rename_i c
    cases c using Fin.cases with
    | zero => exact rev (ab x y)
    | succ t => exact rev (hx t)
  · rename_i c d
    cases c using Fin.cases <;> cases d using Fin.cases
    · exact False.elim (hn rfl)
    · apply hy
    · apply rev; apply hy
    · exact g _ _ (fun e => hn (congrArg (fun t : Fin 3 => t.succ.succ) e))

private theorem omitColor (F : MatchingFamily 5 5 L R) (c : Fin 5) :
    ∃ p : Fin 3 → Fin 5, Good (fun t => F.edge t.succ.succ (p t)) ∧
      ¬ Cover (F.edge c) (fun t => F.edge t.succ.succ (p t)) := by
  let col : Fin 4 → Fin 5 := Fin.cases c fun t => t.succ.succ
  let G : MatchingFamily 4 5 L R := {
    edge a := F.edge (col a)
    left_inj _ := F.left_inj _
    right_inj _ := F.right_inj _ }
  obtain ⟨p,hp⟩ := Solution.ab_n4 L R G
  refine ⟨fun t => p t.succ, fun i j hn => hp _ _ (fun e => hn (Fin.succ_inj.mp e)), ?_⟩
  intro h
  obtain ⟨t,ht⟩ := h (p 0)
  exact ht (hp 0 t.succ (Fin.succ_ne_zero _).symm)

private theorem third (F : MatchingFamily 5 5 L R) (c : Fin 5) (x y : Edge L R) :
    ∃ i, Apart x (F.edge c i) ∧ Apart y (F.edge c i) := by
  let block (j : Fin 4) (i : Fin 5) : Prop := match j with
    | 0 => (F.edge c i).1 = x.1
    | 1 => (F.edge c i).2 = x.2
    | 2 => (F.edge c i).1 = y.1
    | 3 => (F.edge c i).2 = y.2
  obtain ⟨i,h⟩ := Helpers.exists_avoiding (by decide : 4 < 5) (fun i j => block j i)
    (by intro j i k h h'; match j with
        | 0 | 2 => exact Classical.byContradiction fun ne => F.left_inj _ _ _ ne (h.trans h'.symm)
        | 1 | 3 => exact Classical.byContradiction fun ne => F.right_inj _ _ _ ne (h.trans h'.symm))
  exact ⟨i,⟨fun e => h 0 e.symm, fun e => h 1 e.symm⟩, fun e => h 2 e.symm, fun e => h 3 e.symm⟩

private theorem extend (F : MatchingFamily 5 5 L R) (a b : Fin 3) (ne : a ≠ b)
    (x y : Fin 5) (h : Apart (F.edge a.succ.succ x) (F.edge b.succ.succ y)) :
    ∃ p : Fin 3 → Fin 5, p a = x ∧ p b = y ∧ Good (fun t => F.edge t.succ.succ (p t)) := by
  classical
  have extra (c : Fin 3) := third F c.succ.succ (F.edge a.succ.succ x) (F.edge b.succ.succ y)
  let p c := if c = a then x else if c = b then y else (extra c).choose
  refine ⟨p,by simp [p],by simp [p,ne.symm],?_⟩
  intro c d cd
  have cases3 (i j k l : Fin 3) : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l := by omega
  have := cases3 a b c d
  have xc := (extra c).choose_spec
  have xd := (extra d).choose_spec
  by_cases ca : c = a <;> by_cases cb : c = b <;> by_cases da : d = a <;> by_cases db : d = b <;>
    subst_vars <;> simp_all [p, Apart] <;> grind

private theorem separate {a b : Fin 5 → Edge L R} (ab : ∀ i j, Apart (a i) (b j))
    {x y : Edge L R} (hx : Inside x a) (hy : Inside y b) : Apart x y := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hx
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := hy
  exact ⟨fun e => (ab i k).1 (hi.symm.trans (e.trans hk)),fun e => (ab j l).2 (hj.symm.trans (e.trans hl))⟩

private theorem own (a : Fin 5 → Edge L R) (i : Fin 5) : Inside (a i) a :=
  ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩

end AharoniBerger.SeparatedPair

namespace AharoniBerger.Solution
open SeparatedPair

/-- Two colors on disjoint vertex sets force a rainbow in any five
matchings of size five, with arbitrary multiplicities in the other colors. -/
theorem rainbow_five_of_separated {L R} (F : MatchingFamily 5 5 L R)
    (apart : ∀ i j, (F.edge 0 i).1 ≠ (F.edge 1 j).1 ∧
                    (F.edge 0 i).2 ≠ (F.edge 1 j).2) : F.HasRainbowMatching := by
  apply Classical.byContradiction
  intro no
  have inj (c : Fin 5) i j (h : i ≠ j) : Apart (F.edge c i) (F.edge c j) :=
    ⟨F.left_inj c i j h, F.right_inj c i j h⟩
  obtain ⟨p,hp,freeB⟩ := omitColor F 1
  obtain ⟨q,hq,freeA⟩ := omitColor F 0
  obtain ⟨a,_,_,ha,_⟩ := (blocking _ (inj 0) _ ((coverEither F no apart p hp).resolve_right freeB)).2
  obtain ⟨b,b',bb,hb,hb'⟩ := (blocking _ (inj 1) _ ((coverEither F no apart q hq).resolve_left freeA)).2
  have pickB : ∃ b, a ≠ b ∧ Inside (F.edge b.succ.succ (q b)) (F.edge 1) := by
    by_cases eq : a = b
    · exact ⟨b',eq ▸ bb,hb'⟩
    · exact ⟨b,eq,hb⟩
  obtain ⟨d,ne,hd⟩ := pickB
  obtain ⟨r,ra,rd,gr⟩ := extend F a d ne (p a) (q d) (separate apart ha hd)
  rcases coverEither F no apart r gr with ca | cb
  · obtain ⟨i,hi⟩ := (blocking _ (inj 0) _ ca).1 d
    apply hi
    simpa [rd] using separate apart (own _ i) hd
  · obtain ⟨i,hi⟩ := (blocking _ (inj 1) _ cb).1 a
    apply hi
    simpa [ra] using rev (separate apart ha (own _ i))

end AharoniBerger.Solution
