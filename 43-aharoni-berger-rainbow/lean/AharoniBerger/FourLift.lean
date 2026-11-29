import AharoniBerger.Global

namespace AharoniBerger.FourLift

private abbrev apart {L R : Nat} (a b : Fin L × Fin R) :=
  a.1 ≠ b.1 ∧ a.2 ≠ b.2

private abbrev selection {L R k : Nat} (f : Fin k → Fin L × Fin R) :=
  ∀ i j, i ≠ j → apart (f i) (f j)

private abbrev triple {L R k : Nat}
    (f g : Fin 3 → Fin L × Fin R) (q : Fin k → Fin L × Fin R) :=
  ∃ i j t, apart (f i) (g j) ∧ apart (f i) (q t) ∧ apart (g j) (q t)

private abbrev slots {L R : Nat} (F : MatchingFamily 4 5 L R)
    (c : Fin 4) (e : Fin L × Fin R) (k : Nat) :=
  ∃ s : Fin k → Fin 5, (∀ a b, a ≠ b → s a ≠ s b) ∧
    ∀ i, apart e (F.edge c (s i))

private theorem selected {L R k : Nat} (F : MatchingFamily 4 5 L R) (c : Fin 4)
    (s : Fin k → Fin 5) (hs : ∀ a b, a ≠ b → s a ≠ s b) :
    selection (fun i => F.edge c (s i)) :=
  fun i j h => ⟨F.left_inj _ _ _ (hs i j h), F.right_inj _ _ _ (hs i j h)⟩

private theorem allFour : ∀ (a b c d : Fin 4),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := by decide

private theorem otherTwo : ∀ (a d : Fin 4), a ≠ d →
    ∃ b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by decide

private theorem assemble {L R : Nat} (F : MatchingFamily 4 5 L R)
    (a b c d : Fin 4) (x y z t : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hxy : apart (F.edge a x) (F.edge b y))
    (hxz : apart (F.edge a x) (F.edge c z))
    (hxt : apart (F.edge a x) (F.edge d t))
    (hyz : apart (F.edge b y) (F.edge c z))
    (hyt : apart (F.edge b y) (F.edge d t))
    (hzt : apart (F.edge c z) (F.edge d t)) : F.HasRainbowMatching := by
  let pick := fun i : Fin 4 => if i = a then x else if i = b then y else if i = c then z else t
  have ha : pick a = x := by simp [pick]
  have hb : pick b = y := by simp [pick, Ne.symm hab]
  have hc : pick c = z := by simp [pick, Ne.symm hac, Ne.symm hbc]
  have hd : pick d = t := by simp [pick, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  have exhaustive (i : Fin 4) : i = a ∨ i = b ∨ i = c ∨ i = d := allFour a b c d hab hac had hbc hbd hcd i
  refine ⟨pick, ?_⟩
  intro i j ne
  rcases exhaustive i with rfl | rfl | rfl | rfl <;>
    rcases exhaustive j with rfl | rfl | rfl | rfl <;>
    simp only [ha, hb, hc, hd] <;> grind only

/-- Fix one edge. The other three colours either remain simple triples, or a
parallel copy of the fixed edge leaves four choices in its colour. -/
theorem lift {L R : Nat} (F : MatchingFamily 4 5 L R)
    (threeSimple : ∀ (a b c : Fin 3 → Fin L × Fin R),
      selection a → selection b → selection c →
      (∀ i j, a i ≠ b j) → (∀ i j, a i ≠ c j) → (∀ i j, b i ≠ c j) → triple a b c)
    (threeFour : ∀ (a b : Fin 3 → Fin L × Fin R) (c : Fin 4 → Fin L × Fin R),
      selection a → selection b → selection c → triple a b c)
    (keepThree : ∀ c e, slots F c e 3)
    (keepFour : ∀ c i, slots F c (F.edge c i) 4) : F.HasRainbowMatching := by
  classical
  by_cases simple : F.IsSimple
  · obtain ⟨s, hs, ds⟩ := keepThree 1 (F.edge 0 0)
    obtain ⟨t, ht, dt⟩ := keepThree 2 (F.edge 0 0)
    obtain ⟨u, hu, du⟩ := keepThree 3 (F.edge 0 0)
    obtain ⟨i, j, k, hij, hik, hjk⟩ := threeSimple _ _ _
      (selected F 1 s hs) (selected F 2 t ht) (selected F 3 u hu)
      (fun i j => simple 1 2 (s i) (t j) (by decide))
      (fun i j => simple 1 3 (s i) (u j) (by decide))
      (fun i j => simple 2 3 (t i) (u j) (by decide))
    exact assemble F 0 1 2 3 0 (s i) (t j) (u k)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (ds i) (dt j) (du k) hij hik hjk
  · unfold MatchingFamily.IsSimple at simple
    simp only [Classical.not_forall, Decidable.not_not] at simple
    obtain ⟨a, d, x, w, had, eq⟩ := simple
    obtain ⟨b, c, hab, hac, hbc, hbd, hcd⟩ := otherTwo a d had
    obtain ⟨s, hs, ds⟩ := keepThree b (F.edge a x)
    obtain ⟨t, ht, dt⟩ := keepThree c (F.edge a x)
    obtain ⟨u, hu, du⟩ := keepFour d w
    obtain ⟨i, j, k, hij, hik, hjk⟩ := threeFour _ _ _
      (selected F b s hs) (selected F c t ht) (selected F d u hu)
    exact assemble F a b c d x (s i) (t j) (u k)
      hab hac had hbc hbd hcd (ds i) (dt j) (eq ▸ du k) hij hik hjk

private def rows {L R : Nat} (a b c : Fin 3 → Fin L × Fin R)
    (ha : selection a) (hb : selection b) (hc : selection c) : MatchingFamily 3 3 L R where
  edge t := match t with | 0 => a | 1 => b | 2 => c
  left_inj t i j h := match t with
    | 0 => (ha i j h).1 | 1 => (hb i j h).1 | 2 => (hc i j h).1
  right_inj t i j h := match t with
    | 0 => (ha i j h).2 | 1 => (hb i j h).2 | 2 => (hc i j h).2

private theorem fromRows {L R : Nat} {a b c : Fin 3 → Fin L × Fin R}
    (ha : selection a) (hb : selection b) (hc : selection c)
    (rainbow : (rows a b c ha hb hc).HasRainbowMatching) : triple a b c := by
  obtain ⟨p, hp⟩ := rainbow
  exact ⟨p 0, p 1, p 2, hp 0 1 (by decide), hp 0 2 (by decide), hp 1 2 (by decide)⟩

theorem simpleOfSimple {L R : Nat}
    (rainbow : AharoniBergerSimpleAt 3 3) (a b c : Fin 3 → Fin L × Fin R)
    (ha : selection a) (hb : selection b) (hc : selection c)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i j, a i ≠ c j) (hbc : ∀ i j, b i ≠ c j) :
    triple a b c := by
  apply fromRows ha hb hc
  apply rainbow
  intro x y i j h
  revert h
  match x, y with
  | 0,0 | 1,1 | 2,2 => simp
  | 0,1 => exact fun _ => hab i j
  | 0,2 => exact fun _ => hac i j
  | 1,2 => exact fun _ => hbc i j
  | 1,0 => exact fun _ => (hab j i).symm
  | 2,0 => exact fun _ => (hac j i).symm
  | 2,1 => exact fun _ => (hbc j i).symm

private theorem inTriple (i : Fin 4) :
    ∃ (s : Fin 3 → Fin 4) (j : Fin 3), Function.Injective s ∧ s j = i := by
  match i with
  | 0 => exact ⟨Fin.castSucc, 0, (fun {_ _} h => Fin.castSucc_inj.mp h), rfl⟩
  | 1 => exact ⟨Fin.castSucc, 1, (fun {_ _} h => Fin.castSucc_inj.mp h), rfl⟩
  | 2 => exact ⟨Fin.castSucc, 2, (fun {_ _} h => Fin.castSucc_inj.mp h), rfl⟩
  | 3 => exact ⟨Fin.succ, 2, (fun {_ _} h => Fin.succ_inj.mp h), rfl⟩

/-- In a bad triple of sizes 3,3,4, restrict the last colour in every possible
way to three edges. If every obstruction on triples has common left support,
all four left endpoints must occur among three vertices. -/
theorem fourOfSupports {L R : Nat} (support : ∀ F : MatchingFamily 3 3 L R,
    ¬ F.HasRainbowMatching → ∀ j, ∃ i, (F.edge 0 i).1 = (F.edge 2 j).1)
    (a b : Fin 3 → Fin L × Fin R) (c : Fin 4 → Fin L × Fin R)
    (ha : selection a) (hb : selection b) (hc : selection c) : triple a b c := by
  classical
  apply Classical.byContradiction
  intro no
  have cover (t : Fin 4) : ∃ i, (a i).1 = (c t).1 := by
    obtain ⟨s, j, hs, rfl⟩ := inTriple t
    have hcs : selection (fun k => c (s k)) :=
      fun i j h => hc _ _ (fun e => h (hs e))
    let F := rows a b (fun k => c (s k)) ha hb hcs
    apply support F _ j
    intro rainbow
    obtain ⟨i, k, u, h₁, h₂, h₃⟩ := fromRows ha hb hcs rainbow
    exact no ⟨i, k, s u, h₁, h₂, h₃⟩
  let f (i : Fin 4) := (cover i).choose
  have inj : Function.Injective f := by
    intro i j h
    apply Classical.byContradiction
    intro ne
    exact (hc i j ne).1 (((cover i).choose_spec).symm.trans
      ((congrArg (fun k => (a k).1) h).trans (cover j).choose_spec))
  have := Helpers.fin_le_of_injective f inj
  omega

end AharoniBerger.FourLift
