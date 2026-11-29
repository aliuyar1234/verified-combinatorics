import AharoniBerger.CoverTransport
import AharoniBerger.SixResults
import AharoniBerger.Four

namespace AharoniBerger.CoverReduction
open CoverCert CoverAnchors CoverOrbit

private def natEdge (e : Fin L × Fin R) : Edge := (e.1.val,e.2.val)

private theorem natEdge_inj : Function.Injective (@natEdge L R) := fun {_ _} eq =>
  Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

private def indexed (sz : Fin n → Nat) (σ : Fin n → Fin n) (si : Function.Injective σ)
    (e : (c : Fin n) → Fin (sz c) → Fin L × Fin R)
    (match' : ∀ c i j, i ≠ j → (e c i).1 ≠ (e c j).1 ∧ (e c i).2 ≠ (e c j).2)
    (simple : b = true → ∀ c d i j, c ≠ d → e c i ≠ e d j)
    (lo : ∀ c, w ≤ sz c) : Family n w b where
  width c := sz (σ c)
  lower c := lo (σ c)
  edge c i := natEdge (e (σ c) i)
  li _ := fun {_ _} eq => Classical.byContradiction fun ne => (match' _ _ _ ne).1 (Fin.ext eq)
  ri _ := fun {_ _} eq => Classical.byContradiction fun ne => (match' _ _ _ ne).2 (Fin.ext eq)
  disjoint hb _ _ _ _ ne eq := simple hb _ _ _ _ (fun h => ne (si h)) (natEdge_inj eq)

private theorem original {sz : Fin n → Nat} {σ : Fin n → Fin n} {si : Function.Injective σ}
    {e : (c : Fin n) → Fin (sz c) → Fin L × Fin R} {match' simple lo}
    (win : Win (indexed (w := w) (b := b) sz σ si e match' simple lo).model) :
    ∃ p : (c : Fin n) → Fin (sz c), ∀ i j, i ≠ j →
      (e i (p i)).1 ≠ (e j (p j)).1 ∧ (e i (p i)).2 ≠ (e j (p j)).2 := by
  obtain ⟨p,hp⟩ := Family.picks _ win
  let u c := (SixBoard.onto σ si c).choose
  have hu c : σ (u c) = c := (SixBoard.onto σ si c).choose_spec
  let selected c := e (σ (u c)) (p (u c))
  have hit c : ∃ i, e c i = selected c := by
    unfold selected
    generalize hj : u c = j
    have eq := hj ▸ hu c
    change σ j = c at eq
    cases eq
    exact ⟨_,rfl⟩
  refine ⟨fun c => (hit c).choose,fun i j ne => ?_⟩
  rw [(hit i).choose_spec,(hit j).choose_spec]
  have hne : u i ≠ u j := fun eq => ne ((hu i).symm.trans ((congrArg σ eq).trans (hu j)))
  obtain ⟨hl,hr⟩ := hp (u i) (u j) hne
  exact ⟨fun eq => hl (congrArg Fin.val eq),fun eq => hr (congrArg Fin.val eq)⟩

private def swap (d i : Fin 5) : Fin 5 := if i = 4 then d else if i = d then 4 else i

private theorem si (d : Fin 5) : Function.Injective (swap d) := by intro i j h; grind [swap]

private theorem last (d : Fin 5) : swap d 4 = d := by simp [swap]

private theorem short (d : Fin 5) (i : Fin 4) : swap d i.castSucc ≠ d := by
  intro eq
  have h := si d (eq.trans (last d).symm)
  have := congrArg Fin.val h
  simp at this
  omega

theorem mixed_of_catalog (cl : Classifies cat 4 6 true) (solved : Solved 4 6 5 true cat) :
    SixMixed.SimpleMixed := by
  intro L R d e matching simple
  let σ := swap d
  let F := indexed (w := 5) (b := true) (SixMixed.Width d) σ (si d) e matching (fun _ => simple)
    (fun c => by unfold SixMixed.Width; split <;> decide)
  let take (i : Fin 4) : Fin 5 → Fin (SixMixed.Width d (σ i.castSucc)) :=
    Fin.cast (by simp [SixMixed.Width,σ,Ne.symm (short d i)])
  let diag : Fin 6 → Fin (SixMixed.Width d (σ 4)) := Fin.cast (by simp [σ,last,SixMixed.Width])
  have di : Function.Injective diag := fun {_ _} eq =>
    Fin.ext (congrArg (fun j : Fin (SixMixed.Width d (σ 4)) => j.val) eq)
  have ti (c : Fin 4) : Function.Injective (take c) :=
    fun {_ _} eq => Fin.ext (congrArg (fun j : Fin (SixMixed.Width d (σ c.castSucc)) => j.val) eq)
  let G : MatchingFamily 4 5 L R := {
    edge c i := e (σ c.castSucc) (take c i)
    left_inj c i j ne := (matching _ _ _ (fun eq => ne (ti c eq))).1
    right_inj c i j ne := (matching _ _ _ (fun eq => ne (ti c eq))).2 }
  obtain ⟨p,hp⟩ := Solution.ab_n4 _ _ G
  let A : Anchor 4 6 := {
    a c := F.edge c.castSucc (take c (p c))
    d j := F.edge 4 (diag j)
    al := fun {_ _} eq => Classical.byContradiction fun ne => (hp _ _ ne).1 (Fin.ext eq)
    ar := fun {_ _} eq => Classical.byContradiction fun ne => (hp _ _ ne).2 (Fin.ext eq)
    dl := fun {_ _} eq => di (F.li _ eq)
    dr := fun {_ _} eq => di (F.ri _ eq) }
  have mode : Mode true A := by
    intro i j eq
    exact F.disjoint rfl i.castSucc 4 _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega) eq
  exact original (anchored F.model A (fun i => ⟨i.castSucc.isLt,_,rfl⟩)
    (fun j => ⟨by decide,diag j,rfl⟩) mode cl solved)

private def rotate : Fin 6 → Fin 6 := Fin.lastCases 0 Fin.succ
private theorem rotate_inj : Function.Injective rotate := by
  have h : ∀ i j : Fin 6, rotate i = rotate j → i = j := by decide
  exact fun {_ _} => h _ _

theorem offboard_of_catalog (cl : Classifies cat 5 7 false) (solved : Solved 5 7 7 false cat) :
    SixOffboard.Anchored := by
  intro L R G p hp off
  let F := indexed (w := 7) (b := false) (fun _ : Fin 6 => 7) rotate rotate_inj G.edge
    (fun c i j ne => ⟨G.left_inj c i j ne,G.right_inj c i j ne⟩) (by simp) (fun _ => Nat.le_refl _)
  let A : Anchor 5 7 := {
    a c := natEdge (G.edge c.succ (p c))
    d i := natEdge (G.edge 0 i)
    al := fun {_ _} eq => Classical.byContradiction fun ne => (hp _ _ ne).1 (Fin.ext eq)
    ar := fun {_ _} eq => Classical.byContradiction fun ne => (hp _ _ ne).2 (Fin.ext eq)
    dl := fun {_ _} eq => Classical.byContradiction fun ne => G.left_inj 0 _ _ ne (Fin.ext eq)
    dr := fun {_ _} eq => Classical.byContradiction fun ne => G.right_inj 0 _ _ ne (Fin.ext eq) }
  have mode : Mode false A := by
    classical
    obtain ⟨i,h⟩ := off
    refine ⟨i,?_⟩
    by_cases l : ∃ j, (G.edge i.succ (p i)).1 = (G.edge 0 j).1
    · exact Or.inr (fun j eq => h ⟨l,⟨j,Fin.ext eq⟩⟩)
    · exact Or.inl (fun j eq => l ⟨j,Fin.ext eq⟩)
  apply original (σ := rotate) (si := rotate_inj) (w := 7) (b := false)
    (match' := fun c i j ne => ⟨G.left_inj c i j ne,G.right_inj c i j ne⟩)
    (simple := by simp) (lo := fun _ => Nat.le_refl _)
  apply anchored F.model A _ _ mode cl solved
  · intro i
    refine ⟨i.castSucc.isLt,p i,?_⟩
    change natEdge (G.edge (rotate i.castSucc) (p i)) = _
    simp [rotate,A]
  · intro j
    exact ⟨by decide,j,rfl⟩

end AharoniBerger.CoverReduction
