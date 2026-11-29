import LinearArboricity.Sparse

namespace LinearArboricity.Solution

private inductive WalkTo {α : Type} (step : α → α → Prop) (start : α) : α → Prop where
  | refl : WalkTo step start start
  | next {u v} : WalkTo step start u → step u v → WalkTo step start v

private def interchange {α} [DecidableEq α] (a b x : α) :=
  if x = a then b else if x = b then a else x

/-- In a bipartite graph, interchanging two colors along the alternating
component at one end of a missing edge makes a common color available. -/
private theorem commonMissing {n d} (H : SimpleGraph n) (side : Fin n → Bool)
    (bip : ∀ u v, H.adj u v → side u ≠ side v)
    (a b : Fin n) (opposite : side a ≠ side b)
    (col : Fin n → Fin n → Fin d) (sym : ∀ u v, col u v = col v u)
    (proper : ∀ u v w, H.adj u v → H.adj u w → v ≠ w → col u v ≠ col u w)
    (p q : Fin d) (ma : ∀ z, H.adj a z → col a z ≠ p)
    (mb : ∀ z, H.adj b z → col b z ≠ q) :
    ∃ f : Fin n → Fin n → Fin d, (∀ u v, f u v = f v u) ∧
      (∀ u v w, H.adj u v → H.adj u w → v ≠ w → f u v ≠ f u w) ∧
      (∀ z, H.adj a z → f a z ≠ q) ∧ (∀ z, H.adj b z → f b z ≠ q) := by
  classical
  let out u := if side u = side a then q else p
  let step u v := H.adj u v ∧ col u v = out u
  let R := WalkTo step a
  have sideFlip u v (h : H.adj u v) : (side u = side a) ↔ side v ≠ side a := by
    exact (by decide : ∀ i j k : Bool, i ≠ j → (i = k ↔ j ≠ k)) _ _ _ (bip _ _ h)
  have same u w v (hu : H.adj u v) (hw : H.adj w v) : out u = out w := by
    simp only [out, sideFlip _ _ hu, sideFlip _ _ hw]
  have backwards u v (rv : R v) (s : step u v) : R u := by
    cases rv with
    | refl =>
      obtain ⟨hu,ec⟩ := s
      have different := bip _ _ hu
      exact False.elim (ma _ (H.symm _ _ hu) (by rw [sym]; simpa [out,different] using ec))
    | @next w _ prev sw =>
      obtain ⟨hu,eu⟩ := s
      obtain ⟨hw,ew⟩ := sw
      by_cases e : u = w
      · exact e ▸ prev
      · exact False.elim (proper _ _ _ (H.symm _ _ hu) (H.symm _ _ hw) e
          ((sym _ _).trans (eu.trans ((same _ _ _ hu hw).trans (ew.symm.trans (sym _ _))))))
  have closed u v (h : H.adj u v) (colored : col u v = p ∨ col u v = q) : R u → R v := by
    intro ru
    have flip := sideFlip _ _ h
    have orient : step u v ∨ step v u := by
      dsimp [step,out]
      have hv := H.symm _ _ h
      grind
    rcases orient with s | s
    · exact .next ru s
    · exact backwards _ _ ru s
  have rb : ¬ R b := by
    intro r
    cases r with
    | refl => exact opposite rfl
    | @next w _ _ sw =>
      obtain ⟨hw,ew⟩ := sw
      have eq := (sideFlip _ _ hw).mpr (Ne.symm opposite)
      exact mb _ (H.symm _ _ hw) (by rw [sym]; simpa [out,eq] using ew)
  let f u v := if R u ∧ R v then interchange p q (col u v) else col u v
  have localEq u v (h : H.adj u v) :
      f u v = if R u then interchange p q (col u v) else col u v := by
    have := closed _ _ h
    simp only [f,interchange]
    grind
  refine ⟨f, fun u v => by simp only [f, and_comm, sym u v], ?_, ?_, ?_⟩
  · intro u v w hv hw ne
    rw [localEq _ _ hv, localEq _ _ hw]
    have := proper _ _ _ hv hw ne
    unfold interchange
    grind
  · intro z hz
    rw [localEq _ _ hz, ite_eq_left (show R a from .refl)]
    have := ma _ hz
    unfold interchange
    grind
  · intro z hz
    simpa only [localEq _ _ hz, ite_eq_right rb] using mb _ hz

/-- König's line coloring theorem with the positive palette required by the
total coloring function in the frozen definition. -/
theorem bipartite_edgeColorable {n d} (G : SimpleGraph n) (pos : 0 < d)
    (deg : DegreeAtMost G d) (bip : Bipartite G) : EdgeColorable G d := by
  classical
  obtain ⟨side,hs⟩ := bip
  let all := (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u,v)
  suffices go : ∀ (E : List (Fin n × Fin n)) (H : SimpleGraph n),
      (∀ u v, H.adj u v → G.adj u v) → (∀ u v, H.adj u v → (u,v) ∈ E) → EdgeColorable H d by
    exact go all G (fun _ _ h => h) (by simp [all])
  intro E
  induction E with
  | nil =>
    intro H _ cov
    exact ⟨fun _ _ => ⟨0,pos⟩,by simp,by intro u v w h; cases cov _ _ h⟩
  | cons e E ih =>
    intro H sub cov
    obtain ⟨a,b⟩ := e
    by_cases ab : H.adj a b
    · let pair (x y : Fin n) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)
      let D : SimpleGraph n := {
        adj x y := H.adj x y ∧ ¬ pair x y
        symm := by unfold pair; grind [H.symm]
        loopless := fun v h => H.loopless v h.1 }
      obtain ⟨col,sym,proper⟩ := ih D (fun _ _ h => sub _ _ h.1) (by
        intro x y h
        apply (List.mem_cons.mp (cov _ _ h.1)).resolve_left
        rintro ⟨⟩
        exact h.2 (Or.inl ⟨rfl,rfl⟩))
      have missing (v z) (vz : H.adj v z) (gone : ¬ D.adj v z) :
          ∃ c : Fin d, ∀ w, D.adj v w → col v w ≠ c := by
        obtain ⟨L,len,cover⟩ := deg v
        let N := neighbors D v
        have spec x : x ∈ N ↔ D.adj v x := by simp [N, neighbors]
        have nd : N.Nodup := (List.nodup_finRange n).filter _
        have le := (List.nodup_cons.mpr (And.intro (fun h => gone ((spec _).mp h)) nd)).length_le_of_subset
          (l₂ := L) (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | h
            · exact cover _ (sub _ _ vz)
            · exact cover _ (sub _ _ ((spec _).mp h).1))
        apply Classical.byContradiction
        intro no
        have incl : List.finRange d ⊆ N.map (col v) := by
          intro c _
          apply Classical.byContradiction
          intro absent
          exact no ⟨c,fun w hw eq => absent (List.mem_map.mpr ⟨w,(spec _).mpr hw,eq⟩)⟩
        have := (List.nodup_finRange d).length_le_of_subset incl
        simp at le this
        omega
      obtain ⟨p,mp⟩ := missing a b ab (fun h => h.2 (Or.inl ⟨rfl,rfl⟩))
      obtain ⟨q,mq⟩ := missing b a (H.symm _ _ ab) (fun h => h.2 (Or.inr ⟨rfl,rfl⟩))
      obtain ⟨f,sf,pf,fa,fb⟩ := commonMissing D side (fun _ _ h => hs _ _ (sub _ _ h.1))
        a b (hs _ _ (sub _ _ ab)) col sym proper p q mp mq
      refine ⟨fun x y => if pair x y then q else f x y, ?_, ?_⟩
      · intro x y
        dsimp only [pair]
        rw [sf x y]
        grind
      · intro x y z hy hz ne
        have dy : ¬ pair x y → D.adj x y := fun h => ⟨hy,h⟩
        have dz : ¬ pair x z → D.adj x z := fun h => ⟨hz,h⟩
        by_cases h : pair x y <;> by_cases k : pair x z <;> simp only [h,k,ite_true,ite_false]
        · unfold pair at h k; grind
        · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Ne.symm (fa _ (dz k))
          · exact Ne.symm (fb _ (dz k))
        · rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact fa _ (dy h)
          · exact fb _ (dy h)
        · exact pf _ _ _ (dy h) (dz k) ne
    · exact ih H sub (by
        intro x y h
        apply (List.mem_cons.mp (cov _ _ h)).resolve_left
        rintro ⟨⟩
        exact ab h)

end LinearArboricity.Solution
