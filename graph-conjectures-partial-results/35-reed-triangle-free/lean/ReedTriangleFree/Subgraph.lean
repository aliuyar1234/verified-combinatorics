import ReedTriangleFree.Critical

namespace ReedTriangleFree.FinGraph
variable {n d k : Nat} {G H : FinGraph n}

private theorem sum_strict {α : Type} (xs : List α) (f g : α → Nat)
    (le : ∀ u, f u ≤ g u) (lt : ∃ u ∈ xs, f u < g u) : (xs.map f).sum < (xs.map g).sum := by
  have weak (ys : List α) : (ys.map f).sum ≤ (ys.map g).sum := by
    induction ys with
    | nil => simp
    | cons u us ih => simpa using Nat.add_le_add (le u) ih
  induction xs with
  | nil => simp at lt
  | cons u us ih =>
    obtain ⟨v, hv, strict⟩ := lt
    rcases List.mem_cons.mp hv with eq|mem
    · subst v
      simpa using Nat.add_lt_add_of_lt_of_le strict (weak us)
    · simpa using Nat.add_lt_add_of_le_of_lt (le u) (ih ⟨v,mem,strict⟩)

/-- Every proper spanning subgraph is colorable; vertex-deleted subgraphs are
covered by the smaller-order clause of minimality. -/
theorem MinimalCounterexample.color_subgraph (h : G.MinimalCounterexample d k)
    (sub : ∀ u v, H.adj u v = true → G.adj u v = true)
    (omitted : ∃ u v, G.adj u v = true ∧ H.adj u v = false) : H.Colorable k := by
  have rows (u : Fin n) : (List.finRange n).filter (H.adj u) =
      ((List.finRange n).filter (G.adj u)).filter (H.adj u) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    cases e : H.adj u v <;> simp_all
  have le (u) : H.deg u ≤ G.deg u := by
    unfold deg; rw [rows]
    apply List.length_filter_le
  apply h.sparser H
  · apply sum_strict _ _ _ le
    obtain ⟨u,v,eg,eh⟩ := omitted
    refine ⟨u,List.mem_finRange u,?_⟩
    unfold deg
    rw [rows]
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨v,by simp [eg],by simp [eh]⟩
  · intro u v w huv hvw
    have eg := h.triangleFree _ _ _ (sub _ _ huv) (sub _ _ hvw)
    cases e : H.adj u w
    · rfl
    · exact (sub u w e).symm.trans eg
  · exact fun u => Nat.le_trans (le u) (h.degreeBound u)

/-- A walk using only vertices on which the selector is true. -/
inductive WalkOn (G : FinGraph n) (s : Fin n → Bool) (x : Fin n) : Fin n → Prop
  | start : s x = true → WalkOn G s x x
  | step {u v} : WalkOn G s x u → G.adj u v = true → s v = true → WalkOn G s x v

/-- Any two remaining vertices are connected after deleting at most one vertex. -/
theorem VertexCritical.connected_after_deletion (h : G.VertexCritical k) (hk : 0 < k)
    (s : Fin n → Bool) (p x y : Fin n) (only : ∀ w, s w = false → w = p)
    (sx : s x = true) (sy : s y = true) : WalkOn G s x y := by
  classical
  apply Classical.byContradiction
  intro no
  let R := WalkOn G s x
  let a := fun w => decide (R w ∨ s w = false)
  let b := fun w => decide (¬ R w ∨ s w = false)
  have rx : R x := .start sx
  have cover (u v) (e : G.adj u v = true) :
      (a u = true ∧ a v = true) ∨ (b u = true ∧ b v = true) := by
    simp only [a,b,decide_eq_true_eq]
    by_cases ru : R u <;> by_cases rv : R v
    · exact Or.inl ⟨.inl ru,.inl rv⟩
    · cases sv : s v with
      | false => exact Or.inl ⟨.inl ru,.inr rfl⟩
      | true => exact False.elim (rv (.step ru e sv))
    · cases su : s u with
      | false => exact Or.inl ⟨.inr rfl,.inl rv⟩
      | true => exact False.elim (ru (.step rv ((G.symm _ _).trans e) su))
    · exact Or.inr ⟨.inl ru,.inl rv⟩
  obtain ⟨w,aw,bw,ne⟩ := h.no_small_separator hk a b
    ⟨y, by simp [a,R,no,sy]⟩ ⟨x, by simp [b,rx,sx]⟩ cover p
  have active : s w = true := by cases e : s w <;> first | rfl | exact False.elim (ne (only w e))
  simp_all [a,b]

theorem VertexCritical.one_more_color (h : G.VertexCritical k) (hk : 0 < k) :
    G.Colorable (k+1) := by
  cases n with
  | zero => exact ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩
  | succ n =>
    let v : Fin (n+1) := 0
    let s := fun u => decide (u ≠ v)
    apply G.extend_independent (h.color_on hk s ⟨v,by simp [s]⟩)
    intro u w su sw
    simp [s] at su sw
    simp [su,sw,G.loopless]

end ReedTriangleFree.FinGraph
