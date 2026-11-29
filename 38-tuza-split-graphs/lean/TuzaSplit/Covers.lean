import TuzaSplit.Defs

namespace TuzaSplit

/-- Membership in an undirected edge list, allowing either stored orientation. -/
def ContainsEdge {α : Type} (edges : List (α × α)) (u v : α) : Prop :=
  (u,v) ∈ edges ∨ (v,u) ∈ edges

private theorem contains_swap {α : Type} {s : List (α × α)} {a b : α} :
    ContainsEdge s a b → ContainsEdge s b a := Or.symm

private theorem contains_append_left {α : Type} {s : List (α × α)} (t : List (α × α))
    {a b : α} (h : ContainsEdge s a b) : ContainsEdge (s ++ t) a b := by
  simpa [ContainsEdge] using (show ((a,b) ∈ s ∨ (a,b) ∈ t) ∨ ((b,a) ∈ s ∨ (b,a) ∈ t)
    from h.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h)))

theorem hits_of_three {a b c : Fin n} {s : List (Fin n × Fin n)}
    (h : ContainsEdge s a b ∨ ContainsEdge s a c ∨ ContainsEdge s b c) :
    ∃ e ∈ s, HitsTri e (a,b,c) := by
  rcases h with (h|h)|(h|h)|(h|h) <;>
    exact ⟨_, h, by simp [HitsTri, triEdges]⟩

/-- Delete clique edges meeting every clique triangle. At each independent
vertex, select neighbors meeting every surviving edge in its neighborhood. -/
theorem cover_of_local_vertex_covers {n : Nat} (G : FinGraph n)
    (cl : Fin n → Bool) (outside : List (Fin n))
    (del : List (Fin n × Fin n)) (pick : Fin n → List (Fin n))
    (hout : ∀ x, cl x = false → x ∈ outside)
    (hind : ∀ x y, cl x = false → cl y = false → G.adj x y = false)
    (hd : ∀ e ∈ del, G.adj e.1 e.2 = true)
    (hp : ∀ x ∈ outside, ∀ y ∈ pick x, G.adj x y = true)
    (htri : ∀ a b c, cl a = true → cl b = true → cl c = true →
      G.IsTri (a,b,c) → ContainsEdge del a b ∨ ContainsEdge del a c ∨ ContainsEdge del b c)
    (hlocal : ∀ x u v, cl x = false → cl u = true → cl v = true →
      G.adj x u = true → G.adj x v = true → G.adj u v = true →
      ContainsEdge del u v ∨ u ∈ pick x ∨ v ∈ pick x) :
    G.HasTriCoverAtMost (del.length + (outside.map (fun x => (pick x).length)).sum) := by
  let spokes := outside.flatMap (fun x => (pick x).map (fun y => (x,y)))
  let s := del ++ spokes
  refine ⟨s, ?_, ?_, ?_⟩
  · simp [s, spokes, List.length_flatMap]
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact hd e h
    · obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact hp x hx y hy
  · have liftEdge {u v} := @contains_append_left _ del spokes u v
    have localEdge (x u v) (hx : cl x = false) (hu : cl u = true) (hv : cl v = true)
        (xu : G.adj x u = true) (xv : G.adj x v = true) (uv : G.adj u v = true) :
        ContainsEdge s u v ∨ ContainsEdge s x u ∨ ContainsEdge s x v := by
      have addSpoke (y) (hy : y ∈ pick x) : ContainsEdge s x y :=
        Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨x, hout x hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩))
      exact (hlocal x u v hx hu hv xu xv uv).imp liftEdge (Or.imp (addSpoke _) (addSpoke _))
    intro ⟨a,b,c⟩ ht
    have ⟨_, _, hab, hbc, hac⟩ := ht
    apply hits_of_three
    cases ha : cl a <;> cases hb : cl b <;> cases hc : cl c
    all_goals first
      | exact False.elim (by grind)
      | skip
    · exact (localEdge a b c ha hb hc hab hac hbc).elim
        (fun h => .inr (.inr h)) (Or.imp_right Or.inl)
    · rw [G.symm a b] at hab
      rcases localEdge b a c hb ha hc hab hbc hac with h|h|h
      · exact .inr (.inl h)
      · exact .inl (contains_swap h)
      · exact .inr (.inr h)
    · rw [G.symm a c] at hac
      rw [G.symm b c] at hbc
      exact (localEdge c a b hc ha hb hac hbc hab).imp_right
        (Or.imp contains_swap contains_swap)
    · exact (htri a b c ha hb hc ht).imp liftEdge (Or.imp liftEdge liftEdge)

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairs xs

/-- Number of unordered pairs among distinct positions. -/
def chooseTwo : Nat → Nat
  | 0 => 0
  | k + 1 => k + chooseTwo k

theorem pairs_length {α : Type} (xs : List α) :
    (pairs xs).length = chooseTwo xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairs, ih, chooseTwo]

theorem pairs_contains {α : Type} {x y : α} (xs : List α)
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) : ContainsEdge (pairs xs) x y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|hxt
    · have hy' : y ∈ xs := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨y, hy', rfl⟩))
    rcases List.mem_cons.mp hy with rfl|hy
    · exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨x, hxt, rfl⟩))
    exact (ih hxt hy).imp (List.mem_append_right _) (List.mem_append_right _)

/-- The internal edges of two vertex lists, with both orientations accepted. -/
theorem internal_edges (G : FinGraph n) (A B : List (Fin n)) :
    ∃ del : List (Fin n × Fin n), del.length ≤ chooseTwo A.length + chooseTwo B.length ∧
      (∀ e ∈ del, G.adj e.1 e.2 = true) ∧
      ∀ {x y}, G.adj x y = true → ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) →
        ContainsEdge del x y := by
  let raw := pairs A ++ pairs B
  let del := raw.filter (fun e => G.adj e.1 e.2)
  have kept {x y} (h : ContainsEdge raw x y) (adj : G.adj x y = true) :
      ContainsEdge del x y := by
    rcases h with h|h
    · exact .inl (List.mem_filter.mpr ⟨h, adj⟩)
    · exact .inr (List.mem_filter.mpr ⟨h, (G.symm y x).trans adj⟩)
  have together {x y} (adj : G.adj x y = true)
      (h : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) : ContainsEdge del x y := by
    have ne : x ≠ y := by intro he; subst y; simp [G.loopless] at adj
    apply kept (adj := adj)
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact contains_append_left _ (pairs_contains A hx hy ne)
    · exact (pairs_contains B hx hy ne).imp (List.mem_append_right _) (List.mem_append_right _)
  refine ⟨del, ?_, fun _ he => (List.mem_filter.mp he).2, @together⟩
  calc del.length ≤ raw.length := List.length_filter_le ..
       _ = _ := by simp [raw, pairs_length]

/-- A two-part clique cover. The last summand counts the smaller of the
two sets of neighbors of each independent vertex. -/
theorem bipartition_cover_bound {n : Nat} (G : FinGraph n)
    (cl : Fin n → Bool) (A B outside : List (Fin n))
    (parts : ∀ x, cl x = true → x ∈ A ∨ x ∈ B)
    (hout : ∀ x, cl x = false → x ∈ outside)
    (hind : ∀ x y, cl x = false → cl y = false → G.adj x y = false) :
    G.HasTriCoverAtMost (chooseTwo A.length + chooseTwo B.length +
      (outside.map (fun x => min (A.filter (G.adj x)).length (B.filter (G.adj x)).length)).sum) := by
  obtain ⟨del,hlen,hd,together⟩ := internal_edges G A B
  let pick := fun x => if (A.filter (G.adj x)).length ≤ (B.filter (G.adj x)).length then
                         A.filter (G.adj x) else B.filter (G.adj x)
  have hp x : (pick x).length =
      min (A.filter (G.adj x)).length (B.filter (G.adj x)).length := by
    dsimp [pick]
    split <;> omega
  have bound := cover_of_local_vertex_covers G cl outside del pick hout hind
    hd (by
      intro x _ y hy
      dsimp [pick] at hy
      split at hy <;> exact (List.mem_filter.mp hy).2) (by
      intro a b c ha hb hc ht
      have ⟨_,_,ab,bc,ac⟩ := ht
      rcases parts a ha with ha|ha <;> rcases parts b hb with hb|hb <;>
        rcases parts c hc with hc|hc <;> solve
        | exact .inl (together ab (by solve | exact .inl ⟨‹_›,‹_›⟩ | exact .inr ⟨‹_›,‹_›⟩))
        | exact .inr (.inl (together ac (by solve | exact .inl ⟨‹_›,‹_›⟩ | exact .inr ⟨‹_›,‹_›⟩)))
        | exact .inr (.inr (together bc (by solve | exact .inl ⟨‹_›,‹_›⟩ | exact .inr ⟨‹_›,‹_›⟩)))) (by
      intro x u v _ hu hv xu xv uv
      rcases parts u hu with hu|hu <;> rcases parts v hv with hv|hv
      · exact .inl (together uv (.inl ⟨hu,hv⟩))
      · right; dsimp [pick]; split
        · exact .inl (List.mem_filter.mpr ⟨hu,xu⟩)
        · exact .inr (List.mem_filter.mpr ⟨hv,xv⟩)
      · right; dsimp [pick]; split
        · exact .inr (List.mem_filter.mpr ⟨hv,xv⟩)
        · exact .inl (List.mem_filter.mpr ⟨hu,xu⟩)
      · exact .inl (together uv (.inr ⟨hu,hv⟩)))
  obtain ⟨s, hs, h⟩ := bound
  refine ⟨s, Nat.le_trans hs ?_, h⟩
  simp only [hp]
  apply Nat.add_le_add_right
  exact hlen

end TuzaSplit
