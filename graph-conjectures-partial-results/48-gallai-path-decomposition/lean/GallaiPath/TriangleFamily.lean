import GallaiPath.Absorption

namespace GallaiPath.Solution

/-- A triangle with three distinct labeled vertices. -/
structure Triangle (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a

namespace Triangle

def edge {n} (t : Triangle n) := TriangleEdge t.a t.b t.c
def corners {n} (t : Triangle n) := [t.a,t.b,t.c]

end Triangle

private theorem edge_iff {n} (t : Triangle n) (u v : Fin n) :
    t.edge u v ↔ u ∈ t.corners ∧ v ∈ t.corners ∧ u ≠ v := by
  have := t.ab
  have := t.bc
  have := t.ca
  unfold Triangle.edge TriangleEdge
  simp only [Triangle.corners,List.mem_cons,List.not_mem_nil,or_false]
  grind [endPair]

private def addTriangle {n} (G : FinGraph n) (t : Triangle n) : FinGraph n where
  adj u v := G.adj u v || decide (u ∈ t.corners ∧ v ∈ t.corners ∧ u ≠ v)
  loopless v := by simp [G.loopless]
  symm u v := by rw [G.symm u v]; grind

private theorem add_iff {n} (G : FinGraph n) (t : Triangle n) (u v) :
    (addTriangle G t).adj u v = true ↔ G.adj u v = true ∨ t.edge u v := by
  simp [addTriangle, edge_iff]

private theorem transport {n k} {G H : FinGraph n}
    (eq : ∀ u v, H.adj u v = true ↔ G.adj u v = true) (h : G.HasPathDecomp k) :
    H.HasPathDecomp k := by
  have e : H = G := by
    cases H with | mk ha hl hs =>
      cases G with | mk ga gl gs =>
        congr 1
        funext u v
        have := eq u v
        change (ha u v = true ↔ ga u v = true) at this
        grind
  exact e ▸ h

private theorem closed_reach {n} {H : FinGraph n} {p : Fin n → Prop}
    (closed : ∀ u v, p u → H.adj u v = true → p v) {u v}
    (r : H.Reach u v) (h : p u) : p v := by
  induction r with
  | refl => exact h
  | step edge _ ih => exact ih (closed _ _ h edge)

private theorem findTouch {n} {G H : FinGraph n} {ts : List (Triangle n)}
    (connected : H.IsConnected) (seed : ∃ u v, G.adj u v = true) (empty : ts ≠ [])
    (union : ∀ u v, H.adj u v = true ↔ G.adj u v = true ∨ ∃ t ∈ ts, t.edge u v) :
    ∃ t ∈ ts, ∃ x ∈ t.corners, ∃ y, G.adj x y = true := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,v,uv⟩ := seed
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil ts empty
  let active (z : Fin n) := ∃ w, G.adj z w = true
  have closed (i j) (ai : active i) (ij : H.adj i j = true) : active j := by
    rcases (union i j).mp ij with old | ⟨q,hq,edge⟩
    · exact ⟨i, (G.symm j i).trans old⟩
    · exact False.elim (no ⟨q,hq,i,((edge_iff ..).mp edge).1,ai⟩)
  have ha := closed_reach (p := active) closed (connected u t.a) ⟨v,uv⟩
  exact no ⟨t,ht,t.a,by simp [Triangle.corners],ha⟩

/-- In a connected final graph, the remaining triangles can be absorbed in
    some order, even when the initial graph has multiple components. -/
theorem absorb_triangle_family {n k} {G H : FinGraph n} (ts : List (Triangle n))
    (connected : H.IsConnected) (seed : ∃ u v, G.adj u v = true)
    (separate : ts.Pairwise (fun t q => ∀ u v, t.edge u v → ¬q.edge u v))
    (fresh : ∀ t ∈ ts, ∀ u v, t.edge u v → G.adj u v = false)
    (union : ∀ u v, H.adj u v = true ↔ G.adj u v = true ∨ ∃ t ∈ ts, t.edge u v)
    (h : G.HasPathDecomp k) : H.HasPathDecomp (k + ts.length) := by
  classical
  by_cases empty : ts = []
  · subst ts
    simpa using transport (G := G) (H := H) (by simpa using union) h
  obtain ⟨t,ht,touch⟩ := findTouch connected seed empty union
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ht
  let G' := addTriangle G t
  have freshT := fresh t (by simp)
  have h' : G'.HasPathDecomp (k+1) :=
    absorb_triangle t.ab t.bc t.ca freshT (add_iff G t) touch h
  have sep := List.pairwise_append.mp separate
  have right := List.pairwise_cons.mp sep.2.1
  have sep' : (l ++ r).Pairwise (fun t q => ∀ u v, t.edge u v → ¬q.edge u v) := by
    apply List.pairwise_append.mpr
    exact ⟨sep.1,right.2,fun q hq z hz => sep.2.2 q hq z (by simp [hz])⟩
  have moves (q) (hq : q ∈ l ++ r) : q ∈ l ++ t :: r := by grind
  have fresh' (q) (hq : q ∈ l ++ r) (u v) (e : q.edge u v) : G'.adj u v = false := by
    have f := fresh q (moves _ hq) _ _ e
    have dt : ¬t.edge u v := by
      rcases List.mem_append.mp hq with left | inRight
      · exact sep.2.2 q left t (by simp) u v e
      · exact fun et => right.1 q inRight u v et e
    have := add_iff G t u v
    change (addTriangle G t).adj u v = false
    grind
  have union' (u v) : H.adj u v = true ↔ G'.adj u v = true ∨ ∃ q ∈ l ++ r, q.edge u v := by
    change H.adj u v = true ↔ (addTriangle G t).adj u v = true ∨ _
    rw [union,add_iff]
    simp only [List.mem_append,List.mem_cons]
    grind
  have ⟨u,v,uv⟩ := seed
  have seed' : ∃ u v, G'.adj u v = true := ⟨u,v,(add_iff G t u v).mpr (.inl uv)⟩
  have result := absorb_triangle_family (l ++ r) connected seed' sep' fresh' union' h'
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using result
termination_by ts.length
decreasing_by subst_vars; simp

private def Triangle.graph {n} (t : Triangle n) : FinGraph n where
  adj u v := decide (u ∈ t.corners ∧ v ∈ t.corners ∧ u ≠ v)
  loopless v := by simp
  symm u v := by grind

private theorem graph_iff {n} (t : Triangle n) (u v) : t.graph.adj u v = true ↔ t.edge u v := by
  simp [Triangle.graph,edge_iff]

private theorem otherCorners {n} (t : Triangle n) (x : Fin n) (hx : x ∈ t.corners) :
    ∃ a b, [x,a,b].Nodup ∧ ∀ u v, t.edge u v ↔ TriangleEdge x a b u v := by
  have := t.ab
  have := t.bc
  have := t.ca
  simp only [Triangle.corners,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨t.b,t.c,by simp_all <;> grind,fun _ _ => Iff.rfl⟩
  · refine ⟨t.c,t.a,by simp_all <;> grind,?_⟩
    intros; unfold Triangle.edge TriangleEdge; grind
  · refine ⟨t.a,t.b,by simp_all <;> grind,?_⟩
    intros; unfold Triangle.edge TriangleEdge; grind

/-- Two edge-disjoint triangles sharing a corner have a two-path decomposition. -/
theorem bowtie_two_paths {n} (t q : Triangle n) (H : FinGraph n)
    (share : ∃ x ∈ t.corners, x ∈ q.corners)
    (sep : ∀ u v, t.edge u v → ¬q.edge u v)
    (edges : ∀ u v, H.adj u v = true ↔ t.edge u v ∨ q.edge u v) :
    H.HasPathDecomp 2 := by
  obtain ⟨x,hx,hy⟩ := share
  obtain ⟨a,b,ht,et⟩ := otherCorners t x hx
  obtain ⟨c,d,hq,eq⟩ := otherCorners q x hy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_false_eq_true,and_true,or_false,not_or] at ht hq
  have distinct : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    have no (u v) : TriangleEdge x a b u v → ¬TriangleEdge x c d u v := by
      rw [← et, ← eq]; exact sep u v
    have ha := no x a
    have hb := no x b
    unfold TriangleEdge endPair at ha hb
    grind
  have edge (u v) := (edges u v).trans (or_congr (et u v) (eq u v))
  unfold TriangleEdge endPair at edge
  let p : Fin 2 → List (Fin n) := fun i => if i = 0 then [a,b,x,c] else [a,x,d,c]
  refine ⟨2,p,by decide,?_,?_,?_⟩
  · intro i
    unfold p
    split <;> constructor
    all_goals simp_all [FinGraph.ChainAdj] <;> grind
  · intro u v h
    have e := (edge u v).mp h
    by_cases first : FinGraph.PathUsesEdge [a,b,x,c] u v
    · exact ⟨0,first⟩
    · refine ⟨1,?_⟩
      change FinGraph.PathUsesEdge [a,x,d,c] u v
      simp only [FinGraph.PathUsesEdge] at first ⊢
      grind
  · intro i j u v hi hj
    simp only [p] at hi hj
    split at hi <;> split at hj <;> simp only [FinGraph.PathUsesEdge] at hi hj <;> grind

/-- A connected union of at least two edge-disjoint triangles uses at most
    one path per triangle, in total. -/
theorem connected_triangle_partition {n} (H : FinGraph n) (ts : List (Triangle n))
    (connected : H.IsConnected) (two : 2 ≤ ts.length)
    (separate : ts.Pairwise (fun t q => ∀ u v, t.edge u v → ¬q.edge u v))
    (edges : ∀ u v, H.adj u v = true ↔ ∃ t ∈ ts, t.edge u v) :
    H.HasPathDecomp ts.length := by
  classical
  cases ts with
  | nil => simp at two
  | cons t ts =>
    have sep := List.pairwise_cons.mp separate
    have seed : ∃ u v, t.graph.adj u v = true := by
      exact ⟨t.a,t.b,(graph_iff ..).mpr ((edge_iff ..).mpr
        ⟨by simp [Triangle.corners],by simp [Triangle.corners],t.ab⟩)⟩
    have union (u v) : H.adj u v = true ↔ t.graph.adj u v = true ∨ ∃ q ∈ ts, q.edge u v := by
      rw [edges,graph_iff]; simp
    obtain ⟨q,hq,x,hx,y,xy⟩ := findTouch connected seed (by rintro rfl; simp at two) union
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hq
    let G := addTriangle t.graph q
    have ge (u v) : G.adj u v = true ↔ t.edge u v ∨ q.edge u v := by
      rw [← graph_iff t]; exact add_iff ..
    have base := bowtie_two_paths t q G
      ⟨x,((edge_iff ..).mp ((graph_iff ..).mp xy)).1,hx⟩ (sep.1 q (by simp)) ge
    have sl := List.pairwise_append.mp sep.2
    have sr := List.pairwise_cons.mp sl.2.1
    have pair : (l ++ r).Pairwise (fun t q => ∀ u v, t.edge u v → ¬q.edge u v) := by
      exact List.pairwise_append.mpr ⟨sl.1,sr.2,fun z hz w hw => sl.2.2 z hz w (by simp [hw])⟩
    have fresh (z) (hz : z ∈ l ++ r) (u v) (e : z.edge u v) : G.adj u v = false := by
      have one := sep.1 z (by grind) u v
      have other : ¬q.edge u v := by
        rcases List.mem_append.mp hz with hl | hr
        · exact sl.2.2 z hl q (by simp) u v e
        · exact fun eq => sr.1 z hr u v eq e
      have := ge u v
      grind
    have finalUnion (u v) : H.adj u v = true ↔ G.adj u v = true ∨ ∃ z ∈ l ++ r, z.edge u v := by
      rw [edges,ge]; simp only [List.mem_cons,List.mem_append]; grind
    obtain ⟨u,v,uv⟩ := seed
    have res := absorb_triangle_family (l ++ r) connected
      ⟨u,v,(ge u v).mpr (.inl ((graph_iff ..).mp uv))⟩ pair fresh finalUnion base
    have len : (t :: (l ++ q :: r)).length = 2 + (l ++ r).length := by simp; omega
    exact len ▸ res

end GallaiPath.Solution
