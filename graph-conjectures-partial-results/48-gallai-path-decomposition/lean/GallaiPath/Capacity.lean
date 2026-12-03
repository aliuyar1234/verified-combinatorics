import GallaiPath.Peeling

namespace GallaiPath.Solution

private def sortedEdge {n} (u v : Fin n) := if u ≤ v then (u,v) else (v,u)

private def pathEdges {n} : List (Fin n) → List (Fin n × Fin n)
  | [] | [_] => []
  | a :: b :: r => sortedEdge a b :: pathEdges (b :: r)

private theorem pathEdges_length {n} (p : List (Fin n)) : (pathEdges p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => simp_all [pathEdges]

private theorem mem_pathEdges {n} {u v : Fin n} {p} (h : FinGraph.PathUsesEdge p u v) :
    sortedEdge u v ∈ pathEdges p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => contradiction
    | cons b p =>
      rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | e
      · simp [pathEdges]
      · simp only [pathEdges,List.mem_cons,sortedEdge]; grind
      · exact List.mem_cons_of_mem _ (ih e)

private theorem total_length_bound {α} {β} (f : α → List β) (xs : List α) (b : Nat)
    (h : ∀ x, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := h x
    omega

/-- Each path covers at most n - 1 edges. Any list of distinct edges
    listed in increasing endpoint order therefore gives a lower bound. -/
theorem edge_capacity {n k} {G : FinGraph n} (h : G.HasPathDecomp k)
    (edges : List (Fin n × Fin n)) (distinct : edges.Nodup)
    (valid : ∀ e ∈ edges, e.1 < e.2 ∧ G.adj e.1 e.2 = true) :
    edges.length ≤ k * (n-1) := by
  obtain ⟨m,p,hm,hp,cover,_⟩ := h
  let f (i : Fin m) := pathEdges (p i)
  have subset : edges ⊆ (List.finRange m).flatMap f := by
    intro e he
    obtain ⟨lt,adj⟩ := valid e he
    obtain ⟨i,hi⟩ := cover _ _ adj
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    simpa [f,sortedEdge,Fin.le_of_lt lt] using mem_pathEdges hi
  have bound (i : Fin m) : (f i).length ≤ n-1 := by
    have size := (hp i).1.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
    simp only [List.length_finRange] at size
    simpa [f,pathEdges_length] using Nat.sub_le_sub_right size 1
  calc
    edges.length ≤ _ := distinct.length_le_of_subset subset
    _ ≤ _ := total_length_bound f (List.finRange m) (n-1) bound
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (n-1) hm

/-- The octahedron, with its three color classes numbered consecutively. -/
def octahedron : FinGraph 6 where
  adj u v := decide (u.val / 2 ≠ v.val / 2)
  loopless v := by simp
  symm u v := by grind

theorem octahedron_needs_three : ¬octahedron.HasPathDecomp 2 := by
  intro h
  let edges : List (Fin 6 × Fin 6) :=
    [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]
  have tooFew := edge_capacity h edges (by decide) (by decide)
  exact (by decide : ¬(edges.length ≤ 2 * (6-1))) tooFew

private instance chainDec {n} (G : FinGraph n) (p : List (Fin n)) :
    Decidable (G.ChainAdj p) :=
  match p with
  | [] | [_] => isTrue trivial
  | _ :: b :: r => have := chainDec G (b :: r); inferInstanceAs (Decidable (_ ∧ G.ChainAdj (b :: r)))

private instance useDec {n} (p : List (Fin n)) (u v : Fin n) :
    Decidable (FinGraph.PathUsesEdge p u v) :=
  match p with
  | [] | [_] => isFalse id
  | a :: b :: r =>
    have := useDec (b :: r) u v
    inferInstanceAs (Decidable (((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∨ FinGraph.PathUsesEdge (b :: r) u v))

private def validFamily {n m} (G : FinGraph n) (p : Fin m → List (Fin n)) :=
  (∀ i, (p i).Nodup ∧ G.ChainAdj (p i)) ∧
  (∀ u v, G.adj u v = true → ∃ i, FinGraph.PathUsesEdge (p i) u v) ∧
  (∀ i j u v, FinGraph.PathUsesEdge (p i) u v → FinGraph.PathUsesEdge (p j) u v → i = j)

theorem octahedron_three_paths : octahedron.HasPathDecomp 3 := by
  let paths (i : Fin 3) : List (Fin 6) :=
    if i = 0 then [0,2,1] else if i = 1 then [0,3,4,1,5,2] else [1,3,5,0,4,2]
  have good : validFamily octahedron paths := by unfold validFamily; decide
  exact ⟨3,paths,by decide,good⟩

def withoutVertex {n} (G : FinGraph n) (x : Fin n) : FinGraph n where
  adj u v := decide (u ≠ x ∧ v ≠ x) && G.adj u v
  loopless v := by simp [G.loopless]
  symm u v := by rw [G.symm u v]; grind

private def residualPair (x : Fin 6) (i : Fin 2) : List (Fin 6) :=
  let shared := if x.val % 2 = 0 then x.val + 1 else x.val - 1
  let partner : Fin 6 := ⟨shared,by dsimp [shared]; split <;> omega⟩
  if x.val < 2 then
    if i = 0 then [2,partner,4,3,5] else [3,partner,5,2,4]
  else if x.val < 4 then
    if i = 0 then [0,partner,4,1,5] else [1,partner,5,0,4]
  else
    if i = 0 then [0,2,1,partner,3] else [1,3,0,partner,2]

/-- Isolating any one vertex of the octahedron leaves a graph with a
    two-path decomposition. The same vertex set is used for both graphs. -/
theorem octahedron_deletion_two (x : Fin 6) :
    (withoutVertex octahedron x).HasPathDecomp 2 := by
  let p (v : Fin 6) (i : Fin 2) := residualPair v i
  have check : ∀ v : Fin 6, validFamily (withoutVertex octahedron v) (p v) := by
    unfold validFamily
    decide
  exact ⟨2,p x,by decide,check x⟩

/-- The balanced complete bipartite graph with six vertices on each side. -/
def completeSixSix : FinGraph 12 where
  adj u v := decide ((u.val < 6) ≠ (v.val < 6))
  loopless v := by simp
  symm u v := by grind

/-- The cut-vertex example still satisfies Gallai's budget. Each of three
    paths crosses the cut vertex once. The other six stay inside one branch. -/
theorem six_regular_cut_graph_nine : sixRegularCutGraph.HasPathDecomp 9 := by
  let paths (i : Fin 9) : List (Fin 22) :=
    match i.val with
    | 0 => [2, 7, 5, 4, 6, 3, 1, 0, 9, 10, 11]
    | 1 => [2, 4, 1, 5, 6, 7, 3]
    | 2 => [4, 7, 1, 6, 2, 5, 3]
    | 3 => [9, 14, 12, 11, 13, 10, 8, 0, 16, 17, 18]
    | 4 => [9, 11, 8, 12, 13, 14, 10]
    | 5 => [11, 14, 8, 13, 9, 12, 10]
    | 6 => [16, 21, 19, 18, 20, 17, 15, 0, 2, 3, 4]
    | 7 => [16, 18, 15, 19, 20, 21, 17]
    | _ => [18, 21, 15, 20, 16, 19, 17]
  have good : validFamily sixRegularCutGraph paths := by
    unfold validFamily
    set_option maxRecDepth 4096 in decide
  exact ⟨9,paths,by decide,good⟩

private def neighborPairs {n} (G : FinGraph n) (u : Fin n) :=
  ((List.finRange n).filter (G.adj u)).map (Prod.mk u)

private theorem neighborsDistinct {n} (G : FinGraph n) (xs : List (Fin n)) (h : xs.Nodup) :
    (xs.flatMap (neighborPairs G)).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have nd := List.nodup_cons.mp h
    apply List.nodup_append.mpr
    refine ⟨?_,ih nd.2,?_⟩
    · have hd := (List.nodup_finRange n).filter (G.adj a)
      exact List.Pairwise.map (Prod.mk a) (fun _ _ ne eq => ne (congrArg Prod.snd eq)) hd
    · intro x hx y hy eq
      obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      have e : a = b := congrArg Prod.fst eq
      exact nd.1 (e.symm ▸ hb)

private theorem degree_length {n} (G : FinGraph n) (xs : List (Fin n)) :
    (xs.flatMap (neighborPairs G)).length = (xs.map G.degree).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [neighborPairs,FinGraph.degree, ih] at *

/-- The sum of all degrees is at most twice the total edge capacity of
    the paths. This also handles graphs with isolated vertices. -/
theorem degree_sum_capacity {n k} {G : FinGraph n} (h : G.HasPathDecomp k) :
    ((List.finRange n).map G.degree).sum ≤ k * (2 * (n-1)) := by
  obtain ⟨m,p,hm,hp,cover,_⟩ := h
  let f (i : Fin m) := pathEdges (p i) ++ (pathEdges (p i)).map Prod.swap
  have sub : ((List.finRange n).flatMap (neighborPairs G)) ⊆ (List.finRange m).flatMap f := by
    rintro ⟨u,v⟩ hh
    simp only [neighborPairs,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq] at hh
    obtain ⟨i,hi⟩ := cover u v (by grind)
    have e := mem_pathEdges hi
    refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩
    change (u,v) ∈ pathEdges (p i) ++ (pathEdges (p i)).map Prod.swap
    unfold sortedEdge at e
    split at e
    · exact List.mem_append_left _ e
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,e,rfl⟩)
  have bound (i : Fin m) : (f i).length ≤ 2 * (n-1) := by
    have size := (hp i).1.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
    simp only [List.length_finRange] at size
    simp [f,pathEdges_length]
    omega
  rw [← degree_length]
  calc
    _ ≤ _ := (neighborsDistinct G _ (List.nodup_finRange n)).length_le_of_subset sub
    _ ≤ _ := total_length_bound f (List.finRange m) _ bound
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*(n-1)) hm

theorem six_regular_needs_four {n} {G : FinGraph n} (hn : 0 < n)
    (six : ∀ v, G.degree v = 6) : ¬G.HasPathDecomp 3 := by
  intro h
  have cap := degree_sum_capacity h
  have eq : G.degree = fun _ => 6 := funext six
  simp [eq,List.map_const',List.sum_replicate_nat] at cap
  omega

/-- The nine-square partition of this bipartite graph can be substantially
    improved by cutting three Hamilton cycles along one transversal path. -/
theorem complete_six_six_exact :
    completeSixSix.IsBipartite ∧ (∀ v, completeSixSix.degree v = 6) ∧
    completeSixSix.HasPathDecomp 4 ∧ ¬completeSixSix.HasPathDecomp 3 := by
  let paths (i : Fin 4) : List (Fin 12) :=
    match i.val with
    | 0 => [6,5,11,4,10,3,9,2,8,1,7,0]
    | 1 => [6,3,11,2,10,1,9,0,8,5,7,4]
    | 2 => [8,3,7,2,6,1,11,0,10,5,9,4]
    | _ => [0,6,4,8]
  refine ⟨⟨fun v => decide (v.val < 6),by decide⟩,by decide,?_,?_⟩
  · have good : validFamily completeSixSix paths := by unfold validFamily; decide
    exact ⟨4,paths,by decide,good⟩
  · exact six_regular_needs_four (by decide) (by decide)

end GallaiPath.Solution
