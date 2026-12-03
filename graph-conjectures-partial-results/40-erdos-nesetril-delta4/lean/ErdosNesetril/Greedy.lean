import ErdosNesetril.Components
import ErdosNesetril.Targets
import Std

namespace ErdosNesetril.Solution
open FinGraph

private abbrev Edge (n : Nat) := Fin n × Fin n

private def edge (a b : Fin n) : Edge n := if a ≤ b then (a,b) else (b,a)

private theorem edge_comm (a b : Fin n) : edge a b = edge b a := by
  unfold edge
  split <;> split <;> simp_all <;> omega

private theorem edge_cases (a b : Fin n) :
    edge a b = (a,b) ∨ edge a b = (b,a) := by
  by_cases h : a ≤ b
  · simp [edge,h]
  · have h' : b ≤ a := by omega
    simp [edge,h]

private def nbr (G : FinGraph n) (v : Fin n) :=
  (List.finRange n).filter (G.adj v)

private theorem mem_nbr {G : FinGraph n} {v x} : x ∈ nbr G v ↔ G.adj v x = true := by
  simp [nbr, List.mem_finRange]

/-- One list entry per walk from an endpoint through a neighbor other than
    the opposite endpoint and then along an incident edge. Entries can repeat. -/
private def side (G : FinGraph n) (u v : Fin n) : List (Edge n) :=
  ((nbr G u).erase v).flatMap fun x => (nbr G x).map (edge x)

private theorem side_mem {G : FinGraph n} {a b x y : Fin n}
    (h : G.adj a x = true) (hne : x ≠ b) (hxy : G.adj x y = true) :
    edge x y ∈ side G a b := by
  exact List.mem_flatMap.mpr ⟨x, (List.mem_erase_of_ne hne).mpr (mem_nbr.mpr h),
    List.mem_map.mpr ⟨y, mem_nbr.mpr hxy, rfl⟩⟩

private theorem cover {G : FinGraph n} {a b x y : Fin n}
    (hxy : G.adj x y = true) (hd : ¬ SameUnorderedEdge a b x y)
    (hc : G.EdgesConflict a b x y) :
    edge x y ∈ side G a b ++ side G b a := by
  have hyx : G.adj y x = true := by rwa [G.symm]
  have ax := @side_mem n G a b x y
  have ay := @side_mem n G a b y x
  have bx := @side_mem n G b a x y
  have by' := @side_mem n G b a y x
  rw [edge_comm y x] at ay by'
  simp only [List.mem_append]
  unfold SameUnorderedEdge at hd
  unfold EdgesConflict at hc
  grind

private theorem flat_bound (s : List α) (f : α → List β) (d : Nat)
    (h : ∀ x ∈ s, (f x).length ≤ d) : (s.flatMap f).length ≤ s.length * d := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem side_bound {G : FinGraph n} {a b : Fin n} {d : Nat}
    (hab : G.adj a b = true) (h : ∀ x, G.adj a x = true → x ≠ b → G.degree x ≤ d) :
    (side G a b).length ≤ (G.degree a - 1) * d := by
  have hm := mem_nbr.mpr hab
  have he := List.length_erase_of_mem hm
  have hn : (nbr G a).Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)
  unfold side
  apply Nat.le_trans (flat_bound _ _ d ?_)
  · rw [he]
    exact Nat.le_refl _
  · intro x hx
    simp only [List.length_map]
    exact h x (mem_nbr.mp (List.mem_of_mem_erase hx)) (fun eq => by
      subst x
      exact (hn.not_mem_erase) hx)

private theorem fresh (l : List (Fin k)) (h : l.length < k) :
    ∃ c : Fin k, c ∉ l := by
  apply Classical.byContradiction
  intro no
  have sub : List.finRange k ⊆ l := by
    intro x _
    exact Classical.byContradiction fun hx => no ⟨x,hx⟩
  have le := (List.nodup_finRange k).length_le_of_subset sub
  simp at le
  omega

/-- Greedy extension with a list of possible blockers at each edge. -/
private theorem color_list [DecidableEq α] (s : List α) (ok : α → Prop)
    (rel : α → α → Prop) (sym : ∀ a b, rel a b → rel b a)
    (rank : α → Nat) (blockers : α → List α) (k : Nat) (hk : 0 < k)
    (size : ∀ a, ok a → (blockers a).length < k)
    (contains : ∀ a b, ok a → ok b → a ≠ b → rel a b → rank a ≤ rank b → b ∈ blockers a)
    (valid : ∀ a ∈ s, ok a) (ordered : s.Pairwise fun a b => rank a ≤ rank b) :
    ∃ c : α → Fin k, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → rel a b → c a ≠ c b := by
  induction s with
  | nil => exact ⟨fun _ => ⟨0,hk⟩, by simp⟩
  | cons a t ih =>
    obtain ⟨c,hc⟩ := ih (fun x hx => valid x (by simp [hx])) (List.pairwise_cons.mp ordered).2
    have ha := valid a (by simp)
    obtain ⟨z,hz⟩ := fresh ((blockers a).map c) (by simpa using size a ha)
    have different : ∀ b ∈ t, a ≠ b → rel a b → z ≠ c b := by
      intro b hb hne hr he
      exact hz (List.mem_map.mpr ⟨b, contains a b ha (valid b (by simp [hb])) hne hr ((List.pairwise_cons.mp ordered).1 b hb), he.symm⟩)
    refine ⟨fun x => if x = a then z else c x, ?_⟩
    intro x hx y hy hne hr
    by_cases ex : x = a <;> by_cases ey : y = a <;> simp_all
    exact Ne.symm (different x hx (Ne.symm ex) (sym _ _ hr))

/-- Keep the edges whose endpoints both have rank at least the cut. -/
def afterCut (G : FinGraph n) (r : Fin n → Nat) (t : Nat) : FinGraph n where
  adj u v := decide (t ≤ r u ∧ t ≤ r v) && G.adj u v
  loopless := by intro u; simp [G.loopless]
  symm := by intro u v; simp [G.symm u v,And.comm]

/-- A greedy-order certificate. A blocker list only has to contain conflicting
    edges of equal or higher rank. Each undirected edge is stored smaller endpoint first. -/
theorem strongColoring_of_conflict_order (G : FinGraph n) (k : Nat) (hk : 0 < k)
    (rank : Fin n × Fin n → Nat) (bl : Fin n × Fin n → List (Fin n × Fin n))
    (size : ∀ e, G.adj e.1 e.2 = true → e.1 ≤ e.2 → (bl e).length < k)
    (contains : ∀ e f, G.adj e.1 e.2 = true → G.adj f.1 f.2 = true →
      e.1 ≤ e.2 → f.1 ≤ f.2 → ¬SameUnorderedEdge e.1 e.2 f.1 f.2 →
      G.EdgesConflict e.1 e.2 f.1 f.2 → rank e ≤ rank f → f ∈ bl e) :
    G.HasStrongEdgeColoring k := by
  let es := (List.finRange n).flatMap fun x => (nbr G x).map (edge x)
  let ok := fun (e : Edge n) => G.adj e.1 e.2 = true ∧ e.1 ≤ e.2
  let rel := fun (e f : Edge n) => G.EdgesConflict e.1 e.2 f.1 f.2
  let cmp := fun (e f : Edge n) => decide (rank e ≤ rank f)
  have good : ∀ e ∈ es, ok e := by
    intro e he
    obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    have hxy := mem_nbr.mp hy
    change G.adj (edge x y).1 (edge x y).2 = true ∧ (edge x y).1 ≤ (edge x y).2
    by_cases h : x ≤ y
    · simp [edge,h,hxy]
    · have h' : y ≤ x := by omega
      simp [edge,h,h',G.symm y x,hxy]
  have member {x y} (h : G.adj x y = true) : edge x y ∈ es :=
    List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_map.mpr ⟨y,mem_nbr.mpr h,rfl⟩⟩
  have sorted := List.pairwise_mergeSort (le := cmp) (by simp [cmp]; omega)
    (by simp [cmp]; omega) es
  apply Exists.elim (color_list (es.mergeSort cmp) ok rel ?_ rank bl k hk ?_ ?_
    (fun x hx => good x (List.mem_mergeSort.mp hx)) (by simpa [cmp] using sorted))
  · intro c hc
    refine ⟨fun x y => c (edge x y), fun u v _ => congrArg c (edge_comm u v), ?_⟩
    intro a b x y hab hxy hd hr
    apply hc _ (List.mem_mergeSort.mpr (member hab)) _ (List.mem_mergeSort.mpr (member hxy))
    · unfold SameUnorderedEdge at hd
      rcases edge_cases a b with h | h <;> rcases edge_cases x y with j | j <;> grind
    · unfold rel EdgesConflict
      unfold EdgesConflict at hr
      rcases edge_cases a b with h | h <;> rcases edge_cases x y with j | j <;> grind
  · intro a b h
    unfold rel EdgesConflict at *
    grind [G.symm]
  · intro e he
    exact size e he.1 he.2
  · intro a b ha hb hne hr le
    have hd : ¬ SameUnorderedEdge a.1 a.2 b.1 b.2 := by
      obtain ⟨_,ha'⟩ := ha
      obtain ⟨_,hb'⟩ := hb
      unfold SameUnorderedEdge
      rintro (⟨h,j⟩ | ⟨h,j⟩)
      · exact hne (Prod.ext h j)
      · exact hne (Prod.ext (by omega) (by omega))
    exact contains a b ha.1 hb.1 ha.2 hb.2 hd hr le

private theorem sorted_coloring (G : FinGraph n) (r : Fin n → Nat) (k : Nat) (hk : 0 < k)
    (budget : ∀ a b, G.adj a b = true →
      let H := afterCut G r (min (r a) (r b))
      (side H a b).length + (side H b a).length < k) :
    G.HasStrongEdgeColoring k := by
  let rank := fun (e : Edge n) => min (r e.1) (r e.2)
  let bl := fun (e : Edge n) =>
    let H := afterCut G r (rank e)
    side H e.1 e.2 ++ side H e.2 e.1
  apply strongColoring_of_conflict_order G k hk rank bl
  · intro e he _
    simpa [bl,rank] using budget _ _ he
  · intro a b _ hb _ ord hd hr le
    let H := afterCut G r (rank a)
    have al : rank a ≤ r a.1 := Nat.min_le_left ..
    have ar : rank a ≤ r a.2 := Nat.min_le_right ..
    have bl' : rank a ≤ r b.1 := Nat.le_trans le (Nat.min_le_left ..)
    have br : rank a ≤ r b.2 := Nat.le_trans le (Nat.min_le_right ..)
    have hh := @cover _ H _ _ _ _ (show H.adj b.1 b.2 = true by simp [H,afterCut,bl',br,hb]) hd
      (show H.EdgesConflict a.1 a.2 b.1 b.2 by simpa [H,afterCut,EdgesConflict,al,ar,bl',br] using hr)
    simpa [edge,ord,bl,H] using hh
/-- A local bound that permits a different degree cap on each side of each edge. -/
theorem strongColoring_of_neighbor_bounds (G : FinGraph n) (k : Nat) (hk : 0 < k)
    (budget : ∀ a b, G.adj a b = true → ∃ p q : Nat,
      (∀ x, G.adj a x = true → x ≠ b → G.degree x ≤ p) ∧
      (∀ x, G.adj b x = true → x ≠ a → G.degree x ≤ q) ∧
      (G.degree a - 1) * p + (G.degree b - 1) * q < k) :
    G.HasStrongEdgeColoring k := by
  apply sorted_coloring G (fun _ => 0) k hk
  intro a b hab
  have eq : afterCut G (fun _ => 0) 0 = G := by
    cases G; simp [afterCut]
  simp only [Nat.min_self,eq]
  obtain ⟨p,q,hp,hq,hs⟩ := budget _ _ hab
  have l := side_bound hab hp
  have rr := side_bound (show G.adj b a = true by rwa [G.symm]) hq
  omega

theorem strongColoring_greedy (d : Nat) :
    Target_StrongEdgeColoring d (2 * ((d - 1) * d) + 1) := by
  intro n G deg
  apply strongColoring_of_neighbor_bounds _ _ (by omega)
  intro a b _
  refine ⟨d,d,fun x _ _ => deg x,fun x _ _ => deg x,?_⟩
  have bound (x : Fin n) := Nat.mul_le_mul_right d (Nat.sub_le_sub_right (deg x) 1)
  have := bound a
  have := bound b
  omega

/-- Any duplicate-free list of distinct conflicting neighbors of one edge has length at most 24.
    Store each neighbor smaller endpoint first. -/
theorem conflict_degree_le_24 {G : FinGraph n} (cap : G.MaxDegAtMost 4) {a b}
    (ab : G.adj a b = true) (l : List (Fin n × Fin n)) (nd : l.Nodup)
    (neighbors : ∀ e ∈ l, e.1 ≤ e.2 ∧ G.adj e.1 e.2 = true ∧
      ¬SameUnorderedEdge a b e.1 e.2 ∧ G.EdgesConflict a b e.1 e.2) :
    l.length ≤ 24 := by
  have subset : l ⊆ side G a b ++ side G b a := by
    intro e he
    obtain ⟨ord,h,hd,hc⟩ := neighbors e he
    simpa [edge,ord] using cover h hd hc
  have len := nd.length_le_of_subset subset
  rw [List.length_append] at len
  have left := side_bound ab (fun u _ _ => cap u)
  have right := side_bound (show G.adj b a = true by rwa [G.symm]) (fun u _ _ => cap u)
  have := cap a
  have := cap b
  omega

theorem delta4_25 : Target_StrongEdgeColoring 4 25 := strongColoring_greedy 4

/-- A graph of maximum degree four in which the degree-four vertices are independent. -/
theorem no_adjacent_fours_18 {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (separated : ∀ a b, G.adj a b = true → G.degree a = 4 → G.degree b ≤ 3) :
    G.HasStrongEdgeColoring 18 := by
  apply strongColoring_of_neighbor_bounds _ _ (by decide)
  intro a b hab
  have hba : G.adj b a = true := by rwa [G.symm]
  have ha := cap a
  have hb := cap b
  by_cases ea : G.degree a = 4
  · have := separated a b hab ea
    exact ⟨3,4,fun x hx _ => separated a x hx ea,fun x _ _ => cap x,by omega⟩
  · by_cases eb : G.degree b = 4
    · exact ⟨4,3,fun x _ _ => cap x,fun x hx _ => separated b x hx eb,by omega⟩
    · exact ⟨4,4,fun x _ _ => cap x,fun x _ _ => cap x,by omega⟩

private theorem cut_degree_le (G : FinGraph n) (r : Fin n → Nat) (t : Nat) (v : Fin n) :
    (afterCut G r t).degree v ≤ G.degree v := by
  unfold degree
  apply List.Nodup.length_le_of_subset (List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _))
  simp [List.subset_def,afterCut]

/-- A vertex deletion order of width w in a graph of maximum degree d. -/
theorem strongColoring_of_deletion_order {G : FinGraph n} (cap : G.MaxDegAtMost d)
    (r : Fin n → Nat) (width : ∀ v, (afterCut G r (r v)).degree v ≤ w) :
    G.HasStrongEdgeColoring (((w-1) + (d-1))*d+1) := by
  apply sorted_coloring G r _ (by omega)
  intro a b hab
  let t := min (r a) (r b)
  let H := afterCut G r t
  have dc (v : Fin n) : H.degree v ≤ d := Nat.le_trans (cut_degree_le ..) (cap v)
  have h : H.adj a b = true := by simp [H,afterCut,t,Nat.min_le_left,Nat.min_le_right,hab]
  have l := side_bound h (fun x _ _ => dc x)
  have rr := side_bound (show H.adj b a = true by rwa [H.symm]) (fun x _ _ => dc x)
  change (side H a b).length + (side H b a).length < _
  suffices lim : (H.degree a-1) + (H.degree b-1) ≤ (w-1)+(d-1) by
    have prod := Nat.mul_le_mul_right d lim
    rw [Nat.add_mul] at prod
    omega
  have da := dc a
  have db := dc b
  by_cases le : r a ≤ r b
  · have small : H.degree a ≤ w := by simpa [H,t,Nat.min_eq_left le] using width a
    omega
  · have small : H.degree b ≤ w := by
      simpa [H,t,Nat.min_eq_right (show r b ≤ r a by omega)] using width b
    omega

/-- A walk of exactly t steps to a vertex of degree at most three. -/
def WalkToDefect (G : FinGraph n) : Nat → Fin n → Prop
  | 0, v => G.degree v ≤ 3
  | t+1, v => ∃ u, G.adj v u = true ∧ WalkToDefect G t u

private theorem least_witness {P : Nat → Prop} (h : ∃ t, P t) :
    ∃ t, P t ∧ ∀ j, P j → t ≤ j := by
  obtain ⟨t,ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases smaller : ∃ j, j < t ∧ P j
    · obtain ⟨j,lt,hj⟩ := smaller
      exact ih j lt hj
    · exact ⟨t,ht,fun j hj => by
        apply Nat.le_of_not_lt
        exact fun lt => smaller ⟨j,lt,hj⟩⟩

/-- The 21-color bound if each connected component contains a vertex of degree at most three. -/
theorem delta4_defective_components_21 {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (reaches : ∀ v, ∃ t, WalkToDefect G t v) : G.HasStrongEdgeColoring 21 := by
  classical
  let h := fun v => least_witness (reaches v)
  let r := fun v => Classical.choose (h v)
  have spec (v : Fin n) : WalkToDefect G (r v) v ∧ ∀ j, WalkToDefect G j v → r v ≤ j :=
    Classical.choose_spec (h v)
  apply strongColoring_of_deletion_order (w := 3) cap r
  intro v
  cases eq : r v with
  | zero =>
    have small := (spec v).1
    rw [eq] at small
    exact Nat.le_trans (cut_degree_le ..) small
  | succ t =>
    have path := (spec v).1
    rw [eq] at path
    obtain ⟨u,hu,short⟩ := path
    have early := (spec u).2 t short
    have sub : nbr (afterCut G r (t+1)) v ⊆ (nbr G v).erase u := by
      intro x hx
      have hx' := mem_nbr.mp hx
      simp [afterCut] at hx'
      apply (List.mem_erase_of_ne (show x ≠ u by rintro rfl; omega)).mpr
      exact mem_nbr.mpr hx'.2
    have sz := (show (nbr (afterCut G r (t+1)) v).Nodup from
      List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)).length_le_of_subset sub
    rw [List.length_erase_of_mem (mem_nbr.mpr hu)] at sz
    change (afterCut G r (t+1)).degree v ≤ G.degree v - 1 at sz
    have := cap v
    omega

private def star (G : FinGraph n) (x : Fin n) := (nbr G x).map (edge x)

private theorem in_star {G : FinGraph n} {u v : Fin n} (h : G.adj u v = true) :
    edge u v ∈ star G u := List.mem_map.mpr ⟨v,mem_nbr.mpr h,rfl⟩

private def arm (G : FinGraph n) (a b w : Fin n) := ((nbr G a).erase b).erase w

private theorem arm_mem {G : FinGraph n} {a b w x : Fin n} :
    x ∈ arm G a b w ↔ G.adj a x = true ∧ x ≠ b ∧ x ≠ w := by
  have hn : (nbr G a).Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)
  have hn' := hn.erase b
  by_cases hb : x = b <;> by_cases hw : x = w
  · subst x; subst w; simp [arm,(hn.erase b).not_mem_erase]
  · subst x; simp [arm,List.mem_erase_of_ne hw,hn.not_mem_erase]
  · subst x; simp [arm,hn'.not_mem_erase]
  · simp [arm,List.mem_erase_of_ne hw,List.mem_erase_of_ne hb,mem_nbr,hb,hw]

private theorem arm_length {G : FinGraph n} (cap : G.MaxDegAtMost 4) {a b w : Fin n}
    (ab : G.adj a b = true) (aw : G.adj a w = true) (wb : w ≠ b) :
    (arm G a b w).length ≤ 2 := by
  simp only [arm,List.length_erase_of_mem ((List.mem_erase_of_ne wb).mpr (mem_nbr.mpr aw)),
    List.length_erase_of_mem (mem_nbr.mpr ab)]
  change G.degree a - 1 - 1 ≤ 2
  have := cap a; omega

/-- The endpoints have a common neighbor. For adjacent endpoints this means their edge is in a triangle. -/
def HasCommonNeighbor (G : FinGraph n) (a b : Fin n) : Prop :=
  ∃ u, G.adj a u = true ∧ G.adj b u = true

private theorem common_symm {G : FinGraph n} {a b : Fin n} :
    HasCommonNeighbor G a b ↔ HasCommonNeighbor G b a := by
  unfold HasCommonNeighbor
  simp [And.comm]

private theorem arm_saving {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (matched : ∀ a x y, G.adj a x = true → G.adj a y = true →
      ¬HasCommonNeighbor G a x → ¬HasCommonNeighbor G a y → x = y)
    {a b w : Fin n} (small : (arm G a b w).length ≤ 2)
    (sep : ∀ x ∈ arm G a b w, G.adj b x = false) :
    ∃ l : List (Edge n), l.length ≤ 7 ∧ ∀ x ∈ arm G a b w, ∀ v, G.adj x v = true →
      edge x v ∈ l ∨ edge x v ∈ star G w := by
  cases eq : arm G a b w with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x tail =>
    cases tail with
    | nil =>
      refine ⟨star G x,by simp only [star,List.length_map]; change G.degree x ≤ 7; have := cap x; omega,?_⟩
      simpa using fun v (hv : G.adj x v = true) => Or.inl (b := edge x v ∈ star G w) (in_star hv)
    | cons y tail =>
      have ht : tail = [] := by rw [eq] at small; simpa using small
      subst tail
      have both (p q : Fin n) (members : ∀ u, u ∈ arm G a b w ↔ u = p ∨ u = q)
          (hh : HasCommonNeighbor G a p) :
          ∃ l : List (Edge n), l.length ≤ 7 ∧ ∀ z ∈ arm G a b w, ∀ v, G.adj z v = true →
            edge z v ∈ l ∨ edge z v ∈ star G w := by
        have hx := (members p).mpr (Or.inl rfl)
        obtain ⟨u,hu,hxu⟩ := hh
        have ne : u ≠ b := by intro he; subst u; rw [G.symm,sep p hx] at hxu; contradiction
        have other : u = w ∨ u = q := by
          by_cases he : u = w
          · exact Or.inl he
          have hm := (arm_mem (G := G) (a := a)).mpr ⟨hu,ne,he⟩
          rw [members] at hm
          have ux : u ≠ p := by intro z; subst u; rw [G.loopless] at hxu; contradiction
          exact Or.inr (by simpa [ux] using hm)
        refine ⟨((nbr G p).erase u).map (edge p) ++ star G q,?_,?_⟩
        · simp only [star,List.length_append,List.length_map,List.length_erase_of_mem (mem_nbr.mpr hxu)]
          change G.degree p - 1 + G.degree q ≤ 7
          have := cap p; have := cap q; omega
        · intro z hz v hv
          rw [members] at hz
          simp only [List.mem_append]
          rcases hz with rfl | rfl
          · by_cases h : v = u
            · subst v
              rw [edge_comm]
              have rev : G.adj u z = true := by rwa [G.symm]
              rcases other with rfl | rfl
              · exact Or.inr (in_star rev)
              · exact Or.inl (Or.inr (in_star rev))
            · exact Or.inl (Or.inl (List.mem_map.mpr ⟨v,(List.mem_erase_of_ne h).mpr (mem_nbr.mpr hv),rfl⟩))
          · exact Or.inl (Or.inr (in_star hv))
      have mem (u : Fin n) : u ∈ arm G a b w ↔ u = x ∨ u = y := by simp [eq]
      by_cases tx : HasCommonNeighbor G a x
      · simpa only [eq] using both x y mem tx
      · by_cases ty : HasCommonNeighbor G a y
        · simpa only [eq] using both y x (fun u => (mem u).trans Or.comm) ty
        · have hx := (mem x).mpr (Or.inl rfl)
          have hy := (mem y).mpr (Or.inr rfl)
          have xy := matched a x y (arm_mem.mp hx).1 (arm_mem.mp hy).1 tx ty
          subst y
          exact ⟨star G x,by simp only [star,List.length_map]; change G.degree x ≤ 7; have := cap x; omega,
            by intro z hz v hv; simp at hz; subst z; exact Or.inl (in_star hv)⟩

private theorem triangle_blockers {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (matched : ∀ a x y, G.adj a x = true → G.adj a y = true →
      ¬HasCommonNeighbor G a x → ¬HasCommonNeighbor G a y → x = y)
    (a b : Fin n) (ab : G.adj a b = true) (common : HasCommonNeighbor G a b) :
    ∃ l : List (Edge n), l.length ≤ 18 ∧ side G a b ++ side G b a ⊆ l := by
  obtain ⟨w,aw,bw⟩ := common
  have ba : G.adj b a = true := by rwa [G.symm]
  have ne {u v : Fin n} (h : G.adj u v = true) : v ≠ u := by
    intro he; subst v; rw [G.loopless] at h; contradiction
  let s := arm G a b w
  let t := arm G b a w
  have hs : s.length ≤ 2 := arm_length cap ab aw (ne bw)
  have ht : t.length ≤ 2 := arm_length cap ba bw (ne aw)
  suffices pieces : ∃ l : List (Edge n), l.length ≤ 18 ∧
      ∀ u, u = w ∨ u ∈ s ∨ u ∈ t → ∀ v, G.adj u v = true → edge u v ∈ l by
    obtain ⟨l,len,mem⟩ := pieces
    refine ⟨l,len,?_⟩
    intro e he
    have one {a b : Fin n} (he : e ∈ side G a b) :
        ∃ u v, G.adj a u = true ∧ u ≠ b ∧ G.adj u v = true ∧ edge u v = e := by
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp he
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp hm
      have hn : (nbr G a).Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)
      exact ⟨u,v,mem_nbr.mp (List.mem_of_mem_erase hu),fun eq => by subst u; exact hn.not_mem_erase hu,
        mem_nbr.mp hv,eq⟩
    rcases List.mem_append.mp he with h | h
    · obtain ⟨u,v,hu,une,hv,rfl⟩ := one h
      apply mem _ _ _ hv
      by_cases h : u = w
      · exact Or.inl h
      · exact Or.inr (Or.inl (arm_mem.mpr ⟨hu,une,h⟩))
    · obtain ⟨u,v,hu,une,hv,rfl⟩ := one h
      apply mem _ _ _ hv
      by_cases h : u = w
      · exact Or.inl h
      · exact Or.inr (Or.inr (arm_mem.mpr ⟨hu,une,h⟩))
  by_cases overlap : ∃ x, x ∈ s ∧ x ∈ t
  · obtain ⟨x,hx,hy⟩ := overlap
    let centers := w :: (s ++ t.erase x)
    have len : centers.length ≤ 4 := by simp [centers,List.length_erase_of_mem hy]; omega
    refine ⟨centers.flatMap (star G),?_,?_⟩
    · have := flat_bound centers (star G) 4 (fun v _ => by simpa [star,nbr,degree] using cap v)
      omega
    · intro u hu v hv
      apply List.mem_flatMap.mpr
      refine ⟨u,?_,in_star hv⟩
      simp only [centers,List.mem_cons,List.mem_append]
      by_cases he : u = x
      · subst u; exact Or.inr (Or.inl hx)
      · rwa [List.mem_erase_of_ne he]
  · have dis {a b : Fin n} (no : ¬ ∃ u, u ∈ arm G a b w ∧ u ∈ arm G b a w) :
        ∀ x ∈ arm G a b w, G.adj b x = false := by
      intro x hx
      have ⟨ax,_,xw⟩ := arm_mem.mp hx
      cases eq : G.adj b x with
      | false => rfl
      | true => exact False.elim (no ⟨x,hx,arm_mem.mpr ⟨eq,ne ax,xw⟩⟩)
    obtain ⟨l,hl,ml⟩ := arm_saving cap matched hs (dis overlap)
    obtain ⟨r,hr,mr⟩ := arm_saving cap matched ht (dis (fun ⟨x,hx,hy⟩ => overlap ⟨x,hy,hx⟩))
    refine ⟨star G w ++ l ++ r,?_,?_⟩
    · simp only [List.length_append,star,List.length_map]
      change G.degree w + l.length + r.length ≤ 18
      have := cap w; omega
    · intro u hu v hv
      simp only [List.mem_append]
      rcases hu with rfl | h | h
      · exact Or.inl (Or.inl (in_star hv))
      · have := ml _ h _ hv; grind
      · have := mr _ h _ hv; grind

/-- If the edges outside triangles form a matching, 19 colors suffice. -/
theorem triangle_matching_19 {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (matched : ∀ a x y, G.adj a x = true → G.adj a y = true →
      ¬HasCommonNeighbor G a x → ¬HasCommonNeighbor G a y → x = y) :
    G.HasStrongEdgeColoring 19 := by
  classical
  let exceptional := fun u => ∃ v, G.adj u v = true ∧ ¬HasCommonNeighbor G u v
  let label := fun u => if h : exceptional u then edge u (Classical.choose h) else (u,u)
  have label_hit {u v : Fin n} (h : G.adj u v = true) (no : ¬HasCommonNeighbor G u v) :
      label u = edge u v := by
    have h' : exceptional u := ⟨v,h,no⟩
    have spec := Classical.choose_spec h'
    simp only [label,dite_eq_left h']
    rw [matched _ _ _ spec.1 h spec.2 no]
  let rank := fun (e : Edge n) => if HasCommonNeighbor G e.1 e.2 then 0 else 1
  let lists := fun (e : Edge n) => if h : G.adj e.1 e.2 = true ∧ HasCommonNeighbor G e.1 e.2
    then Classical.choose (triangle_blockers cap matched _ _ h.1 h.2)
    else ((nbr G e.1 ++ nbr G e.2).map label)
  apply strongColoring_of_conflict_order G 19 (by decide) rank lists
  · intro e he _
    by_cases h : G.adj e.1 e.2 = true ∧ HasCommonNeighbor G e.1 e.2
    · simp only [lists,dite_eq_left h]
      exact Nat.lt_succ_of_le (Classical.choose_spec (triangle_blockers cap matched _ _ h.1 h.2)).1
    · simp only [lists,dite_eq_right h,List.length_map,List.length_append]
      change G.degree e.1 + G.degree e.2 < 19
      have := cap e.1; have := cap e.2; omega
  · intro e f he hf _ ord hd hc le
    have mem := cover hf hd hc
    by_cases h : G.adj e.1 e.2 = true ∧ HasCommonNeighbor G e.1 e.2
    · have hit := (Classical.choose_spec (triangle_blockers cap matched _ _ h.1 h.2)).2 mem
      simpa only [lists,dite_eq_left h,edge,ite_eq_left ord] using hit
    · have ne : ¬HasCommonNeighbor G e.1 e.2 := fun p => h ⟨he,p⟩
      have nf : ¬HasCommonNeighbor G f.1 f.2 := by intro p; simp [rank,ne,p] at le
      have fedge : edge f.1 f.2 = f := by simp [edge,ord]
      simp only [lists,dite_eq_right h]
      apply List.mem_map.mpr
      have from_side {a b : Fin n} (hs : edge f.1 f.2 ∈ side G a b) :
          ∃ u ∈ nbr G a, label u = f := by
        obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hs
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp hm
        have no : ¬HasCommonNeighbor G u v := by
          rw [fedge] at eq
          rcases edge_cases u v with h | h <;> rw [h] at eq <;> subst f
          · exact nf
          · exact fun p => nf (common_symm.mp p)
        exact ⟨u,List.mem_of_mem_erase hu,(label_hit (mem_nbr.mp hv) no).trans (eq.trans fedge)⟩
      rcases List.mem_append.mp mem with s | s
      · obtain ⟨u,hu,eq⟩ := from_side s
        exact ⟨u,List.mem_append.mpr (Or.inl hu),eq⟩
      · obtain ⟨u,hu,eq⟩ := from_side s
        exact ⟨u,List.mem_append.mpr (Or.inr hu),eq⟩

/-- If every edge lies in a triangle, 19 strong colors suffice at maximum degree four. -/
theorem triangle_covered_19 {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (tri : ∀ a b, G.adj a b = true → HasCommonNeighbor G a b) :
    G.HasStrongEdgeColoring 19 :=
  triangle_matching_19 cap fun a x _ h _ no _ => False.elim (no (tri a x h))

/-- Hall extension for the three remaining triangle edges. The common list holds the
    colors of the spokes. Each arm list holds colors one further step from its vertex. -/
theorem triangle_lists_20 (s p q r : List (Fin 20))
    (hs : s.length ≤ 6) (hp : p.length ≤ 6) (hq : q.length ≤ 6) (hr : r.length ≤ 6) :
    ∃ a b c : Fin 20, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      a ∉ s ++ p ++ q ∧ b ∉ s ++ q ++ r ∧ c ∉ s ++ p ++ r := by
  let A := s ++ p ++ q
  let B := s ++ q ++ r
  let C := s ++ p ++ r
  have small : A.length ≤ 18 ∧ B.length ≤ 18 ∧ C.length ≤ 18 := by
    simp only [A,B,C,List.length_append]; omega
  obtain ⟨a,ha⟩ := fresh A (by omega)
  obtain ⟨b,hb⟩ := fresh (a :: B) (by simp; omega)
  have hab : a ≠ b := fun h => hb (by simp [h])
  have hb' : b ∉ B := fun h => hb (List.mem_cons_of_mem _ h)
  by_cases done : ∃ c, c ≠ a ∧ c ≠ b ∧ c ∉ C
  · obtain ⟨c,x,y,z⟩ := done
    exact ⟨a,b,c,hab,Ne.symm y,Ne.symm x,ha,hb',z⟩
  have both (x y : Fin 20) (ne : x ≠ y) (eq : x = a ∨ x = b) (ey : y = a ∨ y = b) : x ∉ C := by
    intro hx
    obtain ⟨z,hz⟩ := fresh (y::C) (by simp; omega)
    exact done ⟨z,by grind,by grind,by grind⟩
  have ac := both a b hab (Or.inl rfl) (Or.inr rfl)
  have bc := both b a (Ne.symm hab) (Or.inr rfl) (Or.inl rfl)
  let D := a :: b :: s
  have len : D.length ≤ 8 := by simp [D]; omega
  suffices free : ∃ z, z ∉ D ∧ (z ∉ p ++ q ∨ z ∉ q ++ r ∨ z ∉ p ++ r) by
    obtain ⟨z,hz,where'⟩ := free
    simp only [D,List.mem_cons,not_or] at hz
    rcases where' with x | y | w
    · exact ⟨z,b,a,hz.2.1,Ne.symm hab,hz.1,by simp_all [A,List.mem_append],hb',ac⟩
    · exact ⟨a,z,b,Ne.symm hz.1,hz.2.1,hab,ha,by simp_all [B,List.mem_append],bc⟩
    · exact False.elim (done ⟨z,hz.1,hz.2.1,by simp_all [C,List.mem_append] <;> grind⟩)
  apply Classical.byContradiction
  intro no
  have covered (x : Fin 20) (h : x ∉ D) : (x ∈ p ∨ x ∈ q) ∧ (x ∈ q ∨ x ∈ r) ∧
      (x ∈ p ∨ x ∈ r) := by
    simp_all [List.mem_append] <;> grind
  obtain ⟨x,hx⟩ := fresh (D ++ q) (by simp; omega)
  simp only [List.mem_append,not_or] at hx
  have ⟨hx₁,hx₂,_⟩ := covered x hx.1
  have xp : x ∈ p := hx₁.resolve_right hx.2
  have xr : x ∈ r := hx₂.resolve_left hx.2
  obtain ⟨y,hy⟩ := fresh (D ++ p.erase x ++ r) (by simp [List.length_erase_of_mem xp]; omega)
  simp only [List.mem_append,not_or] at hy
  have yp := (covered y hy.1.1).2.2.resolve_right hy.2
  have yx : y ≠ x := fun h => hy.2 (h ▸ xr)
  exact hy.1.2 ((List.mem_erase_of_ne yx).mpr yp)

/-- With only the three edges of a triangle left blank, they have distinct
    simultaneously available colors. Exterior conflicts are measured in G. -/
theorem triangle_available_colors {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    {a b w : Fin n} (ab : G.adj a b = true) (bw : G.adj b w = true) (wa : G.adj w a = true)
    (c : Fin n → Fin n → Fin 20) (sym : ∀ u v, G.adj u v = true → c u v = c v u) :
    let core := fun v => v = a ∨ v = b ∨ v = w
    let available := fun u v (color : Fin 20) => ∀ x y, G.adj x y = true →
      ¬(core x ∧ core y) → G.EdgesConflict u v x y → color ≠ c x y
    ∃ i j k : Fin 20, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      available a b i ∧ available b w j ∧ available a w k := by
  classical
  let core := fun v => v = a ∨ v = b ∨ v = w
  let ext := fun v => (nbr G v).filter (fun x => decide (¬core x))
  have ext_mem {u v} : v ∈ ext u ↔ G.adj u v = true ∧ ¬core v := by simp [ext,mem_nbr]
  have rev {u v} (h : G.adj u v = true) : G.adj v u = true := by rwa [G.symm]
  have ne {u v} (h : G.adj u v = true) : v ≠ u := by
    intro eq; subst v; rw [G.loopless] at h; contradiction
  have count {u v z} (uv : G.adj u v = true) (uz : G.adj u z = true) (zv : z ≠ v)
      (vc : core v) (zc : core z) : (ext u).length ≤ 2 := by
    apply Nat.le_trans _ (arm_length cap uv uz zv)
    apply List.Nodup.length_le_of_subset
      (List.Pairwise.sublist List.filter_sublist
        (List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)))
    intro x hx
    have ⟨h,m⟩ := ext_mem.mp hx
    exact arm_mem.mpr ⟨h,fun eq => m (eq ▸ vc),fun eq => m (eq ▸ zc)⟩
  have ca : core a := Or.inl rfl
  have cb : core b := Or.inr (Or.inl rfl)
  have cw : core w := Or.inr (Or.inr rfl)
  have la := count ab (rev wa) (ne bw) cb cw
  have lb := count (rev ab) bw (ne (rev wa)) ca cw
  have lw := count wa (rev bw) (ne ab) ca cb
  let spoke := fun v => (ext v).map (c v)
  let S := spoke a ++ spoke b ++ spoke w
  let F := fun u => (ext u).flatMap fun v => ((nbr G v).erase u).map (c v)
  have sf : S.length ≤ 6 := by simp only [S,spoke,List.length_append,List.length_map]; omega
  have ff (u : Fin n) (h : (ext u).length ≤ 2) : (F u).length ≤ 6 := by
    apply Nat.le_trans (flat_bound _ _ 3 ?_) (by omega)
    intro x hx
    have xu := rev (ext_mem.mp hx).1
    simp only [List.length_map,List.length_erase_of_mem (mem_nbr.mpr xu)]
    change G.degree x - 1 ≤ 3
    have := cap x; omega
  obtain ⟨i,j,k,ij,jk,ik,hi,hj,hk⟩ := triangle_lists_20 S (F a) (F b) (F w)
    sf (ff _ la) (ff _ lb) (ff _ lw)
  have touch {u v} (uv : G.adj u v = true) (cu : core u) (nv : ¬core v) : c u v ∈ S := by
    have m : c u v ∈ spoke u := List.mem_map.mpr ⟨v,ext_mem.mpr ⟨uv,nv⟩,rfl⟩
    rcases cu with rfl | rfl | rfl <;> simp_all [S,List.mem_append]
  have far {u x y} (ux : G.adj u x = true) (xy : G.adj x y = true) (nx : ¬core x)
      (yu : y ≠ u) : c x y ∈ F u := List.mem_flatMap.mpr
    ⟨x,ext_mem.mpr ⟨ux,nx⟩,List.mem_map.mpr ⟨y,(List.mem_erase_of_ne yu).mpr (mem_nbr.mpr xy),rfl⟩⟩
  have safe {u v : Fin n} (cu : core u) (cv : core v) {z : Fin 20}
      (free : z ∉ S ++ F u ++ F v) (x y : Fin n) (xy : G.adj x y = true)
      (out : ¬(core x ∧ core y)) (con : G.EdgesConflict u v x y) : z ≠ c x y := by
    intro eq
    apply free
    rw [eq]
    simp only [List.mem_append]
    by_cases cx : core x
    · exact Or.inl (Or.inl (touch xy cx (fun cy => out ⟨cx,cy⟩)))
    by_cases cy : core y
    · rw [sym _ _ xy]
      exact Or.inl (Or.inl (touch (rev xy) cy cx))
    unfold EdgesConflict at con
    have yx := rev xy
    have swap := sym _ _ xy
    grind
  exact ⟨i,j,k,ij,jk,ik,safe ca cb hi,safe cb cw hj,safe ca cw hk⟩

private def triangleAt (G : FinGraph n) (a : Fin n) : Prop :=
  ∃ x y, G.adj a x = true ∧ G.adj a y = true ∧ G.adj x y = true

private def rootWalk (G : FinGraph n) : Nat → Fin n → Prop
  | 0, v => G.degree v ≤ 3 ∨ triangleAt G v
  | t+1, v => ∃ u, G.adj v u = true ∧ rootWalk G t u

private theorem neighborsDistinct {G : FinGraph n} {a b : Fin n}
    (h : G.adj a b = true) : a ≠ b := by
  rintro rfl
  simp [G.loopless] at h

private theorem side_source {G : FinGraph n} {a b : Fin n} {e : Edge n}
    (h : e ∈ side G a b) :
    ∃ u v, G.adj a u = true ∧ u ≠ b ∧ G.adj u v = true ∧ edge u v = e := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hm
  have nd : (nbr G a).Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)
  exact ⟨u,v,mem_nbr.mp (List.mem_of_mem_erase hu),fun eq => by subst u; exact nd.not_mem_erase hu,
    mem_nbr.mp hv,eq⟩

private theorem triangle_twenty {G : FinGraph n} (cap : G.MaxDegAtMost 4) {a b : Fin n}
    (ab : G.adj a b = true) (tri : HasCommonNeighbor G a b) :
    ∃ l : List (Edge n), l.length ≤ 20 ∧ side G a b ++ side G b a ⊆ l := by
  obtain ⟨w,aw,bw⟩ := tri
  have ba : G.adj b a = true := by rwa [G.symm]
  let centers := w :: (arm G a b w ++ arm G b a w)
  refine ⟨centers.flatMap (star G), ?_, ?_⟩
  · have L := arm_length cap ab aw (neighborsDistinct bw).symm
    have R := arm_length cap ba bw (neighborsDistinct aw).symm
    have := flat_bound centers (star G) 4 (fun v _ => by simpa [star,nbr,degree] using cap v)
    simp only [centers,List.length_cons,List.length_append] at this ⊢
    omega
  · intro e he
    rcases List.mem_append.mp he with h | h <;>
      obtain ⟨u,v,hu,ne,hv,rfl⟩ := side_source h <;>
      apply List.mem_flatMap.mpr <;> refine ⟨u,?_,in_star hv⟩ <;>
      simp only [centers,List.mem_cons,List.mem_append,arm_mem] <;> grind

private theorem spoke_side {G : FinGraph n} (cap : G.MaxDegAtMost 4) {a b : Fin n}
    (ab : G.adj a b = true) (ha : triangleAt G a) (outside : ¬HasCommonNeighbor G a b) :
    ∃ l : List (Edge n), l.length ≤ 8 ∧ ∀ e ∈ side G a b,
      ¬HasCommonNeighbor G e.1 e.2 → e ∈ l := by
  obtain ⟨x,y,ax,ay,xy⟩ := ha
  have yx : G.adj y x = true := by rwa [G.symm]
  have xa : G.adj x a = true := by rwa [G.symm]
  have ya : G.adj y a = true := by rwa [G.symm]
  have xb : x ≠ b := by rintro rfl; exact outside ⟨y,ay,xy⟩
  have yb : y ≠ b := by rintro rfl; exact outside ⟨x,ax,yx⟩
  let others := (arm G a b x).erase y
  have ym : y ∈ arm G a b x := arm_mem.mpr ⟨ay,yb,(neighborsDistinct xy).symm⟩
  have lo : others.length ≤ 1 := by
    simp only [others,List.length_erase_of_mem ym]
    have := arm_length cap ab ax xb
    omega
  let rest := others.flatMap (star G)
  let left := (arm G x a y).map (edge x)
  let right := (arm G y a x).map (edge y)
  refine ⟨rest ++ left ++ right,?_,?_⟩
  · have := flat_bound others (star G) 4 (fun v _ => by simpa [star,nbr,degree] using cap v)
    have := arm_length cap xa xy (neighborsDistinct ay).symm
    have := arm_length cap ya yx (neighborsDistinct ax).symm
    simp only [List.length_append,left,right,List.length_map,rest]
    omega
  · intro e he no
    obtain ⟨u,v,hu,ub,hv,rfl⟩ := side_source he
    have uv : ¬HasCommonNeighbor G u v := by
      rcases edge_cases u v with h | h <;> rw [h] at no
      · exact no
      · exact fun h => no (common_symm.mp h)
    simp only [List.mem_append]
    by_cases ux : u = x
    · subst u
      apply Or.inl ∘ Or.inr
      apply List.mem_map.mpr
      exact ⟨v,arm_mem.mpr ⟨hv,fun h => by subst v; exact uv ⟨y,xy,ay⟩,
        fun h => by subst v; exact uv ⟨a,xa,ya⟩⟩,rfl⟩
    by_cases uy : u = y
    · subst u
      apply Or.inr
      apply List.mem_map.mpr
      exact ⟨v,arm_mem.mpr ⟨hv,fun h => by subst v; exact uv ⟨x,yx,ax⟩,
        fun h => by subst v; exact uv ⟨a,ya,xa⟩⟩,rfl⟩
    exact Or.inl (Or.inl (List.mem_flatMap.mpr ⟨u,
      (List.mem_erase_of_ne uy).mpr (arm_mem.mpr ⟨hu,ub,ux⟩),in_star hv⟩))

private theorem nontriangle_side {G : FinGraph n} (cap : G.MaxDegAtMost 4) {a b : Fin n}
    (ab : G.adj a b = true) (outside : ¬HasCommonNeighbor G a b)
    (root : G.degree a ≤ 3 ∨ triangleAt G a) :
    ∃ l : List (Edge n), l.length ≤ 8 ∧ ∀ e ∈ side G a b,
      ¬HasCommonNeighbor G e.1 e.2 → e ∈ l := by
  rcases root with small | tri
  · exact ⟨side G a b,by have := side_bound ab (fun u _ _ => cap u); omega,fun _ h _ => h⟩
  · exact spoke_side cap ab tri outside

private theorem root_blockers {G : FinGraph n} (cap : G.MaxDegAtMost 4) {a b : Fin n}
    (ab : G.adj a b = true) (outside : ¬HasCommonNeighbor G a b)
    (root : (G.degree a ≤ 3 ∨ triangleAt G a) ∨ (G.degree b ≤ 3 ∨ triangleAt G b)) :
    ∃ l : List (Edge n), l.length ≤ 20 ∧ ∀ e ∈ side G a b ++ side G b a,
      ¬HasCommonNeighbor G e.1 e.2 → e ∈ l := by
  have ba : G.adj b a = true := by rwa [G.symm]
  have both {a b : Fin n} (ab : G.adj a b = true) (ba : G.adj b a = true)
      (no : ¬HasCommonNeighbor G a b) (h : G.degree a ≤ 3 ∨ triangleAt G a) :
      ∃ l : List (Edge n), l.length ≤ 20 ∧ ∀ e ∈ side G a b ++ side G b a,
        ¬HasCommonNeighbor G e.1 e.2 → e ∈ l := by
    obtain ⟨s,sz,hit⟩ := nontriangle_side cap ab no h
    refine ⟨s ++ side G b a,?_,?_⟩
    · simp only [List.length_append]
      have := side_bound ba (fun u _ _ => cap u)
      have := cap b
      omega
    · intro e he ne
      exact List.mem_append.mpr ((List.mem_append.mp he).imp (fun h => hit e h ne) id)
  rcases root with h | h
  · exact both ab ba outside h
  · obtain ⟨l,len,mem⟩ := both ba ab (fun h => outside (common_symm.mp h)) h
    exact ⟨l,len,fun e he => mem e (List.mem_append.mpr (List.mem_append.mp he).symm)⟩

/-- Cranston's 21-color triangle case. Every vertex can reach a deficient vertex or a triangle. -/
private theorem root_walk_21 {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (reaches : ∀ v, ∃ t, rootWalk G t v) : G.HasStrongEdgeColoring 21 := by
  classical
  let r := fun v => Classical.choose (least_witness (reaches v))
  have spec (v : Fin n) : rootWalk G (r v) v ∧ ∀ j, rootWalk G j v → r v ≤ j :=
    Classical.choose_spec (least_witness (reaches v))
  let level := fun (e : Edge n) => min (r e.1) (r e.2)
  let rank := fun (e : Edge n) => if HasCommonNeighbor G e.1 e.2 then 0 else level e + 1
  have existsList (e : Edge n) (he : G.adj e.1 e.2 = true) :
      ∃ l : List (Edge n), l.length ≤ 20 ∧ ∀ f : Edge n, G.adj f.1 f.2 = true →
        f.1 ≤ f.2 → ¬ SameUnorderedEdge e.1 e.2 f.1 f.2 → G.EdgesConflict e.1 e.2 f.1 f.2 →
        rank e ≤ rank f → f ∈ l := by
    by_cases tri : HasCommonNeighbor G e.1 e.2
    · obtain ⟨l,len,mem⟩ := triangle_twenty cap he tri
      exact ⟨l,len,fun f hf ord hd hc _ => by simpa [edge,ord] using mem (cover hf hd hc)⟩
    have non {f : Edge n} (le : rank e ≤ rank f) : ¬HasCommonNeighbor G f.1 f.2 := by
      intro p; simp [rank,tri,p] at le
    by_cases zero : level e = 0
    · have root (v : Fin n) (h : r v = 0) : G.degree v ≤ 3 ∨ triangleAt G v := by
        have := (spec v).1; rwa [h] at this
      have z : r e.1 = 0 ∨ r e.2 = 0 := by change min _ _ = 0 at zero; omega
      obtain ⟨l,len,mem⟩ := root_blockers cap he tri (z.imp (root _) (root _))
      refine ⟨l,len,?_⟩
      intro f hf ord hd hc le
      have sub := cover hf hd hc
      simp only [edge,ite_eq_left ord] at sub
      exact mem f sub (non le)
    let t := level e
    let H := afterCut G r t
    have liftE {a b : Fin n} (al : t ≤ r a) (bl : t ≤ r b) (ab : G.adj a b = true) :
        H.adj a b = true := by simp [H,afterCut,al,bl,ab]
    have al : t ≤ r e.1 := Nat.min_le_left ..
    have ar : t ≤ r e.2 := Nat.min_le_right ..
    have eh := liftE al ar he
    have small (v : Fin n) (eq : r v = t) : H.degree v ≤ 3 := by
      have nz : t ≠ 0 := zero
      obtain ⟨s,es⟩ : ∃ s, t = s+1 := ⟨t-1,by omega⟩
      have walk := (spec v).1
      rw [eq,es] at walk
      obtain ⟨u,vu,wu⟩ := walk
      have early := (spec u).2 s wu
      have sub : nbr H v ⊆ (nbr G v).erase u := by
        intro x hx
        have h := mem_nbr.mp hx
        simp [H,afterCut] at h
        exact (List.mem_erase_of_ne (by rintro rfl; omega)).mpr (mem_nbr.mpr h.2)
      have sz := (show (nbr H v).Nodup from
        List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)).length_le_of_subset sub
      rw [List.length_erase_of_mem (mem_nbr.mpr vu)] at sz
      change H.degree v ≤ G.degree v - 1 at sz
      have := cap v
      omega
    have dc (v : Fin n) : H.degree v ≤ 4 := Nat.le_trans (cut_degree_le ..) (cap v)
    refine ⟨side H e.1 e.2 ++ side H e.2 e.1,?_,?_⟩
    · have one := side_bound eh (fun x _ _ => dc x)
      have two := side_bound (show H.adj e.2 e.1 = true by rwa [H.symm]) (fun x _ _ => dc x)
      have a := dc e.1
      have b := dc e.2
      simp only [List.length_append]
      by_cases cmp : r e.1 ≤ r e.2
      · have := small e.1 (Nat.min_eq_left cmp).symm; omega
      · have := small e.2 (Nat.min_eq_right (by omega)).symm; omega
    · intro f hf ord hd hc le
      have lev : t ≤ level f := by simpa [rank,tri,non le,t] using le
      have fl := Nat.le_trans lev (Nat.min_le_left (r f.1) (r f.2))
      have fr := Nat.le_trans lev (Nat.min_le_right (r f.1) (r f.2))
      have conf : H.EdgesConflict e.1 e.2 f.1 f.2 := by
        simpa [H,afterCut,EdgesConflict,al,ar,fl,fr] using hc
      simpa [edge,ord] using cover (liftE fl fr hf) hd conf
  let bl := fun (e : Edge n) => if h : G.adj e.1 e.2 = true then (existsList e h).choose else []
  apply strongColoring_of_conflict_order G 21 (by decide) rank bl
  · intro e he _
    simpa [bl,he] using Nat.lt_succ_of_le (existsList e he).choose_spec.1
  · intro e f he hf _ ord hd hc le
    simpa [bl,he] using (existsList e he).choose_spec.2 f hf ord hd hc le

/-- A connected quartic-or-lower graph containing a triangle has a strong 21-coloring. -/
theorem delta4_connected_triangle_21 {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (conn : ∀ u v, SameComponent G u v) {a b c : Fin n}
    (ab : G.adj a b = true) (ac : G.adj a c = true) (bc : G.adj b c = true) :
    G.HasStrongEdgeColoring 21 := by
  classical
  apply root_walk_21 cap
  let P := fun v => ∃ t, rootWalk G t v
  have step {v w} (vw : G.adj v w = true) (h : P w) : P v := by
    obtain ⟨t,ht⟩ := h
    exact ⟨t+1,w,vw,ht⟩
  have same : ∀ v w, G.adj v w = true → decide (P v) = decide (P w) := by
    intro v w vw
    have wv : G.adj w v = true := by rwa [G.symm]
    simp only [decide_eq_decide]; exact ⟨step wv,step vw⟩
  have ha : P a := ⟨0,Or.inr ⟨b,c,ab,ac,bc⟩⟩
  intro v
  have eq := conn a v (fun u => decide (P u)) same
  simpa only [decide_eq_true ha, Bool.true_eq, decide_eq_true_eq] using eq

/-- At least q different edges opposite ab on squares, stored in endpoint order. -/
def HasOppositeEdges (G : FinGraph n) (a b : Fin n) (q : Nat) : Prop :=
  ∃ l : List (Fin n × Fin n), l.Nodup ∧ q ≤ l.length ∧ ∀ e ∈ l,
    e.1 ≤ e.2 ∧ G.adj e.1 e.2 = true ∧
    ((G.adj a e.1 = true ∧ e.1 ≠ b ∧ G.adj b e.2 = true ∧ e.2 ≠ a) ∨
     (G.adj a e.2 = true ∧ e.2 ≠ b ∧ G.adj b e.1 = true ∧ e.1 ≠ a))

private theorem opposite_cover {G : FinGraph n} (cap : G.MaxDegAtMost 4) {a b : Fin n}
    (ab : G.adj a b = true) (rich : HasOppositeEdges G a b q) :
    ∃ l : List (Edge n), l.length + q ≤ 24 ∧ side G a b ++ side G b a ⊆ l := by
  obtain ⟨s,nd,qle,mem⟩ := rich
  have ba : G.adj b a = true := by rwa [G.symm]
  let A := side G a b
  let B := side G b a
  have inBoth {e : Edge n} (he : e ∈ s) : e ∈ A ∧ e ∈ B := by
    obtain ⟨ord,xy,h⟩ := mem e he
    have yx : G.adj e.2 e.1 = true := by rwa [G.symm]
    have fwd : edge e.1 e.2 = e := by simp [edge,ord]
    have rev : edge e.2 e.1 = e := (edge_comm ..).trans fwd
    rcases h with ⟨ax,xb,by',ya⟩ | ⟨ay,yb,bx,xa⟩
    · exact ⟨fwd ▸ side_mem ax xb xy,rev ▸ side_mem by' ya yx⟩
    · exact ⟨rev ▸ side_mem ay yb yx,fwd ▸ side_mem bx xa xy⟩
  let hit := fun e => s.contains e
  refine ⟨A ++ B.filter (fun e => !hit e),?_,?_⟩
  · have sub : s ⊆ B.filter hit := fun e he => List.mem_filter.mpr ⟨(inBoth he).2,by simpa [hit] using he⟩
    have sz := nd.length_le_of_subset sub
    have total := (List.filter_append_perm hit B).length_eq
    simp only [List.length_append] at total ⊢
    have l := side_bound ab (fun u _ _ => cap u)
    have r := side_bound ba (fun u _ _ => cap u)
    change A.length ≤ (G.degree a - 1)*4 at l
    change B.length ≤ (G.degree b - 1)*4 at r
    have := cap a; have := cap b; omega
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append.mpr (.inl h)
    · by_cases hs : e ∈ s
      · exact List.mem_append.mpr (.inl (inBoth hs).1)
      · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨h,by simp [hit,hs]⟩))

private def restrictedBlocks (G H : FinGraph n) (a b : Fin n) :=
  (((nbr G a).erase b) ++ ((nbr G b).erase a)).flatMap (star H)

private theorem restricted_size {G H : FinGraph n} (cap : G.MaxDegAtMost 4) (small : H.MaxDegAtMost d)
    {a b : Fin n} (ab : G.adj a b = true) : (restrictedBlocks G H a b).length ≤ 6*d := by
  have ba : G.adj b a = true := by rwa [G.symm]
  apply Nat.le_trans (flat_bound _ _ d (fun v _ => by simpa [star,nbr,degree] using small v))
  apply Nat.mul_le_mul_right
  simp only [List.length_append,List.length_erase_of_mem (mem_nbr.mpr ab),
    List.length_erase_of_mem (mem_nbr.mpr ba)]
  change G.degree a - 1 + (G.degree b - 1) ≤ 6
  have := cap a; have := cap b; omega

private theorem restricted_mem {G H : FinGraph n} {a b x y : Fin n}
    (edgeG : G.adj x y = true) (edgeH : H.adj x y = true)
    (hd : ¬SameUnorderedEdge a b x y) (hc : G.EdgesConflict a b x y) :
    edge x y ∈ restrictedBlocks G H a b := by
  have yx : H.adj y x = true := by rwa [H.symm]
  have one {a b : Fin n} (hs : edge x y ∈ side G a b) :
      ∃ u ∈ (nbr G a).erase b, edge x y ∈ star H u := by
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hs
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hm
    refine ⟨u,hu,?_⟩
    have cases₁ := edge_cases u v
    have cases₂ := edge_cases x y
    have left : edge x y ∈ star H x := in_star edgeH
    have right : edge x y ∈ star H y := by rw [edge_comm]; exact in_star yx
    grind
  rcases List.mem_append.mp (cover edgeG hd hc) with h | h <;>
    obtain ⟨u,hu,hit⟩ := one h <;> apply List.mem_flatMap.mpr <;> refine ⟨u,?_,hit⟩
  · exact List.mem_append.mpr (.inl hu)
  · exact List.mem_append.mpr (.inr hu)

/-- A two-factor has at most twelve neighbors at each of its edges in the ambient conflict graph. -/
theorem factor_conflict_degree_le_12 {G H : FinGraph n} (cap : G.MaxDegAtMost 4)
    (small : H.MaxDegAtMost 2) (sub : ∀ x y, H.adj x y = true → G.adj x y = true)
    {a b : Fin n} (ab : H.adj a b = true) (l : List (Fin n × Fin n)) (nd : l.Nodup)
    (members : ∀ e ∈ l, e.1 ≤ e.2 ∧ H.adj e.1 e.2 = true ∧
      ¬SameUnorderedEdge a b e.1 e.2 ∧ G.EdgesConflict a b e.1 e.2) : l.length ≤ 12 := by
  apply Nat.le_trans (nd.length_le_of_subset (l₂ := restrictedBlocks G H a b) ?_)
    (restricted_size cap small (sub _ _ ab))
  intro e he
  obtain ⟨ord,h,hd,hc⟩ := members e he
  simpa [edge,ord] using restricted_mem (sub _ _ h) h hd hc

/-- Color a low-degree edge class first, then edges with many distinct opposite square edges. -/
theorem square_cover_coloring {G H : FinGraph n} (cap : G.MaxDegAtMost 4)
    (small : H.MaxDegAtMost d) (low : 6*d < k) (high : 24 < k+q)
    (rich : ∀ a b, G.adj a b = true → H.adj a b = false → HasOppositeEdges G a b q) :
    G.HasStrongEdgeColoring k := by
  classical
  let rank := fun (e : Edge n) => (H.adj e.1 e.2).toNat
  let bl := fun (e : Edge n) =>
    if h : G.adj e.1 e.2 = true ∧ H.adj e.1 e.2 = false then
      (opposite_cover cap h.1 (rich _ _ h.1 h.2)).choose
    else restrictedBlocks G H e.1 e.2
  apply strongColoring_of_conflict_order G k (by omega) rank bl
  · intro e he _
    by_cases h : H.adj e.1 e.2 = false
    · have pair := And.intro he h
      simp only [bl,dite_eq_left pair]
      have := (opposite_cover cap he (rich _ _ he h)).choose_spec.1
      omega
    · simp [bl,h]
      exact Nat.lt_of_le_of_lt (restricted_size cap small he) low
  · intro e f he hf _ ord hd hc le
    by_cases h : H.adj e.1 e.2 = false
    · have pair := And.intro he h
      simp only [bl,dite_eq_left pair]
      have hit := (opposite_cover cap he (rich _ _ he h)).choose_spec.2 (cover hf hd hc)
      simpa [edge,ord] using hit
    · have yes : H.adj e.1 e.2 = true := by simpa using h
      have next : H.adj f.1 f.2 = true := by cases eq : H.adj f.1 f.2 <;> simp_all [rank]
      simpa [bl,h,edge,ord] using restricted_mem hf next hd hc

/-- Twenty colors if removing edges lying in at least five squares can leave maximum degree three. -/
theorem square_cover_20 {G H : FinGraph n} (cap : G.MaxDegAtMost 4) (small : H.MaxDegAtMost 3)
    (rich : ∀ a b, G.adj a b = true → H.adj a b = false → HasOppositeEdges G a b 5) :
    G.HasStrongEdgeColoring 20 := square_cover_coloring cap small (by decide) (by decide) rich

private theorem opposite_symm {G : FinGraph n} {a b : Fin n} (h : HasOppositeEdges G a b q) :
    HasOppositeEdges G b a q := by
  obtain ⟨s,nd,sz,mem⟩ := h
  refine ⟨s,nd,sz,?_⟩
  intro e he
  obtain ⟨ord,ab,h⟩ := mem e he
  exact ⟨ord,ab,by rcases h with h | h <;> grind⟩

/-- One sufficiently square-rich edge at each degree-four vertex suffices. -/
theorem square_incident_coloring {G : FinGraph n} (cap : G.MaxDegAtMost 4)
    (low : 18 < k) (high : 24 < k+q)
    (hit : ∀ a, G.degree a = 4 → ∃ b, G.adj a b = true ∧ HasOppositeEdges G a b q) :
    G.HasStrongEdgeColoring k := by
  classical
  let H : FinGraph n := {
    adj := fun a b => G.adj a b && !decide (HasOppositeEdges G a b q)
    loopless := by intro v; simp [G.loopless]
    symm := by
      intro a b
      have iff : HasOppositeEdges G a b q ↔ HasOppositeEdges G b a q :=
        ⟨opposite_symm,opposite_symm⟩
      rw [G.symm a b,iff] }
  refine square_cover_coloring (H := H) (d := 3) cap ?_ low high ?_
  · intro a
    have sub : nbr H a ⊆ nbr G a := by
      intro b h; exact mem_nbr.mpr (Bool.and_eq_true_iff.mp (mem_nbr.mp h)).1
    have nd : (nbr H a).Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)
    by_cases full : G.degree a = 4
    · obtain ⟨b,ab,rich⟩ := hit a full
      have absentNeighbor : b ∉ nbr H a := by simp [mem_nbr,H,rich]
      have sub' : nbr H a ⊆ (nbr G a).erase b := by
        intro x hx
        have ne : x ≠ b := by rintro rfl; exact absentNeighbor hx
        exact (List.mem_erase_of_ne ne).mpr (sub hx)
      have size := nd.length_le_of_subset sub'
      rw [List.length_erase_of_mem (mem_nbr.mpr ab)] at size
      change H.degree a ≤ G.degree a - 1 at size
      omega
    · have size := nd.length_le_of_subset sub
      change H.degree a ≤ G.degree a at size
      have := cap a
      omega
  · intro a b ab absent
    simpa [H,ab] using absent

end ErdosNesetril.Solution
