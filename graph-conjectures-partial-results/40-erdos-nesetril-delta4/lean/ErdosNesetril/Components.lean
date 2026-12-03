import ErdosNesetril.Regularization
import Std

namespace ErdosNesetril.Solution
open FinGraph

/-- Two vertices are in the same component if no cut without crossing edges separates them. -/
def SameComponent (G : FinGraph n) (u v : Fin n) : Prop :=
  ∀ s : Fin n → Bool, (∀ x y, G.adj x y = true → s x = s y) → s u = s v

private theorem comp_refl (G : FinGraph n) (u : Fin n) : SameComponent G u u :=
  fun _ _ => rfl

private theorem comp_symm {G : FinGraph n} {u v} (h : SameComponent G u v) :
    SameComponent G v u := fun s hs => (h s hs).symm

private theorem comp_trans {G : FinGraph n} {u v w} (h : SameComponent G u v)
    (j : SameComponent G v w) : SameComponent G u w := fun s hs => (h s hs).trans (j s hs)

private theorem comp_adj {G : FinGraph n} {u v} (h : G.adj u v = true) :
    SameComponent G u v := fun _ hs => hs _ _ h

private theorem comp_conflict {G : FinGraph n} {a b x y} (ab : G.adj a b = true)
    (xy : G.adj x y = true) (h : G.EdgesConflict a b x y) : SameComponent G a x := by
  unfold EdgesConflict at h
  intro s hs
  grind

private noncomputable def vertices (G : FinGraph n) (u : Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun v => decide (SameComponent G u v))

private theorem vertices_mem {G : FinGraph n} {u v} : v ∈ vertices G u ↔ SameComponent G u v := by
  classical simp [vertices]

private def induced (G : FinGraph n) (l : List (Fin n)) : FinGraph l.length where
  adj i j := G.adj l[i.val] l[j.val]
  loopless := fun _ => G.loopless _
  symm := fun _ _ => G.symm _ _

private def index {l : List (Fin n)} (v : Fin n) (h : v ∈ l) : Fin l.length :=
  ⟨l.idxOf v,List.idxOf_lt_length_of_mem h⟩

private theorem at_index {l : List (Fin n)} {v : Fin n} (h : v ∈ l) : l[(index v h).val] = v :=
  List.getElem_idxOf _

private theorem index_at {l : List (Fin n)} (nd : l.Nodup) (i : Fin l.length) :
    index l[i.val] (List.getElem_mem _) = i := Fin.ext (nd.idxOf_getElem i.val i.isLt)

private theorem component_color {G : FinGraph n} (u : Fin n) (reg : ∀ v, G.degree v = d)
    (solve : ∀ m (H : FinGraph m), (∀ x y, SameComponent H x y) → (∀ v, H.degree v = d) →
      (G.IsBipartite → H.IsBipartite) → H.HasStrongEdgeColoring k) :
    (induced G (vertices G u)).HasStrongEdgeColoring k := by
  classical
  let l := vertices G u
  have nd : l.Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange _)
  have closed {x y} (hx : x ∈ l) (h : G.adj x y = true) : y ∈ l :=
    vertices_mem.mpr (comp_trans (vertices_mem.mp hx) (comp_adj h))
  apply solve
  · intro i j s hs
    let lift := fun v => if h : v ∈ l then s (index v h) else false
    have same : ∀ x y, G.adj x y = true → lift x = lift y := by
      intro x y h
      by_cases hx : x ∈ l
      · have hy := closed hx h
        have localEq := hs (index x hx) (index y hy) (by simpa [induced,at_index] using h)
        simpa [lift,hx,hy] using localEq
      · have hy : y ∉ l := fun hy => hx (closed hy (by rwa [G.symm]))
        simp [lift,hx,hy]
    have path : SameComponent G l[i.val] l[j.val] := comp_trans
      (comp_symm (vertices_mem.mp (List.getElem_mem _))) (vertices_mem.mp (List.getElem_mem _))
    have h := path lift same
    simpa [lift,List.getElem_mem,index_at nd] using h
  · intro i
    have enum : (List.finRange l.length).map (fun j => l[j.val]) = l := by
      simp [List.finRange,List.map_ofFn,Function.comp_def]
    have eq : ((List.finRange l.length).filter ((induced G l).adj i)).length =
        (l.filter (G.adj l[i.val])).length := by
      conv => rhs; arg 1; arg 2; rw [← enum]
      simp [← List.countP_eq_length_filter,Function.comp_def,induced]
    rw [degree,eq,← reg l[i.val]]
    unfold degree
    congr 1
    unfold l vertices
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    have h : G.adj l[i.val] v = true → SameComponent G u v :=
      fun hv => vertices_mem.mp (closed (List.getElem_mem _) hv)
    change (G.adj l[i.val] v && decide (SameComponent G u v)) = G.adj l[i.val] v
    cases he : G.adj l[i.val] v <;> simp_all
  · rintro ⟨s,hs⟩
    exact ⟨fun i => s l[i.val],fun _ _ h => hs _ _ h⟩

/-- Noncolorability occurs in a connected regular graph, preserving bipartiteness if required. -/
theorem connected_regular_counterexample {G : FinGraph n} (cap : G.MaxDegAtMost d)
    (hk : 0 < k) (bad : ¬ G.HasStrongEdgeColoring k) :
    ∃ (m : Nat) (H : FinGraph m), (∀ x y, SameComponent H x y) ∧
      (∀ v, H.degree v = d) ∧ ¬ H.HasStrongEdgeColoring k ∧ (G.IsBipartite → H.IsBipartite) := by
  classical
  obtain ⟨m,H,reg,fail,keep⟩ := regular_counterexample G cap bad
  apply Classical.byContradiction
  intro no
  have localColor (u : Fin m) : (induced H (vertices H u)).HasStrongEdgeColoring k := by
    apply component_color u reg
    intro n K connected degrees bip
    exact Classical.byContradiction fun bad => no ⟨n,K,connected,degrees,bad,fun h => bip (keep h)⟩
  have existsBase (u : Fin m) : ∃ x, SameComponent H x u := ⟨u,comp_refl H u⟩
  let base (u : Fin m) := Classical.choose (existsBase u)
  have within (u : Fin m) : SameComponent H (base u) u := Classical.choose_spec (existsBase u)
  have sameBase {u v : Fin m} (h : SameComponent H u v) : base u = base v := by
    have eq : (fun x => SameComponent H x u) = (fun x => SameComponent H x v) := by
      funext x
      exact propext ⟨fun p => comp_trans p h,fun p => comp_trans p (comp_symm h)⟩
    unfold base
    congr 1
  let paint (z x y : Fin m) :=
    if h : x ∈ vertices H z ∧ y ∈ vertices H z then
      Classical.choose (localColor z) (index x h.1) (index y h.2) else ⟨0,hk⟩
  apply fail
  refine ⟨fun x y => paint (base x) x y,?_,?_⟩
  · intro x y h
    change paint (base x) x y = paint (base y) y x
    rw [← sameBase (comp_adj h)]
    have hx := vertices_mem.mpr (within x)
    have hy := vertices_mem.mpr (comp_trans (within x) (comp_adj h))
    simp only [paint,dite_eq_left (And.intro hx hy),dite_eq_left (And.intro hy hx)]
    apply (Classical.choose_spec (localColor _)).1
    simpa [induced,at_index] using h
  · intro a b x y hab hxy hd hc
    have same := comp_conflict hab hxy hc
    change paint (base a) a b ≠ paint (base x) x y
    rw [← sameBase same]
    have ha := vertices_mem.mpr (within a)
    have hb := vertices_mem.mpr (comp_trans (within a) (comp_adj hab))
    have hx := vertices_mem.mpr (comp_trans (within a) same)
    have hy := vertices_mem.mpr (comp_trans (comp_trans (within a) same) (comp_adj hxy))
    simp only [paint,dite_eq_left (And.intro ha hb),dite_eq_left (And.intro hx hy)]
    apply (Classical.choose_spec (localColor _)).2
    · simpa [induced,at_index] using hab
    · simpa [induced,at_index] using hxy
    · intro seq
      apply hd
      unfold SameUnorderedEdge at *
      have inj {u v : Fin m} {lu : u ∈ vertices H (base a)} {lv : v ∈ vertices H (base a)}
          (h : index u lu = index v lv) : u = v := by
        simpa [at_index] using congrArg (fun i : Fin (vertices H (base a)).length =>
          (vertices H (base a))[i.val]) h
      grind
    · unfold EdgesConflict at *
      simp only [induced,at_index]
      rcases hc with (eq | eq | eq | eq) | adj
      all_goals first | subst_vars; simp | exact Or.inr adj

end ErdosNesetril.Solution
