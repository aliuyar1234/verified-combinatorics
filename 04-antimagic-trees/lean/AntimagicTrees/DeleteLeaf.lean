import AntimagicTrees.Relabel
import AntimagicTrees.LeafExtension
import AntimagicTrees.TreeCases

namespace AntimagicTrees

def LastLeafAt {q} (T : FinTree (q+1)) (w : Fin q) :=
  ∀ v : Fin q, T.adj (Fin.last q) v.castSucc=decide (v=w)

private theorem cast_ne_last {q} (v : Fin q) : v.castSucc≠Fin.last q := by
  intro e; have h := congrArg Fin.val e; change v.val=q at h; have := v.isLt; omega

private theorem cast_inj {q} (u v : Fin q) : u.castSucc=v.castSucc ↔ u=v :=
  ⟨fun e => Fin.ext (congrArg (fun x : Fin (q+1) => x.val) e),fun e => e ▸ rfl⟩

private theorem cast_range {q} :
    (List.finRange (q+1)).Perm ((List.finRange q).map Fin.castSucc ++ [Fin.last q]) := by
  apply perm_of_subset_length (List.nodup_finRange _)
  · intro v _
    induction v using Fin.lastCases <;> simp [List.mem_map]
  · simp

private theorem removed_edges {q} (T : FinTree (q+1)) (w : Fin q) (leaf : LastLeafAt T w) :
    T.edges.Perm ((edgeList q (fun a b => T.adj a.castSucc b.castSucc)).map liftEdge ++
      [(w.castSucc,Fin.last q)]) := by
  let adj := fun a b : Fin q => T.adj a.castSucc b.castSucc
  have nodup : ((edgeList q adj).map liftEdge).Nodup := by
    apply List.pairwise_map.mpr
    apply (edgeList_nodup adj).imp
    rintro ⟨a,b⟩ ⟨c,d⟩ ne eq
    simp [liftEdge,cast_inj] at eq
    grind
  have pairnd : (((edgeList q adj).map liftEdge)++[(w.castSucc,Fin.last q)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup,by simp,?_⟩
    rintro e he f hf eq
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp he
    simp at hf; rw [hf] at eq
    exact cast_ne_last b (congrArg Prod.snd eq)
  apply (List.perm_ext_iff_of_nodup (edgeList_nodup T.adj) pairnd).2
  rintro ⟨a,b⟩
  change (a,b) ∈ edgeList _ _ ↔ _
  rw [edgeList_mem,List.mem_append]
  induction a using Fin.lastCases with
  | last =>
    have bound := b.isLt
    have no : ¬q<b.val := by omega
    simp [List.mem_map,liftEdge,cast_ne_last,Ne.symm (cast_ne_last w),no]
  | cast a =>
    induction b using Fin.lastCases with
    | last =>
      rw [T.symm,leaf]
      simp [List.mem_map,liftEdge,cast_ne_last,cast_inj]
    | cast b =>
      simp [List.mem_map,liftEdge,cast_ne_last,cast_inj,edgeList_mem,adj]

private def HasPath {q} (adj : Fin q → Fin q → Bool) (u v : Fin q) :=
  ∃ xs : List (Fin q), xs.head?=some u ∧ xs.getLast?=some v ∧
    ∀ i (hi : i+1<xs.length), adj xs[i] xs[i+1]=true

private theorem path_cons {q} {adj : Fin q → Fin q → Bool} {u w v : Fin q}
    (edge : adj u w=true) (path : HasPath adj w v) : HasPath adj u v := by
  obtain ⟨xs,head,last,step⟩ := path
  cases xs with
  | nil => simp at head
  | cons a xs =>
    simp at head; subst a
    refine ⟨u::w::xs,rfl,?_,?_⟩
    · simpa using last
    · intro i hi
      cases i with
      | zero => exact edge
      | succ i =>
        exact step i (by simp only [List.length_cons] at hi ⊢; omega)

def deleteLastLeaf {q} (T : FinTree (q+1)) (w : Fin q) (leaf : LastLeafAt T w) : FinTree q where
  adj a b := T.adj a.castSucc b.castSucc
  symm a b := T.symm _ _
  loopless a := T.loopless _
  edgeCount_eq := by
    have len := (removed_edges T w leaf).length_eq
    simp [FinTree.edges,T.edgeCount_eq] at len; omega
  connected u v := by
    let A := fun a b : Fin q => T.adj a.castSucc b.castSucc
    let r := v.castSucc
    have leafOnly (x : Fin (q+1)) (edge : T.adj (Fin.last q) x=true) : x=w.castSucc := by
      induction x using Fin.lastCases with
      | last => simp [T.loopless] at edge
      | cast x => rw [leaf] at edge; exact congrArg Fin.castSucc (of_decide_eq_true edge)
    have lp := parent_spec T r (Fin.last q) (Ne.symm (cast_ne_last v))
    have pw := leafOnly _ ((T.symm (Fin.last q) _).trans lp.1)
    have reach (k : Nat) (x : Fin q) (depthEq : depth T r x.castSucc=k) : HasPath A x v := by
      induction k using Nat.strongRecOn generalizing x with
      | ind k ih =>
        by_cases xr : x=v
        · subst x; exact ⟨[v],rfl,rfl,by intro i hi; simp at hi⟩
        · have diff : x.castSucc≠r := fun e => xr ((cast_inj x v).1 e)
          have ps := parent_spec T r x.castSucc diff
          have pc : ∃ z : Fin q, z.castSucc=parent T r x.castSucc := by
            have notlast : parent T r x.castSucc≠Fin.last q := by
              intro e
              rw [e] at ps
              have xw := leafOnly _ ps.1
              rw [pw,←xw] at lp; omega
            generalize e : parent T r x.castSucc=p at notlast ⊢
            induction p using Fin.lastCases with
            | last => exact False.elim (notlast rfl)
            | cast p => exact ⟨p,rfl⟩
          obtain ⟨p,ep⟩ := pc
          rw [←ep] at ps
          exact path_cons (adj := A) ((T.symm _ _).trans ps.1) (ih _ (by omega) p rfl)
    exact reach _ u rfl

theorem deleteLast_edges {q} (T : FinTree (q+1)) (w : Fin q) (leaf : LastLeafAt T w) :
    T.edges.Perm ((deleteLastLeaf T w leaf).edges.map liftEdge ++ [(w.castSucc,Fin.last q)]) :=
  removed_edges T w leaf

theorem deleteLast_degree {q} (T : FinTree (q+1)) (w : Fin q) (leaf : LastLeafAt T w) (v : Fin q) :
    T.deg v.castSucc=(deleteLastLeaf T w leaf).deg v+(if v=w then 1 else 0) := by
  have eq := (cast_range.filter (T.adj v.castSucc)).length_eq
  change ((List.finRange (q+1)).filter _).length = _
  rw [eq,List.filter_append,List.length_append,List.filter_map,List.length_map]
  have last := (T.symm v.castSucc (Fin.last q)).trans (leaf v)
  by_cases equal : v=w
  · subst v; simp [last,FinTree.deg,deleteLastLeaf,Function.comp_def]
  · simp [last,equal,FinTree.deg,deleteLastLeaf,Function.comp_def]

end AntimagicTrees
