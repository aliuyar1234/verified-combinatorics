import AntimagicTrees.TreeRoot

namespace AntimagicTrees

theorem edgeList_mem {n} (adj : Fin n → Fin n → Bool) (a b : Fin n) :
    (a,b) ∈ edgeList n adj ↔ a.val<b.val ∧ adj a b=true := by
  simp [edgeList,List.mem_flatMap]

theorem edgeList_nodup {n} (adj : Fin n → Fin n → Bool) : (edgeList n adj).Nodup := by
  unfold edgeList
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact ((List.nodup_finRange n).filter _).imp fun h e => h (congrArg Prod.snd e)
  · apply (List.nodup_finRange n).imp
    intro a b ab e he d hd eq
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hd
    exact ab (congrArg Prod.fst eq)

private theorem orderedEdge_fst_lt {n} {a b : Fin n} (h : a≠b) : (orderedEdge a b).1.val<(orderedEdge a b).2.val := by
  have ne : a.val≠b.val := fun e => h (Fin.ext e)
  unfold orderedEdge; split <;> simp_all <;> omega

def transportEdge {n} (f : Fin n → Fin n) (e : Fin n × Fin n) := orderedEdge (f e.1) (f e.2)

private theorem round_edge {n} (sw : Fin n → Fin n) (inv : ∀ v, sw (sw v)=v)
    (e : Fin n × Fin n) (ord : e.1.val<e.2.val) : transportEdge sw (transportEdge sw e)=e := by
  obtain ⟨a,b⟩ := e
  change a.val < b.val at ord
  unfold transportEdge
  change orderedEdge (sw (orderedEdge (sw a) (sw b)).1) (sw (orderedEdge (sw a) (sw b)).2)=(a,b)
  unfold orderedEdge
  split <;> simp [inv,ord,show ¬b.val<a.val by omega]

private theorem perm_edges {n} (T : FinTree n) (sw : Fin n → Fin n) (inv : ∀ v, sw (sw v)=v) :
    (T.edges.map (transportEdge sw)).Perm (edgeList n fun a b => T.adj (sw a) (sw b)) := by
  let adj := fun a b => T.adj (sw a) (sw b)
  have forward (A : Fin n → Fin n → Bool) (sym : ∀ a b, A a b=A b a) (a b : Fin n)
      (h : (a,b) ∈ edgeList n A) :
      transportEdge sw (a,b) ∈ edgeList n (fun u v => A (sw u) (sw v)) := by
    obtain ⟨lt,yes⟩ := (edgeList_mem ..).1 h
    have ne : sw a≠sw b := by intro e; have eq := congrArg sw e; rw [inv,inv] at eq; subst b; omega
    obtain ⟨u,v,he⟩ : ∃ u v, transportEdge sw (a,b)=(u,v) := ⟨_,_,rfl⟩
    rw [he,edgeList_mem]
    have small := orderedEdge_fst_lt ne
    change (transportEdge sw (a,b)).1.val<(transportEdge sw (a,b)).2.val at small
    rw [he] at small
    refine ⟨small,?_⟩
    unfold transportEdge orderedEdge at he
    split at he <;> simp at he <;> rcases he with ⟨rfl,rfl⟩ <;> simp [inv,yes,sym b a]
  apply (List.perm_ext_iff_of_nodup ?_ (edgeList_nodup adj)).2
  · rintro ⟨u,v⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hm,he⟩ := List.mem_map.mp h
      exact he ▸ forward T.adj T.symm a b hm
    · intro h
      have hm := forward adj (fun a b => T.symm _ _) u v h
      have round := round_edge sw inv (u,v) ((edgeList_mem ..).1 h).1
      exact List.mem_map.mpr ⟨_,by simpa [adj,inv,FinTree.edges] using hm,round⟩
  · apply List.pairwise_map.mpr
    apply (edgeList_nodup T.adj).imp_of_mem
    rintro ⟨a,b⟩ ⟨c,d⟩ ha hb ne eq
    have e := congrArg (transportEdge sw) eq
    rw [round_edge sw inv _ ((edgeList_mem ..).1 ha).1,
      round_edge sw inv _ ((edgeList_mem ..).1 hb).1] at e
    exact ne e

def relabel {n} (T : FinTree n) (sw : Fin n → Fin n) (inv : ∀ v, sw (sw v)=v) : FinTree n where
  adj a b := T.adj (sw a) (sw b)
  symm _ _ := T.symm _ _
  loopless _ := T.loopless _
  connected a b := by
    obtain ⟨xs,first,last,adj⟩ := T.connected (sw a) (sw b)
    refine ⟨xs.map sw,by simp [first,inv],by simp [last,inv],?_⟩
    intro i hi
    simp [inv]
    exact adj i (by simpa using hi)
  edgeCount_eq := (perm_edges T sw inv).length_eq.symm.trans (by simp [FinTree.edges,T.edgeCount_eq])

theorem relabel_edges {n} (T : FinTree n) (sw : Fin n → Fin n) (inv : ∀ v, sw (sw v)=v) :
    (T.edges.map (transportEdge sw)).Perm (relabel T sw inv).edges := perm_edges T sw inv

theorem relabel_degrees {n} (T : FinTree n) (sw : Fin n → Fin n) (inv : ∀ v, sw (sw v)=v) (v) :
    (relabel T sw inv).deg v=T.deg (sw v) := by
  have perm : ((List.finRange n).map sw).Perm (List.finRange n) := by
    apply perm_of_subset_length
    · exact List.pairwise_map.mpr ((List.nodup_finRange n).imp (fun h e => h (by simpa [inv] using congrArg sw e)))
    · exact fun x _ => List.mem_finRange x
    · simp
  have len := (perm.filter (T.adj (sw v))).length_eq
  simpa [relabel,FinTree.deg,List.filter_map,Function.comp_def] using len

theorem relabel_antimagic {n} (T : FinTree n) (sw : Fin n → Fin n) (inv : ∀ v, sw (sw v)=v)
    (proof : IsAntimagic (relabel T sw inv)) : IsAntimagic T := by
  obtain ⟨f,hf,distinct⟩ := proof
  let g := f ∘ transportEdge sw
  have perm := relabel_edges T sw inv
  have mem (e) (hm : e ∈ T.edges) := perm.mem_iff.mp (List.mem_map.mpr ⟨e,hm,rfl⟩)
  have bij : IsValidEdgeBijection T g := by
    refine ⟨fun e he => hf.1 _ (mem e he),?_⟩
    rintro ⟨a,b⟩ ⟨c,d⟩ he hd eq
    have h := congrArg (transportEdge sw) (hf.2 _ _ (mem _ he) (mem _ hd) eq)
    rwa [round_edge sw inv _ ((edgeList_mem ..).1 he).1,round_edge sw inv _ ((edgeList_mem ..).1 hd).1] at h
  have sum (v) : vertexSum T g v=vertexSum (relabel T sw inv) f (sw v) := by
    unfold vertexSum
    rw [←((perm.filter (fun e => decide (e.1=sw v ∨ e.2=sw v))).map f).sum_nat]
    rw [List.filter_map,List.map_map]
    have eq (x y : Fin n) : sw x=sw y ↔ x=y := ⟨fun e => by simpa [inv] using congrArg sw e,fun h => h ▸ rfl⟩
    have inc (e : Fin n × Fin n) :
        (transportEdge sw e).1=sw v ∨ (transportEdge sw e).2=sw v ↔ e.1=v ∨ e.2=v := by
      unfold transportEdge orderedEdge; split <;> simp [eq,or_comm]
    simp only [Function.comp_def,g,inc]
  refine ⟨g,bij,fun u v e => ?_⟩
  rw [sum,sum] at e
  simpa [inv] using congrArg sw (distinct _ _ e)

end AntimagicTrees
