import AntimagicTrees.TreeRoot

namespace AntimagicTrees

/-- Choosing an ordering of each parent's children lists every non-root vertex once. -/
theorem children_partition {n} (T : FinTree n) (r : Fin n) (order : Fin n → List (Fin n))
    (perm : ∀ v, (order v).Perm (children T r v)) :
    ((List.finRange n).flatMap order).Perm (nonroots r) := by
  have mem (u v) : u ∈ order v ↔ u ≠ r ∧ parent T r u = v := by
    rw [(perm v).mem_iff]
    simp [children,mem_nonroots]
  apply (List.perm_ext_iff_of_nodup ?_ ((List.nodup_finRange n).erase r)).2
  · intro u
    rw [show u ∈ (List.finRange n).erase r ↔ u ≠ r from mem_nonroots r u]
    simp [List.mem_flatMap, mem]
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun v _ => (perm v).symm.nodup (((List.nodup_finRange n).erase r).filter _),?_⟩
    apply (List.nodup_finRange n).imp
    intro a b hab x hx y hy e
    subst y
    exact hab (((mem x a).1 hx).2.symm.trans ((mem x b).1 hy).2)

noncomputable def assignedValue {n} (T : FinTree n) (r : Fin n)
    (order : Fin n → List (Fin n)) (blocks : Fin n → List Nat) (v : Fin n) : Nat :=
  if v = r then 0 else
    let p := parent T r v
    ((blocks p)[(order p).idxOf v]?).getD 0

theorem assigned_block {n} (T : FinTree n) (r : Fin n) (order : Fin n → List (Fin n))
    (blocks : Fin n → List Nat) (perm : ∀ v, (order v).Perm (children T r v))
    (len : ∀ v, (order v).length = (blocks v).length) (w : Fin n) :
    (order w).map (assignedValue T r order blocks) = blocks w := by
  have nd := (perm w).symm.nodup (((List.nodup_finRange n).erase r).filter _)
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  have hi' : i < (order w).length := by simpa using hi
  have hc := (perm w).mem_iff.mp (List.getElem_mem hi')
  obtain ⟨hm,hp⟩ := List.mem_filter.mp hc
  have hne := (mem_nonroots ..).1 hm
  have hp' := of_decide_eq_true hp
  simp [assignedValue, hne, hp', nd.idxOf_getElem i hi', List.getElem?_eq_getElem hj]

private theorem inj_on_of_nodup_map {α β : Type} {g : α → β} {xs : List α}
    (nd : (xs.map g).Nodup) (x y : α) (hx : x ∈ xs) (hy : y ∈ xs) (eq : g x = g y) : x=y := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    have ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
    · rfl
    · exact False.elim (hn (List.mem_map.mpr ⟨y,hyt,eq.symm⟩))
    · exact False.elim (hn (List.mem_map.mpr ⟨x,hxt,eq⟩))
    · exact ih ht hxt hyt

/-- A block allocation is realized exactly by labels on the original rooted tree. -/
theorem realize_blocks {n} (T : FinTree n) (r : Fin n) (order : Fin n → List (Fin n))
    (B : Fin n → List Nat) (perm : ∀ v, (order v).Perm (children T r v))
    (len : ∀ v, (order v).length = (B v).length)
    (allLabels : ((List.finRange n).flatMap B).Perm ((List.range (n-1)).map (·+1)))
    : ∃ g : Fin n → Fin n, RootBijection r g ∧
      (∀ v, (g v).val = assignedValue T r order B v) ∧
      ∀ v, rootedSum T r g v = (g v).val+(B v).sum := by
  let raw := assignedValue T r order B
  have block (v) : (order v).map raw = B v := assigned_block T r order B perm len v
  have ppos : ((nonroots r).map raw).Perm ((List.range (n-1)).map (·+1)) := by
    have p := (children_partition T r order perm).symm.map raw
    rw [List.map_flatMap] at p
    simp only [block] at p
    exact p.trans allLabels
  have pr : ((List.finRange n).map raw).Perm (0 :: (List.range (n-1)).map (·+1)) := by
    have split := (List.perm_cons_erase (List.mem_finRange r)).map raw
    have hz : raw r = 0 := by simp [raw,assignedValue]
    exact split.trans (by simpa [hz,nonroots] using ppos.cons 0)
  have inc : (0 :: (List.range (n-1)).map (·+1)).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · simp
    · apply List.pairwise_map.mpr
      exact List.pairwise_lt_range.imp fun h e => by omega
  have bound (v) : raw v < n := by
    have mem := pr.mem_iff.mp (List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩)
    rcases List.mem_cons.mp mem with e | e
    · have := r.isLt; omega
    · obtain ⟨i,hi,hv⟩ := List.mem_map.mp e
      simp at hi
      omega
  let g (v : Fin n) : Fin n := ⟨raw v,bound v⟩
  have inj (a b) (eq : g a = g b) : a=b :=
    inj_on_of_nodup_map (pr.symm.nodup inc) a b (List.mem_finRange a) (List.mem_finRange b)
      (congrArg Fin.val eq)
  have onto (x : Fin n) : ∃ v, g v=x := by
    have mem : x.val ∈ 0 :: (List.range (n-1)).map (·+1) := by
      by_cases h : x.val=0
      · simp [h]
      · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x.val-1,
          List.mem_range.mpr (by have := x.isLt; omega),by omega⟩))
    obtain ⟨v,_,hv⟩ := List.mem_map.mp (pr.mem_iff.mpr mem)
    exact ⟨v,Fin.ext hv⟩
  have hs (v) : rootedSum T r g v = raw v + (B v).sum := by
    unfold rootedSum
    change raw v + ((children T r v).map raw).sum = _
    rw [←((perm v).map raw).sum_nat, block]
  exact ⟨g,⟨by simp [g,raw,assignedValue],inj,onto⟩,fun _ => rfl,hs⟩

/-- A partition into zero-sum child blocks makes every rooted residue equal its incoming label. -/
theorem edgeGraceful_of_zero_blocks {n} (T : FinTree n) (r : Fin n) (B : Fin n → List Nat)
    (len : ∀ v, (children T r v).length = (B v).length)
    (allLabels : ((List.finRange n).flatMap B).Perm ((List.range (n-1)).map (·+1)))
    (zero : ∀ v, (B v).sum%n=0) : IsEdgeGraceful T := by
  obtain ⟨g,hg,_,hs⟩ := realize_blocks T r (children T r) B (fun _ => .refl _) len allLabels
  apply (edgeGraceful_iff_rooted T r).2
  refine ⟨g,hg,fun u v h => hg.2.1 u v (Fin.ext ?_)⟩
  simpa [hs,Nat.add_mod,zero,Nat.mod_eq_of_lt (g u).isLt,Nat.mod_eq_of_lt (g v).isLt] using h

end AntimagicTrees
