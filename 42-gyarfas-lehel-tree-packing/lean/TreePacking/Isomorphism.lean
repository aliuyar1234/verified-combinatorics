import TreePacking.Certificate

namespace TreePacking.Catalog

/-- Each nonzero step reads and clears the highest set bit. -/
def leftover : Nat → Nat → Nat
  | 0,m => m
  | n+1,m => if m=0 then 0 else leftover n (m ^^^ (2^m.log2))

private def positions : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,m => if m=0 then [] else
      (m.log2/16,m.log2%16) :: positions n (m ^^^ (2^m.log2))

private theorem positions_bound (k m) : (positions k m).length ≤ k := by
  induction k generalizing m with
  | zero => simp [positions]
  | succ k ih =>
    unfold positions; split
    · simp
    · simp; exact ih _

private theorem positions_mem {k m} (none : leftover k m = 0) (j : Nat) (on : m.testBit j = true) :
    (j/16,j%16) ∈ positions k m := by
  induction k generalizing m with
  | zero => change m = 0 at none; simp [none] at on
  | succ k ih =>
    by_cases z : m=0
    · simp [z] at on
    simp only [positions,leftover,z,ite_false] at none ⊢
    by_cases h : m.log2=j
    · simp [h]
    · apply List.mem_cons_of_mem
      exact ih none (by simp [Nat.testBit_xor,h,on])

private def pair (a b : Nat) := (min a b,max a b)

private theorem pair_eq {a b c d} (h : pair a b = pair c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
  change min a b = min c d at h₁; change max a b = max c d at h₂
  omega

private theorem edgeList {n} (g : FinGraph n) :
    (edges g).length = g.edgeCount ∧ (edges g).Nodup ∧
    ∀ e ∈ edges g, e.1 < e.2 ∧ g.adj e.1 e.2 = true := by
  refine ⟨?_,?_,?_⟩
  · simp only [edges,List.length_flatMap,rows,List.length_map,List.sum_eq_foldl_nat,
      List.foldl_map,FinGraph.edgeCount]
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      apply List.pairwise_map.mpr
      apply ((List.nodup_finRange n).filter _).imp
      intro a b ne eq
      exact ne (congrArg Prod.snd eq)
    · apply (List.nodup_finRange n).imp
      intro a b ne x hx y hy eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.fst eq)
  · intro e he
    obtain ⟨a,_,hx⟩ := List.mem_flatMap.mp he
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp hx
    simpa [Fin.lt_def] using (List.mem_filter.mp h).2

/-- The labelling is a bijection and reflects every adjacency on the catalogue entry. -/
structure IsoCopy {n} (g : FinGraph n) (p : Pattern) extends Copy g p where
  onto : ∀ w, ∃ v, label v = w
  reflects : ∀ u v, p (label u) (label v) = true → g.adj u v = true

theorem isomorphismOfCopy {n m} {g : FinGraph n} (tree : g.IsTree) (c : Copy g (bitEdge m))
    (width : n ≤ 16) (budget : leftover (n-1) m = 0) : Nonempty (IsoCopy g (bitEdge m)) := by
  let image (e : Edge n) := pair (c.label e.1) (c.label e.2)
  let es := (edges g).map image
  obtain ⟨len,d,valid⟩ := edgeList g
  have en : es.Nodup := List.pairwise_map.mpr (d.imp_of_mem (by
    intro a b ha hb ne eq
    have va := (valid a ha).1; have vb := (valid b hb).1
    rcases pair_eq eq with ⟨h,j⟩ | ⟨h,j⟩
    · exact ne (Prod.ext (c.inj _ _ (Fin.ext h)) (c.inj _ _ (Fin.ext j)))
    · have e := c.inj _ _ (Fin.ext h); have f := c.inj _ _ (Fin.ext j); omega))
  have entry (u v : Fin n) (e : bitEdge m (c.label u) (c.label v) = true) :
      image (u,v) ∈ positions (n-1) m := by
    let lo := min (c.label u).val (c.label v).val
    let hi := max (c.label u).val (c.label v).val
    have small : hi < 16 := by dsimp [hi]; have := (c.label u).isLt; have := (c.label v).isLt; omega
    have h := positions_mem budget (16*lo+hi) e
    rw [show (16*lo+hi)/16=lo by omega,show (16*lo+hi)%16=hi by omega] at h
    exact h
  have sub : es ⊆ positions (n-1) m := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact entry _ _ (c.edge _ _ (valid _ he).2)
  have back : positions (n-1) m ⊆ es := cover en sub (by
    have := positions_bound (n-1) m
    change (positions (n-1) m).length ≤ ((edges g).map image).length
    rw [List.length_map,len]; have := tree.2; omega)
  refine ⟨⟨c,?_,?_⟩⟩
  · let vs := (List.finRange n).map c.label
    have vd : vs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange n).imp
      (fun ne eq => ne (c.inj _ _ eq)))
    intro w
    have mem : w ∈ vs := cover vd (t:=List.finRange n) (by intro a _; exact List.mem_finRange _)
      (by simp [vs]) (List.mem_finRange w)
    obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
    exact ⟨x,eq⟩
  · intro u v e
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (back (entry u v e))
    have edge := (valid _ ha).2
    rcases pair_eq eq with ⟨h,j⟩ | ⟨h,j⟩
    · rw [c.inj _ _ (Fin.ext h),c.inj _ _ (Fin.ext j)] at edge
      exact edge
    · rw [c.inj _ _ (Fin.ext h),c.inj _ _ (Fin.ext j)] at edge
      rwa [g.symm]

end TreePacking.Catalog
