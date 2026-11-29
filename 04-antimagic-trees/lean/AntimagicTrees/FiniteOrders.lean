import AntimagicTrees.TreeRoot

namespace AntimagicTrees

private def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let ss := subsets xs; ss ++ ss.map (x::·)

private theorem filter_in_subsets {α : Type} (p : α → Bool) (xs : List α) :
    xs.filter p ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    cases h : p x <;> simp [subsets,h,ih]

private def allEdges (n : Nat) := edgeList n (fun _ _ => true)

private theorem edges_filter {n} (T : FinTree n) :
    T.edges = (allEdges n).filter (fun e => T.adj e.1 e.2) := by
  simp [FinTree.edges,allEdges,edgeList,List.filter_flatMap,List.filter_map,List.filter_filter,
    Function.comp_def,Bool.and_comm]

private def graphs (n : Nat) :=
  (subsets (allEdges n)).filter fun es => es.length == n-1

private theorem edges_in_graphs {n} (T : FinTree n) : T.edges ∈ graphs n := by
  apply List.mem_filter.mpr
  refine ⟨?_,by simp [FinTree.edges,T.edgeCount_eq]⟩
  rw [edges_filter T]
  exact filter_in_subsets _ _

private def inserts {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b::bs => (a::b::bs) :: ((inserts a bs).map (b::·))

private def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => (permutations xs).flatMap (inserts x)

private def labelAt {n} (es : List (Fin n × Fin n)) (labels : List Nat) (e : Fin n × Fin n) :=
  (labels[es.idxOf e]?).getD 0

private def checkLabel {n} (modular : Bool) (es : List (Fin n × Fin n)) (labels : List Nat) : Bool :=
  let f := labelAt es labels
  let S (v : Fin n) := ((es.filter fun e => decide (e.1=v ∨ e.2=v)).map f).sum
  decide ((∀ e ∈ es, 1 ≤ f e ∧ f e ≤ n-1) ∧
    (∀ a ∈ es, ∀ b ∈ es, f a = f b → a=b) ∧
    (∀ u v : Fin n, (if modular then S u % n else S u) = (if modular then S v % n else S v) → u=v))

private def cut {n} (es : List (Fin n × Fin n)) (mask : Nat) : Bool :=
  let bit (v : Fin n) := mask.testBit v.val
  decide ((∃ u : Fin n, bit u = false) ∧ (∃ u : Fin n, bit u = true) ∧
    ∀ e ∈ es, bit e.1 = bit e.2)

private theorem cut_impossible {n} (T : FinTree n) (mask : Nat) : cut T.edges mask = false := by
  cases h : cut T.edges mask with
  | false => rfl
  | true =>
    obtain ⟨⟨r,hr⟩,⟨v,hv⟩,along⟩ := of_decide_eq_true h
    have uniform (k) (w : Fin n) (he : depth T r w = k) : mask.testBit w.val = false := by
      induction k using Nat.strongRecOn generalizing w with
      | ind k ih =>
        by_cases hw : w=r
        · simpa [hw] using hr
        · have him := (parentEdges_perm T r).mem_iff.mp
            (List.mem_map.mpr ⟨w,(mem_nonroots ..).2 hw,rfl⟩)
          have eq := along _ him
          have smaller := (parent_spec T r w hw).2
          have pfalse := ih _ (by omega) (parent T r w) rfl
          unfold parentEdge orderedEdge at eq
          split at eq <;> simp_all
    have := uniform _ v rfl
    simp_all

private def covered (n : Nat) (modular : Bool) : Bool :=
  (graphs n).all fun es =>
    (List.range (2^n)).any (cut es) ||
    (permutations ((List.range (n-1)).map (·+1))).any (checkLabel modular es)

private theorem certified {n} (mode : Bool) (T : FinTree n) (hc : covered n mode = true) :
    if mode then IsEdgeGraceful T else IsAntimagic T := by
  have valid := List.all_eq_true.mp hc T.edges (edges_in_graphs T)
  simp [cut_impossible T] at valid
  obtain ⟨ls,_,ok⟩ := valid
  obtain ⟨bounds,inject,hs⟩ := of_decide_eq_true ok
  have bij : IsValidEdgeBijection T (labelAt T.edges ls) :=
    ⟨bounds,fun a b ha hb => inject a ha b hb⟩
  cases mode <;> exact ⟨_,bij,hs⟩

set_option maxRecDepth 10000 in
theorem edgeGraceful_one (T : FinTree 1) : IsEdgeGraceful T := certified true T (by decide +kernel)

set_option maxRecDepth 10000 in
theorem edgeGraceful_three (T : FinTree 3) : IsEdgeGraceful T := certified true T (by decide +kernel)

set_option maxRecDepth 10000 in
theorem antimagic_four (T : FinTree 4) : IsAntimagic T := certified false T (by decide +kernel)

set_option maxRecDepth 10000 in
theorem edgeGraceful_five (T : FinTree 5) : IsEdgeGraceful T := certified true T (by decide +kernel)

end AntimagicTrees
