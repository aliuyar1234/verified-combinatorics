import AntimagicTrees.EvenStructure

namespace AntimagicTrees

theorem positive_vertex_sum {n} (T : FinTree n) (f : Fin n × Fin n → Nat) (hf : IsValidEdgeBijection T f)
    (w : Fin n) (high : 0<T.deg w) : 0<vertexSum T f w := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (l := (List.finRange n).filter (T.adj w)) high
  have adj := (List.mem_filter.mp hv).2
  have ne : w≠v := by intro e; subst v; simp [T.loopless] at adj
  let e := orderedEdge w v
  have member : e ∈ T.edges := by
    unfold e orderedEdge
    split
    · exact (edgeList_mem ..).2 ⟨by assumption,adj⟩
    · have nv : w.val≠v.val := fun h => ne (Fin.ext h)
      exact (edgeList_mem ..).2 ⟨by omega,(T.symm v w).trans adj⟩
  have incident : e ∈ T.edges.filter (fun d => decide (d.1=w ∨ d.2=w)) :=
    List.mem_filter.mpr ⟨member,by unfold e orderedEdge; split <;> simp⟩
  have mem : f e ∈ (T.edges.filter (fun d => decide (d.1=w ∨ d.2=w))).map f := List.mem_map.mpr ⟨e,incident,rfl⟩
  have h := (List.perm_cons_erase mem).sum_nat
  have lb := (hf.1 e member).1
  change vertexSum T f w= f e + _ at h
  omega

theorem gracefulAt_without_unary {q} (T : FinTree q) (r : Fin q) (odd : q%2=1)
    (room : ∀ v, (children T r v).length≠1) : GracefulAt T r := by
  obtain ⟨B,all,ok⟩ := plain_zero_blocks (List.finRange q) (List.nodup_finRange _) q odd
    (fun v => (children T r v).length) (fun v _ => room v) (children_total T r)
  obtain ⟨g,hg,_,hs⟩ := realize_blocks T r (children T r) B (fun _ => .refl _)
    (fun v => (ok v (List.mem_finRange v)).1.symm) all
  have eq v : rootedSum T r g v%q=(g v).val := by
    simp [hs,Nat.add_mod,(ok v (List.mem_finRange v)).2,Nat.mod_eq_of_lt (g v).isLt]
  exact gracefulAt_of_rooted T r g hg (fun u v e => hg.2.1 _ _ (Fin.ext (by rwa [←eq,←eq]))) (by rw [eq,hg.1])

theorem extend_at_branch_or_support {q} (T : FinTree (q+1)) (w : Fin q) (leaf : LastLeafAt T w)
    (r : Fin q) (cert : GracefulAt (deleteLastLeaf T w leaf) r)
    (high : r=w ∨ 3≤(deleteLastLeaf T w leaf).deg r)
    (support : 0<(deleteLastLeaf T w leaf).deg w) : IsAntimagic T := by
  let U := deleteLastLeaf T w leaf
  obtain ⟨f,hf,hi,hz⟩ := cert
  have qpos : 0<q := Nat.zero_lt_of_lt w.isLt
  have finish (g : Fin q × Fin q → Nat) (hg : IsValidEdgeBijection U g)
      (inj : ∀ u v, vertexSum U g u%q=vertexSum U g v%q → u=v)
      (zero : vertexSum U g r%q=0) (condition : r=w ∨ vertexSum U g r≠q) : IsAntimagic T := by
    apply antimagic_add_leaf U T w (deleteLast_edges ..) g hg inj (positive_vertex_sum U g hg w support)
    intro v diff eq
    have vr := inj v r (by simp [eq,zero])
    grind
  by_cases hr : r=w
  · exact finish f hf hi hz (.inl hr)
  by_cases eq : vertexSum U f r=q
  · let g := fun e => q-f e
    have ⟨hg,ginj⟩ := reflected_edge_graceful U f hf hi qpos
    have sum := complement_edge_sum U f hf r
    change vertexSum U g r+vertexSum U f r=U.deg r*q at sum
    have root : 3≤U.deg r := high.resolve_left hr
    have larger : q<vertexSum U g r := by
      have le := Nat.mul_le_mul_right q root
      rw [eq] at sum; omega
    have zero : vertexSum U g r%q=0 := by
      have zz := congrArg (·%q) sum
      simpa [Nat.add_mod,eq] using zz
    exact finish g hg ginj zero (.inr (Nat.ne_of_gt larger))
  · exact finish f hf hi hz (.inr eq)

end AntimagicTrees
