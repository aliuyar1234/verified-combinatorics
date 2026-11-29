import AntimagicTrees.ForestFill

namespace AntimagicTrees

private def exchange {n} (a b v : Fin n) := if v=a then b else if v=b then a else v

private theorem invert_exchange {n} (a b v : Fin n) : exchange a b (exchange a b v)=v := by
  by_cases e : a=b <;> by_cases x : v=a <;> by_cases y : v=b <;> simp_all [exchange,Ne.symm]

theorem max_swap_finish {q} (odd : q%2=1) (T : FinTree (q+1)) (r cut z a b k : Fin (q+1))
    (rc : r≠cut) (ar : a≠r) (br : b≠r) (ab : a≠b) (unary : children T r cut=[z])
    (collisionSite : k=(if z=a then b else if z=b then a else z))
    (defect : T.deg r≠T.deg k+(if k=cut ∨ k=z then 1 else 0))
    (values : Fin (q+1) → List Nat)
    (sizes : ∀ v, (children T r v).length=(values v).length)
    (all : ((List.finRange (q+1)).flatMap values).Perm ((List.range q).map (·+1)))
    (atCut : values cut=[q])
    (A B : Nat) (distinct : A≠B)
    (inA : A∈values (parent T r a)) (inB : B∈values (parent T r b))
    (sumA : (A+(values a).sum)%q=B%q) (sumB : (B+(values b).sum)%q=A%q)
    (rest : ∀ v, v≠a → v≠b → (values v).sum%q=0) : IsAntimagic T := by
  let marked := [(a,A),(b,B)]
  obtain ⟨g,hg,fix,maps⟩ := realize_marked T r values sizes (by simpa using all) marked
    (by simp [marked,ab]) (by simp [marked,distinct]) (by
      intro e he; simp [marked] at he; rcases he with rfl|rfl <;> simp [ar,br,inA,inB])
  have ga := fix (a,A) (by simp [marked])
  have gb := fix (b,B) (by simp [marked])
  change (g a).val=A at ga; change (g b).val=B at gb
  have gz : (g z).val=q := by have he := (maps cut).sum_nat; simpa [unary,atCut] using he
  have hz := (member_child T r cut z).1 (by simp [unary])
  let f := edgeLabels T r g
  have sums (v) : vertexSum T f v=(g v).val+(values v).sum := by
    rw [rootedSum_agrees T r v g f hg.1 (fun w hw => edgeLabels_parent T r w g hw)]
    exact congrArg ((g v).val+·) (maps v).sum_nat
  have residues (v) : vertexSum T f v%q=(g (exchange a b v)).val%q := by
    by_cases va : v=a
    · simpa [va,sums,exchange,ga,gb] using sumA
    by_cases vb : v=b
    · simpa [vb,sums,exchange,Ne.symm ab,ga,gb] using sumB
    simp [sums,Nat.add_mod,rest v va vb,exchange,va,vb]
  have same (u v) (eq : (g u).val%q=(g v).val%q) :
      u=v ∨ (u=r ∧ v=z) ∨ (u=z ∧ v=r) := by
    have hu := (g u).isLt; have hv := (g v).isLt
    have iz (w) (h : (g w).val=q) := hg.2.1 w z (Fin.ext (h.trans gz.symm))
    have ir (w) (h : (g w).val=0) := hg.2.1 w r (Fin.ext (h.trans hg.1.symm))
    by_cases uq : (g u).val=q <;> by_cases vq : (g v).val=q
    · exact .inl ((iz u uq).trans (iz v vq).symm)
    · rw [uq,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at eq
      exact .inr (.inr ⟨iz u uq,ir v eq.symm⟩)
    · rw [vq,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at eq
      exact .inr (.inl ⟨ir u eq,iz v vq⟩)
    · rw [Nat.mod_eq_of_lt (a:=(g u).val) (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      exact .inl (hg.2.1 u v (Fin.ext eq))
  have maxEd := (parentEdges_perm T r).mem_iff.mp
    (List.mem_map.mpr ⟨z,(mem_nonroots ..).2 hz.1,rfl⟩)
  apply fixed_reflection_separates T f (edgeLabels_valid T r hg) (by omega) cut z r k maxEd
    ((edgeLabels_parent T r z g hz.1).trans gz) hz.2 rc (Ne.symm hz.1) defect
  intro u v e
  rw [residues,residues] at e
  have back (u v) (e : exchange a b u=v) : u=exchange a b v := by rw [←e,invert_exchange]
  have er : exchange a b r=r := by simp [exchange,Ne.symm ar,Ne.symm br]
  change k=exchange a b z at collisionSite
  rcases same _ _ e with h|⟨hr,hz'⟩|⟨hz',hr⟩
  · exact .inl ((back _ _ h).trans (invert_exchange ..))
  · exact .inr (.inl ⟨(back _ _ hr).trans er,(back _ _ hz').trans collisionSite.symm⟩)
  · exact .inr (.inr ⟨(back _ _ hz').trans collisionSite.symm,(back _ _ hr).trans er⟩)

theorem cap_cut_total {q} (T : FinTree (q+1)) (r c : Fin (q+1))
    (one : (children T r c).length=1) :
    ((List.finRange (q+1)).map fun v => if v=c then 0 else (children T r v).length).sum=q-1 := by
  let raw := fun v => (children T r v).length
  let cap := fun v => if v=c then 0 else raw v
  let xs := (List.finRange (q+1)).erase c
  have split := List.perm_cons_erase (List.mem_finRange c)
  have h := (split.map cap).sum_nat
  have j := (split.map raw).sum_nat
  change _=cap c+(xs.map cap).sum at h
  change _=raw c+(xs.map raw).sum at j
  have same : xs.map cap=xs.map raw := List.map_congr_left (fun v hv => by
    have ne : v≠c := fun eq => (List.nodup_finRange _).not_mem_erase (eq ▸ hv)
    simp [cap,ne])
  change ((List.finRange _).map cap).sum=_
  rw [h,same]
  have tot : ((List.finRange _).map raw).sum=q := by simpa [raw] using children_total T r
  change raw c=1 at one
  simp [cap]; omega

theorem append_max {n q} (hq : 0<q) (c : Fin n) (B : Fin n → List Nat)
    (perm : ((List.finRange n).flatMap B).Perm ((List.range (q-1)).map (·+1))) :
    ((List.finRange n).flatMap (fun v => B v++(if v=c then [q] else []))).Perm ((List.range q).map (·+1)) := by
  have single := putBlocks_perm [(c,[q])]
  have sg : ((List.finRange n).flatMap fun v => if v=c then [q] else []).Perm [q] := by
    have funEq : putBlocks [(c,[q])] = fun v => if v=c then [q] else [] := by funext v; simp [putBlocks]
    rw [funEq] at single; exact single
  have grow : (List.range q).map (·+1)=(List.range (q-1)).map (·+1)++[q] := by
    cases q with | zero => omega | succ k => simp [List.range_succ]
  rw [grow]
  exact (collect_appends _ _ _).trans (perm.append sg)

end AntimagicTrees
