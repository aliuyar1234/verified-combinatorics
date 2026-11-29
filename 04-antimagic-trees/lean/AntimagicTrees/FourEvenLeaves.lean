import AntimagicTrees.FourEvenChainCut

namespace AntimagicTrees

theorem branch_leaf_or_ten {n} (T : FinTree n) (large : 10≤n) (four : T.deg2Count=4)
    (r : Fin n) (branch : 3≤T.deg r) :
    (∃ l w, T.deg l=1 ∧ 3≤T.deg w ∧ T.adj w l=true) ∨
    (n=10 ∧ ∃ b, b≠r ∧ T.deg b=3 ∧ T.deg r=3 ∧
      (∀ v, 3≤T.deg v → v=r ∨ v=b) ∧
      ∀ v, T.deg v=2 → ∃ l, children T r v=[l] ∧ T.deg l=1) := by
  classical
  by_cases existsLeaf : ∃ l w, T.deg l=1 ∧ 3≤T.deg w ∧ T.adj w l=true
  · exact .inl existsLeaf
  let vs := List.finRange n
  let leaves := vs.filter fun v => T.deg v==1
  let sites := vs.filter fun v => T.deg v==2
  let branches := vs.filter fun v => decide (3≤T.deg v)
  have lmem v : v∈leaves ↔ T.deg v=1 := by simp [leaves,vs]
  have smem v : v∈sites ↔ T.deg v=2 := by simp [sites,vs]
  have bmem v : v∈branches ↔ 3≤T.deg v := by simp [branches,vs]
  have pos v : 0<T.deg v := by
    by_cases vr : v=r
    · subst v; omega
    · have h := degree_children T r v; simp [vr] at h; omega
  have parLeaf l (hl : l∈leaves) : T.deg (parent T r l)=2 := by
    have dl := (lmem _).1 hl
    have lr : l≠r := by intro eq; subst l; omega
    have adj := (parent_spec T r l lr).1
    have low : ¬3≤T.deg (parent T r l) := fun h => existsLeaf ⟨l,_,dl,h,adj⟩
    have pr : parent T r l≠r := by intro eq; rw [eq] at low; omega
    have cnt := List.length_pos_of_mem ((member_child T r (parent T r l) l).2 ⟨lr,rfl⟩)
    have h := degree_children T r (parent T r l); simp [pr] at h; omega
  have singleton v (dv : T.deg v=2) : ∃ z, children T r v=[z] := by
    have vr : v≠r := by intro eq; subst v; omega
    have h := degree_children T r v; simp [vr] at h
    exact singleton_of_length _ (by omega)
  have inj : (leaves.map (parent T r)).Nodup := by
    apply List.pairwise_map.mpr
    apply ((List.nodup_finRange n).filter _).imp_of_mem
    intro x y hx hy ne eq
    obtain ⟨z,hz⟩ := singleton _ (parLeaf x hx)
    have get (l : Fin n) (hl : l∈leaves) (atV : parent T r l=parent T r x) : l=z := by
      have d := (lmem _).1 hl
      have nr : l≠r := by intro e; subst l; omega
      have mem := (member_child T r _ l).2 ⟨nr,atV⟩
      simpa [hz] using mem
    exact ne ((get x hx rfl).trans (get y hy eq.symm).symm)
  have sub v (hv : v∈leaves.map (parent T r)) : v∈sites := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact (smem _).2 (parLeaf l hl)
  have cardS : sites.length=4 := four
  have lc := length_bound inj sub
  rw [List.length_map,cardS] at lc
  have totals (xs : List (Fin n)) :
      xs.length=(xs.filter fun v => T.deg v==1).length+(xs.filter fun v => T.deg v==2).length+
        (xs.filter fun v => decide (3≤T.deg v)).length ∧
      (xs.map T.deg).sum=(xs.filter fun v => T.deg v==1).length+
        2*(xs.filter fun v => T.deg v==2).length+
        ((xs.filter fun v => decide (3≤T.deg v)).map T.deg).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have dx := pos x
      by_cases one : T.deg x=1
      · simp [one] <;> omega
      by_cases two : T.deg x=2
      · simp [two] <;> omega
      have high : 3≤T.deg x := by omega
      simp [one,two,high] <;> omega
  obtain ⟨sz,ds⟩ := totals vs
  change vs.length=leaves.length+sites.length+branches.length at sz
  change (vs.map T.deg).sum=leaves.length+2*sites.length+(branches.map T.deg).sum at ds
  rw [show vs.length=n from List.length_finRange,cardS] at sz
  rw [degree_sum T r,cardS] at ds
  have bound (xs : List (Fin n)) (includeB : ∀ v∈xs,v∈branches) : 3*xs.length≤(xs.map T.deg).sum := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      have h := (bmem _).1 (includeB v (by simp))
      have ht := ih (fun x hx => includeB x (by simp [hx]))
      simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
  have inequality := bound branches (fun _ h => h)
  have ten : n=10 := by omega
  have sizeB : branches.length=2 := by omega
  have onto : (leaves.map (parent T r)).Perm sites :=
    perm_of_subset_length inj sub (by rw [List.length_map,cardS]; omega)
  have atSite v (h : T.deg v=2) : ∃ l, children T r v=[l] ∧ T.deg l=1 := by
    obtain ⟨l,hl,he⟩ := List.mem_map.mp (onto.mem_iff.mpr ((smem _).2 h))
    obtain ⟨z,hz⟩ := singleton v h
    have dl := (lmem _).1 hl
    have nr : l≠r := by intro e; subst l; omega
    have mem := (member_child T r v l).2 ⟨nr,he⟩
    have eq : l=z := by simpa [hz] using mem
    exact ⟨l,eq ▸ hz,dl⟩
  have hr := List.perm_cons_erase ((bmem r).2 branch)
  obtain ⟨b,hb⟩ := singleton_of_length (branches.erase r) (by have := hr.length_eq; simp at this; omega)
  rw [hb] at hr
  have nb : b≠r := by
    intro eq; subst b
    have nodup : branches.Nodup := (List.nodup_finRange n).filter _
    have h := hr.nodup nodup
    simp at h
  have degrees := (hr.map T.deg).sum_nat
  simp at degrees
  have high := (bmem _).1 (hr.mem_iff.mpr (by simp : b∈[r,b]))
  refine .inr ⟨ten,b,nb,by omega,by omega,?_,atSite⟩
  intro v h
  simpa using hr.mem_iff.mp ((bmem v).2 h)

end AntimagicTrees
