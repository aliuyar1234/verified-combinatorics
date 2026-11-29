import AntimagicTrees.FourEvenLeaves

namespace AntimagicTrees

theorem four_numbered_sites {n} (T : FinTree n) (count : T.deg2Count=4) :
    ∃ site : Fin 4 → Fin n, (∀ i j, site i=site j → i=j) ∧
      (∀ v, T.deg v=2 ↔ ∃ i, site i=v) := by
  obtain ⟨a,b,c,d,nd,named⟩ := four_names T count
  let site (i : Fin 4) := [a,b,c,d].get i
  refine ⟨site,?_,?_⟩
  · intro i j eq
    have distinct := List.pairwise_iff_getElem.mp nd
    by_cases lt : i.val<j.val
    · exact False.elim (distinct _ _ i.isLt j.isLt lt eq)
    by_cases gt : j.val<i.val
    · exact False.elim (distinct _ _ j.isLt i.isLt gt eq.symm)
    exact Fin.ext (by omega)
  · intro v
    have h : T.deg v=2 ↔ v∈[a,b,c,d] := by simpa using named v
    rw [h]
    constructor
    · intro hv; obtain ⟨i,hi⟩ := List.get_of_mem hv; exact ⟨i,hi⟩
    · rintro ⟨i,rfl⟩; exact [a,b,c,d].get_mem i

private def tenParent (atBranch : Fin 4 → Bool) (j : Fin 10) : Fin 10 :=
  match j.val with
  | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 9
  | 5 => if atBranch 0 then 8 else 0
  | 6 => if atBranch 1 then 8 else 0
  | 7 => if atBranch 2 then 8 else 0
  | 9 => if atBranch 3 then 8 else 0
  | _ => 0

private def tenKids (atBranch : Fin 4 → Bool) (i : Fin 10) :=
  (List.finRange 10).filter fun j => decide (j≠0 ∧ tenParent atBranch j=i)

private def tenWeight (atBranch : Fin 4 → Bool) (i : Fin 10) :=
  i.val+((tenKids atBranch i).map Fin.val).sum

private theorem ten_separates (f : Fin 4 → Bool) (three : (tenKids f 0).length=3) :
    ∀ i j, tenWeight f i=tenWeight f j → i=j := by
  let flags (a b c d : Bool) (i : Fin 4) := [a,b,c,d][i.val]'i.isLt
  have all : ∀ a b c d, (tenKids (flags a b c d) 0).length=3 →
      ∀ i j, tenWeight (flags a b c d) i=tenWeight (flags a b c d) j → i=j := by decide +kernel
  have eq : flags (f 0) (f 1) (f 2) (f 3)=f := by
    funext i; have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  have h := all (f 0) (f 1) (f 2) (f 3)
  rw [eq] at h
  exact h three

theorem ten_double_star {T : FinTree 10} (r b : Fin 10) (nb : b≠r) (db : T.deg b=3)
    (dr : T.deg r=3) (branches : ∀ v, 3≤T.deg v → v=r ∨ v=b)
    (count : T.deg2Count=4) (tips : ∀ v, T.deg v=2 → ∃ l, children T r v=[l] ∧ T.deg l=1) :
    IsAntimagic T := by
  classical
  obtain ⟨site,si,named⟩ := four_numbered_sites T count
  have ds i := (named (site i)).2 ⟨i,rfl⟩
  let tip i := (tips (site i) (ds i)).choose
  have tprop i := (tips (site i) (ds i)).choose_spec
  have dt i : T.deg (tip i)=1 := (tprop i).2
  have pt i : parent T r (tip i)=site i := (member_child T r (site i) (tip i)).1
    (by rw [(tprop i).1]; simp [tip]) |>.2
  have ti i j (eq : tip i=tip j) : i=j := si i j (by rw [←pt,←pt,eq])
  have parentHigh v (vr : v≠r) (nonleaf : 2≤T.deg v) : 3≤T.deg (parent T r v) := by
    have mem := (member_child T r (parent T r v) v).2 ⟨vr,rfl⟩
    have pos := List.length_pos_of_mem mem
    by_cases eq : parent T r v=r
    · simp [eq,dr]
    have h := degree_children T r (parent T r v); simp [eq] at h
    by_cases two : T.deg (parent T r v)=2
    · obtain ⟨i,hi⟩ := (named _).1 two
      rw [←hi,(tprop i).1] at mem
      have e : v=tip i := by simpa [tip] using mem
      rw [e,dt] at nonleaf; omega
    · omega
  have bp : parent T r b=r := (branches _ (parentHigh b nb (by omega))).resolve_right
    (fun e => by have h := (parent_spec T r b nb).2; rw [e] at h; omega)
  have sr i : site i≠r := by intro e; have := ds i; rw [e,dr] at this; contradiction
  let branch (i : Fin 4) := decide (parent T r (site i)=b)
  have sp i : parent T r (site i)=(if branch i then b else r) := by
    have h := branches _ (parentHigh (site i) (sr i) (by rw [ds]; decide))
    rcases h with eq|eq
    · simp [branch,eq,Ne.symm nb]
    · simp [branch,eq]
  let addresses := [r,tip 0,tip 1,tip 2,tip 3,site 0,site 1,site 2,b,site 3]
  let addr (i : Fin 10) := addresses.get i
  have nd : addresses.Nodup := by
    have sPair i j (ne : i≠j) : site i≠site j := fun e => ne (si i j e)
    have tPair i j (ne : i≠j) : tip i≠tip j := fun e => ne (ti i j e)
    have st i j : tip i≠site j := fun e => by have h := dt i; rw [e,ds] at h; contradiction
    have tr i : r≠tip i := fun e => by have h := dr; rw [e,dt] at h; contradiction
    have tb i : tip i≠b := fun e => by have h := dt i; rw [e,db] at h; contradiction
    have sb i : site i≠b := fun e => by have h := ds i; rw [e,db] at h; contradiction
    simp [addresses,Ne.symm nb,tr,fun i => Ne.symm (sr i),tb,sb,Ne.symm (sb 3),st,sPair,tPair]
  have inj (i j : Fin 10) (eq : addr i=addr j) : i=j := by
    have off := List.pairwise_iff_getElem.mp nd
    by_cases lt : i.val<j.val
    · exact False.elim (off _ _ i.isLt j.isLt lt eq)
    by_cases gt : j.val<i.val
    · exact False.elim (off _ _ j.isLt i.isLt gt eq.symm)
    exact Fin.ext (by omega)
  have perm : ((List.finRange 10).map addr).Perm (List.finRange 10) :=
    perm_of_subset_length (List.pairwise_map.mpr ((List.nodup_finRange _).imp
      fun ne eq => ne (inj _ _ eq))) (fun v _ => List.mem_finRange v) (by simp)
  have surj v : ∃ i, addr i=v := by
    obtain ⟨i,_,hi⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange v)); exact ⟨i,hi⟩
  let g v := (surj v).choose
  have back v : addr (g v)=v := (surj v).choose_spec
  have front i : g (addr i)=i := inj _ _ (back (addr i))
  have zero : addr 0=r := rfl
  have hg : RootBijection r g := ⟨by rw [←zero,front]; rfl,
    fun x y h => (back x).symm.trans ((congrArg addr h).trans (back y)), fun i => ⟨_,front i⟩⟩
  have parents j (ne : j≠0) : parent T r (addr j)=addr (tenParent branch j) := by
    have h : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pt 0
    · exact pt 1
    · exact pt 2
    · exact pt 3
    · change parent T r (site 0)=addr (if branch 0 then 8 else 0)
      rw [sp]; split <;> rfl
    · change parent T r (site 1)=addr (if branch 1 then 8 else 0)
      rw [sp]; split <;> rfl
    · change parent T r (site 2)=addr (if branch 2 then 8 else 0)
      rw [sp]; split <;> rfl
    · exact bp
    · change parent T r (site 3)=addr (if branch 3 then 8 else 0)
      rw [sp]; split <;> rfl
  have kids i : (children T r (addr i)).Perm ((tenKids branch i).map addr) := by
    apply (List.perm_ext_iff_of_nodup (((List.nodup_finRange _).erase r).filter _)
      (List.pairwise_map.mpr (((List.nodup_finRange _).filter _).imp fun ne eq => ne (inj _ _ eq)))).2
    intro v
    change v∈children T r (addr i) ↔ v∈(tenKids branch i).map addr
    rw [member_child]
    constructor
    · rintro ⟨nr,atV⟩
      obtain ⟨j,rfl⟩ := surj v
      have nz : j≠0 := fun e => nr (e ▸ zero)
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true
        ⟨nz,inj _ _ ((parents j nz).symm.trans atV)⟩⟩,rfl⟩
    · rintro h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      obtain ⟨ne,atV⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
      exact ⟨fun e => ne (inj _ _ (e.trans zero.symm)),(parents _ ne).trans (congrArg addr atV)⟩
  have rootWidth := (kids 0).length_eq
  have rootD := degree_children T r r; simp [dr] at rootD
  rw [zero,List.length_map] at rootWidth
  have sep := ten_separates branch (by omega)
  let f := edgeLabels T r g
  have weight i : vertexSum T f (addr i)=tenWeight branch i := by
    rw [rootedSum_agrees T r _ g f hg.1 (fun _ h => edgeLabels_parent T r _ g h)]
    unfold rootedSum tenWeight
    rw [front]
    have eq := ((kids i).map fun v => (g v).val).sum_nat
    simpa [List.map_map,Function.comp_def,front] using congrArg (i.val+·) eq
  refine ⟨f,edgeLabels_valid T r hg,?_⟩
  intro u v eq
  obtain ⟨i,rfl⟩ := surj u
  obtain ⟨j,rfl⟩ := surj v
  rw [weight,weight] at eq
  exact congrArg addr (sep i j eq)

end AntimagicTrees
