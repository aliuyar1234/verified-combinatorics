import AntimagicTrees.FourNine
import AntimagicTrees.FourIntervalPacking

namespace AntimagicTrees

/-- Choose a branching root adjacent to one of the four sites. Then one
of the regular parents in the abstract profile has at least three children. -/
theorem four_branch_parent {q} (T : FinTree q) (odd : q%2=1) (four : T.deg2Count=4) :
    ∃ r s, 3≤T.deg r ∧ T.deg s=2 ∧ parent T r s=r := by
  obtain ⟨b,high,_⟩ := even_branch_of_four T odd four
  obtain ⟨a,_,_,_,_,names⟩ := four_names T four
  have find (k : Nat) (v : Fin q) (h : depth T b v=k) (site : T.deg v=2) :
      ∃ r s, 3≤T.deg r ∧ T.deg s=2 ∧ parent T r s=r := by
    induction k using Nat.strongRecOn generalizing v with
    | ind k ih =>
      have away : v≠b := by intro eq; subst v; omega
      let p := parent T b v
      have near : T.adj p v=true := (parent_spec T b v away).1
      by_cases unary : T.deg p=2
      · exact ih (depth T b p) (by simpa [←h,p] using (parent_spec T b v away).2) p rfl unary
      · have mem : v∈children T b p := (member_child ..).2 ⟨away,rfl⟩
        have width := List.length_pos_of_mem mem
        have branch : 3≤T.deg p := by
          by_cases eq : p=b
          · rw [eq]; omega
          · have := degree_children T b p
            simp [eq] at this
            omega
        have ne : v≠p := by intro eq; rw [eq,T.loopless] at near; contradiction
        exact ⟨p,v,branch,site,parent_of_root_neighbor T p v ne.symm near⟩
  exact find _ a rfl ((names a).2 (by simp))

/-- Reduce the width at a regular parent with k pinned children. Every
discarded slot belongs to a pair, so a prefix that fits at the reduced
width also fits at the original width. -/
def fourReducedWidth (k w : Nat) : Nat :=
  if w < k+2 then w else k+2+(w-(k+2))%2

theorem four_reduced_width_spec {k w : Nat} (pins : k≤w) (regular : 2≤w) :
    k≤fourReducedWidth k w ∧ 2≤fourReducedWidth k w ∧
    fourReducedWidth k w≤k+3 ∧ fourReducedWidth k w≤w ∧
    (w-fourReducedWidth k w)%2=0 ∧ (3≤w → 0<k → 3≤fourReducedWidth k w) := by
  unfold fourReducedWidth
  split <;> omega

/-- After reserving the four unary children, the reduced regular parent
blocks and the parity-forced three slots, the spare pair/triple blocks
include two of one size. Regular parents together have at most four
pinned heads; there are at most four of those parents. -/
theorem four_large_spare_blocks {q reduced auxiliary pairs triples : Nat}
    (large : 57≤q) (small : reduced≤4+3*4) (aux : auxiliary≤3)
    (account : q-1 = 4+reduced+auxiliary+2*pairs+3*triples) :
    2≤pairs ∨ 2≤triples := by omega

/-- A parent is either one of the four unary sites or the regular parent
of a representative site. Equal regular parents use the same name. -/
abbrev FourParentName := Sum (Fin 4) (Fin 4)

structure FourNamedProfile where
  up : Fin 4 → FourParentName
  regularWidth : Fin 4 → Fin 8

def fourHeadCount (up : Fin 4 → FourParentName) (j : Fin 4) : Nat :=
  ((List.finRange 4).filter fun i => decide (up i = .inr j)).length

/-- Extract a finite named profile directly from any numbering of the sites.
The depth inequalities rule out unary cycles. The child bound rules out
forks at unary vertices. The regular widths are representatives in Fin 8. -/
theorem four_named_profile_separated {q} (T : FinTree q) (r : Fin q) (branch : 3≤T.deg r)
    (site : Fin 4 → Fin q) (injective : ∀ i j, site i=site j → i=j)
    (named : ∀ v, T.deg v=2 ↔ ∃ i, site i=v) (near : ∃ i, parent T r (site i)=r) :
    ∃ P : FourNamedProfile,
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j ∧
          depth T r (site j)<depth T r (site i)) ∧
      (∀ i i' j, P.up i=.inl j → P.up i'=.inl j → i=i') ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧
          ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      (∀ i j, P.up i=.inr i → P.up j=.inr j → parent T r (site i)=parent T r (site j) → i=j) ∧
      (∃ j, P.up j=.inr j ∧ 3≤(P.regularWidth j).val) := by
  classical
  let par i := parent T r (site i)
  have two i := (named (site i)).2 ⟨i,rfl⟩
  have apart i : site i≠r := by intro e; have := two i; rw [e] at this; omega
  let representative (v : Fin q) := if h : ∃ i, par i=v then h.choose else (0 : Fin 4)
  have rep i : par (representative (par i))=par i := by
    have ex : ∃ j, par j=par i := ⟨i,rfl⟩
    simpa [representative,ex] using ex.choose_spec
  let up (i : Fin 4) : FourParentName :=
    if h : ∃ j, site j=par i then .inl h.choose else .inr (representative (par i))
  have atSite i j (h : up i=.inl j) : par i=site j := by
    unfold up at h
    split at h
    · rename_i found
      exact (congrArg site (Sum.inl.inj h).symm ▸ found.choose_spec).symm
    · contradiction
  have atRegular i j (h : up i=.inr j) :
      up j=.inr j ∧ par i=par j ∧ ∀ k, par j≠site k := by
    unfold up at h
    split at h
    · contradiction
    · rename_i outside
      obtain rfl := Sum.inr.inj h
      have eq := rep i
      refine ⟨?_,eq.symm,?_⟩
      · simp [up,eq,outside]
      · intro k h
        exact outside ⟨k,h.symm.trans eq⟩
  let width j := fourReducedWidth (fourHeadCount up j) (children T r (par j)).length
  have bound j : width j<8 := by
    have lt := List.length_filter_le (fun i => decide (up i = .inr j)) (List.finRange 4)
    simp only [List.length_finRange] at lt
    unfold width fourReducedWidth fourHeadCount
    split <;> omega
  let P : FourNamedProfile := ⟨up,fun j => ⟨width j,bound j⟩⟩
  refine ⟨P,?_,?_,atRegular,fun _ _ => rfl,?_,?_⟩
  · intro i j h
    have eq := atSite i j h
    exact ⟨eq,eq ▸ (parent_spec T r (site i) (apart i)).2⟩
  · intro i i' j h h'
    have wd := degree_children T r (site j)
    simp [apart,two] at wd
    obtain ⟨v,hv⟩ := singleton_of_length (children T r (site j)) (by omega)
    have one k (hk : up k=.inl j) : site k=v := by
      have mem := (member_child T r (site j) (site k)).2 ⟨apart k,atSite k j hk⟩
      simpa [hv] using mem
    exact injective _ _ ((one i h).trans (one i' h').symm)
  · intro i j hi hj eq
    have fixed (k : Fin 4) (hk : up k=.inr k) : representative (par k)=k := by
      unfold up at hk
      split at hk <;> simp_all
    exact (fixed i hi).symm.trans ((congrArg representative eq).trans (fixed j hj))
  · obtain ⟨i,hi⟩ := near
    change par i=r at hi
    have outside : ¬ ∃ k, site k=par i := by rw [hi]; exact fun ⟨k,h⟩ => apart _ h
    let j := representative (par i)
    have h : up i=.inr j := by simp [up,j,outside]
    obtain ⟨hj,eq,_⟩ := atRegular i j h
    have mem : i∈(List.finRange 4).filter (fun k => decide (up k = .inr j)) := List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true h⟩
    have pos : 0<fourHeadCount up j := List.length_pos_of_mem mem
    have wd := degree_children T r r
    simp at wd
    have large : 3≤(children T r (par j)).length := by rw [←eq,hi]; omega
    refine ⟨j,hj,?_⟩
    change 3≤fourReducedWidth _ _
    unfold fourReducedWidth
    split <;> omega

theorem four_named_profile {q} (T : FinTree q) (r : Fin q) (branch : 3≤T.deg r)
    (site : Fin 4 → Fin q) (injective : ∀ i j, site i=site j → i=j)
    (named : ∀ v, T.deg v=2 ↔ ∃ i, site i=v) (near : ∃ i, parent T r (site i)=r) :
    ∃ P : FourNamedProfile,
      (∀ i j, P.up i=.inl j → parent T r (site i)=site j ∧
          depth T r (site j)<depth T r (site i)) ∧
      (∀ i i' j, P.up i=.inl j → P.up i'=.inl j → i=i') ∧
      (∀ i j, P.up i=.inr j → P.up j=.inr j ∧
          parent T r (site i)=parent T r (site j) ∧
          ∀ k, parent T r (site j)≠site k) ∧
      (∀ j, P.up j=.inr j → (P.regularWidth j).val=
          fourReducedWidth (fourHeadCount P.up j) (children T r (parent T r (site j))).length) ∧
      (∃ j, P.up j=.inr j ∧ 3≤(P.regularWidth j).val) := by
  obtain ⟨P,a,b,c,d,_,e⟩ := four_named_profile_separated T r branch site injective named near
  exact ⟨P,a,b,c,d,e⟩

-- Preserve the public elimination rule generated by the original extraction proof.
theorem four_named_profile.match_1_4 {q : Nat} (r : Fin q) (site : Fin 4 → Fin q)
    (motive : (∃ k, site k=r) → Prop) (h : ∃ k, site k=r)
    (step : ∀ k (eq : site k=r), motive ⟨k,eq⟩) : motive h :=
  four_named_profile_separated.match_1_4 r site motive h step

/-- Decompose every unused capacity into pairs and at most one triple.
If the base has odd total width, a triple exists to balance it. Even after
reserving that triple there are two spare pairs or two spare triples. -/
theorem four_profile_spares {q} (T : FinTree q) (r : Fin q) (odd : q%2=1)
    (large : 57≤q) (base : Fin q → Nat)
    (fit : ∀ v, base v ≤ (children T r v).length)
    (room : ∀ v, (children T r v).length-base v≠1)
    (size : ((List.finRange q).map base).sum≤20) :
    ∃ pairs triples : Fin q → Nat,
      (∀ v, (children T r v).length=base v+2*pairs v+3*triples v ∧ triples v≤1) ∧
      let forced := ((List.finRange q).map base).sum%2
      forced≤((List.finRange q).map triples).sum ∧
      (2≤((List.finRange q).map pairs).sum ∨ forced+2≤((List.finRange q).map triples).sum) := by
  let residual v := (children T r v).length-base v
  let triples v := residual v%2
  let pairs v := (residual v-3*triples v)/2
  have split v : (children T r v).length=base v+2*pairs v+3*triples v ∧ triples v≤1 := by
    have := fit v
    have := room v
    dsimp [pairs,triples,residual]
    omega
  have add (xs : List (Fin q)) : (xs.map (fun v => (children T r v).length)).sum =
      (xs.map base).sum+2*(xs.map pairs).sum+3*(xs.map triples).sum := by
    induction xs with
    | nil => simp
    | cons v vs ih =>
      have := (split v).1
      simp only [List.map_cons,List.sum_cons]
      omega
  have count := add (List.finRange q)
  rw [children_total] at count
  refine ⟨pairs,triples,split,?_⟩
  dsimp only
  omega

end AntimagicTrees
