import AntimagicTrees.ElevenCertificates

namespace AntimagicTrees

private theorem odd_count {α : Type} (f : α → Nat) (xs : List α) :
    (xs.filter fun x => decide (f x%2=1)).length=(xs.map fun x => f x%2).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x%2=1
    · simp [h,ih,Nat.add_comm]
    · have zero : f x%2=0 := by omega
      simp [zero,ih]

theorem positive_odd_residual (cap : Fin 11 → Nat) (room : ∀ v, cap v≠1)
    (total : ((List.finRange 11).map cap).sum=6)
    (hasOdd : ((List.finRange 11).map fun v => cap v%2).sum≠0) :
    ∃ x y, x≠y ∧ cap x=3 ∧ cap y=3 ∧ ∀ v, v≠x → v≠y → cap v=0 := by
  let vs := List.finRange 11
  let odds := vs.filter fun v => decide (cap v%2=1)
  have eq := slot_counts vs cap (fun v _ => room v)
  have count : odds.length=((List.finRange 11).map fun v => cap v%2).sum := odd_count cap vs
  change ((List.finRange 11).map cap).sum=3*((List.finRange 11).map fun v => cap v%2).sum+_ at eq
  have n2 : odds.length=2 := by omega
  obtain ⟨x,y,xy⟩ : ∃ x y, odds=[x,y] := by
    cases e : odds with
    | nil => simp_all
    | cons x tail =>
      cases tail with
      | nil => simp_all
      | cons y tail =>
        have h : tail=[] := by
          apply List.length_eq_zero_iff.mp; rw [e] at n2; simp only [List.length_cons] at n2; omega
        subst tail; exact ⟨x,y,rfl⟩
  have one (v) (h : v ∈ odds) : cap v%2=1 := of_decide_eq_true (List.mem_filter.mp h).2
  have cx := one x (by simp [xy])
  have cy := one y (by simp [xy])
  have nd : odds.Nodup := (List.nodup_finRange 11).filter _
  have ne : x≠y := by simpa [xy] using nd
  let R := vs.erase x
  let rest := R.erase y
  have py : y ∈ R := (List.mem_erase_of_ne (Ne.symm ne)).2 (List.mem_finRange y)
  have perm : vs.Perm (x::y::rest) :=
    (List.perm_cons_erase (List.mem_finRange x)).trans ((List.perm_cons_erase py).cons x)
  have sum := (perm.map cap).sum_nat
  change ((List.finRange 11).map cap).sum=cap x+(cap y+(rest.map cap).sum) at sum
  have hx := room x; have hy := room y
  refine ⟨x,y,ne,by omega,by omega,?_⟩
  intro v vx vy
  have mem : v ∈ rest := (List.mem_erase_of_ne vy).2 ((List.mem_erase_of_ne vx).2 (List.mem_finRange _))
  have s := ((List.perm_cons_erase mem).map cap).sum_nat
  simp only [List.map_cons,List.sum_cons] at s
  omega

private theorem classify_eleven (T : FinTree 11) (r a b x y : Fin 11)
    (nd : [r,a,b,x,y].Nodup) (sz : ∀ v, (children T r v).length=elevenArity r a b x y v)
    (pa : parent T r a=r) (pb : parent T r b=r) : IsEdgeGraceful T := by
  have nd' := nd
  simp at nd'
  have root : (children T r r).Perm [a,b] := by
    apply (perm_of_subset_length (xs := [a,b]) (ys := children T r r) ?_ ?_ ?_).symm
    · simp; grind
    · intro w hw; apply List.mem_filter.mpr
      simp [mem_nonroots]; simp at hw; grind
    · rw [sz]; simp [elevenArity]
  have parent_cases (w : Fin 11) (wx : w=x ∨ w=y) :
      parent T r w=a ∨ parent T r w=b ∨ parent T r w=x ∨ parent T r w=y := by
    have wr : w≠r := by grind
    have hm : w ∈ children T r (parent T r w) := List.mem_filter.mpr ⟨(mem_nonroots ..).2 wr,by simp⟩
    have positive := List.length_pos_of_mem hm
    rw [sz] at positive
    have nonroot : parent T r w≠r := by
      intro ep; rw [ep] at hm; have := root.mem_iff.mp hm; simp at this; grind
    unfold elevenArity at positive
    grind
  have px := parent_cases x (.inl rfl)
  have py := parent_cases y (.inr rfl)
  have dx := (parent_spec T r x (by grind)).2
  have dy := (parent_spec T r y (by grind)).2
  have parents_distinct : parent T r x ≠ parent T r y := by
    intro e
    have pcase : parent T r x=a ∨ parent T r x=b := by grind
    have hm (w : Fin 11) (nw : w≠r) (pw : parent T r w=parent T r x) :
        w ∈ children T r (parent T r x) := List.mem_filter.mpr ⟨(mem_nonroots ..).2 nw,by simp [pw]⟩
    have hx := hm x (by grind) rfl
    have hy := hm y (by grind) e.symm
    have perm := List.perm_cons_erase hx
    have ym := (List.mem_erase_of_ne (show y≠x by grind)).2 hy
    have positive := List.length_pos_of_mem ym
    have one := sz (parent T r x)
    have len := perm.length_eq
    unfold elevenArity at one
    simp only [List.length_cons] at len
    grind
  have fork (a' b' x' y') (n : [r,a',b',x',y'].Nodup)
      (ss : ∀ v, (children T r v).length=elevenArity r a' b' x' y' v)
      (aa : parent T r a'=r) (bb : parent T r b'=r) (xx : parent T r x'=a')
      (yy : parent T r y'=b') := eleven_fork T r a' b' x' y' n ss aa bb xx yy
  have stack (a' b' x' y') (n : [r,a',b',x',y'].Nodup)
      (ss : ∀ v, (children T r v).length=elevenArity r a' b' x' y' v)
      (aa : parent T r a'=r) (bb : parent T r b'=r) (xx : parent T r x'=a')
      (yy : parent T r y'=x') := eleven_stack T r a' b' x' y' n ss aa bb xx yy
  have n2 : [r,b,a,x,y].Nodup := by simp; grind
  have n3 : [r,a,b,y,x].Nodup := by simp; grind
  have n4 : [r,b,a,y,x].Nodup := by simp; grind
  have s2 v : (children T r v).length=elevenArity r b a x y v := by rw [sz]; simp [elevenArity,or_comm]
  have s3 v : (children T r v).length=elevenArity r a b y x v := by rw [sz]; simp [elevenArity,or_comm]
  have s4 v : (children T r v).length=elevenArity r b a y x v := by rw [sz]; simp [elevenArity,or_comm]
  rcases px with px | px | px | px <;> rcases py with py | py | py | py <;>
    first | exact fork _ _ _ _ nd sz pa pb px py | exact fork _ _ _ _ n2 s2 pb pa px py |
      exact stack _ _ _ _ nd sz pa pb px py | exact stack _ _ _ _ n2 s2 pb pa px py |
      exact stack _ _ _ _ n3 s3 pa pb py px | exact stack _ _ _ _ n4 s4 pb pa py px | grind

theorem eleven_exactly_three (T : FinTree 11) (ct : T.deg2Count=3) : IsEdgeGraceful T := by
  obtain ⟨r,a,b,ra,rb,ab,na,rs,one⟩ := choose_three_root T ct
  have aa := (one a).2 (.inl rfl)
  have bb := (one b).2 (.inr rfl)
  have rest (v) (ha : v≠a) (hb : v≠b) : (children T r v).length≠1 :=
    fun h => (one v).1 h |>.elim ha hb
  have solve (a b : Fin 11) (ar : a≠r) (br : b≠r) (ab : a≠b)
      (aa : (children T r a).length=1) (bb : (children T r b).length=1)
      (sh : GadgetShape) (L : SitePlan T r a b sh) : IsEdgeGraceful T := by
    by_cases bad : sh=.twoPairs
    · subst sh
      let cap := fun v => (children T r v).length-reservedSlots a b L.p L.s L.h v .twoPairs
      by_cases empty : ((List.finRange 11).map fun v => cap v%2).sum=0
      · exact install_swap_plan T r a b _ ar br ab (by decide) L (.inr (.inr empty))
      let fixed := fun v => reservedSlots a b L.p L.s L.h v .twoPairs
      let F := putBlocks [(a,[1]),(b,[1]),(L.p,[1,1])]
      have fLen v : fixed v=(F v).length := by
        unfold fixed F reservedSlots widths putBlocks
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
        grind
      have all := (putBlocks_perm [(a,[1]),(b,[1]),(L.p,[1,1])]).length_eq
      change (List.flatMap F (List.finRange 11)).length=4 at all
      rw [List.length_flatMap] at all
      have sum (xs : List (Fin 11)) :
          (xs.map fun v => (children T r v).length).sum=(xs.map fun v => (F v).length).sum+(xs.map cap).sum := by
        induction xs with
        | nil => simp
        | cons v xs ih =>
          have le := (L.capacity v).1
          have same := fLen v
          change reservedSlots a b L.p L.s L.h v .twoPairs=(F v).length at same
          simp only [List.map_cons,List.sum_cons,cap] at ih ⊢; omega
      have s := sum (List.finRange 11)
      rw [children_total,all] at s
      obtain ⟨x,y,xy,cx,cy,unused⟩ := positive_odd_residual cap (fun v => (L.capacity v).2) (by omega) empty
      have apart := L.apart
      have cp : L.p=r := by
        apply Classical.byContradiction
        intro h
        have atRoot : cap r=2 := by simp [cap,reservedSlots,widths,rs,Ne.symm ar,Ne.symm br,Ne.symm h]
        by_cases rx : r=x
        · rw [rx,cx] at atRoot; omega
        · by_cases ry : r=y
          · rw [ry,cy] at atRoot; omega
          · have := unused r rx ry; omega
      have car : cap r=0 := by simp [cap,reservedSlots,widths,rs,cp,Ne.symm ar,Ne.symm br]
      have ca : cap a=0 := by simp [cap,reservedSlots,widths,aa,ab,cp,ar]
      have cb : cap b=0 := by simp [cap,reservedSlots,widths,bb,Ne.symm ab,cp,br]
      have nd : [r,a,b,x,y].Nodup := by simp; grind
      apply classify_eleven T r a b x y nd _ (L.parentA.trans cp) (by simpa [cp] using L.parentB)
      intro v
      have rest := unused v
      have bound := (L.capacity v).1
      change _-(reservedSlots a b L.p L.s L.h x .twoPairs)=3 at cx
      change _-(reservedSlots a b L.p L.s L.h y .twoPairs)=3 at cy
      simp [cap,reservedSlots,widths,cp] at rest bound cx cy
      unfold elevenArity
      grind
    · exact install_swap_plan T r a b sh ar br ab (by decide) L (.inr (.inl bad))
  obtain ⟨sh,hp⟩ := choose_swap_plan T r a b (by decide) (Ne.symm ra) (Ne.symm rb) ab aa bb rest na
  rcases hp with l | l
  · exact solve a b (Ne.symm ra) (Ne.symm rb) ab aa bb sh (Classical.choice l)
  · exact solve b a (Ne.symm rb) (Ne.symm ra) (Ne.symm ab) bb aa sh (Classical.choice l)

end AntimagicTrees
