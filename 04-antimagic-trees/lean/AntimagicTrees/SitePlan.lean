import AntimagicTrees.PlaceCore

namespace AntimagicTrees

def widths (s : GadgetShape) : Nat × Nat × Nat :=
  match s with
  | .twoPairs => (2,0,0)
  | .threePairs => (2,2,0)
  | .oppositeTriples => (3,3,0)
  | .commonOdd => (3,0,3)
  | .mixed => (2,3,3)

def reservedSlots {q} (a b p s h v : Fin q) (sh : GadgetShape) :=
  (if v=a then 1 else 0)+(if v=b then 1 else 0)+
  (if v=p then (widths sh).1 else 0)+(if v=s then (widths sh).2.1 else 0)+
  (if v=h then (widths sh).2.2 else 0)

/-- Ownership and capacity of the catalog's nonempty blocks. Unused blocks may
    share an owner, since those blocks have length zero. -/
structure SitePlan {q} (T : FinTree q) (r a b : Fin q) (sh : GadgetShape) where
  p : Fin q
  s : Fin q
  h : Fin q
  parentA : parent T r a=p
  parentB : parent T r b=if sh=.twoPairs ∨ sh=.commonOdd then p else s
  apart : a ≠ p ∧ a ≠ s ∧ a ≠ h ∧ b ≠ p ∧ b ≠ s ∧ b ≠ h
  twoEven : sh=.twoPairs → (children T r p).length%2=0
  capacity : ∀ v, reservedSlots a b p s h v sh ≤ (children T r v).length ∧
    (children T r v).length-reservedSlots a b p s h v sh ≠ 1

private theorem sum_mod_two (xs : List Nat) :
    xs.sum%2=(xs.map fun v => v%2).sum%2 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mod,ih]

theorem other_odd {q} (T : FinTree q) (r a b p : Fin q) (odd : q%2=1)
    (ab : a≠b) (ap : a≠p) (bp : b≠p) (aa : (children T r a).length%2=1)
    (bb : (children T r b).length%2=1) (pp : (children T r p).length%2=1) :
    ∃ h, h≠a ∧ h≠b ∧ h≠p ∧ (children T r h).length%2=1 := by
  apply Classical.byContradiction
  intro no
  let c := fun v => (children T r v).length
  let F := putBlocks [(a,[1]),(b,[1]),(p,[1])]
  have vals (v) : (F v).sum=c v%2 := by
    by_cases va : v=a
    · subst v; simp [F,putBlocks,ab,ap,c,aa]
    · by_cases vb : v=b
      · subst v; simp [F,putBlocks,Ne.symm ab,bp,c,bb]
      · by_cases vp : v=p
        · subst v; simp [F,putBlocks,Ne.symm ap,Ne.symm bp,c,pp]
        · have h : (c v)%2 ≠ 1 := fun hx => no ⟨v,va,vb,vp,hx⟩
          simp [F,putBlocks,va,vb,vp]; omega
  have perm := (putBlocks_perm [(a,[1]),(b,[1]),(p,[1])]).sum_nat
  have hsum (vs : List (Fin q)) : (vs.flatMap F).sum = (vs.map (fun v => (F v).sum)).sum := by
    induction vs with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons,ih]
  change ((List.finRange q).flatMap F).sum=3 at perm
  rw [hsum] at perm
  simp only [vals] at perm
  have ht := sum_mod_two ((List.finRange q).map c)
  simp only [List.map_map,Function.comp_def] at ht
  rw [perm] at ht
  have total : ((List.finRange q).map c).sum=q-1 := children_total T r
  omega

/-- Orient a mixed row with the even-sized parent first. -/
private theorem choose_plan_ordered {q} (T : FinTree q) (r a b : Fin q) (odd : q%2=1)
    (ar : a≠r) (br : b≠r) (ab : a≠b) (aa : (children T r a).length=1)
    (bb : (children T r b).length=1)
    (others : ∀ v, v≠a → v≠b → (children T r v).length≠1)
    (na : T.adj a b=false)
    (mixedOrder : (children T r (parent T r a)).length%2=1 →
      (children T r (parent T r b)).length%2=1) :
    ∃ sh, Nonempty (SitePlan T r a b sh) := by
  let p := parent T r a
  let s := parent T r b
  let c := fun v => (children T r v).length
  have ap : a ≠ p := by have := (parent_spec T r a ar).2; intro e; change a=parent T r a at e; rw [← e] at this; omega
  have bs : b ≠ s := by have := (parent_spec T r b br).2; intro e; change b=parent T r b at e; rw [← e] at this; omega
  have as' : a ≠ s := by intro he; have e := (parent_spec T r b br).1; change a=parent T r b at he; rw [←he,na] at e; contradiction
  have bp : b ≠ p := by intro he; have e := (parent_spec T r a ar).1; change b=parent T r a at he; rw [←he,T.symm b a,na] at e; contradiction
  have enough (v u : Fin q) (nonroot : u≠r) (hparent : parent T r u=v) (va : a≠v) (vb : b≠v) : 2≤c v := by
    have hm : u ∈ children T r v := List.mem_filter.mpr ⟨(mem_nonroots ..).2 nonroot,by simp [hparent]⟩
    have pos := List.length_pos_of_mem hm
    have ne := others v (Ne.symm va) (Ne.symm vb)
    change 2 ≤ (children T r v).length; omega
  have cp := enough p a ar rfl ap bp
  have cs := enough s b br rfl as' bs
  have ca : c a=1 := aa
  have cb : c b=1 := bb
  have rest (v) (ha : v≠a) (hb : v≠b) : c v≠1 := others v ha hb
  change c p%2=1 → c s%2=1 at mixedOrder
  by_cases same : p=s
  · by_cases even : c p%2=0
    · refine ⟨.twoPairs,⟨p,p,p,rfl,?_,⟨ap,ap,ap,bp,bp,bp⟩,(fun _ => even),?_⟩⟩
      · simpa [s] using same.symm
      · intro v; change _ ≤ c v ∧ c v-_≠1
        simp [reservedSlots,widths]; grind
    · have par : c p%2=1 := by omega
      obtain ⟨h,ha,hb,hp,ho⟩ := other_odd T r a b p odd ab ap bp (by simp [aa]) (by simp [bb]) par
      change c h%2=1 at ho
      have hsize := rest h ha hb
      refine ⟨.commonOdd,⟨p,p,h,rfl,?_,⟨ap,ap,Ne.symm ha,bp,bp,Ne.symm hb⟩,(by intro e; contradiction),?_⟩⟩
      · simpa [s] using same.symm
      · intro v; change _ ≤ c v ∧ c v-_≠1
        simp [reservedSlots,widths]; grind
  · by_cases oddP : c p%2=1
    · have oddS := mixedOrder oddP
      refine ⟨.oppositeTriples,⟨p,s,p,rfl,rfl,⟨ap,as',ap,bp,bs,bp⟩,(by intro e; contradiction),?_⟩⟩
      intro v; change _ ≤ c v ∧ c v-_≠1
      simp [reservedSlots,widths]; grind
    · by_cases oddS : c s%2=1
      · obtain ⟨h,ha,hb,hs,ho⟩ := other_odd T r a b s odd ab as' bs (by simp [aa]) (by simp [bb]) oddS
        change c h%2=1 at ho
        have hp : h≠p := fun e => oddP (e ▸ ho)
        have hsize := rest h ha hb
        refine ⟨.mixed,⟨p,s,h,rfl,rfl,⟨ap,as',Ne.symm ha,bp,bs,Ne.symm hb⟩,(by intro e; contradiction),?_⟩⟩
        intro v; change _ ≤ c v ∧ c v-_≠1
        simp [reservedSlots,widths]; grind
      · refine ⟨.threePairs,⟨p,s,p,rfl,rfl,⟨ap,as',ap,bp,bs,bp⟩,(by intro e; contradiction),?_⟩⟩
        intro v; change _ ≤ c v ∧ c v-_≠1
        simp [reservedSlots,widths]; grind

theorem choose_swap_plan {q} (T : FinTree q) (r a b : Fin q) (odd : q%2=1)
    (ar : a≠r) (br : b≠r) (ab : a≠b) (aa : (children T r a).length=1)
    (bb : (children T r b).length=1)
    (others : ∀ v, v≠a → v≠b → (children T r v).length≠1) (na : T.adj a b=false) :
    ∃ sh, Nonempty (SitePlan T r a b sh) ∨ Nonempty (SitePlan T r b a sh) := by
  by_cases h : (children T r (parent T r a)).length%2=1 → (children T r (parent T r b)).length%2=1
  · obtain ⟨sh,hp⟩ := choose_plan_ordered T r a b odd ar br ab aa bb others na h
    exact ⟨sh,.inl hp⟩
  · obtain ⟨sh,hp⟩ := choose_plan_ordered T r b a odd br ar (Ne.symm ab) bb aa
      (fun v hb ha => others v ha hb) (by rw [T.symm,na]) (by grind)
    exact ⟨sh,.inr hp⟩

end AntimagicTrees
