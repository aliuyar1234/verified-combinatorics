import MMSConjecture.Cover
import MMSConjecture.CyclicWeights
import MMSConjecture.SlotColors

namespace MMSConjecture.DoubleInterval

private def grid (xs : List α) (ys : List β) := xs.flatMap (fun x => ys.map (fun y => (x,y)))

private theorem mem_grid (x : α) (y : β) (xs : List α) (ys : List β) :
    (x,y) ∈ grid xs ys ↔ x ∈ xs ∧ y ∈ ys := by simp [grid]

private theorem grid_length (xs : List α) (ys : List β) :
    (grid xs ys).length = xs.length*ys.length := by
  simp [grid,List.length_flatMap,List.map_const',List.sum_replicate_nat]

private theorem grid_nodup (xs : List α) (ys : List β) (hx : xs.Nodup) (hy : ys.Nodup) :
    (grid xs ys).Nodup := by
  rw [List.Nodup,grid,List.pairwise_flatMap]
  constructor
  · intro x _; rw [List.pairwise_map]; exact hy.imp (by intro a b hab he; simp_all)
  · apply hx.imp
    intro x u h a ha b hb he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp_all

private theorem code_bound (l : List α) (xs : List β) (code : α → β × Fin m)
    (hd : l.Nodup) (hm : ∀ a ∈ l, (code a).1 ∈ xs)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, code a=code b → a=b) : l.length ≤ xs.length*m := by
  have h : (l.map code).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact hd.imp_of_mem (fun ha hb h he => h (hinj _ ha _ hb he))
  have sub : l.map code ⊆ grid xs (List.finRange m) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    apply (mem_grid _ _ _ _).mpr
    exact ⟨hm a ha,List.mem_finRange _⟩
  have := h.length_le_of_subset sub
  simpa [grid_length] using this

private def canon (n : Nat) (e : Edge) : Edge := ⟨e.start%n,e.first,e.gap⟩

/-- Enumerate the labeled edges in the same order as the list of translated patterns. -/
def cyclicEdges (n k : Nat) : List Edge :=
  (List.range (k-1)).flatMap (fun i : Nat => (List.range (k-1)).flatMap (fun j : Nat =>
    (List.finRange n).map (fun s : Fin n => ⟨s.val,i+1,j+1⟩)))

private theorem edge_present {n k : Nat} (hn : 0 < n) (e : Edge) (hv : e.valid k) :
    canon n e ∈ cyclicEdges n k := by
  let s := (e.start%n).toNat
  have hs₁ := Int.emod_nonneg e.start (show (n:Int) ≠ 0 by omega)
  have hs₂ := Int.emod_lt_of_pos e.start (show 0 < (n:Int) by omega)
  have h := hv
  dsimp [Edge.valid] at h
  apply List.mem_flatMap.mpr
  refine ⟨(e.first-1).toNat,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨(e.gap-1).toNat,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  refine ⟨⟨s,by dsimp [s]; omega⟩, List.mem_finRange _,?_⟩
  simp only [canon,Edge.mk.injEq]; dsimp [s]; omega

/-- It suffices to count nonnegative labeled edges on every affine-periodic
    integer lift. Distinct labels retain their original cyclic multiplicities. -/
theorem mms_of_periodic_edge_count {n k : Nat} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (count : ∀ (P : Int → Int) (W : Int), 0 ≤ W → (∀ x, P (x+n)=P x+W) →
      k*(k-1)*(k-1) ≤ (cyclicEdges n k).countP (fun e => decide (0 ≤ e.weight P k))) :
    MMSHolds n k := by
  apply mms_of_double_intervals hk hn
  intro w hw
  obtain ⟨P,hperiod,hweight⟩ := cyclic_weight_lift (by omega : 0 < n) w
  let pos := fun e : Edge => decide (0 ≤ e.weight P k)
  let qual := fun e : Fin n → Bool => decide (0 ≤ ((List.finRange n).map (fun t => if e t then w t else 0)).sum)
  have heq (i j : Nat) (hi : i < k-1) (hj : j < k-1) (s : Fin n) :
      pos ⟨s.val,i+1,j+1⟩ = qual (fun t => pattern n k (i+1) (j+1) (CyclicSumset.rightSummand t s)) := by
    have h := hweight s.val s k (i+1) (j+1) (by rw [Int.emod_eq_of_lt (by omega) (by omega)]) (by omega) (by omega)
    dsimp [pos,qual]; simpa only [Int.natCast_add,Int.natCast_one] using congrArg (fun z : Int => decide (0 ≤ z)) h
  have hcnt : (cyclicEdges n k).countP pos=(CyclicSumset.translates (patterns n k)).countP qual := by
    simp only [cyclicEdges,patterns,CyclicSumset.translates,List.flatMap_assoc,List.flatMap_map,
      List.countP_flatMap,List.countP_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    congr 1
    apply List.map_congr_left
    intro j hj
    apply List.countP_congr
    intro s _
    rw [heq i j (List.mem_range.mp hi) (List.mem_range.mp hj) s]
  have h := count P _ hw hperiod
  rw [← List.countP_eq_length_filter]
  exact hcnt ▸ h

private theorem periods (P : Int → Int) {n W : Int} (hp : ∀ z, P (z+n)=P z+W)
    (z q : Int) : P (z+n*q)=P z+q*W := by
  cases q with
  | ofNat m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show z+n*(Int.ofNat (m+1))=(z+n*(Int.ofNat m))+n by simp [Int.mul_add,Int.add_assoc]]
      rw [hp,ih]; simp [Int.add_mul,Int.add_assoc]
  | negSucc m =>
    induction m with
    | zero =>
      have h := hp (z-n)
      rw [Int.sub_add_cancel] at h
      change P (z+n*(-1))=P z+(-1)*W
      rw [show z+n*(-1)=z-n by grind only]; grind only
    | succ m ih =>
      have h := hp (z+n*(Int.negSucc (m+1)))
      rw [show z+n*(Int.negSucc (m+1))+n=z+n*(Int.negSucc m) by
        simp only [Int.negSucc_eq,Int.natCast_add,Int.natCast_one]; grind only] at h
      rw [ih] at h
      simp only [Int.negSucc_eq,Int.natCast_add,Int.natCast_one] at h ⊢
      grind only

private def move (z : Int) (e : Edge) : Edge := ⟨e.start+z,e.first,e.gap⟩

private theorem weight_period (P : Int → Int) {n W : Int} (hp : ∀ z, P (z+n)=P z+W)
    (e : Edge) (k q : Int) : (move (n*q) e).weight P k=e.weight P k := by
  dsimp [Edge.weight,move]
  rw [show e.start+n*q+e.first=(e.start+e.first)+n*q by omega,
      show e.start+n*q+k+e.gap=(e.start+k+e.gap)+n*q by omega,
      show e.start+e.first+n*q+e.gap=(e.start+e.first+e.gap)+n*q by omega]
  simp only [periods P hp]; omega

private theorem canon_weight (P : Int → Int) {n : Nat} {W : Int} (hp : ∀ z, P (z+n)=P z+W)
    (e : Edge) (k : Int) : (canon n e).weight P k=e.weight P k := by
  have he : move ((n:Int)*(e.start/n)) (canon n e)=e := by
    cases e; simp [move,canon,Int.emod_add_mul_ediv]
  exact (he ▸ weight_period P hp (canon n e) k (e.start/n)).symm

private theorem same_in_span {lo n x y : Int} (hx : lo ≤ x ∧ x < lo+n) (hy : lo ≤ y ∧ y < lo+n)
    (he : x%n=y%n) : x=y := by
  have hh := congrArg (fun z => (z-lo)%n) he
  simp only [Int.emod_sub_emod] at hh
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hh
  omega

private def firstEdge (v k i j : Int) (second : Bool) : Edge :=
  if second then ⟨v+i,j,k-i⟩ else ⟨v,i,j⟩

/-- Positive edges rooted at a blocked anchor, in either role of the two-edge decomposition. -/
def reserved (n k : Nat) (anchors : List Int) (e : Edge) :=
  anchors.any (fun z => decide (e.start=z%n ∨ e.start=(z+(k-e.gap))%n))

private abbrev index (k : Nat) := Fin (k-1)
private abbrev job (k : Nat) := Int × (index k × index k)

private def jobEdge {k : Nat} (x : job k) (b : Bool) :=
  firstEdge x.1 k (x.2.1.val+1) (x.2.2.val+1) b

private theorem job_inj {n k : Nat} {lo : Int} {x y : job k} {b : Bool}
    (hx : lo ≤ x.1 ∧ x.1 < lo+n) (hy : lo ≤ y.1 ∧ y.1 < lo+n)
    (he : canon n (jobEdge x b)=canon n (jobEdge y b)) : x=y := by
  obtain ⟨x,i,j⟩ := x; obtain ⟨y,p,q⟩ := y
  dsimp at hx hy
  cases b <;> simp [jobEdge,firstEdge,canon] at he
  · obtain ⟨hz,hi,hj⟩ := he
    have hv := same_in_span hx hy hz
    have h₁ : i=p := Fin.ext (by omega)
    have h₂ : j=q := Fin.ext (by omega)
    simp [hv,h₁,h₂]
  · obtain ⟨hz,hj,hi⟩ := he
    have h₁ : i=p := Fin.ext (by omega)
    have h₂ : j=q := Fin.ext (by omega)
    subst p; subst q
    have h := congrArg (fun z => (z-(i.val+1:Int))%n) hz
    simp only [Int.emod_sub_emod,Int.add_sub_cancel] at h
    simp [same_in_span hx hy h]

/-- Each blocked anchor charges (k-1)² jobs. A positive reserved edge
    receives at most two charges, one in each role of the partition. -/
theorem blocked_charges {n k : Nat} {lo W : Int} (P : Int → Int) (anchors : List Int)
    (hn : 0 < n) (hp : ∀ z, P (z+n)=P z+W) (hd : anchors.Nodup)
    (span : ∀ z ∈ anchors, lo ≤ z ∧ z < lo+n)
    (blocked : ∀ z ∈ anchors, P z ≤ P (z+2*k)) :
    anchors.length*(k-1)*(k-1) ≤
      2*((cyclicEdges n k).filter (fun e => decide (0 ≤ e.weight P k) && reserved n k anchors e)).length := by
  let r := List.finRange (k-1)
  let jobs := grid anchors (grid r r)
  let second := fun x : job k => decide ((jobEdge x false).weight P k < 0)
  let code := fun x : job k => (canon n (jobEdge x (second x)), (if second x then 1 else 0 : Fin 2))
  have hz {x : job k} (h : x ∈ jobs) : x.1 ∈ anchors := ((mem_grid _ _ _ _).mp h).1
  have hh := code_bound jobs ((cyclicEdges n k).filter (fun e => decide (0 ≤ e.weight P k) && reserved n k anchors e))
    code (grid_nodup _ _ hd (grid_nodup _ _ (List.nodup_finRange _) (List.nodup_finRange _))) (by
      intro x hx
      obtain ⟨v,i,j⟩ := x
      have hv := hz hx
      have h := blocked v hv
      have hv' : (firstEdge v k (i.val+1) (j.val+1) (second (v,i,j))).valid k := by
        cases second (v,i,j) <;> dsimp [firstEdge,Edge.valid]; all_goals omega
      apply List.mem_filter.mpr
      refine ⟨edge_present hn _ hv',?_⟩
      simp only [code,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rw [canon_weight P hp]
        by_cases he : second (v,i,j)
        · have hneg := of_decide_eq_true he
          simp only [he,jobEdge,firstEdge,Edge.weight,ite_true,Bool.false_eq_true,ite_false] at hneg ⊢
          have he₁ : v+(i.val+1:Int)+k+((k:Int)-(i.val+1))=v+2*k := by omega
          have he₂ : v+(i.val+1:Int)+(j.val+1)+((k:Int)-(i.val+1))=v+k+(j.val+1) := by omega
          rw [he₁,he₂]; omega
        · rw [show second (v,i,j)=false by simpa using he]
          simpa [second] using he
      · apply List.any_eq_true.mpr
        refine ⟨v,hv,?_⟩
        cases second (v,i,j) <;> simp [canon,jobEdge,firstEdge,show (k:Int)-(k-(i.val+1:Int))=i.val+1 by omega])
    (by
      intro x hx y hy he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      have hb : second x=second y := by
        cases bx : second x <;> cases by' : second y <;> simp [code,bx,by'] at h₂ ⊢
      change canon n (jobEdge x (second x))=canon n (jobEdge y (second y)) at h₁
      rw [←hb] at h₁
      exact job_inj (span _ (hz hx)) (span _ (hz hy)) h₁)
  simp only [jobs,grid_length,r,List.length_finRange] at hh
  simpa only [Nat.mul_assoc,Nat.mul_comm 2] using hh

private abbrev Shape (k : Nat) := Bool × (Fin k × (Fin k × Fin 15))

private def shapes (k : Nat) : List (Shape k) :=
  grid [false,true] (grid (List.finRange k) (grid (List.finRange k) (List.finRange 15)))

private def original {k : Nat} (s : Shape k) :=
  (slots 0 k s.2.2.1.val s.2.1.val)[s.2.2.2.val]?

private def eligible {k : Nat} (s : Shape k) : Bool :=
  decide (2 ≤ s.2.2.1.val ∧ 0 < s.2.1.val ∧ s.2.2.1.val+s.2.1.val ≠ k) && (original s).isSome

private def mirror (k : Nat) (e : Edge) : Edge := ⟨-e.start-k-e.gap,k-e.first,e.gap⟩

private def baseEdge {k : Nat} (s : Shape k) : Edge :=
  let e := (original s).getD ⟨0,0,0⟩
  if s.1 then mirror k e else e

private def lifted {k : Nat} (v : Int) (s : Shape k) := move v (baseEdge s)

private theorem original_valid {k : Nat} (s : Shape k) (h : eligible s) :
    ∃ e, original s=some e ∧ e.valid k := by
  simp [eligible] at h
  cases he : original s with
  | none => simp [he] at h
  | some e =>
    obtain ⟨ht,hv⟩ := List.getElem?_eq_some_iff.mp he
    have hm := List.getElem_mem ht
    refine ⟨e,rfl,?_⟩
    rw [← hv]
    exact slots_valid (by omega) (by omega) (by omega) (by omega) (by omega) _ hm

private theorem move_valid (z : Int) (k : Nat) (e : Edge) (h : e.valid k) : (move z e).valid k := h

private theorem lift_valid {k : Nat} (v : Int) (s : Shape k) (h : eligible s) :
    (lifted v s).valid k := by
  obtain ⟨e,he,hv⟩ := original_valid s h
  apply move_valid
  dsimp only [baseEdge]; rw [he]
  cases s.1 <;> simp_all [mirror,Edge.valid] <;> omega

private def slotCode {k : Nat} (s : Shape k) : Fin 52 :=
  let u := dimensionTag s.2.2.2.val s.2.2.1.val s.2.1.val k
  ⟨(if s.1 then 26 else 0)+u, by
    have h := (dimensionTag_spec (i:=s.2.2.1.val) (j:=s.2.1.val) (k:=k) s.2.2.2.isLt).1
    dsimp [u]; split <;> omega⟩

private theorem congr_slot {n k : Nat} {lo v w : Int} {s t : Shape k}
    (hv : lo ≤ v ∧ v < lo+n) (hw : lo ≤ w ∧ w < lo+n)
    (ha : eligible s) (hb : eligible t) (he : canon n (lifted v s)=canon n (lifted w t))
    (hc : slotCode s=slotCode t) : v=w ∧ s=t := by
  obtain ⟨d,j,i,u⟩ := s; obtain ⟨d',q,p,t⟩ := t
  have hcode := congrArg Fin.val hc
  change (if d then 26 else 0)+dimensionTag u.val i.val j.val k =
    (if d' then 26 else 0)+dimensionTag t.val p.val q.val k at hcode
  have hu := (dimensionTag_spec (i:=i.val) (j:=j.val) (k:=k) u.isLt).1
  have ht := (dimensionTag_spec (i:=p.val) (j:=q.val) (k:=k) t.isLt).1
  have hd : d=d' := by cases d <;> cases d' <;> simp_all <;> omega
  subst d'
  have hc' := Nat.add_left_cancel hcode
  obtain ⟨e,hee,_⟩ := original_valid _ ha
  obtain ⟨f,hff,_⟩ := original_valid _ hb
  have hdim : e.first=f.first ∧ e.gap=f.gap := by
    dsimp only [lifted,baseEdge] at he
    rw [hee,hff] at he
    cases d <;> simp [canon,move,mirror] at he <;> omega
  obtain ⟨he₁,he₂,he₃⟩ := slot_dimensions_inverse u.isLt t.isLt hc' hee hff hdim.1 hdim.2
  have h₁ : u=t := Fin.ext he₁
  have h₂ : i=p := Fin.ext he₂
  have h₃ : j=q := Fin.ext he₃
  subst t; subst p; subst q
  refine ⟨same_in_span hv hw ?_,rfl⟩
  let z := (baseEdge (d,j,i,u)).start
  have hs := congrArg Edge.start he
  change (z+v)%n=(z+w)%n at hs
  have hh := congrArg (fun x => (x-z)%n) hs
  simpa only [Int.emod_sub_emod,show z+v-z=v by omega,show z+w-z=w by omega] using hh

private def hit {k : Nat} (P : Int → Int) (v : Int) (s : Shape k) :=
  eligible s && decide (0 ≤ (lifted v s).weight P k)

private def goodCut (k δ : Nat) (P : Int → Int) (v : Int) :=
  decide ((shapes k).countP (hit P v) ≤ k*(δ-4))

private def reflected (P : Int → Int) (x : Int) := -P (-x)

private theorem mirror_weight (P : Int → Int) (k : Nat) (e : Edge) :
    (mirror k e).weight P k=e.weight (reflected P) k := by
  simp only [mirror,Edge.weight,reflected]
  rw [show -e.start-k-e.gap+(k-e.first)= -(e.start+e.first+e.gap) by omega,
    show -e.start-k-e.gap= -(e.start+k+e.gap) by omega,
    show -(e.start+k+e.gap)+(k:Int)+e.gap= -e.start by omega,
    show -(e.start+e.first+e.gap)+e.gap= -(e.start+e.first) by omega]
  omega

private theorem hit_period {n k : Nat} (P : Int → Int) {W : Int} (hp : ∀ z, P (z+n)=P z+W)
    (v : Int) (s : Shape k) : hit P (v+n) s=hit P v s := by
  have he : lifted (v+n) s=move ((n:Int)*1) (lifted v s) := by simp [lifted,move,Int.add_assoc]
  simp only [hit,he,weight_period P hp]

private theorem good_period {n k δ : Nat} (P : Int → Int) {W : Int} (hp : ∀ z, P (z+n)=P z+W)
    (v : Int) : goodCut k δ P (v+n)=goodCut k δ P v := by
  have he : hit (k:=k) P (v+n)=hit P v := funext (hit_period P hp v)
  simp only [goodCut,he]

private theorem mass_grid (xs : List α) (ys : List β) (f : α × β → Bool) :
    (grid xs ys).countP f=(xs.map (fun x => ys.countP (fun y => f (x,y)))).sum := by
  simp [grid,List.countP_flatMap,List.countP_map,Function.comp_def]

private theorem sum_le (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih (fun a ha => h a (by simp [ha]))
    simp; omega

private theorem sum_add (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a+g a)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

private theorem count_ind (l : List α) (f : α → Bool) :
    l.countP f=(l.map (fun a => if f a then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp [ih,h,Nat.add_comm]

private def boundary {k : Nat} (j i : Fin k) := decide (i.val < 2 ∨ j.val=0 ∨ i.val+j.val=k)

private theorem bounds_count (k : Nat) :
    ((List.finRange k).map (fun j => (List.finRange k).countP (boundary j))).sum ≤ 4*k := by
  let r := List.finRange k
  have unique (f : Fin k → Bool) (h : ∀ a b, f a → f b → a=b) : r.countP f ≤ 1 := by
    let xs := r.filter f
    have nd : xs.Nodup := (List.nodup_finRange k).filter f
    cases he : xs with
    | nil => rw [List.countP_eq_length_filter]; change xs.length ≤ 1; simp [he]
    | cons a l =>
      have hl : l=[] := by
        cases l with
        | nil => rfl
        | cons b l =>
          have ha : a ∈ xs := by simp [he]
          have hb : b ∈ xs := by simp [he]
          have hab := h a b (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
          rw [he] at nd; simp [hab] at nd
      rw [List.countP_eq_length_filter]; change xs.length ≤ 1; simp [he,hl]
  let atZero := fun j : Fin k => decide (j.val=0)
  have hz := unique atZero (fun a b ha hb => Fin.ext (by simp [atZero] at ha hb; omega))
  have col (j : Fin k) : r.countP (boundary j) ≤ (if atZero j then k else 0)+3 := by
    by_cases h : j.val=0
    · have := List.countP_le_length (p:=boundary j) (l:=r); simpa [atZero,h,r] using (Nat.le_trans this (show r.length ≤ k+3 by simp [r]))
    · have hsmall (n : Nat) : (List.finRange n).countP (fun i => decide (i.val < 2)) ≤ 2 := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.finRange_succ_last,List.countP_append,List.countP_map]
          change (List.finRange n).countP (fun i => decide (i.val < 2))+
            [Fin.last n].countP (fun i => decide (i.val < 2)) ≤ 2
          by_cases hn : n < 2
          · have hh := List.countP_le_length (l:=List.finRange n) (p:=fun i => decide (i.val<2))
            rw [List.length_finRange] at hh
            simp [Fin.last,hn]; omega
          · simpa [Fin.last,hn] using ih
      have hdiag := unique (fun i => decide (i.val+j.val=k)) (fun a b ha hb => Fin.ext (by simp at ha hb; omega))
      have hu (l : List (Fin k)) : l.countP (boundary j) ≤ l.countP (fun i => decide (i.val<2))+
          l.countP (fun i => decide (i.val+j.val=k)) := by
        induction l with
        | nil => simp
        | cons i l ih =>
          by_cases ha : i.val<2 <;> by_cases hb : i.val+j.val=k <;> simp [boundary,h,ha,hb] <;> omega
      have hm := hu r; have hs := hsmall k
      dsimp [r] at *; simp [atZero,h]; omega
  have hh := sum_le r _ _ (fun j _ => col j)
  have he (l : List (Fin k)) : (l.map (fun j => if atZero j then k else 0)).sum=l.countP atZero*k := by
    induction l with
    | nil => simp
    | cons j l ih => cases h : atZero j <;> simp [h,ih,Nat.add_mul,Nat.add_comm]
  rw [sum_add,he,List.map_const',List.sum_replicate_nat] at hh
  have := Nat.mul_le_mul_right k hz
  dsimp [r] at *; rw [List.length_finRange] at hh; omega

private theorem hit_witness {k : Nat} (P : Int → Int) (v : Int) (b : Bool) (j i : Fin k)
    (hb : boundary j i=false)
    (hf : failedPair (if b then reflected P else P) (if b then -v else v) j i) :
    0 < (List.finRange 15).countP (fun t => hit P v (b,j,i,t)) := by
  have hvalid : 2 ≤ i.val ∧ 0 < j.val ∧ i.val+j.val≠k := by simp [boundary] at hb; omega
  let z := if b then -v else v
  let Q := if b then reflected P else P
  have he : (slots z k i.val j.val).any (fun e => decide (0 ≤ e.weight Q k)) := by
    simpa [failedPair,hvalid,show ¬ i.val<2 by omega,show j.val≠0 by omega,z,Q] using hf
  obtain ⟨e,he,hpos⟩ := List.any_eq_true.mp he
  obtain ⟨t,ht,hget⟩ := List.mem_iff_getElem.mp he
  have hlen := slots_length z k i.val j.val
  let t' : Fin 15 := ⟨t,by omega⟩
  let s : Shape k := (b,j,i,t')
  have he' : (slots z k i.val j.val)[t]?=some e := (List.getElem?_eq_getElem ht).trans (congrArg some hget)
  have heq := slot_translate 0 z k i.val j.val t
  rw [Int.zero_add,he'] at heq
  have hs : (original s).isSome := by
    cases hm : original s
    · change (slots 0 k i.val j.val)[t]?=none at hm
      rw [hm] at heq; contradiction
    · rfl
  cases hm : original s with
  | none => simp [hm] at hs
  | some e₀ =>
    have hd := hm
    change (slots 0 k i.val j.val)[t]?=some e₀ at hd
    rw [hd] at heq
    have hev : e=move z e₀ := Option.some.inj heq
    apply List.countP_pos_iff.mpr ⟨t',List.mem_finRange _,?_⟩
    change hit P v s
    have hg : eligible s := by simp [eligible,s,hvalid] at hs ⊢; exact hs
    simp only [hit,hg,Bool.true_and,decide_eq_true_eq,lifted,baseEdge,hm,Option.getD_some]
    have h := of_decide_eq_true hpos
    rw [hev] at h
    cases he : b
    · simpa [s,he,z,Q] using h
    · have hx : move v (mirror k e₀)=mirror k (move (-v) e₀) := by simp [move,mirror]; omega
      simpa [s,he,hx,mirror_weight,z,Q] using (show 0 ≤ (move v (mirror k e₀)).weight P k by
        rw [hx,mirror_weight]; simpa [he,z,Q] using h)

private def orientedHits (k : Nat) (P : Int → Int) (v : Int) (b : Bool) :=
  ((List.finRange k).map (fun j => ((List.finRange k).map (fun i =>
    (List.finRange 15).countP (fun t => hit P v (b,j,i,t)))).sum)).sum

private theorem oriented_split (k : Nat) (P : Int → Int) (v : Int) :
    orientedHits k P v false + orientedHits k P v true = (shapes k).countP (hit P v) := by
  simp [shapes,mass_grid,orientedHits]

private theorem failures_le_oriented {k : Nat} (P : Int → Int) (v : Int) (b : Bool) :
    pairFailureCount (k:=k) (if b then reflected P else P) (if b then -v else v) ≤
      4*k+orientedHits k P v b := by
  let r := List.finRange k
  let failures := failedPair (k:=k) (if b then reflected P else P) (if b then -v else v)
  let hits := fun j i : Fin k => (List.finRange 15).countP (fun t => hit P v (b,j,i,t))
  have col (j : Fin k) : r.countP (failures j) ≤ r.countP (boundary j)+(r.map (hits j)).sum := by
    rw [count_ind,count_ind,←sum_add]
    apply sum_le
    intro i _
    cases hb : boundary j i <;> cases hf : failures j i <;> simp
    exact hit_witness P v b j i hb hf
  have hh := sum_le r _ _ (fun j _ => col j)
  rw [sum_add] at hh
  have hu := bounds_count k
  change (r.map (fun j => r.countP (failures j))).sum ≤ _
  dsimp [orientedHits,r,hits] at hh ⊢; omega

private theorem failures_le_hits {k : Nat} (P : Int → Int) (v : Int) (b : Bool) :
    pairFailureCount (k:=k) (if b then reflected P else P) (if b then -v else v) ≤
      4*k+(shapes k).countP (hit P v) := by
  have h := failures_le_oriented (k:=k) P v b
  rw [←oriented_split]; cases b <;> omega

private def positiveEdges (n k : Nat) (P : Int → Int) :=
  (cyclicEdges n k).filter (fun e => decide (0 ≤ e.weight P k))

private def visits (k : Nat) (P : Int → Int) (xs : List Int) :=
  (grid xs (shapes k)).filter (fun x => hit P x.1 x.2)

private theorem shapes_nd (k : Nat) : (shapes k).Nodup := by
  apply grid_nodup _ _ (by decide)
  exact grid_nodup _ _ (List.nodup_finRange _) (grid_nodup _ _ (List.nodup_finRange _) (List.nodup_finRange _))

private def shortSlot {k : Nat} (s : Shape k) : Bool :=
  decide (s.2.2.2.val<5 ∧ s.2.2.2.val≠2)

private def shortHit {k : Nat} (P : Int → Int) (z : Int) (s : Shape k) :=
  shortSlot s && hit P z s

private def shortGood (k : Nat) (P : Int → Int) (z : Int) :=
  decide ((shapes k).countP (shortHit P z) ≤ k*(k-5))

private theorem short_witness {k : Nat} (P : Int → Int) (v : Int) (b : Bool) (j i : Fin k)
    (hb : boundary j i=false)
    (miss : let z := if b then -v else v
            let Q := if b then reflected P else P
            ¬ (Q (z+2*k)<Q z ∧ Q (z+3*k)<Q z)) :
    0 < (List.finRange 15).countP (fun t => shortHit P v (b,j,i,t)) := by
  let z := if b then -v else v
  let Q := if b then reflected P else P
  have hv : 2≤i.val ∧ 0<j.val ∧ i.val+j.val≠k := by simp [boundary] at hb; omega
  apply Nat.pos_of_ne_zero
  intro hn
  have neg (t : Fin 15) (ht : t.val<5 ∧ t.val≠2) (e : Edge)
      (hs : (slots 0 k i.val j.val)[t.val]?=some e) : (move z e).weight Q k < 0 := by
    let s : Shape k := (b,j,i,t)
    have ho : original s=some e := hs
    have el : eligible s := by simp [eligible,s,original,hs,hv]
    have sh : shortSlot s := by simpa [shortSlot,s] using ht
    have h := List.countP_eq_zero.mp hn t (List.mem_finRange t)
    change ¬shortHit P v s=true at h
    simp only [shortHit,sh,Bool.true_and,hit,el,decide_eq_true_eq] at h
    change ¬0≤(move v (if b then mirror k ((original s).getD _) else (original s).getD _)).weight P k at h
    rw [ho] at h
    cases hdir : b
    · simpa [z,Q,hdir] using (show (move v e).weight P k < 0 by simpa [hdir] using h)
    · have eq : move v (mirror k e)=mirror k (move (-v) e) := by simp [move,mirror]; omega
      simpa [z,Q,hdir] using (show (move (-v) e).weight (reflected P) k < 0 by simpa [hdir,eq,mirror_weight] using h)
  have a := neg 0 (by decide) ⟨0,i.val,j.val⟩ (by rfl)
  have h₂ := neg 1 (by decide) ⟨0+i.val,j.val,(k:Int)-i.val⟩ (by rfl)
  have h₃ := neg 3 (by decide) ⟨0+i.val,j.val,(k:Int)+(i.val:Int)/2-i.val⟩ (by rfl)
  have h₄ := neg 4 (by decide) ⟨0+(k:Int)+j.val,(i.val:Int)/2,(k:Int)-j.val⟩ (by rfl)
  change ¬ (Q (z+2*k)<Q z ∧ Q (z+3*k)<Q z) at miss
  simp only [move,Edge.weight] at a h₂ h₃ h₄
  grind only

private theorem short_steps {k : Nat} (P : Int → Int) (v : Int) (b : Bool) (hk : 5≤k)
    (hg : shortGood k P v) :
    let z := if b then -v else v
    let Q := if b then reflected P else P
    Q (z+2*k)<Q z ∧ Q (z+3*k)<Q z := by
  apply Classical.byContradiction; intro miss
  let r := List.finRange k
  let hits := fun j i : Fin k => (List.finRange 15).countP (fun t => shortHit P v (b,j,i,t))
  have col (j : Fin k) : k ≤ r.countP (boundary j)+(r.map (hits j)).sum := by
    rw [count_ind,←sum_add]
    have h := sum_le r (fun _ => 1) (fun i => (if boundary j i then 1 else 0)+hits j i) (fun i _ => by
      cases hb : boundary j i
      · simpa only [hits,Bool.false_eq_true,ite_false,Nat.zero_add] using Nat.succ_le_of_lt (short_witness P v b j i hb miss)
      · simp)
    simpa [r,List.map_const',List.sum_replicate_nat] using h
  have hh := sum_le r (fun _ => k) _ (fun j _ => col j)
  rw [sum_add] at hh
  have he : (r.map (fun j => (r.map (hits j)).sum)).sum ≤ (shapes k).countP (shortHit P v) := by
    simp only [shapes,mass_grid,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
    cases b <;> dsimp [r,hits] <;> omega
  have hl := bounds_count k
  have h := of_decide_eq_true hg
  change (shapes k).countP (shortHit P v)≤k*(k-5) at h
  have eq := congrArg (fun x => k*x) (show k-5+5=k by omega)
  simp [r,List.map_const',List.sum_replicate_nat] at hh
  dsimp only [r] at he; grind only

private def shortCode {k : Nat} (s : Shape k) : Fin 12 :=
  let t := dimensionTag s.2.2.2.val s.2.2.1.val s.2.1.val k
  ⟨(if s.1 then 6 else 0)+min 5 (if t<2 then t else t-1),by split <;> omega⟩

private theorem short_code_recovers {k : Nat} {s t : Shape k} (hs : shortSlot s) (ht : shortSlot t)
    (eq : shortCode s=shortCode t) : slotCode s=slotCode t := by
  let tag := fun a : Shape k => dimensionTag a.2.2.2.val a.2.2.1.val a.2.1.val k
  have limit (a : Shape k) (h : shortSlot a) : tag a<7 ∧ tag a≠2 := by
    have hv := of_decide_eq_true h
    change a.2.2.2.val<5 ∧ a.2.2.2.val≠2 at hv
    rcases (show a.2.2.2.val=0 ∨ a.2.2.2.val=1 ∨ a.2.2.2.val=3 ∨ a.2.2.2.val=4 by omega) with h|h|h|h <;>
      simp [tag,h,dimensionTag] <;> omega
  have h₁ := limit s hs
  have h₂ := limit t ht
  have he := congrArg Fin.val eq
  change (if s.1 then 6 else 0)+min 5 (if tag s<2 then tag s else tag s-1)=
    (if t.1 then 6 else 0)+min 5 (if tag t<2 then tag t else tag t-1) at he
  apply Fin.ext
  change (if s.1 then 26 else 0)+tag s=(if t.1 then 26 else 0)+tag t
  cases ds : s.1 <;> cases dt : t.1 <;> by_cases a : tag s<2 <;> by_cases b : tag t<2 <;>
    simp only [ds,dt,a,b,Bool.false_eq_true,ite_true,ite_false] at he ⊢ <;> omega

private theorem visit_cap_with {n k m : Nat} {lo W : Int} (P : Int → Int) (hn : 0 < n)
    (hp : ∀ z, P (z+n)=P z+W) (xs : List Int) (nd : xs.Nodup)
    (hw : ∀ v ∈ xs, lo ≤ v ∧ v < lo+n) (accept : Shape k → Bool) (take : Edge → Bool)
    (label : Shape k → Fin m)
    (inverse : ∀ v w s t, eligible s → eligible t → accept s → accept t →
      canon n (lifted v s)=canon n (lifted w t) → label s=label t → slotCode s=slotCode t) :
    (visits k P xs).countP (fun x => accept x.2 && take (canon n (lifted x.1 x.2))) ≤
      m*(positiveEdges n k P).countP take := by
  let key := fun x : Int × Shape k => canon n (lifted x.1 x.2)
  let l := (visits k P xs).filter (fun x => accept x.2 && take (key x))
  have mem {x : Int × Shape k} (hx : x ∈ l) : x.1 ∈ xs ∧ eligible x.2 ∧
      0 ≤ (lifted x.1 x.2).weight P k ∧ accept x.2 ∧ take (key x) := by
    obtain ⟨hu,ht⟩ := List.mem_filter.mp hx
    obtain ⟨hg,hh⟩ := List.mem_filter.mp hu
    simp only [Bool.and_eq_true,hit,decide_eq_true_eq] at hh ht
    exact ⟨((mem_grid _ _ _ _).mp hg).1,hh.1,hh.2,ht⟩
  have bound := code_bound l ((positiveEdges n k P).filter take) (fun x => (key x,label x.2))
    (((grid_nodup _ _ nd (shapes_nd _)).filter _).filter _) (by
      intro x hx
      obtain ⟨_,hg,hh,_,ht⟩ := mem hx
      apply List.mem_filter.mpr ⟨?_,ht⟩
      apply List.mem_filter.mpr ⟨edge_present hn _ (lift_valid _ _ hg),?_⟩
      simp [canon_weight P hp,hh])
    (by
      intro x hx y hy he
      obtain ⟨xw,xe,_,xa,_⟩ := mem hx; obtain ⟨yw,ye,_,ya,_⟩ := mem hy
      have h := congrArg Prod.fst he
      have raw := inverse _ _ _ _ xe ye xa ya h (congrArg Prod.snd he)
      have eq := congr_slot (hw _ xw) (hw _ yw) xe ye h raw
      exact Prod.ext eq.1 eq.2)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  simpa [l,key,Nat.mul_comm m] using bound

private theorem visit_cap {n k : Nat} {lo W : Int} (P : Int → Int) (hn : 0 < n)
    (hp : ∀ z, P (z+n)=P z+W) (xs : List Int) (nd : xs.Nodup)
    (hw : ∀ v ∈ xs, lo ≤ v ∧ v < lo+n) (take : Edge → Bool) :
    (visits k P xs).countP (fun x => take (canon n (lifted x.1 x.2))) ≤
      34*(positiveEdges n k P).countP take := by
  have hh := visit_cap_with P hn hp xs nd hw (fun _ => true) take (fun s => edgeColor (slotCode s)) (by
    intro v w s t hs ht _ _ he hc
    obtain ⟨e,hee,_⟩ := original_valid s hs
    obtain ⟨f,hff,_⟩ := original_valid t ht
    have vel {u : Shape k} (hu : eligible u) :
        2≤u.2.2.1.val ∧ u.2.2.1.val<k ∧ 0<u.2.1.val ∧ u.2.1.val<k ∧ u.2.2.1.val+u.2.1.val≠k := by
      simp [eligible] at hu; omega
    apply compressed_label_inverse s.2.2.2.isLt t.2.2.2.isLt (vel hs) (vel ht) hee hff rfl rfl _ _ hc
    all_goals
      dsimp only [lifted,baseEdge] at he; rw [hee,hff] at he
      cases ds : s.1 <;> cases dt : t.1 <;> simp [ds,dt,move,canon,mirror] at he ⊢ <;> omega)
  simpa using hh

private theorem clockwise_cap {n k : Nat} {lo W : Int} (P : Int → Int) (hn : 0<n)
    (hp : ∀ z, P (z+n)=P z+W) (xs : List Int) (nd : xs.Nodup)
    (hw : ∀ v ∈ xs, lo ≤ v ∧ v < lo+n) :
    (xs.map (fun v => orientedHits k P v false)).sum ≤ 21*(positiveEdges n k P).length := by
  have cap := visit_cap_with (k:=k) P hn hp xs nd hw (fun s => !s.1) (fun _ => true)
    (fun s => clockwiseColor s.2.2.1.val s.2.1.val k s.2.2.2.val) (by
      intro v w s t hs ht ls lt he hc
      have ds : s.1=false := by simpa using ls
      have dt : t.1=false := by simpa using lt
      obtain ⟨e,hee,_⟩ := original_valid s hs
      obtain ⟨f,hff,_⟩ := original_valid t ht
      have vel {u : Shape k} (hu : eligible u) :
          2≤u.2.2.1.val ∧ u.2.2.1.val<k ∧ 0<u.2.1.val ∧ u.2.1.val<k ∧ u.2.2.1.val+u.2.1.val≠k := by
        simp [eligible] at hu; omega
      have dim : e.first=f.first ∧ e.gap=f.gap := by
        simpa [lifted,baseEdge,hee,hff,ds,dt,move,canon,Edge.mk.injEq] using
          (And.intro (congrArg Edge.first he) (congrArg Edge.gap he))
      obtain ⟨h₁,h₂,h₃⟩ := clockwise_color_inverse s.2.2.2.isLt t.2.2.2.isLt
        (vel hs) (vel ht) hee hff dim.1 dim.2 hc
      apply Fin.ext
      simp [slotCode,ds,dt,h₁,h₂,h₃])
  simpa [visits,List.countP_filter,shapes,mass_grid,orientedHits,List.map_const',
    List.sum_replicate_nat] using cap

private theorem short_population {n k : Nat} {W : Int} (P : Int → Int) (hn : 0<n)
    (hp : ∀ z, P (z+n)=P z+W) :
    markedIn (fun z => !shortGood k P z) 0 n*(k*(k-5)) ≤ 12*(positiveEdges n k P).length := by
  let xs := (List.range n).map (fun i : Nat => (i:Int))
  let ys := xs.filter (fun z => !shortGood k P z)
  have nd : xs.Nodup := by
    rw [List.Nodup,List.pairwise_map]; exact (List.nodup_range (n:=n)).imp (fun he h => he (by exact_mod_cast h))
  have hw (z) (h : z ∈ ys) : 0≤z ∧ z<0+n := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    have := List.mem_range.mp hi; omega
  have cap := visit_cap_with (k:=k) P hn hp ys (nd.filter _) hw shortSlot (fun _ => true) shortCode
    (fun _ _ _ _ _ _ hs ht _ eq => short_code_recovers hs ht eq)
  simp only [Bool.and_true,List.countP_true,visits,List.countP_filter,mass_grid] at cap
  have hh := sum_le ys (fun _ => k*(k-5)) (fun z => (shapes k).countP (shortHit P z)) (by
    intro z hz; have := (List.mem_filter.mp hz).2; simp [shortGood] at this; omega)
  have he : ys.length=markedIn (fun z => !shortGood k P z) 0 n := by
    simp [ys,xs,←List.countP_eq_length_filter,List.countP_map,markedIn,Function.comp_def]
  rw [List.map_const',List.sum_replicate_nat,he] at hh
  exact Nat.le_trans hh cap

private theorem visits_bad {k δ : Nat} (P : Int → Int) (xs : List Int)
    (hb : ∀ x ∈ xs, goodCut k δ P x=false) :
    xs.length*(k*(δ-4)) ≤ (visits k P xs).length := by
  rw [visits,←List.countP_eq_length_filter,mass_grid]
  have hh := sum_le xs (fun _ => k*(δ-4)) (fun v => (shapes k).countP (hit P v)) (by
    intro v hv; have := hb v hv; simp [goodCut] at this; omega)
  simpa [List.map_const',List.sum_replicate_nat] using hh

private theorem swap_grid_count (xs : List α) (ys : List β) (f : α × β → Bool) :
    (grid xs ys).countP f=(ys.map (fun y => xs.countP (fun x => f (x,y)))).sum := by
  induction xs with
  | nil =>
    simp [grid,List.map_const',List.sum_replicate_nat]
  | cons a xs ih =>
    rw [show grid (a::xs) ys=ys.map (fun y => (a,y))++grid xs ys by rfl,List.countP_append,ih,List.countP_map]
    rw [count_ind]
    simp only [List.countP_cons,Function.comp_def]
    rw [sum_add]; omega

private theorem union_bound (l : List α) (p f g : α → Bool) (h : ∀ x, p x → f x ∨ g x) :
    l.countP p ≤ l.countP f+l.countP g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x; cases h₁ : p x <;> cases h₂ : f x <;> cases h₃ : g x <;> simp_all <;> omega

-- The candidate cuts are well inside the lifted period. Equality modulo n
-- therefore fixes the anchor exactly, with no second solution at the seam.
private theorem interior_overlap {n k : Nat} {lo stride c d : Int} (xs anchors : List Int)
    (hc : -8*(k:Int)≤c ∧ c≤8*k) (hd : 0≤d ∧ d≤k) (nd : xs.Nodup)
    (wx : ∀ x ∈ xs, lo+10*k≤x ∧ x+10*k<lo+n) (wp : ∀ p ∈ anchors, lo≤p ∧ p<lo+n)
    (col : ∀ x ∈ xs, ∀ y ∈ xs, x%stride=y%stride)
    (unique : ∀ p ∈ anchors, ∀ q ∈ anchors, p%stride=q%stride → p=q) :
    xs.countP (fun x => anchors.any (fun p => decide ((x+c)%n=(p+d)%n))) ≤ 1 := by
  let test := fun x : Int => anchors.any (fun p => decide ((x+c)%n=(p+d)%n))
  have wit x (hx : x ∈ xs) (he : test x) : x+c-d ∈ anchors := by
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp he
    have hh := congrArg (fun z => (z-d)%n) (of_decide_eq_true h)
    simp only [Int.emod_sub_emod,Int.add_sub_cancel] at hh
    have win := wx x hx
    have eq := same_in_span (by omega : lo≤x+c-d ∧ x+c-d<lo+n) (wp p hp) hh
    rwa [eq]
  have one (l : List Int) (hn : l.Nodup) (sub : l⊆xs) : l.countP test ≤ 1 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have nd := List.nodup_cons.mp hn
      have hsub (y) (h : y ∈ l) := sub (show y ∈ x::l by simp [h])
      have ht := ih nd.2 (fun _ h => hsub _ h)
      cases h : test x
      · simpa [h] using ht
      · have xi := sub (show x ∈ x::l by simp)
        have hz : l.countP test=0 := List.countP_eq_zero.mpr (by
          intro y hy he
          have yi := hsub _ hy
          have hm := congrArg (fun z => (z+(c-d))%stride) (col _ xi _ yi)
          simp only [Int.emod_add_emod,show x+(c-d)=x+c-d by omega,show y+(c-d)=y+c-d by omega] at hm
          have hpq := unique _ (wit x xi h) _ (wit y yi he) hm
          exact nd.1 ((show y=x by omega) ▸ hy))
        simp [h,hz]
  exact one xs nd (fun _ h => h)

private theorem reserved_column_bound {n k : Nat} {stride lo : Int} (P : Int → Int)
    (xs anchors : List Int) (nd : xs.Nodup)
    (wx : ∀ x ∈ xs, lo+10*k ≤ x ∧ x+10*k < lo+n) (wp : ∀ p ∈ anchors, lo ≤ p ∧ p < lo+n)
    (col : ∀ x ∈ xs, ∀ y ∈ xs, x%stride=y%stride)
    (unique : ∀ p ∈ anchors, ∀ q ∈ anchors, p%stride=q%stride → p=q) :
    (visits k P xs).countP (fun x => reserved n k anchors (canon n (lifted x.1 x.2))) ≤ 60*k*k := by
  rw [visits,List.countP_filter,swap_grid_count]
  have bnd (s : Shape k) :
      xs.countP (fun x => reserved n k anchors (canon n (lifted x s)) && hit P x s) ≤ 2 := by
    by_cases active : eligible s
    case neg => simp [hit,active]
    let e := baseEdge s
    let test := fun (d x : Int) => anchors.any (fun p => decide ((x+e.start)%n=(p+d)%n))
    obtain ⟨edge,hget,hvalid⟩ := original_valid s active
    have hstart := slot_start_span s.2.2.2.isLt s.2.2.1.isLt s.2.1.isLt hget
    have hv : 0<edge.gap ∧ edge.gap<k := hvalid.2.2
    have bounds : -8*(k:Int)≤e.start ∧ e.start≤8*k ∧ 0≤(k:Int)-e.gap ∧ (k:Int)-e.gap≤k := by
      dsimp [e,baseEdge]; rw [hget]; cases s.1 <;> simp [mirror] <;> omega
    have h₁ : xs.countP (test 0) ≤ 1 := interior_overlap xs anchors ⟨bounds.1,bounds.2.1⟩ (by omega) nd wx wp col unique
    have h₂ : xs.countP (test (k-e.gap)) ≤ 1 := interior_overlap xs anchors ⟨bounds.1,bounds.2.1⟩ bounds.2.2 nd wx wp col unique
    have hh := union_bound xs _ (test 0) (test (k-e.gap)) (fun x (hx : reserved n k anchors (canon n (lifted x s)) && hit P x s) => by
      have hu : reserved n k anchors (canon n (lifted x s)) := by
        simp only [Bool.and_eq_true] at hx; exact hx.1
      obtain ⟨p,hp,he⟩ := List.any_eq_true.mp hu
      have := of_decide_eq_true he
      dsimp [canon,lifted,move] at this
      rcases this with he|he
      · left; exact List.any_eq_true.mpr ⟨p,hp,by simp [test,e,Int.add_comm] at *; exact he⟩
      · right; exact List.any_eq_true.mpr ⟨p,hp,by dsimp [test,e]; apply decide_eq_true; simpa [Int.add_comm] using he⟩)
    omega
  have hh := sum_le (shapes k) _ (fun _ => 2) (fun s _ => bnd s)
  simpa [List.map_const',List.sum_replicate_nat,shapes,grid_length,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hh

private theorem complement_split (l : List α) (f : α → Bool) :
    l.countP f+l.countP (fun a => !f a)=l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp [h] <;> omega

private theorem visits_append (k : Nat) (P : Int → Int) (xs ys : List Int) :
    visits k P (xs++ys)=visits k P xs++visits k P ys := by
  simp [visits,grid,List.flatMap_append,List.filter_append]

private theorem pooled_reserve {n k : Nat} {stride lo : Int} (P : Int → Int)
    (rows : List (List Int)) (anchors : List Int)
    (wp : ∀ p ∈ anchors, lo ≤ p ∧ p < lo+n)
    (unique : ∀ p ∈ anchors, ∀ q ∈ anchors, p%stride=q%stride → p=q)
    (row : ∀ xs ∈ rows, xs.Nodup ∧ (∀ x ∈ xs, lo+10*k ≤ x ∧ x+10*k < lo+n) ∧
      ∀ x ∈ xs, ∀ y ∈ xs, x%stride=y%stride) :
    (visits k P rows.flatten).countP (fun x => reserved n k anchors (canon n (lifted x.1 x.2))) ≤
      rows.length*(60*k*k) := by
  induction rows with
  | nil => simp [visits,grid]
  | cons xs rows ih =>
    have ht := ih (fun ys hy => row ys (by simp [hy]))
    have hh := row xs (by simp)
    have h := reserved_column_bound (k:=k) P xs anchors hh.1 hh.2.1 wp hh.2.2 unique
    rw [List.flatten_cons,visits_append,List.countP_append,List.length_cons,Nat.succ_mul]; omega

private theorem cover_accounting {n k δ c : Nat} {stride lo W : Int} (P : Int → Int) (hn : 0 < n)
    (period : ∀ z, P (z+n)=P z+W) (rows : List (List Int)) (anchors : List Int)
    (hw : ∀ p ∈ anchors, lo ≤ p ∧ p < lo+n) (hnd : anchors.Nodup)
    (huniq : ∀ p ∈ anchors, ∀ q ∈ anchors, p%stride=q%stride → p=q)
    (hblk : ∀ p ∈ anchors, P p ≤ P (p+2*k))
    (rows_ok : ∀ xs ∈ rows, xs.Nodup ∧ (∀ x ∈ xs, lo+10*k ≤ x ∧ x+10*k < lo+n) ∧
      ∀ x ∈ xs, ∀ y ∈ xs, x%stride=y%stride)
    (hflat : rows.flatten.Nodup) (hlen : rows.flatten.length=rows.length*c)
    (hbad : ∀ x ∈ rows.flatten, goodCut k δ P x=false)
    (htotal : rows.length+anchors.length=2*k) (hnum : 77*k ≤ c*(δ-4)) :
    k*(k-1)*(k-1) ≤ (positiveEdges n k P).length := by
  let M := positiveEdges n k P
  let keep := reserved n k anchors
  let A := M.countP keep
  let B := M.countP (fun e => !keep e)
  have hu := visit_cap (k:=k) (lo:=lo) P hn period rows.flatten hflat (by
    intro x hx; obtain ⟨xs,hs,hx'⟩ := List.mem_flatten.mp hx; have := (rows_ok xs hs).2.1 x hx'; omega) (fun e => !keep e)
  have hr := pooled_reserve (k:=k) P rows anchors hw huniq rows_ok
  have hc := complement_split (visits k P rows.flatten) (fun x => keep (canon n (lifted x.1 x.2)))
  have hg := visits_bad P rows.flatten hbad
  rw [hlen] at hg
  have hp := blocked_charges P anchors hn period hnd hw hblk
  have hA : anchors.length*(k-1)*(k-1) ≤ 2*A := by
    dsimp [A,M,keep,positiveEdges]; rw [List.countP_eq_length_filter,List.filter_filter]
    simpa only [Bool.and_comm] using hp
  change _ ≤ 34*B at hu
  have hmass : rows.length*c*(k*(δ-4)) ≤ rows.length*(60*k*k)+34*B := by
    dsimp only [keep] at hc hu; omega
  have hsmall : (k-1)*(k-1) ≤ k*k := Nat.mul_le_mul (by omega) (by omega)
  have h₁ := Nat.mul_le_mul_left (rows.length*k) hnum
  have h₂ := Nat.mul_le_mul_left rows.length hsmall
  have h₃ : rows.length*(k-1)*(k-1) ≤ 2*B := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 17 by decide)
    grind only
  have he : A+B=M.length := complement_split M keep
  have ht := congrArg (fun z => z*(k-1)*(k-1)) htotal
  grind only

private theorem poor_count {n k δ : Nat} {W : Int} (P : Int → Int) (hn : 0 < n)
    (period : ∀ z, P (z+n)=P z+W) :
    markedIn (fun x => !goodCut k δ P x) 0 n * (k*(δ-4)) ≤ 34*(positiveEdges n k P).length := by
  let xs := (List.range n).map (fun i : Nat => (i:Int))
  let ys := xs.filter (fun x => !goodCut k δ P x)
  have nd : xs.Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_range (n:=n)).imp (fun he h => he (by exact_mod_cast h))
  have hw {x} (h : x ∈ ys) : 0 ≤ x ∧ x < 0+n := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    have := List.mem_range.mp hi; omega
  have h := visit_cap (k:=k) P hn period ys (nd.filter _) (fun _ hx => hw hx) (fun _ => true)
  have h' := visits_bad P ys (fun _ hx => by simpa using (List.mem_filter.mp hx).2)
  have he : ys.length=markedIn (fun x => !goodCut k δ P x) 0 n := by
    simp [ys,xs,←List.countP_eq_length_filter,List.countP_map,markedIn,Function.comp_def]
  rw [he] at h'; exact Nat.le_trans h' (by simpa using h)

private theorem charge_selected {n k c L δ : Nat} {base W : Int} (P : Int → Int)
    (hk : 0 < k) (hn : 0 < n) (hp : ∀ x, P (x+n)=P x+W)
    (span : 2*(k:Int)*L ≤ n) (xs ys : List Nat)
    (xlen : xs.length=c) (ylen : ys.length=c) (xnd : xs.Nodup) (ynd : ys.Nodup)
    (xspan : ∀ t ∈ xs, t<L) (yspan : ∀ t ∈ ys, t<L)
    (margin : ∀ t, t ∈ xs ∨ t ∈ ys → 6≤t ∧ t+6≤L)
    (ordered : ∀ u ∈ xs, ∀ t ∈ ys, u<t)
    (hnum : 77*k ≤ c*(δ-4))
    (link : ∀ r : Fin (2*k), ∀ u ∈ xs, ∀ t ∈ ys,
      let cut := fun i : Nat => base+r.val+2*(k:Int)*i
      goodCut k δ P (cut u) → goodCut k δ P (cut t) → P (cut u)<P (cut t)) :
    k*(k-1)*(k-1) ≤ (positiveEdges n k P).length := by
  classical
  let stride := 2*(k:Int)
  let cut := fun (r : Fin (2*k)) (t : Nat) => base+r.val+stride*t
  let rs := List.finRange (2*k)
  let good := goodCut k δ P
  let blocked := fun r => decide (∃ t : Nat, t < L ∧ P (cut r t) ≤ P (cut r (t+1)))
  let which := fun r => if h : ∃ t : Nat, t < L ∧ P (cut r t) ≤ P (cut r (t+1))
    then Classical.choose h else 0
  let anchor := fun r => cut r (which r)
  let side := fun r => if ∀ t ∈ xs, good (cut r t)=false then xs else ys
  let row := fun r => (side r).map (cut r)
  have side_len r : (side r).length=c := by dsimp [side]; split <;> assumption
  have side_nd r : (side r).Nodup := by dsimp [side]; split <;> assumption
  have side_span r t (h : t ∈ side r) : t<L := by
    dsimp [side] at h; split at h
    · exact xspan t h
    · exact yspan t h
  let anchors := (rs.filter blocked).map anchor
  let rows := (rs.filter (fun r => !blocked r)).map row
  have rr (r : Fin (2*k)) : 0 ≤ (r.val:Int) ∧ (r.val:Int) < stride := by dsimp [stride]; omega
  have modr (r : Fin (2*k)) (t : Nat) : (cut r t-base)%stride=r.val := by
    rw [show cut r t-base=(r.val:Int)+stride*t by dsimp [cut]; omega]
    simpa only [Int.add_mul_emod_self_left] using Int.emod_eq_of_lt (rr r).1 (rr r).2
  have eqr {r s : Fin (2*k)} {t u : Nat} (h : (cut r t)%stride=(cut s u)%stride) : r=s := by
    have hh := congrArg (fun z => (z-base)%stride) h
    rw [Int.emod_sub_emod,Int.emod_sub_emod,modr,modr] at hh
    apply Fin.ext; omega
  have col (r : Fin (2*k)) (t u : Nat) : (cut r t)%stride=(cut r u)%stride := by simp [cut]
  have win (r : Fin (2*k)) (t : Nat) (ht : t<L) : base ≤ cut r t ∧ cut r t < base+n := by
    have h₁ := Int.mul_le_mul_of_nonneg_left (show (t:Int)+1 ≤ L by omega) (show 0 ≤ stride by dsimp [stride]; omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ stride by dsimp [stride]; omega) (show 0 ≤ (t:Int) by omega)
    have h₃ := rr r
    dsimp [cut,stride] at *; grind only
  have atBlock (r) (h : blocked r) : which r < L ∧ P (anchor r) ≤ P (anchor r+2*k) := by
    have he := of_decide_eq_true h
    have hh := Classical.choose_spec he
    simp only [which,dite_eq_left he,anchor]
    change Classical.choose he < L ∧ P (cut r (Classical.choose he)) ≤ P (cut r (Classical.choose he)+2*k)
    rw [show cut r (Classical.choose he)+2*k=cut r (Classical.choose he+1) by dsimp [cut,stride]; simp [Int.mul_add,Int.add_assoc]]
    exact hh
  have aw {x} (h : x ∈ anchors) : ∃ r, blocked r ∧ x=anchor r := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h; exact ⟨r,(List.mem_filter.mp hr).2,rfl⟩
  have aspan (x) (h : x ∈ anchors) : base ≤ x ∧ x < base+n := by
    obtain ⟨r,hr,rfl⟩ := aw h; exact win _ _ (atBlock _ hr).1
  have au (x) (hx : x ∈ anchors) (y) (hy : y ∈ anchors) (h : x%stride=y%stride) : x=y := by
    obtain ⟨r,_,rfl⟩ := aw hx; obtain ⟨s,_,rfl⟩ := aw hy
    exact congrArg anchor (eqr h)
  have andup : anchors.Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact ((List.nodup_finRange _).filter blocked).imp (fun hrs he => hrs (eqr (congrArg (fun z => z%stride) he)))
  have ar (r) (x) (hx : x ∈ row r) : ∃ t ∈ side r, x=cut r t := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx; exact ⟨t,ht,rfl⟩
  have rownd (r) : (row r).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (side_nd r).imp
    intro t u htu h
    change base+r.val+stride*(t:Int)=base+r.val+stride*(u:Int) at h
    have hh := Int.add_left_cancel h
    have := (Int.mul_eq_mul_left_iff (show stride ≠ 0 by dsimp [stride]; omega)).mp hh
    omega
  have rwit {xs} (h : xs ∈ rows) : ∃ r, blocked r=false ∧ xs=row r := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact ⟨r,by simpa using (List.mem_filter.mp hr).2,rfl⟩
  have poolnd : rows.flatten.Nodup := by
    rw [List.Nodup,List.pairwise_flatten]
    constructor
    · intro xs hx; obtain ⟨r,_,rfl⟩ := rwit hx; exact rownd r
    · rw [List.pairwise_map]
      apply ((List.nodup_finRange _).filter (fun r => !blocked r)).imp
      intro r s hrs x hx y hy h
      obtain ⟨t,_,rfl⟩ := ar r x hx; obtain ⟨u,_,rfl⟩ := ar s y hy
      exact hrs (eqr (congrArg (fun z => z%stride) h))
  apply cover_accounting P hn hp rows anchors aspan andup au _ _ poolnd _ _ _ hnum
  · intro p hp; obtain ⟨r,hr,rfl⟩ := aw hp; exact (atBlock _ hr).2
  · intro xs hx; obtain ⟨r,_,rfl⟩ := rwit hx
    refine ⟨rownd _,?_,?_⟩
    · intro x hx; obtain ⟨t,ht,rfl⟩ := ar r x hx
      have hside : t ∈ xs ∨ t ∈ ys := by dsimp [side] at ht; split at ht <;> simp [ht]
      have hm := margin t hside
      have h₁ := Int.mul_le_mul_of_nonneg_left (show (6:Int)≤t by omega) (show 0≤stride by dsimp [stride]; omega)
      have h₂ := Int.mul_le_mul_of_nonneg_left (show (t:Int)+6≤L by omega) (show 0≤stride by dsimp [stride]; omega)
      have := rr r; dsimp [cut,stride] at *; grind only
    · intro x hx y hy
      obtain ⟨t,_,rfl⟩ := ar r x hx; obtain ⟨u,_,rfl⟩ := ar r y hy
      apply col
  · simp [rows,row,side_len,List.length_flatten,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]
  · intro x hx
    obtain ⟨xs,hxs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨r,hr,rfl⟩ := rwit hxs
    obtain ⟨t,ht,rfl⟩ := ar r x hx
    have hn : ¬ ∃ t : Nat, t<L ∧ P (cut r t) ≤ P (cut r (t+1)) := by simpa [blocked] using hr
    dsimp only [side] at ht
    split at ht
    · rename_i h; exact h t ht
    · rename_i h
      have hex : ∃ u ∈ xs, good (cut r u) := by
        apply Classical.byContradiction; intro hno
        apply h; intro u hu
        cases he : good (cut r u)
        · rfl
        · exact False.elim (hno ⟨u,hu,he⟩)
      obtain ⟨u,hu,hgu⟩ := hex
      cases he : good (cut r t)
      · exact he
      · have hh := link r u hu t ht hgu he
        have hdown := cover_descent P (cut r) u t (ordered u hu t ht) (by
          intro i _ hit
          have := yspan t ht
          exact Int.lt_of_not_ge (fun hh => hn ⟨i,by omega,hh⟩))
        change P (cut r u)<P (cut r t) at hh
        omega
  · simp only [rows,anchors,List.length_map,← List.countP_eq_length_filter]
    have hh := complement_split rs blocked
    rw [show rs.length=2*k from List.length_finRange] at hh; omega

private theorem step_population {n k : Nat} {W : Int} (P : Int → Int)
    (_hk : 2 ≤ k) (hn : 0 < n) (hp : ∀ z, P (z+n)=P z+W)
    (hno : ¬ k*(k-1)*(k-1) ≤ (positiveEdges n k P).length) :
    markedIn (fun z => !(decide (P (z+2*k)<P z))) 0 n < 2*k := by
  let xs := (List.range n).map (fun i : Nat => (i:Int))
  let bad := fun z : Int => !(decide (P (z+2*k)<P z))
  let ys := xs.filter bad
  have nd : xs.Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_range (n:=n)).imp (fun he h => he (by exact_mod_cast h))
  have hw (x) (h : x ∈ ys) : 0 ≤ x ∧ x < 0+n := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    have := List.mem_range.mp hi; omega
  have hh := blocked_charges P ys hn hp (nd.filter _) hw (by
    intro z hz; have := (List.mem_filter.mp hz).2; simpa [bad] using this)
  have sub : ((cyclicEdges n k).filter (fun e => decide (0 ≤ e.weight P k) && reserved n k ys e)).length ≤
      (positiveEdges n k P).length := by
    simpa only [positiveEdges,List.filter_filter,Bool.and_comm] using (List.length_filter_le (reserved n k ys) (positiveEdges n k P))
  have he : ys.length=markedIn bad 0 n := by
    simp [ys,xs,←List.countP_eq_length_filter,List.countP_map,markedIn,Function.comp_def]
  change markedIn bad 0 n < _
  rw [←he]
  apply Nat.lt_of_not_ge; intro h
  have := Nat.mul_le_mul_right (k-1) (Nat.mul_le_mul_right (k-1) h)
  grind only

private theorem layer_sum (f : Int → Bool) (start : Int) (stride count : Nat) :
    ((List.range count).map (fun i => markedIn f (start+(i*stride:Nat)) stride)).sum =
      markedIn f start (count*stride) := by
  induction count with
  | zero => simp [markedIn]
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Nat.succ_mul i,marked_append]
    simp

-- Every cut belongs to at most 'layers' intervals examined by the sliding test.
private theorem sliding_mass {n : Nat} (f : Int → Bool) (stride count layers : Nat)
    (fits : (count+layers-1)*stride ≤ n) :
    ((List.range count).map (fun i => markedIn f (i*stride:Nat) (layers*stride))).sum ≤
      layers*markedIn f 0 n := by
  induction layers with
  | zero => simp [markedIn,List.map_const',List.sum_replicate_nat]
  | succ j ih =>
    have hle := Nat.mul_le_mul_right stride (show count+j-1≤count+(j+1)-1 by omega)
    have prev := ih (by omega)
    have sub := marked_mono f (s:=0) (t:=(j*stride:Nat)) (u:=count*stride) (v:=n)
      (by omega) (by
        rw [show count+(j+1)-1=count+j by omega,Nat.add_mul] at fits
        exact_mod_cast (by omega : j*stride+count*stride ≤ 0+n))
    rw [Nat.succ_mul j stride]
    simp only [marked_append]
    rw [sum_add]
    have he := layer_sum f (j*stride:Nat) stride count
    rw [show (fun i : Nat => markedIn f ((i*stride:Nat)+(j*stride:Nat)) stride) =
      (fun i : Nat => markedIn f ((j*stride:Nat)+(i*stride:Nat)) stride) by funext i; rw [Int.add_comm],he]
    rw [Nat.succ_mul]; omega

private theorem scaled_sum (l : List α) (f : α → Nat) (d : Nat) :
    (l.map (fun x => d*f x)).sum=d*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.mul_add]

private theorem sliding_dirty {n : Nat} (f g : Int → Bool) (stride count layers budget : Nat)
    (fits : (count+layers-1)*stride≤n) :
    (List.range count).countP (fun i => decide (budget≤
      2*markedIn f (i*stride:Nat) (layers*stride)+30*markedIn g (i*stride:Nat) (layers*stride))) * budget
      ≤ layers*(2*markedIn f 0 n+30*markedIn g 0 n) := by
  let cost := fun i : Nat => 2*markedIn f (i*stride:Nat) (layers*stride)+30*markedIn g (i*stride:Nat) (layers*stride)
  let bad := fun i => decide (budget≤cost i)
  have below := sum_le (List.range count) (fun i => budget*(if bad i then 1 else 0)) cost (by
    intro i _; by_cases h : budget≤cost i <;> simp [bad,h])
  rw [scaled_sum,←count_ind] at below
  dsimp only [cost] at below
  rw [sum_add,scaled_sum,scaled_sum] at below
  have h₁ := Nat.mul_le_mul_left 2 (sliding_mass f stride count layers fits)
  have h₂ := Nat.mul_le_mul_left 30 (sliding_mass g stride count layers fits)
  change (List.range count).countP bad * budget ≤ _
  grind only

private def weightIn (f : Int → Nat) (z : Int) (len : Nat) :=
  ((List.range len).map (fun i : Nat => f (z+i))).sum

private theorem weight_append (f : Int → Nat) (z : Int) (a b : Nat) :
    weightIn f z (a+b)=weightIn f z a+weightIn f (z+a) b := by
  induction b with
  | zero => simp [weightIn]
  | succ b ih =>
    have last (s : Int) (m : Nat) : weightIn f s (m+1)=weightIn f s m+f (s+m) := by
      simp [weightIn,List.range_succ]
    rw [←Nat.add_assoc,last,ih,last]; simp [Int.add_assoc,Nat.add_assoc]

private theorem weight_mono (f : Int → Nat) {s t : Int} {u v : Nat}
    (hs : s≤t) (he : t+u≤s+v) : weightIn f t u ≤ weightIn f s v := by
  let a := (t-s).toNat
  have eq : s+(a:Int)=t := by dsimp [a]; omega
  have hv : v=a+u+(v-(a+u)) := by omega
  conv => rhs; rw [hv,weight_append,weight_append,eq]
  omega

private theorem weight_fin (f : Int → Nat) (z : Int) (k : Nat) :
    ((List.finRange k).map (fun t => f (z+t.val))).sum=weightIn f z k := by
  have vals : (List.finRange k).map Fin.val=List.range k := by apply List.ext_getElem <;> simp
  simp [weightIn,←vals,Function.comp_def]

private theorem quota_count (r : List α) (cost : α → Nat) (p : α → Bool) (q : Nat)
    (below : ∀ t ∈ r, p t → q ≤ cost t) : r.countP p*q ≤ (r.map cost).sum := by
  induction r with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (fun t h => below t (by simp [h]))
    cases h : p a
    · simp [h]; omega
    · have := below a (by simp) h
      simp [h,Nat.add_mul]; omega

private theorem paired_count {k q : Nat} (f : Int → Nat) (z : Int) :
    (List.finRange k).countP (fun t => decide (q < f (z+t.val)+f (z+k+t.val))) * q ≤
      weightIn f z (2*k) := by
  have h := quota_count (List.finRange k) (fun t => f (z+t.val)+f (z+k+t.val))
    (fun t => decide (q < f (z+t.val)+f (z+k+t.val))) q (by intro t _ ht; simp at ht; omega)
  rw [sum_add,weight_fin,weight_fin,←weight_append] at h
  simpa [Nat.two_mul] using h

private theorem weight_layer (f : Int → Nat) (start : Int) (stride count : Nat) :
    ((List.range count).map (fun i => weightIn f (start+(i*stride:Nat)) stride)).sum =
      weightIn f start (count*stride) := by
  induction count with
  | zero => simp [weightIn]
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Nat.succ_mul i,weight_append]; simp

private theorem weight_slide {n : Nat} (f : Int → Nat) (start stride count layers : Nat)
    (fits : start+(count+layers-1)*stride ≤ n) :
    ((List.range count).map (fun i => weightIn f ((i*stride:Nat)+(start:Int)) (layers*stride))).sum ≤
      layers*weightIn f 0 n := by
  induction layers with
  | zero => simp [weightIn,List.map_const',List.sum_replicate_nat]
  | succ j ih =>
    have hle := Nat.mul_le_mul_right stride (show count+j-1≤count+(j+1)-1 by omega)
    have prev := ih (by omega)
    rw [show count+(j+1)-1=count+j by omega,Nat.add_mul] at fits
    have sub := weight_mono f (s:=0) (t:=(start:Int)+(j*stride:Nat)) (u:=count*stride) (v:=n)
      (by omega) (by exact_mod_cast (by omega : start+j*stride+count*stride≤0+n))
    rw [Nat.succ_mul j stride]; simp only [weight_append]; rw [sum_add]
    rw [show (fun i : Nat => weightIn f ((i*stride:Nat)+(start:Int)+(j*stride:Nat)) stride) =
        (fun i : Nat => weightIn f ((start:Int)+(j*stride:Nat)+(i*stride:Nat)) stride) by
          funext i; congr 1; omega,weight_layer,Nat.succ_mul]; omega

private def localCost (f fw bw : Int → Nat) (weak : Int → Bool) (k : Nat) (z : Int) :=
  134*(weightIn fw (z+6*k) (6*k)+weightIn bw (z+36*k) (4*k))+
  38*(weightIn f z (2*k)+weightIn f (z+44*k) (2*k))+
  (12*(k*k))*markedIn weak z (46*k)

private theorem local_cost_sum {n k : Nat} (f fw bw : Int → Nat) (weak : Int → Bool) (count : Nat)
    (split : ∀ z, fw z+bw z=f z) (fits : (count+22)*(2*k)≤n) :
    ((List.range count).map (fun i => localCost f fw bw weak k (i*(2*k):Nat))).sum ≤
      344*weightIn f 0 n+134*weightIn fw 0 n+(12*(k*k))*(23*markedIn weak 0 n) := by
  have bound (g : Int → Nat) (x d : Nat) (hd : 0<d) (hxd : x+d≤23) :=
    weight_slide (n:=n) g (x*(2*k)) (2*k) count d (by
      rw [←Nat.add_mul]; apply Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) fits)
  have a := bound fw 3 3 (by decide) (by decide)
  have b := bound bw 18 2 (by decide) (by decide)
  have c := bound f 0 1 (by decide) (by decide)
  have d := bound f 22 1 (by decide) (by decide)
  have e := sliding_mass weak (2*k) count 23 (by simpa using fits)
  have both : weightIn fw 0 n + weightIn bw 0 n = weightIn f 0 n := by
    unfold weightIn; rw [←sum_add]; congr 1; apply List.map_congr_left
    intro i _; exact split _
  simp only [←Nat.mul_assoc, Nat.reduceMul,Nat.one_mul,Nat.zero_mul,Int.natCast_zero,Int.add_zero] at a b c d e
  dsimp only [localCost]; rw [sum_add,sum_add,scaled_sum,scaled_sum,scaled_sum,sum_add,sum_add]
  have hh := Nat.mul_le_mul_left (12*(k*k)) e
  simp only [Int.natCast_mul,Int.cast_ofNat_Int] at a b c d e hh ⊢
  simp only [←Int.mul_assoc] at *
  omega

private theorem two_corridors {n k c layers : Nat} (mark : Int → Bool) (_hk : 0<k)
    (hc : 0<c) (fits : layers*(2*k)≤n) (total : markedIn mark 0 n<2*k)
    (allSel : Nat → Nat)
    (spread : ∀ i j, i≤j → j<4*c+66 → allSel i+(j-i) ≤ allSel j)
    (span : ∀ i, i<4*c+66 → allSel i+23≤layers) :
    ∃ (lo hi : Nat) (sel : Nat → Nat), hi≤layers ∧
      (∀ i j, i<j → j<2*c → sel i<sel j) ∧
      (∀ i, i<2*c → lo≤sel i ∧ sel i+23≤hi) ∧
      (∀ i j, i<c → c≤j → j<2*c → sel i+23≤sel j) ∧
      (∀ i, i<2*c → ∃ t, t<4*c+66 ∧ sel i=allSel t) ∧
      (∀ (z : Int) (len : Nat), (lo*(2*k):Nat) ≤ z → z+(len:Nat) ≤ (hi*(2*k):Nat) → markedIn mark z len < k) := by
  let L := fun start => allSel start
  let H := fun start => allSel (start+2*c+21)+23
  let length := fun start => (H start-L start)*(2*k)
  let beginAt := fun start => L start*(2*k)
  let mass := fun start => markedIn mark (beginAt start:Nat) (length start)
  have order (s) (hs : s≤2*c+44) : L s ≤ H s := by
    have := spread s (s+2*c+21) (by omega) (by omega); dsimp [L,H]; omega
  have stop (s) (hs : s≤2*c+44) : beginAt s+length s=H s*(2*k) := by
    dsimp [beginAt,length]; rw [←Nat.add_mul,Nat.add_sub_of_le (order s hs)]
  let next := 2*c+44
  have sep : H 0≤L next := by
    have := spread (2*c+21) next (by dsimp [next]; omega) (by dsimp [next]; omega)
    simp only [H,L,next,Nat.zero_add] at *; omega
  have hi := span (next+2*c+21) (by dsimp [next]; omega)
  change H next≤layers at hi
  have b₁ := Nat.mul_le_mul_right (2*k) sep
  have b₂ := Nat.mul_le_mul_right (2*k) hi
  have s₁ := stop 0 (by omega)
  have s₂ := stop next (by dsimp [next]; omega)
  let gap := beginAt next-(beginAt 0+length 0)
  have hgap : beginAt 0+length 0+gap=beginAt next := by
    dsimp [gap]; change H 0*(2*k)≤beginAt next at b₁; omega
  have join := marked_append mark (beginAt 0:Nat) (length 0+gap) (length next)
  rw [marked_append mark (beginAt 0:Nat) (length 0) gap] at join
  have hend : (beginAt 0:Int)+(length 0+gap:Nat)=beginAt next := by exact_mod_cast (by omega : beginAt 0+(length 0+gap)=beginAt next)
  rw [hend] at join
  have sub := marked_mono mark (s:=0) (t:=(beginAt 0:Nat)) (u:=length 0+gap+length next) (v:=n) (by omega)
    (by exact_mod_cast (by omega : beginAt 0+(length 0+gap+length next)≤0+n))
  have someBand : ∃ s, s≤next ∧ mass s<k := by
    by_cases h : mass 0<k
    · exact ⟨0,by omega,h⟩
    · exact ⟨next,by omega,by dsimp [mass] at *; omega⟩
  obtain ⟨s,hs,hm⟩ := someBand
  let ix := fun i : Nat => if i<c then s+i else s+i+22
  have ib i (hi : i<2*c) : s ≤ ix i ∧ ix i ≤ s+2*c+21 := by dsimp [ix]; split <;> omega
  have bound : s+2*c+21<4*c+66 := by dsimp [next] at hs; omega
  refine ⟨L s,H s,fun i => allSel (ix i),span _ bound,?_,?_,?_,?_,?_⟩
  · intro i j hij hj
    have hi := ib i (by omega); have hj' := ib j hj
    have ij : ix i<ix j := by dsimp [ix]; split <;> split <;> omega
    have := spread (ix i) (ix j) (by omega) (by omega); dsimp only; omega
  · intro i hi
    have h := ib i hi
    have h₁ := spread s (ix i) h.1 (by omega)
    have h₂ := spread (ix i) (s+2*c+21) h.2 bound
    dsimp [L,H]; omega
  · intro i j hi hj hj'
    have h := ib j hj'
    have dij : ix i+23≤ix j := by simp [ix,hi,show ¬j<c by omega]; omega
    have := spread (ix i) (ix j) (by omega) (by omega); dsimp only; omega
  · intro i hi; exact ⟨ix i,by have := ib i hi; omega,rfl⟩
  · intro z len hz he
    have hh := stop s hs
    have := marked_mono mark (s:=(beginAt s:Nat)) (v:=length s) hz (by
      change z+len ≤ (beginAt s:Int)+(length s:Int); rw [←Int.natCast_add,hh]; exact he)
    dsimp [mass] at hm; omega

private theorem selected_blocks {n k c lo hi δ : Nat} {W : Int} (P : Int → Int)
    (hk : 0<k) (hn : hi*(2*k) ≤ n) (hW : 0≤W) (hp : ∀ z, P (z+n)=P z+W)
    (hc : 0<c) (hnum : 77*k ≤ c*(δ-4))
    (sel : Nat → Nat) (mono : ∀ i j, i<j → j<2*c → sel i<sel j)
    (inside : ∀ i, i<2*c → lo≤sel i ∧ sel i+23≤hi)
    (separate : ∀ i j, i<c → c≤j → j<2*c → sel i+23≤sel j)
    (corridor : ∀ (z : Int) (len : Nat), (lo*(2*k):Nat) ≤ z → z+(len:Nat) ≤ (hi*(2*k):Nat) →
      markedIn (fun z => !(decide (P (z+2*k)<P z))) z len < k)
    (localCuts : ∀ i, i<2*c →
      let z : Int := ((sel i)*(2*k):Nat)
      (∀ a b, z≤a → a<z+4*k → z+44*k≤b → b<z+46*k → goodCut k δ P a → goodCut k δ P b → 40*(k:Int)≤b-a → P b<P a) ∧
      (∀ t, (t=z ∨ t=z+44*k) → 2*markedIn (fun x => !goodCut k δ P x) t (2*k)<k)) :
    k*(k-1)*(k-1) ≤ (positiveEdges n k P).length := by
  let stride := 2*(k:Int)
  let B := sel c+1
  let N := n/(2*k)
  let base := stride*B
  let block := fun i : Nat => (sel i:Int)*(2*k)
  have hk' : 0 < stride := by dsimp [stride]; omega
  have hJ := inside c (by omega)
  have hN : hi ≤ N := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have hdiv := Nat.mod_add_div n (2*k)
  have hmod := Nat.mod_lt n (show 0<2*k by omega)
  let shift := stride*((N:Int)+1)-n
  have hsh : 0 ≤ shift ∧ shift ≤ stride := by
    have he : (n%(2*k):Nat)+(2*(k:Int))*(N:Int)=n := by exact_mod_cast hdiv
    dsimp [shift,stride]; grind only
  let ix := fun i : Fin c => (sel (c+i.val)-sel c)+21
  let iy := fun i : Fin c => N+1-B+sel i.val
  let xs := (List.finRange c).map ix
  let ys := (List.finRange c).map iy
  have right_id (i : Fin c) : B+ix i=sel (c+i.val)+22 := by
    have h : sel c ≤ sel (c+i.val) := by
      by_cases he : i.val=0
      · simp [he]
      · have := mono c (c+i.val) (by omega) (by omega); omega
    dsimp [B,ix]; omega
  have left_id (i : Fin c) : B+iy i=N+1+sel i.val := by dsimp [iy,B]; omega
  have inj (f : Fin c → Nat) (h : ∀ i j : Fin c, i<j → f i<f j) : ((List.finRange c).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (List.nodup_finRange _).imp
    intro i j hij he
    by_cases hl : i<j
    · have := h i j hl; omega
    · have := h j i (by apply Fin.lt_def.mpr; have : i.val≠j.val := fun e => hij (Fin.ext e); omega); omega
  have xi {t} (h : t ∈ xs) : ∃ i, t=ix i := by obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact ⟨i,rfl⟩
  have yi {t} (h : t ∈ ys) : ∃ i, t=iy i := by obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact ⟨i,rfl⟩
  have hloc (i) (hi : i<2*c) := localCuts i hi
  simp only [Int.natCast_mul,Int.cast_ofNat_Int] at hloc
  have hnpos := Nat.mul_pos (show 0<hi by omega) (show 0<2*k by omega)
  refine charge_selected (base:=base) (L:=N) P hk (by omega) hp
      (by dsimp [N]; exact_mod_cast Nat.mul_div_le n (2*k)) xs ys (by simp [xs]) (by simp [ys])
      (inj ix ?_) (inj iy ?_) ?_ ?_ ?_ ?_ hnum ?_
  · intro i j h; have := mono (c+i.val) (c+j.val) (by omega) (by omega)
    have := right_id i; have := right_id j; omega
  · intro i j h; have := mono i.val j.val h (by omega)
    have := left_id i; have := left_id j; omega
  · intro t ht; obtain ⟨i,rfl⟩ := xi ht; have := right_id i; have := inside (c+i.val) (by omega); omega
  · intro t ht; obtain ⟨i,rfl⟩ := yi ht; have := left_id i; have := mono i.val c i.isLt (by omega); dsimp [B] at *; omega
  · intro t ht
    have sep := separate 0 c hc (by omega) (by omega)
    rcases ht with hx|hy
    · obtain ⟨i,rfl⟩ := xi hx
      have h := right_id i
      have lim := inside (c+i.val) (by omega)
      dsimp [B] at *; dsimp [ix]; omega
    · obtain ⟨i,rfl⟩ := yi hy
      have h := left_id i
      have gap := separate i.val c i.isLt (by omega) (by omega)
      dsimp [B] at *; omega
  · intro u hu t ht; obtain ⟨i,rfl⟩ := xi hu; obtain ⟨j,rfl⟩ := yi ht
    have := right_id i; have := left_id j; have := inside (c+i.val) (by omega); omega
  · intro r u hu t ht
    dsimp only
    intro gu gt
    obtain ⟨i,rfl⟩ := xi hu; obtain ⟨j,rfl⟩ := yi ht
    let H := c+i.val
    let x := block j.val+44*k
    let y := block H
    let a := block j.val+shift+r.val
    let b := block H+44*k+r.val
    have rightEq := right_id i
    have hj := left_id j
    have hi' := congrArg (fun u : Nat => (u:Int)) rightEq
    have hj' := congrArg (fun u : Nat => (u:Int)) hj
    push_cast at hi' hj'
    have eb : base+r.val+2*(k:Int)*ix i=b := by dsimp [b,block,base,stride,H]; grind only
    have ea : base+r.val+2*(k:Int)*iy j=a+n := by dsimp [a,block,base,shift,stride]; grind only
    rw [eb] at gu ⊢
    rw [ea,good_period P hp] at gt
    rw [ea,hp]
    have li := hloc H (by dsimp [H]; omega)
    have lj := hloc j.val (by omega)
    change (∀ a b, block H ≤ a → a < block H+4*k → block H+44*k≤b → b < block H+46*k → _) ∧ _ at li
    change (∀ a b, block j.val ≤ a → a < block j.val+4*k → block j.val+44*k≤b → b < block j.val+46*k → _) ∧ _ at lj
    have rr : (r.val:Int)<2*k := by exact_mod_cast r.isLt
    let m := sel H-(sel j.val+22)
    have ord := separate j.val H j.isLt (by dsimp [H]; omega) (by dsimp [H]; omega)
    have hme : m+(sel j.val+22)=sel H := by dsimp [m]; omega
    have hme' := congrArg (fun u : Nat => (u:Int)) hme
    push_cast at hme'
    have eq : y=x+(m:Int)*(2*k) := by dsimp [x,y,block]; grind only
    have hy := inside H (by dsimp [H]; omega)
    have lim := Int.mul_le_mul_of_nonneg_right (show (sel H:Int)≤hi by omega) (show 0≤2*(k:Int) by omega)
    have low := inside j.val (by omega)
    have start := Int.mul_le_mul_of_nonneg_right (show (lo:Int)≤sel j.val by omega) (show 0≤2*(k:Int) by omega)
    have loss := corridor x (m*(2*k)) (by dsimp [x,block]; push_cast; omega) (by
      push_cast; dsimp [x,y,block] at eq; grind only)
    have lx := lj.2 x (Or.inr rfl)
    have ly := li.2 y (Or.inl rfl)
    have hh := bridge_blocks (x:=x) (y:=y) (a:=a) (b:=b) P (goodCut k δ P) hk eq (by
      intro q hq
      have rq : (q.val:Int)<2*k := by exact_mod_cast q.isLt
      apply lj.1 a (x+q.val) _ _ _ _ gt hq <;> dsimp [a,x,block,stride] at hsh ⊢ <;> omega) (by
      intro q hq
      have rq : (q.val:Int)<2*k := by exact_mod_cast q.isLt
      apply li.1 (y+q.val) b _ _ _ _ hq gu <;> dsimp [b,y,block] <;> omega) (by omega)
    omega

private theorem dirty_cap {sq k d weak total forward cost : Nat}
    (pos : 0<sq*k) (hm : total≤34*(sq*k)) (hf : forward≤21*(sq*k))
    (hw : 1000*weak≤12005*k) (low : d*(sq*k)≤cost)
    (upper : cost≤344*total+134*forward+(12*sq)*(23*weak)) : d<17824 := by
  have h := Nat.mul_le_mul_left (12*sq*23) hw
  apply Nat.lt_of_mul_lt_mul_right (a:=1000*(sq*k))
  grind only

private theorem seed_cap {sq k α q seed ends ε : Nat} (scale : sq≤37*q) (mass : α*q≤seed)
    (limit : ¬sq*k≤134*seed+38*ends+(12*sq)*ε) : 134*α+444*ε<37*k := by
  have h := Nat.mul_le_mul_left α scale
  apply Nat.lt_of_mul_lt_mul_left (a:=sq)
  grind only

private theorem end_cap {sq k q marks seed ends ε val : Nat} (scale : sq≤19*q)
    (mass : marks*q≤val) (sub : val≤ends) (limit : ¬sq*k≤134*seed+38*ends+(12*sq)*ε) :
    2*marks<k := by
  have h := Nat.mul_le_mul_left marks scale
  apply Nat.lt_of_mul_lt_mul_left (a:=sq)
  grind only

private theorem complement_quota (x y : Nat) : (!decide (x≤y))=decide (y<x) := by
  by_cases h : x≤y <;> simp_all

set_option maxRecDepth 16384 in
private theorem large_linear {n k : Nat} (hk : 14000 ≤ k)
    (hn : 46982*k ≤ n) : MMSHolds n k := by
  apply mms_of_periodic_edge_count (by omega) (by omega)
  intro P W hW hp
  change k*(k-1)*(k-1) ≤ (cyclicEdges n k).countP _
  rw [List.countP_eq_length_filter]
  change k*(k-1)*(k-1) ≤ (positiveEdges n k P).length
  apply Classical.byContradiction
  intro hno
  let δ := k/18
  let good := goodCut k δ P
  let bad := fun x => !good x
  have hk' : 0 < k := by omega
  have hδ : 4 ≤ δ := by dsimp [δ]; omega
  have hnum : 77*k ≤ 1395*(δ-4) := by dsimp [δ]; omega
  have hsmall : (k-1)*(k-1) ≤ k*k := Nat.mul_le_mul (by omega) (by omega)
  let stepOK := shortGood k P
  let weakBad := fun x => !stepOK x
  let weakTotal := markedIn weakBad 0 n
  have weakBound : 1000*weakTotal ≤ 12005*k := by
    have hh := short_population (k:=k) P (by omega : 0<n) hp
    change weakTotal*(k*(k-5)) ≤ 12*(positiveEdges n k P).length at hh
    have sm := Nat.mul_le_mul_left (12*k) hsmall
    have hs : 12000*k ≤ 12005*(k-5) := by omega
    have scale := Nat.mul_le_mul_left (k*k) hs
    apply Nat.le_of_mul_le_mul_right (c:=k*(k-5)) _ (Nat.mul_pos hk' (by omega))
    grind only
  let f := fun v : Int => (shapes k).countP (hit P v)
  let fw := fun v => orientedHits k P v false
  let bw := fun v => orientedHits k P v true
  let sq := k*k
  let cube := sq*k
  have posCube : 0<cube := Nat.mul_pos (Nat.mul_pos hk' hk') hk'
  have masses : weightIn f 0 n ≤ 34*cube ∧ weightIn fw 0 n ≤ 21*cube := by
    let xs := (List.range n).map (fun i : Nat => (i:Int))
    have nd : xs.Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact (List.nodup_range (n:=n)).imp (fun he h => he (by exact_mod_cast h))
    have cap := visit_cap (k:=k) (lo:=0) P (by omega : 0<n) hp xs nd (by
      intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; omega) (fun _ => true)
    simp only [List.countP_true,visits,←List.countP_eq_length_filter,mass_grid,xs,List.map_map,Function.comp_def] at cap
    have sm := Nat.mul_le_mul_left k hsmall
    have e : weightIn f 0 n ≤ 34*(positiveEdges n k P).length := by simpa [weightIn,f] using cap
    have ccap := clockwise_cap (k:=k) (lo:=0) P (by omega : 0<n) hp xs nd (by
      intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; omega)
    have ef : weightIn fw 0 n ≤ 21*(positiveEdges n k P).length := by simpa [fw,weightIn,xs,List.map_map,Function.comp_def] using ccap
    dsimp [cube,sq]; constructor <;> grind only
  let c := 1395
  let layers := 23491
  let count := layers-22
  let stride := 2*k
  let width := 46*k
  let dirty := fun i : Nat => decide (cube ≤ localCost f fw bw weakBad k (i*stride:Nat))
  let clean := (List.range count).filter (fun i => !dirty i)
  have fits : layers*(2*k)≤n := by dsimp [layers]; omega
  have sum := local_cost_sum f fw bw weakBad count (oriented_split k P) (by dsimp [count,layers]; omega : (count+22)*(2*k)≤n)
  have low := quota_count (List.range count) (fun i : Nat => localCost f fw bw weakBad k (i*stride:Nat)) dirty cube
    (by intro t _ ht; exact of_decide_eq_true ht)
  have dnum : (List.range count).countP dirty<17824 := by
    exact dirty_cap posCube masses.1 masses.2 weakBound low sum
  have enough : 4*c+66 ≤ clean.length := by
    have hh := complement_split (List.range count) dirty
    dsimp [clean,c]; rw [← List.countP_eq_length_filter]
    simp only [List.length_range] at hh; dsimp [layers,count] at *; omega
  let allSel := fun i : Nat => clean[i]?.getD 0
  have getSel (i : Nat) (h : i<4*c+66) : allSel i=clean[i]'(by omega) := by
    simp [allSel,List.getElem?_eq_getElem (show i<clean.length by omega)]
  have inSel i (h : i<4*c+66) : allSel i+23≤layers ∧ dirty (allSel i)=false := by
    have hu := List.mem_filter.mp (show allSel i ∈ clean by rw [getSel i h]; exact List.getElem_mem _)
    have := List.mem_range.mp hu.1; exact ⟨by dsimp [count] at *; omega,by simpa using hu.2⟩
  have ord (i j : Nat) (hij : i<j) (hj : j<4*c+66) : allSel i<allSel j := by
    rw [getSel i (by omega),getSel j hj]
    apply List.pairwise_iff_getElem.mp _ i j _ _ hij
    exact (List.pairwise_lt_range.filter _)
  have spread (i j : Nat) (hij : i≤j) (hj : j<4*c+66) : allSel i+(j-i)≤allSel j := by
    induction j with
    | zero =>
      have : i=0 := by omega
      simp [this]
    | succ j ih =>
      by_cases h : i≤j
      · have := ih h (by omega); have := ord j (j+1) (by omega) hj; omega
      · have : i=j+1 := by omega
        simp [this]
  have stepCount := step_population P (by omega : 2≤k) (by omega : 0<n) hp hno
  obtain ⟨lo,hi,sel,hhi,hord,hspan,hsep,horig,walk⟩ := two_corridors
    (fun z => !(decide (P (z+2*k)<P z))) hk' (by decide : 0<c) fits stepCount allSel spread (fun i h => (inSel i h).1)
  have hf (d) (hd : 4 ≤ d) (x) (hx : goodCut k d P x) : pairFailureCount (k:=k) P x ≤ k*d := by
    have h := failures_le_hits (k:=k) P x false
    have hh := of_decide_eq_true hx
    change (shapes k).countP (hit P x) ≤ k*(d-4) at hh
    have he := congrArg (fun t => k*t) (show d-4+4=d by omega)
    simp only [Bool.false_eq_true,ite_false] at h
    grind only
  have hr (d) (hd : 4 ≤ d) (x) (hx : goodCut k d P (-x)) : pairFailureCount (k:=k) (fun t => -P (-t)) x ≤ k*d := by
    have h := failures_le_hits (k:=k) P (-x) true
    have hh := of_decide_eq_true hx
    change (shapes k).countP (hit P (-x)) ≤ k*(d-4) at hh
    have he := congrArg (fun t => k*t) (show d-4+4=d by omega)
    simp only [ite_true,Int.neg_neg] at h
    change pairFailureCount (k:=k) (reflected P) x ≤ k*d
    grind only
  apply hno
  apply selected_blocks (δ:=δ) P hk' (Nat.le_trans (Nat.mul_le_mul_right _ hhi) fits) hW hp
      (by decide : 0<c) hnum sel hord hspan hsep walk
  intro i hi'
  let z : Int := (sel i*stride:Nat)
  let ε := markedIn weakBad z width
  let η := k/72
  let q := 2*(k*(η-4))
  let seeds := weightIn fw (z+6*k) (6*k)+weightIn bw (z+36*k) (4*k)
  let ends := weightIn f z (2*k)+weightIn f (z+44*k) (2*k)
  obtain ⟨t,ht,hs⟩ := horig i hi'
  have hclean : dirty (sel i)=false := hs ▸ (inSel t ht).2
  change decide (cube≤localCost f fw bw weakBad k z)=false at hclean
  have limit := of_decide_eq_false hclean
  change ¬cube≤134*seeds+38*ends+(12*sq)*ε at limit
  have qscale : sq ≤ 37*q := by
    have h := Nat.mul_le_mul_left k (show k≤74*(η-4) by dsimp [η]; omega)
    dsimp [q,sq]; grind only
  have escale : sq ≤ 19*(k*(δ-4)) := by
    have h := Nat.mul_le_mul_left k (show k≤19*(δ-4) by dsimp [δ]; omega)
    dsimp [sq]; grind only
  constructor
  · intro a b ha ham hb' hb ga gb gap
    change z≤a at ha; change a<z+4*k at ham
    change z+44*k≤b at hb'; change b<z+46*k at hb
    let F := fun t : Fin k => decide (fw (a+6*k+t.val)+fw (a+7*k+t.val)≤q)
    let B := fun t : Fin k => decide (bw (b-7*k-t.val)+bw (b-6*k-t.val)≤q)
    let α := (List.finRange k).countP (fun t => !F t)+(List.finRange k).countP (fun t => !B t)
    have fCount := paired_count (k:=k) (q:=q) fw (a+6*k)
    have rv := paired_count (k:=k) (q:=q) bw (b-8*k+1)
    have fEq : (List.finRange k).countP (fun t => !F t)*q ≤ weightIn fw (a+6*k) (2*k) := by
      simpa [F,complement_quota,show a+6*k+k=a+7*k by omega] using fCount
    have bEq : (List.finRange k).countP (fun t => !B t)*q ≤ weightIn bw (b-8*k+1) (2*k) := by
      have re := List.countP_reverse (l:=List.finRange k) (p:=fun t => !B t)
      rw [List.finRange_reverse,List.countP_map] at re
      rw [←re]
      have eq : (fun t : Fin k => !B t.rev) = (fun t : Fin k => decide (q < bw (b-8*k+1+t.val)+bw (b-8*k+1+k+t.val))) := by
        funext t
        have he : ((t.rev.val:Nat):Int)=(k:Int)-1-t.val := by rw [Fin.val_rev]; omega
        simp only [B,he]
        rw [show b-7*k-((k:Int)-1-t.val)=b-8*k+1+t.val by omega,
            show b-6*k-((k:Int)-1-t.val)=b-8*k+1+k+t.val by omega]
        exact complement_quota _ _
      change (List.finRange k).countP (fun t => !B t.rev)*q≤_
      rw [eq]; exact rv
    have hF := weight_mono fw (s:=z+6*k) (t:=a+6*k) (v:=6*k) (u:=2*k) (by omega) (by omega)
    have hB := weight_mono bw (s:=z+36*k) (t:=b-8*k+1) (v:=4*k) (u:=2*k) (by omega) (by omega)
    have raw : α*q≤seeds := by dsimp [α,seeds]; rw [Nat.add_mul]; omega
    have caps := seed_cap qscale raw limit
    apply transverse_disjoint_steps (lo:=z) (len:=width) (δ:=δ) (η:=η) (α:=α) (ε:=ε)
      P stepOK F B hk' (by dsimp [δ,η]; omega) (by dsimp [δ,η]; omega)
      (hf δ hδ a ga) (hr δ hδ (-b) (by simpa using gb)) _ _
      (fun t ht => short_steps P t false (by omega) ht)
      (fun t ht => by simpa [reflected] using short_steps P (-t) true (by omega) ht)
      (Nat.le_refl _) (Nat.le_refl _) ha (by dsimp [width]; omega) ⟨gap,by omega⟩
    · intro u hu
      have h := of_decide_eq_true hu
      change fw _+fw _≤q at h
      have l := failures_le_oriented (k:=k) P (a+6*k+u.val) false
      have r := failures_le_oriented (k:=k) P (a+7*k+u.val) false
      simp only [Bool.false_eq_true,ite_false] at l r
      have eq := congrArg (fun x => k*x) (show η-4+4=η by dsimp [η]; omega)
      dsimp only [q,fw,bw] at h; rw [Nat.mul_add] at eq; omega
    · intro u hu
      have h := of_decide_eq_true hu
      change bw _+bw _≤q at h
      have l := failures_le_oriented (k:=k) P (b-6*k-u.val) true
      have r := failures_le_oriented (k:=k) P (b-7*k-u.val) true
      simp only [ite_true,show -(b-6*k-u.val)= -b+6*k+u.val by omega,
        show -(b-7*k-u.val)= -b+7*k+u.val by omega] at l r
      have eq := congrArg (fun x => k*x) (show η-4+4=η by dsimp [η]; omega)
      change pairFailureCount (k:=k) (reflected P) _+pairFailureCount (k:=k) (reflected P) _≤_
      dsimp only [q,fw,bw] at h; rw [Nat.mul_add] at eq; omega
  · intro v hv
    change v=z ∨ v=z+44*k at hv
    have sub : weightIn f v (2*k)≤ends := by rcases hv with rfl|rfl <;> dsimp [ends] <;> omega
    have h := quota_count (List.range (2*k)) (fun t : Nat => f (v+t)) (fun t : Nat => !goodCut k δ P (v+t))
      (k*(δ-4)) (by intro t _ ht; simp only [goodCut,Bool.not_eq_true',decide_eq_false_iff_not] at ht; dsimp [f]; omega)
    change markedIn bad v (2*k)*(k*(δ-4))≤weightIn f v (2*k) at h
    exact end_cap escale h sub limit

end MMSConjecture.DoubleInterval

namespace MMSConjecture

/-- An explicit linear MMS threshold obtained from the cyclic double intervals. -/
theorem mms_linear_46982 : MMS_LinearBound 46982 := by
  intro k n hk hn
  by_cases hlarge : 14000 ≤ k
  · exact DoubleInterval.large_linear hlarge hn
  · apply mms_quadratic_33_over_10 hk
    have := Nat.mul_le_mul_right k (show 33*k ≤ 10*46982 by omega)
    omega

theorem mms_linear_63236 : MMS_LinearBound 63236 := by
  intro k n hk hn; exact mms_linear_46982 k n hk (by omega)

theorem mms_linear_96072 : MMS_LinearBound 96072 := by
  intro k n hk hn; exact mms_linear_63236 k n hk (by omega)

theorem mms_linear_326512 : MMS_LinearBound 326512 := by
  intro k n hk hn; exact mms_linear_63236 k n hk (by omega)

theorem mms_linear_3382932 : MMS_LinearBound 3382932 := by
  intro k n hk hn; exact mms_linear_326512 k n hk (by omega)

theorem mms_linear_691876098 : MMS_LinearBound 691876098 := by
  intro k n hk hn; exact mms_linear_3382932 k n hk (by omega)

/-- The single-budget Round 4 coefficient follows from the two-budget theorem. -/
theorem mms_linear_8869068000 : MMS_LinearBound 8869068000 := by
  intro k n hk hn
  exact mms_linear_691876098 k n hk (by omega)

/-- The Round 3 linear coefficient follows from the row-wise estimate. -/
theorem mms_linear_1457206520158080 : MMS_LinearBound 1457206520158080 := by
  intro k n hk hn
  exact mms_linear_8869068000 k n hk (by omega)

/-- The first Round 3 linear checkpoint follows from the tuned threshold. -/
theorem mms_linear_cyclic : MMS_LinearBound 419908824373842000000 := by
  intro k n hk hn
  exact mms_linear_1457206520158080 k n hk (by omega)

end MMSConjecture
