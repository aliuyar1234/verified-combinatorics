import MMSConjecture.PoolMixedLift

namespace MMSConjecture.PoolFlex
open PoolSignGeometry PoolProfile PoolMixed

def extent (n : Twin Nat) (a b : Nat) := a*n.wide+b*n.unit

def repeated (dims : Twin Nat) (a b : Nat) : List Label :=
  (List.range dims.wide).flatMap (fun j => List.replicate a (false,j)) ++
  (List.range dims.unit).flatMap (fun j => List.replicate b (true,j))

def plusLabels (d : Design) (second : Twin Nat) := repeated d.sizes.pos d.positiveWidth second.wide
def minusLabels (d : Design) (second : Twin Nat) := repeated d.sizes.neg d.negativeWidth second.unit

def strata (d : Design) (second : Twin Nat) (ks : List Kind) (i j : Nat) := ks.flatMap (fun c =>
  if extent c.shape.pos d.positiveWidth second.wide=i ∧ extent c.shape.neg d.negativeWidth second.unit=j
  then (choices d.sizes c.shape).map (event c.charge) else [])

private theorem allowed (dims : Twin Nat) (a b : Nat) (z : Label) (h : z∈repeated dims a b) :
    z∈labelKeys (positions dims) := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

private theorem repeated_total (rows : Assigned) (d : Twin Nat) (a b : Nat) (perm : (rows.map Prod.fst).Perm (repeated d a b)) :
    total (groupWeights rows d)=(rows.map Prod.snd).sum := by
  have h := selection rows d (positions d) ⟨List.Sublist.refl _,List.Sublist.refl _⟩
  have eq : isum rows (fun z => if (labelKeys (positions d)).contains z.1 then z.2 else 0)=isum rows Prod.snd := by
    apply isum_congr; intro z hz
    have mem := allowed d a b z.1 (perm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))
    simp [mem]
  rw [eq] at h
  have he := grouped_dims rows d
  have hw := congrArg Twin.wide he
  have hu := congrArg Twin.unit he
  change (groupWeights rows d).wide.length=d.wide at hw
  change (groupWeights rows d).unit.length=d.unit at hu
  simp only [positions,selectedTwin,←hw,←hu,range_selected] at h
  exact h.symm

private theorem score_append (e f : List (PoolEvent α β)) (u : List (α×Int)) (v : List (β×Int)) :
    poolEventScore (e++f) u v=poolEventScore e u v+poolEventScore f u v := by
  simp [poolEventScore]

private def rawScore (k : Kind) (d : Design) (u v : Assigned) :=
  poolEventScore ((choices d.sizes k.shape).map (event k.charge)) u v

private theorem diagonal_score (d : Design) (second : Twin Nat) (ks : List Kind) (u v : Assigned)
    (arity : ∀ k∈ks,extent k.shape.pos d.positiveWidth second.wide+extent k.shape.neg d.negativeWidth second.unit=8) :
    poolDiagonal 8 (fun i j => poolEventScore (strata d second ks i j) u v)=natMass ks (fun k => rawScore k d u v) := by
  induction ks with
  | nil => change poolDiagonal 8 (fun _ _ => 0)=0; rfl
  | cons k ks ih =>
    have f (i j : Nat) : poolEventScore (strata d second (k::ks) i j) u v=
        (if extent k.shape.pos d.positiveWidth second.wide=i ∧ extent k.shape.neg d.negativeWidth second.unit=j then rawScore k d u v else 0) +
          poolEventScore (strata d second ks i j) u v := by
      unfold strata; rw [List.flatMap_cons,score_append]
      split <;> rfl
    simp only [f,mixed_diagonal_add,mixed_diagonal_single (arity k (by simp)) _,ih (fun c hc => arity c (by simp [hc])),natMass,List.map_cons,List.sum_cons]

private def assignment (d : Design) (u v : Assigned) : Weights :=
  ⟨groupWeights u d.sizes.pos,groupWeights (negateRows v) d.sizes.neg⟩

private theorem local_score (d : Design) (u v : Assigned) (k : Kind) :
    rawScore k d u v=k.charge*natMass (choices d.sizes k.shape) (fun e => hit (edgeValue (assignment d u v) e)) := by
  unfold rawScore poolEventScore
  rw [List.map_map,←mass_scale]; apply congrArg List.sum; apply List.map_congr_left
  intro e he; have ok := box_contained _ _ _ he
  change k.charge*(decide (0≤isum u (fun z => if (labelKeys e.pos).contains z.1 then z.2 else 0)+
    isum v (fun z => if (labelKeys e.neg).contains z.1 then z.2 else 0))).toNat=_
  rw [selection u _ e.pos ok.1]
  have eq := negate_select v (labelKeys e.neg)
  rw [selection (negateRows v) _ e.neg ok.2] at eq
  have neg : isum v (fun z => if (labelKeys e.neg).contains z.1 then z.2 else 0)=
    -selectedTwin (groupWeights (negateRows v) d.sizes.neg) e.neg := by omega
  rw [neg]
  rfl

private theorem negate_fst (v : Assigned) : (negateRows v).map Prod.fst=v.map Prod.fst := by
  induction v with
  | nil => rfl
  | cons b v ih => simpa only [negateRows,List.map_cons] using congrArg (List.cons b.1) ih

theorem local_bound (d : Design) (second : Twin Nat) (root : PoolCone.Excludes (model d) [] [])
    (xs ys : List Int) (positive : ∀ x∈xs,0≤x) (negative : ∀ x∈ys,x≤0) (sum : 0≤xs.sum+ys.sum)
    (arity : ∀ k∈d.kinds,extent k.shape.pos d.positiveWidth second.wide+extent k.shape.neg d.negativeWidth second.unit=8)
    (u v : Assigned) (hu : (u.map Prod.fst).Perm (plusLabels d second)) (hxu : u.map Prod.snd=xs)
    (hv : (v.map Prod.fst).Perm (minusLabels d second)) (hyv : v.map Prod.snd=ys) :
    d.target≤poolDiagonal 8 (fun i j => poolEventScore (strata d second d.kinds i j) u v) := by
  let w := assignment d u v
  have shape : d.sizes=⟨dim w.pos,dim w.neg⟩ := by simp [w,assignment,grouped_dims]
  have ppos : nonnegative w.pos := grouped_nonneg u _ (fun z hz =>
    positive z.2 (hxu ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))
  have nneg : nonnegative w.neg := by
    apply grouped_nonneg
    intro z hz; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    have h := negative b.2 (hyv ▸ List.mem_map.mpr ⟨b,hb,rfl⟩)
    change 0≤ -b.2; omega
  have ht : total w.neg≤total w.pos := by
    change total (groupWeights (negateRows v) d.sizes.neg)≤total (groupWeights u d.sizes.pos)
    rw [repeated_total u _ d.positiveWidth second.wide hu,repeated_total (negateRows v) _ d.negativeWidth second.unit (by
        rw [negate_fst]
        exact hv),negate_sum,hxu,hyv]
    omega
  have h := local_unordered d root w shape ppos nneg ht
  rw [score_expand] at h
  rw [diagonal_score d second _ u v arity]
  apply Nat.le_trans h (Nat.le_of_eq ?_)
  apply mass_congr; intro k _; exact (local_score d u v k).symm

def ok (d : Design) (second : Twin Nat) (c : PoolClaim) (p q : Nat) :=
  decide ((plusLabels d second).length=p ∧ (minusLabels d second).length=q ∧ c.covered≤d.target) &&
  d.kinds.all (fun k => decide (extent k.shape.pos d.positiveWidth second.wide+extent k.shape.neg d.negativeWidth second.unit=8)) &&
  allLayers (fun i j => let es := strata d second d.kinds i j
    es.all (fun e => decide ((plusLabels d second).countP e.keepPositive=i ∧ (minusLabels d second).countP e.keepNegative=j)) &&
    decide ((es.map PoolEvent.charge).sum≤c.weight i*(binom p i*binom q j)))

theorem claim_bound (d : Design) (second : Twin Nat) (c : PoolClaim) (root : PoolCone.Excludes (model d) [] [])
    (xs ys : List Int) (hp : xs.length=p) (hn : ys.length=q)
    (pos : ∀ x∈xs,0≤x) (neg : ∀ y∈ys,y≤0) (sum : 0≤xs.sum+ys.sum)
    (test : ok d second c p q) : c.bound xs ys := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨lp,ln,covered⟩,arity⟩,layers⟩ := test
  apply PoolClaim.of_events c xs ys (plusLabels d second) (minusLabels d second)
    (lp.trans hp.symm) (ln.trans hn.symm) (strata d second d.kinds)
  · intro i j h e he; exact of_decide_eq_true (List.all_eq_true.mp (split_and (each_layer _ layers i j h)).1 e he)
  · intro i j h; simpa only [hp,hn] using of_decide_eq_true (split_and (each_layer _ layers i j h)).2
  · intro u v hu hx hv hy
    exact Nat.le_trans covered (local_bound d second root xs ys pos neg sum
      (fun a ha => of_decide_eq_true (List.all_eq_true.mp arity a ha)) u v hu hx hv hy)

end MMSConjecture.PoolFlex
