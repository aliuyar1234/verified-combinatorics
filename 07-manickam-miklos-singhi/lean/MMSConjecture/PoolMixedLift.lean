import MMSConjecture.PoolMixed

namespace MMSConjecture.PoolMixed
open PoolSignGeometry PoolCredit

def floorOKs (c : PoolClaim) (floors : List Floor) (p q : Nat) :=
  decide (c.covered≤poolDiagonal 8 (fun i _ => c.weight i*(atLayer floors i).value)) &&
  allLayers (fun i j => floorOK p q i j (atLayer floors i))

theorem floors_bound (c : PoolClaim) (floors : List Floor) (xs ys : List Int) (hp : xs.length=p) (hn : ys.length=q)
    (pos : ∀ x∈xs,0≤x) (neg : ∀ y∈ys,y≤0) (sum : 0≤xs.sum+ys.sum)
    (ok : floorOKs c floors p q) : c.bound xs ys := by
  obtain ⟨cover,values⟩ := split_and ok
  apply PoolClaim.of_floors c (fun i => (atLayer floors i).value) xs ys _ (of_decide_eq_true cover)
  intro i j h
  apply floor_sound xs ys i j _ pos neg sum
  simpa only [hp,hn] using each_layer _ values i j h

def groupOK (d : Design) (c : PoolClaim) (p q : Nat) :=
  decide ((positiveLabels d).length=p ∧ (negativeLabels d).length=q ∧ c.covered≤d.target) &&
  d.kinds.all (fun k => decide (physical k.shape.pos d.positiveWidth+physical k.shape.neg d.negativeWidth=8)) &&
  allLayers (fun i j =>
    let es := eventsAt d d.kinds i j
    es.all (fun e => decide ((positiveLabels d).countP e.keepPositive=i ∧ (negativeLabels d).countP e.keepNegative=j)) &&
    decide ((es.map PoolEvent.charge).sum≤c.weight i*(binom p i*binom q j)))

theorem group_bound (d : Design) (c : PoolClaim) (root : PoolCone.Excludes (model d) [] [])
    (xs ys : List Int) (hp : xs.length=p) (hn : ys.length=q)
    (pos : ∀ x∈xs,0≤x) (neg : ∀ y∈ys,y≤0) (sum : 0≤xs.sum+ys.sum)
    (ok : groupOK d c p q) : c.bound xs ys := by
  simp only [groupOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lp,ln,cover⟩,ar⟩,layers⟩ := ok
  apply PoolClaim.of_events c xs ys (positiveLabels d) (negativeLabels d) (lp.trans hp.symm) (ln.trans hn.symm) (eventsAt d d.kinds)
  · intro i j h e he; exact of_decide_eq_true (List.all_eq_true.mp (split_and (each_layer _ layers i j h)).1 e he)
  · intro i j h; simpa only [hp,hn] using of_decide_eq_true (split_and (each_layer _ layers i j h)).2
  · intro u v hu hx hv hy
    exact Nat.le_trans cover (event_local d root xs ys pos neg sum
      (fun z hz => of_decide_eq_true (List.all_eq_true.mp ar z hz)) u v hu hx hv hy)

def compatible (cs : List PoolClaim) (scale goal : Nat) :=
  decide (0<scale ∧ scale*goal≤(cs.map PoolClaim.covered).sum) &&
  allLayers (fun i _ => decide ((cs.map (fun c => c.weight i)).sum≤scale))

theorem support_from_claims (cs : List PoolClaim) (scale : Nat) {n p q : Nat} (len : p+q=n)
    (budgets : compatible cs scale (binom (n-1) 7))
    (claims : ∀ xs ys : List Int, xs.length=p → ys.length=q → (∀ x∈xs,0≤x) → (∀ y∈ys,y≤0) →
      0≤xs.sum+ys.sum → ∀ c∈cs,c.bound xs ys)
    (w : Fin n→Int) (ht : 0≤totalSum w) (hc : (List.finRange n).countP (fun i => decide (0<w i))=p) :
    binom (n-1) 7≤nonnegKSubsetCount 8 w := by
  let l := (List.finRange n).map w
  let pos := fun x : Int => decide (0<x)
  let xs := l.filter pos
  let ys := l.filter (fun x => !pos x)
  have perm : (xs++ys).Perm l := List.filter_append_perm pos l
  have hx : xs.length=p := by simpa only [xs,←List.countP_eq_length_filter,l,List.countP_map,Function.comp_def,pos] using hc
  have hlen : xs.length+ys.length=n := by simpa [l] using perm.length_eq
  have hy : ys.length=q := by omega
  have total : 0≤xs.sum+ys.sum := by rw [←List.sum_append,int_sum_perm perm]; exact ht
  have positive (x) (mem : x∈xs) : 0≤x := by
    have h : 0<x := of_decide_eq_true (List.mem_filter.mp mem).2
    omega
  have negative (x) (mem : x∈ys) : x≤0 := by simpa [ys,pos] using (List.mem_filter.mp mem).2
  obtain ⟨goals,weights⟩ := split_and budgets
  obtain ⟨sc,tt⟩ := of_decide_eq_true goals
  have bound := PoolClaim.combine cs xs ys scale (binom (n-1) 7) sc (claims xs ys hx hy positive negative total) tt
    (fun i j h => of_decide_eq_true (each_layer _ weights i j h))
  rw [countAt_perm perm] at bound
  rwa [←count_weights]

end MMSConjecture.PoolMixed
