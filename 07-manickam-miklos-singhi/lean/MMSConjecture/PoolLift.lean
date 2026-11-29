import MMSConjecture.Order
import MMSConjecture.PoolAssignment

namespace MMSConjecture.PoolSignGeometry
open PoolProfile

def physical (n : Twin Nat) (width : Nat) := width*n.wide+n.unit

def event (c : Nat) (e : Box) : PoolEvent Label Label :=
  ⟨(labelKeys e.pos).contains,(labelKeys e.neg).contains,c⟩

def eventsAt (d : Design) (ks : List Kind) (i j : Nat) := ks.flatMap (fun c =>
  if physical c.shape.pos d.positiveWidth=i ∧ physical c.shape.neg d.negativeWidth=j
  then (choices d.sizes c.shape).map (event c.charge) else [])

def positiveLabels (d : Design) := labels d.sizes.pos d.positiveWidth
def negativeLabels (d : Design) := labels d.sizes.neg d.negativeWidth

structure Fits (d : Design) (p q : Nat) : Prop where
  positiveLength : (positiveLabels d).length=p
  negativeLength : (negativeLabels d).length=q
  scalePositive : 0<d.scale
  threshold : d.target=d.scale*binom (p+q-1) 7
  arity : ∀ k∈d.kinds, physical k.shape.pos d.positiveWidth+physical k.shape.neg d.negativeWidth=8
  uniform : ∀ i j, i+j=8 → (eventsAt d d.kinds i j).all (fun e =>
    decide ((positiveLabels d).countP e.keepPositive=i ∧ (negativeLabels d).countP e.keepNegative=j))
  capacity : ∀ i j, i+j=8 → ((eventsAt d d.kinds i j).map PoolEvent.charge).sum≤d.scale*(binom p i*binom q j)

private theorem diag_add (k : Nat) (f g : Nat→Nat→Nat) :
    poolDiagonal k (fun i j => f i j+g i j)=poolDiagonal k f+poolDiagonal k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [poolDiagonal,ih]; ac_rfl

private theorem diag_zero (k : Nat) : poolDiagonal k (fun _ _ => 0)=0 := by
  induction k <;> simp_all [poolDiagonal]

private theorem diag_point (n i j c : Nat) (he : i+j=n) :
    poolDiagonal n (fun a b => if i=a ∧ j=b then c else 0)=c := by
  induction n generalizing i j with
  | zero =>
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    simp [poolDiagonal,hi,hj]
  | succ n ih =>
    cases i with
    | zero =>
      have hj : j=n+1 := by omega
      simp [poolDiagonal,hj,diag_zero]
    | succ i =>
      have hj : i+j=n := by omega
      simpa only [poolDiagonal,Nat.succ_ne_zero,false_and,ite_false,Nat.zero_add,Nat.add_right_cancel_iff] using ih i j hj

private theorem score_append (e f : List (PoolEvent α β)) (u : List (α×Int)) (v : List (β×Int)) :
    poolEventScore (e++f) u v=poolEventScore e u v+poolEventScore f u v := by
  simp [poolEventScore]

private def rawScore (k : Kind) (d : Design) (u v : Assigned) :=
  poolEventScore ((choices d.sizes k.shape).map (event k.charge)) u v

private theorem diagonal_score (d : Design) (ks : List Kind) (u v : Assigned)
    (arity : ∀ k∈ks,physical k.shape.pos d.positiveWidth+physical k.shape.neg d.negativeWidth=8) :
    poolDiagonal 8 (fun i j => poolEventScore (eventsAt d ks i j) u v)=natMass ks (fun k => rawScore k d u v) := by
  induction ks with
  | nil => change poolDiagonal 8 (fun _ _ => 0)=0; exact diag_zero _
  | cons k ks ih =>
    have f (i j : Nat) : poolEventScore (eventsAt d (k::ks) i j) u v=
        (if physical k.shape.pos d.positiveWidth=i ∧ physical k.shape.neg d.negativeWidth=j then rawScore k d u v else 0) +
          poolEventScore (eventsAt d ks i j) u v := by
      unfold eventsAt; rw [List.flatMap_cons,score_append]
      split <;> rfl
    simp only [f,diag_add,diag_point _ _ _ _ (arity k (by simp)),ih (fun c hc => arity c (by simp [hc])),natMass,List.map_cons,List.sum_cons]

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

theorem event_local (d : Design) (root : PoolCone.Excludes (model d) [] [])
    (xs ys : List Int) (positive : ∀ x∈xs,0≤x) (negative : ∀ x∈ys,x≤0) (sum : 0≤xs.sum+ys.sum)
    (arity : ∀ k∈d.kinds,physical k.shape.pos d.positiveWidth+physical k.shape.neg d.negativeWidth=8)
    (u v : Assigned) (hu : (u.map Prod.fst).Perm (positiveLabels d)) (hxu : u.map Prod.snd=xs)
    (hv : (v.map Prod.fst).Perm (negativeLabels d)) (hyv : v.map Prod.snd=ys) :
    d.target≤poolDiagonal 8 (fun i j => poolEventScore (eventsAt d d.kinds i j) u v) := by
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
    rw [group_total u _ d.positiveWidth hu,group_total (negateRows v) _ d.negativeWidth (by
        rw [negate_fst]
        exact hv),negate_sum,hxu,hyv]
    omega
  have h := local_unordered d root w shape ppos nneg ht
  rw [score_expand] at h
  rw [diagonal_score d _ u v arity]
  apply Nat.le_trans h (Nat.le_of_eq ?_)
  apply mass_congr; intro k _; exact (local_score d u v k).symm

theorem for_lists (d : Design) (p q : Nat) (ok : Fits d p q) (root : PoolCone.Excludes (model d) [] [])
    (xs ys : List Int) (hp : xs.length=p) (hn : ys.length=q)
    (positive : ∀ x∈xs,0≤x) (negative : ∀ x∈ys,x≤0) (sum : 0≤xs.sum+ys.sum) :
    binom (p+q-1) 7≤countAt 8 (xs++ys) 0 := by
  apply count_of_pool_events xs ys (positiveLabels d) (negativeLabels d) 8 d.scale (binom (p+q-1) 7)
    ok.scalePositive (ok.positiveLength.trans hp.symm) (ok.negativeLength.trans hn.symm) (eventsAt d d.kinds)
  · intro i j h e he; exact of_decide_eq_true (List.all_eq_true.mp (ok.uniform i j h) e he)
  · intro i j h; simpa only [hp,hn] using ok.capacity i j h
  intro u v hu hxu hv hyv
  rw [←ok.threshold]
  exact event_local d root xs ys positive negative sum ok.arity u v hu hxu hv hyv

theorem for_support (d : Design) {n p q : Nat} (len : p+q=n) (ok : Fits d p q)
    (root : PoolCone.Excludes (model d) [] []) (w : Fin n → Int) (ht : 0≤totalSum w)
    (hc : (List.finRange n).countP (fun i => decide (0<w i))=p) :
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
  have hp (x : Int) (h : x∈xs) : 0≤x := by
    have hp : 0<x := of_decide_eq_true (List.mem_filter.mp h).2
    omega
  have hn (x : Int) (h : x∈ys) : x≤0 := by simpa [ys,pos] using (List.mem_filter.mp h).2
  have out := for_lists d p q ok root xs ys hx hy hp hn total
  rw [len,countAt_perm perm] at out
  rwa [←count_weights]

end MMSConjecture.PoolSignGeometry
