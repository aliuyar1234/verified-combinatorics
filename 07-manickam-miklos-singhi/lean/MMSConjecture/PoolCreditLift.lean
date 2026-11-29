import MMSConjecture.PoolCreditLocal
import MMSConjecture.PoolLift

namespace MMSConjecture.PoolCredit
open PoolSignGeometry

structure Floor where
  selection : Nat
  reserve : Nat
  value : Nat
  rounds : Nat
  low : Nat
  high : Nat
  need : Nat
  deriving DecidableEq

def atLayer (fs : List Floor) (s : Nat) :=
  (fs.find? (fun f => f.selection==s)).getD ⟨s,0,0,0,0,0,0⟩

def floorOK (p q s t : Nat) (f : Floor) : Bool :=
  if f.value=0 then true else if t=0 then decide (f.value≤binom p s) else
    let mass := binom p s*binom q t
    let es := windows p q s t f.rounds mass
    decide (0<f.rounds ∧ f.need≤f.rounds ∧ f.high+f.need≤f.low+1 ∧ f.rounds*(f.value-1)<f.need*mass) &&
    es.all (fun e => decide ((List.range p).countP e.keepPositive=s ∧ (List.range q).countP e.keepNegative=t)) &&
    (List.range p).all (fun a => decide (f.low≤es.countP (fun e => e.keepPositive a))) &&
    (List.range q).all (fun b => decide (es.countP (fun e => e.keepNegative b)≤f.high))

theorem floor_sound (xs ys : List Int) (s t : Nat) (f : Floor)
    (pos : ∀ a∈xs,0≤a) (neg : ∀ b∈ys,b≤0) (sum : 0≤xs.sum+ys.sum)
    (ok : floorOK xs.length ys.length s t f) :
    f.value≤selectValue (countAt t ys) s xs 0 := by
  by_cases zero : f.value=0
  · simp [zero]
  by_cases pure : t=0
  · subst t; simp only [floorOK,zero,ite_false,ite_true,decide_eq_true_eq] at ok
    rw [positive_layer xs ys s 0 pos (by decide)]; exact ok
  simp only [floorOK,zero,pure,ite_false,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hl,hg,hm,he⟩,uniform⟩,pdeg⟩,ndeg⟩ := ok
  exact floor_of_windows xs ys s t f.rounds f.low f.high f.need f.value pos neg sum hl hg hm (Or.inr he) uniform pdeg ndeg

structure Fits (d : Design) (fs : List Floor) (p q : Nat) : Prop where
  positiveLength : (positiveLabels d).length=p
  negativeLength : (negativeLabels d).length=q
  scalePositive : 0<d.scale
  threshold : d.scale*binom (p+q-1) 7≤d.target+poolDiagonal 8 (fun i _ => (atLayer fs i).reserve*(atLayer fs i).value)
  arity : ∀ k∈d.kinds,physical k.shape.pos d.positiveWidth+physical k.shape.neg d.negativeWidth=8
  credits : ∀ i j,i+j=8 → (atLayer fs i).reserve≤d.scale ∧ floorOK p q i j (atLayer fs i)
  uniform : ∀ i j,i+j=8 → (eventsAt d d.kinds i j).all (fun e => decide
    ((positiveLabels d).countP e.keepPositive=i ∧ (negativeLabels d).countP e.keepNegative=j))
  capacity : ∀ i j,i+j=8 → ((eventsAt d d.kinds i j).map PoolEvent.charge).sum≤
    (d.scale-(atLayer fs i).reserve)*(binom p i*binom q j)

theorem for_lists (d : Design) (fs : List Floor) (p q : Nat) (ok : Fits d fs p q)
    (root : PoolCone.Excludes (model d) [] []) (xs ys : List Int) (hp : xs.length=p) (hn : ys.length=q)
    (positive : ∀ a∈xs,0≤a) (negative : ∀ b∈ys,b≤0) (sum : 0≤xs.sum+ys.sum) :
    binom (p+q-1) 7≤countAt 8 (xs++ys) 0 := by
  apply count_from_layer_floors xs ys (positiveLabels d) (negativeLabels d) 8 d.scale (binom (p+q-1) 7) d.target
    ok.scalePositive (ok.positiveLength.trans hp.symm) (ok.negativeLength.trans hn.symm) (eventsAt d d.kinds)
    (fun i _ => (atLayer fs i).reserve) (fun i _ => (atLayer fs i).value)
  · intro i j h; exact (ok.credits i j h).1
  · intro i j h; exact floor_sound xs ys i j _ positive negative sum (by simpa only [hp,hn] using (ok.credits i j h).2)
  · exact ok.threshold
  · intro i j h e he; exact of_decide_eq_true (List.all_eq_true.mp (ok.uniform i j h) e he)
  · intro i j h; simpa only [hp,hn] using ok.capacity i j h
  · exact event_local d root xs ys positive negative sum ok.arity

theorem for_support (d : Design) (fs : List Floor) {n p q : Nat} (len : p+q=n) (ok : Fits d fs p q)
    (root : PoolCone.Excludes (model d) [] []) (w : Fin n→Int) (ht : 0≤totalSum w)
    (hc : (List.finRange n).countP (fun i => decide (0<w i))=p) : binom (n-1) 7≤nonnegKSubsetCount 8 w := by
  let l := (List.finRange n).map w
  let pos := fun x : Int => decide (0<x)
  let xs := l.filter pos
  let ys := l.filter (fun x => !pos x)
  have perm : (xs++ys).Perm l := List.filter_append_perm pos l
  have hx : xs.length=p := by simpa only [xs,←List.countP_eq_length_filter,l,List.countP_map,Function.comp_def,pos] using hc
  have hlen : xs.length+ys.length=n := by simpa [l] using perm.length_eq
  have hy : ys.length=q := by omega
  have total : 0≤xs.sum+ys.sum := by rw [←List.sum_append,int_sum_perm perm]; exact ht
  have hp (x) (hx : x∈xs) : 0≤x := by
    have h : 0<x := of_decide_eq_true (List.mem_filter.mp hx).2
    omega
  have hn (x) (hx : x∈ys) : x≤0 := by simpa [ys,pos] using (List.mem_filter.mp hx).2
  have b := for_lists d fs p q ok root xs ys (by assumption) hy hp hn total
  rw [len,countAt_perm perm] at b
  rwa [←count_weights]

end MMSConjecture.PoolCredit
