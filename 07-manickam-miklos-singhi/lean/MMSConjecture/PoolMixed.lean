import MMSConjecture.PoolCreditLift

namespace MMSConjecture.PoolMixed
open PoolCredit PoolProfile

structure Mark where
  pos : Nat
  neg : Nat
  edge : E

def stratify (ls : List Mark) (i j : Nat) :=
  (ls.filter (fun z => decide (z.pos=i ∧ z.neg=j))).map Mark.edge

theorem split_count (ls : List Mark) (u v : List Row) (h : ∀ z∈ls,z.pos+z.neg=8) :
    poolDiagonal 8 (fun i j => poolEventScore (stratify ls i j) u v) =
      poolEventScore (ls.map Mark.edge) u v := by
  induction ls with
  | nil => rfl
  | cons z ls ih =>
    have atLayer (i j : Nat) : poolEventScore (stratify (z::ls) i j) u v =
        (if z.pos=i ∧ z.neg=j then poolEventScore [z.edge] u v else 0)+poolEventScore (stratify ls i j) u v := by
      by_cases hg : z.pos=i ∧ z.neg=j <;> simp [stratify,poolEventScore,hg]
    rw [show (fun i j => poolEventScore (stratify (z::ls) i j) u v) =
      (fun i j => (if z.pos=i ∧ z.neg=j then poolEventScore [z.edge] u v else 0)+poolEventScore (stratify ls i j) u v) from
      funext fun i => funext fun j => atLayer i j]
    rw [mixed_diagonal_add,mixed_diagonal_single (h z (by simp)),ih (fun t ht => h t (by simp [ht]))]
    rfl

structure Bundle where
  claim : PoolClaim
  selections : List Nat
  copies : Nat
  low : Nat
  high : Nat
  need : Nat
  deriving DecidableEq

def marks (p q copies : Nat) : Nat → Nat → List Nat → List Mark
  | _, _, [] => []
  | a, b, s::ls =>
    let t := 8-s
    ⟨s,t,⟨fun x => decide ((x+p-a%p)%p<s),fun y => decide ((y+q-b%q)%q<t),copies⟩⟩ :: marks p q copies (a+s) (b+t) ls

def Bundle.family (b : Bundle) (p q : Nat) := marks p q b.copies 0 0 b.selections

def allLayers (f : Nat→Nat→Bool) := (List.range 9).all (fun i => f i (8-i))

theorem split_and {a b : Bool} (h : a && b) : a ∧ b := by
  simpa only [Bool.and_eq_true] using h

theorem each_layer (f : Nat→Nat→Bool) (ok : allLayers f) (i j : Nat) (h : i+j=8) : f i j := by
  have hr : i∈List.range 9 := List.mem_range.mpr (by omega)
  have hj : j=8-i := by omega
  exact hj ▸ List.all_eq_true.mp ok i hr

def Bundle.ok (b : Bundle) (p q : Nat) : Bool :=
  let ls := b.family p q
  let es := ls.map Mark.edge
  decide (b.need≤es.length ∧ b.high+b.need≤b.low+1 ∧ b.claim.covered≤b.copies*b.need) &&
    ls.all (fun z => decide (z.pos+z.neg=8 ∧ z.edge.charge=b.copies)) &&
    (List.range p).all (fun i => decide (b.low≤es.countP (fun e => e.keepPositive i))) &&
    (List.range q).all (fun j => decide (es.countP (fun e => e.keepNegative j)≤b.high)) &&
    allLayers (fun i j =>
      let edges := stratify ls i j
      edges.all (fun e => decide ((List.range p).countP e.keepPositive=i ∧ (List.range q).countP e.keepNegative=j)) &&
      decide ((edges.map PoolEvent.charge).sum≤b.claim.weight i*(binom p i*binom q j)))

theorem copies_count (es : List E) (u v : List Row) (copies : Nat) (hc : ∀ e∈es,e.charge=copies) :
    poolEventScore es u v=copies*es.countP (fun e => decide (0≤edgeSum e u v)) := by
  induction es with
  | nil => simp [poolEventScore]
  | cons e es ih =>
    have he := hc e (by simp)
    have ht := ih (fun a ha => hc a (by simp [ha]))
    change e.charge*(decide (0≤edgeSum e u v)).toNat+poolEventScore es u v=_
    cases h : decide (0≤edgeSum e u v) <;> simp [he,h,ht,Nat.mul_add,Nat.add_comm]

theorem bundle_bound (b : Bundle) (xs ys : List Int) (hp : xs.length=p) (hn : ys.length=q)
    (pos : ∀ x∈xs,0≤x) (neg : ∀ x∈ys,x≤0) (tot : 0≤xs.sum+ys.sum)
    (ok : b.ok p q) : b.claim.bound xs ys := by
  simp only [Bundle.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨sz,margin,cover⟩,hc⟩,pd⟩,nd⟩,layers⟩ := ok
  let ls := b.family p q
  let es := ls.map Mark.edge
  have rangeGood (i j) (he : i+j=8) := split_and (each_layer _ layers i j he)
  have properties (z : Mark) (hz : z∈ls) : z.pos+z.neg=8 ∧ z.edge.charge=b.copies :=
    of_decide_eq_true (List.all_eq_true.mp hc z hz)
  apply PoolClaim.of_events b.claim xs ys (List.range p) (List.range q) (by simp [hp]) (by simp [hn]) (stratify ls)
  · intro i j h e hh; exact of_decide_eq_true (List.all_eq_true.mp (rangeGood i j h).1 e hh)
  · intro i j h; simpa only [hp,hn] using of_decide_eq_true (rangeGood i j h).2
  · intro u v hu hx hv hy
    rw [split_count ls u v (fun z hz => (properties _ hz).1),copies_count _ u v b.copies (by
      intro e he; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he; exact (properties _ hz).2)]
    exact Nat.le_trans cover (Nat.mul_le_mul_left _ (PoolCredit.local_count es u v b.low b.high b.need sz margin
      (fun z hz => of_decide_eq_true (List.all_eq_true.mp pd z.1 (hu.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))))
      (fun z hz => of_decide_eq_true (List.all_eq_true.mp nd z.1 (hv.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))))
      (fun z hz => pos z.2 (hx ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))
      (fun z hz => neg z.2 (hy ▸ List.mem_map.mpr ⟨z,hz,rfl⟩)) (by unfold isum; rwa [hx,hy])))

end MMSConjecture.PoolMixed
