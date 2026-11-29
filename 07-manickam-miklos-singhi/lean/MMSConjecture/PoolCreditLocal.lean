import MMSConjecture.PoolProfile

namespace MMSConjecture.PoolCredit
open PoolProfile

abbrev Row := Nat × Int
abbrev E := PoolEvent Nat Nat

def edgeSum (e : E) (u v : List Row) :=
  isum u (fun z => if e.keepPositive z.1 then z.2 else 0)+
  isum v (fun z => if e.keepNegative z.1 then z.2 else 0)

private theorem isum_const_zero (l : List α) : isum l (fun _ => 0)=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [isum,List.map_cons,List.sum_cons] at *; omega

private theorem swap_sum (a : List α) (b : List β) (f : α→β→Int) :
    isum a (fun x => isum b (f x))=isum b (fun y => isum a (fun x => f x y)) := by
  induction a with
  | nil => symm; exact isum_const_zero b
  | cons x a ih =>
    change isum b (f x)+isum a (fun x => isum b (f x))=isum b (fun y => f x y+isum a (fun x => f x y))
    rw [isum_add,ih]

private theorem isum_if (l : List α) (f : α→Bool) (v : Int) :
    isum l (fun x => if f x then v else 0)=(l.countP f:Int)*v := by
  induction l with
  | nil => simp [isum]
  | cons a l ih =>
    cases h : f a <;> simp [isum,h,Int.add_mul] at * <;> omega

private theorem isum_mono (l : List α) (f g : α→Int) (h : ∀ x∈l,f x≤g x) : isum l f≤isum l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih => exact Int.add_le_add (h a (by simp)) (ih (fun z hz => h z (by simp [hz])))

private theorem strict_neg (l : List α) (nz : l≠[]) (f : α→Int) (h : ∀ x∈l, f x<0) : isum l f<0 := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    have hh := isum_mono xs f (fun _=>0) (fun a ha => Int.le_of_lt (h a (by simp [ha])))
    rw [isum_const_zero] at hh
    have := h x (by simp)
    change f x+isum xs f<0; omega

private theorem partition (l : List α) (f g : α→Bool) :
    l.countP g=(l.filter f).countP g+(l.filter (fun x => !f x)).countP g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> cases j : g a <;> simp [h,j,ih] <;> omega

theorem local_count (es : List E) (u v : List Row) (low high needed : Nat)
    (size : needed≤es.length) (margin : high+needed≤low+1)
    (posdeg : ∀ z∈u, low≤es.countP (fun e => e.keepPositive z.1))
    (negdeg : ∀ z∈v, es.countP (fun e => e.keepNegative z.1)≤high)
    (positive : ∀ z∈u,0≤z.2) (negative : ∀ z∈v,z.2≤0)
    (total : 0≤isum u Prod.snd+isum v Prod.snd) :
    needed≤es.countP (fun e => decide (0≤edgeSum e u v)) := by
  let good := fun e => decide (0≤edgeSum e u v)
  let bad := es.filter (fun e => !good e)
  by_cases done : needed≤es.countP good
  · exact done
  have pos (z) (hz : z∈u) : high≤bad.countP (fun e => e.keepPositive z.1) := by
    have a := posdeg z hz
    have b := partition es good (fun e => e.keepPositive z.1)
    have c := List.countP_le_length (p:=fun e => e.keepPositive z.1) (l:=es.filter good)
    rw [←List.countP_eq_length_filter] at c
    dsimp only [bad]; omega
  have neg (z) (hz : z∈v) : bad.countP (fun e => e.keepNegative z.1)≤high :=
    Nat.le_trans List.filter_sublist.countP_le (negdeg _ hz)
  have bn : bad≠[] := by
    intro empty
    have h := (List.filter_append_perm good es).length_eq
    change (es.filter good ++ bad).length=es.length at h
    simp only [empty,List.append_nil,←List.countP_eq_length_filter] at h; omega
  have allneg := strict_neg bad bn (fun e => edgeSum e u v) (fun e he => by
    have h := (List.mem_filter.mp he).2
    simpa only [good,Bool.not_eq_true',decide_eq_false_iff_not,Int.not_le] using h)
  have cmp : (high:Int)*(isum u Prod.snd+isum v Prod.snd)≤isum bad (fun e => edgeSum e u v) := by
    unfold edgeSum
    rw [isum_add,swap_sum,swap_sum bad v,Int.mul_add,←isum_scale,←isum_scale]
    apply Int.add_le_add
    · apply isum_mono; intro z hz
      rw [isum_if]; exact Int.mul_le_mul_of_nonneg_right (by exact_mod_cast pos z hz) (positive z hz)
    · apply isum_mono; intro z hz
      rw [isum_if]; exact Int.mul_le_mul_of_nonpos_right (by exact_mod_cast neg z hz) (negative z hz)
  have hn := Int.mul_nonneg (Int.natCast_nonneg high) total
  omega

def windows (p q s t len copies : Nat) : List E := (List.range len).map fun r =>
  ⟨(fun x => decide ((x+p-(r*s)%p)%p<s)),(fun y => decide ((y+q-(r*t)%q)%q<t)),copies⟩

theorem floor_of_windows (xs ys : List Int) (s t len low high need floor : Nat)
    (positive : ∀ a∈xs,0≤a) (negative : ∀ b∈ys,b≤0) (tot : 0≤xs.sum+ys.sum)
    (lenPos : 0<len) (howmany : need≤len) (margin : high+need≤low+1)
    (enough : floor=0 ∨ len*(floor-1)<need*(binom xs.length s*binom ys.length t))
    (uniform : (windows xs.length ys.length s t len (binom xs.length s*binom ys.length t)).all fun e =>
      decide ((List.range xs.length).countP e.keepPositive=s ∧ (List.range ys.length).countP e.keepNegative=t))
    (pd : (List.range xs.length).all fun a => decide (low≤(windows xs.length ys.length s t len
      (binom xs.length s*binom ys.length t)).countP (fun e => e.keepPositive a)))
    (nd : (List.range ys.length).all fun a => decide ((windows xs.length ys.length s t len
      (binom xs.length s*binom ys.length t)).countP (fun e => e.keepNegative a)≤high)) :
    floor≤selectValue (countAt t ys) s xs 0 := by
  let mass := binom xs.length s*binom ys.length t
  let es := windows xs.length ys.length s t len mass
  have sz : es.length=len := by simp [es,windows]
  have charge (e) (he : e∈es) : e.charge=mass := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he; rfl
  have sumCharge : (es.map PoolEvent.charge).sum=len*mass := by
    have hm : es.map PoolEvent.charge=List.replicate es.length mass := by
      rw [←List.map_const']; exact List.map_congr_left charge
    rw [hm,sz,List.sum_replicate_nat]
  have upper := lower_pool_layer xs ys (List.range xs.length) (List.range ys.length) s t len (need*mass)
    (by simp) (by simp) es (fun e he => of_decide_eq_true (List.all_eq_true.mp uniform e he)) (Nat.le_of_eq sumCharge) (by
      intro u v hu hx hv hy
      have l := local_count es u v low high need (sz ▸ howmany) margin
        (fun z hz => of_decide_eq_true (List.all_eq_true.mp pd z.1 (hu.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))))
        (fun z hz => of_decide_eq_true (List.all_eq_true.mp nd z.1 (hv.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))))
        (fun z hz => positive z.2 (hx ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))
        (fun z hz => negative z.2 (hy ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))
        (by unfold isum; rwa [hx,hy])
      have eq : poolEventScore es u v=es.countP (fun e => decide (0≤edgeSum e u v))*mass := by
        change (es.map (fun e => e.charge*(decide (0≤edgeSum e u v)).toNat)).sum=_
        generalize es=ls at charge ⊢
        induction ls with
        | nil => simp
        | cons a ls ih =>
          have ha := charge a (by simp)
          have ht := ih (fun x hx => charge x (by simp [hx]))
          cases h : decide (0≤edgeSum a u v) <;>
            simp only [List.map_cons,List.sum_cons,List.countP_cons,ha,h,Bool.toNat_false,Bool.toNat_true,
              Bool.false_eq_true,ite_false,ite_true,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one,Nat.add_mul,Nat.one_mul,ht] <;> omega
      rw [eq]; exact Nat.mul_le_mul_right _ l)
  rcases enough with zero|tooSmall
  · simp [zero]
  · by_cases h : floor≤selectValue (countAt t ys) s xs 0
    · exact h
    · have below : selectValue (countAt t ys) s xs 0≤floor-1 := by omega
      have cmp := Nat.mul_le_mul_left len below
      change need*mass≤len*selectValue (countAt t ys) s xs 0 at upper
      change len*(floor-1)<need*mass at tooSmall
      omega

theorem positive_layer (xs ys : List Int) (s : Nat) (offset : Int) (pos : ∀ a∈xs,0≤a) (total : 0≤offset) :
    selectValue (countAt 0 ys) s xs offset=binom xs.length s := by
  induction xs generalizing s offset with
  | nil => cases s <;> simp [selectValue,countAt,sublistsOfLen,total,binom]
  | cons a xs ih =>
    have hh := pos a (by simp)
    have rest := fun x (hx : x∈xs) => pos x (by simp [hx])
    cases s with
    | zero => simp [selectValue,countAt,sublistsOfLen,total,binom]
    | succ s => simp only [selectValue,ih s (offset+a) rest (by omega),ih (s+1) offset rest total,List.length_cons,binom]

end MMSConjecture.PoolCredit
