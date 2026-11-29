import MMSConjecture.CyclicIntervals

namespace MMSConjecture.DoubleInterval

private def partialSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m+1 => partialSum f m+f m

private def primitive (f : Int → Int) : Int → Int
  | .ofNat m => partialSum (fun i => f i) m
  | .negSucc m => -partialSum (fun i => f (-(i:Int)-1)) (m+1)

private theorem primitive_step (f : Int → Int) (x : Int) :
    primitive f (x+1)-primitive f x=f x := by
  cases x with
  | ofNat m => change partialSum _ (m+1)-partialSum _ m = f m; simp [partialSum]; omega
  | negSucc m =>
    cases m with
    | zero => change 0 - -(0+f (-0-1))=f (-1); simp
    | succ m =>
      change -partialSum _ (m+1) - -(partialSum _ (m+1)+f (-(↑(m+1):Int)-1)) = _
      simp only [Int.natCast_add,Int.natCast_one,Int.negSucc_eq]; grind only

private theorem delta_const (F : Int → Int) (h : ∀ x, F (x+1)=F x) (x : Int) : F x=F 0 := by
  cases x with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih => exact (h m).trans ih
  | negSucc m =>
    induction m with
    | zero => exact (h (-1)).symm
    | succ m ih => exact (h (.negSucc (m+1))).symm.trans ih

private def residue {n : Nat} (hn : 0 < n) (z : Int) : Fin n :=
  ⟨(z%(n:Int)).toNat,by
    have h := Int.emod_lt_of_pos z (show 0 < (n:Int) by omega)
    have := Int.emod_nonneg z (show (n:Int) ≠ 0 by omega)
    omega⟩

private theorem window_sum (P : Int → Int) (v : Int) (h n : Nat) :
    ((List.finRange n).map (fun t => if t.val < h then
      P (v+t.val+1)-P (v+t.val) else 0)).sum=P (v+(min n h:Nat))-P v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last,List.map_append,List.sum_append,List.map_map]
    change ((List.finRange n).map (fun t => if t.val < h then P (v+t.val+1)-P (v+t.val) else 0)).sum +
      ([if n < h then P (v+n+1)-P (v+n) else 0].sum) = _
    rw [ih]
    by_cases he : n < h
    · simp [he,show min n h=n by omega,show min (n+1) h=n+1 by omega,Int.add_assoc]; omega
    · simp [he,show min n h=h by omega,show min (n+1) h=h by omega]

private theorem pattern_weight {n k i j : Nat} (hi : i ≤ k) (hn : k+j ≤ n) (P : Int → Int) (v : Int) :
    ((List.finRange n).map (fun t => if pattern n k i j t then P (v+t.val+1)-P (v+t.val) else 0)).sum =
    (Edge.mk v i j).weight P k := by
  let d := fun t : Fin n => P (v+t.val+1)-P (v+t.val)
  let part := fun (h : Nat) (l : List (Fin n)) => (l.map (fun t => if t.val<h then d t else 0)).sum
  have splitMass (l : List (Fin n)) :
      (l.map (fun t => if pattern n k i j t then d t else 0)).sum + part (i+j) l =
        part i l + part (k+j) l := by
    induction l with
    | nil => simp [part]
    | cons a l ih =>
      by_cases h₁ : a.val < i <;> by_cases h₂ : a.val < i+j <;> by_cases h₃ : a.val < k+j <;>
        simp [part,pattern,h₁,h₂,h₃,show (i+j ≤ a.val) ↔ ¬a.val < i+j by omega] at ih ⊢ <;> omega
  have h := splitMass (List.finRange n)
  dsimp only [part,d] at h
  rw [window_sum,window_sum,window_sum] at h
  rw [show min n (i+j)=i+j by omega,show min n i=i by omega,show min n (k+j)=k+j by omega] at h
  simp only [Int.natCast_add] at h
  dsimp only [Edge.weight]
  simp only [← Int.add_assoc] at h ⊢; omega

/-- Every cyclic weighting has an integer prefix-sum lift. Its increment
    over one period is the total weight, and its Edge.weight is the weight of
    the corresponding translated pattern, at every integer starting point. -/
theorem cyclic_weight_lift {n : Nat} (hn : 0 < n) (w : Fin n → Int) :
    ∃ P : Int → Int,
      (∀ z, P (z+n)=P z+((List.finRange n).map w).sum) ∧
      (∀ (v : Int) (s : Fin n) (k i j : Nat), (s.val:Int)=v%n → i ≤ k → k+j ≤ n →
        (Edge.mk v i j).weight P k =
          ((List.finRange n).map (fun t => if pattern n k i j (CyclicSumset.rightSummand t s) then w t else 0)).sum) := by
  let f := fun x : Int => w (residue hn x)
  let P := primitive f
  have step := primitive_step f
  have periodic (x : Int) : f (x+n)=f x := by
    have he : residue hn (x+n)=residue hn x := by apply Fin.ext; simp [residue]
    exact congrArg w he
  have hperiod (z) : P (z+n)-P z=P n-P 0 := by
    have h := delta_const (fun x => P (x+n)-P x) (by
      intro x
      have h₁ := step x
      have h₂ := step (x+n)
      rw [periodic] at h₂
      dsimp [P]; rw [show x+1+(n:Int)=x+n+1 by omega]; omega) z
    simpa using h
  have total : P n-P 0=((List.finRange n).map w).sum := by
    have h := window_sum P 0 n n
    simp only [Nat.min_self,Int.zero_add] at h
    rw [← h]; congr 1
    apply List.map_congr_left
    intro t _
    simp only [t.isLt,ite_true]
    have he : residue hn (t.val:Int)=t := by
      apply Fin.ext
      simp [residue,Int.emod_eq_of_lt (by omega : 0 ≤ (t.val:Int)) (by omega : (t.val:Int)<n)]
    change primitive f (t.val+1)-primitive f t.val=w t
    rw [step]; change w (residue hn (t.val:Int))=w t; rw [he]
  refine ⟨P,fun z => by have := hperiod z; omega,?_⟩
  intro v s k i j hs hi hk
  rw [CyclicSumset.translate_weight,← pattern_weight hi hk]
  congr 1
  apply List.map_congr_left
  intro t _
  have hval : ((s+t).val:Int)=(v+t.val)%n := by
    rw [Fin.val_add,Int.natCast_emod,Int.natCast_add,hs,Int.emod_add_emod]
  have he : residue hn (v+t.val)=s+t := by
    apply Fin.ext
    dsimp [residue]; rw [←hval]; simp
  have hh := step (v+t.val)
  change P (v+t.val+1)-P (v+t.val)=w (residue hn (v+t.val)) at hh
  rw [hh,he]

end MMSConjecture.DoubleInterval
