import MMSConjecture.BinaryPopulation

namespace MMSConjecture.Packed

private def blockDigits (w : Nat) : List Nat → Nat
  | [] => 0
  | a::as => blockDigits w as <<< w + a

private def stripes (w len : Nat) := ((1 <<< ((w+w)*len))-1)/(2^w+1)

private def stripesRec (w : Nat) : Nat → Nat
  | 0 => 0
  | len+1 => stripesRec w len <<< (w+w) + (2^w-1)

private theorem stripes_eq (w len : Nat) : stripes w len=stripesRec w len := by
  have mul (l : Nat) : stripesRec w l*(2^w+1)+1=2^((w+w)*l) := by
    induction l with
    | zero => simp [stripesRec]
    | succ l ih =>
      rw [stripesRec,Nat.shiftLeft_eq,Nat.mul_succ (w+w) l,Nat.pow_add 2 ((w+w)*l) (w+w),←ih,Nat.pow_add 2 w w]
      have hp := Nat.two_pow_pos w
      have he : 2^w=(2^w-1)+1 := by omega
      generalize 2^w-1=z at he ⊢
      rw [he]; grind only
  unfold stripes
  rw [Nat.shiftLeft_eq,Nat.one_mul,←mul,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)

private theorem select_step (w len x : Nat) :
    x &&& stripes w (len+1) =
      (((x >>> (w+w)) &&& stripes w len) <<< (w+w)) + x % 2^w := by
  rw [stripes_eq,stripesRec,←stripes_eq]
  have hle := Nat.pow_le_pow_right (by decide : 0<2) (show w≤w+w by omega)
  have hp := Nat.two_pow_pos w
  rw [Nat.shiftLeft_add_eq_or_of_lt (show 2^w-1<2^(w+w) by omega),
      Nat.shiftLeft_add_eq_or_of_lt (show x%2^w<2^(w+w) from Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hle)]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : w+w≤i
  · simp [h,show ¬i<w by omega,show w+w+(i-(w+w))=i by omega]
  · simp [h,Bool.and_comm]

private def mergePairs : Nat → List Nat → List Nat
  | 0, _ => []
  | _+1, [] => []
  | _+1, [a] => [a]
  | l+1, a::b::xs => (a+b)::mergePairs l xs

private def pairCount (w len x : Nat) := (x &&& stripes w len) + ((x >>> w) &&& stripes w len)

private theorem push_div {w a : Nat} (ha : a<2^w) (x : Nat) : (x <<< w+a) >>> w=x := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w)]
  simp [Nat.div_eq_of_lt ha]

private theorem push_mod {w a : Nat} (ha : a<2^w) (x : Nat) : (x <<< w+a)%2^w=a := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm x,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]

private theorem pair_exact (w len : Nat) (xs : List Nat) (bound : ∀ a∈xs, a<2^w) :
    pairCount w len (blockDigits w xs)=blockDigits (w+w) (mergePairs len xs) := by
  induction len generalizing xs with
  | zero => simp [pairCount,stripes,mergePairs,blockDigits]
  | succ len ih =>
    cases xs with
    | nil => simp [pairCount,blockDigits,mergePairs]
    | cons a rest =>
      have ha := bound a (by simp)
      cases rest with
      | nil =>
        simp only [blockDigits,mergePairs,pairCount,Nat.zero_shiftLeft,Nat.zero_add]
        rw [select_step,Nat.shiftRight_eq_zero _ _ ha,Nat.shiftRight_eq_zero _ _ (Nat.lt_of_lt_of_le ha
          (Nat.pow_le_pow_right (by decide : 0<2) (show w≤w+w by omega))),Nat.mod_eq_of_lt ha]; simp
      | cons b xs =>
        have hb := bound b (by simp)
        have htail := ih xs (fun c h => bound c (by simp [h]))
        simp only [blockDigits,mergePairs,pairCount] at htail ⊢
        rw [select_step,select_step,Nat.shiftRight_add,push_div ha,push_div hb,push_mod ha,push_mod hb]
        rw [Nat.shiftRight_add,push_div hb,←htail]
        simp only [Nat.shiftLeft_eq,Nat.add_mul]
        grind only

private theorem merge_bound {w : Nat} (hw : 0<w) (len : Nat) (xs : List Nat) (bound : ∀ a∈xs, a<2^w) :
    ∀ a∈mergePairs len xs, a<2^(w+w) := by
  have hb := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤w by omega)
  simp only [Nat.pow_one] at hb
  induction len generalizing xs with
  | zero => simp [mergePairs]
  | succ l ih =>
    cases xs with
    | nil => simp [mergePairs]
    | cons a rest =>
      have ha := bound a (by simp)
      cases rest with
      | nil => simp [mergePairs]; exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0<2) (show w≤w+w by omega))
      | cons b xs =>
        have hb' := bound b (by simp)
        simp only [mergePairs,List.mem_cons,forall_eq_or_imp]
        constructor
        · rw [Nat.pow_add]; have h := Nat.mul_le_mul_left (2^w) hb; omega
        · exact ih xs (fun c hc => bound c (by simp [hc]))

private theorem merge_sum (len : Nat) (xs : List Nat) : (mergePairs len xs).sum≤xs.sum := by
  induction len generalizing xs with
  | zero => simp [mergePairs]
  | succ l ih =>
    cases xs with
    | nil => simp [mergePairs]
    | cons a rest =>
      cases rest with
      | nil => simp [mergePairs]
      | cons b xs => simp only [mergePairs,List.sum_cons]; have := ih xs; omega

private theorem sum_mod (w : Nat) (xs : List Nat) :
    (blockDigits w xs)%(2^w-1)=xs.sum%(2^w-1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [blockDigits,Nat.shiftLeft_eq]
    have he : 2^w=(2^w-1)+1 := by have := Nat.two_pow_pos w; omega
    conv => lhs; arg 1; lhs; rhs; rw [he]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.mul_comm (blockDigits w xs) (2^w-1),Nat.mul_add_mod,←Nat.mod_add_mod,ih,Nat.mod_add_mod]
    simp [Nat.add_comm]

def blockPopulation (w len : Nat) : Nat → Nat → Nat
  | 0, x => x%(2^w-1)
  | steps+1, x => blockPopulation (w+w) ((len+1)/2) steps (pairCount w len x)

private theorem block_sum_le {w : Nat} (hw : 0<w) (len steps : Nat) (xs : List Nat)
    (bound : ∀ a∈xs, a<2^w) : blockPopulation w len steps (blockDigits w xs)≤xs.sum := by
  induction steps generalizing w len xs with
  | zero => rw [blockPopulation,sum_mod]; exact Nat.mod_le _ _
  | succ steps ih =>
    rw [blockPopulation,pair_exact _ _ _ bound]
    exact Nat.le_trans (ih (by omega) _ _ (merge_bound hw len xs bound)) (merge_sum _ _)

theorem blockPopulation_le (len steps : Nat) (xs : List Bool) :
    blockPopulation 1 len steps (digits 1 xs)≤xs.countP id := by
  have eq : digits 1 xs=blockDigits 1 (xs.map Bool.toNat) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [digits,List.map_cons,blockDigits,ih]
      exact (Nat.shiftLeft_add_eq_or_of_lt (Bool.toNat_lt a) _).symm
  have total : (xs.map Bool.toNat).sum=xs.countP id := by
    clear eq
    induction xs with
    | nil => rfl
    | cons a xs ih => cases a <;> simp [ih,Nat.add_comm]
  rw [eq,←total]
  apply block_sum_le (by decide)
  intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact Bool.toNat_lt b

end MMSConjecture.Packed
