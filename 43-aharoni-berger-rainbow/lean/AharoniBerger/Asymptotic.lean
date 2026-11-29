import AharoniBerger.Glue
import AharoniBerger.Reserve

namespace AharoniBerger.Solution

private def depth (q : Nat) := (4*(q+1)).log2+1
private def scale (q : Nat) := 2^(depth q)
private def block (q : Nat) := 8*(scale q * scale q)
private def start (q : Nat) :=
  q*block q + 2 + 6*(q*block q+1)*((q+1)*block q)^2

/-- An explicit threshold above which n + floor(n/q) slots suffice. -/
def asymptoticThreshold (q : Nat) := (q*block q)*(start q)

private theorem scale_room (u w t : Nat) :
    3*(2*(u*t))*(w*t)^2 = (6*u*w^2)*t^3 := by
  rw [Nat.mul_pow, Nat.pow_succ t 2]
  change 3*(2*(u*t))*(w^2*t^2) = (3*2*u*w^2)*(t^2*t)
  ac_rfl

set_option maxHeartbeats 800000 in
private theorem large_parameters (q n : Nat) (hq : 0 < q) (large : asymptoticThreshold q ≤ n) :
    let s := scale q
    let K := block q
    let t := n/(q*K)
    let m := ((q+1)*K)*t
    m ≤ n + n/q ∧ 3*(2*n)*m^2 < t^4 ∧ n < (t+1)*(t+2) ∧
      (∀ a : Nat, m ≤ (s*s)*a + 2*(s*s)*t → 2*t+1 ≤ a) ∧
      (∀ a : Nat, s*m ≤ s*a + 2*m + 2*s*t → n ≤ a) := by
  let s := scale q
  let K := block q
  let t := n/(q*K)
  let W := (q+1)*K
  change W*t ≤ n+n/q ∧ 3*(2*n)*(W*t)^2 < t^4 ∧ n < (t+1)*(t+2) ∧
    (∀ a : Nat, W*t ≤ (s*s)*a + 2*(s*s)*t → 2*t+1 ≤ a) ∧
    (∀ a : Nat, s*(W*t) ≤ s*a + 2*(W*t) + 2*s*t → n ≤ a)
  have scaleLower : 4*(q+1) ≤ s := Nat.le_of_lt ((Nat.log2_lt (n := 4*(q+1)) (by omega)).mp (Nat.lt_succ_self _))
  have positiveS : 0 < s := by omega
  have sqPos := Nat.mul_pos positiveS positiveS
  have Kdef : K = 8*(s*s) := rfl
  have positiveK : 0 < K := by omega
  have widthPos := Nat.mul_pos hq positiveK
  have beginBlock : start q ≤ t := (Nat.le_div_iff_mul_le widthPos).mpr
    (by rw [Nat.mul_comm (start q)]; exact large)
  change q*K + 2 + 6*(q*K+1)*W^2 ≤ t at beginBlock
  have tpos : 0 < t := by omega
  have left : q*K*t ≤ n := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
  have right : n ≤ (q*K+1)*t := by
    have lim := Nat.lt_mul_div_succ n widthPos
    change n < q*K*(t+1) at lim
    rw [Nat.mul_add,Nat.mul_one] at lim
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have Wdef : W = q*K+K := by simp [W,Nat.add_mul]
  have base (x : Nat) : x*(W*t) = x*(q*K*t) + x*(K*t) := by rw [Wdef,Nat.add_mul,Nat.mul_add]
  constructor
  · have div : K*t ≤ n/q := (Nat.le_div_iff_mul_le hq).mpr (by
      simpa only [Nat.mul_assoc,Nat.mul_comm _ q] using left)
    rw [Wdef,Nat.add_mul]
    omega
  constructor
  · calc
      3*(2*n)*(W*t)^2 ≤ 3*(2*((q*K+1)*t))*(W*t)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 2 right))
      _ = (6*(q*K+1)*W^2)*t^3 := scale_room _ _ _
      _ < t*t^3 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos tpos)
      _ = t^4 := Nat.pow_succ'.symm
  constructor
  · have hlow : q*K+1 ≤ t+1 := by omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans right (Nat.mul_le_mul_right t hlow))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  constructor
  · intro a h
    apply Classical.byContradiction
    intro ha
    have ha' : a ≤ 2*t := by omega
    have hm := Nat.mul_le_mul_left (s*s) ha'
    have byBlock : K*t ≤ W*t := Nat.mul_le_mul_right t (by omega)
    have heq : (s*s)*(2*t) = 2*(s*s)*t := by ac_rfl
    have low : 0 < (s*s)*t := Nat.mul_pos sqPos tpos
    rw [heq] at hm
    rw [Kdef,Nat.mul_assoc] at byBlock
    rw [Nat.mul_assoc 2 (s*s) t] at h hm
    omega
  · intro a h
    apply Classical.byContradiction
    intro fail
    have alt : s*a < s*n := Nat.mul_lt_mul_of_pos_left (by omega) positiveS
    have bnd := Nat.mul_le_mul_left s right
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add] at bnd
    have x : 4*(W*t) ≤ s*(K*t) := by
      have H := Nat.mul_le_mul_right (K*t) scaleLower
      calc
        4*(W*t) = (4*(q+1))*(K*t) := by dsimp [W]; ac_rfl
        _ ≤ _ := H
    have y : 6*(s*t) ≤ s*(K*t) := by
      have H := Nat.mul_le_mul_right (s*t) (show 6 ≤ K by omega)
      exact Nat.le_trans H (Nat.le_of_eq (by ac_rfl))
    rw [base] at h
    rw [Nat.mul_assoc 2] at h
    omega

/-- For every positive denominator, sufficiently large families have a full
rainbow matching with only floor(n/q) extra edges per colour. -/
theorem ab_asymptotic (q : Nat) (hq : 0 < q) (n : Nat) (large : asymptoticThreshold q ≤ n) :
    AharoniBergerAt n (n+n/q) := by
  obtain ⟨fits,room,deficiency,enoughIn,enoughOut⟩ := large_parameters q n hq large
  apply ab_mono fits
  intro L R F
  obtain ⟨l,r,counts⟩ := Reserve.exists_reserve_pow F (depth q) room
  exact rainbow_of_reservoir F _ deficiency l r
    (fun c => enoughOut _ (counts c).2) (fun c => enoughIn _ (counts c).1)

/-- An explicit additive constant makes each slope 1+1/q valid for all n. -/
theorem ab_all_slopes (q : Nat) (hq : 0 < q) (n : Nat) :
    AharoniBergerAt n (n+n/q+asymptoticThreshold q) := by
  by_cases large : asymptoticThreshold q ≤ n
  · exact ab_mono (by omega) (ab_asymptotic q hq n large)
  · apply ab_greedy
    have hsum := Nat.add_le_add (Nat.le_add_right n (n/q))
      (Nat.le_of_lt (Nat.lt_of_not_ge large))
    exact Nat.le_trans (by omega : 2*n-1 ≤ n+n) hsum

end AharoniBerger.Solution
