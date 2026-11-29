import RadoNumbers.Conjectures

namespace RadoNumbers

private theorem bezout (a b : Nat) :
    ∃ s t : Int, (a : Int) * s + (b : Int) * t = (a.gcd b : Nat) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases h : a = 0
    · subst a
      exact ⟨0, 1, by simp⟩
    obtain ⟨s,t,hs⟩ := ih (b % a) (Nat.mod_lt _ (by omega)) a
    have hd := congrArg Int.ofNat (Nat.mod_add_div b a)
    change ((b % a + a * (b/a) : Nat) : Int) = (b : Int) at hd
    simp only [Int.natCast_add, Int.natCast_mul] at hd
    exact ⟨t - (b / a : Nat) * s, s, by rw [Nat.gcd_rec]; grind⟩

/-- Two-colour the reduced interval. The inverse of a modulo b gives the
unique residue r with n congruent to a*r modulo b. -/
private def baseColor (a b inv n : Int) : Fin 3 :=
  let r := (inv*n) % b
  if r = 0 then (if 2*n < a*b then 1 else 2)
  else if n < a*r ∨ (n = a*r ∧ a ≤ r) then 1 else 2

private theorem base_nonzero (a b inv n : Int) : baseColor a b inv n ≠ 0 := by
  simp only [baseColor]
  split <;> split <;> decide

private theorem base_avoids {a b inv t x y u : Int}
    (hb : 0 < b) (hba : b < 2*a)
    (hi : a*inv + b*t = 1) (hu : 0 < u) (hub : u < b)
    (hs : x+y = b*u) :
    ¬ (baseColor a b inv x = baseColor a b inv y ∧
       baseColor a b inv y = baseColor a b inv (a*u)) := by
  let r := (inv*x) % b
  let s := (inv*y) % b
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrb : r < b := Int.emod_lt_of_pos _ hb
  have hsn : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hsb : s < b := Int.emod_lt_of_pos _ hb
  have hsum : (r+s) % b = 0 := by
    rw [Int.add_emod (inv*x) (inv*y) b |>.symm]
    have h : inv*x + inv*y = b*(inv*u) := by grind
    rw [h, Int.mul_emod_right]
  have hcases : (r = 0 ∧ s = 0) ∨ (0 < r ∧ 0 < s ∧ r+s = b) := by
    have hd := Int.dvd_iff_emod_eq_zero.mpr hsum
    obtain ⟨k,hk⟩ := hd
    by_cases h : k ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hb)
      simp at this
      omega
    by_cases h' : k = 1
    · subst k
      simp at hk
      omega
    have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (Int.le_of_lt hb)
    omega
  have hru : (inv*(a*u)) % b = u := by
    have h : inv*(a*u) = u+b*(-t*u) := by grind
    rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hub]
  have hout : baseColor a b inv (a*u) = if a ≤ u then 1 else 2 := by
    simp [baseColor, hru, Int.ne_of_gt hu]
  have hsmall : x+y < a*b → u < a := by
    intro h
    apply Int.lt_of_mul_lt_mul_left (a := b) _ (by omega)
    rw [← hs, Int.mul_comm b a]
    exact h
  have hlarge : a*b ≤ x+y → a ≤ u := by
    intro h
    apply Int.le_of_mul_le_mul_left (a := b) _ hb
    rw [← hs, Int.mul_comm b a]
    exact h
  intro ⟨hxy,hyu⟩
  rw [hout] at hyu
  change (if r = 0 then (if 2*x < a*b then 1 else 2) else
      if x < a*r ∨ x = a*r ∧ a ≤ r then 1 else 2 : Fin 3) = _ at hxy
  change _ = (if s = 0 then (if 2*y < a*b then 1 else 2) else
      if y < a*s ∨ y = a*s ∧ a ≤ s then 1 else 2 : Fin 3) at hxy
  change (if s = 0 then (if 2*y < a*b then 1 else 2) else
      if y < a*s ∨ y = a*s ∧ a ≤ s then 1 else 2 : Fin 3) = _ at hyu
  rcases hcases with ⟨hr0,hs0⟩ | ⟨hrp,hsp,hrs⟩
  · simp only [hr0,hs0,ite_true] at hxy hyu
    split at hxy <;> split at hxy <;> split at hyu <;> split at hyu <;>
      first | contradiction | (exfalso; first | exact (by omega : ¬ u < a) (hsmall (by omega))
                                              | exact (by omega : ¬ a ≤ u) (hlarge (by omega)))
  · have hab : a*r+a*s = a*b := by rw [← Int.mul_add, hrs]
    simp only [Int.ne_of_gt hrp, Int.ne_of_gt hsp, ite_false] at hxy hyu
    by_cases hx : x < a*r ∨ x = a*r ∧ a ≤ r <;>
      by_cases hy : y < a*s ∨ y = a*s ∧ a ≤ s <;>
      by_cases hz : a ≤ u <;> simp [hx,hy,hz] at hxy hyu
    all_goals first | contradiction | (apply (show ¬ u < a by omega); apply hsmall; omega) |
      (apply (show ¬ a ≤ u by omega); apply hlarge; omega)


private def lowerColor (a b : Nat) (inv : Int) (n : Nat) : Fin 3 :=
  if a*a ∣ n then baseColor a b inv (n / (a*a) : Nat)
  else if a ∣ n then 0
  else if 2*(n%a) < a then 1 else 2

private theorem green_iff (a b : Nat) (inv : Int) (n : Nat) :
    lowerColor a b inv n = 0 ↔ a ∣ n ∧ ¬ a*a ∣ n := by
  by_cases hs : a*a ∣ n
  · simp [lowerColor,hs,base_nonzero]
  by_cases h : a ∣ n
  · simp [lowerColor,hs,h]
  simp [lowerColor,hs,h]
  split <;> decide

private theorem residue_separation {a x y : Nat} (ha : 0 < a) (hodd : a % 2 = 1)
    (hx : ¬ a ∣ x) (hy : ¬ a ∣ y) (hs : a ∣ x+y) :
    ¬ ((2*(x%a) < a) ↔ (2*(y%a) < a)) := by
  have hr := Nat.mod_lt x ha
  have hq := Nat.mod_lt y ha
  have hrp : x%a ≠ 0 := fun h => hx (Nat.dvd_of_mod_eq_zero h)
  have hqp : y%a ≠ 0 := fun h => hy (Nat.dvd_of_mod_eq_zero h)
  have hs' := Nat.mod_eq_zero_of_dvd hs
  rw [Nat.add_mod] at hs'
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hs'
  have heq : x%a + y%a = a := by
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      cases k with
      | zero => simpa using hk
      | succ k =>
        have := Nat.mul_le_mul_left a (show 2 ≤ k+1+1 by omega)
        omega
  omega

/-- The full two-parameter lower bound of Ahmed–Zaman–Bright Conjecture 1.2. -/
theorem conjecture_1_2_lower : Conjecture_1_2_Lower := by
  intro a b hcop hodd ha hab hba
  have hap : 0 < a := by omega
  have hbp : 0 < b := by omega
  have hsq : 0 < a*a := Nat.mul_pos hap hap
  have hcub : 0 < a^3 := Nat.pow_pos hap
  obtain ⟨inv,t,hi⟩ := bezout a b
  rw [hcop] at hi
  refine ⟨Nat.mul_pos hcub hbp,lowerColor a b inv,?_⟩
  rintro ⟨x,y,z,hx1,_,hy1,_,hz1,hzN,heq,hxy,hyz⟩
  rw [← Nat.mul_add] at heq
  have hc : a.Coprime b := hcop
  obtain ⟨u,rfl⟩ := hc.dvd_of_dvd_mul_left (heq ▸ Nat.dvd_mul_right a (x+y))
  have hsum : x+y = b*u := Nat.mul_left_cancel hap (by grind)
  have hzdiv := Nat.dvd_mul_right a u
  have hsdiv : a*a ∣ a*u := by
    apply Classical.byContradiction
    intro h
    have hz0 := (green_iff a b inv (a*u)).mpr ⟨hzdiv,h⟩
    have hxdiv := ((green_iff a b inv x).mp (hxy.trans (hyz.trans hz0))).1
    have hydiv := ((green_iff a b inv y).mp (hyz.trans hz0)).1
    have hudiv := hc.dvd_of_dvd_mul_left (hsum ▸ Nat.dvd_add hxdiv hydiv)
    obtain ⟨v,rfl⟩ := hudiv
    exact h ⟨v,by grind⟩
  obtain ⟨w,hw⟩ := hsdiv
  have huw : u = a*w := Nat.mul_left_cancel hap (by grind)
  have hws : a ∣ x+y := ⟨b*w, by grind⟩
  have hzm : lowerColor a b inv (a*u) ≠ 0 := by simp [lowerColor,show a*a ∣ a*u from ⟨w,hw⟩,base_nonzero]
  have hxd : a ∣ x := by
    apply Classical.byContradiction
    intro hx
    have hy : ¬ a ∣ y := fun h => hx ((Nat.dvd_add_iff_left h).mpr hws)
    have hxx : ¬ a*a ∣ x := fun h => hx (Nat.dvd_trans (Nat.dvd_mul_right a a) h)
    have hyy : ¬ a*a ∣ y := fun h => hy (Nat.dvd_trans (Nat.dvd_mul_right a a) h)
    have hsep := residue_separation hap hodd hx hy hws
    by_cases h : 2*(x%a) < a <;> by_cases h' : 2*(y%a) < a <;>
      simp [lowerColor,hx,hy,hxx,hyy,h,h'] at hxy hsep
  have hyd := (Nat.dvd_add_iff_right hxd).mpr hws
  have hxx : a*a ∣ x := by
    apply Classical.byContradiction
    intro h
    exact hzm ((hxy.trans hyz).symm.trans ((green_iff a b inv x).mpr ⟨hxd,h⟩))
  have hyy : a*a ∣ y := by
    apply Classical.byContradiction
    intro h
    exact hzm (hyz.symm.trans ((green_iff a b inv y).mpr ⟨hyd,h⟩))
  obtain ⟨X,hX⟩ := hxx
  obtain ⟨Y,hY⟩ := hyy
  have hscaled : a*(X+Y) = b*w := Nat.mul_left_cancel hap (by grind)
  obtain ⟨U,hU⟩ := hc.dvd_of_dvd_mul_left (hscaled ▸ Nat.dvd_mul_right a (X+Y))
  have hsum' : X+Y = b*U := Nat.mul_left_cancel hap (by grind)
  have hzform : a*u = a^3*U := by grind
  have hUpos : 0 < U := by cases U <;> simp_all
  have hUb : U < b := by
    apply Nat.lt_of_mul_lt_mul_left (a := a^3)
    omega
  have hcx : lowerColor a b inv x = baseColor a b inv X := by
    simp [lowerColor,hX,Nat.dvd_mul_right,Nat.mul_div_cancel_left _ hsq]
  have hcy : lowerColor a b inv y = baseColor a b inv Y := by
    simp [lowerColor,hY,Nat.dvd_mul_right,Nat.mul_div_cancel_left _ hsq]
  have hcz : lowerColor a b inv (a*u) = baseColor a b inv (a*U) := by
    rw [hw,hU]
    simp [lowerColor,Nat.dvd_mul_right,Nat.mul_div_cancel_left _ hsq,Int.natCast_mul]
  rw [hcx,hcy] at hxy
  rw [hcy,hcz] at hyz
  apply base_avoids (x := (X : Int)) (y := (Y : Int)) (t := t) (by omega : 0 < (b : Int)) (by omega) hi (by omega : 0 < (U : Int)) (by omega)
  · rw [← Int.natCast_add, ← Int.natCast_mul, hsum']
  · exact ⟨hxy,hyz⟩

end RadoNumbers
