import MMSConjecture.Deletion
namespace MMSConjecture

private abbrev chooseZ (n r : Nat) : Int := binom n r

private theorem pascal (a j : Nat) : chooseZ (a+1) (j+1)=chooseZ a j+chooseZ a (j+1) := by
  simp [chooseZ,binom]

private theorem linear_loss (a d j : Nat) :
    chooseZ (a+d) (j+1) - (d:Int)*chooseZ (a+d-1) j ≤ chooseZ a (j+1) := by
  have h := binom_loss a (a+d) j (by omega)
  rw [show a+d-a=d by omega] at h
  have hh : chooseZ (a+d) (j+1) ≤ chooseZ a (j+1)+(d:Int)*chooseZ (a+d-1) j := by exact_mod_cast h
  omega

private theorem quadratic_upper (a d j : Nat) :
    2*chooseZ a (j+2) ≤ 2*chooseZ (a+d) (j+2) -
    2*(d:Int)*chooseZ (a+d-1) (j+1) + (d:Int)*(d-1:Int)*chooseZ (a+d-2) j := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have h := ih (a+1)
    have hl := linear_loss a d j
    rw [pascal a (j+1)] at h
    simp only [show a+1+d=a+(d+1) by omega] at h
    rw [show a+(d+1)-1=a+d by omega,show a+(d+1)-2=a+d-1 by omega] at *
    simp only [Int.natCast_succ]
    grind only

private theorem cubic_lower (a d j : Nat) :
    6*chooseZ (a+d) (j+3) - 6*(d:Int)*chooseZ (a+d-1) (j+2) +
    3*(d:Int)*(d-1:Int)*chooseZ (a+d-2) (j+1) -
    (d:Int)*(d-1:Int)*(d-2:Int)*chooseZ (a+d-3) j ≤ 6*chooseZ a (j+3) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have h := ih (a+1)
    have hu := quadratic_upper a d j
    rw [pascal a (j+2)] at h
    simp only [show a+1+d=a+(d+1) by omega] at h
    simp only [show a+(d+1)-1=a+d by omega,show a+(d+1)-2=a+d-1 by omega,
      show a+(d+1)-3=a+d-2 by omega,Int.natCast_succ] at *
    grind only

private theorem incidence_ratio (a j : Nat) (h : j ≤ a) :
    (a+1:Int)*chooseZ a j = (j+1:Int)*chooseZ (a+1) (j+1) := by
  have hh := binom_ratio a j
  rw [pascal]
  have he : ((a-j:Nat):Int) = (a:Int)-j := by omega
  have h' : (j+1:Int)*chooseZ a (j+1) = ((a-j:Nat):Int)*chooseZ a j := by exact_mod_cast hh
  rw [he] at h'; grind only

-- Polynomial certificates after translating the domain to the nonnegative quadrant.
private theorem scaled_coefficients (k u : Int) (hk : 4 ≤ k) (hu : 149*k*k ≤ u+25) :
    1250*(2*k-3)*(k-3) ≤ 17*(u-50) ∧
    175*(300*(u-25)*(2*k-1)-3325*(2*k-1)*(2*k-2)*(k-2))*(k-1) ≤
      600*(u-25*k+25)*(u-25) ∧
    875*(6*(2*k-1)*(u-25)-125*k*(k-1)*(k-2))*(k-1) ≤ 66*u*(u-25) := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : Int, 0 ≤ x ∧ k=x+4 := ⟨k-4,by omega,by omega⟩
  obtain ⟨y,hy,rfl⟩ : ∃ y : Int, 0 ≤ y ∧ u=149*(x+4)*(x+4)-25+y :=
    ⟨u+25-149*(x+4)*(x+4),by omega,by omega⟩
  have hxx := Int.mul_nonneg hx hx
  have hxxx := Int.mul_nonneg hxx hx
  have hxxxx := Int.mul_nonneg hxxx hx
  have hxy := Int.mul_nonneg hx hy
  have hxxy := Int.mul_nonneg hxx hy
  have hyy := Int.mul_nonneg hy hy
  grind only

private theorem coefficients (k b : Int) (hk : 4 ≤ k) (hb : 149*k*k ≤ 25*(b+1)) :
    50*(2*k-3)*(k-3) ≤ 17*(b-2) ∧
    7*(300*(b-1)*(2*k-1)-133*(2*k-1)*(2*k-2)*(k-2))*(k-1) ≤ 600*(b-k+1)*(b-1) ∧
    35*(6*(2*k-1)*(b-1)-5*k*(k-1)*(k-2))*(k-1) ≤ 66*b*(b-1) := by
  obtain ⟨h₁,h₂,h₃⟩ := scaled_coefficients k (25*b) hk (by omega)
  grind only

private theorem budget_arith (k b T H E F L D V X : Int)
    (hk : 4 ≤ k) (hb : 149*k*k ≤ 25*(b+1)) (hE : 0 ≤ E) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hr₁ : b*E=(k-1)*T) (hr₂ : (b-1)*F=(k-2)*E) (hr₃ : (b-2)*L=(k-3)*F)
    (hH : T=H+E)
    (hD : 6*T-6*(2*k-1)*E+3*(2*k-1)*(2*k-2)*F-(2*k-1)*(2*k-2)*(2*k-3)*L ≤ 6*D)
    (hV : T-(k-1)*E ≤ V)
    (hX : 2*X ≤ 2*E-2*(k-1)*F+(k-1)*(k-2)*L) :
    7*(T-D) ≤ 2*H ∧ 24*T ≤ 35*(V-k*X) := by
  obtain ⟨h₁,h₂,h₃⟩ := coefficients k b hk hb
  have hbp : 0 < b-2 := by
    have := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ k by omega); grind only
  have hsmall : 50*(2*k-3)*L ≤ 17*F := by
    have h := Int.mul_le_mul_of_nonneg_right h₁ hF
    apply Int.le_of_mul_le_mul_left (a:=b-2) _ hbp
    have he : (b-2)*(50*(2*k-3)*L) = 50*(2*k-3)*((b-2)*L) := by ac_rfl
    rw [he,hr₃]; simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h
  have hpair := Int.mul_le_mul_of_nonneg_left hsmall
    (Int.mul_nonneg (show 0 ≤ 2*k-1 by omega) (show 0 ≤ 2*k-2 by omega))
  have hloss : 300*(T-D) ≤ 300*(2*k-1)*E-133*(2*k-1)*(2*k-2)*F := by grind only
  have hsmall' : 3*(k-2)*L ≤ F := by
    have := Int.mul_le_mul_of_nonneg_right (show 51*(k-2) ≤ 50*(2*k-3) by omega) hL
    grind only
  have hh := Int.mul_le_mul_of_nonneg_left hsmall' (show 0 ≤ k-1 by omega)
  have hx : 6*X ≤ 6*E-5*(k-1)*F := by grind only
  have hx' := Int.mul_le_mul_of_nonneg_left hx (show 0 ≤ k by omega)
  have hs : 6*(T-(V-k*X)) ≤ 6*(2*k-1)*E-5*k*(k-1)*F := by grind only
  have hp : 0 < (b-1)*(k-1) := Int.mul_pos (by omega) (by omega)
  have hH' : (b-k+1)*E=(k-1)*H := by grind only
  constructor
  · have hc := Int.mul_le_mul_of_nonneg_right h₂ hE
    have eqL := congrArg (fun z => 931*(2*k-1)*(2*k-2)*(k-1)*z) hr₂
    have eqR := congrArg (fun z => 600*(b-1)*z) hH'
    have bound : 7*(300*(2*k-1)*E-133*(2*k-1)*(2*k-2)*F) ≤ 600*H := by
      apply Int.le_of_mul_le_mul_left _ hp
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul] at hc eqL eqR ⊢
      grind only
    omega
  · have hc := Int.mul_le_mul_of_nonneg_right h₃ hE
    have eqL := congrArg (fun z => 175*k*(k-1)*(k-1)*z) hr₂
    have eqR := congrArg (fun z => 66*(b-1)*z) hr₁
    have bound : 35*(6*(2*k-1)*E-5*k*(k-1)*F) ≤ 66*T := by
      apply Int.le_of_mul_le_mul_left _ hp
      grind only
    omega

/-- Uniform first-moment and deletion budgets used at the coefficient six. -/
theorem quadratic_binomial_budgets {n k : Nat} (hk : 4 ≤ k) (hn : 149*k*k ≤ 25*n) :
    7*((binom (n-1) (k-1):Int)-binom (n-2*k) (k-1)) ≤ 2*(binom (n-2) (k-1):Int) ∧
    24*(binom (n-1) (k-1):Int) ≤
      35*((binom (n-k) (k-1):Int)-(k:Int)*binom (n-k-1) (k-2)) := by
  obtain ⟨s,rfl⟩ : ∃ s, k=s+4 := ⟨k-4,by omega⟩
  let k := s+4
  have hlarge : 3*k ≤ n := by dsimp [k]; grind only
  have hk₁ : k-1=s+3 := by rfl
  have hk₂ : k-2=s+2 := by rfl
  have hz₁ : ((n-1:Nat):Int)=(n:Int)-1 := by omega
  have hz₂ : ((n-2:Nat):Int)=(n:Int)-2 := by omega
  have hz₃ : ((n-3:Nat):Int)=(n:Int)-3 := by omega
  let T := chooseZ (n-1) (s+3)
  let H := chooseZ (n-2) (s+3)
  let E := chooseZ (n-2) (s+2)
  let F := chooseZ (n-3) (s+1)
  let L := chooseZ (n-4) s
  let D := chooseZ (n-2*k) (s+3)
  let V := chooseZ (n-k) (s+3)
  let X := chooseZ (n-k-1) (s+2)
  change 7*(T-D) ≤ 2*H ∧ 24*T ≤ 35*(V-(k:Int)*X)
  have h₁ := incidence_ratio (n-2) (s+2) (by dsimp [k] at hlarge; omega)
  have h₂ := incidence_ratio (n-3) (s+1) (by dsimp [k] at hlarge; omega)
  have h₃ := incidence_ratio (n-4) s (by dsimp [k] at hlarge; omega)
  have hp := pascal (n-2) (s+2)
  have hd := cubic_lower (n-2*k) (2*k-1) s
  have hv := linear_loss (n-k) (k-1) (s+2)
  have hx := quadratic_upper (n-k-1) (k-1) s
  rw [show n-2*k+(2*k-1)=n-1 by omega] at hd
  rw [show n-k+(k-1)=n-1 by omega] at hv
  rw [show n-k-1+(k-1)=n-2 by omega] at hx
  simp only [show n-2+1=n-1 by omega,show n-3+1=n-2 by omega,show n-4+1=n-3 by omega,
    show n-1-1=n-2 by omega,show n-1-2=n-3 by omega,show n-1-3=n-4 by omega,
    show n-2-1=n-3 by omega,show n-2-2=n-4 by omega] at *
  have hzi : ((2*k-1:Nat):Int)=2*(k:Int)-1 := by omega
  have hzr : ((k-1:Nat):Int)=(k:Int)-1 := by omega
  rw [hzi] at hd
  rw [hzr] at hv hx
  apply budget_arith (k:Int) ((n:Int)-1) T H E F L D V X (by omega) (by rw [Int.sub_add_cancel]; exact_mod_cast hn)
    (by dsimp [E,chooseZ]; omega) (by dsimp [F,chooseZ]; omega) (by dsimp [L,chooseZ]; omega)
  · dsimp [k,T,E]; rw [hz₂] at h₁; grind only
  · dsimp [k,E,F]; rw [hz₃] at h₂; grind only
  · dsimp [k,F,L]; rw [show ((n-4:Nat):Int)=(n:Int)-4 by omega] at h₃; grind only
  · exact hp.trans (Int.add_comm _ _)
  · dsimp [D,T,E,F,L]; grind only
  · exact hv
  · simpa only [show (k:Int)-1-1=(k:Int)-2 by omega] using hx


-- Six times the falling-factorial denominator and the cubic Bonferroni numerator.
private def den (n : Int) := 6*(n-1)*(n-2)*(n-3)
private def num (n k m : Int) := den n - 6*m*(k-1)*(n-2)*(n-3) +
  3*m*(m-1)*(k-1)*(k-2)*(n-3) - m*(m-1)*(m-2)*(k-1)*(k-2)*(k-3)
local macro "polynomial_nonneg" x:ident y:ident : tactic =>
  `(tactic| (
  have h20 := Int.mul_nonneg $x $x
  have h30 := Int.mul_nonneg h20 $x
  have h40 := Int.mul_nonneg h30 $x
  have h50 := Int.mul_nonneg h40 $x
  have h60 := Int.mul_nonneg h50 $x
  have h70 := Int.mul_nonneg h60 $x
  have h80 := Int.mul_nonneg h70 $x
  have h90 := Int.mul_nonneg h80 $x
  have h11 := Int.mul_nonneg $y $x
  have h21 := Int.mul_nonneg h11 $x
  have h31 := Int.mul_nonneg h21 $x
  have h41 := Int.mul_nonneg h31 $x
  have h51 := Int.mul_nonneg h41 $x
  have h61 := Int.mul_nonneg h51 $x
  have h71 := Int.mul_nonneg h61 $x
  have h02 := Int.mul_nonneg $y $y
  have h12 := Int.mul_nonneg h02 $x
  have h22 := Int.mul_nonneg h12 $x
  have h32 := Int.mul_nonneg h22 $x
  have h42 := Int.mul_nonneg h32 $x
  have h52 := Int.mul_nonneg h42 $x
  have h03 := Int.mul_nonneg h02 $y
  have h13 := Int.mul_nonneg h03 $x
  have h23 := Int.mul_nonneg h13 $x
  have h33 := Int.mul_nonneg h23 $x
  have h04 := Int.mul_nonneg h03 $y
  have h14 := Int.mul_nonneg h04 $x
  grind only ))

private def adj (n k : Int) := 1000*k*(n-k) -
  (1000*k*k-(705*k+270)*(k-1))*(k-1)

private theorem cert (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let k := x+4
    let u := 19*k*k+y
    let d := 6*(u-5)*(u-10)*(u-15)
    let p := fun m => d - 30*m*(k-1)*(u-10)*(u-15) +
      75*m*(m-1)*(k-1)*(k-2)*(u-15) - 125*m*(m-1)*(m-2)*(k-1)*(k-2)*(k-3)
    let a := 1000*k*(u-5*k)-5*(1000*k*k-(705*k+270)*(k-1))*(k-1)
    (587*k+370)*d ≤ 1000*k*p (2*k-1) ∧
    (705*k+270)*d*(u-5*k) ≤ a*p (k-1) ∧ 0 ≤ a := by
  dsimp only
  polynomial_nonneg hx hy

private theorem polys (n k : Int) (hk : 4 ≤ k) (hn : 19*k*k ≤ 5*n) :
    (587*k+370)*den n ≤ 1000*k*num n k (2*k-1) ∧
    (705*k+270)*den n*(n-k) ≤ adj n k*num n k (k-1) ∧ 0 ≤ adj n k := by
  have hc := cert (k-4) (5*n-19*k*k) (by omega) (by omega)
  dsimp only at hc
  unfold adj num den
  grind only

private def adjSeven (n k : Int) := 1000*k*(n-k) -
  (1000*k*k-(680*k+270)*(k-1))*(k-1)

private theorem certSeven (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let k := x+4
    let u := 7*k*k+y
    let d := 6*(u-2)*(u-4)*(u-6)
    let p := fun m => d - 12*m*(k-1)*(u-4)*(u-6) +
      12*m*(m-1)*(k-1)*(k-2)*(u-6) - 8*m*(m-1)*(m-2)*(k-1)*(k-2)*(k-3)
    let a := 1000*k*(u-2*k)-2*(1000*k*k-(680*k+270)*(k-1))*(k-1)
    (560*k+340)*d ≤ 1000*k*p (2*k-1) ∧
    (680*k+270)*d*(u-2*k) ≤ a*p (k-1) ∧ 0 ≤ a ∧ 3*d ≤ 4*p (k-1) := by
  dsimp only
  polynomial_nonneg hx hy

private theorem polysSeven (n k : Int) (hk : 4 ≤ k) (hn : 7*k*k ≤ 2*n) :
    (560*k+340)*den n ≤ 1000*k*num n k (2*k-1) ∧
    (680*k+270)*den n*(n-k) ≤ adjSeven n k*num n k (k-1) ∧ 0 ≤ adjSeven n k ∧ 3*den n ≤ 4*num n k (k-1) := by
  have hc := certSeven (k-4) (2*n-7*k*k) (by omega) (by omega)
  dsimp only at hc
  unfold adjSeven num den
  grind only

private theorem numerator_bound (n k m T E F L A : Int) (hn : 3 < n)
    (h₁ : (n-1)*E=(k-1)*T) (h₂ : (n-2)*F=(k-2)*E) (h₃ : (n-3)*L=(k-3)*F)
    (ha : 6*T-6*m*E+3*m*(m-1)*F-m*(m-1)*(m-2)*L ≤ 6*A) :
    num n k m*T ≤ den n*A := by
  have he := congrArg (fun z => 6*m*(n-2)*(n-3)*z) h₁
  have hf' : (n-1)*(n-2)*F=(k-1)*(k-2)*T := by
    have := congrArg (fun z => (n-1)*z) h₂
    have := congrArg (fun z => (k-2)*z) h₁
    grind only
  have hf := congrArg (fun z => 3*m*(m-1)*(n-3)*z) hf'
  have hl' : (n-1)*(n-2)*(n-3)*L=(k-1)*(k-2)*(k-3)*T := by
    have := congrArg (fun z => (n-1)*(n-2)*z) h₃
    have := congrArg (fun z => (k-3)*z) hf'
    grind only
  have hl := congrArg (fun z => m*(m-1)*(m-2)*z) hl'
  have := Int.mul_le_mul_of_nonneg_left ha
    (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n-2 by omega)) (show 0 ≤ n-3 by omega))
  unfold num den
  grind only

private theorem budgets_arith (n k T D V X : Int) (hk : 4 ≤ k) (hn : 19*k*k ≤ 5*n)
    (hT : 0 ≤ T) (hD : num n k (2*k-1)*T ≤ den n*D)
    (hV : num n k (k-1)*T ≤ den n*V) (hX : (n-k)*X=(k-1)*V) :
    (587*k+370)*T ≤ 1000*k*D ∧
    (705*k+270)*(T-(k-1)*X) ≤ 1000*k*(V-k*X) := by
  obtain ⟨hd,hv,ha⟩ := polys n k hk hn
  have hnk : k < n := by
    have := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ k by omega)
    grind only
  have hden : 0 < den n := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  constructor
  · have := Int.mul_le_mul_of_nonneg_right hd hT
    have := Int.mul_le_mul_of_nonneg_left hD (show 0 ≤ 1000*k by omega)
    apply Int.le_of_mul_le_mul_left (a:=den n) _ hden
    grind only
  · have := Int.mul_le_mul_of_nonneg_right hv hT
    have := Int.mul_le_mul_of_nonneg_left hV ha
    have he := congrArg (fun z => den n*(1000*k*k-(705*k+270)*(k-1))*z) hX
    apply Int.le_of_mul_le_mul_left (a:=den n*(n-k)) _ (Int.mul_pos hden (by omega))
    unfold adj at *
    grind only

private theorem quadratic_prefix_data {n k : Nat} (hk : 4 ≤ k) (hn : 3*k ≤ n) :
    let T : Int := binom (n-1) (k-1)
    let D : Int := binom (n-2*k) (k-1)
    let V : Int := binom (n-k) (k-1)
    let X : Int := binom (n-k-1) (k-2)
    num n k (2*(k:Int)-1)*T ≤ den n*D ∧ num n k ((k:Int)-1)*T ≤ den n*V ∧
    ((n:Int)-k)*X=((k:Int)-1)*V := by
  obtain ⟨s,rfl⟩ : ∃ s, k=s+4 := ⟨k-4,by omega⟩
  let k := s+4
  have hlarge : 3*k ≤ n := by dsimp [k]; grind only
  let T := chooseZ (n-1) (s+3)
  let E := chooseZ (n-2) (s+2)
  let F := chooseZ (n-3) (s+1)
  let L := chooseZ (n-4) s
  have bound (m : Nat) (hm : m ≤ n-1) :
      num n k m*T ≤ den n*chooseZ (n-1-m) (s+3) := by
    have hb := cubic_lower (n-1-m) m s
    rw [show n-1-m+m=n-1 by omega] at hb
    have h₁ := incidence_ratio (n-2) (s+2) (by dsimp [k] at hlarge; omega)
    have h₂ := incidence_ratio (n-3) (s+1) (by dsimp [k] at hlarge; omega)
    have h₃ := incidence_ratio (n-4) s (by dsimp [k] at hlarge; omega)
    simp only [show n-2+1=n-1 by omega,show n-3+1=n-2 by omega,show n-4+1=n-3 by omega,
      show n-1-1=n-2 by omega,show n-1-2=n-3 by omega,show n-1-3=n-4 by omega] at *
    apply numerator_bound _ _ _ _ E F L _ (by dsimp [k] at hlarge; omega) _ _ _ hb
    · rw [show ((n-2:Nat):Int)=(n:Int)-2 by omega] at h₁
      dsimp [T,E,k]; grind only
    · rw [show ((n-3:Nat):Int)=(n:Int)-3 by omega] at h₂
      dsimp [E,F,k]; grind only
    · rw [show ((n-4:Nat):Int)=(n:Int)-4 by omega] at h₃
      dsimp [F,L,k]; grind only
  have hd := bound (2*k-1) (by omega)
  have hv := bound (k-1) (by omega)
  rw [show n-1-(2*k-1)=n-2*k by dsimp [k]; omega,show ((2*k-1:Nat):Int)=2*(k:Int)-1 by omega] at hd
  rw [show n-1-(k-1)=n-k by dsimp [k]; omega,show ((k-1:Nat):Int)=(k:Int)-1 by dsimp [k]; omega] at hv
  have hinc := incidence_ratio (n-k-1) (s+2) (by dsimp [k] at hlarge ⊢; omega)
  rw [show n-k-1+1=n-k by dsimp [k] at hlarge ⊢; omega] at hinc
  refine ⟨hd,hv,?_⟩
  rw [show ((n-k-1:Nat):Int)=(n:Int)-k-1 by omega] at hinc
  dsimp only [k] at *
  grind only [= Int.natCast_add]

/-- Cubic Bonferroni estimates for two nested prefixes, with the multi-hit count reserved. -/
theorem quadratic_split_budgets {n k : Nat} (hk : 4 ≤ k) (hn : 19*k*k ≤ 5*n) :
    let T : Int := binom (n-1) (k-1)
    let D : Int := binom (n-2*k) (k-1)
    let V : Int := binom (n-k) (k-1)
    let X : Int := binom (n-k-1) (k-2)
    (587*(k:Int)+370)*T ≤ 1000*(k:Int)*D ∧
    (705*(k:Int)+270)*(T-((k:Int)-1)*X) ≤ 1000*(k:Int)*(V-(k:Int)*X) := by
  have hGrouped := hn
  rw [Nat.mul_assoc] at hGrouped
  have hkk := Nat.mul_le_mul_right k hk
  obtain ⟨hd,hv,hx⟩ := quadratic_prefix_data hk (by omega : 3*k ≤ n)
  exact budgets_arith n k _ _ _ _ (by omega) (by exact_mod_cast hn) (by omega) hd hv hx

theorem quadratic_singleton_budgets {n k : Nat} (hk : 4 ≤ k) (hn : 7*k*k ≤ 2*n) :
    let T : Int := binom (n-1) (k-1)
    let D : Int := binom (n-2*k) (k-1)
    let V : Int := binom (n-k) (k-1)
    let X : Int := binom (n-k-1) (k-2)
    (560*(k:Int)+340)*T ≤ 1000*(k:Int)*D ∧
    (680*(k:Int)+270)*(T-((k:Int)-1)*X) ≤ 1000*(k:Int)*(V-(k:Int)*X) ∧
    3*T ≤ 4*V ∧ 7*(k:Int)*X ≤ 2*V := by
  have hGrouped := hn
  rw [Nat.mul_assoc] at hGrouped
  have hkk := Nat.mul_le_mul_right k hk
  obtain ⟨hd,hv,hx⟩ := quadratic_prefix_data hk (by omega : 3*k ≤ n)
  obtain ⟨pd,pv,pa,ps⟩ := polysSeven n k (by omega) (by exact_mod_cast hn)
  let T : Int := binom (n-1) (k-1)
  let V : Int := binom (n-k) (k-1)
  let X : Int := binom (n-k-1) (k-2)
  have hn' : 7*(k:Int)*k ≤ 2*n := by exact_mod_cast hn
  have hnk : 3*(k:Int) ≤ n := by exact_mod_cast (show 3*k ≤ n by omega)
  have hden : 0 < den n := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hT : 0 ≤ T := by dsimp [T]; omega
  refine ⟨?_,?_,?_,?_⟩
  · have := Int.mul_le_mul_of_nonneg_right pd hT
    have := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ 1000*(k:Int) by omega)
    apply Int.le_of_mul_le_mul_left (a:=den n) _ hden
    dsimp [T] at *; grind only
  · have := Int.mul_le_mul_of_nonneg_right pv hT
    have := Int.mul_le_mul_of_nonneg_left hv pa
    have he := congrArg (fun z => den n*(1000*(k:Int)*k-(680*k+270)*((k:Int)-1))*z) hx
    apply Int.le_of_mul_le_mul_left (a:=den n*((n:Int)-k)) _ (Int.mul_pos hden (by omega))
    unfold adjSeven at *; dsimp [T] at *; grind only
  · have := Int.mul_le_mul_of_nonneg_right ps hT
    apply Int.le_of_mul_le_mul_left (a:=den n) _ hden
    dsimp [T] at *; grind only
  · change 7*(k:Int)*X ≤ 2*V
    change ((n:Int)-k)*X=((k:Int)-1)*V at hx
    have := Int.mul_le_mul_of_nonneg_right hn' (show 0 ≤ X by dsimp [X]; omega)
    have := congrArg (fun z => 7*(k:Int)*z) hx
    apply Int.le_of_mul_le_mul_left (a:=(n:Int)-k) _ (by omega)
    have := Int.mul_le_mul_of_nonneg_right (show 7*(k:Int)*((k:Int)-1) ≤ 2*((n:Int)-k) by grind only) (show 0 ≤ V by dsimp [V]; omega)
    grind only

-- Apply cubic Bonferroni twice, once to each deletion of about k entries.
private theorem cert33 (x y : Int) (hx : 0≤x) (hy : 0≤y) :
    let k := x+4
    let u := 33*k*k+y
    let d := fun z => 6*(z-10)*(z-20)*(z-30)
    let p := fun z => d z - 60*(k-1)*(k-1)*(z-20)*(z-30) +
      300*(k-1)*(k-2)*(k-1)*(k-2)*(z-30) - 1000*(k-1)*(k-2)*(k-3)*(k-1)*(k-2)*(k-3)
    (738*k+370)*d u ≤ 1000*k*p u ∧
    (738*k+90)*d (u-10*k)*(u-10*k) ≤ 1000*k*p (u-10*k)*(u-20*k+10) := by
  dsimp only
  polynomial_nonneg hx hy

set_option maxRecDepth 4096 in
theorem quadratic_budgets_33 {n k : Nat} (hk : 4≤k) (hn : 33*k*k≤10*n) :
    let T : Int := binom (n-1) (k-1)
    let D : Int := binom (n-2*k) (k-1)
    let V : Int := binom (n-k) (k-1)
    let F : Int := binom (n-k-1) (k-2)
    (544*(k:Int)+320)*T ≤ 1000*(k:Int)*D ∧
      (738*(k:Int)+370)*T ≤ 1000*(k:Int)*V ∧ 33*(k:Int)*F ≤ 10*V := by
  have hh := hn
  rw [Nat.mul_assoc] at hh
  have hkk := Nat.mul_le_mul_right k hk
  have hn4 : 4*k≤n := by omega
  have hn' : 33*(k:Int)*k≤10*n := by exact_mod_cast hn
  have hp := cert33 ((k:Int)-4) (10*(n:Int)-33*k*k) (by omega) (by omega)
  dsimp only at hp
  have pol : (738*(k:Int)+370)*den n ≤ 1000*k*num n k (k-1) ∧
      (738*(k:Int)+90)*den ((n:Int)-k)*((n:Int)-k) ≤
        1000*k*num ((n:Int)-k) k (k-1)*((n:Int)-2*k+1) := by
    unfold num den; grind only
  obtain ⟨_,hv,hf⟩ := quadratic_prefix_data hk (by omega : 3*k≤n)
  obtain ⟨_,hd,_⟩ := quadratic_prefix_data (n:=n-k) hk (by omega)
  rw [show n-k-k=n-2*k by omega,show ((n-k:Nat):Int)=(n:Int)-k by omega] at hd
  let T : Int := binom (n-1) (k-1)
  let D : Int := binom (n-2*k) (k-1)
  let V : Int := binom (n-k) (k-1)
  let F : Int := binom (n-k-1) (k-2)
  let U : Int := binom (n-k-1) (k-1)
  have hu : U+F=V := by
    obtain ⟨s,hs⟩ : ∃ s, n-k=s+1 := ⟨n-k-1,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, k-1=t+1 := ⟨k-2,by omega⟩
    dsimp [U,F,V]; rw [hs,ht,show k-2=t by omega]; simp [binom,Int.add_comm]
  have hx : ((n:Int)-k)*U=((n:Int)-2*k+1)*V := by
    change ((n:Int)-k)*F=((k:Int)-1)*V at hf
    have := congrArg (fun t => ((n:Int)-k)*t) hu; grind only
  have denpos (z : Int) (h : 3<z) : 0<den z :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have vl : (738*(k:Int)+370)*T ≤ 1000*k*V := by
    have := Int.mul_le_mul_of_nonneg_right pol.1 (show 0≤T by dsimp [T]; omega)
    have := Int.mul_le_mul_of_nonneg_left hv (show 0≤1000*(k:Int) by omega)
    apply Int.le_of_mul_le_mul_left (a:=den n) _ (denpos _ (by omega))
    dsimp [T,V] at *; grind only
  have dl : (738*(k:Int)+90)*V ≤ 1000*k*D := by
    have h₁ := Int.mul_le_mul_of_nonneg_right pol.2 (show 0≤V by dsimp [V]; omega)
    have h₂ := congrArg (fun z => 1000*(k:Int)*num ((n:Int)-k) k (k-1)*z) hx
    have h₃ := Int.mul_le_mul_of_nonneg_left hd (Int.mul_nonneg (by omega : 0≤1000*(k:Int)) (by omega : 0≤(n:Int)-k))
    apply Int.le_of_mul_le_mul_left (a:=den ((n:Int)-k)*((n:Int)-k)) _ (Int.mul_pos (denpos _ (by omega)) (by omega))
    dsimp [U,V,D] at *; grind only
  refine ⟨?_,vl,?_⟩
  · have h₁ := Int.mul_le_mul_of_nonneg_left vl (show 0≤738*(k:Int)+90 by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_left dl (show 0≤1000*(k:Int) by omega)
    have h₃ := Int.mul_le_mul_of_nonneg_right (show (544*(k:Int)+320)*(1000*k)≤(738*k+370)*(738*k+90) by
      have := Int.mul_nonneg (by omega : 0≤(k:Int)) (by omega : 0≤(k:Int)); grind only) (show 0≤T by dsimp [T]; omega)
    apply Int.le_of_mul_le_mul_left (a:=1000*(k:Int)) _ (by omega)
    grind only
  · change 33*(k:Int)*F≤10*V
    change ((n:Int)-k)*F=((k:Int)-1)*V at hf
    have := congrArg (fun z => 33*(k:Int)*z) hf
    have := Int.mul_le_mul_of_nonneg_right (show 33*(k:Int)*((k:Int)-1) ≤ 10*((n:Int)-k) by grind only) (show 0≤V by dsimp [V]; omega)
    apply Int.le_of_mul_le_mul_left (a:=(n:Int)-k) _ (by omega)
    grind only

-- Omission estimates at the quadratic coefficient three.
private theorem omission_polynomials (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let k := u+9
    let n := 3*k*k+v
    let t := n-k+1
    let a := num n k (k-1)
    let b := num t k (k-1)
    den n ≤ 2*num n k (2*k-1) ∧ 0 ≤ a ∧ 0 ≤ b ∧
      k*den n*den t+k*(k-1)*(k-1)*(k-2)*(k-2)*(n-3)*den t ≤ (2*k-2)*a*b := by
  have h2_0 := Int.mul_nonneg hu hu
  have h3_0 := Int.mul_nonneg h2_0 hu
  have h4_0 := Int.mul_nonneg h3_0 hu
  have h5_0 := Int.mul_nonneg h4_0 hu
  have h6_0 := Int.mul_nonneg h5_0 hu
  have h7_0 := Int.mul_nonneg h6_0 hu
  have h8_0 := Int.mul_nonneg h7_0 hu
  have h9_0 := Int.mul_nonneg h8_0 hu
  have h10_0 := Int.mul_nonneg h9_0 hu
  have h11_0 := Int.mul_nonneg h10_0 hu
  have h12_0 := Int.mul_nonneg h11_0 hu
  have h13_0 := Int.mul_nonneg h12_0 hu
  have h1_1 := Int.mul_nonneg hv hu
  have h2_1 := Int.mul_nonneg h1_1 hu
  have h3_1 := Int.mul_nonneg h2_1 hu
  have h4_1 := Int.mul_nonneg h3_1 hu
  have h5_1 := Int.mul_nonneg h4_1 hu
  have h6_1 := Int.mul_nonneg h5_1 hu
  have h7_1 := Int.mul_nonneg h6_1 hu
  have h8_1 := Int.mul_nonneg h7_1 hu
  have h9_1 := Int.mul_nonneg h8_1 hu
  have h10_1 := Int.mul_nonneg h9_1 hu
  have h11_1 := Int.mul_nonneg h10_1 hu
  have h0_2 := Int.mul_nonneg hv hv
  have h1_2 := Int.mul_nonneg h0_2 hu
  have h2_2 := Int.mul_nonneg h1_2 hu
  have h3_2 := Int.mul_nonneg h2_2 hu
  have h4_2 := Int.mul_nonneg h3_2 hu
  have h5_2 := Int.mul_nonneg h4_2 hu
  have h6_2 := Int.mul_nonneg h5_2 hu
  have h7_2 := Int.mul_nonneg h6_2 hu
  have h8_2 := Int.mul_nonneg h7_2 hu
  have h9_2 := Int.mul_nonneg h8_2 hu
  have h0_3 := Int.mul_nonneg h0_2 hv
  have h1_3 := Int.mul_nonneg h0_3 hu
  have h2_3 := Int.mul_nonneg h1_3 hu
  have h3_3 := Int.mul_nonneg h2_3 hu
  have h4_3 := Int.mul_nonneg h3_3 hu
  have h5_3 := Int.mul_nonneg h4_3 hu
  have h6_3 := Int.mul_nonneg h5_3 hu
  have h7_3 := Int.mul_nonneg h6_3 hu
  have h0_4 := Int.mul_nonneg h0_3 hv
  have h1_4 := Int.mul_nonneg h0_4 hu
  have h2_4 := Int.mul_nonneg h1_4 hu
  have h3_4 := Int.mul_nonneg h2_4 hu
  have h4_4 := Int.mul_nonneg h3_4 hu
  have h5_4 := Int.mul_nonneg h4_4 hu
  have h0_5 := Int.mul_nonneg h0_4 hv
  have h1_5 := Int.mul_nonneg h0_5 hu
  have h2_5 := Int.mul_nonneg h1_5 hu
  have h3_5 := Int.mul_nonneg h2_5 hu
  have h0_6 := Int.mul_nonneg h0_5 hv
  have h1_6 := Int.mul_nonneg h0_6 hu
  dsimp [num,den]
  exact ⟨by grind only, by grind only, by grind only, by grind only⟩

private theorem choose_three (k : Nat) :
    6*(binom k 3 : Int) = (k:Int)*(k-1:Int)*(k-2:Int) := by
  have one (m : Nat) : binom m 1=m := by induction m with
    | zero => rfl
    | succ m ih => simp [binom,ih]; omega
  have two (m : Nat) : 2*(binom m 2:Int)=(m:Int)*(m-1:Int) := by
    induction m with
    | zero => decide
    | succ m ih => simp only [binom,one,Int.natCast_add,Int.natCast_succ]; grind only
  induction k with
  | zero => decide
  | succ k ih =>
    have := two k
    simp only [binom,Int.natCast_add,Int.natCast_succ]; grind only

/-- The deletion count and the count of marked triples cover both endpoints of the weight budget. -/
theorem quadratic_omission_budgets {n k : Nat} (hk : 9 ≤ k) (hn : 3*k*k ≤ n) :
    let T : Int := binom (n-1) (k-1)
    let D : Int := binom (n-2*k) (k-1)
    let H : Int := binom (n-2*k+1) (k-1)
    let Q : Int := (binom k 3 : Int)*binom (n-3) (k-3)
    T ≤ D+H ∧ (k:Int)*T+Q ≤ (2*(k:Int)-2)*H := by
  let t := n-k+1
  have hmany := Nat.mul_le_mul_left (3*k) hk
  have h3 : 3*k ≤ n := by omega
  have ht3 : 3*k ≤ t := by dsimp [t]; omega
  have ht : (t:Int)=(n:Int)-k+1 := by dsimp [t]; omega
  let T : Int := binom (n-1) (k-1)
  let D : Int := binom (n-2*k) (k-1)
  let V : Int := binom (n-k) (k-1)
  let H : Int := binom (n-2*k+1) (k-1)
  let Q : Int := (binom k 3:Int)*binom (n-3) (k-3)
  let a := num n k ((k:Int)-1)
  let b := num t k ((k:Int)-1)
  have ⟨hd,ha,_⟩ := quadratic_prefix_data (by omega : 4≤k) h3
  have ⟨_,hb,_⟩ := quadratic_prefix_data (by omega : 4≤k) ht3
  rw [show t-1=n-k by simp [t],show t-k=n-2*k+1 by dsimp [t]; omega] at hb
  change num n k (2*(k:Int)-1)*T ≤ den n*D at hd
  change a*T ≤ den n*V at ha
  change b*V ≤ den t*H at hb
  have hnZ : 3*(k:Int)*k ≤ n := by exact_mod_cast hn
  have hpoly := omission_polynomials ((k:Int)-9) ((n:Int)-3*k*k) (by omega) (by omega)
  dsimp only at hpoly
  rw [show (k:Int)-9+9=k by omega,show 3*(k:Int)*k+((n:Int)-3*k*k)=n by omega,← ht] at hpoly
  obtain ⟨pd,pa,pb,pm⟩ := hpoly
  change 0≤a at pa
  change 0≤b at pb
  change (k:Int)*den n*den t+(k:Int)*(k-1:Int)*(k-1:Int)*(k-2:Int)*(k-2:Int)*(n-3:Int)*den t ≤ (2*(k:Int)-2)*a*b at pm
  have dpos (v : Nat) (h : 3<v) : 0<den v := by
    unfold den
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have dn := dpos n (by omega)
  have dt := dpos t (by omega)
  have tpos : 0≤T := by dsimp [T]; omega
  have dh : D≤H := by dsimp [D,H]; exact_mod_cast (binom_mono (show n-2*k≤n-2*k+1 by omega) (k-1))
  change T≤D+H ∧ (k:Int)*T+Q≤(2*(k:Int)-2)*H
  constructor
  · have h := Int.mul_le_mul_of_nonneg_right pd tpos
    have htwo : T ≤ 2*D := by
      apply Int.le_of_mul_le_mul_left (a:=den n) _ dn
      grind only
    omega
  · have hna : 2 ≤ n := by omega
    have he := incidence_ratio (n-2) (k-2) (by omega)
    have hf := incidence_ratio (n-3) (k-3) (by omega)
    rw [show n-2+1=n-1 by omega,show k-2+1=k-1 by omega] at he
    rw [show n-3+1=n-2 by omega,show k-3+1=k-2 by omega] at hf
    have eCast : ((n-2:Nat):Int)=(n:Int)-2 := by omega
    have fCast : ((n-3:Nat):Int)=(n:Int)-3 := by omega
    have jCast : ((k-2:Nat):Int)=(k:Int)-2 := by omega
    have lCast : ((k-3:Nat):Int)=(k:Int)-3 := by omega
    rw [eCast,jCast] at he
    rw [fCast,lCast] at hf
    have hf' : ((n:Int)-1)*((n:Int)-2)*(binom (n-3) (k-3):Int)=((k:Int)-1)*((k:Int)-2)*T := by
      have := congrArg (fun z=>((n:Int)-1)*z) hf
      have := congrArg (fun z=>((k:Int)-2)*z) he
      dsimp [chooseZ,T] at *; grind only
    have qeq : den n*Q=(k:Int)*(k-1:Int)*(k-1:Int)*(k-2:Int)*(k-2:Int)*(n-3:Int)*T := by
      calc
        _ = (6*(binom k 3:Int))*(((n:Int)-1)*((n:Int)-2)*(binom (n-3) (k-3):Int))*((n:Int)-3) := by
          dsimp [den,Q]; ac_rfl
        _ = _ := by rw [choose_three,hf']; ac_rfl
    have hab : a*b*T ≤ den n*den t*H := by
      have := Int.mul_le_mul_of_nonneg_left ha pb
      have := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt dn)
      grind only
    have h₁ := Int.mul_le_mul_of_nonneg_right pm tpos
    have h₂ := Int.mul_le_mul_of_nonneg_left hab (by omega : 0≤2*(k:Int)-2)
    have h₃ := congrArg (fun z=>den t*z) qeq
    apply Int.le_of_mul_le_mul_left (a:=den n*den t) _ (Int.mul_pos dn dt)
    grind only

end MMSConjecture
