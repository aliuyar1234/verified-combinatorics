import RadoNumbers.Conj11Lower

namespace RadoNumbers

private theorem abs_bound {n : Nat} (v : Fin n → Int) :
    ∃ m : Nat, ∀ i, -(m:Int)≤v i ∧ v i≤m := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih (fun i => v i.succ)
    refine ⟨max m (v 0).natAbs,Fin.cases ?_ ?_⟩
    · omega
    · intro i
      have := hm i
      omega

/-- The b³-residue obstruction holds along any unbounded admissible sequence
at fixed b, including both unit offsets. The quotient of each label by the
first coefficient is unrestricted. -/
theorem abb_cofinal_cubic_residues_three_colorable {n : Nat} (b tmin : Nat) (hb : 2≤b)
    (coefficient : Nat → Nat) (value : Nat → Fin n → Nat) (c : Fin n → Int)
    (edge : Fin n → Fin n → Fin n → Prop)
    (cofinal : ∀ m : Nat, ∃ t, tmin≤t ∧ m<coefficient t ∧ b.Coprime (coefficient t) ∧
      b<coefficient t ∧ b*b+b*coefficient t<(coefficient t)^2+coefficient t+b)
    (range : ∀ t, tmin≤t → ∀ i, let a := coefficient t
      1≤value t i ∧ value t i≤a^3+a^2+(2*b+1)*a+1)
    (residue : ∀ t, tmin≤t → ∀ i, (↑(coefficient t):Int) ∣ (↑(value t i):Int)-(b:Int)^3*c i)
    (eqn : ∀ t, tmin≤t → ∀ i j k, edge i j k →
      coefficient t*value t i+b*value t j=b*value t k) :
    ∃ col : Fin n → Fin 3, ∀ i j k, edge i j k → ¬ (col i=col j ∧ col j=col k) := by
  obtain ⟨m,hm⟩ := abs_bound (fun i => (b:Int)^2-(b:Int)^3*c i)
  obtain ⟨t,ht,am,hc,ab,hw⟩ := cofinal m
  let a := coefficient t
  change m<a at am
  change b<a at ab
  have wedge : b*b+b*a<a*a+a+b := by simpa [a,Nat.pow_succ] using hw
  obtain ⟨col,h⟩ := abb_endpoint_witness_coloring hc hb ab wedge
  refine ⟨fun v => col (value t v),?_⟩
  rintro i j k e ⟨xy,yz⟩
  have necessary := (h _ _ _ (range t ht i).1 (range t ht j).1 (range t ht k).2
    (eqn t ht i j k e) xy yz).1
  have divides := residue t ht i
  rw [necessary] at divides
  change (a:Int) ∣ ↑(b*b)-(b:Int)^3*c i at divides
  have di : (a:Int) ∣ (b:Int)^2-(b:Int)^3*c i := by simpa [Int.natCast_mul,Int.pow_succ] using divides
  have bounds := hm i
  have zero : (b:Int)^2-(b:Int)^3*c i=0 := by
    rcases Int.lt_trichotomy ((b:Int)^2-(b:Int)^3*c i) 0 with hn | hz | hp
    · have := Int.le_of_dvd (show 0 < -((b:Int)^2-(b:Int)^3*c i) by omega) (Int.dvd_neg.mpr di)
      omega
    · exact hz
    · have := Int.le_of_dvd hp di
      omega
  have nonzero : (b:Int)^2 ≠ 0 := by
    have bp : 0<(b:Int) := by omega
    exact Int.ne_of_gt (by simpa [Int.pow_succ] using Int.mul_pos bp bp)
  have one : (b:Int)*c i=1 := Int.eq_of_mul_eq_mul_left (a := (b:Int)^2) nonzero (by grind)
  have := Int.le_of_dvd (show (0:Int)<1 by decide) (show (b:Int) ∣ 1 from ⟨c i,one.symm⟩)
  omega

/-- On a=bt+1 a finite graph cannot force the sharp endpoint if each label
has fixed residue b³c modulo a. This includes every homogeneous integer cubic
in (a,b). The quotient by a may depend arbitrarily on the parameter. -/
theorem abb_unit_offset_cubic_residues_three_colorable {n : Nat} (b tmin : Nat) (hb : 3≤b)
    (value : Nat → Fin n → Nat) (c : Fin n → Int) (edge : Fin n → Fin n → Fin n → Prop)
    (range : ∀ t, tmin≤t → ∀ i, let a := b*t+1
      1≤value t i ∧ value t i≤a^3+a^2+(2*b+1)*a+1)
    (residue : ∀ t, tmin≤t → ∀ i, (↑(b*t+1):Int) ∣ (↑(value t i):Int)-(b:Int)^3*c i)
    (eqn : ∀ t, tmin≤t → ∀ i j k, edge i j k →
      (b*t+1)*value t i+b*value t j=b*value t k) :
    ∃ col : Fin n → Fin 3, ∀ i j k, edge i j k → ¬ (col i=col j ∧ col j=col k) := by
  apply abb_cofinal_cubic_residues_three_colorable b tmin (by omega) (fun t => b*t+1)
    value c edge _ range residue eqn
  intro m
  let t := max tmin (m+2)
  let a := b*t+1
  have ht : tmin≤t ∧ m+2≤t := by dsimp [t]; omega
  have hmul := Nat.mul_le_mul_right t (show 1≤b by omega)
  have h2 := Nat.mul_le_mul_left b (show 2≤t by omega)
  have am : m<a := by dsimp [a]; omega
  have ab : 2*b≤a := by dsimp [a]; omega
  have hc : Nat.Coprime b a := by
    change Nat.gcd b (b*t+1)=1
    rw [Nat.gcd_rec]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (show 1<b by omega)]
  have hw : b*b+b*a<a*a+a+b := by
    have sq := Nat.mul_self_le_mul_self (show b≤a by omega)
    have prod := Nat.mul_le_mul_right a ab
    have bb := Nat.mul_le_mul_left b (show b≤a by omega)
    grind
  exact ⟨t,ht.1,am,hc,by change b<a; omega,by simpa [a,Nat.pow_succ] using hw⟩

end RadoNumbers
