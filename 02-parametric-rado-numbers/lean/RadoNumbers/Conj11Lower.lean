import RadoNumbers.Conjectures

namespace RadoNumbers

/-- The interval coloring extended to the endpoint has only one possible
monochromatic ordered triple. This pins down an edge of every sharp certificate. -/
private theorem interval_witness {a b : Nat} (hc : b.Coprime a) (hb : 2 ≤ b)
    (ha : b < a) (hh : b*b+b*a < a*a+a+b) :
    ∃ col : Nat → Fin 3, (∀ n, col n=2 → n≤b*(a*a+a) ∧ b ∣ n) ∧ ∀ x y z : Nat, 1 ≤ x → 1 ≤ y →
      z ≤ a^3+a^2+(2*b+1)*a+1 → a*x+b*y=b*z → col x=col y → col y=col z →
      x=b*b ∧ y=a*(a*a+a+b+1)+1 ∧ z=a^3+a^2+(2*b+1)*a+1 := by
  let C := b*a
  let D := b*(b*a)
  let E := b*(a*a+a)
  let F := a*(a*a+a+b+1)
  let Red := fun n => F < n ∨ (n ≤ C ∧ ¬ b ∣ n) ∨ (n ≤ D ∧ b*b ∣ n)
  let Blue := fun n => n ≤ E ∧ b ∣ n
  let col : Nat → Fin 3 := fun n => if Red n then 1 else if Blue n then 2 else 0
  have bp : 0 < b := by omega
  have ap : 0 < a := by omega
  have hCD : C ≤ D := by
    have h := Nat.mul_le_mul_right (b*a) (show 1 ≤ b by omega)
    simpa [C,D] using h
  have hbound : a^3+a^2+(2*b+1)*a = F+C := by dsimp [F,C]; grind
  have hmid : a*C+D ≤ F := by
    have h := Nat.mul_le_mul_left a (show b*b+b*a ≤ a*a+a+b+1 by omega)
    dsimp [C,D,F]
    grind
  have htail : b*(a*a+a+2*b+1) ≤ F := by
    have h := Nat.mul_le_mul_right (a*a) (show b+1 ≤ a by omega)
    have h' := Nat.mul_self_le_mul_self (Nat.le_of_lt ha)
    dsimp [F]
    grind
  have red_iff (n) : col n = 1 ↔ Red n := by
    by_cases r : Red n <;> by_cases s : Blue n <;> simp [col,r,s]
  have blue_iff (n) : col n = 2 ↔ ¬ Red n ∧ Blue n := by
    by_cases r : Red n <;> by_cases s : Blue n <;> simp [col,r,s]
  have gray_iff (n) : col n = 0 ↔ ¬ Red n ∧ ¬ Blue n := by
    by_cases r : Red n <;> by_cases s : Blue n <;> simp [col,r,s]
  refine ⟨col,fun n h => ((blue_iff n).mp h).2,?_⟩
  intro x y z hx hy hzN he hxy hyz
  have hbx : b ∣ x := hc.dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left (Nat.dvd_mul_right b y)).mpr (he ▸ Nat.dvd_mul_right b z))
  obtain ⟨u,rfl⟩ := hbx
  have hz : z = a*u+y := Nat.mul_left_cancel bp (by grind)
  have hu : 0 < u := by cases u <;> simp_all
  have hzB : z ≤ F+C+1 := by omega
  have hxf : b*u ≤ F := by
    apply Classical.byContradiction
    intro h
    have h' : a*a+a+2*b+1 < u := Nat.lt_of_mul_lt_mul_left (by omega : b*(a*a+a+2*b+1) < b*u)
    have h'' := Nat.mul_le_mul_left a (show a*a+a+2*b+1+1 ≤ u by omega)
    dsimp [F,C] at hzB
    grind
  have hxb := Nat.dvd_mul_right b u
  by_cases hr : Red (b*u)
  · have hry := (red_iff y).mp (hxy.symm.trans ((red_iff _).mpr hr))
    have hrz := (red_iff z).mp (hyz.symm.trans ((red_iff _).mpr hry))
    obtain ⟨hxD,hxx⟩ : b*u ≤ D ∧ b*b ∣ b*u := by
      change F < b*u ∨ (b*u ≤ C ∧ ¬ b ∣ b*u) ∨ (b*u ≤ D ∧ b*b ∣ b*u) at hr
      rcases hr with h | h | h
      · omega
      · exact False.elim (h.2 hxb)
      · exact h
    obtain ⟨w,hw⟩ := hxx
    have huw : u = b*w := Nat.mul_left_cancel bp (by grind)
    have hbu : b ∣ u := ⟨w,huw⟩
    have hdis : C ≤ a*u := by
      have h := Nat.mul_le_mul_left a (Nat.le_of_dvd hu hbu)
      simpa [C,Nat.mul_comm] using h
    by_cases high : F<y
    · have hyEq : y=F+1 := by omega
      have hueq : u=b := by
        have ub := Nat.le_of_dvd hu hbu
        apply Nat.le_antisymm _ ub
        apply Nat.le_of_mul_le_mul_left (c := a) _ ap
        dsimp [C] at *
        grind
      exact ⟨by rw [hueq],hyEq,by rw [hz,hueq,hyEq,hbound]; dsimp [C]; grind⟩
    have hyF : y ≤ F := by omega
    have hyD : y ≤ D := by
      rcases hry with h | h | h
      · omega
      · exact Nat.le_trans h.1 hCD
      · exact h.1
    have huC : u ≤ C := Nat.le_of_mul_le_mul_left hxD bp
    have hzF : z ≤ F := by
      have h := Nat.mul_le_mul_left a huC
      omega
    obtain ⟨hzD,hzz⟩ : z ≤ D ∧ b*b ∣ z := by
      rcases hrz with h | h | h
      · omega
      · omega
      · exact h
    have hbz := Nat.dvd_trans (Nat.dvd_mul_right b b) hzz
    have hbshift : b ∣ a*u := ⟨a*w,by grind⟩
    have hby := (Nat.dvd_add_iff_right hbshift).mpr (hz ▸ hbz)
    have hyy : b*b ∣ y := by
      rcases hry with h | h | h
      · omega
      · exact False.elim (h.2 hby)
      · exact h.2
    have hbbu := (hc.mul_left hc).dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left hyy).mpr (hz ▸ hzz))
    have h := Nat.mul_le_mul_left a (Nat.le_of_dvd hu hbbu)
    have h' : a*(b*b) = D := by dsimp [D]; grind
    omega
  by_cases hs : Blue (b*u)
  · have hxcol := (blue_iff _).mpr ⟨hr,hs⟩
    have hycol := (blue_iff y).mp (hxy.symm.trans hxcol)
    have hzcol := (blue_iff z).mp (hyz.symm.trans (hxy.symm.trans hxcol))
    have hby := hycol.2.2
    have hbz := hzcol.2.2
    have hbu := hc.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left hby).mpr (hz ▸ hbz))
    obtain ⟨w,hw⟩ := hbu
    have hsq : b*b ∣ b*u := ⟨w,by grind⟩
    have hD : D < b*u := by
      apply Classical.byContradiction
      intro h
      exact hr (Or.inr (Or.inr ⟨by omega,hsq⟩))
    have huC := Nat.lt_of_mul_lt_mul_left (show b*C < b*u from hD)
    have haw : a < w := Nat.lt_of_mul_lt_mul_left (show b*a < b*w by omega)
    have h₁ := Nat.mul_le_mul_left b (show a+1 ≤ w by omega)
    have h₂ := Nat.mul_le_mul_left a (show b*(a+1) ≤ u by omega)
    have hE : E = a*(b*(a+1)) := by dsimp [E]; grind
    have hzE := hzcol.2.1
    omega
  · have hxcol := (gray_iff _).mpr ⟨hr,hs⟩
    have hycol := (gray_iff y).mp (hxy.symm.trans hxcol)
    have hzcol := (gray_iff z).mp (hyz.symm.trans (hxy.symm.trans hxcol))
    have huE : E < b*u := by
      apply Classical.byContradiction
      intro h
      exact hs ⟨by omega,hxb⟩
    have hCE : C ≤ E := Nat.mul_le_mul_left b (by omega)
    have hyC : C < y := by
      apply Classical.byContradiction
      intro h
      by_cases hd : b ∣ y
      · exact hycol.2 ⟨by omega,hd⟩
      · exact hycol.1 (Or.inr (Or.inl ⟨by omega,hd⟩))
    have hu' := Nat.lt_of_mul_lt_mul_left (show b*(a*a+a) < b*u from huE)
    have h := Nat.mul_le_mul_left a (show a*a+a+1 ≤ u by omega)
    have hF : F = a*(a*a+a+1)+C := by dsimp [F,C]; grind
    exact False.elim (hzcol.1 (Or.inl (by omega)))

/-- The interval coloring extended to the endpoint has only one possible
monochromatic ordered triple. This pins down an edge of every sharp certificate. -/
theorem abb_endpoint_witness_coloring {a b : Nat} (hc : b.Coprime a) (hb : 2 ≤ b)
    (ha : b < a) (hh : b*b+b*a < a*a+a+b) :
    ∃ col : Nat → Fin 3, ∀ x y z : Nat, 1 ≤ x → 1 ≤ y →
      z ≤ a^3+a^2+(2*b+1)*a+1 → a*x+b*y=b*z → col x=col y → col y=col z →
      x=b*b ∧ y=a*(a*a+a+b+1)+1 ∧ z=a^3+a^2+(2*b+1)*a+1 := by
  obtain ⟨col,_,h⟩ := interval_witness hc hb ha hh
  exact ⟨col,h⟩

/-- A graph realized within the predicted endpoint that forces three colors
must contain the specified ordered edge, even if its realization merges vertices. -/
theorem abb_forcing_graph_contains_endpoint_edge {V : Type} {a b : Nat}
    (hc : b.Coprime a) (hb : 2 ≤ b) (ha : b<a) (hw : b*b+b*a<a*a+a+b)
    (value : V → Nat) (edge : V → V → V → Prop)
    (bounds : ∀ i, 1≤value i ∧ value i≤a^3+a^2+(2*b+1)*a+1)
    (eqn : ∀ i j k, edge i j k → a*value i+b*value j=b*value k)
    (forces : ∀ c : V → Fin 3, ∃ i j k, edge i j k ∧ c i=c j ∧ c j=c k) :
    ∃ i j k, edge i j k ∧ value i=b*b ∧ value j=a*(a*a+a+b+1)+1 ∧
      value k=a^3+a^2+(2*b+1)*a+1 := by
  obtain ⟨color,h⟩ := abb_endpoint_witness_coloring hc hb ha hw
  obtain ⟨i,j,k,e,xy,yz⟩ := forces (fun v => color (value v))
  exact ⟨i,j,k,e,h _ _ _ (bounds i).1 (bounds j).1 (bounds k).2 (eqn _ _ _ e) xy yz⟩

/-- Every sharp forcing graph has an endpoint edge whose second input gives
a modular inverse: for some s in the stated range, its value is as+1 and
is divisible by b. This follows by giving the endpoint the blue color. -/
theorem abb_forcing_graph_contains_inverse_witness {V : Type} {a b : Nat}
    (hc : b.Coprime a) (hb : 2≤b) (ha : b<a) (hw : b*b+b*a<a*a+a+b)
    (value : V → Nat) (edge : V → V → V → Prop)
    (bounds : ∀ i, 1≤value i ∧ value i≤a^3+a^2+(2*b+1)*a+1)
    (eqn : ∀ i j k, edge i j k → a*value i+b*value j=b*value k)
    (forces : ∀ col : V → Fin 3, ∃ i j k, edge i j k ∧ col i=col j ∧ col j=col k) :
    ∃ i j k s, edge i j k ∧ value k=a^3+a^2+(2*b+1)*a+1 ∧
      value j=a*s+1 ∧ b ∣ value j ∧ 2*b+1≤s ∧ s<b*(a+1) := by
  let L := a*a+a+2*b+1
  let N := a^3+a^2+(2*b+1)*a+1
  have NL : N=a*L+1 := by dsimp [N,L]; grind
  obtain ⟨col,blue,red⟩ := interval_witness hc hb ha hw
  let c := fun v => if value v=N then (2 : Fin 3) else col (value v)
  obtain ⟨i,j,k,e,hij,hjk⟩ := forces c
  have eq := eqn i j k e
  have vx := (bounds i).1
  have vy := (bounds j).1
  have vz : value k≤N := (bounds k).2
  have bpos : 0<b := by omega
  have apos : 0<a := by omega
  have xylt : value i<value k ∧ value j<value k := by
    have ai := Nat.mul_le_mul_right (value i) (Nat.le_of_lt ha)
    have yi := Nat.mul_pos bpos vy
    have ax := Nat.mul_pos apos vx
    exact ⟨Nat.lt_of_mul_lt_mul_left (by omega : b*value i<b*value k),
      Nat.lt_of_mul_lt_mul_left (by omega : b*value j<b*value k)⟩
  have ni : value i≠N := by omega
  have nj : value j≠N := by omega
  have zk : value k=N := by
    apply Classical.byContradiction
    intro nk
    simp [c,ni,nj,nk] at hij hjk
    exact nk (red _ _ _ vx vy vz eq hij hjk).2.2
  simp [c,ni,nj,zk] at hij hjk
  obtain ⟨xle,q,hq⟩ := blue _ (hij.trans hjk)
  obtain ⟨yle,yd⟩ := blue _ hjk
  have qe : a*q+value j=N := Nat.mul_left_cancel bpos (by rw [hq,zk] at eq; grind)
  have qle : q≤a*a+a := Nat.le_of_mul_le_mul_left (hq ▸ xle) bpos
  let s := L-q
  have split : L=q+s := by dsimp [s,L]; omega
  have yform : value j=a*s+1 := by rw [NL,split,Nat.mul_add] at qe; omega
  have top : s<b*(a+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    have eprod : b*(a*a+a)=a*(b*(a+1)) := by grind
    omega
  exact ⟨i,j,k,s,e,zk,yform,yd,by dsimp [s,L]; omega,top⟩

private theorem interval_coloring {a b : Nat} (hc : b.Coprime a) (hb : 2 ≤ b)
    (ha : b < a) (hh : b*b+b*a < a*a+a+b) :
    RadoLowerBound3 a b b (a^3+a^2+(2*b+1)*a+1) := by
  obtain ⟨col,h⟩ := abb_endpoint_witness_coloring hc hb ha hh
  refine ⟨by omega,col,?_⟩
  rintro ⟨x,y,z,hx,_,hy,_,_,hz,e,xy,yz⟩
  have := (h _ _ _ hx hy (by omega) e xy yz).2.2
  omega

/-- The published lower bound, verified for the full parameter range. -/
theorem conjecture_1_1_lower : Conjecture_1_1_Lower :=
  fun _ _ hc hb ha hh => interval_coloring (Nat.Coprime.symm hc) (by omega) ha hh

/-- The interval construction also works at b=2. -/
theorem abb_b_two_lower {a : Nat} (ha : 7 ≤ a) (ho : a % 2 = 1) :
    RadoLowerBound3 a 2 2 (a^3+a^2+5*a+1) := by
  have hc : Nat.Coprime 2 a := by
    change Nat.gcd 2 a = 1
    rw [Nat.gcd_rec, ho]
    decide
  have hle := Nat.mul_le_mul_right a ha
  exact interval_coloring hc (by decide) (by omega) (by omega)

end RadoNumbers
