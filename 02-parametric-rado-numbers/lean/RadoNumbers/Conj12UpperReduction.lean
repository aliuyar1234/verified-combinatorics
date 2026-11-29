import RadoNumbers.Conjectures

namespace RadoNumbers

private theorem first_index {P : Nat → Prop} {k : Nat} (h : P k) :
    ∃ j, j ≤ k ∧ P j ∧ ∀ i, i < j → ¬ P i := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : ∃ i, i < k ∧ P i
    · obtain ⟨i,hik,hp⟩ := e
      obtain ⟨j,hji,hj,hmin⟩ := ih i hik hp
      exact ⟨j,by omega,hj,hmin⟩
    · exact ⟨k,Nat.le_refl _,h,fun i hi hp => e ⟨i,hi,hp⟩⟩

/-- Two binary progressions cannot meet at their endpoint under the
monochromatic-sum constraints. This is the interval argument of Harborth
and Maasberg, Lemmas 5 and 8, specialized to a < b < 2a. -/
private theorem binary_progressions {a b : Nat} (ha : 3 ≤ a) (hab : a < b) (hba : b < 2*a)
    (F G : Nat → Bool) (join : F a = G b)
    (noPair : ∀ i j, 1 ≤ i → i ≤ a → 1 ≤ j → j ≤ a → i+j ≤ b →
      F i = F j → G (i+j) ≠ F i)
    (extra : ¬ (G 2 = G (b-2) ∧ G (b-2) = G a)) : False := by
  classical
  let c := F 1
  have hd (v : Bool) : v ≠ c → v = !c := by cases v <;> cases c <;> decide
  have hc (v : Bool) : v ≠ !c → v = c := by cases v <;> cases c <;> decide
  have changeAt : ∃ i, 1 ≤ i ∧ i ≤ a ∧ F i ≠ c := by
    apply Classical.byContradiction
    intro hn
    have hall (i) (h1 : 1 ≤ i) (h2 : i ≤ a) : F i = c := by
      apply Classical.byContradiction
      exact fun h => hn ⟨i,h1,h2,h⟩
    have h := noPair a (b-a) (by omega) (by omega) (by omega) (by omega) (by omega)
      ((hall _ (by omega) (by omega)).trans (hall _ (by omega) (by omega)).symm)
    rw [show a+(b-a)=b by omega,← join] at h
    exact h rfl
  obtain ⟨i,hi⟩ := changeAt
  obtain ⟨p,_,hp,hpre⟩ := first_index (P := fun j => 1 ≤ j ∧ j ≤ a ∧ F j ≠ c) hi
  have hp1 : 2 ≤ p := by
    have hpne : p ≠ 1 := fun e => hp.2.2 (by rw [e])
    omega
  have hpA := hp.2.1
  have hpcolor := hd _ hp.2.2
  have initial (u) (hu : 1 ≤ u) (hup : u < p) : F u = c := by
    apply Classical.byContradiction
    exact fun h => hpre u hup ⟨hu,by omega,h⟩
  have gsmall (s) (hs : 2 ≤ s) (h2 : s ≤ 2*(p-1)) (hsb : s ≤ b) : G s = !c := by
    let j := min (p-1) (s-1)
    have hj : 1 ≤ j ∧ j < p := by dsimp [j]; omega
    have hk : 1 ≤ s-j ∧ s-j < p := by dsimp [j]; omega
    have h := noPair j (s-j) hj.1 (by omega) hk.1 (by omega) (by omega)
      ((initial _ hj.1 hj.2).trans (initial _ hk.1 hk.2).symm)
    rw [show j+(s-j)=s by omega,initial _ hj.1 hj.2] at h
    exact hd _ h
  have h2p : 2*p ≤ b := by
    apply Classical.byContradiction
    intro h
    have h₁ := gsmall 2 (by omega) (by omega) (by omega)
    have h₂ := gsmall (b-2) (by omega) (by omega) (by omega)
    have h₃ := gsmall a (by omega) (by omega) (by omega)
    exact extra ⟨h₁.trans h₂.symm,h₂.trans h₃.symm⟩
  have gp : G (2*p) = c := by
    have h := noPair p p (by omega) hpA (by omega) hpA (by omega) rfl
    rw [show p+p=2*p by omega,hpcolor] at h
    exact hc _ h
  have returnAt : ∃ j, p < j ∧ j ≤ a ∧ F j = c := by
    apply Classical.byContradiction
    intro hn
    have tail (j) (hj : p ≤ j) (hja : j ≤ a) : F j = !c := by
      if h : j = p then simpa [h] using hpcolor
      else exact hd _ (fun eq => hn ⟨j,by omega,hja,eq⟩)
    let j := min a (b-p)
    have hj : p ≤ j ∧ j ≤ a ∧ p ≤ b-j ∧ b-j ≤ a := by dsimp [j]; omega
    have h := noPair j (b-j) (by omega) hj.2.1 (by omega) hj.2.2.2 (by omega)
      ((tail _ hj.1 hj.2.1).trans (tail _ hj.2.2.1 hj.2.2.2).symm)
    rw [show j+(b-j)=b by omega,← join,tail a hpA (by omega),tail _ hj.1 hj.2.1] at h
    exact h rfl
  obtain ⟨r,hr⟩ := returnAt
  obtain ⟨q,_,hq,hfirst⟩ := first_index (P := fun j => p < j ∧ j ≤ a ∧ F j = c) hr
  have hl := noPair 1 q (by omega) (by omega) (by omega) hq.2.1 (by omega) hq.2.2.symm
  have hg : G (q+1) = !c := hd _ (by simpa [Nat.add_comm,c] using hl)
  let j := q+1-p
  have hjc : F j = c := by
    apply Classical.byContradiction
    intro hj
    have h := noPair p j (by omega) hpA (by dsimp [j]; omega) (by dsimp [j]; omega)
      (by dsimp [j]; omega) (hpcolor.trans (hd _ hj).symm)
    rw [show p+j=q+1 by dsimp [j]; omega,hg,hpcolor] at h
    exact h rfl
  have hjp : j < p := by
    by_cases he : j = p
    · exact False.elim (hp.2.2 (he ▸ hjc))
    apply Classical.byContradiction
    intro h
    exact hfirst j (by dsimp [j]; omega) ⟨by omega,by dsimp [j]; omega,hjc⟩
  have hj' : 1 ≤ 2*p-q ∧ 2*p-q < p := by dsimp [j] at hjp; omega
  have h := noPair q (2*p-q) (by omega) hq.2.1 hj'.1 (by omega) (by omega)
    (hq.2.2.trans (initial _ hj'.1 hj'.2).symm)
  rw [show q+(2*p-q)=2*p by omega,gp,hq.2.2] at h
  exact h rfl

/-- At scale q, any colouring which uses at most two
colours on the two displayed progressions already has a solution. -/
theorem solution_of_two_colors_on_progressions {a b q : Nat} (hq : 0 < q) (ha : 3 ≤ a) (hab : a < b)
    (hba : b < 2*a) (col : Nat → Fin 3) (c d : Fin 3)
    (one : ∀ i, 1 ≤ i → i ≤ a → col (q*b*i) = c ∨ col (q*b*i) = d)
    (two : ∀ j, 1 ≤ j → j ≤ b → col ((q*a)*j) = c ∨ col ((q*a)*j) = d) :
    HasMonoSol3 a a b ((q*a)*b) col := by
  apply Classical.byContradiction
  intro hno
  let bit (x : Nat) := decide (col x = c)
  have equal {x y : Nat} (hx : col x = c ∨ col x = d) (hy : col y = c ∨ col y = d)
      (h : bit x = bit y) : col x = col y := by
    dsimp [bit] at h
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all
  have h₁ (i) (hi : 1 ≤ i) (h : i ≤ a) : 1 ≤ q*b*i ∧ q*b*i ≤ (q*a)*b := by
    have hmul := Nat.mul_le_mul_left (q*b) h
    have hpos : 0 < q*b*i := Nat.mul_pos (Nat.mul_pos (hq) (by omega : 0<b)) hi
    exact ⟨hpos,by grind⟩
  have h₂ (j) (hj : 1 ≤ j) (h : j ≤ b) : 1 ≤ (q*a)*j ∧ (q*a)*j ≤ (q*a)*b :=
    ⟨Nat.mul_pos (Nat.mul_pos hq (by omega : 0<a)) hj,Nat.mul_le_mul_left _ h⟩
  apply binary_progressions ha hab hba (fun i => bit (q*b*i)) (fun j => bit ((q*a)*j))
  · congr 1
    grind
  · intro i j hi hi' hj hj' hs hij hsum
    have hx := h₁ i hi hi'
    have hy := h₁ j hj hj'
    have hz := h₂ (i+j) (by omega) hs
    exact hno ⟨_,_,_,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,by grind,
      equal (one i hi hi') (one j hj hj') hij,
      equal (one j hj hj') (two (i+j) (by omega) hs) (hij.symm.trans hsum.symm)⟩
  · intro ⟨hxy,hyz⟩
    have hx := h₂ 2 (by omega) (by omega)
    have hy := h₂ (b-2) (by omega) (by omega)
    have hz := h₂ a (by omega) (by omega)
    have hb : b-2+2 = b := by omega
    exact hno ⟨_,_,_,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,by grind,
      equal (two 2 (by omega) (by omega)) (two (b-2) (by omega) (by omega)) hxy,
      equal (two (b-2) (by omega) (by omega)) (two a (by omega) (by omega)) hyz⟩

/-- At the conjectured endpoint, any colouring which uses at most two
colours on the two displayed progressions already has a solution. -/
theorem endpoint_of_two_colors_on_progressions {a b : Nat} (ha : 3 ≤ a) (hab : a < b)
    (hba : b < 2*a) (col : Nat → Fin 3) (c d : Fin 3)
    (one : ∀ i, 1 ≤ i → i ≤ a → col (a^2*b*i) = c ∨ col (a^2*b*i) = d)
    (two : ∀ j, 1 ≤ j → j ≤ b → col (a^3*j) = c ∨ col (a^3*j) = d) :
    HasMonoSol3 a a b (a^3*b) col :=
  by
    have h := solution_of_two_colors_on_progressions (q := a^2)
      (Nat.pow_pos (by omega : 0 < a)) ha hab hba col c d one
      (by simpa only [Nat.pow_succ] using two)
    simpa only [Nat.pow_succ] using h

end RadoNumbers
