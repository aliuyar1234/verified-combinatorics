import MMSConjecture.CyclicIntervals

namespace MMSConjecture.DoubleInterval

private theorem single_count (l : List α) (f : α → Bool) (hd : l.Nodup)
    (hu : ∀ a ∈ l, ∀ b ∈ l, f a → f b → a=b) : l.countP f ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hp := List.nodup_cons.mp hd
    have ht := ih hp.2 (fun a ha b hb => hu a (by simp [ha]) b (by simp [hb]))
    cases h : f a
    · simpa [h] using ht
    · have hz : l.countP f=0 := List.countP_eq_zero.mpr (by
        intro b hb hf
        have he := hu a (by simp) b (by simp [hb]) h hf
        exact hp.1 (he ▸ hb))
      simp [h,hz]

private theorem union_cap (l : List α) (f g h : α → Bool)
    (hc : ∀ x, f x → g x ∨ h x) : l.countP f ≤ l.countP g+l.countP h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := hc a
    cases hf : f a <;> cases hg : g a <;> cases hh : h a <;> simp_all <;> omega

private theorem same_difference {n x y p q c d : Int} 
    (hp : -n < x-p ∧ x-p < n) (hq : -n < y-q ∧ y-q < n)
    (hs : (p ≤ x) ↔ (q ≤ y))
    (hx : (x+c)%n=(p+d)%n) (hy : (y+c)%n=(q+d)%n) : x-p=y-q := by
  have congrDiff (x p : Int) (he : (x+c)%n=(p+d)%n) : (x-p)%n=(d-c)%n := by
    have hh := congrArg (fun z => (z-(p+c))%n) he
    simp only [Int.emod_sub_emod,show x+c-(p+c)=x-p by omega,show p+d-(p+c)=d-c by omega] at hh
    exact hh
  have he := (congrDiff x p hx).trans (congrDiff y q hy).symm
  by_cases h : p ≤ x
  · rw [Int.emod_eq_of_lt (by omega) hp.2,Int.emod_eq_of_lt (by omega) hq.2] at he
    exact he
  · have hh := congrArg (fun z => (z+n)%n) he
    simp only [Int.emod_add_emod] at hh
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hh
    omega

/-- In one column of the cover, a fixed slot shape can coincide with at most
    two starts from a fixed blocked-edge shape, including cyclic wraparound.
    All starting cuts are chosen in one lifted interval of length n. -/
theorem cover_column_overlap {n stride lo c d : Int} (xs anchors : List Int)
    (hx : xs.Nodup)
    (wx : ∀ x ∈ xs, lo ≤ x ∧ x < lo+n)
    (wp : ∀ p ∈ anchors, lo ≤ p ∧ p < lo+n)
    (col : ∀ x ∈ xs, ∀ y ∈ xs, x%stride=y%stride)
    (unique : ∀ p ∈ anchors, ∀ q ∈ anchors, p%stride=q%stride → p=q) :
    xs.countP (fun x => anchors.any (fun p => decide ((x+c)%n=(p+d)%n))) ≤ 2 := by
  let side := fun (b : Bool) (x : Int) => anchors.any (fun p =>
    decide ((x+c)%n=(p+d)%n ∧ decide (p ≤ x)=b))
  have bound (b : Bool) : xs.countP (side b) ≤ 1 := by
    apply single_count _ _ hx
    intro x hx y hy hpx hqy
    obtain ⟨p,hp,hxp⟩ := List.any_eq_true.mp hpx
    obtain ⟨q,hq,hyq⟩ := List.any_eq_true.mp hqy
    have hx' := wx x hx
    have hy' := wx y hy
    have hp' := wp p hp
    have hq' := wp q hq
    have hxp' := of_decide_eq_true hxp
    have hyq' := of_decide_eq_true hyq
    have hs : (p ≤ x) ↔ (q ≤ y) := by
      by_cases h₁ : p ≤ x <;> by_cases h₂ : q ≤ y <;> simp_all <;> omega <;> omega
    have hdif := same_difference (by omega : -n < x-p ∧ x-p < n)
      (by omega : -n < y-q ∧ y-q < n) hs hxp'.1 hyq'.1
    have he := col x hx y hy
    have hh := congrArg (fun z => (z-(x-p))%stride) he
    simp only [Int.emod_sub_emod,show x-(x-p)=p by omega,show y-(x-p)=q by omega] at hh
    have hpq := unique p hp q hq hh
    omega
  have h := union_cap xs (fun x => anchors.any (fun p => decide ((x+c)%n=(p+d)%n))) (side true) (side false) (by
    intro x he
    obtain ⟨p,hp,he⟩ := List.any_eq_true.mp he
    have hh := of_decide_eq_true he
    by_cases hs : p ≤ x
    · left; exact List.any_eq_true.mpr ⟨p,hp,by simp [hh,hs]⟩
    · right; exact List.any_eq_true.mpr ⟨p,hp,by simp [hh,hs]⟩)
  have ht := bound true
  have hf := bound false
  omega

theorem cover_descent (P : Int → Int) (cut : Nat → Int) (u v : Nat)
    (h : u < v) (hstep : ∀ t, u ≤ t → t < v → P (cut (t+1)) < P (cut t)) :
    P (cut v) < P (cut u) := by
  induction v with
  | zero => omega
  | succ v ih =>
    have hs := hstep v (by omega) (by omega)
    by_cases he : u=v
    · simpa [he] using hs
    · have := ih (by omega) (fun t ht htv => hstep t ht (by omega))
      omega

/-- In a column with no nonnegative 2k interval, either every candidate left
    cut or every candidate right cut is bad. The complementary good interval
    lies inside the clean window and has length at least 40k. -/
theorem cover_column_dichotomy (P : Int → Int) (good : Int → Bool)
    {w n k r : Int} {c m : Nat} (hk : 0 < k) (hr : 0 ≤ r ∧ r < 2*k) (hcm : c ≤ m)
    (align : n ≤ (2*(c:Int)+44)*k+2*k*m ∧ (2*(c:Int)+44)*k+2*k*m ≤ n+2*k)
    (period : ∀ x, P x ≤ P (x+n)) (gp : ∀ x, good (x+n)=good x)
    (transverse : ∀ a b, w ≤ a → b ≤ w+(4*(c:Int)+48)*k →
      good a → good b → 40*k ≤ b-a → P b < P a) :
    let cut := fun t : Nat => w+(2*(c:Int)+44)*k+r+2*k*t
    (∃ t : Nat, t < m+c ∧ P (cut t) ≤ P (cut (t+1))) ∨
    (∀ t : Nat, t < c → good (cut t)=false) ∨
    (∀ t : Nat, t < c → good (cut (m+t))=false) := by
  dsimp only
  let cut := fun t : Nat => w+(2*(c:Int)+44)*k+r+2*k*t
  by_cases hblock : ∃ t : Nat, t < m+c ∧ P (cut t) ≤ P (cut (t+1))
  · exact Or.inl hblock
  right
  by_cases hleft : ∃ t : Nat, t < c ∧ good (cut t)
  · right
    obtain ⟨u,hu,gu⟩ := hleft
    intro v hv
    change good (cut (m+v))=false
    cases hgv : good (cut (m+v))
    · rfl
    · have hdesc := cover_descent P cut u (m+v) (by omega) (by
        intro t _ ht
        have h : ¬ P (cut t) ≤ P (cut (t+1)) := fun he => hblock ⟨t,by omega,he⟩
        omega)
      have gend : good (cut (m+v)-n) := by
        rw [← gp,Int.sub_add_cancel]; exact hgv
      have h₁ := Int.mul_le_mul_of_nonneg_left (show (u:Int)+1 ≤ c by omega) (show 0 ≤ 2*k by omega)
      have h₂ := Int.mul_le_mul_of_nonneg_left (show (v:Int)+1 ≤ c by omega) (show 0 ≤ 2*k by omega)
      have h₃ := Int.mul_nonneg (show 0 ≤ 2*k by omega) (show 0 ≤ (u:Int) by omega)
      have h₄ := Int.mul_nonneg (show 0 ≤ 2*k by omega) (show 0 ≤ (v:Int) by omega)
      have ht := transverse (cut (m+v)-n) (cut u) (by dsimp [cut]; grind only)
        (by dsimp [cut]; grind only) gend gu (by dsimp [cut]; grind only)
      have hp := period (cut (m+v)-n)
      rw [Int.sub_add_cancel] at hp
      omega
  · left
    intro t ht
    cases hg : good (cut t)
    · rfl
    · exact False.elim (hleft ⟨t,ht,hg⟩)

/-- Packing disjoint windows finds one with a uniform bound on every
    subwindow whenever the total bad-cut budget is below the packing cost. -/
theorem exists_clean_window {n w m β : Nat} (marked : Int → Bool)
    (fits : m*w ≤ n) (budget : markedIn marked 0 n < m*(β+1)) :
    ∃ z : Int, 0 ≤ z ∧ z+w ≤ n ∧
      ∀ (t : Int) (k : Nat), z ≤ t → t+k ≤ z+w → markedIn marked t k ≤ β := by
  have hex : ∃ i : Nat, i < m ∧ markedIn marked (i*w) w ≤ β := by
    apply Classical.byContradiction
    intro hno
    have low (i : Nat) (hi : i ≤ m) : i*(β+1) ≤ markedIn marked 0 (i*w) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h := ih (by omega)
        have h' : β+1 ≤ markedIn marked (i*w) w := by
          have : ¬ markedIn marked (i*w) w ≤ β := fun hb => hno ⟨i,by omega,hb⟩
          omega
        rw [Nat.succ_mul,Nat.succ_mul,marked_append]
        simp only [Int.natCast_mul,Int.zero_add]; omega
    have hh := low m (by omega)
    have := marked_mono marked (s:=0) (t:=0) (u:=m*w) (v:=n) (by omega) (by simp only [Int.zero_add]; exact_mod_cast fits)
    omega
  obtain ⟨i,hi,hb⟩ := hex
  refine ⟨(i:Int)*w,Int.mul_nonneg (by omega) (by omega),?_,?_⟩
  · have hh := Nat.mul_le_mul_right w (show i+1 ≤ m by omega)
    rw [Nat.succ_mul] at hh; exact_mod_cast (Nat.le_trans hh fits)
  · intro t k ht hu
    exact Nat.le_trans (marked_mono marked ht hu) hb

/-- Pack a window with a joint budget for two kinds of marked cuts. -/
theorem exists_joint_window {n w m budget : Nat} (f g : Int → Bool)
    (fits : m*w ≤ n) (cost : 2*markedIn f 0 n+28*markedIn g 0 n < m*budget) :
    ∃ (z : Int) (α β : Nat), 2*α+28*β < budget ∧
      (∀ t len, z ≤ t → t+(len:Nat) ≤ z+w → markedIn f t len ≤ α) ∧
      (∀ t len, z ≤ t → t+(len:Nat) ≤ z+w → markedIn g t len ≤ β) := by
  let mass := fun (z : Int) (w : Nat) => 2*markedIn f z w+28*markedIn g z w
  have hex : ∃ i : Nat, i<m ∧ mass (i*w) w < budget := by
    apply Classical.byContradiction; intro hn
    have low (i : Nat) (hi : i ≤ m) : i*budget ≤ mass 0 (i*w) := by
      induction i with
      | zero => simp [mass,markedIn]
      | succ i ih =>
        have h := ih (by omega)
        have hh : budget ≤ mass (i*w) w := by
          apply Nat.le_of_not_gt; intro h; exact hn ⟨i,by omega,h⟩
        dsimp [mass] at *
        rw [Nat.succ_mul i budget,Nat.succ_mul i w,marked_append,marked_append]
        simp only [Int.natCast_mul,Int.zero_add]; omega
    have hh := low m (by omega)
    have h₁ := marked_mono f (s:=0) (t:=0) (u:=m*w) (v:=n) (by omega) (by exact_mod_cast Nat.add_le_add_left fits 0)
    have h₂ := marked_mono g (s:=0) (t:=0) (u:=m*w) (v:=n) (by omega) (by exact_mod_cast Nat.add_le_add_left fits 0)
    dsimp [mass] at hh; omega
  obtain ⟨i,_,hc⟩ := hex
  exact ⟨(i:Int)*w,_,_,hc,fun _ _ hz he => marked_mono f hz he,fun _ _ hz he => marked_mono g hz he⟩

end MMSConjecture.DoubleInterval

namespace MMSConjecture.DoubleInterval

/-- Count disjoint local windows whose joint error reaches the transverse budget. -/
theorem dirty_windows (f g : Int → Bool) (z : Int) (width budget count : Nat) :
    ((List.range count).countP (fun i => decide (budget ≤
      2*markedIn f (z+(i*width:Nat)) width+28*markedIn g (z+(i*width:Nat)) width)))*budget ≤
    2*markedIn f z (count*width)+28*markedIn g z (count*width) := by
  induction count with
  | zero => simp [markedIn]
  | succ i ih =>
    rw [List.range_succ,List.countP_append,Nat.succ_mul i width,marked_append,marked_append]
    by_cases h : budget ≤ 2*markedIn f (z+(i*width:Nat)) width+28*markedIn g (z+(i*width:Nat)) width
    · simp [- Int.natCast_mul,h,Nat.add_mul]; omega
    · simp [- Int.natCast_mul,h]; omega

/-- Connect two local transverse intervals by following a decreasing column
between their inner endpoint blocks. -/
theorem bridge_blocks {k m : Nat} {x y a b : Int} (P : Int → Int) (good : Int → Bool)
    (_hk : 0<k) (dist : y=x+(m:Int)*(2*k))
    (left : ∀ q : Fin (2*k), good (x+q.val) → P (x+q.val)<P a)
    (right : ∀ q : Fin (2*k), good (y+q.val) → P b<P (y+q.val))
    (loss : markedIn (fun z => !good z) x (2*k)+markedIn (fun z => !good z) y (2*k)+
      markedIn (fun z => !(decide (P (z+2*k)<P z))) x (m*(2*k)) < 2*k) : P b<P a := by
  let step := fun z => decide (P (z+2*k)<P z)
  let lost := fun q : Fin (2*k) => (List.range m).any (fun i => !(step (x+(i:Int)*(2*k)+q.val)))
  have hl := marked_layer_count (k:=2*k) step x m
  push_cast at hl
  have h_lost : (List.finRange (2*k)).countP lost ≤ markedIn (fun z => !step z) x (m*(2*k)) := hl
  let bad := fun q : Fin (2*k) => !good (x+q.val) || !good (y+q.val) || lost q
  have hu := union_cap (List.finRange (2*k)) bad (fun q => !good (x+q.val) || !good (y+q.val)) lost (by simp [bad])
  have hv := union_cap (List.finRange (2*k)) (fun q => !good (x+q.val) || !good (y+q.val))
    (fun q => !good (x+q.val)) (fun q => !good (y+q.val)) (by simp)
  rw [count_window (fun z => !good z) x,count_window (fun z => !good z) y] at hv
  have hex : ∃ q, bad q=false := by
    apply Classical.byContradiction; intro hn
    have hall (q : Fin (2*k)) : bad q := by cases he : bad q <;> simp_all
    rw [List.countP_eq_length.mpr (fun q _ => hall q),List.length_finRange] at hu
    dsimp [step] at h_lost; omega
  obtain ⟨q,hq⟩ := hex
  simp only [bad,Bool.or_eq_false_iff,Bool.not_eq_false'] at hq
  have h₁ := left q hq.1.1
  have h₂ := right q hq.1.2
  let cut := fun i : Nat => x+(i:Int)*(2*k)+q.val
  have down (i : Nat) (hi : i<m) : P (cut (i+1)) < P (cut i) := by
    have hz := List.any_eq_false.mp hq.2 i (List.mem_range.mpr hi)
    have he : cut (i+1)=cut i+2*k := by dsimp [cut]; push_cast; grind only
    rw [he]; simpa [cut,step] using hz
  have hm : P (cut m) ≤ P (cut 0) := by
    by_cases h : m=0
    · simp [h]
    · exact Int.le_of_lt (cover_descent P cut 0 m (by omega) (fun i _ hi => down i hi))
  simp [cut,← dist] at hm
  omega

end MMSConjecture.DoubleInterval
