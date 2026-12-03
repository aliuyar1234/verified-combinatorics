import InducibilityP4.Blowup

namespace InducibilityP4.FinGraph

private theorem sumFin_mono' {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  rw [sumFin_eq_sum, sumFin_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

private theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (k : Nat) :
    sumFin (fun i => f i * k) = sumFin f * k := by
  simpa only [Nat.mul_comm] using sumFin_mul k f

private abbrev Weights (n : Nat) := Fin n → Nat

private def mixed {n : Nat} (G : FinGraph n) (w x y z : Weights n) :=
  sumFin fun a => w a * sumFin fun b => x b * sumFin fun c => y c *
    sumFin fun d => if G.isPath4 a b c d then z d else 0

private theorem mixed_le {n : Nat} (G : FinGraph n) (w x y z : Weights n) :
    mixed G w x y z ≤ sumFin w * (sumFin x * (sumFin y * sumFin z)) := by
  have hd (a b c : Fin n) :
      (sumFin fun d => if G.isPath4 a b c d then z d else 0) ≤ sumFin z :=
    sumFin_mono' _ z (fun d => by split <;> omega)
  have hc (a b : Fin n) :
      (sumFin fun c => y c * sumFin fun d => if G.isPath4 a b c d then z d else 0) ≤
      sumFin y * sumFin z := by
    rw [← sumFin_mul_right]
    exact sumFin_mono' _ _ (fun c => Nat.mul_le_mul_left _ (hd a b c))
  have hb (a : Fin n) :
      (sumFin fun b => x b * sumFin fun c => y c *
       sumFin fun d => if G.isPath4 a b c d then z d else 0) ≤
       sumFin x * (sumFin y * sumFin z) := by
    rw [← sumFin_mul_right x]
    exact sumFin_mono' _ _ (fun b => Nat.mul_le_mul_left _ (hc a b))
  rw [← sumFin_mul_right w]
  exact sumFin_mono' _ _ (fun a => Nat.mul_le_mul_left _ (hb a))

/-- Number of directed paths with each vertex counted according to its multiplicity. -/
def weightedDirectedCount {n : Nat} (G : FinGraph n) (w : Fin n → Nat) : Nat :=
  sumFin fun a => w a * sumFin fun b => w b * sumFin fun c => w c *
    sumFin fun d => if G.isPath4 a b c d then w d else 0

theorem weightedDirectedCount_le {n : Nat} (G : FinGraph n) (w : Fin n → Nat) :
    G.weightedDirectedCount w ≤ (sumFin w)^4 := by
  change mixed G w w w w ≤ _
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using mixed_le G w w w w

theorem weightedDirectedCount_const {n : Nat} (G : FinGraph n) (k : Nat) :
    G.weightedDirectedCount (fun _ => k) = k^4 * G.p4DirectedCount := by
  have hi (b : Bool) : (if b then k else 0) = k * (if b then 1 else 0) := by
    cases b <;> simp
  simp [weightedDirectedCount, p4DirectedCount, hi, sumFin_mul, Nat.pow_succ, Nat.mul_assoc]

private theorem greatest_of_bounded {s : Nat → Prop} (B : Nat)
    (ex : ∃ j, s j) (bound : ∀ j, s j → j ≤ B) :
    ∃ r, s r ∧ ∀ j, s j → j ≤ r := by
  induction B with
  | zero =>
    obtain ⟨j,hj⟩ := ex
    exact ⟨j,hj,fun i hi => Nat.le_trans (bound i hi) (Nat.zero_le j)⟩
  | succ B ih =>
    by_cases h : s (B+1)
    · exact ⟨B+1,h,bound⟩
    · apply ih
      intro i hi
      have hi' := bound i hi
      have hne : i ≠ B+1 := by intro e; exact h (e ▸ hi)
      omega

/-- Competing graph topologies and multiplicities have the same order and total weight. -/
def IsWeightedMaximizer {n : Nat} (H : FinGraph n) (v : Fin n → Nat) : Prop :=
  ∀ (K : FinGraph n) (u : Fin n → Nat), sumFin u = sumFin v →
    K.weightedDirectedCount u ≤ H.weightedDirectedCount v

/-- At fixed order and total integer weight, a graph and a weight vector jointly maximize
    the path count. The initial pair witnesses that the feasible set is inhabited. -/
theorem exists_weighted_maximizer {n : Nat} (G : FinGraph n) (w : Fin n → Nat) :
    ∃ (H : FinGraph n) (v : Fin n → Nat), sumFin v = sumFin w ∧ H.IsWeightedMaximizer v := by
  let s := fun j => ∃ (H : FinGraph n) (v : Fin n → Nat),
    sumFin v = sumFin w ∧ H.weightedDirectedCount v = j
  have ex : ∃ j, s j := ⟨_,G,w,rfl,rfl⟩
  have bound (j) (hj : s j) : j ≤ (sumFin w)^4 := by
    obtain ⟨K,u,hm,rfl⟩ := hj
    simpa [hm] using weightedDirectedCount_le K u
  obtain ⟨r, ⟨H,v,hm,hr⟩,hmax⟩ := greatest_of_bounded _ ex bound
  exact ⟨H,v,hm,fun K u hu => hr ▸ hmax _ ⟨K,u,hu.trans hm,rfl⟩⟩

theorem sumFin_const {n : Nat} (k : Nat) : sumFin (fun _ : Fin n => k) = n*k := by
  rw [sumFin_eq_sum]
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem replicate_blocks {α : Type} (xs : List α) (w t : α → Nat) :
    (((xs.flatMap fun i => List.replicate (w i) i).map t).sum) =
    (xs.map fun i => w i * t i).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.sum_append, List.sum_replicate_nat, ih]

/-- Every vector of integer multiplicities can be realized by a simple graph on exactly
    as many vertices as its total mass, preserving its directed path count. -/
theorem exists_integer_blowup {n : Nat} (G : FinGraph n) (w : Fin n → Nat) :
    ∃ H : FinGraph (sumFin w), H.p4DirectedCount = G.weightedDirectedCount w := by
  let xs := (List.finRange n).flatMap (fun i => List.replicate (w i) i)
  let π := fun i : Fin xs.length => xs[i.val]
  have cover (f : Fin n → Nat) : (xs.map f).sum = sumFin (fun i => w i * f i) := by
    rw [sumFin_eq_sum]
    have hh := replicate_blocks (List.finRange n) w f
    simpa only [xs, List.finRange, List.map_ofFn, Function.comp_def, id_eq] using hh
  have len : xs.length = sumFin w := by
    have h := cover (fun _ => 1)
    have ones (l : List (Fin n)) : (l.map (fun _ => 1)).sum = l.length := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih, Nat.add_comm]
    simpa only [Nat.mul_one] using (ones xs).symm.trans h
  have project (f : Fin n → Nat) : sumFin (fun i => f (π i)) = sumFin (fun i => w i * f i) := by
    rw [sumFin_eq_sum]
    change (List.ofFn (f ∘ π)).sum = _
    rw [← List.map_ofFn]
    have he : List.ofFn π = xs := List.ofFn_getElem
    rw [he, cover]
  let F := fun a b c d => if G.isPath4 a b c d then 1 else 0
  have hd (a b c : Fin n) := project (F a b c)
  have hc (a b : Fin n) :
      (sumFin fun c => sumFin fun d => F a b (π c) (π d)) =
      sumFin (fun c => w c * sumFin (fun d => w d * F a b c d)) := by
    simp only [hd]
    exact project (fun c => sumFin fun d => w d * F a b c d)
  have hb (a : Fin n) :
      (sumFin fun b => sumFin fun c => sumFin fun d => F a (π b) (π c) (π d)) =
      sumFin (fun b => w b * sumFin (fun c => w c * sumFin (fun d => w d * F a b c d))) := by
    simp only [hc]
    exact project (fun b => sumFin fun c => w c * sumFin fun d => w d * F a b c d)
  have hcount : (G.pullback π).p4DirectedCount = G.weightedDirectedCount w := by
    simp only [p4DirectedCount, isPath4_pullback]
    change (sumFin fun a => sumFin fun b => sumFin fun c => sumFin fun d =>
      F (π a) (π b) (π c) (π d)) = _
    simp only [hb]
    rw [project (fun a => sumFin (fun b => w b * sumFin (fun c => w c * sumFin (fun d => w d * F a b c d))))]
    have last (a b c d) : w d * F a b c d = if G.isPath4 a b c d then w d else 0 := by
      dsimp [F]; split <;> simp
    simp only [last, weightedDirectedCount]
  have result : ∃ H : FinGraph xs.length, H.p4DirectedCount = G.weightedDirectedCount w :=
    ⟨G.pullback π, hcount⟩
  rwa [len] at result

/-- One may jointly optimize graph topology and integer weights of total mass `n` with
    uniform weights on all `n` vertices. Every atom in this optimizer has weight one. -/
theorem exists_uniform_maximizer (n : Nat) :
    ∃ H : FinGraph n, H.IsWeightedMaximizer (fun _ => 1) := by
  let empty : FinGraph n := ⟨fun _ _ => false, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨K,v,hm,hmax⟩ := exists_weighted_maximizer empty (fun _ => 1)
  rw [sumFin_const, Nat.mul_one] at hm
  have lift := exists_integer_blowup K v
  rw [hm] at lift
  obtain ⟨H,hH⟩ := lift
  refine ⟨H, fun J u hu => ?_⟩
  rw [weightedDirectedCount_const, hH, Nat.one_pow, Nat.one_mul]
  apply hmax
  simpa only [hm, sumFin_const, Nat.mul_one] using hu

end InducibilityP4.FinGraph

namespace InducibilityP4

open FinGraph

/-- It suffices to prove the upper estimate for joint weighted maximizers.
    The error coefficient and minimum mass may both depend on the base order. -/
theorem allOrders_of_weighted_maximizers {p q : Nat} (hq : 0 < q)
    (h : ∀ n, ∃ C N : Nat, ∀ (H : FinGraph n) (v : Fin n → Nat),
      N ≤ sumFin v → H.IsWeightedMaximizer v →
      q * (12 * H.weightedDirectedCount v) ≤ p * (sumFin v)^4 + C * (sumFin v)^3) :
    Target_InducibilityP4_AllOrders p q := by
  refine ⟨hq, ?_⟩
  intro n G
  cases n with
  | zero => simp [p4DirectedCount, sumFin_eq_sum]
  | succ t =>
    let n := t+1
    have hn : 0 < n := Nat.succ_pos _
    obtain ⟨C,N,h⟩ := h n
    let k := N + C*n^3 + 1
    have hk : C*n^3 < k := by dsimp [k]; omega
    have hNk : N ≤ n*k :=
      Nat.le_trans (by dsimp [k]; omega) (Nat.le_mul_of_pos_left k hn)
    obtain ⟨H,v,hm,hmax⟩ := exists_weighted_maximizer G (fun _ => k)
    rw [sumFin_const] at hm
    have hM := h H v (hm ▸ hNk) hmax
    have hw := hmax G (fun _ => k) ((sumFin_const k).trans hm.symm)
    rw [weightedDirectedCount_const] at hw
    have hB := Nat.le_trans (Nat.mul_le_mul_left q (Nat.mul_le_mul_left 12 hw)) hM
    rw [hm, Nat.mul_pow, Nat.mul_pow] at hB
    apply le_of_scaled_cubic_error hk
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hB

end InducibilityP4

namespace InducibilityP4.FinGraph

private def addWeights {n : Nat} (x y : Weights n) := fun i => x i + y i

private theorem sumFin_add' {n : Nat} (f g : Weights n) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  simp only [sumFin_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem add_first {n : Nat} (G : FinGraph n) (u v x y z : Weights n) :
    mixed G (addWeights u v) x y z = mixed G u x y z + mixed G v x y z := by
  simp [mixed, addWeights, Nat.add_mul, sumFin_add']

private theorem add_second {n : Nat} (G : FinGraph n) (u v w y z : Weights n) :
    mixed G w (addWeights u v) y z = mixed G w u y z + mixed G w v y z := by
  simp [mixed, addWeights, Nat.add_mul, Nat.mul_add, sumFin_add']

private theorem add_third {n : Nat} (G : FinGraph n) (u v w x z : Weights n) :
    mixed G w x (addWeights u v) z = mixed G w x u z + mixed G w x v z := by
  simp [mixed, addWeights, Nat.add_mul, Nat.mul_add, sumFin_add']

private theorem add_fourth {n : Nat} (G : FinGraph n) (u v w x y : Weights n) :
    mixed G w x y (addWeights u v) = mixed G w x y u + mixed G w x y v := by
  have eq (b : Bool) (i : Fin n) :
      (if b then u i + v i else 0) = (if b then u i else 0) + (if b then v i else 0) := by
    cases b <;> simp
  simp [mixed, addWeights, eq, Nat.mul_add, sumFin_add']

/-- First variation of the directed path count in a specified weight direction.
    A unit of mass at a vertex counts the paths rooted there in each of the four positions. -/
def rootedScore {n : Nat} (G : FinGraph n) (w e : Fin n → Nat) : Nat :=
  mixed G e w w w + mixed G w e w w + mixed G w w e w + mixed G w w w e

private theorem score_inc {n : Nat} (G : FinGraph n) (w e v : Weights n) :
    G.rootedScore w v ≤ G.rootedScore (addWeights w e) v := by
  simp only [rootedScore, add_first, add_second, add_third, add_fourth]
  omega

private theorem first_order_lower {n : Nat} (G : FinGraph n) (w e : Weights n) :
    G.weightedDirectedCount w + G.rootedScore w e ≤ G.weightedDirectedCount (addWeights w e) := by
  change mixed G w w w w + _ ≤ mixed G _ _ _ _
  simp only [rootedScore, add_first, add_second, add_third, add_fourth]
  omega

private theorem first_order_upper {n : Nat} (G : FinGraph n) (w e : Weights n) (he : sumFin e = 1) :
    G.weightedDirectedCount (addWeights w e) ≤
    G.weightedDirectedCount w + G.rootedScore w e + (6*(sumFin w)^2 + 4*sumFin w + 1) := by
  change mixed G _ _ _ _ ≤ mixed G w w w w + _ + _
  simp only [rootedScore, add_first, add_second, add_third, add_fourth]
  grind only [mixed_le]

private theorem score_inc_upper {n : Nat} (G : FinGraph n) (w e v : Weights n)
    (he : sumFin e = 1) (hv : sumFin v = 1) :
    G.rootedScore (addWeights w e) v ≤
    G.rootedScore w v + (12*(sumFin w)^2 + 12*sumFin w + 4) := by
  simp only [rootedScore, add_first, add_second, add_third, add_fourth]
  grind only [mixed_le]

/-- Give one unit of weight to a single vertex. -/
def unitWeight {n : Nat} (u i : Fin n) : Nat := if i = u then 1 else 0

theorem sumFin_unit {n : Nat} (u : Fin n) : sumFin (unitWeight u) = 1 := by
  rw [sumFin_eq_sum]
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) u
    · rw [List.ofFn_succ, List.sum_cons]
      simp [unitWeight, Fin.succ_ne_zero, ← sumFin_eq_sum, sumFin_const]
    · rw [List.ofFn_succ, List.sum_cons]
      have hne : (0 : Fin (n+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
      simp [unitWeight, hne]
      exact ih i

/-- Moving one unit from a positive-weight vertex to any other vertex bounds their
    first-order path score difference by a quadratic error in total weight. -/
theorem stationarity {n : Nat} {G : FinGraph n} {w : Fin n → Nat}
    (h : G.IsWeightedMaximizer w) (u v : Fin n) (hu : 0 < w u) :
    G.rootedScore w (unitWeight v) ≤
    G.rootedScore w (unitWeight u) + 18 * (sumFin w)^2 := by
  let r : Fin n → Nat := fun i => if i = u then w i - 1 else w i
  have hw : addWeights r (unitWeight u) = w := by
    funext i
    by_cases hi : i = u
    · subst i
      simp [r, addWeights, unitWeight]
      omega
    · simp [r, addWeights, unitWeight, hi]
  have mass (i : Fin n) : sumFin (addWeights r (unitWeight i)) = sumFin r + 1 := by
    exact (sumFin_add' r (unitWeight i)).trans (by rw [sumFin_unit])
  have hmass := mass u
  rw [hw] at hmass
  have hopt := h G (addWeights r (unitWeight v)) ((mass v).trans hmass.symm)
  have h1 := first_order_lower G r (unitWeight v)
  have h2 := first_order_upper G r (unitWeight u) (sumFin_unit _)
  have h3 := score_inc_upper G r (unitWeight u) (unitWeight v) (sumFin_unit _) (sumFin_unit _)
  have h4 := score_inc G r (unitWeight u) (unitWeight u)
  rw [hw] at h2 h3 h4
  have hE : 6*(sumFin r)^2 + 4*sumFin r + 1 + (12*(sumFin r)^2 + 12*sumFin r + 4) ≤
      18*(sumFin w)^2 := by rw [hmass]; grind
  omega

end InducibilityP4.FinGraph

namespace InducibilityP4.FinGraph

/-- Sum over the six pairs of path positions. In each pair the earlier position uses
    weights `a` and the later one uses `b`. The other two positions use `w`. -/
def pairScore {n : Nat} (G : FinGraph n) (w a b : Fin n → Nat) :=
  mixed G a b w w + mixed G a w b w + mixed G a w w b +
  mixed G w a b w + mixed G w a w b + mixed G w w a b

/-- The centered second difference of the quartic path polynomial, with all terms
    written as natural numbers. Here `w = z+a+b`, so `z+2a` and `z+2b` are its
    perturbations in the two opposite directions `a-b` and `b-a`. -/
private theorem centered_difference {n : Nat} (G : FinGraph n) (z a b : Weights n) :
    let w := addWeights z (addWeights a b)
    let plus := addWeights z (addWeights a a)
    let minus := addWeights z (addWeights b b)
    G.weightedDirectedCount plus + G.weightedDirectedCount minus +
      2*(G.pairScore w a b + G.pairScore w b a) +
      2*(G.rootedScore a b + G.rootedScore b a) =
    2*G.weightedDirectedCount w + 2*(G.pairScore w a a + G.pairScore w b b) +
      2*(G.weightedDirectedCount a + G.weightedDirectedCount b + G.pairScore a b b) := by
  dsimp only
  change mixed G _ _ _ _ + mixed G _ _ _ _ + _ + _ =
    2 * mixed G _ _ _ _ + _ + 2 * (mixed G a a a a + mixed G b b b b + _)
  simp only [pairScore, rootedScore, add_first, add_second, add_third, add_fourth]
  omega

private theorem quartic_error {n : Nat} (G : FinGraph n) (a b : Weights n)
    (hm : sumFin a = sumFin b) :
    G.rootedScore a b + G.rootedScore b a ≤ 8*(sumFin a)^4 := by
  simp only [rootedScore]
  grind only [mixed_le]

/-- At a joint maximizer, the signed quadratic term in any feasible centered
    perturbation is at most eight times the fourth power of the moved mass. -/
theorem hessian {n : Nat} {G : FinGraph n} {w : Fin n → Nat}
    (opt : G.IsWeightedMaximizer w) (a b z : Fin n → Nat)
    (hm : sumFin a = sumFin b) (feasible : ∀ i, w i = z i + (a i + b i)) :
    G.pairScore w a a + G.pairScore w b b ≤
      G.pairScore w a b + G.pairScore w b a + 8*(sumFin a)^4 := by
  have hw : w = addWeights z (addWeights a b) := funext feasible
  have mass (a b : Fin n → Nat) :
      sumFin (addWeights z (addWeights a b)) = sumFin z + (sumFin a + sumFin b) :=
    (sumFin_add' z _).trans (congrArg (sumFin z + ·) (sumFin_add' a b))
  have hplus := opt G (addWeights z (addWeights a a)) (by rw [hw, mass, mass, hm])
  have hminus := opt G (addWeights z (addWeights b b)) (by rw [hw, mass, mass, hm])
  have hid := centered_difference G z a b
  dsimp only at hid
  rw [← hw] at hid
  have hE := quartic_error G a b hm
  omega

end InducibilityP4.FinGraph

namespace InducibilityP4.FinGraph

private theorem score_add {n : Nat} (G : FinGraph n) (w a b : Weights n) :
    G.rootedScore w (addWeights a b) = G.rootedScore w a + G.rootedScore w b := by
  simp only [rootedScore, add_first, add_second, add_third, add_fourth]
  omega

private theorem score_zero {n : Nat} (G : FinGraph n) (w : Weights n) :
    G.rootedScore w (fun _ => 0) = 0 := by
  have hz := score_add G w (fun _ => 0) (fun _ => 0)
  change G.rootedScore w (fun _ => 0) = _ at hz
  omega

private theorem score_scale {n : Nat} (G : FinGraph n) (w v : Weights n) (k : Nat) :
    G.rootedScore w (fun i => k * v i) = k * G.rootedScore w v := by
  induction k with
  | zero => simp [score_zero]
  | succ k ih =>
    simp only [Nat.succ_mul]
    exact (score_add G w _ _).trans (congrArg (· + G.rootedScore w v) ih)

private theorem sum_succ' {n : Nat} (f : Fin (n+1) → Nat) :
    sumFin f = f 0 + sumFin (fun i => f i.succ) := by
  simp only [sumFin_eq_sum, List.ofFn_succ, List.sum_cons]

private theorem score_sum {m n : Nat} (G : FinGraph n) (w : Weights n) (g : Fin m → Weights n) :
    G.rootedScore w (fun i => sumFin fun j => g j i) = sumFin fun j => G.rootedScore w (g j) := by
  induction m with
  | zero => simp [sumFin_eq_sum, score_zero]
  | succ m ih =>
    simp only [sum_succ']
    exact (score_add G w _ _).trans (congrArg (G.rootedScore w (g 0) + ·) (ih (fun j => g j.succ)))

/-- The weight-averaged rooted score counts each weighted path at each of its four vertices. -/
theorem sum_rootedScore {n : Nat} (G : FinGraph n) (w : Fin n → Nat) :
    (sumFin fun i => w i * G.rootedScore w (unitWeight i)) = 4 * G.weightedDirectedCount w := by
  have collapse (i : Fin n) : (sumFin fun j => w j * unitWeight j i) = w i := by
    have eq : (fun j => w j * unitWeight j i) = (fun j => w i * unitWeight i j) := by
      funext j
      by_cases h : i = j
      · subst j; rfl
      · simp [unitWeight, h, Ne.symm h]
    rw [eq, sumFin_mul, sumFin_unit, Nat.mul_one]
  have hh := score_sum G w (fun j i => w j * unitWeight j i)
  simp only [collapse, score_scale] at hh
  rw [← hh]
  let V := mixed G w w w w
  change V + V + V + V = 4 * V
  omega

/-- A supported root's score, multiplied by total mass, differs from four times the total
    directed path count by at most `18 M³` in either direction. -/
theorem stationarity_at_mean {n : Nat} {G : FinGraph n} {w : Fin n → Nat}
    (opt : G.IsWeightedMaximizer w) (u : Fin n) (hu : 0 < w u) :
    let M := sumFin w
    let R := G.rootedScore w (unitWeight u)
    let P := G.weightedDirectedCount w
    4*P ≤ M*R + 18*M^3 ∧ M*R ≤ 4*P + 18*M^3 := by
  let M := sumFin w
  let S := fun v => G.rootedScore w (unitWeight v)
  let E := 18*M^2
  have hE : M*E = 18*M^3 := by
    simp only [E, Nat.pow_succ M 2]; ac_rfl
  have upper := sumFin_mono' _ _ (fun v => Nat.mul_le_mul_left (w v) (stationarity opt u v hu))
  change (sumFin fun v => w v * S v) ≤ sumFin (fun v => w v * (S u + E)) at upper
  have lower := sumFin_mono' (fun v => w v * S u) (fun v => w v * (S v + E))
    (fun v => by
      by_cases hv : 0 < w v
      · exact Nat.mul_le_mul_left _ (stationarity opt v u hv)
      · have hz : w v = 0 := by omega
        simp [hz])
  have hrewrite (v) : w v * (S v + E) = w v*S v + w v*E := Nat.mul_add _ _ _
  simp only [hrewrite, sumFin_add', sumFin_mul_right] at lower
  rw [sumFin_mul_right, Nat.mul_add] at upper
  have hmean : (sumFin fun v => w v * S v) = 4*G.weightedDirectedCount w := sum_rootedScore G w
  rw [hmean] at upper lower
  exact ⟨hE ▸ upper, hE ▸ lower⟩

end InducibilityP4.FinGraph
