import GrahamPebbling.Packets

namespace GrahamPebbling
variable {n : Nat} {G : FinGraph n}

def score (w C : Fin n → Nat) := totalPebbles (fun v => w v * C v)

/-- Each positively weighted vertex can send a pair directly to the root
or to a neighbor where its weight at least doubles. -/
def Strategy (G : FinGraph n) (r : Fin n) (w : Fin n → Nat) : Prop :=
  w r = 0 ∧ ∀ x, 0 < w x → G.adj x r = true ∨ ∃ y, G.adj x y = true ∧ 2*w x ≤ w y

private theorem sumAdd (xs : List (Fin n)) (f g : Fin n → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sumMono (xs : List (Fin n)) {f g : Fin n → Nat} (h : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x _ ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (h x) ih

private theorem sumSpike (xs : List (Fin n)) (hx : xs.Nodup) (v : Fin n) (k : Nat) :
    (xs.map (pile v k)).sum = if v ∈ xs then k else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hx
    by_cases he : x=v
    · subst x; simp [pile,ih hb,ha]
    · simp [List.map_cons,List.sum_cons,ih hb,pile,he,Ne.symm he]

private theorem scoreTogether (w A B : Fin n → Nat) :
    score w (together A B) = score w A + score w B := by
  simp only [score,totalPebbles,together,Nat.mul_add]; apply sumAdd

private theorem scorePile (w : Fin n → Nat) (x : Fin n) (k : Nat) :
    score w (pile x k) = w x*k := by
  have eq : (fun v => w v * pile x k v) = pile x (w x*k) := by
    funext v; by_cases h : v=x <;> simp [pile,h]
  simp only [score,totalPebbles,eq,sumSpike _ (List.nodup_finRange _),List.mem_finRange,ite_true]

private theorem ones (A : Fin n → Nat) : score (fun _ => 1) A = totalPebbles A := by
  simp [score]

/-- An inequality satisfied by every placement which cannot reach the root. -/
def ValidWeight (G : FinGraph n) (r : Fin n) (w : Fin n → Nat) : Prop :=
  ∀ C, ¬ G.RootSolvable C r → score w C ≤ totalPebbles w

private theorem descend {r w}
    (find : ∀ C, totalPebbles w < score w C → ¬ G.RootSolvable C r →
      ∃ x, 2 ≤ C x ∧ (G.adj x r = true ∨ ∃ y, G.adj x y = true ∧ 2*w x ≤ w y))
    (C : Fin n → Nat) (over : totalPebbles w < score w C) : G.RootSolvable C r := by
  classical
  by_cases done : G.RootSolvable C r
  · exact done
  obtain ⟨x,cx,next⟩ := find C over done
  let rest := fun v => if v=x then C v - 2 else C v
  have split : C = together (pile x 2) rest := by
    funext v; by_cases h : v=x
    · subst v; simp only [together,pile,rest,ite_true]; omega
    · simp [together,pile,rest,h]
  have hop (y : Fin n) (e : G.adj x y = true) :
      G.PebbleStep C (together (pile y 1) rest) := by
    have ne : x ≠ y := by intro eq; subst y; simp [G.loopless] at e
    refine ⟨x,y,e,cx,?_,?_,?_⟩
    · simp [together,pile,rest,ne]
    · simp [together,pile,rest,Ne.symm ne,Nat.add_comm]
    · intro v a b; simp [together,pile,rest,a,b]
  rcases next with e | ⟨y,e,high⟩
  · refine ⟨_,.step (hop r e) (.refl _),?_⟩; simp [together,pile]
  · let D := together (pile y 1) rest
    have small : totalPebbles D < totalPebbles C := by
      rw [← ones D,← ones C,split,scoreTogether,scorePile]
      simp [scoreTogether,scorePile]
    have good : totalPebbles w < score w D := by
      rw [split,scoreTogether,scorePile] at over
      simp only [D,scoreTogether,scorePile,Nat.mul_one]
      omega
    obtain ⟨B,path,hB⟩ := descend find D good
    exact ⟨B,.step (hop y e) path,hB⟩
termination_by totalPebbles C

/-- Hurlbert's integer weight-function lemma in contrapositive form. -/
theorem weightFunction {r w} (hw : Strategy G r w) (C : Fin n → Nat)
    (over : totalPebbles w < score w C) : G.RootSolvable C r := by
  classical
  apply descend (w := w) _ C over
  intro A large _
  have found : ∃ x, 0 < w x ∧ 2 ≤ A x := by
    apply Classical.byContradiction
    intro none
    have bound : ∀ x, w x*A x ≤ w x := by
      intro x
      by_cases zero : w x = 0
      · simp [zero]
      · have small : A x ≤ 1 := by
          apply Classical.byContradiction; intro bad
          exact none ⟨x,by omega,by omega⟩
        simpa using Nat.mul_le_mul_left (w x) small
    exact Nat.not_le_of_gt large (sumMono _ bound)
  obtain ⟨x,h,k⟩ := found
  exact ⟨x,k,hw.2 x h⟩

theorem strategyValid {r w} (hw : Strategy G r w) : ValidWeight G r w := by
  intro C fail
  exact Nat.le_of_not_gt (fun over => fail (weightFunction hw C over))

/-- Attach decreasing weights outside a core whose uniform inequality is already proved. -/
theorem extendValid {r} (b f : Fin n → Nat) (base : ValidWeight G r b)
    (parents : ∀ x, 0 < f x → G.adj x r = true ∨
      ∃ y, G.adj x y = true ∧ 2*(b x + f x) ≤ b y + f y) :
    ValidWeight G r (fun x => b x + f x) := by
  intro C fail
  apply Nat.le_of_not_gt
  intro large
  apply fail
  apply descend (w := fun x => b x + f x) _ C large
  intro A over bad
  have bound := base A bad
  have extra : totalPebbles f < score f A := by
    simp only [score,totalPebbles,Nat.add_mul,sumAdd] at over bound ⊢; omega
  classical
  have found : ∃ x, 0 < f x ∧ 2 ≤ A x := by
    apply Classical.byContradiction
    intro no
    have small (x) : f x*A x ≤ f x := by
      by_cases zero : f x = 0
      · simp [zero]
      · have few : A x ≤ 1 := by
          apply Classical.byContradiction; intro h; exact no ⟨x,by omega,by omega⟩
        simpa using Nat.mul_le_mul_left (f x) few
    exact Nat.not_le_of_gt extra (sumMono _ small)
  obtain ⟨x,h,k⟩ := found
  exact ⟨x,k,parents x h⟩

private theorem sumScale (xs : List (Fin n)) (k : Nat) (f : Fin n → Nat) :
    (xs.map (fun v => k*f v)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem validAdd {r w v} (hw : ValidWeight G r w) (hv : ValidWeight G r v) :
    ValidWeight G r (fun x => w x + v x) := by
  intro C fail
  have h := Nat.add_le_add (hw C fail) (hv C fail)
  simpa only [score,totalPebbles,Nat.add_mul,sumAdd] using h

theorem validScale {r w} (k : Nat) (hw : ValidWeight G r w) :
    ValidWeight G r (fun x => k*w x) := by
  intro C fail
  have h := Nat.mul_le_mul_left k (hw C fail)
  simpa only [score,totalPebbles,Nat.mul_assoc,sumScale] using h

/-- Integer dual certificate; common denominators can be cleared before applying it. -/
theorem coverBound {r w k p} (hw : ValidWeight G r w) (cover : ∀ v, v ≠ r → k ≤ w v)
    (budget : totalPebbles w < k*p) (C : Fin n → Nat) (mass : p ≤ totalPebbles C) :
    G.RootSolvable C r := by
  apply Classical.byContradiction
  intro fail
  have empty : C r = 0 := by
    apply Classical.byContradiction
    intro nonzero
    exact fail ⟨C,.refl _,by omega⟩
  have unit (v) : k*C v ≤ w v*C v := by
    by_cases eq : v=r
    · simp [eq,empty]
    · exact Nat.mul_le_mul_right _ (cover v eq)
  have lower := sumMono (List.finRange n) unit
  rw [sumScale] at lower
  have bound := hw C fail
  have scale := Nat.mul_le_mul_left k mass
  unfold score at bound
  unfold totalPebbles at bound budget scale
  omega


def atoms : List (Fin n × Nat) → (Fin n → Nat)
  | [] => fun _ => 0
  | (v,k)::xs => together (pile v k) (atoms xs)

private theorem atomScore (v : Fin n) (k : Nat) (C : Fin n → Nat) :
    score (pile v k) C = k*C v := by
  have e : (fun x => pile v k x * C x) = pile v (k*C v) := by
    funext x; by_cases h : x=v <;> simp [pile,h]
  simp only [score,totalPebbles,e,sumSpike _ (List.nodup_finRange _),List.mem_finRange,ite_true]

private theorem atomsScore (xs : List (Fin n × Nat)) (C : Fin n → Nat) :
    score (atoms xs) C = (xs.map fun t => t.2*C t.1).sum := by
  induction xs with
  | nil =>
    have e := sumScale (List.finRange n) 0 (fun _ => 1)
    simpa [score,totalPebbles,atoms] using e
  | cons a xs ih =>
    have e : score (atoms (a::xs)) C = score (pile a.1 a.2) C + score (atoms xs) C := by
      simp only [atoms,score,totalPebbles,together,Nat.add_mul,sumAdd]
    simp [e,atomScore,ih]

private theorem atomsTotal (xs : List (Fin n × Nat)) :
    totalPebbles (atoms xs) = (xs.map Prod.snd).sum := by
  have e := atomsScore xs (fun _ => 1)
  simpa [score] using e

def pathWeights : List (Fin n) → List (Fin n × Nat)
  | [] => []
  | v::vs => (v,2^vs.length)::pathWeights vs

def flatCore (vs : List (Fin n)) := atoms (vs.map fun v => (v,1))

theorem flatScore (vs : List (Fin n)) (C : Fin n → Nat) :
    score (flatCore vs) C = (vs.map C).sum := by simp [flatCore,atomsScore,List.map_map,Function.comp_def]

theorem flatTotal (vs : List (Fin n)) : totalPebbles (flatCore vs) = vs.length := by
  simp only [flatCore,atomsTotal,List.map_map,Function.comp_def]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih,Nat.add_comm]

/-- Two opposite path inequalities suffice for the uniform bound on a cycle of length ≤ 5. -/
theorem smallCycleValid {r} (vs : List (Fin n)) (len : vs.length ≤ 4)
    (left : Strategy G r (atoms (pathWeights vs)))
    (right : Strategy G r (atoms (pathWeights vs.reverse))) : ValidWeight G r (flatCore vs) := by
  intro C fail
  have h := strategyValid left C fail
  have j := strategyValid right C fail
  simp only [flatCore,atomsScore,atomsTotal] at h j ⊢
  cases vs with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp [pathWeights] at h j ⊢; omega
    | cons b t =>
      cases t with
      | nil => simp [pathWeights] at h j ⊢; omega
      | cons c t =>
        cases t with
        | nil => simp [pathWeights] at h j ⊢; omega
        | cons d t =>
          cases t with
          | nil => simp [pathWeights] at h j ⊢; omega
          | cons _ _ => simp at len

/-- A checked LP dual on one integer box. Rounding errors are absorbed using the box endpoints. -/
theorem boxContradiction {r w} {d k : Nat} {lo hi C : Fin n → Nat} (valid : ValidWeight G r w)
    (lower : ∀ v, lo v ≤ C v) (upper : ∀ v, C v ≤ hi v)
    (cert : totalPebbles w + score (fun v => d-w v) hi <
      d*k + score (fun v => w v-d) lo) (mass : k ≤ totalPebbles C)
    (fail : ¬ G.RootSolvable C r) : False := by
  have one (v) : d*C v + (w v-d)*lo v ≤ w v*C v + (d-w v)*hi v := by
    by_cases h : w v ≤ d
    · have e : d*C v = w v*C v + (d-w v)*C v := by
        rw [← Nat.add_mul]; congr 1; omega
      have h' := Nat.mul_le_mul_left (d-w v) (upper v)
      simp only [Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.add_zero,e]; omega
    · have e : w v*C v = d*C v + (w v-d)*C v := by
        rw [← Nat.add_mul]; congr 1; omega
      have h' := Nat.mul_le_mul_left (w v-d) (lower v)
      have hd : d-w v = 0 := by omega
      simp only [hd,Nat.zero_mul,Nat.add_zero,e]; omega
  have all := sumMono (List.finRange n) one
  simp only [sumAdd,sumScale] at all
  have game := valid C fail
  have start := Nat.mul_le_mul_left d mass
  simp only [score,totalPebbles] at cert game start
  omega

theorem boundedSuffices {r : Fin n} {k : Nat}
    (h : ∀ C : Fin n → Nat, (∀ v, C v ≤ k) → k ≤ totalPebbles C → G.RootSolvable C r)
    (C : Fin n → Nat) (mass : k ≤ totalPebbles C) : G.RootSolvable C r := by
  let D := fun v => min (C v) k
  have size : k ≤ totalPebbles D := by
    by_cases big : ∃ v, k ≤ C v
    · obtain ⟨v,hv⟩ := big
      have e : totalPebbles (pile v k) = k := by
        simp only [totalPebbles,sumSpike _ (List.nodup_finRange _),List.mem_finRange,ite_true]
      rw [← e]
      apply sumMono
      intro x; by_cases hx : x=v
      · subst x; simp [D,pile,hv]
      · simp [pile,hx]
    · have e : D = C := by
        funext x; simp only [D]; apply Nat.min_eq_left; exact Nat.le_of_lt (Nat.lt_of_not_ge (fun bad => big ⟨x,bad⟩))
      rwa [e]
  exact rootMonotone (h D (fun _ => Nat.min_le_right _ _) size) (fun _ => Nat.min_le_left _ _)

end GrahamPebbling
