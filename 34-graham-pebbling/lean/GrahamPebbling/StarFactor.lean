import GrahamPebbling.FiberTransfer
import GrahamPebbling.TwoCheck

namespace GrahamPebbling

/-- The uniform weight on a clique through the target is valid. Only the
edges incident to the target are necessary. -/
theorem cliqueValid {n} {G : FinGraph n} {r : Fin n} (w : Fin n → Nat) (zero : w r = 0)
    (near : ∀ u, 0 < w u → G.adj u r = true) : ValidWeight G r w :=
  strategyValid ⟨zero,fun u h => Or.inl (near u h)⟩

def pushStock {n k} (f : Fin n → Fin k) (A : Fin n → Nat) :=
  stockSum (List.finRange n) (fun i => pile (f i) (A i))

theorem pushAt {n k} (f : Fin n → Fin k) (inj : ∀ i j, f i=f j → i=j) (A) (j) :
    pushStock f A (f j) = A j := by
  have eq : (fun i => pile (f i) (A i) (f j)) = pile j (A j) := by
    funext i; by_cases e : i=j
    · simp [e,pile]
    · have ne : f j ≠ f i := fun h => e (inj _ _ h).symm
      simp [pile,e,ne]
  change totalPebbles (fun i => pile (f i) (A i) (f j)) = _
  rw [eq,Fiber.sumHit]

theorem totalStockSum {ι n} (xs : List ι) (a : ι → Fin n → Nat) :
    totalPebbles (stockSum xs a) = (xs.map (fun i => totalPebbles (a i))).sum := by
  induction xs with
  | nil =>
    change totalPebbles (fun _ : Fin n => 0) = 0
    simp [totalPebbles,List.map_const']
  | cons i xs ih =>
    change totalPebbles (together (a i) (stockSum xs a)) = _
    simp [Fiber.totalAdd,ih]

private theorem paidPairs {n} (B : Fin n → Nat) (bound : totalPebbles B + supportSize B ≤ 2*n) :
    totalPebbles B ≤ n + totalPebbles (fun j => B j/2) := by
  rw [← FactorCheck.augmented_eq] at bound
  have count (xs : List (Fin n)) : 2*(xs.map B).sum ≤
      2*(xs.map (fun j => B j/2)).sum + (xs.map (fun j => B j+min 1 (B j))).sum := by
    induction xs with
    | nil => simp
    | cons j vs ih =>
      simp only [List.map_cons,List.sum_cons]
      by_cases z : B j=0
      · simp [z]; omega
      · have e : min 1 (B j) = 1 := Nat.min_eq_left (by omega); rw [e]; omega
  have h := count (List.finRange n)
  unfold totalPebbles; unfold FactorCheck.augmented totalPebbles at bound; omega

/-- A rooted star times a factor with rooted two-pebbling. The center and leaf
maps place the factor copies in the ambient graph. The fit condition allows
unused pebbles and applies directly to disjoint copies. -/
theorem starFactorValid {n m k} {H : FinGraph n} {G : FinGraph k} (y : Fin n)
    (one : ∀ A, n ≤ totalPebbles A → H.RootSolvable A y)
    (two : ∀ B, 2*n < totalPebbles B + supportSize B → H.RootReachableAt B y 2)
    (center : Fin n → Fin k) (leaves : Fin m → Fin n → Fin k)
    (ci : ∀ i j, center i = center j → i=j) (li : ∀ l i j, leaves l i = leaves l j → i=j)
    (ce : ∀ i j, H.adj i j = true → G.adj (center i) (center j) = true)
    (le : ∀ l i j, H.adj i j = true → G.adj (leaves l i) (leaves l j) = true)
    (crossing : ∀ l j, G.adj (leaves l j) (center j) = true)
    (A : Fin n → Nat) (B : Fin m → Fin n → Nat) (C : Fin k → Nat)
    (fit : ∀ v, together (pushStock center A)
      (stockSum (List.finRange m) (fun i => pushStock (leaves i) (B i))) v ≤ C v)
    (mass : n*(m+1) ≤ totalPebbles A + totalPebbles (fun i => totalPebbles (B i))) :
    G.RootSolvable C (center y) := by
  classical
  let pairs := fun (i : Fin m) (j : Fin n) => B i j / 2
  by_cases big : ∃ i, 2*n < totalPebbles (B i) + supportSize (B i)
  · obtain ⟨i,big⟩ := big
    have low (j) : B i j ≤ C (leaves i j) := by
      have included (xs : List (Fin m)) (mem : i ∈ xs) :
          pushStock (leaves i) (B i) (leaves i j) ≤
          stockSum xs (fun t => pushStock (leaves t) (B t)) (leaves i j) := by
        induction xs with
        | nil => simp at mem
        | cons t xs ih =>
          simp only [List.mem_cons] at mem
          simp only [stockSum,List.map_cons,List.sum_cons] at *
          rcases mem with rfl | h <;> first | omega | exact Nat.le_trans (ih h) (by omega)
      have h := included (List.finRange m) (List.mem_finRange i)
      rw [pushAt _ (li i)] at h
      have bound := fit (leaves i j); unfold together at bound; omega
    obtain ⟨D,p,d⟩ := copyDelivery _ (li i) (le i) (two _ big) low
    have step := batchAt (crossing i y) D 1 d
    have ne : center y ≠ leaves i y := by intro e; have := crossing i y; rw [e,G.loopless] at this; contradiction
    exact ⟨_,reachTrans p step,by simp [ne]⟩
  · have rows (i : Fin m) : Supplies G (pushStock (leaves i) (B i)) (pushStock center (pairs i)) := by
      apply supplySum
      intro j
      have move := moveBatch (crossing i j) (pairs i j)
      apply supplyFrom ⟨_,move,fun _ => Nat.le_refl _⟩
      intro v; by_cases e : v=leaves i j <;> simp [pile,e,pairs] <;> omega
    have keep : Supplies G (pushStock center A) (pushStock center A) := ⟨_,.refl _,fun _ => Nat.le_refl _⟩
    obtain ⟨D,p,done⟩ := supplyFrom (supplyAdd keep (supplySum (List.finRange m) rows)) fit
    let Z := together A (stockSum (List.finRange m) pairs)
    have addMass (xs : List (Fin m)) : (xs.map (fun i => totalPebbles (B i))).sum ≤
        n*xs.length + (xs.map (fun i => totalPebbles (pairs i))).sum := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        have e := paidPairs (B i) (Nat.le_of_not_gt (fun q => big ⟨i,q⟩))
        change totalPebbles (B i) ≤ n+totalPebbles (pairs i) at e
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]; omega
    have bound := addMass (List.finRange m)
    rw [List.length_finRange] at bound
    have enough : n ≤ totalPebbles Z := by
      simp only [Z,Fiber.totalAdd,totalStockSum]
      rw [Nat.mul_succ] at mass
      change n*m+n ≤ totalPebbles A + ((List.finRange m).map (fun i => totalPebbles (B i))).sum at mass
      omega
    have low (j) : Z j ≤ D (center j) := by
      have h := done (center j)
      simpa [Z,together,stockSum,pushAt _ ci] using h
    obtain ⟨E,q,h⟩ := copyDelivery center ci ce (one Z enough) low
    exact ⟨E,reachTrans p q,h⟩

end GrahamPebbling
