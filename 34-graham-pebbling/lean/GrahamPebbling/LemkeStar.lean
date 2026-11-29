import GrahamPebbling.StarFactor
import GrahamPebbling.Prism

namespace GrahamPebbling.LemkeStar

private def half (B : Fin 8 → Nat) (v : Fin 8) := B v/2
private def spare (B : Fin 8 → Nat) := totalPebbles (fun j => (B j+1)/2)

private theorem massParts (B : Fin 8 → Nat) : totalPebbles B = totalPebbles (half B) + spare B := by
  unfold spare
  rw [← Fiber.totalAdd]
  congr 1; funext j; simp only [together,half]; omega

private theorem sumOneLe {m} (A : Fin m → Nat) (i : Fin m) : A i ≤ totalPebbles A := by
  rw [← show totalPebbles (pile i (A i)) = A i from Fiber.sumHit _ _]
  exact totalMono (fun v => by by_cases e : v=i <;> simp [pile,e])

/-- A leaf that cannot deliver two either pays for all its excess by moving
pairs to the center, or sends at least four pebbles to the center. -/
theorem pairAlternative (B : Fin 8 → Nat) (y : Fin 8) (fail : ¬lemke.RootReachableAt B y 2) :
    totalPebbles B ≤ 8 + totalPebbles (half B) ∨ 4 ≤ totalPebbles (half B) := by
  by_cases h : 4 ≤ totalPebbles (half B)
  · exact Or.inr h
  left
  have e := massParts B
  suffices spare B ≤ 8 by omega
  by_cases high : 16 < totalPebbles B + supportSize B
  · have exc := (lemkeTwoExceptions B y high).resolve_left fail
    obtain ⟨E,mem,ok⟩ := List.any_eq_true.mp exc
    have le : ∀ v, B v ≤ E v := of_decide_eq_true ok
    have cap := sumOneLe (half B) 4
    have seven : B 4 ≤ 7 := by change B 4 / 2 ≤ totalPebbles (half B) at cap; omega
    let trunc := fun (E : Fin 8 → Nat) (v : Fin 8) => if v=4 then min 7 (E v) else E v
    have tests : ∀ r, (lemkeExceptions r).all (fun w => decide (spare (trunc w) ≤ 8)) = true := by decide
    apply Nat.le_trans _ (of_decide_eq_true (List.all_eq_true.mp (tests y) _ mem))
    apply totalMono; intro j; have z := le j
    by_cases v : j=4 <;> simp [trunc,v] at * <;> omega
  · have count (xs : List (Fin 8)) : 2*(xs.map (fun j => (B j+1)/2)).sum ≤
        (xs.map (fun j => B j + min 1 (B j))).sum := by
      induction xs with
      | nil => simp
      | cons j vs ih =>
        simp only [List.map_cons,List.sum_cons]
        by_cases z : B j=0
        · simp [z]; omega
        · have h : min 1 (B j) = 1 := Nat.min_eq_left (by omega); rw [h]; omega
    have n := count (List.finRange 8)
    rw [← FactorCheck.augmented_eq] at high
    unfold spare totalPebbles; unfold FactorCheck.augmented totalPebbles at high; omega

private theorem isolate {m} (p : Fin m → Nat) (i : Fin m) :
    p i + totalPebbles (fun j => if j=i then 0 else p j) = totalPebbles p := by
  have eq : together (pile i (p i)) (fun j => if j=i then 0 else p j) = p := by
    funext j; by_cases e : j=i <;> simp [together,pile,e]
  have z := Fiber.totalAdd (pile i (p i)) (fun j => if j=i then 0 else p j)
  rw [eq,Fiber.sumHit] at z; omega

def heldSum {m} (p : Fin m → Nat) (i : Fin m) := totalPebbles (fun j => if j=i then 0 else p j)

/-- Every star of Lemke layers has a winning plan at a center-layer root.
Either one leaf sends two to its copy of the target, the center receives
eight, or a retained leaf and the replenished center have sixteen. -/
theorem plan {m} (A : Fin 8 → Nat) (B : Fin m → Fin 8 → Nat) (y)
    (mass : 8*(m+1) ≤ totalPebbles A + totalPebbles (fun i => totalPebbles (B i))) :
    (∃ i, lemke.RootReachableAt (B i) y 2) ∨
    8 ≤ totalPebbles A + totalPebbles (fun i => totalPebbles (half (B i))) ∨
    ∃ i, 16 ≤ totalPebbles A + heldSum (fun j => totalPebbles (half (B j))) i + totalPebbles (B i) := by
  classical
  by_cases two : ∃ i, lemke.RootReachableAt (B i) y 2
  · exact Or.inl two
  right
  let p := fun i => totalPebbles (half (B i))
  let b := fun i => totalPebbles (B i)
  have alt (i) : b i ≤ 8+p i ∨ 4 ≤ p i := pairAlternative _ _ (fun h => two ⟨i,h⟩)
  by_cases enough : 8 ≤ totalPebbles A + totalPebbles p
  · exact Or.inl enough
  right
  have sumBound (c d : Fin m → Nat) (le : ∀ i, c i ≤ d i + 8) : totalPebbles c ≤ totalPebbles d + m*8 := by
    have h := totalMono le
    change totalPebbles c ≤ totalPebbles (together d (fun _ => 8)) at h
    rw [Fiber.totalAdd] at h
    have e : totalPebbles (fun _ : Fin m => 8) = m*8 := by simp [totalPebbles,List.map_const']
    omega
  by_cases lack : ∃ i, 8+p i < b i
  · obtain ⟨i,bad⟩ := lack
    have other (j) (ne : j ≠ i) : b j ≤ p j + 8 := by
      apply Nat.le_of_not_gt; intro a
      have pi := (alt i).resolve_left (by omega)
      have pj := (alt j).resolve_left (by omega)
      have hj := sumOneLe (fun u => if u=i then 0 else p u) j
      simp [ne] at hj; have eq := isolate p i; omega
    have small : totalPebbles (fun j => if j=i then 0 else b j) ≤
        (m-1)*8 + heldSum p i := by
      have point (j) : (if j=i then 0 else b j) ≤
          together (fun u => if u=i then 0 else p u) (fun u => if u=i then 0 else 8) j := by
        by_cases e : j=i <;> simp [together,e,other]
      have z := totalMono point; rw [Fiber.totalAdd] at z
      have eq := isolate (fun _ : Fin m => 8) i
      have const : totalPebbles (fun _ : Fin m => 8) = m*8 := by simp [totalPebbles,List.map_const']
      rw [const] at eq
      unfold heldSum; have pos := i.isLt; omega
    have bi := isolate b i
    change 8*(m+1) ≤ totalPebbles A + totalPebbles b at mass
    have pos := i.isLt
    exact ⟨i,by change 16 ≤ totalPebbles A + heldSum p i + b i; omega⟩
  · have h := sumBound b p (fun i => by apply Nat.le_of_not_gt; intro z; exact lack ⟨i,by omega⟩)
    change 8*(m+1) ≤ totalPebbles A + totalPebbles b at mass
    omega


private theorem pool {m k} {G : FinGraph k} (center : Fin 8 → Fin k)
    (leaves : Fin m → Fin 8 → Fin k) (ci : ∀ a b,center a=center b → a=b)
    (li : ∀ i a b,leaves i a=leaves i b → a=b)
    (edge : ∀ i j,G.adj (leaves i j) (center j) = true)
    (A : Fin 8 → Nat) (B : Fin m → Fin 8 → Nat) (C : Fin k → Nat)
    (fit : ∀ v, together (pushStock center A)
      (stockSum (List.finRange m) (fun i => pushStock (leaves i) (B i))) v ≤ C v)
    (keep : Fin m → Bool) :
    ∃ D, G.PebbleReach C D ∧
      (∀ j, A j + totalPebbles (fun i => if keep i then 0 else half (B i) j) ≤ D (center j)) ∧
      ∀ i, keep i = true → ∀ j, B i j ≤ D (leaves i j) := by
  let output := fun i => if keep i then pushStock (leaves i) (B i) else pushStock center (half (B i))
  have rows (i) : Supplies G (pushStock (leaves i) (B i)) (output i) := by
    dsimp [output]; split
    · exact ⟨_,.refl _,fun _ => Nat.le_refl _⟩
    · apply supplySum; intro j
      have move := moveBatch (edge i j) (half (B i) j)
      apply supplyFrom ⟨_,move,fun _ => Nat.le_refl _⟩
      intro v; by_cases e : v=leaves i j <;> simp [pile,e,half] <;> omega
  have stay : Supplies G (pushStock center A) (pushStock center A) := ⟨_,.refl _,fun _ => Nat.le_refl _⟩
  obtain ⟨D,h,lo⟩ := supplyFrom (supplyAdd stay (supplySum (List.finRange m) rows)) fit
  refine ⟨D,h,?_,?_⟩
  · intro j
    have each (i) : (if keep i then 0 else half (B i) j) ≤ output i (center j) := by
      cases t : keep i <;> simp [output,t,pushAt _ ci]
    have z := totalMono each
    have bound := lo (center j)
    change pushStock center A (center j) + totalPebbles (fun i => output i (center j)) ≤ _ at bound
    rw [pushAt _ ci] at bound; omega
  · intro i h j
    have z := sumOneLe (fun u => output u (leaves i j)) i
    simp only [output,h,ite_true,pushAt _ (li i)] at z
    have bound := lo (leaves i j)
    change pushStock center A (leaves i j) + totalPebbles (fun u => output u (leaves i j)) ≤ _ at bound
    exact Nat.le_trans z (Nat.le_trans (Nat.le_add_left ..) bound)

private theorem pooledMass {m} (A : Fin 8 → Nat) (q : Fin m → Fin 8 → Nat) :
    totalPebbles (fun j => A j + totalPebbles (fun i => q i j)) =
      totalPebbles A + totalPebbles (fun i => totalPebbles (q i)) := by
  change totalPebbles (together A (stockSum (List.finRange m) q)) = _
  rw [Fiber.totalAdd,totalStockSum]; rfl

/-- A star with any number of original Lemke layers is Class 0 at every
center-layer vertex. The maps describe the layers and their prism embeddings
in an arbitrary ambient graph. -/
theorem valid {m k} {G : FinGraph k} (y : Fin 8) (center : Fin 8 → Fin k)
    (leaves : Fin m → Fin 8 → Fin k) (ci : ∀ a b,center a=center b → a=b)
    (li : ∀ i a b,leaves i a=leaves i b → a=b)
    (ce : ∀ a b,lemke.adj a b=true → G.adj (center a) (center b)=true)
    (le : ∀ i a b,lemke.adj a b=true → G.adj (leaves i a) (leaves i b)=true)
    (edge : ∀ i j,G.adj (leaves i j) (center j) = true)
    (pr : Fin m → Fin 16 → Fin k) (pi : ∀ i a b, pr i a=pr i b → a=b)
    (pe : ∀ i a b, lemkePrism.adj a b=true → G.adj (pr i a) (pr i b)=true)
    (inside : ∀ i j, pr i (inner j) = center j) (outside : ∀ i j, pr i (outer j) = leaves i j)
    (A : Fin 8 → Nat) (B : Fin m → Fin 8 → Nat) (C : Fin k → Nat)
    (fit : ∀ v, together (pushStock center A)
      (stockSum (List.finRange m) (fun i => pushStock (leaves i) (B i))) v ≤ C v)
    (mass : 8*(m+1) ≤ totalPebbles A + totalPebbles (fun i => totalPebbles (B i))) :
    G.RootSolvable C (center y) := by
  have play := pool center leaves ci li edge A B C fit
  rcases plan A B y mass with ⟨i,win⟩ | cost | ⟨i,cost⟩
  · obtain ⟨D,p,_,h⟩ := play (fun _ => true)
    obtain ⟨E,q,d⟩ := copyDelivery _ (li i) (le i) win (h i rfl)
    have step := batchAt (edge i y) E 1 d
    have ne : center y ≠ leaves i y := by intro eq; have := edge i y; rw [eq,G.loopless] at this; contradiction
    exact ⟨_,reachTrans p (reachTrans q step),by simp [ne]⟩
  · obtain ⟨D,p,h,_⟩ := play (fun _ => false)
    let Z := fun j => A j + totalPebbles (fun i => half (B i) j)
    have sz : 8 ≤ totalPebbles Z := by rw [show totalPebbles Z = _ from pooledMass A (fun i => half (B i))]; exact cost
    obtain ⟨E,q,win⟩ := copyDelivery _ ci ce (lemke1_pebbling_le_8 Z y sz) h
    exact ⟨_,reachTrans p q,win⟩
  · obtain ⟨D,p,central,kept⟩ := play (fun u => decide (u=i))
    let X := fun v => D (pr i v)
    have order : List.finRange 16 = (List.finRange 8).map inner ++ (List.finRange 8).map outer := by decide
    have split : totalPebbles X = totalPebbles (fun j => D (center j)) + totalPebbles (fun j => D (leaves i j)) := by
      simp only [totalPebbles,order,List.map_append,List.map_map,List.sum_append,Function.comp_def,X,inside,outside]
    let q := fun u : Fin m => fun j => if u=i then 0 else half (B u) j
    have lower : ∀ j, A j + totalPebbles (fun u => q u j) ≤ D (center j) := by simpa [q] using central
    have a := totalMono lower; rw [pooledMass] at a
    have eq : (fun u => totalPebbles (q u)) = (fun u => if u=i then 0 else totalPebbles (half (B u))) := by
      funext u; by_cases e : u=i <;> simp [q,e,totalPebbles,List.map_const']
    rw [eq] at a
    have b := totalMono (kept i (by simp))
    change totalPebbles A + heldSum (fun j => totalPebbles (half (B j))) i ≤ totalPebbles (fun j => D (center j)) at a
    have enough : 16 ≤ totalPebbles X := by omega
    obtain ⟨E,path,win⟩ := copyDelivery (pr i) (pi i) (pe i) (prismBound y X enough) (fun _ => Nat.le_refl _)
    rw [inside] at win
    exact ⟨E,reachTrans p path,win⟩

end GrahamPebbling.LemkeStar
