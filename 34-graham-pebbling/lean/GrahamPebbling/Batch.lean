import GrahamPebbling.FiberTransfer

namespace GrahamPebbling.Batch
open FactorCheck

structure Offer {n} (G : FinGraph n) (r : Fin n) (t : Nat) where
  stock : Fin n → Nat
  delivers : G.RootReachableAt stock r t

def bundle {n G} {r : Fin n} (ps : List (Packet G r)) : Offer G r ps.length where
  stock := stockSum ps Packet.input
  delivers := by
    induction ps with
    | nil => exact ⟨_,.refl _,Nat.zero_le _⟩
    | cons p ps ih =>
      obtain ⟨D,q,ok⟩ := supplyAdd (deliverPile (G := G) (r := r) (k := 1) ⟨_,p.reach,by simp [pile]⟩) (deliverPile ih)
      exact ⟨D,q,by have := ok r; simpa [pile,together,Nat.add_comm] using this⟩

def check {n G} {r : Fin n} {t} (ps : Array (Offer G r t)) (size : Nat)
    (l h : Fin n → Nat) : Test n → Bool
  | .small => decide (totalPebbles h < size)
  | .use j => (ps[j]?).any fun p => decide (∀ u, p.stock u ≤ l u)
  | .split v k a b => check ps size l (set h v k) a && check ps size (set l v (k+1)) h b

theorem checked {n G} {r : Fin n} {t ps k l h}
    (tree : Test n) (ok : check (G := G) (r := r) (t := t) ps k l h tree = true)
    (C : Fin n → Nat) (low : ∀ v, l v ≤ C v) (high : ∀ v, C v ≤ h v)
    (mass : k ≤ totalPebbles C) : G.RootReachableAt C r t := by
  induction tree generalizing l h with
  | small =>
    have bad : totalPebbles h < k := of_decide_eq_true ok
    have le (xs : List (Fin n)) : (xs.map C).sum ≤ (xs.map h).sum := by
      induction xs with
      | nil => simp
      | cons v vs ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (high v) ih
    have z := le (List.finRange n); change totalPebbles C ≤ totalPebbles h at z; omega
  | use j =>
    cases eq : ps[j]? with
    | none => simp [check,eq] at ok
    | some p =>
      have w : ∀ u, p.stock u ≤ l u := by simpa [check,eq] using ok
      exact reachableAtMonotone p.delivers (fun u => Nat.le_trans (w _) (low _))
  | split v m a b ha hb =>
    obtain ⟨wa,wb⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : C v ≤ m
    · apply ha wa low _; intro u; by_cases q : u=v <;> simp [FactorCheck.set,q,e,high]
    · apply hb wb _ high; intro u; by_cases q : u=v
      · subst u; simp only [FactorCheck.set,ite_true]; omega
      · simp [FactorCheck.set,q,low]

/-- Remove a cheap pile when one exists. The bounded remainder check only
needs to handle piles smaller than a single direct route payment. -/
theorem cheapInduction {r : Fin 8} (d : Fin 8 → Nat)
    (paths : ∀ v, Route lemke v r (d v)) (cheap : ∀ v, 2^(d v) ≤ 4)
    (small : ∀ t C, (∀ v, C v ≤ 2^(d v)-1) → 4*t+4 ≤ totalPebbles C →
      lemke.RootReachableAt C r t)
    (t : Nat) (C : Fin 8 → Nat) (mass : 4*t+4 ≤ totalPebbles C) :
    lemke.RootReachableAt C r t := by
  induction t generalizing C with
  | zero => exact ⟨_,.refl _,Nat.zero_le _⟩
  | succ t ih =>
    by_cases havePile : ∃ v, 2^(d v) ≤ C v
    · obtain ⟨v,hv⟩ := havePile
      let P := pile v (2^(d v))
      let rest := fun j => C j - P j
      have eq : together P rest = C := by
        funext j; by_cases e : j=v <;> simp [together,P,rest,pile,e] <;> omega
      have size := Fiber.totalAdd P rest
      rw [eq,show totalPebbles P = _ from Fiber.sumHit _ _] at size
      have enough : 4*t+4 ≤ totalPebbles rest := by have := cheap v; omega
      have route := routeBatch (paths v) 1
      rw [Nat.mul_one] at route
      obtain ⟨D,p,ok⟩ := supplyAdd (deliverPile (G := lemke) (r := r) (k := 1) ⟨_,route,by simp [pile]⟩)
        (deliverPile (ih rest enough))
      refine ⟨D,eq ▸ p,?_⟩
      have := ok r; simp [together,pile] at this; omega
    · exact small _ _ (fun v => by have := Nat.lt_of_not_ge (fun h => havePile ⟨v,h⟩); omega) mass

end GrahamPebbling.Batch
