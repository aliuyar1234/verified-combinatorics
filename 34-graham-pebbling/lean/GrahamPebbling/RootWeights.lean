import GrahamPebbling.Features
import GrahamPebbling.Prism

namespace GrahamPebbling
open Fiber

private theorem addScore {n} (w A B : Fin n → Nat) :
    score w (together A B) = score w A + score w B := by
  unfold score
  have eq : (fun v => w v*together A B v) = together (fun v => w v*A v) (fun v => w v*B v) :=
    funext fun v => Nat.mul_add ..
  rw [eq,totalAdd]

private theorem pileScore {n} (w : Fin n → Nat) (u : Fin n) (k) :
    score w (pile u k) = w u*k := by
  have eq : (fun v => w v*pile u k v) = pile u (w u*k) := by
    funext v; by_cases e : v=u <;> simp [pile,e]
  simp [score,eq,sumHit]

/-- A whole-fiber energy bound with its exact rounding allowance. Once all
positive-weight nonroot piles are singletons, at most the sum of their weights
is stranded outside the target. -/
theorem rootedWeightDelivery {n} {G : FinGraph n} (r : Fin n) (w : Fin n → Nat)
    (parents : ∀ u, u ≠ r → 0 < w u → ∃ v, G.adj u v = true ∧ 2*w u ≤ w v)
    (t : Nat) (C : Fin n → Nat)
    (over : w r*(t-1) + totalPebbles (fun v => if v=r then 0 else w v) < score w C) :
    G.RootReachableAt C r t := by
  classical
  by_cases done : t ≤ C r
  · exact ⟨_,.refl _,done⟩
  · by_cases has : ∃ u, u ≠ r ∧ 0 < w u ∧ 2 ≤ C u
    · obtain ⟨u,_,positive,pair⟩ := has
      obtain ⟨v,e,inc⟩ := parents u (by assumption) positive
      let rest := fun j => C j-pile u 2 j
      have eq : together (pile u 2) rest = C := by
        funext j; by_cases h : j=u <;> simp [together,rest,pile,h] <;> omega
      let D := together (pile v 1) rest
      have path : G.PebbleReach C D := eq ▸ liftReach (moveBatch e 1) rest
      have small : totalPebbles D < totalPebbles C := by
        rw [← eq,totalAdd,sumHit]; simp [totalAdd,sumHit]
      have sufficient : w r*(t-1) + totalPebbles (fun j => if j=r then 0 else w j) < score w D := by
        rw [← eq,addScore,pileScore] at over
        simp only [D,addScore,pileScore,Nat.mul_one]; omega
      obtain ⟨E,q,ok⟩ := rootedWeightDelivery r w parents t D sufficient
      exact ⟨E,reachTrans path q,ok⟩
    · have bound (j) : w j*C j ≤ together (pile r (w r*(t-1))) (fun v => if v=r then 0 else w v) j := by
        by_cases e : j=r
        · subst j; simp only [pile,together,ite_true,Nat.add_zero]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp [together,pile,e]
          by_cases z : w j=0
          · simp [z]
          · have k : C j ≤ 1 := by
              apply Nat.le_of_not_gt; intro h; exact has ⟨j,e,by omega,h⟩
            simpa using Nat.mul_le_mul_left (w j) k
      have upper := totalMono bound
      rw [totalAdd,sumHit] at upper; unfold score at over; omega
termination_by totalPebbles C

end GrahamPebbling
