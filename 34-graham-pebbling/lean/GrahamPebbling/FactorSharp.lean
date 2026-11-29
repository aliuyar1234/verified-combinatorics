import GrahamPebbling.Ancestry
import GrahamPebbling.FactorMulti

namespace GrahamPebbling

private def source (r : Fin 8) : Fin 8 := ⟨(#[7,4,0,1,1,1,1,1] : Array Nat)[r.val]?.getD 0 % 8,by omega⟩
private def helpers (r v : Fin 8) : Nat :=
  ((#[#[0,0,1,1,1,1,0,0],#[0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,0,1],#[0,0,0,0,1,1,1,1],#[0,0,0,0,0,0,0,0],#[0,0,0,1,1,0,1,1],#[0,0,0,1,1,1,0,1],#[0,0,0,1,1,1,1,0]] : Array (Array Nat))[r.val]?.getD #[])[v.val]?.getD 0
private def rate (r : Fin 8) := if r=1 ∨ r=4 then 8 else 4
private def guarded (r : Fin 8) := together (pile (source r) (rate r - 1)) (helpers r)

private theorem guardFails (r : Fin 8) : ¬ lemke.RootSolvable (guarded r) r := by
  have closed : ∀ i : Fin 8, solveWithin lemke i (guarded i) (totalPebbles (guarded i)) = false := by
    decide +kernel
  rintro ⟨D,p,got⟩
  have w := solveWithinComplete p got _ (Nat.le_refl _)
  rw [closed] at w; contradiction

/-- Exact rooted threshold for any positive number of requested pebbles.
Published vertices 2 and 5 are the two diameter-three targets. -/
def factorThreshold (r : Fin 8) (t : Nat) :=
  if r=1 ∨ r=4 then 8*t else 4*t+4

theorem lemkeFactorSharp (r : Fin 8) (t : Nat) (pos : 0<t) :
    (∀ C, factorThreshold r t ≤ totalPebbles C → lemke.RootReachableAt C r t) ∧
    ∃ C, totalPebbles C + 1 = factorThreshold r t ∧ ¬lemke.RootReachableAt C r t := by
  refine ⟨lemkeFactorMulti r t,?_⟩
  let C := together (pile (source r) (rate r*t-1)) (helpers r)
  have z : ∀ i, helpers i (source i) = 0 := by decide
  have data : ∀ i, totalPebbles (helpers i) = (if i=1 ∨ i=4 then 0 else 4) := by decide
  have positive : 0 < rate r*t := Nat.mul_pos (by unfold rate; split <;> decide) pos
  refine ⟨C,?_,?_⟩
  · rw [show totalPebbles C = _ from Fiber.totalAdd _ _,Fiber.sumHit,data]
    unfold rate factorThreshold at *; split <;> omega
  · intro win
    have p := independentPayments (s := source r) (guardFails r) t C
      (fun v ne => by simp [C,guarded,together,pile,ne]) win
    simp only [C,guarded,together,pile,ite_true,z,Nat.add_zero] at p
    have eq : rate r-1+1 = rate r := by unfold rate; split <;> decide
    rw [eq] at p; omega

/-- Already-delivered pebbles receive four units of credit at the six
radius-two roots. This is the stronger row inequality used by the search. -/
theorem sharpRowDelivery {r : Fin 8} (first : r ≠ 1) (second : r ≠ 4) (t) (C : Fin 8 → Nat)
    (mass : 4*t+4 ≤ totalPebbles C + 3*C r) : lemke.RootReachableAt C r t := by
  by_cases enough : t ≤ C r
  · exact ⟨_,.refl _,enough⟩
  · let P := pile r (C r)
    let R := fun j => C j-P j
    have eq : together P R = C := by
      funext j; by_cases e : j=r <;> simp [together,P,R,pile,e] <;> omega
    have size := Fiber.totalAdd P R
    rw [eq,show totalPebbles P = _ from Fiber.sumHit _ _] at size
    have rest : lemke.RootReachableAt R r (t-C r) := by
      apply lemkeFactorMulti; simp [first,second]; omega
    have own : lemke.RootReachableAt P r (C r) := ⟨_,.refl _,by simp [P,pile]⟩
    obtain ⟨E,q,ok⟩ := supplyAdd (deliverPile own) (deliverPile rest)
    exact ⟨_,eq ▸ q,by have := ok r; simp [together,pile] at this; omega⟩

end GrahamPebbling
