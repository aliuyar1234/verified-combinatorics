import TuranK4Minus.JointTables.B0
import TuranK4Minus.JointTables.B1
import TuranK4Minus.JointTables.B2
import TuranK4Minus.JointTables.B3
import TuranK4Minus.JointTables.B4
import TuranK4Minus.JointTables.B5
import TuranK4Minus.JointTables.B6
import TuranK4Minus.JointTables.B7
import TuranK4Minus.JointTables.B8
import TuranK4Minus.JointTables.B9
import TuranK4Minus.JointTables.B10
import TuranK4Minus.JointTables.B11
import TuranK4Minus.JointTables.B12
import TuranK4Minus.JointTables.B13
import TuranK4Minus.CurvatureRecord
import TuranK4Minus.FastFive

namespace TuranK4Minus.JointBlocks
open MatrixScore JointCache Components Layout7 Factors FlagBound
open JointData.Roots (q)

def tables : Blocks
  | 0 => JointCache.B0.checked
  | 1 => JointCache.B1.checked
  | 2 => JointCache.B2.checked
  | 3 => JointCache.B3.checked
  | 4 => JointCache.B4.checked
  | 5 => JointCache.B5.checked
  | 6 => JointCache.B6.checked
  | 7 => JointCache.B7.checked
  | 8 => JointCache.B8.checked
  | 9 => JointCache.B9.checked
  | 10 => JointCache.B10.checked
  | 11 => JointCache.B11.checked
  | 12 => JointCache.B12.checked
  | 13 => JointCache.B13.checked
  | k+14 => by
    have off : ¬k+14<dimensions.size := by change ¬k+14<14; omega
    rw [getElem!_neg dimensions _ off]
    exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0⟩,fun i j hi _ => by change i<0 at hi; omega⟩

def model := JointCache.gram tables (fun _ => 2*q)

def owner : Kind → Nat → Nat
  | .one,_ => 0
  | .three,a => if a<starts[2]! then 1 else 2
  | .five,a => FastFive.owner a

def value (k : Kind) (a b : Nat) := ((2*q : Nat) : Int)*model.dot (owner k a) a b

private theorem member (k : Kind) (a : Nat) : owner k a ∈ types k := by
  cases k with
  | one => change 0 ∈ [0]; decide
  | three => change (if a<starts[2]! then 1 else 2) ∈ [1,2]; split <;> decide
  | five => change FastFive.owner a ∈ [3,4,5,6,7,8,9,10,11,12,13]; unfold FastFive.owner; split <;> (repeat' split) <;> decide

private theorem unique (k : Kind) (t : Nat) (ht : t∈types k) (a) (hit : inside t a) : owner k a=t := by
  have bound (s : Kind) : ∀ t ∈ types s, starts[t]!+dimensions[t]!≤2048 := by cases s <;> decide
  have max := bound k t ht
  unfold inside at hit
  have all (s : Kind) : ∀ i : Fin 2048, ∀ t ∈ types s, inside t i → owner s i=t := by
    cases s <;> decide +kernel
  exact all k ⟨a,by omega⟩ t ht hit

theorem value_eq (k : Kind) (a b : Nat) : model.value k (a,b) = value k a b := by
  unfold MatrixScore.Gram.value value
  let F (t : Nat) := ((2*q : Nat) : Int)*model.dot t a b
  change s (types k) F = F (owner k a)
  have eq : s (types k) F = s (types k) (fun t => if t=owner k a then F t else 0) := by
    apply congrArg List.sum; apply List.map_congr_left; intro t ht
    by_cases h : t=owner k a
    · simp [h]
    · have off : ¬inside t a := fun z => h (unique k t ht a z).symm
      simp [F,model,gram,off,h]
  rw [eq,Variations.select _ _ _ (by cases k <;> decide),ite_eq_left (member k a)]

theorem symmetric (k : Kind) (a b : Nat) : value k a b = value k b a := by
  simp only [← value_eq,MatrixScore.Gram.value]
  apply congrArg List.sum; apply List.map_congr_left; intro t ht
  have small (s : Kind) : ∀ t ∈ types s, t<14 := by cases s <;> decide
  rw [model.correct _ (small k _ ht), model.correct _ (small k _ ht)]
  congr 1; apply congrArg List.sum; apply List.map_congr_left; intro j _; exact Int.mul_comm _ _

theorem zero_left (k : Kind) (b : Nat) : value k 0 b = 0 := by
  have positive (s : Kind) : ∀ t ∈ types s, 0<starts[t]! := by cases s <;> decide
  have hi := positive k _ (member k 0)
  have off : ¬inside (owner k 0) 0 := fun h => by have := h.1; omega
  simp [value,model,gram,off]

end TuranK4Minus.JointBlocks
