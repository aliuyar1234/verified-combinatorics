import Folkman.Gram
import Folkman.BasisData

namespace Folkman.Solution.RoundTwo.Basis
open Gram

abbrev Class := Fin 10
def classes := List.finRange 10
abbrev Vector := Class → Nat → Int

def classSum (x : Vector) (i : Class) := total (List.range (counts i)) (x i)
def correction (m : Class → Class → Int) (v : Class → Int) (i : Class) :=
  total classes fun j => m i j * v j

def forward (x : Vector) : Vector := fun i a => 13*x i a + correction kernel (classSum x) i
def backward (x : Vector) : Vector := fun i a =>
  denominator * x i a - correction inverseTerm (classSum x) i

theorem denominator_pos : 0 < denominator := by decide +kernel

set_option maxHeartbeats 0 in
private theorem table : ∀ i j : Class,
    13 * inverseTerm i j + total classes (fun k => kernel i k * (counts k : Int) * inverseTerm k j)
     = denominator * kernel i j := by decide +kernel

private theorem sum_const (l : List α) (c : Int) : total l (fun _ => c) = (l.length : Int)*c := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change c + total l _ = ((l.length+1 : Nat) : Int)*c
    rw [ih]
    simp [Int.add_mul,Int.add_comm]

private theorem summed (x : Vector) (k : Class) :
    classSum (backward x) k = denominator * classSum x k -
      (counts k : Int) * correction inverseTerm (classSum x) k := by
  change total (List.range (counts k)) (fun j => denominator*x k j-correction inverseTerm (classSum x) k) =
    denominator * total (List.range (counts k)) (x k) - _
  simp only [Int.sub_eq_add_neg, sum_add, sum_mul, sum_const, List.length_range]
  grind

/-- A two-sided change of variables is unnecessary. This explicit integer
right inverse up to a positive scale covers every vector after rescaling. -/
theorem right_inverse (x : Vector) (i : Class) (a : Nat) :
    forward (backward x) i a = 13*denominator*x i a := by
  have exchange (v : Class → Int) :
      total classes (fun k => kernel i k * (counts k : Int) * correction inverseTerm v k) =
      total classes (fun j => (denominator*kernel i j-13*inverseTerm i j)*v j) := by
    unfold correction
    simp only [← sum_mul]
    rw [sum_swap]
    congr 1
    funext j
    conv => lhs; arg 2; ext k; rw [show kernel i k * (counts k : Int) *
      (inverseTerm k j * v j) = v j * (kernel i k * (counts k : Int) * inverseTerm k j) by grind]
    rw [sum_mul]
    have eq := table i j
    grind
  unfold forward
  simp only [summed,correction]
  let v := classSum x
  change 13 * backward x i a + total classes (fun k => kernel i k *
    (denominator * v k - (counts k : Int) * correction inverseTerm v k)) = _
  have dist (k : Class) : kernel i k * (denominator*v k-(counts k : Int)*correction inverseTerm v k) =
      denominator*(kernel i k*v k) + (-1)*(kernel i k*(counts k : Int)*correction inverseTerm v k) := by grind
  simp only [dist,sum_add,sum_mul,exchange]
  conv => lhs; rw [show total classes (fun j => (denominator*kernel i j-13*inverseTerm i j)*v j) =
      total classes (fun j => denominator*(kernel i j*v j) + (-13)*(inverseTerm i j*v j)) by
        congr 1; funext j; grind]
  simp only [sum_add,sum_mul,backward,correction]
  change 13*(denominator*x i a-total classes (fun j => inverseTerm i j*v j)) + _ = _
  grind

end Folkman.Solution.RoundTwo.Basis
