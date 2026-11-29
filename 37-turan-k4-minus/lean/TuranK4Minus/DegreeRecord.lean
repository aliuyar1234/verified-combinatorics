import TuranK4Minus.RecordGate
import TuranK4Minus.DegreeBound
import TuranK4Minus.DegreeData

namespace TuranK4Minus.DegreeRecord
open FlagBound Orders Factors Sampling
open GramRecord (flagMask)
set_option maxRecDepth 16000

def value (t j id : Nat) : Int :=
  if starts[t]! ≤ id ∧ id < starts[t]! + dimensions[t]! then
    match (List.range 5).find? (fun i => ((DegreeData.columnKeys[t]! >>> (9*i)) &&& 511) = j+1) with
    | none => 10^8 * GramRecord.value t j id
    | some i => ScoreTable.signed ((DegreeData.coefficients (id-1) >>> (60*i)) &&& (2^60-1))
  else 0

def factorRow (t j : Nat) : Row :=
  if t = 0 then .one (fun H => value t j (flag1 (flagMask 4 4 H)))
  else if t < 3 then .three (fun H => value t j (flag3 (flagMask 5 10 H)))
  else .five (fun H => value t j (flag5 (flagMask 6 20 H)))

def p : Nat := 28688848221
def q : Nat := 100000000000

def rows : List (Nat × Row) :=
  (List.range 14).flatMap fun t => (List.range dimensions[t]!).map fun j => (q,factorRow t j)

def degreeValue (m : Nat) := ScoreTable.signed
  (((DegreeData.degreeChunks[m/32]?.getD 0) >>> (64*(m%32))) &&& (2^64-1))

def degree : DegreeRow where
  limit := q*10^15*DegreeData.maxWeight
  multiplier G := (q*10^15 : Nat) * degreeValue (flagMask 5 10 G)
  bounded G := by
    let m := flagMask 5 10 G
    have bound : -(DegreeData.maxWeight : Int) ≤ degreeValue m ∧ degreeValue m ≤ DegreeData.maxWeight := by
      by_cases h : m < 1024
      · have all : ∀ i : Fin 1024, -(DegreeData.maxWeight : Int) ≤ degreeValue i ∧
            degreeValue i ≤ DegreeData.maxWeight := by decide +kernel
        exact all ⟨m,h⟩
      · have off : 32 ≤ m/32 := by omega
        have size : DegreeData.degreeChunks.size = 32 := rfl
        have empty : DegreeData.degreeChunks[m/32]? = none := by
          apply Array.getElem?_eq_none; omega
        simp [degreeValue,empty,ScoreTable.signed,DegreeData.maxWeight]
    have left := Int.mul_le_mul_of_nonneg_left bound.1 (Int.natCast_nonneg (q*10^15))
    have right := Int.mul_le_mul_of_nonneg_left bound.2 (Int.natCast_nonneg (q*10^15))
    simpa only [Int.natCast_mul,Int.mul_neg] using And.intro left right

def term (H : Hypergraph3 n) (l : List (Fin n)) :=
  raw (p*10^30) (q*10^30) rows H l + degree.onList H l

def score (G : Hypergraph3 7) := s (arrangements 7 labels) (term G)

theorem invariant (t : Fin 5040) (G : Hypergraph3 7) :
    score (G.pullback (Canon7.vertex t)) = score G := by
  have h := GramRecord.sum_perm (perm_arrangements 7 (GramRecord.vertex_permutation t)) (term G)
  rw [arrangements_map _ (GramRecord.vertex_injective t)] at h
  let v := Canon7.vertex t
  have mapped (l : List (Fin 7)) : term (G.pullback v) l = term G (l.map v) := by
    unfold term; rw [raw_map,deg_map]
  calc score (G.pullback v) = s (arrangements 7 labels) (fun l => term G (l.map v)) :=
          congrArg List.sum (List.map_congr_left (fun l _ => mapped l))
       _ = s ((arrangements 7 labels).map (List.map v)) (term G) := by
          simp only [s,List.map_map,Function.comp_def]
       _ = score G := h

/-- The finite verification obligation for the integer record, including its signed degree row. -/
theorem of_host_scores (checked : ∀ i : Fin 8157, score (Canon7.graph (Orbit.host i)) ≤ 0) :
    Target_Turan_K4Minus p q := by
  have h := Canon7.of_representatives (fun G => score G ≤ 0) checked
    (fun t G hi => (invariant t G) ▸ hi)
  have all := all_orders_of_degrees rows degree h
  intro n H hf
  have le := all n H hf
  have h' : 10^30 * (q * H.orderedEdgeCount) ≤ 10^30 * (p * (n*n*n)) := by
    simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using le
  exact Nat.le_of_mul_le_mul_left h' (by decide)

end TuranK4Minus.DegreeRecord
