import TuranK4Minus.JointBound
import TuranK4Minus.RecordGate
import TuranK4Minus.JointData.Roots
import TuranK4Minus.JointData.Ceiling
import TuranK4Minus.CeilingRows
import TuranK4Minus.Record7

namespace TuranK4Minus.CurvatureRecord
open FlagBound Orders Sampling Weighted WeightedTransfer Variations
open JointData.Roots (p q D)
open GramRecord (flagMask)

def scale : Nat := 2*D^2
def P0 := p*scale
def Q0 := q*scale

def degAt (m : Nat) := ScoreTable.signed (JointData.Roots.signed5 m)
def floorAt := JointData.Roots.floor5
def ceilingAt := JointData.Ceiling.weight
def curvAt (j m : Nat) := (JointData.Roots.curve6 m >>> (64*j)) &&& 0xffffffffffffffff

private theorem degBound (m) : (degAt m).natAbs ≤ 2^64 := by
  have bound (x : Nat) : (ScoreTable.signed x).natAbs ≤ x+1 := by
    unfold ScoreTable.signed; split <;> simp <;> omega
  exact Nat.le_trans (bound _) (Nat.succ_le_succ Nat.and_le_right)

def degree : DegreeRow where
  multiplier G := (2*q*D : Nat)*degAt (flagMask 5 10 G)
  limit := 2*q*D*2^64
  bounded G := by
    let m := flagMask 5 10 G
    have ab : ((degAt m).natAbs : Int) ≤ (2^64 : Nat) := by exact_mod_cast degBound m
    have hh := Int.natAbs_eq (degAt m)
    have lo : -((2^64 : Nat) : Int) ≤ degAt m := by omega
    have hi : degAt m ≤ ((2^64 : Nat) : Int) := by omega
    have l := Int.mul_le_mul_of_nonneg_left lo (Int.natCast_nonneg (2*q*D))
    have h := Int.mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg (2*q*D))
    simpa only [Int.natCast_mul, Int.mul_neg] using And.intro l h

def floor : FloorRow where
  multiplier G := 2*D*floorAt (flagMask 5 10 G)
  limit := 2*D*(2^64-1)
  bounded G := Nat.mul_le_mul_left _ Nat.and_le_right

def ceiling : FloorRow where
  multiplier G := 2*q*(D/100000000)*ceilingAt (flagMask 5 10 G)
  limit := 2*q*(D/100000000)*(2^64-1)
  bounded G := Nat.mul_le_mul_left _ Nat.and_le_right

private theorem upper : Target_Turan_K4Minus 28688849 100000000 := by
  intro n H hf
  have h := Record7.checked n H hf
  omega

inductive Direction where | first | second | third deriving DecidableEq

def Direction.slot : Direction → Nat | .first => 0 | .second => 1 | .third => 2

def Direction.distribution : Direction → Move
  | .first => [(0,1),(1,1),(2,-2)]
  | .second => [(0,1),(1,2),(2,-3)]
  | .third => [(0,1),(1,1),(2,-1),(3,-1)]

def curve (dir : Direction) : CurvatureRow where
  move := dir.distribution
  balance := by cases dir <;> decide
  multiplier G := q*D*curvAt dir.slot (flagMask 6 20 G)
  limit := q*D*(2^64-1)
  bounded G := Nat.mul_le_mul_left _ Nat.and_le_right

def root5 := ((signed degree).add (floor.correction p q)).add (ceiling.ceiling 28688849 100000000)
def root6 := (((curve .first).correction).add (curve .second).correction).add (curve .third).correction
def correction := root5.add root6

private theorem floor_scaled : (floor.correction p q).Valid P0 Q0 (fun _ => 2*q*floor.limit) := by
  intro n H v M hf proper hw best gap
  have sp : 0 < scale := by decide
  have hsp : (0 : Int) < scale := by exact_mod_cast sp
  have smaller : Proper p q H := by
    intro keep small u
    have h := proper keep small u
    unfold boundOn at h ⊢
    apply Nat.le_of_mul_le_mul_left (c := scale) _ sp
    simpa only [Q0,P0,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  apply floor.valid p q H v M hf smaller hw best
  have scaled : (scale : Int)*((p : Int)*M^3) < (scale : Int)*((q : Int)*cubic H (fun i => (v i : Int))) := by
    simpa only [P0,Q0,Int.natCast_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using gap
  exact Int.lt_of_mul_lt_mul_left scaled (Int.le_of_lt hsp)

theorem valid : ∃ cost, correction.Valid P0 Q0 cost := by
  let f (d : Direction) (n : Nat) := 6*(curve d).limit*(Move.size (curve d).move)^3*n
  refine ⟨fun n => ((2*degree.limit+2*q*floor.limit)+2*100000000*ceiling.limit) + (f .first n+f .second n+f .third n),?_⟩
  exact Correction.add_valid _ _ (Correction.add_valid _ _ (Correction.add_valid _ _ (signed_valid degree) floor_scaled)
    (ceiling.ceiling_valid P0 Q0 28688849 100000000 upper))
    (Correction.add_valid _ _ (Correction.add_valid _ _ ((curve .first).valid P0 Q0) ((curve .second).valid P0 Q0))
      ((curve .third).valid P0 Q0))


def score (rows : List (Nat × Row)) (G : Hypergraph3 7) :=
  s (arrangements 7 labels) (fun l => raw P0 Q0 rows G l+correction.term G l)

theorem transfer (rows : List (Nat × Row))
    (checked : ∀ i : Fin 8157, score rows (Canon7.graph (Orbit.host i)) ≤ 0) :
    Target_Turan_K4Minus p q := by
  have invariant (t : Fin 5040) (G : Hypergraph3 7) :
      score rows (G.pullback (Canon7.vertex t)) = score rows G := by
    let f l := raw P0 Q0 rows G l+correction.term G l
    have h := GramRecord.sum_perm (perm_arrangements 7 (GramRecord.vertex_permutation t)) f
    rw [arrangements_map _ (GramRecord.vertex_injective t)] at h
    unfold score
    simp only [raw_map,correction.natural]
    simpa only [s,List.map_map,Function.comp_def,f] using h
  have finite := Canon7.of_representatives (fun G => score rows G ≤ 0) checked
    (fun t G hi => (invariant t G) ▸ hi)
  obtain ⟨cost,h⟩ := valid
  have all := WeightedTransfer.all_orders P0 Q0 rows correction cost h finite
  intro n H hf
  apply Nat.le_of_mul_le_mul_left (c:=scale) _ (by decide)
  simpa only [P0,Q0,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using all n H hf

end TuranK4Minus.CurvatureRecord
