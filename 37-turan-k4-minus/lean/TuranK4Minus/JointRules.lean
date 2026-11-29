import TuranK4Minus.JointEval
import TuranK4Minus.OrbitRule

set_option exponentiation.threshold 4096
namespace TuranK4Minus.JointRules
open FlagBound Orders Layout7 Canon7 Components DotScore Contracted RouteFacts OrbitRule
open CurvatureRecord WeightedTransfer
open JointData.Roots (p q D)

def add (a b : Rule k) : Rule k where
  term G l := a.term G l+b.term G l
  value x y := a.value x y+b.value x y
  map G u l := by rw [a.map,b.map]
  reference m e h := by rw [a.reference _ _ h,b.reference _ _ h]

private theorem reorient (F : Hypergraph3 7 → Layout → Int)
    (mp : ∀ G (u : Fin 7 → Fin 7) l, F (G.pullback u) l=F G (l.map u))
    (k : Part) (m : Nat) (e : Entry) (ok : refTest k e=true) :
    F (graph m) e.1=F (graph (Orbit.image e.2.1 m)) labels := by
  simp only [refTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have pair := ok.1.1.1.1.1
  let pp : Fin 5040 := ⟨e.2.1,ok.1.1.1.2⟩
  have eq : asPerm e.2.1=pp := Fin.ext (Nat.mod_eq_of_lt pp.isLt)
  rw [eq] at pair
  rw [← pair,← mp]
  exact congrArg (fun G => F G e.1) (ImageGraph.pull_image pp m).symm

private theorem edge_map (G : Hypergraph3 7) (u : Fin 7 → Fin 7) (l : Layout) :
    edgeTerm P0 Q0 (G.pullback u) l = edgeTerm P0 Q0 G (l.map u) := by
  match l with
  | [_,_,_,_,_,_,_] | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

def edgeRule : Rule .three where
  term := edgeTerm P0 Q0
  value a _ := (if a.testBit 0 then (Q0 : Int) else 0) - P0
  map := edge_map
  reference m e h := by
    rw [reorient _ edge_map _ _ _ h]
    change (if (Orbit.image e.2.1 m).testBit 0 then (Q0 : Int) else 0)-P0 = _
    simp only [Nat.testBit_and,show (needA .three).testBit 0=true by decide,Bool.and_true]

private theorem degree_normal (m : Nat) :
    root5.term (graph m) labels = JointEval.number .degree (m &&& needA .degree) 0 := by
  have pref := Prefix7.mask_slots 5 10 Prefix7.lhs5.get (by unfold Prefix7.Slots; decide +kernel) m
  let n := GramRecord.flagMask 5 10 ((graph m).pullback Prefix7.lhs5.get)
  change ((2*q*D : Nat) : Int)*degAt n*((if m.testBit 30 then (1:Int) else 0)-(if m.testBit 31 then (1:Int) else 0)) +
    ((2*D*floorAt n : Nat) : Int)*((q : Int)*(if m.testBit 30 then 1 else 0)-p) +
    ((2*q*(D/100000000)*ceilingAt n : Nat) : Int)*(28688849-100000000*(if m.testBit 30 then 1 else 0)) = _
  dsimp only [n]; rw [pref]
  have lo : needA .degree &&& 1023 = 1023 := by decide
  have b30 : (needA .degree).testBit 30=true := by decide
  have b31 : (needA .degree).testBit 31=true := by decide
  have low : m &&& 1023=m%1024 := Nat.and_two_pow_sub_one_eq_mod m 10
  simp only [JointEval.number,Nat.and_assoc,lo,Nat.testBit_and,b30,b31,Bool.and_true,low]

def degreeRule : Rule .degree where
  term := root5.term
  value := JointEval.number .degree
  map := fun G u l => root5.natural G u l
  reference m e h := by
    rw [reorient _ (fun G u l => root5.natural G u l) _ _ _ h,degree_normal]; rfl

def rule : (k : Part) → Rule k
  | .one => JointBlocks.model.rule .one
  | .three => add (JointBlocks.model.rule .three) edgeRule
  | .five => JointBlocks.model.rule .five
  | .degree => degreeRule

theorem number_eq (k : Part) (a b : Nat) : (rule k).value a b = JointEval.number k a b := by
  cases k with
  | degree => rfl
  | one => exact JointBlocks.value_eq _ _ _
  | five => exact JointBlocks.value_eq _ _ _
  | three =>
    change JointBlocks.model.value .three (_,_) + _ = JointBlocks.value .three _ _ + _
    rw [JointBlocks.value_eq]; rfl

theorem split_score (G : Hypergraph3 7) :
    CurvatureRecord.score JointBlocks.model.rows G =
      s [.one,.three,.five,.degree] (fun k => s layouts ((rule k).term G)) +
      s layouts (root6.term G) := by
  let ks : List Part := [.one,.three,.five,.degree]
  have same (l : Layout) (hl : l∈layouts) :
      raw P0 Q0 JointBlocks.model.rows G l + correction.term G l =
      s ks (fun k => (rule k).term G l)+root6.term G l := by
    rw [MatrixScore.at_layout _ _ _ _ _ hl]
    let V k := JointBlocks.model.value k (keys k G l)
    let E := edgeTerm P0 Q0 G l
    change E + (V .one + (V .three + (V .five + 0))) + (root5.term G l+root6.term G l) =
      V .one + ((V .three + E) + (V .five+(root5.term G l+0))) + root6.term G l
    omega
  have eq : CurvatureRecord.score JointBlocks.model.rows G =
      s layouts (fun l => s ks (fun k => (rule k).term G l)+root6.term G l) :=
    congrArg List.sum (List.map_congr_left same)
  rw [eq,s_add,s_comm]

end TuranK4Minus.JointRules
