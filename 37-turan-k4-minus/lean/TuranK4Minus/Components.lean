import TuranK4Minus.Prefix7

namespace TuranK4Minus.Components
open FlagBound Orders DotScore Layout7 DegreeRecord Contracted
inductive Part where | one | three | five | degree deriving DecidableEq

def Part.kind : Part → Kind
  | .one => .one
  | .three => .three
  | .five | .degree => .five

def types : Kind → List Nat
  | .one => [0]
  | .three => [1,2]
  | .five => [3,4,5,6,7,8,9,10,11,12,13]

def matrix (lut : Lookup) (k : Kind) (ids : Nat × Nat) :=
  (q : Int)*s (types k) (fun t => lut.dot t ids.1 ids.2)

def feature (lut : Lookup) (part : Part) (G : Hypergraph3 7) (l : Layout) : Int :=
  match part with
  | .degree => DegreeRecord.degree.onList G l
  | .three => matrix lut .three (keys .three G l) + edgeTerm (p*10^30) (q*10^30) G l
  | .one => matrix lut .one (keys .one G l)
  | .five => matrix lut .five (keys .five G l)

private theorem s_append {α : Type} (l m : List α) (f : α → Int) :
    s (l++m) f = s l f + s m f := by simp [s]

private theorem regroup (lut : Lookup) (k : Kind) (G : Hypergraph3 7) :
    (q : Int) * s (types k) (fun t => s layouts (block lut t G)) =
    s layouts (fun l => matrix lut k (keys k G l)) := by
  have fam : ∀ t ∈ types k, family t = k := by
    cases k <;> simp [types,family] <;> intros <;> omega
  rw [s_comm]
  simp only [matrix,s_mul]
  congr 1
  apply congrArg List.sum; apply List.map_congr_left; intro l _
  apply congrArg List.sum; apply List.map_congr_left; intro t ht
  simp only [block,fam t ht]

theorem all_parts (lut : Lookup) (G : Hypergraph3 7) :
    score G = s [.one,.three,.five,.degree] (fun t => s layouts (feature lut t G)) := by
  have groups : List.range 14 = types .one ++ types .three ++ types .five := by decide
  rw [← fastScore_eq]
  unfold fastScore
  rw [block_sum lut, groups,s_append,s_append,Int.mul_add,Int.mul_add,regroup,regroup,regroup]
  rw [← Contracted.edge_correct,← degree_correct]
  change _ = s layouts (fun l => matrix lut .one (keys .one G l)) +
    (s layouts (fun l => matrix lut .three (keys .three G l) + edgeTerm (p*10^30) (q*10^30) G l) +
    (s layouts (fun l => matrix lut .five (keys .five G l)) + (s layouts (DegreeRecord.degree.onList G) + 0)))
  rw [s_add]; omega

private theorem mapVec {α β} (f : α → β) (a b c d : α) :
    #v[a,b,c,d].map f = #v[f a,f b,f c,f d] := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_map]
  match i with | 0 | 1 | 2 | 3 => rfl | v+4 => omega

private theorem mapVec6 {α β} (f : α → β) (a b c d e g : α) :
    #v[a,b,c,d,e,g].map f = #v[f a,f b,f c,f d,f e,f g] := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_map]
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | v+6 => omega

theorem keys_map (k : Kind) (G : Hypergraph3 7) (v : Fin 7 → Fin 7) (l : Layout) :
    keys k (G.pullback v) l = keys k G (l.map v) := by
  match l with
  | [a,b,c,d,e,f,g] => cases k <;> simp only [keys,List.map_cons,List.map_nil,pull_vec,mapVec,map5,mapVec6]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

theorem mapped (lut : Lookup) (k : Part) (G : Hypergraph3 7) (v : Fin 7 → Fin 7) (l : Layout) :
    feature lut k (G.pullback v) l = feature lut k G (l.map v) := by
  cases k <;> simp only [feature,keys_map,Sampling.deg_map]
  congr 1
  match l with
  | [_,_,_,_,_,_,_] | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

end TuranK4Minus.Components
