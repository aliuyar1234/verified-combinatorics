import TuranK4Minus.Contracted
import TuranK4Minus.GramCache

namespace TuranK4Minus.DotScore
open FlagBound Orders Layout7 Contracted DegreeRecord Factors

structure Lookup where
  dot : Nat → Nat → Nat → Int
  eq_sum : ∀ t, t<14 → ∀ a b,
    dot t a b = s (List.range dimensions[t]!) (fun j => value t j a * value t j b)

def family (t : Nat) : Kind := if t=0 then .one else if t<3 then .three else .five

def keys (k : Kind) (G : Hypergraph3 7) : Layout → Nat × Nat
  | [a,b,c,d,e,f,g] => match k with
    | .one => (flag1 (GramRecord.flagMask 4 4 (G.pullback #v[a,b,c,d].get)),
               flag1 (GramRecord.flagMask 4 4 (G.pullback #v[a,e,f,g].get)))
    | .three => (flag3 (GramRecord.flagMask 5 10 (G.pullback #v[a,b,c,d,e].get)),
                 flag3 (GramRecord.flagMask 5 10 (G.pullback #v[a,b,c,f,g].get)))
    | .five => (flag5 (GramRecord.flagMask 6 20 (G.pullback #v[a,b,c,d,e,f].get)),
                flag5 (GramRecord.flagMask 6 20 (G.pullback #v[a,b,c,d,e,g].get)))
  | _ => (0,0)

def block (lut : Lookup) (t : Nat) (G : Hypergraph3 7) (l : Layout) :=
  let ids := keys (family t) G l
  lut.dot t ids.1 ids.2

private theorem term_eq (lut : Lookup) (t : Nat) (ht : t<14) (G : Hypergraph3 7)
    (l : Layout) (hl : l ∈ layouts) :
    s (List.range dimensions[t]!) (fun j => rowValue (factorRow t j) G l) = block lut t G l := by
  have len := (arranged_perm 7 labels l rfl hl).length_eq.symm
  match l with
  | [a,b,c,d,e,f,g] =>
    simp only [block,lut.eq_sum t ht]
    congr 1; funext j
    by_cases h : t=0
    · simp [family,factorRow,h,keys,rowValue,Row.term]
    · by_cases h' : t<3 <;> simp [family,factorRow,h,h',keys,rowValue,Row.term]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => simp [labels] at len <;> omega

private theorem sum_flat (l : List α) (g : α → List β) (f : β → Int) :
    s (l.flatMap g) f = s l (fun a => s (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [s] using congrArg (s (g a) f + ·) ih

theorem block_sum (lut : Lookup) (G : Hypergraph3 7) :
    s DegreeRecord.rows (fun wr => (wr.1 : Int)*s (representatives (kind wr.2)) (product wr.2 G)) =
    (DegreeRecord.q : Int)*s (List.range 14) (fun t => s layouts (block lut t G)) := by
  simp only [← row_correct,DegreeRecord.rows,sum_flat]
  have mp {α β} (l : List α) (a : α → β) (b : β → Int) : s (l.map a) b = s l (fun x => b (a x)) := by
    simp [s,List.map_map,Function.comp_def]
  rw [← s_mul]
  apply congrArg List.sum; apply List.map_congr_left; intro t ht
  rw [mp]
  change s (List.range dimensions[t]!) (fun j =>
    (q : Int)*s layouts (rowValue (factorRow t j) G)) = _
  rw [s_mul]
  congr 1
  rw [s_comm]
  apply congrArg List.sum; apply List.map_congr_left; intro l hl
  exact term_eq lut t (List.mem_range.mp ht) G l hl

end TuranK4Minus.DotScore
