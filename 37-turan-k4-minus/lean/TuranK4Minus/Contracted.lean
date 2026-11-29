import TuranK4Minus.Layout7
import TuranK4Minus.DegreeRecord

namespace TuranK4Minus.Contracted
open FlagBound Orders Layout7 Sampling

def rowValue (r : Row) (G : Hypergraph3 7) : Layout → Int
  | [a,b,c,d,e,f,g] => r.term G a b c d e f g
  | _ => 0

def one (f : Flag 4) (G : Hypergraph3 7) (a : Fin 7) : Layout → Int
  | [b,c,d] => f (G.pullback #v[a,b,c,d].get)
  | _ => 0

def five (f : Flag 6) (G : Hypergraph3 7) (v : Fin 7) : Layout → Int
  | [a,b,c,d,e] => f (G.pullback #v[a,b,c,d,e,v].get)
  | _ => 0

def kind : Row → Kind
  | .one _ => .one
  | .three _ => .three
  | .five _ => .five

/-- Sum on one orbit. The two independent extension sums are multiplied after summation. -/
def product (r : Row) (G : Hypergraph3 7) : Layout → Int
  | [a,b,c,d,e,f,g] => match r with
    | .one v => s (arrangements 3 [b,c,d]) (one v G a) * s (arrangements 3 [e,f,g]) (one v G a)
    | .three v =>
      let t (i j : Fin 7) := v (G.pullback #v[a,b,c,i,j].get)
      2*(t d e + t e d)*(t f g + t g f)
    | .five v =>
      2*s (arrangements 5 [a,b,c,d,e]) (fun l => five v G f l * five v G g l)
  | _ => 0

private theorem sum_flat (l : List α) (g : α → List β) (f : β → Int) :
    s (l.flatMap g) f = s l (fun a => s (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [s] using congrArg (s (g a) f + ·) ih

private theorem congr_sum (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a = g a) :
    s l f = s l g := congrArg List.sum (List.map_congr_left h)

private theorem of_three {l : List α} (len : l.length = 3) : ∃ a b c, l=[a,b,c] := by
  match l with
  | [a,b,c] => exact ⟨_,_,_,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len <;> omega

private theorem of_five {l : List α} (len : l.length = 5) : ∃ a b c d e, l=[a,b,c,d,e] := by
  match l with
  | [a,b,c,d,e] => exact ⟨_,_,_,_,_,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at len <;> omega

theorem product_correct (r : Row) (G : Hypergraph3 7) (l : Layout) :
    s (orbit (kind r) l) (rowValue r G) = product r G l := by
  match l with
  | [a,b,c,d,e,f,g] =>
    cases r with
    | one v =>
      simp only [kind,orbit,product,sum_flat]
      rw [← s_mul_right]
      apply congr_sum; intro x hx
      obtain ⟨i,j,k,rfl⟩ := of_three (arranged_perm 3 [b,c,d] x rfl hx).length_eq.symm
      rw [← s_mul]
      change ((List.map _ ((arrangements 3 [e,f,g]).map _)).sum) = _
      rw [List.map_map]
      apply congr_sum; intro y hy
      obtain ⟨i,j,k,rfl⟩ := of_three (arranged_perm 3 [e,f,g] y rfl hy).length_eq.symm
      rfl
    | three v =>
      simp only [kind,orbit,product,s,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        rowValue,Row.term]
      grind only
    | five v =>
      simp only [kind,orbit,product,sum_flat,← s_mul]
      apply congr_sum; intro x hx
      obtain ⟨i,j,k,u,v',rfl⟩ := of_five (arranged_perm 5 [a,b,c,d,e] x rfl hx).length_eq.symm
      simp only [s,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.cons_append,
        List.nil_append,rowValue,Row.term,five]
      grind only
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

theorem row_correct (r : Row) (G : Hypergraph3 7) :
    s layouts (rowValue r G) = s (representatives (kind r)) (product r G) := by
  rw [contract (kind r)]; exact congr_sum _ _ _ (fun a _ => product_correct r G a)

/-- The first three positions determine the base edge, so all eight pair orders agree. -/
def edgeTerm (p q : Nat) (G : Hypergraph3 7) : Layout → Int
  | [a,b,c,_,_,_,_] => (if G.edge a b c then (q : Int) else 0) - p
  | _ => 0

theorem edge_correct (p q : Nat) (G : Hypergraph3 7) :
    s layouts (edgeTerm p q G) = s (representatives .three) (fun l => 8*edgeTerm p q G l) := by
  rw [contract .three]; apply congr_sum; intro l hl
  have len := (arranged_perm 7 labels l rfl (List.mem_filter.mp hl).1).length_eq.symm
  match l with
  | [a,b,c,d,e,f,g] =>
    simp only [orbit,s,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,edgeTerm]
    omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => simp [labels] at len <;> omega

/-- Exchanging the two unrooted vertices leaves both ordered links unchanged. -/
def degreeProduct (row : DegreeRow) (G : Hypergraph3 7) : Layout → Int
  | [a,b,c,d,e,f,g] => 2*s (arrangements 5 [a,b,c,d,e]) (fun l => row.onList G (l++[f,g]))
  | _ => 0

theorem degree_correct (row : DegreeRow) (G : Hypergraph3 7) :
    s layouts (row.onList G) = s (representatives .five) (degreeProduct row G) := by
  rw [contract .five]; apply congr_sum; intro l _
  match l with
  | [a,b,c,d,e,f,g] =>
    simp only [orbit,degreeProduct,sum_flat,← s_mul]
    apply congr_sum; intro x hx
    obtain ⟨i,j,k,u,v,rfl⟩ := of_five (arranged_perm 5 [a,b,c,d,e] x rfl hx).length_eq.symm
    simp only [s,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.cons_append,
      List.nil_append,DegreeRow.onList,DegreeRow.term,Codegree.edge,G.symm23 i g f,G.symm23 j g f]
    omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

def fastScore (G : Hypergraph3 7) : Int :=
  s (representatives .three) (fun l => 8*edgeTerm (DegreeRecord.p*10^30) (DegreeRecord.q*10^30) G l) +
  s DegreeRecord.rows (fun wr => (wr.1 : Int) * s (representatives (kind wr.2)) (product wr.2 G)) +
  s (representatives .five) (degreeProduct DegreeRecord.degree G)

theorem fastScore_eq (G : Hypergraph3 7) : fastScore G = DegreeRecord.score G := by
  let P := DegreeRecord.p*10^30
  let Q := DegreeRecord.q*10^30
  let R := DegreeRecord.rows
  have term (l : Layout) (hl : l ∈ layouts) :
      DegreeRecord.term G l = edgeTerm P Q G l +
        s R (fun wr => (wr.1 : Int) * rowValue wr.2 G l) + DegreeRecord.degree.onList G l := by
    have len := (arranged_perm 7 labels l rfl hl).length_eq.symm
    match l with
    | [_,_,_,_,_,_,_] => rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
      _::_::_::_::_::_::_::_::_ => simp [labels] at len <;> omega
  change _ = s layouts (DegreeRecord.term G)
  rw [congr_sum _ _ _ term,s_add,s_add,edge_correct,s_comm layouts R]
  simp only [s_mul,row_correct,fastScore,P,Q,R]
  rw [degree_correct]

theorem of_checks (h : ∀ i : Fin 8157, fastScore (Canon7.graph (Orbit.host i)) ≤ 0) :
    Target_Turan_K4Minus 28688848221 100000000000 := by
  apply DegreeRecord.of_host_scores
  intro i
  rw [← fastScore_eq]
  exact h i

end TuranK4Minus.Contracted
