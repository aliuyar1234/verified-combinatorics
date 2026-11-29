import TuranK4Minus.Sampling

namespace TuranK4Minus.Sampling
open FlagBound Orders Variations

def DegreeRow.onList (r : DegreeRow) (H : Hypergraph3 n) : List (Fin n) → Int
  | [a,b,c,d,e,f,g] => r.term H a b c d e f g
  | _ => 0

theorem deg_map (r : DegreeRow) (H : Hypergraph3 n) (v : Fin k → Fin n) (l : List (Fin k)) :
    r.onList (H.pullback v) l = r.onList H (l.map v) := by
  match l with
  | [a,b,c,d,e,f,g] => simp only [List.map_cons,List.map_nil,DegreeRow.onList,
      DegreeRow.term,pull_vec,map5,Codegree.edge] <;> rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

private theorem edge_sum (H : Hypergraph3 n) (xs : List (Fin n)) :
    s xs (fun a => s xs (fun b => s xs (Codegree.edge H a b))) = (Weighted.countOn H xs : Int) := by
  rw [Weighted.countOn,← Codegree.count]
  change _ = s _ (fun a => s _ (fun b => s _ (fun c =>
    Codegree.edge H (xs.get a) (xs.get b) (xs.get c))))
  rw [Weighted.sum_indices xs (fun a => s _ (fun b => s _ (fun c =>
    Codegree.edge H a (xs.get b) (xs.get c))))]
  congr 1; funext a
  rw [Weighted.sum_indices xs (fun b => s _ (fun c => Codegree.edge H a b (xs.get c)))]
  congr 1; funext b; rw [Weighted.sum_indices xs (Codegree.edge H a b)]

private theorem raw_lower (p q : Nat) (rows : List (Nat × Row)) (H : Hypergraph3 n) (xs : List (Fin n)) :
    let M := (xs.length : Int);
    M^4*((q : Int)*Weighted.countOn H xs - (p : Int)*M^3) ≤ listTotal xs (raw p q rows H) := by
  let M : Int := xs.length
  have ep (a b c : Fin n) : (if H.edge a b c then (q : Int) else 0) =
      (q : Int)*Codegree.edge H a b c := by unfold Codegree.edge; split <;> simp
  have h := weight_nonneg rows H xs
  simp only [listTotal,total,raw,ep,Int.sub_eq_add_neg,s_add,s_const,s_mul,edge_sum]
  unfold total at h
  grind only

private theorem const_cubic (H : Hypergraph3 n) (z : Int) :
    cubic H (fun _ => z) = z^3 * H.orderedEdgeCount := by
  rw [← Codegree.count]
  have eq (a b c) : z*z*z*(if H.edge a b c then 1 else 0) = z^3 * Codegree.edge H a b c := by
    unfold Codegree.edge; grind only
  simp only [cubic,tri,eq,s_mul]

/-- A signed degree multiplier and ordinary flag squares give an all-orders bound
from the symmetrized seven-vertex inequalities. The mass depends on the row bound. -/
theorem all_orders_of_degrees {p q : Nat} (rows : List (Nat × Row)) (r : DegreeRow)
    (finite : ∀ G : Hypergraph3 7, G.K4MinusFree →
      s (arrangements 7 labels) (fun l => raw p q rows G l + r.onList G l) ≤ 0) :
    Target_Turan_K4Minus p q := by
  intro n H hf
  apply Nat.le_of_not_gt
  intro bad
  have nn : n > 0 := by cases n <;> simp_all [Hypergraph3.orderedEdgeCount]
  let S : Int := 2*r.limit*(n : Int)^2+1
  let M : Int := (n : Int)*S
  have sp : S > 0 := by
    have h := Int.mul_nonneg (Int.natCast_nonneg r.limit) (Int.sq_nonneg (n : Int))
    dsimp [S]; grind only
  have mp : M > 0 := Int.mul_pos (by exact_mod_cast nn) sp
  have init : Feasible M (fun _ : Fin n => S) := ⟨fun _ => Int.le_of_lt sp, by simp [M,s_const]⟩
  obtain ⟨w,hw,best⟩ := exists_maximizer H _ init
  let v (i : Fin n) := (w i).toNat
  have vw : (fun i => (v i : Int)) = w := by
    funext i; exact Int.toNat_of_nonneg (hw.1 i)
  let xs := Weighted.clones (List.finRange n) v
  have hm : (xs.length : Int) = M := by
    have h := Weighted.sum_clones (List.finRange n) v (fun _ => (1 : Int))
    simpa only [s_const,Int.mul_one,vw,hw.2] using h
  have hc : (Weighted.countOn H xs : Int) = cubic H w := by
    rw [Weighted.count_cubic,vw]
  have hi := best _ init
  rw [const_cubic] at hi
  have err := degree_error r H v (vw ▸ hw) (vw ▸ best)
  change -2*(r.limit : Int)*M^6 ≤ listTotal xs (r.onList H) at err
  have fromFlags := raw_lower p q rows H xs
  change (xs.length : Int)^4 * (_ - _) ≤ _ at fromFlags
  rw [hm,hc] at fromFlags
  have localTotal : listTotal xs (fun l => raw p q rows H l + r.onList H l) ≤ 0 := by
    apply nonpos_of_local
    intro u
    simpa only [raw_map,deg_map] using finite (H.pullback u) (H.free_pullback hf u)
  have add (A B : List (Fin n) → Int) :
      listTotal xs (fun l => A l + B l) = listTotal xs A + listTotal xs B := by
    simp only [listTotal,total,s_add]
  rw [add] at localTotal
  have pos4 : 0 < M^4 := Int.pow_pos mp
  have bound : (q : Int)*cubic H w - (p : Int)*M^3 ≤ 2*r.limit*M^2 := by
    apply Int.le_of_mul_le_mul_left (a := M^4) _ pos4
    grind only
  have gap : (p : Int)*(n*n*n : Nat) + 1 ≤ (q : Int)*H.orderedEdgeCount := by exact_mod_cast bad
  have le := Int.mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg q)
  have gap' := Int.mul_le_mul_of_nonneg_left gap (Int.le_of_lt ((show 0 < S^3 from Int.pow_pos sp)))
  simp only [Int.natCast_mul] at gap'
  have impossible : S^2*S ≤ S^2*(2*r.limit*(n : Int)^2) := by
    dsimp [M] at bound
    grind only
  have h := Int.le_of_mul_le_mul_left impossible (Int.pow_pos sp)
  dsimp [S] at h
  omega

end TuranK4Minus.Sampling
