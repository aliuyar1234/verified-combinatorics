import TuranK4Minus.FloorRows

namespace TuranK4Minus.WeightedTransfer
open FlagBound Orders Variations Weighted Sampling

/-- The degree at any vertex is at most the weighted mean plus the one-transfer error. -/
theorem link_ceiling (H : Hypergraph3 n) (hf : Feasible M w)
    (best : ∀ z, Feasible M z → cubic H z ≤ cubic H w) (a : Fin n) :
    M*(tri H (point a) w w-2*M) ≤ cubic H w := by
  let l := List.finRange n
  have expand : cubic H w = s l (fun v => w v * tri H (point v) w w) := by
    conv => rhs; arg 2; intro v; rw [tri_point]
    simp only [← s_mul,cubic,tri,l,Int.mul_assoc]
  rw [expand,← hf.2,← s_mul_right]
  apply sum_mono
  intro v _
  by_cases h : w v = 0
  · simp [h]
  · have positive : 0 < w v := by have := hf.1 v; omega
    apply Int.mul_le_mul_of_nonneg_left _ (hf.1 v)
    have gap := link_gap H hf best v a positive
    rw [hf.2]; omega

def FloorRow.ceilingList (r : FloorRow) (a b : Nat) (H : Hypergraph3 n) : List (Fin n) → Int
  | [u,v,w,x,y,z,t] => (r.multiplier (H.pullback #v[u,v,w,x,y].get) : Int)*
      ((a : Int)-(b : Int)*Codegree.edge H u z t)
  | _ => 0

def FloorRow.ceiling (r : FloorRow) (a b : Nat) : Correction where
  term := r.ceilingList a b
  natural H u l := by
    match l with
    | [a,b,c,d,e,f,g] => simp only [List.map_cons,List.map_nil,FloorRow.ceilingList,pull_vec,map5]; rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
      _::_::_::_::_::_::_::_::_ => rfl

theorem FloorRow.ceiling_valid (r : FloorRow) (p q a b : Nat) (upper : Target_Turan_K4Minus a b) :
    (r.ceiling a b).Valid p q (fun _ => 2*b*r.limit) := by
  intro n H v M hfree _ hf best large
  let xs := clones (List.finRange n) v
  let w (i : Fin n) : Int := v i
  have hm : (xs.length : Int) = M := clone_mass v hf
  have mp : 0 < M := by
    have nonneg : 0 ≤ M := hm ▸ Int.natCast_nonneg _
    apply Int.lt_of_not_ge; intro hn
    have zero : M=0 := by omega
    have top := cubic_le_mass H hf
    rw [zero] at top large
    simp at top large
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg q) top
    omega
  have top := weighted_of_target upper n H v hfree
  unfold boundOn at top
  rw [← clone_length] at top
  have cast := Int.ofNat_le.mpr top
  simp only [Int.natCast_mul,Int.natCast_pow,count_cubic] at cast
  change (b : Int)*cubic H w ≤ (a : Int)*(xs.length : Int)^3 at cast
  rw [hm] at cast
  have link (u) : s xs (fun z => s xs (Codegree.edge H u z)) = tri H (point u) w w := by
    rw [tri_point,sum_clones]
    congr 1; funext j; rw [sum_clones,← s_mul]
    simp [w,Codegree.edge,Int.mul_assoc]
  let loss : Int := -2*b*r.limit*M
  have bound (u v x y z : Fin n) :
      loss ≤ s xs (fun f => s xs (fun g => r.ceilingList a b H [u,v,x,y,z,f,g])) := by
    let F := H.pullback #v[u,v,x,y,z].get
    have fl := link_ceiling H hf best u
    change M*(tri H (point u) w w-2*M) ≤ cubic H w at fl
    have bb := Int.mul_le_mul_of_nonneg_left fl (Int.natCast_nonneg b)
    have deg : -2*(b : Int)*M ≤ (a : Int)*M^2-(b : Int)*tri H (point u) w w := by
      apply Int.le_of_mul_le_mul_left (a := M) _ mp
      grind only
    have low := Int.mul_le_mul_of_nonneg_left deg (Int.natCast_nonneg (r.multiplier F))
    have hi : (r.multiplier F : Int) ≤ r.limit := by exact_mod_cast r.bounded F
    have wb : 0 ≤ 2*(b : Int)*M := Int.mul_nonneg (by omega) (Int.le_of_lt mp)
    have cap := Int.mul_le_mul_of_nonneg_right hi wb
    simp only [FloorRow.ceilingList,s_mul,Int.sub_eq_add_neg,s_add,s_const,s_neg,link,hm]
    change loss ≤ (r.multiplier F : Int)*(_+_)
    dsimp [loss]; grind only
  have lift {f : Fin n → Int} {z : Int} (h : ∀ i ∈ xs, z ≤ f i) : M*z ≤ s xs f := by
    have hh := sum_mono xs (fun _ => z) f h
    simpa only [s_const,hm] using hh
  have est : M*(M*(M*(M*(M*loss)))) ≤ listTotal xs (r.ceilingList a b H) := by
    unfold listTotal total
    iterate 5 (apply lift; intro _ _)
    apply bound
  change -((2*b*r.limit : Nat) : Int)*M^6 ≤ listTotal xs (r.ceilingList a b H)
  simpa only [loss,Int.natCast_mul,Int.cast_ofNat_Int,Int.pow_succ,Int.pow_zero,
    Int.one_mul,Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using est

end TuranK4Minus.WeightedTransfer
