import TuranK4Minus.WeightedTransfer

namespace TuranK4Minus.WeightedTransfer
open FlagBound Orders Variations Weighted Sampling

structure FloorRow where
  multiplier : Hypergraph3 5 → Nat
  limit : Nat
  bounded : ∀ G, multiplier G ≤ limit

def FloorRow.onList (r : FloorRow) (p q : Nat) (H : Hypergraph3 n) : List (Fin n) → Int
  | [a,b,c,d,e,f,g] => (r.multiplier (H.pullback #v[a,b,c,d,e].get) : Int)*
      ((q : Int)*Codegree.edge H a f g - p)
  | _ => 0

def FloorRow.correction (r : FloorRow) (p q : Nat) : Correction where
  term := r.onList p q
  natural H u l := by
    match l with
    | [a,b,c,d,e,f,g] => simp only [List.map_cons,List.map_nil,FloorRow.onList,pull_vec,map5]; rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
      _::_::_::_::_::_::_::_::_ => rfl

theorem sum_mono (l : List α) (f g : α → Int) (h : ∀ i ∈ l, f i ≤ g i) :
    s l f ≤ s l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih => exact Int.add_le_add (h _ (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem clone_mass (v : Fin n → Nat) (hf : Feasible M (fun i => (v i : Int))) :
    ((clones (List.finRange n) v).length : Int) = M := by
  have h := sum_clones (List.finRange n) v (fun _ => (1 : Int))
  simpa only [s_const,Int.mul_one,hf.2] using h

theorem clone_support (v : Fin n → Nat) (hi : a ∈ clones (List.finRange n) v) : 0 < (v a : Int) := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨hj,eq⟩ := List.mem_replicate.mp hj
  subst a; omega

theorem FloorRow.valid (r : FloorRow) (p q : Nat) :
    (r.correction p q).Valid p q (fun _ => 2*q*r.limit) := by
  intro n H v M _ _ hf best large
  let xs := clones (List.finRange n) v
  let w (i : Fin n) : Int := v i
  have hm : (xs.length : Int) = M := clone_mass v hf
  have mp : 0 < M := by
    have nonneg : 0 ≤ M := hm ▸ Int.natCast_nonneg _
    apply Int.lt_of_not_ge; intro hn
    have zero : M=0 := by omega
    have upper := cubic_le_mass H hf
    rw [zero] at upper large
    simp at upper large
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg q) upper
    omega
  have link (a) : s xs (fun f => s xs (Codegree.edge H a f)) = tri H (point a) w w := by
    rw [tri_point,sum_clones]
    congr 1; funext b; rw [sum_clones,← s_mul]
    simp [w,Codegree.edge,Int.mul_assoc]
  let loss : Int := -2*q*r.limit*M
  have bound (a b c d e : Fin n) (ha : a ∈ xs) :
      loss ≤ s xs (fun f => s xs (fun g => r.onList p q H [a,b,c,d,e,f,g])) := by
    let F := H.pullback #v[a,b,c,d,e].get
    have fl := degree_floor H hf best a (clone_support v ha)
    change cubic H w ≤ M*(tri H (point a) w w+2*M) at fl
    have qq := Int.mul_le_mul_of_nonneg_left fl (Int.natCast_nonneg q)
    have deg : -2*(q : Int)*M ≤ (q : Int)*tri H (point a) w w - (p : Int)*M^2 := by
      apply Int.le_of_mul_le_mul_left (a:=M) _ mp
      change (p : Int)*M^3 < (q : Int)*cubic H w at large
      grind only
    have low := Int.mul_le_mul_of_nonneg_left deg (Int.natCast_nonneg (r.multiplier F))
    have hi : (r.multiplier F : Int) ≤ r.limit := by exact_mod_cast r.bounded F
    have wq : 0 ≤ 2*(q : Int)*M := Int.mul_nonneg (by omega) (Int.le_of_lt mp)
    have cap := Int.mul_le_mul_of_nonneg_right hi wq
    simp only [FloorRow.onList,s_mul,Int.sub_eq_add_neg,s_add,s_const,link,hm]
    change loss ≤ (r.multiplier F : Int)*(_+_)
    dsimp [loss]; grind only
  have lift {f : Fin n → Int} {z : Int} (h : ∀ i ∈ xs, z ≤ f i) : M*z ≤ s xs f := by
    have hh := sum_mono xs (fun _ => z) f h
    simpa only [s_const,hm] using hh
  have est : M*(M*(M*(M*(M*loss)))) ≤ listTotal xs (r.onList p q H) := by
    unfold listTotal total
    iterate 5 (apply lift; intro _ _)
    apply bound; assumption
  change -((2*q*r.limit : Nat) : Int)*M^6 ≤ listTotal xs (r.onList p q H)
  simpa only [loss,Int.natCast_mul,Int.cast_ofNat_Int,Int.pow_succ,Int.pow_zero,
    Int.one_mul,Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using est

end TuranK4Minus.WeightedTransfer
