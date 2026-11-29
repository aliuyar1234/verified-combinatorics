import TuranK4Minus.DegreeBound

namespace TuranK4Minus.WeightedTransfer
open FlagBound Orders Variations Weighted

def Proper (p q : Nat) (H : Hypergraph3 n) := ∀ keep : Fin n → Bool,
  (∃ t, keep t = false) → ∀ v, boundOn p q H ((List.finRange n).filter keep) v

/-- A rooted contribution, including its normalization by the certificate denominators. -/
structure Correction where
  term : {n : Nat} → Hypergraph3 n → List (Fin n) → Int
  natural : ∀ {n k} (H : Hypergraph3 n) (u : Fin k → Fin n) l,
    term (H.pullback u) l = term H (l.map u)

def Correction.Valid (r : Correction) (p q : Nat) (cost : Nat → Nat) :=
  ∀ {n} (H : Hypergraph3 n) (v : Fin n → Nat) (M : Int), H.K4MinusFree →
    Proper p q H → Feasible M (fun i => (v i : Int)) →
    (∀ z, Feasible M z → cubic H z ≤ cubic H (fun i => (v i : Int))) →
    (p : Int)*M^3 < (q : Int)*cubic H (fun i => (v i : Int)) →
    -(cost n : Int)*M^6 ≤ listTotal (clones (List.finRange n) v) (r.term H)

theorem sample_edge_sum (H : Hypergraph3 n) (xs : List (Fin n)) :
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
  simp only [listTotal,total,raw,ep,Int.sub_eq_add_neg,s_add,s_const,s_mul,sample_edge_sum]
  unfold total at h
  grind only


private theorem scale_cubic (H : Hypergraph3 n) (u : Weights n) (S : Int) :
    cubic H (fun i => S*u i) = S^3*cubic H u := by
  have term (a b c e : Int) : S*a*(S*b)*(S*c)*e = S^3*(a*b*c*e) := by grind only
  simp only [cubic,tri,term,s_mul]

/-- Transfer at arbitrary starting weights. The induction hypothesis is available
at every set of weights on every proper subset of the base graph. -/
theorem all_weights (p q : Nat) (rows : List (Nat × Row)) (r : Correction)
    (cost : Nat → Nat) (valid : r.Valid p q cost)
    (finite : ∀ G : Hypergraph3 7, G.K4MinusFree →
      s (arrangements 7 labels) (fun l => raw p q rows G l + r.term G l) ≤ 0) :
    ∀ n, AllWeights p q n := by
  apply weighted_induction
  intro n H v hf proper
  apply Nat.le_of_not_gt
  intro bad
  let l := List.finRange n
  let u (i : Fin n) : Int := v i
  let N := (mass l v : Int)
  have totalU : s l u = N := by
    have st := sum_clones l v (fun _ => (1 : Int))
    simpa only [FlagBound.s_const,Int.mul_one,clone_length] using st.symm
  have gap : (p : Int)*N^3+1 ≤ (q : Int)*cubic H u := by
    have casted : (p : Int)*(mass l v : Int)^3 < (q : Int)*(countOn H (clones l v) : Int) := by exact_mod_cast bad
    rw [count_cubic] at casted
    change (p : Int)*N^3 < (q : Int)*cubic H u at casted
    omega
  have posN : 0 < N := by
    have nonneg : 0 ≤ N := Int.natCast_nonneg _
    apply Int.lt_of_not_ge
    intro hn
    have zero : N=0 := by omega
    have le := cubic_le_mass H (w := u) (M := N) ⟨fun i => Int.natCast_nonneg _,totalU⟩
    rw [zero] at le gap
    simp at le gap
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg q) le
    omega
  let S := (cost n : Int)*N^2+1
  let M := N*S
  have sp : 0 < S := by
    have := Int.mul_nonneg (Int.natCast_nonneg (cost n)) (Int.sq_nonneg N)
    dsimp [S]; omega
  have mp : 0 < M := Int.mul_pos posN sp
  have init : Feasible M (fun i => S*u i) := ⟨fun i => Int.mul_nonneg (Int.le_of_lt sp) (Int.natCast_nonneg _),
    by change s l (fun i => S*u i) = N*S; rw [s_mul,totalU,Int.mul_comm]⟩
  obtain ⟨w,hw,best⟩ := exists_maximizer H _ init
  let v' (i : Fin n) := (w i).toNat
  have vw : (fun i => (v' i : Int)) = w := funext (fun i => Int.toNat_of_nonneg (hw.1 i))
  let xs := clones l v'
  have hm : (xs.length : Int) = M := by
    have h := sum_clones l v' (fun _ => (1 : Int))
    simpa only [s_const,Int.mul_one,vw,hw.2,l] using h
  have hc : (countOn H xs : Int) = cubic H w := by rw [count_cubic,vw]
  have hi := best _ init
  rw [scale_cubic] at hi
  have le := Int.mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg q)
  have scaled := Int.mul_le_mul_of_nonneg_left gap (Int.le_of_lt ((show 0 < S^3 from Int.pow_pos sp)))
  have large : (p : Int)*M^3 < (q : Int)*cubic H w := by
    have pos3 : 0 < S^3 := Int.pow_pos sp
    dsimp [M]; grind only
  have err := valid H v' M hf proper (vw ▸ hw) (vw ▸ best) (vw ▸ large)
  change -(cost n : Int)*M^6 ≤ listTotal xs (r.term H) at err
  have flag := raw_lower p q rows H xs
  change (xs.length : Int)^4 * (_ - _) ≤ _ at flag
  rw [hm,hc] at flag
  have loc : listTotal xs (fun l => raw p q rows H l + r.term H l) ≤ 0 := by
    apply Sampling.nonpos_of_local
    intro u
    simpa only [raw_map,r.natural] using finite (H.pullback u) (H.free_pullback hf u)
  have add (A B : List (Fin n) → Int) :
      listTotal xs (fun l => A l+B l) = listTotal xs A+listTotal xs B := by simp only [listTotal,total,s_add]
  rw [add] at loc
  have upper : (q : Int)*cubic H w-(p : Int)*M^3 ≤ (cost n : Int)*M^2 := by
    apply Int.le_of_mul_le_mul_left (a := M^4) _ (Int.pow_pos mp)
    grind only
  have impossible : S^2*S ≤ S^2*((cost n : Int)*N^2) := by dsimp [M] at upper; grind only
  have h := Int.le_of_mul_le_mul_left impossible (Int.pow_pos sp)
  dsimp [S] at h; omega

end TuranK4Minus.WeightedTransfer
