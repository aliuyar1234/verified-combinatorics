import TuranK4Minus.FloorRows

namespace TuranK4Minus.WeightedTransfer
open FlagBound Orders Variations Weighted Sampling

/-- A move transfers a signed number of units at each listed root. Equal
sampled vertices automatically receive the sum of their coefficients. -/
abbrev Move := List (Fin 6 × Int)

def Move.dir (roots : Fin 6 → Fin n) : Move → Weights n
  | [] => fun _ => 0
  | (a,k)::rest => fun i => k*point (roots a) i + Move.dir roots rest i

def Move.size : Move → Nat
  | [] => 0
  | (_,k)::rest => k.natAbs + Move.size rest

def Move.mass : Move → Int
  | [] => 0
  | (_,k)::rest => k+Move.mass rest

private theorem dir_mass (roots : Fin 6 → Fin n) (D : Move) :
    s (List.finRange n) (Move.dir roots D) = Move.mass D := by
  induction D with
  | nil => simp [Move.dir,Move.mass,s_const]
  | cons a l ih =>
    have selected : s (List.finRange n) (point (roots a.1)) = 1 := by
      unfold point
      simpa only [List.mem_finRange,ite_true] using
        select (List.finRange n) (roots a.1) (fun _ => (1 : Int)) (List.nodup_finRange _)
    simp only [Move.dir,Move.mass,s_add,s_mul,selected,Int.mul_one,ih]

private theorem dir_abs (roots : Fin 6 → Fin n) (D : Move) (i) :
    (Move.dir roots D i).natAbs ≤ Move.size D := by
  induction D with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    have h := Int.natAbs_add_le (a.2*point (roots a.1) i) (Move.dir roots l i)
    have ha : (a.2*point (roots a.1) i).natAbs ≤ a.2.natAbs := by
      unfold point; split <;> simp
    exact Nat.le_trans h (Nat.add_le_add ha ih)

private theorem feasible_moves (H : Hypergraph3 n) (w : Weights n) (hf : Feasible M w)
    (best : ∀ z, Feasible M z → cubic H z ≤ cubic H w) (roots : Fin 6 → Fin n)
    (D : Move) (balance : Move.mass D = 0) (good : ∀ j, (Move.size D : Int) ≤ w (roots j)) :
    tri H (Move.dir roots D) (Move.dir roots D) w ≤ 0 := by
  have mass := (dir_mass roots D).trans balance
  have box (i) : -(w i) ≤ Move.dir roots D i ∧ Move.dir roots D i ≤ w i := by
    by_cases hit : ∃ j, roots j=i
    · obtain ⟨j,rfl⟩ := hit
      have le : ((Move.dir roots D (roots j)).natAbs : Int) ≤ (Move.size D : Int) := by exact_mod_cast dir_abs roots D (roots j)
      have := good j
      have conv := Int.natAbs_eq (Move.dir roots D (roots j))
      omega
    · have off (es : Move) : Move.dir roots es i = 0 := by
        induction es with
        | nil => rfl
        | cons a l ih =>
          have ne : i ≠ roots a.1 := fun h => hit ⟨a.1,h.symm⟩
          simp [Move.dir,point,ne,ih]
      rw [off]; have := hf.1 i; omega
  apply curvature_at_maximum H w
  · apply best; constructor
    · intro i; dsimp only; have := box i; omega
    · simp only [s_add,mass,hf.2,Int.add_zero]
  · apply best; constructor
    · intro i; dsimp only; have := box i; omega
    · simp only [Int.sub_eq_add_neg,s_add,s_neg,mass,hf.2,Int.neg_zero,Int.add_zero]

def Move.energy (H : Hypergraph3 n) (roots : Fin 6 → Fin n) (D : Move) (g : Fin n) :=
  s D (fun a => s D (fun b => a.2*b.2*Codegree.edge H (roots a.1) (roots b.1) g))

private theorem expand1 (H : Hypergraph3 n) (roots : Fin 6 → Fin n) (D : Move) (y z : Weights n) :
    tri H (Move.dir roots D) y z = s D (fun a => a.2*tri H (point (roots a.1)) y z) := by
  induction D with
  | nil => change tri H _ _ _ = 0; simp [Move.dir,tri,s_const]
  | cons a l ih =>
    change tri H (fun i => _+_) y z = _ + s l _
    rw [← ih]
    simp only [tri,Int.add_mul,s_add,Int.mul_assoc,s_mul]

private theorem expand2 (H : Hypergraph3 n) (roots : Fin 6 → Fin n) (D : Move) (x z : Weights n) :
    tri H x (Move.dir roots D) z = s D (fun a => a.2*tri H x (point (roots a.1)) z) := by
  induction D with
  | nil => change tri H _ _ _ = 0; simp [Move.dir,tri,s_const]
  | cons a l ih =>
    change tri H x (fun i => _+_) z = _ + s l _
    rw [← ih]
    have factor (i j k : Fin n) (e : Int) :
        x i*(a.2*point (roots a.1) j)*z k*e = a.2*(x i*point (roots a.1) j*z k*e) := by grind only
    simp only [tri,Int.mul_add,Int.add_mul,s_add,factor,s_mul]

theorem energy_sum (H : Hypergraph3 n) (roots : Fin 6 → Fin n) (D : Move) (v : Fin n → Nat) :
    s (clones (List.finRange n) v) (Move.energy H roots D) =
      tri H (Move.dir roots D) (Move.dir roots D) (fun i => (v i : Int)) := by
  rw [expand1]
  simp only [expand2,pair_value]
  change s _ (fun g => s D (fun a => s D (fun b => a.2*b.2*Codegree.edge H (roots a.1) (roots b.1) g))) = _
  rw [s_comm]
  congr 1; funext a
  rw [s_comm,← s_mul]
  congr 1; funext b
  rw [s_mul,sum_clones]
  simp only [Codegree.edge,Int.mul_assoc]


private theorem abs_sum (l : List α) (f : α → Int) (bound : α → Nat)
    (h : ∀ i ∈ l, (f i).natAbs ≤ bound i) :
    (s l f).natAbs ≤ (l.map bound).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi]))))

private theorem scale_size (xs : Move) (k : Nat) : (xs.map (fun e => e.2.natAbs*k)).sum = Move.size xs*k := by
  induction xs with
  | nil => simp [Move.size]
  | cons e ll eq => simp [Move.size,eq,Nat.add_mul]

private theorem energy_bound (H : Hypergraph3 n) (u : Fin 6 → Fin n) (D : Move) (g) :
    (Move.energy H u D g).natAbs ≤ Move.size D * Move.size D := by
  have inner (a : Fin 6 × Int) : (s D (fun b => a.2*b.2*Codegree.edge H (u a.1) (u b.1) g)).natAbs ≤
      a.2.natAbs*Move.size D := by
    have h := abs_sum D _ (fun b => a.2.natAbs*b.2.natAbs) (fun b _ =>
      show (a.2*b.2*Codegree.edge H (u a.1) (u b.1) g).natAbs ≤ _ from by
        unfold Codegree.edge; split <;> simp [Int.natAbs_mul])
    simpa only [Nat.mul_comm a.2.natAbs,scale_size] using h
  have h := abs_sum D _ (fun a => a.2.natAbs*Move.size D) (fun a _ => inner a)
  change (s D _).natAbs ≤ _
  exact Nat.le_trans h (Nat.le_of_eq (scale_size _ _))

structure CurvatureRow where
  move : Move
  balance : Move.mass move = 0
  multiplier : Hypergraph3 6 → Nat
  limit : Nat
  bounded : ∀ G, multiplier G ≤ limit

def CurvatureRow.onList (r : CurvatureRow) (H : Hypergraph3 n) : List (Fin n) → Int
  | [a,b,c,d,e,f,g] =>
      let u := #v[a,b,c,d,e,f].get;
      -(r.multiplier (H.pullback u) : Int)*Move.energy H u r.move g
  | _ => 0

private theorem move_vec (v : α → β) (a b c d e f : α) :
    #v[a,b,c,d,e,f].map v = #v[v a,v b,v c,v d,v e,v f] := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_map]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k+6 => omega

def CurvatureRow.correction (r : CurvatureRow) : Correction where
  term := r.onList
  natural H u l := by
    match l with
    | [a,b,c,d,e,f,g] =>
      have vec : #v[u a,u b,u c,u d,u e,u f].get = u ∘ #v[a,b,c,d,e,f].get := by
        funext j
        obtain ⟨i,hi⟩ := j
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 => rfl
        | x+6 => omega
      simp only [List.map_cons,List.map_nil,CurvatureRow.onList,pull_vec,move_vec]
      congr 1
      simp only [Move.energy,vec,Codegree.edge,Function.comp_def]; rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
      _::_::_::_::_::_::_::_::_ => rfl

private theorem penalty_sum (v : Fin n → Nat) (k : Nat) :
    s (clones (List.finRange n) v) (fun i => if v i<k then 1 else 0) ≤ (n : Int)*k := by
  rw [sum_clones]
  have h := sum_mono (List.finRange n)
    (fun i => (v i : Int)*(if v i<k then 1 else 0)) (fun _ => (k : Int))
    (fun i _ => by split <;> simp_all <;> omega)
  simpa only [s_const,List.length_finRange] using h

/-- Summing a pointwise error supported on tuples having a small root costs at
most six times the weight of the small vertices, times the other six masses. -/
private theorem six_roots (xs : List α) (bad : α → Int) (E : Seven α) (K M : Int)
    (hm : (xs.length : Int)=M)
    (step : ∀ a b c d e f, -K*M*(bad a+bad b+bad c+bad d+bad e+bad f) ≤
      s xs (E a b c d e f)) :
    -6*K*M^6*s xs bad ≤ total xs E := by
  let F (a b c d e f : α) := -K*M*(bad a+bad b+bad c+bad d+bad e+bad f)
  have est : s xs (fun a => s xs (fun b => s xs (fun c => s xs (fun d => s xs (fun e =>
      s xs (F a b c d e)))))) ≤ total xs E := by
    unfold total
    iterate 6 (apply sum_mono; intro _ _)
    apply step
  have eq : s xs (fun a => s xs (fun b => s xs (fun c => s xs (fun d => s xs (fun e =>
      s xs (F a b c d e)))))) = -6*K*M^6*s xs bad := by
    simp only [F,s_mul,s_add,s_const,hm]
    grind only
  rw [eq] at est; exact est


theorem CurvatureRow.valid (r : CurvatureRow) (p q : Nat) :
    r.correction.Valid p q (fun n => 6*r.limit*(Move.size r.move)^3*n) := by
  intro n H v M _ _ hf best _
  let D := r.move
  let B := Move.size D
  let xs := clones (List.finRange n) v
  let bad (i : Fin n) : Int := if v i<B then 1 else 0
  let K : Int := r.limit*(B : Int)^2
  let E (a b c d e f g : Fin n) := r.onList H [a,b,c,d,e,f,g]
  have hm : (xs.length : Int)=M := clone_mass v hf
  have mp : 0 ≤ M := hm ▸ Int.natCast_nonneg _
  have kp : 0 ≤ K := Int.mul_nonneg (Int.natCast_nonneg _) (Int.sq_nonneg _)
  have top {a b c d e f : Fin n} :
      -K*M*(bad a+bad b+bad c+bad d+bad e+bad f) ≤ s xs (E a b c d e f) := by
    let u := #v[a,b,c,d,e,f].get
    let m : Int := r.multiplier (H.pullback u)
    have eq : s xs (E a b c d e f) = -m * s xs (Move.energy H u D) := by
      change s xs (fun g => -m*Move.energy H u D g) = _; rw [s_mul]
    have pos : 0 ≤ m := Int.natCast_nonneg _
    let count := bad a+bad b+bad c+bad d+bad e+bad f
    by_cases h : 0 < count
    · have bound (g) : -K ≤ -m*Move.energy H u D g := by
        have cap : m ≤ r.limit := by dsimp [m]; exact_mod_cast r.bounded (H.pullback u)
        have ab : ((Move.energy H u D g).natAbs : Int) ≤ (B : Int)*B := by exact_mod_cast energy_bound H u D g
        have ax := Int.natAbs_eq (Move.energy H u D g)
        have eh : Move.energy H u D g ≤ (B : Int)*B := by omega
        have le := Int.mul_le_mul_of_nonneg_left eh pos
        have le' := Int.mul_le_mul_of_nonneg_right cap (Int.mul_nonneg (Int.natCast_nonneg B) (Int.natCast_nonneg B))
        dsimp [K]; grind only
      have sum := sum_mono xs (fun _ => -K) (fun g => -m*Move.energy H u D g) (fun g _ => bound g)
      rw [s_const,hm] at sum
      have km := Int.mul_nonneg kp mp
      have le := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ count from h) km
      change -K*M*count ≤ s xs (fun g => -m*Move.energy H u D g)
      grind only
    · have nb (i) : 0 ≤ bad i := by dsimp [bad]; split <;> decide
      have zero (i) : bad i=0 → B ≤ v i := by dsimp [bad]; split <;> omega
      have all : (B≤v a) ∧ (B≤v b) ∧ (B≤v c) ∧ (B≤v d) ∧ (B≤v e) ∧ (B≤v f) := by
        have aa := nb a; have bb := nb b; have cc := nb c
        have dd := nb d; have ee := nb e; have ff := nb f
        dsimp [count] at h
        exact ⟨zero _ (by omega),zero _ (by omega),zero _ (by omega),zero _ (by omega),zero _ (by omega),zero _ (by omega)⟩
      have good (j : Fin 6) : (Move.size D : Int) ≤ (v (u j) : Int) := by
        apply Int.ofNat_le.mpr
        obtain ⟨i,hi⟩ := j
        match i with
        | 0 => exact all.1
        | 1 => exact all.2.1
        | 2 => exact all.2.2.1
        | 3 => exact all.2.2.2.1
        | 4 => exact all.2.2.2.2.1
        | 5 => exact all.2.2.2.2.2
        | k+6 => omega
      have curv := feasible_moves H _ hf best _ _ r.balance good
      have co : count=0 := by
        dsimp [count] at h ⊢
        have ha := nb a; have hb := nb b; have hc := nb c
        have hd := nb d; have he := nb e; have hff := nb f
        omega
      change -K*M*count ≤ _
      rw [co,Int.mul_zero,eq,energy_sum]
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) curv
  have h := six_roots xs bad E K M hm (fun _ _ _ _ _ _ => top)
  have sm := penalty_sum v B
  change s xs bad ≤ (n : Int)*B at sm
  have factor : 0 ≤ 6*K*M^6 := Int.mul_nonneg (Int.mul_nonneg (by decide) kp) (Int.pow_nonneg mp)
  have err := Int.mul_le_mul_of_nonneg_left sm factor
  change -((6*r.limit*B^3*n : Nat) : Int)*M^6 ≤ total xs E
  simp only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int]
  dsimp [K] at h err
  grind only

end TuranK4Minus.WeightedTransfer
