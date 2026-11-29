import TuranK4Minus.Targets

namespace TuranK4Minus

/-- Sampling with replacement, also allowing an arbitrary number of clones. -/
def Hypergraph3.pullback (H : Hypergraph3 n) (f : Fin k → Fin n) : Hypergraph3 k where
  edge a b c := H.edge (f a) (f b) (f c)
  irrefl a b c h := H.irrefl _ _ _ (by rcases h with h | h | h <;> simp_all)
  symm12 a b c := H.symm12 _ _ _
  symm23 a b c := H.symm23 _ _ _

theorem Hypergraph3.free_pullback (H : Hypergraph3 n) (h : H.K4MinusFree)
    (f : Fin k → Fin n) : (H.pullback f).K4MinusFree :=
  fun a b c d => h (f a) (f b) (f c) (f d)

namespace FlagBound

-- Elementary finite sum identities adapted from CaccettaHaggkvist.Density.
def s (l : List α) (f : α → Int) : Int := (l.map f).sum

theorem s_add (l : List α) (f g : α → Int) :
    s l (fun x => f x + g x) = s l f + s l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [s] at *; omega

theorem s_neg (l : List α) (f : α → Int) :
    s l (fun x => -f x) = -s l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [s] at *; omega

theorem s_mul (l : List α) (b : Int) (f : α → Int) :
    s l (fun x => b * f x) = b * s l f := by
  induction l with
  | nil => simp [s]
  | cons a l ih => simp [s, Int.mul_add] at *; omega

theorem s_mul_right (l : List α) (b : Int) (f : α → Int) :
    s l (fun x => f x * b) = s l f * b := by simp only [Int.mul_comm _ b, s_mul]

theorem s_const (l : List α) (b : Int) : s l (fun _ => b) = (l.length : Int)*b := by
  induction l with
  | nil => simp [s]
  | cons a l ih => simp [s, Int.add_mul] at *; omega

theorem s_comm (l : List α) (k : List β) (f : α → β → Int) :
    s l (fun x => s k (f x)) = s k (fun y => s l (fun x => f x y)) := by
  induction l with
  | nil => simp [s, List.map_const']
  | cons a l ih =>
    change s k (f a) + s l _ = s k (fun y => f a y + s l _)
    rw [ih, s_add]

theorem s_nonneg (l : List α) (f : α → Int) (h : ∀ x, 0 ≤ f x) : 0 ≤ s l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih => exact Int.add_nonneg (h a) ih


abbrev Flag (k : Nat) := Hypergraph3 k → Int

/-- A column of a Gram factor, evaluated on two disjoint sets of positions. -/
inductive Row where
  | one (f : Flag 4)
  | three (f : Flag 5)
  | five (f : Flag 6)

def Row.term (r : Row) (H : Hypergraph3 n) (a b c d e f g : Fin n) : Int :=
  match r with
  | .one v => v (H.pullback #v[a,b,c,d].get) * v (H.pullback #v[a,e,f,g].get)
  | .three v => v (H.pullback #v[a,b,c,d,e].get) * v (H.pullback #v[a,b,c,f,g].get)
  | .five v => v (H.pullback #v[a,b,c,d,e,f].get) * v (H.pullback #v[a,b,c,d,e,g].get)

abbrev Seven (α : Type) := α → α → α → α → α → α → α → Int

def total (l : List α) (f : Seven α) : Int :=
  s l fun a => s l fun b => s l fun c => s l fun d => s l fun e => s l fun u => s l fun g => f a b c d e u g

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  simpa [Int.pow_succ] using Int.sq_nonneg x

theorem row_nonneg (r : Row) (H : Hypergraph3 n) (l : List (Fin n)) :
    0 ≤ total l (r.term H) := by
  cases r <;> unfold total
  · apply s_nonneg; intro
    simp only [Row.term, s_mul, s_mul_right]
    exact square_nonneg _
  · apply s_nonneg; intro; apply s_nonneg; intro; apply s_nonneg; intro
    simp only [Row.term, s_mul, s_mul_right]
    exact square_nonneg _
  · apply s_nonneg; intro; apply s_nonneg; intro; apply s_nonneg; intro; apply s_nonneg; intro; apply s_nonneg; intro
    simp only [Row.term, s_mul, s_mul_right]
    exact square_nonneg _

def weight (rows : List (Nat × Row)) (H : Hypergraph3 n) (a b c d e f g : Fin n) : Int :=
  s rows fun (w,r) => (w : Int) * r.term H a b c d e f g

theorem weight_nonneg (rows : List (Nat × Row)) (H : Hypergraph3 n) (l : List (Fin n)) :
    0 ≤ total l (weight rows H) := by
  induction rows with
  | nil =>
    unfold total
    iterate 7 (apply s_nonneg; intro)
    exact Int.le_refl 0
  | cons wr rows ih =>
    change 0 ≤ total l (fun a b c d e f g => (wr.1 : Int)*wr.2.term H a b c d e f g +
      weight rows H a b c d e f g)
    simp only [total, s_add, s_mul]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (row_nonneg ..)) ih

private theorem sum_filter_len (l : List α) (f : α → Bool) :
    s l (fun x => if f x then (1 : Int) else 0) = ((l.filter f).length : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [s, h] at * <;> omega

private theorem flat_length (l : List α) (f : α → List β) :
    s l (fun x => ((f x).length : Int)) = ((l.flatMap f).length : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [s] at *; omega

def raw (p q : Nat) (rows : List (Nat × Row)) (H : Hypergraph3 n) : List (Fin n) → Int
  | [a,b,c,d,e,f,g] => ((if H.edge a b c then (q : Int) else 0) - p)
      + weight rows H a b c d e f g
  | _ => 0

def listTotal (l : List α) (F : List α → Int) : Int := total l fun a b c d e f g => F [a,b,c,d,e,f,g]

private theorem raw_pos {p q : Nat} (rows : List (Nat × Row)) (H : Hypergraph3 n)
    (bad : p*(n*n*n) < q*H.orderedEdgeCount) :
    0 < listTotal (List.finRange n) (raw p q rows H) := by
  let l := List.finRange n
  have hl : l.length = n := List.length_finRange
  have nonneg := weight_nonneg rows H l
  let edge (a b c : Fin n) : Int := if H.edge a b c then 1 else 0
  have count : s l (fun a => s l (fun b => s l (edge a b))) = (H.orderedEdgeCount : Int) := by
    simp only [edge, sum_filter_len, flat_length, Hypergraph3.orderedEdgeCount, l]
  have nn : 0 < n := by
    cases n with
    | zero => simp [Hypergraph3.orderedEdgeCount] at bad
    | succ => omega
  have pos : (p : Int)*(n*n*n : Nat) < (q : Int)*H.orderedEdgeCount := by exact_mod_cast bad
  have ep (a b c : Fin n) : (if H.edge a b c then (q : Int) else 0) = (q : Int)*edge a b c := by
    simp [edge]; split <;> simp
  change 0 < total l _
  simp only [total, raw, ep, Int.sub_eq_add_neg, s_add, s_const, s_mul, hl]
  have npos : (0 : Int) < n := by omega
  have h4 := Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_left
    (Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_left pos npos) npos) npos) npos
  simp only [Int.natCast_mul] at h4
  rw [count]
  unfold total at nonneg
  grind only

def swapAt {α : Type} : Nat → List α → List α
  | 0, x::y::rest => y::x::rest
  | i+1, x::rest => x::swapAt i rest
  | _, xs => xs

def moves (word : List Nat) (xs : List α) := word.foldl (fun v i => swapAt i v) xs

private theorem swap_total (l : List α) (F : List α → Int) (j : Nat) :
    listTotal l (fun xs => F (swapAt j xs)) = listTotal l F := by
  unfold listTotal total
  cases j with
  | zero => apply s_comm
  | succ j =>
    congr 1; funext a
    cases j with
    | zero => apply s_comm
    | succ j =>
      congr 1; funext b
      cases j with
      | zero => apply s_comm
      | succ j =>
        congr 1; funext c
        cases j with
        | zero => apply s_comm
        | succ j =>
          congr 1; funext d
          cases j with
          | zero => apply s_comm
          | succ j =>
            congr 1; funext e
            cases j with
            | zero => apply s_comm
            | succ j =>
              congr 1; funext f
              have hn (k : Nat) : swapAt k ([] : List α) = [] := by cases k <;> rfl
              cases j <;> simp only [swapAt, hn]

theorem moves_total (l : List α) (F : List α → Int) (w : List Nat) :
    listTotal l (fun xs => F (moves w xs)) = listTotal l F := by
  induction w with
  | nil => rfl
  | cons j w ih => exact (swap_total l (fun xs => F (moves w xs)) j).trans ih

private theorem sum_swap_map (f : α → β) (i : Nat) (xs : List α) :
    (swapAt i xs).map f = swapAt i (xs.map f) := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ i ih => cases xs <;> simp [swapAt,ih]

theorem move_map (f : α → β) (w : List Nat) (xs : List α) :
    (moves w xs).map f = moves w (xs.map f) := by
  induction w generalizing xs with
  | nil => rfl
  | cons i w ih => exact (ih _).trans (congrArg (moves w) (sum_swap_map ..))

theorem pull_vec (H : Hypergraph3 n) (v : Fin k → Fin n) (x : Vector (Fin k) t) :
    (H.pullback v).pullback x.get = H.pullback (x.map v).get := by
  have eq : (x.map v).get = fun i => v (x.get i) := by
    funext i; change (x.map v)[i.val] = v x[i.val]; simp
  rw [eq]
  rfl

private theorem map4 (v : α → β) (a b c d : α) :
    #v[a,b,c,d].map v = #v[v a,v b,v c,v d] := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_map]
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | k+4 => omega

theorem map5 (v : α → β) (a b c d e : α) :
    #v[a,b,c,d,e].map v = #v[v a,v b,v c,v d,v e] := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_map]
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k+5 => omega

private theorem map6 (v : α → β) (a b c d e f : α) :
    #v[a,b,c,d,e,f].map v = #v[v a,v b,v c,v d,v e,v f] := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_map]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k+6 => omega

theorem row_map (r : Row) (H : Hypergraph3 n) (v : Fin k → Fin n)
    (a b c d e f g : Fin k) :
    r.term (H.pullback v) a b c d e f g =
    r.term H (v a) (v b) (v c) (v d) (v e) (v f) (v g) := by
  cases r <;> simp only [Row.term, pull_vec, map4, map5, map6]

theorem raw_map {p q} (rows) (H : Hypergraph3 n) (v : Fin k → Fin n) (l : List (Fin k)) :
    raw p q rows (H.pullback v) l = raw p q rows H (l.map v) := by
  match l with
  | [a,b,c,d,e,f,g] => simp only [List.map_cons, List.map_nil, raw, weight, row_map]; rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => rfl

/-- A finite local certificate implies the cubic bound for every host order. Each
word specifies a sequence of adjacent swaps. Any nonempty list of words suffices. -/
theorem all_orders_of_local {p q : Nat} (rows : List (Nat × Row))
    (words : List (List Nat)) (ne : words ≠ [])
    (localBound : ∀ G : Hypergraph3 7, G.K4MinusFree →
      s words (fun w => raw p q rows G (moves w [0,1,2,3,4,5,6])) ≤ 0) :
    Target_Turan_K4Minus p q := by
  intro n H hf
  apply Nat.le_of_not_gt
  intro bad
  let l := List.finRange n
  let F := raw p q rows H
  have pos : 0 < listTotal l F := raw_pos _ _ bad
  have comm (ws : List (List Nat)) :
      listTotal l (fun xs => s ws (fun w => F (moves w xs))) =
        (ws.length : Int) * listTotal l F := by
    induction ws with
    | nil =>
      change total l (fun _ _ _ _ _ _ _ => 0) = 0 * _
      simp only [total, s_const, Int.mul_zero, Int.zero_mul]
    | cons w ws ih =>
      have add (A B : List (Fin n) → Int) :
          listTotal l (fun xs => A xs + B xs) = listTotal l A + listTotal l B := by
        simp only [listTotal,total,s_add]
      change listTotal l (fun xs => F (moves w xs) + s ws (fun u => F (moves u xs))) = _
      rw [add, moves_total, ih]
      simp [Int.add_mul]; omega
  have le : listTotal l (fun xs => s words (fun w => F (moves w xs))) ≤ 0 := by
    have nonpos (u : List (Fin n)) (f : Fin n → Int) (h : ∀ i, f i ≤ 0) : s u f ≤ 0 := by
      induction u with
      | nil => exact Int.le_refl 0
      | cons _ _ ih => exact Int.add_nonpos (h _) ih
    unfold listTotal total
    repeat' (apply nonpos; intro)
    rename_i a b c d e f g
    let v := #v[a,b,c,d,e,f,g].get
    have hh := localBound (H.pullback v) (H.free_pullback hf v)
    have map_id : [0,1,2,3,4,5,6].map v = [a,b,c,d,e,f,g] := by rfl
    simpa only [raw_map,move_map,map_id,F] using hh
  rw [comm] at le
  have hp : (0 : Int) < words.length := by cases words <;> simp_all
  exact (Int.not_lt.mpr le) (Int.mul_pos hp pos)

end FlagBound
end TuranK4Minus
