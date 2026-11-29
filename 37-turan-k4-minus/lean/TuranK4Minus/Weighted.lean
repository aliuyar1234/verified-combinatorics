import TuranK4Minus.Variations
import TuranK4Minus.Codegree

namespace TuranK4Minus.Weighted
open FlagBound (s)
open Variations (cubic tri)

/-- Each vertex occurs once per unit of its weight. The order only fixes clone labels. -/
def clones (base : List (Fin n)) (w : Fin n → Nat) :=
  base.flatMap fun i => List.replicate (w i) i

def mass (base : List (Fin n)) (w : Fin n → Nat) := (base.map w).sum

theorem clone_length (base : List (Fin n)) (w : Fin n → Nat) :
    (clones base w).length = mass base w := by simp [clones,mass,List.length_flatMap]

def countOn (H : Hypergraph3 n) (xs : List (Fin n)) :=
  (H.pullback xs.get).orderedEdgeCount

def boundOn (p q : Nat) (H : Hypergraph3 n) (base : List (Fin n)) (w : Fin n → Nat) :=
  q * countOn H (clones base w) ≤ p * (mass base w)^3

def AllWeights (p q n : Nat) := ∀ (H : Hypergraph3 n) (w : Fin n → Nat),
  H.K4MinusFree → boundOn p q H (List.finRange n) w

theorem range_get (xs : List α) : (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem
  · simp
  · intros; simp

theorem count_map (H : Hypergraph3 n) (f : Fin k → Fin n) (xs : List (Fin k)) :
    countOn H (xs.map f) = countOn (H.pullback f) xs := by
  have transport {k m : Nat} (h : k = m) (a : Fin k → Fin n) (b : Fin m → Fin n)
      (agree : ∀ i, a i = b (i.cast h)) :
      (H.pullback a).orderedEdgeCount = (H.pullback b).orderedEdgeCount := by
    subst m
    have : a = b := funext agree
    subst b; rfl
  apply transport (List.length_map ..) _ (fun i => f (xs.get i))
  intro i
  simp [List.get_eq_getElem]

private theorem map_clones (f : Fin k → Fin n) (base : List (Fin k)) (w : Fin n → Nat) :
    (clones base (fun i => w (f i))).map f = clones (base.map f) w := by
  simp [clones,List.map_flatMap,List.flatMap_map]

/-- The induction hypothesis applies to an induced subset at every choice of weights. -/
theorem proper_bound (H : Hypergraph3 n) (hf : H.K4MinusFree)
    (ih : ∀ k, k < n → AllWeights p q k) (base : List (Fin n)) (small : base.length < n)
    (w : Fin n → Nat) : boundOn p q H base w := by
  let f := base.get
  let l := List.finRange base.length
  have ids : l.map f = base := range_get base
  have h := ih _ small (H.pullback f) (fun i => w (f i)) (H.free_pullback hf f)
  unfold boundOn at *
  rw [← count_map, map_clones, ids] at h
  have m : mass l (fun i => w (f i)) = mass base w := by
    simpa only [mass,List.map_map,Function.comp_def] using congrArg (fun ll => mass ll w) ids
  exact m ▸ h

theorem weighted_induction
    (step : ∀ n (H : Hypergraph3 n) (w : Fin n → Nat), H.K4MinusFree →
      (∀ (keep : Fin n → Bool), (∃ t, keep t = false) →
        ∀ v, boundOn p q H ((List.finRange n).filter keep) v) →
      boundOn p q H (List.finRange n) w) : ∀ n, AllWeights p q n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H w hf
    apply step n H w hf
    intro keep omitted v
    apply proper_bound H hf ih
    apply Nat.lt_of_lt_of_eq _ List.length_finRange
    apply List.length_filter_lt_length_iff_exists.mpr
    obtain ⟨t,ht⟩ := omitted
    exact ⟨t,List.mem_finRange t,by simp [ht]⟩

theorem weighted_of_target (h : Target_Turan_K4Minus p q) : ∀ n, AllWeights p q n := by
  intro n H w hf
  let base := List.finRange n
  let xs := clones base w
  have hh := h xs.length (H.pullback xs.get) (H.free_pullback hf xs.get)
  change q * countOn H xs ≤ p * (mass base w)^3
  rw [← clone_length]
  change q * (H.pullback xs.get).orderedEdgeCount ≤ p * xs.length^3
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hh

theorem sum_clones (base : List (Fin n)) (w : Fin n → Nat) (f : Fin n → Int) :
    s (clones base w) f = s base (fun i => (w i : Int)*f i) := by
  induction base with
  | nil => rfl
  | cons a l ih =>
    have rep : s (List.replicate (w a) a) f = (w a : Int)*f a := by
      have aux (k : Nat) : s (List.replicate k a) f = (k : Int)*f a := by
        induction k with
        | zero => simp [s]
        | succ k hk => simp [List.replicate_succ,s,Int.add_mul] at *; omega
      exact aux _
    simpa only [clones,List.flatMap_cons,s,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons] using (show s (List.replicate (w a) a) f + s (clones l w) f = _ from
        congrArg (· + s (clones l w) f) rep |>.trans (congrArg (_ + ·) ih))

theorem sum_indices (xs : List α) (f : α → Int) :
    s (List.finRange xs.length) (fun i => f (xs.get i)) = s xs f := by
  simpa only [s,List.map_map,Function.comp_def] using congrArg (fun l => s l f) (range_get xs)

theorem count_cubic (H : Hypergraph3 n) (w : Fin n → Nat) :
    (countOn H (clones (List.finRange n) w) : Int) = cubic H (fun i => (w i : Int)) := by
  let xs := clones (List.finRange n) w
  have sum (f : Fin n → Int) : s (List.finRange xs.length) (fun i => f (xs.get i)) =
      s (List.finRange n) (fun i => (w i : Int)*f i) :=
    (sum_indices xs f).trans (sum_clones _ w f)
  change ((H.pullback xs.get).orderedEdgeCount : Int) = _
  rw [← Codegree.count]
  change s _ (fun a => s _ (fun b => s _ (fun c =>
    Codegree.edge H (xs.get a) (xs.get b) (xs.get c)))) = _
  rw [sum (fun a => s _ (fun b => s _ (fun c => Codegree.edge H a (xs.get b) (xs.get c))))]
  congr 1; funext a
  rw [sum (fun b => s _ (fun c => Codegree.edge H a b (xs.get c))),← FlagBound.s_mul]
  congr 1; funext b
  rw [sum (Codegree.edge H a b),← FlagBound.s_mul,← FlagBound.s_mul]
  simp only [Codegree.edge,Int.mul_assoc]

theorem target_of_weighted (hw : ∀ n, AllWeights p q n) : Target_Turan_K4Minus p q := by
  intro n H hf
  have hh := hw n H (fun _ => 1) hf
  have cs : clones (List.finRange n) (fun _ => 1) = List.finRange n := by simp [clones]
  have ms := clone_length (List.finRange n) (fun _ => 1)
  rw [cs,List.length_finRange] at ms
  unfold boundOn at hh
  rw [cs,← ms] at hh
  have en : countOn H (List.finRange n) = H.orderedEdgeCount := by
    have gen {k} (he : n=k) (f : Fin k → Fin n) (hf : ∀ i, f i = i.cast he.symm) :
        (H.pullback f).orderedEdgeCount = H.orderedEdgeCount := by
      subst k
      have h : f = id := funext hf
      subst f; rfl
    exact gen List.length_finRange.symm _ (by intro i; apply Fin.ext; simp [List.get_eq_getElem])
  simpa only [en,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hh

end TuranK4Minus.Weighted
