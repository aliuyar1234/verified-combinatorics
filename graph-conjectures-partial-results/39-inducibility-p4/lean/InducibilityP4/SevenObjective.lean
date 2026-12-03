import InducibilityP4.CanonPath
import InducibilityP4.SmallUpper

namespace InducibilityP4.SevenObjective
open Canon Flags

/-- Four-element subsets in lexicographic order, matching the host evaluator. -/
def quartets : List (List (Fin 7)) :=
  [[0, 1, 2, 3],
   [0, 1, 2, 4],
   [0, 1, 2, 5],
   [0, 1, 2, 6],
   [0, 1, 3, 4],
   [0, 1, 3, 5],
   [0, 1, 3, 6],
   [0, 1, 4, 5],
   [0, 1, 4, 6],
   [0, 1, 5, 6],
   [0, 2, 3, 4],
   [0, 2, 3, 5],
   [0, 2, 3, 6],
   [0, 2, 4, 5],
   [0, 2, 4, 6],
   [0, 2, 5, 6],
   [0, 3, 4, 5],
   [0, 3, 4, 6],
   [0, 3, 5, 6],
   [0, 4, 5, 6],
   [1, 2, 3, 4],
   [1, 2, 3, 5],
   [1, 2, 3, 6],
   [1, 2, 4, 5],
   [1, 2, 4, 6],
   [1, 2, 5, 6],
   [1, 3, 4, 5],
   [1, 3, 4, 6],
   [1, 3, 5, 6],
   [1, 4, 5, 6],
   [2, 3, 4, 5],
   [2, 3, 4, 6],
   [2, 3, 5, 6],
   [2, 4, 5, 6],
   [3, 4, 5, 6]]

def pathMask (m : Nat) : Int :=
  if [13,14,19,22,26,28,35,37,41,44,49,50].contains m then 1 else 0

/-- Bits of the upper triangle in column-major order. -/
def code {n : Nat} (G : FinGraph n) (a b c d : Fin n) : Nat :=
  (G.adj a b).toNat + 2*(G.adj a c).toNat + 4*(G.adj b c).toNat +
  8*(G.adj a d).toNat + 16*(G.adj b d).toNat + 32*(G.adj c d).toNat

def indicator {n : Nat} (G : FinGraph n) : List (Fin n) → Int
  | a::b::c::d::_ => pathMask (code G a b c d)
  | _ => 0

def subsetCount (G : FinGraph 7) : Int := total quartets (indicator G)

private theorem flat_total (l : List α) (g : α → List β) (f : β → Int) :
    total (l.flatMap g) f = total l (fun a => total (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [total, List.sum_append, List.map_append] using congrArg (total (g a) f + ·) ih

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem base_four (H : FinGraph 4) :
    symmetrize (orders 4) (directedPath H) (List.finRange 4) =
    2 * pathMask (code H 0 1 2 3) := by
  have checked : ∀ a b c d e f : Bool,
      let J := SmallUpper.host a b c d e f
      symmetrize (orders 4) (directedPath J) (List.finRange 4) =
        2 * pathMask (code J 0 1 2 3) := by decide +kernel
  exact SmallUpper.as_host H ▸ checked _ _ _ _ _ _

private theorem quartet_count (G : FinGraph 7) (vs : List (Fin 7))
    (hlen : vs.length = 4) (hn : vs.Nodup) :
    total (arrangements 4 vs) (directedPath G) = 2 * indicator G vs := by
  let f (i : Fin 4) := vs[i.val]'(by rw [hlen]; exact i.isLt)
  have hm : (List.finRange 4).map f = vs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp [f]
  have hp : symmetrize (orders 4) (directedPath G) vs =
      symmetrize (orders 4) (directedPath (G.pullback f)) (List.finRange 4) := by
    conv => lhs; rw [← hm]
    simp [symmetrize, reorder_map, directed_map]
  rw [←symmetrize_eq_arrangements 4 vs hlen hn, hp, base_four]
  conv => rhs; rw [←hm]
  rfl

private theorem path_take4 {n : Nat} (G : FinGraph n) (xs : List (Fin n)) :
    directedPath G (xs.take 4) = directedPath G xs := by
  rcases xs with _|⟨a,xs⟩ <;> try rfl
  rcases xs with _|⟨b,xs⟩ <;> try rfl
  rcases xs with _|⟨c,xs⟩ <;> try rfl
  rcases xs with _|⟨d,xs⟩ <;> rfl

private theorem total_map' (l : List α) (g : α → β) (f : β → Int) :
    total (l.map g) f = total l (fun x => f (g x)) := by simp [total, List.map_map, Function.comp_def]

private theorem sum_prefix (k r : Nat) (l : List (Fin 7)) (nodup : l.Nodup)
    (hlen : l.length = k+r) (f : List (Fin 7) → Int) :
    total (arrangements (k+r) l) (fun xs => f (xs.take k)) =
    ((orders r).length : Int) * total (arrangements k l) f := by
  induction k generalizing l f with
  | zero =>
    simp only [Nat.zero_add] at hlen ⊢
    have h := congrArg List.length (reorder_orders r l hlen nodup)
    simp only [List.length_map] at h
    change total (arrangements r l) (fun _ => f []) = (orders r).length * total [[]] f
    rw [total_const, ←h]
    simp [total]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [arrangements, flat_total]
    rw [←total_mul]
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    change total ((arrangements (k+r) (l.erase x)).map (x::·)) (fun xs => f (xs.take (k+1))) =
      _ * total ((arrangements k (l.erase x)).map (x::·)) f
    rw [total_map',total_map']
    simp only [List.take_succ_cons]
    exact ih (l.erase x) (nodup.erase x) (by rw [List.length_erase_of_mem hx,hlen]; omega) (fun ys => f (x::ys))

private def grouped := quartets.flatMap (arrangements 4)
private def prefixes := arrangements 4 (List.finRange 7)

private def key (xs : List (Fin 7)) : Nat := xs.foldl (fun a v => 8*a+v.val) 0

private def radix : Nat → List (List (Fin 7)) → List (List (Fin 7))
  | 0, xs => xs
  | k+1, xs =>
    let p := fun x => (key x).testBit k
    radix k (xs.filter p) ++ radix k (xs.filter (fun x => !p x))

private theorem radix_perm (k : Nat) (xs : List (List (Fin 7))) :
    (radix k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ xs)

/-- Sorting both fixed lists checks the multiplicities independently of graph edges. -/
private theorem prefix_perm : prefixes.Perm grouped := by
  have h : radix 12 prefixes = radix 12 grouped := by decide +kernel
  exact (radix_perm 12 prefixes).symm.trans (h ▸ radix_perm 12 grouped)

theorem normalized (H : FinGraph 7) :
    symmetrize (orders 7) (directedPath H) (List.finRange 7) * 12 = 144 * subsetCount H := by
  rw [symmetrize_eq_arrangements _ _ (List.length_finRange) (List.nodup_finRange _)]
  let f := directedPath H
  have hp := sum_prefix 4 3 (List.finRange 7) (List.nodup_finRange _) rfl f
  have htake : (fun xs : List (Fin 7) => f (xs.take 4)) = f := funext (path_take4 H)
  rw [htake] at hp
  have six : (orders 3).length = 6 := by decide
  rw [six] at hp
  change total (arrangements 7 (List.finRange 7)) f = 6 * total prefixes f at hp
  rw [hp,total_perm prefix_perm,grouped,flat_total]
  have hq : ∀ xs ∈ quartets, xs.length = 4 ∧ xs.Nodup := by decide +kernel
  have hmap : total quartets (fun a => total (arrangements 4 a) f) = 2 * subsetCount H := by
    rw [subsetCount, ←total_mul]
    unfold total
    apply congrArg List.sum
    exact List.map_congr_left (fun a ha => quartet_count H a (hq a ha).1 (hq a ha).2)
  rw [hmap]
  omega

end InducibilityP4.SevenObjective
