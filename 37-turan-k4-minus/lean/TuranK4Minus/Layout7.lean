import TuranK4Minus.Orders

namespace TuranK4Minus.Layout7
open Orders FlagBound

abbrev Layout := List (Fin 7)
def layouts := arrangements 7 labels

/-- Internal permutations of the two extensions, including exchange for equal pairs. -/
inductive Kind where | one | three | five

def ordered (kind : Kind) : Layout → Bool
  | [a,b,c,d,e,f,g] => match kind with
    | .one => b<c && c<d && e<f && f<g
    | .three => d<e && f<g && d<f
    | .five => a<b && b<c && c<d && d<e && f<g
  | _ => false

def representatives (kind : Kind) := layouts.filter (ordered kind)

def orbit (kind : Kind) : Layout → List Layout
  | [a,b,c,d,e,f,g] => match kind with
    | .one => (arrangements 3 [b,c,d]).flatMap fun x =>
        (arrangements 3 [e,f,g]).map fun y => a::(x++y)
    | .three => [[d,e,f,g],[e,d,f,g],[d,e,g,f],[e,d,g,f],
        [f,g,d,e],[g,f,d,e],[f,g,e,d],[g,f,e,d]].map fun t => a::b::c::t
    | .five => (arrangements 5 [a,b,c,d,e]).flatMap fun r =>
        [r++[f,g],r++[g,f]]
  | _ => []

private def code (l : Layout) : Nat := l.foldl (fun acc x => 8*acc+x.val) 0

private def radix : Nat → List (Nat × Layout) → List (Nat × Layout)
  | 0, xs => xs
  | n+1, xs =>
    let ys := radix n xs
    let p := fun (x : Nat × Layout) => !x.1.testBit n
    ys.filter p ++ ys.filter (fun x => !p x)

private theorem radix_perm (n : Nat) (xs : List (Nat × Layout)) : (radix n xs).Perm xs := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (List.filter_append_perm _ _).trans ih

private def sort (l : List Layout) := (radix 21 (l.map (fun a => (code a,a)))).map Prod.snd

private theorem sort_perm (l : List Layout) : (sort l).Perm l := by
  simpa [sort,List.map_map,Function.comp_def] using
    (radix_perm 21 (l.map (fun a => (code a,a)))).map Prod.snd

theorem same {xs ys : List Layout} (eq : sort xs = sort ys) : xs.Perm ys := by
  have h := sort_perm xs
  rw [eq] at h
  exact h.symm.trans (sort_perm ys)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem partition (k : Kind) : ((representatives k).flatMap (orbit k)).Perm layouts := by
  cases k <;> apply same <;> decide +kernel

theorem sizes : (representatives .one).length = 140 ∧
    (representatives .three).length = 630 ∧ (representatives .five).length = 21 := by
  decide +kernel

private theorem sum_perm {xs ys : List α} (p : xs.Perm ys) (f : α → Int) :
    s xs f = s ys f := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap a b l => simp [s]; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem sum_flat (l : List α) (g : α → List β) (f : β → Int) :
    s (l.flatMap g) f = s l (fun a => s (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [s] using congrArg (s (g a) f + ·) ih

/-- Reindex any exact coefficient sum by its root positions and extension sets. -/
theorem contract (k : Kind) (f : Layout → Int) :
    s layouts f = s (representatives k) (fun a => s (orbit k a) f) :=
  (sum_perm (partition k) f).symm.trans (sum_flat ..)

theorem contract_invariant (k : Kind) (f : Layout → Int)
    (inv : ∀ a ∈ representatives k, ∀ b ∈ orbit k a, f b = f a) :
    s layouts f = s (representatives k) (fun a => ((orbit k a).length : Int)*f a) := by
  rw [contract k f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [← s_const]
  exact congrArg List.sum (List.map_congr_left (inv a ha))

end TuranK4Minus.Layout7
