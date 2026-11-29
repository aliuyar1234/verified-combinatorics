import AntimagicTrees.UniformPacking

namespace AntimagicTrees

/-- Two singleton labels and up to three prescribed zero-sum blocks. -/
structure SwapCore where
  alpha : Nat
  beta : Nat
  firstChild : Nat
  secondChild : Nat
  firstBlock : List Nat
  secondBlock : List Nat
  host : List Nat
  deriving DecidableEq, Repr

def SwapCore.used (c : SwapCore) :=
  [c.firstChild,c.secondChild] ++ c.firstBlock ++ c.secondBlock ++ c.host

def swappedCore (q : Nat) (sh : GadgetShape) (c : SwapCore) : Prop :=
  c.used.Nodup ∧ (∀ x ∈ c.used, 0 < x ∧ x < q ∧ q-x ∈ c.used) ∧
  (c.alpha+c.firstChild)%q = c.beta ∧ (c.beta+c.secondChild)%q = c.alpha ∧
  c.firstBlock.sum%q = 0 ∧ c.secondBlock.sum%q = 0 ∧ c.host.sum%q = 0 ∧
  c.alpha ∈ c.firstBlock ∧
  (if sh = .twoPairs ∨ sh = .commonOdd then c.beta ∈ c.firstBlock else c.beta ∈ c.secondBlock) ∧
  (c.firstBlock.length,c.secondBlock.length,c.host.length) =
    match sh with
    | .twoPairs => (2,0,0)
    | .threePairs => (2,2,0)
    | .oppositeTriples => (3,3,0)
    | .commonOdd => (3,0,3)
    | .mixed => (2,3,3)

instance {q sh c} : Decidable (swappedCore q sh c) := by unfold swappedCore; infer_instance

def catalogCore (q : Nat) (sh : GadgetShape) (alt : Bool) : SwapCore :=
  match sh with
  | .twoPairs => ⟨1,q-1,q-2,2,[1,q-1],[],[]⟩
  | .threePairs =>
    let b := if alt then 4 else 3
    ⟨1,b,b-1,q-(b-1),[1,q-1],[b,q-b],[]⟩
  | .oppositeTriples =>
    let w := if alt then 4 else 3
    ⟨1,q-1,q-2,2,[1,w,q-(1+w)],[q-1,q-w,1+w],[]⟩
  | .commonOdd =>
    let b := if alt then 4 else 3
    ⟨1,b,b-1,q-(b-1),[1,b,q-(1+b)],[],[q-1,q-b,1+b]⟩
  | .mixed => ⟨6,1,q-5,5,[6,q-6],[1,3,q-4],[q-1,q-3,4]⟩

private theorem zeros (q x : Nat) (h : x = q ∨ x=q+q) : x%q=0 := by
  rcases h with h | h <;> simp [h]

private theorem reduces (q x y : Nat) (hy : y < q) (hx : x=y ∨ x=y+q) : x%q=y := by
  rcases hx with h | h <;> simp [h,Nat.mod_eq_of_lt hy]

set_option maxHeartbeats 4000000 in
theorem catalogCore_valid (q : Nat) (hq : 27 ≤ q) (sh : GadgetShape) (alt : Bool) :
    swappedCore q sh (catalogCore q sh alt) := by
  cases sh <;> cases alt <;>
    simp [swappedCore,catalogCore,SwapCore.used,List.nodup_cons] <;>
    repeat' (first | apply And.intro | intro x hx)
  all_goals first | omega | apply zeros <;> omega | apply reduces <;> omega

theorem catalogCore_indices (q : Nat) (hq : 27 ≤ q) (sh : GadgetShape) (alt : Bool) (i : Nat)
    (low : 0<i) (small : 2*i<q) :
    (i ∈ (catalogCore q sh alt).used ∨ q-i ∈ (catalogCore q sh alt).used) ↔
      i ∈ excluded sh alt := by
  cases sh <;> cases alt <;> simp [catalogCore,SwapCore.used,excluded] <;> omega

end AntimagicTrees
