import AntimagicTrees.AllCores

namespace AntimagicTrees

structure ChainCore where
  a : Nat
  b : Nat
  z : Nat
  block : List Nat
  host : List Nat
  deriving DecidableEq

def ChainCore.used (c : ChainCore) := [c.b,c.z]++c.block++c.host

def chainOK (q : Nat) (odd : Bool) (c : ChainCore) : Prop :=
  c.used.Nodup ∧ (∀ x ∈ c.used, 0<x ∧ x<q ∧ q-x∈c.used) ∧ c.a ∈ c.block ∧
  c.a≠c.b ∧ (c.a+c.b)%q=0 ∧ (c.b+c.z)%q=c.a ∧ c.block.sum%q=c.b ∧
  c.host.sum%q=0 ∧ (c.block.length,c.host.length)=(if odd then (3,3) else (2,0))

instance {q b c} : Decidable (chainOK q b c) := by unfold chainOK; infer_instance

def chainShape (b : Bool) : GadgetShape := if b then .oppositeTriples else .twoPairs

def chainMax (q : Nat) (b : Bool) :=
  if q=11 ∧ b=false then 0 else ((q-1)/2-pairBudget (chainShape b))/3

def chainSupply (q : Nat) (b : Bool) : Prop :=
  ∃ (c : ChainCore) (ts : List IndexTriple), chainOK q b c ∧ ts.length=chainMax q b ∧
    (ts.flatMap tripleIndices).Nodup ∧ ∀ p ∈ ts, admissible q p=true ∧
      ∀ x ∈ tripleIndices p, x∉c.used ∧ q-x∉c.used

def chainCore (q : Nat) (b alt : Bool) : ChainCore :=
  if b then
    if alt then ⟨2,q-2,4,[2,q-5,1],[5,q-1,q-4]⟩ else ⟨2,q-2,4,[2,q-1,q-3],[1,3,q-4]⟩
  else ⟨1,q-1,2,[1,q-2],[]⟩

private theorem reduceChain (q x y : Nat) (hy : y<q)
    (hx : x=y ∨ x=y+q ∨ x=y+q+q) : x%q=y := by rcases hx with e | e | e <;> simp [e,Nat.mod_eq_of_lt hy]

set_option maxHeartbeats 2000000 in
theorem chainCore_valid (q : Nat) (hq : 27≤q) (b alt : Bool) : chainOK q b (chainCore q b alt) := by
  cases b <;> cases alt <;> simp [chainOK,chainCore,ChainCore.used] <;> repeat' apply And.intro
  all_goals first | omega | apply reduceChain <;> omega

theorem large_chain_supply {q} (hq : 27≤q) (odd : q%2=1) (b : Bool) : chainSupply q b := by
  obtain ⟨alt,ts,sz,nd,hs⟩ := catalog_packings hq odd (chainShape b)
  have size : (excluded (chainShape b) alt).length=pairBudget (chainShape b) := by cases b <;> cases alt <;> rfl
  refine ⟨chainCore q b alt,ts,chainCore_valid q hq b alt,?_,nd,?_⟩
  · simpa [size,chainMax,show q≠11 by omega] using sz
  · intro p hp
    obtain ⟨ha,holes⟩ := hs p hp
    refine ⟨ha,fun x hx => ?_⟩
    have he := holes x hx
    obtain ⟨i,j,k⟩ := p
    simp [admissible] at ha; simp [tripleIndices] at hx
    cases b <;> cases alt <;> simp [chainShape,excluded,chainCore,ChainCore.used] at he ⊢ <;> omega

end AntimagicTrees
