import AntimagicTrees.Window

namespace AntimagicTrees

inductive GadgetShape where
  | twoPairs | threePairs | oppositeTriples | commonOdd | mixed
  deriving DecidableEq, Repr

/-- Indices consumed by the leading gadget. The Boolean selects a catalog switch. -/
def excluded (sh : GadgetShape) (alt : Bool) : List Nat :=
  match sh, alt with
  | .twoPairs, _ => [1,2]
  | .threePairs, false => [1,2,3]
  | .threePairs, true => [1,3,4]
  | .oppositeTriples, false | .commonOdd, false => [1,2,3,4]
  | .oppositeTriples, true => [1,2,4,5]
  | .commonOdd, true => [1,3,4,5]
  | .mixed, _ => [1,3,4,5,6]

def goodTriple (q : Nat) (holes : List Nat) (p : IndexTriple) : Prop :=
  admissible q p = true ∧ ∀ x ∈ tripleIndices p, x ∉ holes

def packsCatalog (q : Nat) (sh : GadgetShape) (alt : Bool) (ts : List IndexTriple) : Prop :=
  ts.length = ((q-1)/2 - (excluded sh alt).length)/3 ∧ (ts.flatMap tripleIndices).Nodup ∧
  ∀ p ∈ ts, goodTriple q (excluded sh alt) p

/-- Add the at-most-one exceptional triple to a Langford matching in its indicated window. -/
theorem assemble_window {q d t h : Nat} (P : LangfordMatching d t h) (hs : 0 < d) (ht : 0 < t)
    (sh : GadgetShape) (alt : Bool) (extra : List IndexTriple)
    (exNodup : (extra.flatMap tripleIndices).Nodup)
    (exGood : ∀ p ∈ extra, goodTriple q (excluded sh alt) p)
    (size : extra.length+t = ((q-1)/2-(excluded sh alt).length)/3)
    (bounds : ∀ x, inWindow d t h x → 2*x < q ∧ x ∉ excluded sh alt ∧ x ∉ extra.flatMap tripleIndices) :
    ∃ ts, packsCatalog q sh alt ts := by
  obtain ⟨ws,len,nd,good⟩ := langford_window P hs ht
  refine ⟨extra++ws,by simp [len,size],?_,?_⟩
  · rw [List.flatMap_append,List.nodup_append]
    refine ⟨exNodup,nd,?_⟩
    intro a ha b hb e
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hb
    exact (bounds b ((good p hp).2.2.2.2 b hm)).2.2 (e ▸ ha)
  · intro p hp
    rcases List.mem_append.mp hp with he | hw
    · exact exGood p he
    obtain ⟨i,j,k⟩ := p
    obtain ⟨pos,l1,l2,eq,inside⟩ := good _ hw
    have maxK := (bounds k (inside k (by simp [tripleIndices]))).1
    exact ⟨by simpa [admissible] using And.intro pos (And.intro l1
      (And.intro l2 (And.intro maxK (Or.inl eq)))), fun x hx => (bounds x (inside x hx)).2.1⟩

end AntimagicTrees
