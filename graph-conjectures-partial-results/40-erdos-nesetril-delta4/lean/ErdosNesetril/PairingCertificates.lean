import ErdosNesetril.Pairing

namespace ErdosNesetril.Solution
open FinGraph
set_option maxRecDepth 8192

private def ends (e : Fin 72) : Fin 36 × Fin 36 :=
  let c := e.val/24
  let t := e.val%24
  (⟨12*c+t/2,by omega⟩,⟨if t=0 then 12*((c+1)%3)+2 else
    12*c+2*((t/4+1)%6)+t%2,by split <;> omega⟩)

private def index (a b : Fin 36) : Fin 72 :=
  let encode := fun (u v : Fin 36) => (⟨2*u.val+v.val%2,by omega⟩ : Fin 72)
  if (a.val%12/2+1)%6 = b.val%12/2 then encode a b else encode b a

private def palette (p : Bool) := if p then 11 else 10

-- One certificate for the two halves of pairing (0,1). Rotating the three
-- copies produces certificates for (0,2) and (0,3).
private def color (i : Fin 3) (p : Bool) (e : Fin 72) : Fin (palette p) :=
  let table : Array Nat := #[7,3,6,0,8,9,0,7,8,7,9,10,2,5,6,3,2,5,1,4,9,4,8,1,
    7,9,6,8,5,5,9,8,10,7,4,6,6,8,7,9,5,8,5,9,7,6,10,4,
    3,5,4,9,5,3,8,4,6,7,6,10,8,5,9,9,7,8,3,5,10,6,7,6]
  let x := 24*((e.val/24+3-i.val)%3) + e.val%24
  ⟨table[x]! % palette p, Nat.mod_lt _ (by cases p <;> decide)⟩

private theorem tableCheck : ∀ i p e f, color i p e = color i p f → e ≠ f →
    (matchingPair i p).adj (ends e).1 (ends e).2 = true →
    (matchingPair i p).adj (ends f).1 (ends f).2 = true →
    ¬switchedC6.EdgesConflict (ends e).1 (ends e).2 (ends f).1 (ends f).2 := by
  unfold EdgesConflict
  decide

private theorem upper (i : Fin 3) (p : Bool) : FactorColoring switchedC6 (matchingPair i p) (palette p) := by
  let H := matchingPair i p
  have present {a b} (h : H.adj a b = true) : switchedC6.adj a b = true :=
    (Bool.and_eq_true_iff.mp h).1
  have inv : ∀ a b, switchedC6.adj a b = true →
      SameUnorderedEdge a b (ends (index a b)).1 (ends (index a b)).2 := by
    unfold SameUnorderedEdge; decide
  have sym : ∀ a b, switchedC6.adj a b = true → index a b = index b a := by decide
  refine ⟨fun a b => color i p (index a b), fun a b h => congrArg _ (sym a b (present h)),?_⟩
  intro a b x y ab xy hd hc eq
  have s := inv _ _ (present ab)
  have t := inv _ _ (present xy)
  have member {a b} (h : H.adj a b = true) : H.adj (ends (index a b)).1 (ends (index a b)).2 = true := by
    rcases inv _ _ (present h) with ⟨u,v⟩ | ⟨u,v⟩
    · rwa [← u,← v]
    · rwa [← u,← v,H.symm]
  apply tableCheck i p _ _ eq _ (member ab) (member xy)
  · unfold EdgesConflict at hc ⊢
    unfold SameUnorderedEdge at s t
    grind
  · intro same
    unfold SameUnorderedEdge at hd s t
    grind

/-- The clique lower bounds are attained for each of the three fixed matching pairings. -/
theorem matchingPair_upper (i : Fin 3) :
    FactorColoring switchedC6 (matchingPair i true) 11 ∧
    FactorColoring switchedC6 (matchingPair i false) 10 := ⟨upper i true,upper i false⟩

end ErdosNesetril.Solution
