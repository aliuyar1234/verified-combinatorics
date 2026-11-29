import RyserConjecture.PartialSeed

namespace RyserConjecture.Replay

/-- Binary lookup with the least significant address bit first. -/
inductive SeedTable
  | leaf (data : Nat)
  | fork (even odd : SeedTable)

def SeedTable.read : SeedTable → Nat → Nat
  | .leaf value, _ => value
  | .fork even odd, n => if n % 2 == 0 then even.read (n/2) else odd.read (n/2)

def unpackSeed (d word : Nat) : Board :=
  (List.range d).map fun a => (List.range 4).map fun p => (word >>> (12*a+3*p)) % 8

def orbitRoutes (A : Board) (next : Nat → Board) (n : Nat) : Board → Nat → Bool
  | [],_ => true
  | x::xs,code =>
    let target := code % 8192
    let iso := (code >>> 13) % (2^26)
    target < n && orbitCheck (A ++ [x]) (next target) iso &&
      orbitRoutes A next n xs (code >>> 39)

def orbitStep (A : Board) (next : Nat → Board) (n code : Nat) : Bool :=
  A.length < 6 && A.all (fun a => a.length == 4 &&
    (List.finRange 4).all (fun p => atPart a p < A.length)) &&
  orbitRoutes A next n (seedNext A) code

private theorem orbitRoutes_get (next : Nat → Board) {A : Board} (n : Nat)
    (xs : Board) (code : Nat) (h : orbitRoutes A next n xs code = true)
    (x : Row) (hx : x ∈ xs) (S : PartialSeed k (A ++ [x])) :
    ∃ j < n, Nonempty (PartialSeed k (next j)) := by
  induction xs generalizing code with
  | nil => cases hx
  | cons y ys ih =>
    simp only [orbitRoutes,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with e | hm
    · subst y
      exact ⟨_,h.1.1,partialSeed_orbit S h.1.2⟩
    · exact ih _ h.2 hm

theorem orbitStep_sound {A : Board} (S : PartialSeed k A)
    (ok : orbitStep A next n code = true) :
    ∃ j < n, Nonempty (PartialSeed k (next j)) := by
  simp only [orbitStep,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,forall_const,beq_iff_eq] at ok
  obtain ⟨x,hx,⟨T⟩⟩ := partialSeed_next S ok.1.1 ok.1.2
  exact orbitRoutes_get next n _ code ok.2 x hx T

end RyserConjecture.Replay
