import InducibilityP4.PackedIdentity
namespace InducibilityP4.Seven.PackedIdentity
def columnAt (s : SquareData) (B : Nat) (c : Nat → Int) (t : Nat) : Bool :=
  c t == horner B s.flags 0 (fun j => s.factors.entry j t)
def rowAt (s : SquareData) (B : Nat) (c : Nat → Int) (i : Nat) : Bool :=
   horner B s.flags 0 (s.gram.entry i) == lin s.factors.width s.rank 0 (s.factors.rows[i]?.getD 0) c

theorem valid_with_pages (s : SquareData) (B : Nat) (c : Nat → Int)
    (hb : 2^s.gram.width*2 + s.rank*((2^s.factors.width*2)*(2^s.factors.width*2)) < B)
    (hc : ∀ t : Fin s.rank, columnAt s B c t = true)
    (hr : ∀ i : Fin s.flags, rowAt s B c i = true) : s.Valid := by
  let cols := Array.ofFn (fun t : Fin s.rank => c t.val)
  apply valid_of_packed s B cols hb
  · intro t
    simpa [cols, columnTest, columnAt, t.isLt] using hc t
  · intro i
    have eq (rank start w a : Nat) (le : start+rank ≤ s.rank) :
        lin w rank start a (fun t => cols[t]?.getD 0) = lin w rank start a c := by
      induction rank generalizing start a with
      | zero => rfl
      | succ rank ih =>
        have ht : start < s.rank := by omega
        simp [lin, cols, ht, ih (start+1) (a >>> w) (by omega)]
    simp only [rowTest, eq s.rank 0 _ _ (by omega)]
    exact hr i
end InducibilityP4.Seven.PackedIdentity
