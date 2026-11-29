import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern

private def fresh (width : Nat) : List Pair → Nat → Bool
  | [],_ => true
  | e::es,mask =>
    let i := width*e.1 + e.2
    !mask.testBit i && fresh width es (mask ||| 2^i)

private theorem fresh_spec (es : List Pair) (mask : Nat) (h : fresh w es mask = true) :
    es.Nodup ∧ ∀ e ∈ es, mask.testBit (w*e.1+e.2) = false := by
  induction es generalizing mask with
  | nil => simp
  | cons e es ih =>
    simp only [fresh,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨nd,avoid⟩ := ih _ h.2
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨fun he => ?_,nd⟩
      have bad := avoid e he
      simp [Nat.testBit_two_pow_self] at bad
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h.1
      · have no := avoid a ha
        simpa using (Bool.or_eq_false_iff.mp (by simpa only [Nat.testBit_or] using no)).1

def fastPack (k v : Nat) (p : State) (ts : List Triple) : Bool :=
  v < ts.length && ts.all (fun (a,b,c) =>
    a < b && b < c && c < p.size && edge k p a b && edge k p a c && edge k p b c) &&
  fresh p.size (ts.flatMap sides) 0

theorem closeFast (h : fastPack k v p ts = true) : Closed k v p := by
  apply closePacking (ts := ts)
  have ⟨ok,nd⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨ok,decide_eq_true (fresh_spec _ _ nd).1⟩

end TuzaSplit.Pattern
