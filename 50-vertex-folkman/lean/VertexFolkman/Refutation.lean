import VertexFolkman.Defs
import Std

namespace VertexFolkman.Refutation

/-- Bits set in the mask describe assignments already made along a branch. -/
def Holds (p : Nat → Prop) (s : Nat) := ∀ i, s.testBit i = true → p i

def put (s v c : Nat) := s ||| (1 <<< (3*v+c))

theorem holds_put {p s v c} (h : Holds p s) (hc : p (3*v+c)) : Holds p (put s v c) := by
  intro i hi
  simp [put, Nat.testBit_or, Nat.testBit_shiftLeft] at hi
  rcases hi with hi | hi
  · exact h i hi
  · have : i = 3*v+c := by
      by_cases he : 3*v+c ≤ i
      · simp [he, Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
        omega
      · simp [he] at hi
    simpa [this] using hc

theorem holds_subset {p a b} (h : Holds p b) (hab : a &&& b = a) : Holds p a := by
  intro i hi
  have hh := congrArg (fun x : Nat => x.testBit i) hab
  simp [Nat.testBit_and, hi] at hh
  exact h i hh

/-- Read a preorder proof. A branch consumes one child per available color.
A leaf cites a forbidden mask. Zero signals rejection, one marks end of input. -/
def check (n : Nat) (three : Bool) (bad : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d+1, s, code =>
    if code ≤ 1 then 0 else
    let op := code % 4096
    let tail := code >>> 12
    if op < n then
      let a := check n three bad d (put s op 0) tail
      if a = 0 then 0 else
      let b := check n three bad d (put s op 1) a
      if b = 0 then 0 else
      if three then check n three bad d (put s op 2) b else b
    else
      let m := bad (op-n)
      if m &&& s = m then tail else 0

structure Model (n : Nat) (three : Bool) (bad : Nat → Nat) (p : Nat → Prop) : Prop where
  colors : ∀ v, v < n → p (3*v+0) ∨ p (3*v+1) ∨ (three = true ∧ p (3*v+2))
  valid : ∀ j, ¬Holds p (bad j)

theorem check_sound {n three bad p} (M : Model n three bad p)
    (d s code : Nat) (hs : Holds p s) : check n three bad d s code = 0 := by
  induction d generalizing s code with
  | zero => rfl
  | succ d ih =>
    unfold check
    split
    · rfl
    · dsimp only
      split
      next hv =>
        rcases M.colors _ hv with h | h | ⟨ht,h⟩
        · simp [ih _ _ (holds_put hs h)]
        · split
          · rfl
          · simp [ih _ _ (holds_put hs h)]
        · subst three
          split
          · rfl
          · split
            · rfl
            · exact ih _ _ (holds_put hs h)
      next =>
        split
        next he => exact False.elim (M.valid _ (holds_subset hs he))
        next => rfl

end VertexFolkman.Refutation

namespace VertexFolkman.Refutation

def Rejected (n : Nat) (three : Bool) (bad : Nat → Nat) (s : Nat) :=
  ∀ p, Model n three bad p → Holds p s → False

theorem byTrace {n three bad s} (fuel code : Nat)
    (done_ : check n three bad fuel s code = 1) : Rejected n three bad s := by
  intro p model hs
  have hh := check_sound model fuel s code hs
  omega

theorem fork3 {n bad s} (v : Nat) (hv : v < n)
    (a : Rejected n true bad (put s v 0)) (b : Rejected n true bad (put s v 1))
    (c : Rejected n true bad (put s v 2)) : Rejected n true bad s := by
  intro p m hs
  rcases m.colors v hv with h | h | ⟨_,h⟩
  · exact a p m (holds_put hs h)
  · exact b p m (holds_put hs h)
  · exact c p m (holds_put hs h)

end VertexFolkman.Refutation
