import AharoniBerger.SixBoardCheck

namespace AharoniBerger.SixBoard

abbrev inc (c : Fin 5) : Fin 7 := c.castLE (by decide)

def perm (w : Nat) (i : Fin 7) := vertex (w/7^i.val)
def short (w : Nat) (i : Fin 5) := color (perm w (inc i)).val

def patternList : List Nat := [16226, 16275, 16184, 16282, 16037, 16269, 16136, 16283, 16038]

def Places (v w : Nat) (p : Fin 5 → Fin 7) : Prop :=
  (∀ i j, perm w i = perm w j → i = j) ∧
  ∀ c, perm w (inc c) = inc (short w c) ∧ perm w (digit v c) = p (short w c)

def checkOrbit (w : Nat) (p : Fin 5 → Fin 7) : Bool :=
  if w = 0 then decide (∃ c d, c ≠ d ∧ p c = p d)
  else if w < 8 then decide (∀ c, vertex (w-1) ≠ inc c ∧ vertex (w-1) ≠ p c)
  else
    let v := patternList[w % 16]?.getD 0
    decide (v ∈ patternList ∧ (∀ i j, perm (w/16) i = perm (w/16) j → i = j) ∧
      ∀ c, perm (w/16) (inc c) = inc (short (w/16) c) ∧
        perm (w/16) (digit v c) = p (short (w/16) c))

theorem forall7 (P : Fin 7 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ i, P i := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

def tuple (a b c d e : Fin 7) : Fin 5 → Fin 7 :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))))

theorem matches_sound {w : Nat} {p : Fin 5 → Fin 7} (h : checkOrbit w p = true)
    (hp : Function.Injective p) :
    (∃ z, ∀ c, z ≠ inc c ∧ z ≠ p c) ∨ ∃ v ∈ patternList, ∃ u, Places v u p := by
  simp only [checkOrbit] at h
  split at h
  · obtain ⟨c,d,ne,eq⟩ := of_decide_eq_true h
    exact False.elim (ne (hp eq))
  · split at h
    · exact Or.inl ⟨_,of_decide_eq_true h⟩
    · obtain ⟨mem,hi,hs⟩ := of_decide_eq_true h
      exact Or.inr ⟨_,mem,_,hi,hs⟩

end AharoniBerger.SixBoard
