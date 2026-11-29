import AntimagicTrees.Packing
import AntimagicTrees.LangfordFamilies

namespace AntimagicTrees

private def shiftedTriple (d t : Nat) (p : Nat × Nat) : IndexTriple :=
  (p.2-p.1,d+t+p.1,d+t+p.2)

/-- The three index entries are disjoint across all matched position pairs. -/
private theorem shifted_nodup {d t h} (P : LangfordMatching d t h) :
    ((P.pairs.map (shiftedTriple d t)).flatMap tripleIndices).Nodup := by
  rw [List.flatMap_map]
  have pos := List.pairwise_flatMap.mp P.positions
  have diff := List.pairwise_map.mp P.differences
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p hp
    obtain ⟨a,b⟩ := p
    have ok := P.valid (a,b) hp
    simp [tripleIndices,shiftedTriple]
    omega
  · apply (pos.2.imp₂ (l := P.pairs) (hS := diff) (H := fun a b hp hd => And.intro hp hd)).imp_of_mem
    intro p q hp hq hs x hx y hy eq
    obtain ⟨a,b⟩ := p
    obtain ⟨c,e⟩ := q
    have oka := P.valid (a,b) hp
    have okb := P.valid (c,e) hq
    have hd : b-a ≠ e-c := hs.2
    have lift (i j : Nat) (ha : i ∈ [a,b]) (hb : j ∈ [c,e]) : i ≠ j := hs.1 i ha j hb
    have hac := lift a c (by simp) (by simp)
    have hae := lift a e (by simp) (by simp)
    have hbc := lift b c (by simp) (by simp)
    have hbe := lift b e (by simp) (by simp)
    simp [tripleIndices,shiftedTriple] at hx hy
    omega

def inWindow (d t h x : Nat) : Prop :=
  d ≤ x ∧ x < d+3*t+h ∧ (h=0 ∨ x ≠ d+3*t-1)

theorem langford_window {d t h} (P : LangfordMatching d t h) (hd : 0 < d) (ht : 0 < t) :
    ∃ ts : List IndexTriple, ts.length = t ∧ (ts.flatMap tripleIndices).Nodup ∧
      ∀ p ∈ ts, 0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.1+p.2.1=p.2.2 ∧
        ∀ x ∈ tripleIndices p, inWindow d t h x := by
  refine ⟨P.pairs.map (shiftedTriple d t), by simp [P.count], shifted_nodup P,?_⟩
  intro p hp
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hp
  obtain ⟨lt,hi,hole,lo,up⟩ := P.valid (a,b) hab
  dsimp [shiftedTriple,tripleIndices] at *
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro x hx
  simp at hx
  unfold inWindow
  rcases hole with eq | pair <;> omega

end AntimagicTrees
