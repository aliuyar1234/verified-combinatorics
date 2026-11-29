import AntimagicTrees.AllCores

namespace AntimagicTrees

def fullPacking (q : Nat) : Prop := ∃ ts : List IndexTriple, ts.length=((q-1)/2)/3 ∧
  (ts.flatMap tripleIndices).Nodup ∧ ∀ p ∈ ts, admissible q p=true

theorem small_full_packing (q : Nat) (h : q≤25) (odd : q%2=1) : fullPacking q := by
  by_cases h : q=1
  · subst q; exact ⟨[],by decide,by decide,by decide⟩
  by_cases h : q=3
  · subst q; exact ⟨[],by decide,by decide,by decide⟩
  by_cases h : q=5
  · subst q; exact ⟨[],by decide,by decide,by decide⟩
  by_cases h : q=7
  · subst q; exact ⟨[(1,2,3)],by decide,by decide,by decide⟩
  by_cases h : q=9
  · subst q; exact ⟨[(1,2,3)],by decide,by decide,by decide⟩
  by_cases h : q=11
  · subst q; exact ⟨[(1,2,3)],by decide,by decide,by decide⟩
  by_cases h : q=13
  · subst q; exact ⟨[(1,3,4),(2,5,6)],by decide,by decide,by decide⟩
  by_cases h : q=15
  · subst q; exact ⟨[(1,2,3),(4,5,6)],by decide,by decide,by decide⟩
  by_cases h : q=17
  · subst q; exact ⟨[(1,2,3),(4,5,8)],by decide,by decide,by decide⟩
  by_cases h : q=19
  · subst q; exact ⟨[(1,3,4),(2,7,9),(5,6,8)],by decide,by decide,by decide⟩
  by_cases h : q=21
  · subst q; exact ⟨[(1,2,3),(4,5,9),(6,7,8)],by decide,by decide,by decide⟩
  by_cases h : q=23
  · subst q; exact ⟨[(1,2,3),(4,5,9),(6,7,10)],by decide,by decide,by decide⟩
  by_cases h : q=25
  · subst q; exact ⟨[(1,2,3),(4,7,11),(5,8,12),(6,9,10)],by decide,by decide,by decide⟩
  omega

end AntimagicTrees
