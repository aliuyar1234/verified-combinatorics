import Std
namespace Folkman.Solution.RoundTwo.Record
theorem singleton {p : Nat → Prop} {a : Nat} (h : p a) : ∀ i, a≤i → i<a+1 → p i := by
  intro i lo hi
  have eq : i=a := by omega
  exact eq.symm ▸ h

theorem joinRanges {p : Nat → Prop} {a b c : Nat} (l : ∀ i, a≤i → i<b → p i)
    (r : ∀ i, b≤i → i<c → p i) : ∀ i, a≤i → i<c → p i := by
  intro i lo hi; by_cases e : i<b
  · exact l i lo e
  · exact r i (by omega) hi

end Folkman.Solution.RoundTwo.Record
