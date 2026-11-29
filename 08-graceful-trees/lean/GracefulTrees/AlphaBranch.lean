import GracefulTrees.Defs

namespace GracefulTrees

/-- In a height-three branch rooted at a leaf labeled zero, an alpha labeling
must give its unique neighbor the maximum label (the edge of maximum weight).
Index its m children by their low labels 1,...,m and the s terminal leaves by
their high labels m+1,...,m+s. Here parent(j) is the low label at the other end
of leaf edge j. The hub edges already have all weights s+1,...,s+m+1. -/
theorem alpha_branch_leaf_weights_iff {m s : Nat} (parent : Fin s → Fin (m+1)) :
    ((∀ j, m+1+j.val-(parent j).val≤s) ∧
     (∀ j k, m+1+j.val-(parent j).val=m+1+k.val-(parent k).val → j=k)) ↔
    ∀ j, (parent j).val=m := by
  constructor
  · rintro ⟨bound,inj⟩
    let f (j : Fin s) : Fin s := ⟨m+j.val-(parent j).val,by
      have := bound j; have := (parent j).isLt; omega⟩
    have above (j : Fin s) : j.val≤(f j).val := by
      have := (parent j).isLt; dsimp [f]; omega
    let rec same (j : Fin s) : f j=j := by
      by_cases eq : f j=j
      · exact eq
      · have larger : j.val<(f j).val := by
          have := above j
          have diff : (f j).val≠j.val := fun h => eq (Fin.ext h)
          omega
        have next : f (f j)=f j := same (f j)
        apply inj
        have h := congrArg Fin.val next
        change m+(f j).val-(parent (f j)).val=m+j.val-(parent j).val at h
        have := (parent (f j)).isLt; have := (parent j).isLt; omega
    termination_by s-j.val
    decreasing_by change s-(f j).val<s-j.val; have := (f j).isLt; omega
    intro j
    have h := congrArg Fin.val (same j)
    change m+j.val-(parent j).val=j.val at h
    have := (parent j).isLt; omega
  · intro allMax; constructor
    · intro j; rw [allMax]; have := j.isLt; omega
    · intro j k eq; rw [allMax j,allMax k] at eq; exact Fin.ext (by omega)

end GracefulTrees
