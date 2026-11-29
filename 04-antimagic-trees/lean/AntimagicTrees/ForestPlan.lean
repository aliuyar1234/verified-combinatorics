import AntimagicTrees.EvenTargets

namespace AntimagicTrees

/-- The size calculation also applies after reserving the largest label on one unary edge. -/
structure ForestPlan {n} (cap : Fin n → Nat) (a b p s : Fin n) (sh : GadgetShape) where
  host : Fin n
  different : a≠host ∧ b≠host
  common : sh=.twoPairs ∨ sh=.commonOdd ↔ p=s
  evenParent : sh=.twoPairs → cap p%2=0
  fit : ∀ v, reservedSlots a b p s host v sh ≤ cap v ∧
    cap v-reservedSlots a b p s host v sh≠1

private theorem sum_parity (xs : List Nat) : xs.sum%2=(xs.map (·%2)).sum%2 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mod,ih]

private theorem fourth_odd {n} (cap : Fin n → Nat) (sumEven : ((List.finRange n).map cap).sum%2=0)
    (a b p : Fin n) (ab : a≠b) (ap : a≠p) (bp : b≠p)
    (aa : cap a%2=1) (bb : cap b%2=1) (pp : cap p%2=1) :
    ∃ h, h≠a ∧ h≠b ∧ h≠p ∧ cap h%2=1 := by
  apply Classical.byContradiction; intro no
  let F := putBlocks [(a,[1]),(b,[1]),(p,[1])]
  have size v : (F v).length=cap v%2 := by
    by_cases va : v=a
    · subst v; simp [F,putBlocks,ab,ap,aa]
    by_cases vb : v=b
    · subst v; simp [F,putBlocks,Ne.symm ab,bp,bb]
    by_cases vp : v=p
    · subst v; simp [F,putBlocks,Ne.symm ap,Ne.symm bp,pp]
    have ne : cap v%2≠1 := fun e => no ⟨v,va,vb,vp,e⟩
    simp [F,putBlocks,va,vb,vp]; omega
  have len := (putBlocks_perm [(a,[1]),(b,[1]),(p,[1])]).length_eq
  change ((List.finRange n).flatMap F).length=3 at len
  rw [List.length_flatMap] at len
  simp only [size] at len
  have mod := sum_parity ((List.finRange n).map cap)
  simp only [List.map_map,Function.comp_def,len,sumEven] at mod
  contradiction

theorem forest_plan_ordered {n} (cap : Fin n → Nat) (a b p s : Fin n)
    (sumEven : ((List.finRange n).map cap).sum%2=0) (ab : a≠b)
    (ap : a≠p) (as' : a≠s) (bp : b≠p) (bs : b≠s)
    (ca : cap a=1) (cb : cap b=1) (rest : ∀ v, v≠a → v≠b → cap v≠1)
    (cp : 2≤cap p) (cs : 2≤cap s) (order : cap p%2=1 → cap s%2=1) :
    ∃ sh, Nonempty (ForestPlan cap a b p s sh) := by
  by_cases same : p=s
  · by_cases par : cap p%2=0
    · refine ⟨.twoPairs,⟨p,⟨ap,bp⟩,by simp [same],fun _ => par,?_⟩⟩
      intro v; simp [reservedSlots,widths]; grind
    · have odd : cap p%2=1 := by omega
      obtain ⟨h,ha,hb,hp,ho⟩ := fourth_odd cap sumEven a b p ab ap bp (by omega) (by omega) odd
      have hr := rest h ha hb
      refine ⟨.commonOdd,⟨h,⟨Ne.symm ha,Ne.symm hb⟩,by simp [same],by intro e; contradiction,?_⟩⟩
      intro v; simp [reservedSlots,widths]; grind
  · by_cases oddP : cap p%2=1
    · have oddS := order oddP
      refine ⟨.oppositeTriples,⟨p,⟨ap,bp⟩,by simp [same],by intro e; contradiction,?_⟩⟩
      intro v; simp [reservedSlots,widths]; grind
    · by_cases oddS : cap s%2=1
      · obtain ⟨h,ha,hb,hs,ho⟩ := fourth_odd cap sumEven a b s ab as' bs (by omega) (by omega) oddS
        have hp : h≠p := fun e => oddP (e ▸ ho)
        have hr := rest h ha hb
        refine ⟨.mixed,⟨h,⟨Ne.symm ha,Ne.symm hb⟩,by simp [same],by intro e; contradiction,?_⟩⟩
        intro v; simp [reservedSlots,widths]; grind
      · refine ⟨.threePairs,⟨p,⟨ap,bp⟩,by simp [same],by intro e; contradiction,?_⟩⟩
        intro v; simp [reservedSlots,widths]; grind

end AntimagicTrees
