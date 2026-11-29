import AharoniBerger.FiveRealize
import AharoniBerger.ReplayTriple

namespace AharoniBerger.FiveRealize
open FourMixed

/-- If the short rows cover a common set of left endpoints, an obstruction
has an actual endpoint pair present in all three of them. -/
theorem shared_of_common_left {a b c : Fin 4 → Fin L × Fin R} {d : Fin 5 → Fin L × Fin R}
    (ha : Matching a) (hb : Matching b) (hc : Matching c) (hd : Matching d)
    (bad : ¬ ∃ i j k t, Apart (a i) (b j) ∧ Apart (a i) (c k) ∧ Apart (a i) (d t) ∧
      Apart (b j) (c k) ∧ Apart (b j) (d t) ∧ Apart (c k) (d t))
    (bAll : ∀ i, ∃ j, (a i).1 = (b j).1) (cAll : ∀ i, ∃ j, (a i).1 = (c j).1) :
    ∃ i j k, a i = b j ∧ a i = c k := by
  classical
  let s i := (bAll i).choose
  let t i := (cAll i).choose
  have hs i : (a i).1 = (b (s i)).1 := (bAll i).choose_spec
  have ht i : (a i).1 = (c (t i)).1 := (cAll i).choose_spec
  have si i j (hne : i ≠ j) : s i ≠ s j := fun h => (ha i j hne).1 ((hs i).trans
    ((congrArg (fun z => (b z).1) h).trans (hs j).symm))
  have ti i j (hne : i ≠ j) : t i ≠ t j := fun h => (ha i j hne).1 ((ht i).trans
    ((congrArg (fun z => (c z).1) h).trans (ht j).symm))
  obtain ⟨w, wi, wa⟩ := FiveAlign.align (fun i => (a i).1) (fun j => (d j).1)
    (fun i j hn => (ha i j hn).1) (fun i j hn => (hd i j hn).1) (by decide)
  let l := incidence (fun i => (a i).1) (fun i => (b (s i)).1)
    (fun i => (c (t i)).1) (fun i => (d (w i)).1)
  let r := incidence (fun i => (a i).2) (fun i => (b (s i)).2)
    (fun i => (c (t i)).2) (fun i => (d (w i)).2)
  have vl : FiveModel.Valid l := valid _ _ _ _ (fun i j hn => (ha _ _ hn).1)
    (fun i j hn => (hb _ _ (si _ _ hn)).1) (fun i j hn => (hc _ _ (ti _ _ hn)).1)
    (fun i j hn => (hd _ _ (wi _ _ hn)).1)
  have vr : FiveModel.Valid r := valid _ _ _ _ (fun i j hn => (ha _ _ hn).2)
    (fun i j hn => (hb _ _ (si _ _ hn)).2) (fun i j hn => (hc _ _ (ti _ _ hn)).2)
    (fun i j hn => (hd _ _ (wi _ _ hn)).2)
  have al : FiveModel.Aligned l := by
    refine ⟨?_, ?_, fun i j h => wa i j (of_decide_eq_true h)⟩ <;> intro i j h
    · apply Classical.byContradiction
      intro ne
      exact (ha j i (fun e => ne (congrArg Fin.val e))).1
        ((hs j).trans (of_decide_eq_true h).symm)
    · apply Classical.byContradiction
      intro ne
      exact (ha j i (fun e => ne (congrArg Fin.val e))).1
        ((ht j).trans (of_decide_eq_true h).symm)
  have bl : FiveModel.Blocked l r := by
    apply blocked_of_bad (a := a) (b := fun i => b (s i))
      (c := fun i => c (t i)) (d := fun i => d (w i))
    rintro ⟨i,j,k,z,h⟩
    exact bad ⟨i,s j,t k,w z,h⟩
  obtain ⟨i,h₁,h₂⟩ := FiveModel.shared_on_board l r vl vr al bl
    (fun i => decide_eq_true (hs i)) (fun i => decide_eq_true (ht i))
  exact ⟨i,s i,t i,Prod.ext (hs i) (of_decide_eq_true h₁),
    Prod.ext (ht i) (of_decide_eq_true h₂)⟩

end AharoniBerger.FiveRealize
