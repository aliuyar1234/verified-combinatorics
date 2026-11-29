import AharoniBerger.FiveObstBoards
import AharoniBerger.FiveParallel

namespace AharoniBerger.FiveObstBoards

open FourMixed (Matching Apart)
open FiveParallel (FourRainbow)
open Left (shapeRow)

private theorem pullSlots (s : List Nat) (c : Fin 4) (lab : Fin L → Nat)
    (a : Fin k → Fin L × Fin R)
    (h : ((List.finRange k).map (fun i => lab (a i).1)).Perm (shapeRow s c)) :
    ∃ u : Fin k → Fin k, Function.Injective u ∧ ∀ i, loc s c i = lab (a (u i)).1 := by
  classical
  have sz : (shapeRow s c).length = k := by simpa using h.length_eq.symm
  have src (i : Fin k) : ∃ j, lab (a j).1 = loc s c i := by
    have mem : loc s c i ∈ shapeRow s c := by
      unfold loc
      rw [getElem!_pos _ _ (by simp [sz])]
      exact List.getElem_mem _
    simpa using h.mem_iff.mpr mem
  let u i := (src i).choose
  have eu i : loc s c i = lab (a (u i)).1 := (src i).choose_spec.symm
  refine ⟨u,?_,eu⟩
  intro i j he
  have nd : (shapeRow s c).Nodup := List.nodup_range.filter _
  apply Fin.ext
  apply (List.Nodup.getElem!_inj (i := i.val) (j := j.val)
    (by simp [sz]) (by simp [sz]) nd).mp
  exact (eu i).trans ((congrArg (fun v => lab (a v).1) he).trans (eu j).symm)

private theorem identityPull (t : List Nat) (good : Good t) (lab : Fin L → Nat)
    (a b c : Fin 4 → Fin L × Fin R) (d : Fin 5 → Fin L × Fin R)
    (ha : Matching a) (hb : Matching b) (hc : Matching c) (hd : Matching d)
    (pa : ((List.finRange 4).map (fun i => lab (a i).1)).Perm (shapeRow t (0:Fin 4)))
    (pb : ((List.finRange 4).map (fun i => lab (b i).1)).Perm (shapeRow t (1:Fin 4)))
    (pc : ((List.finRange 4).map (fun i => lab (c i).1)).Perm (shapeRow t (2:Fin 4)))
    (pd : ((List.finRange 5).map (fun i => lab (d i).1)).Perm (shapeRow t (3:Fin 4))) :
    FourRainbow a b c d := by
  obtain ⟨u,hu,eu⟩ := pullSlots t 0 lab a pa
  obtain ⟨v,hv,ev⟩ := pullSlots t 1 lab b pb
  obtain ⟨w,hw,ew⟩ := pullSlots t 2 lab c pc
  obtain ⟨z,hz,ez⟩ := pullSlots t 3 lab d pd
  have inj {k : Nat} (f : Fin k → Fin L × Fin R) (s : Fin k → Fin k)
      (hm : Matching f) (hs : Function.Injective s) : Function.Injective (fun i => (f (s i)).2) := by
    intro a b he
    apply Classical.byContradiction
    intro hn
    exact (hm _ _ (fun h => hn (hs h))).2 he
  obtain ⟨i,j,k,o,ab,ac,ad,bc,bd,cd⟩ := good R _ _ _ _
    (inj a u ha hu) (inj b v hb hv) (inj c w hc hw) (inj d z hd hz)
  have take {x y : Fin L × Fin R} {l r : Nat} (xl : l = lab x.1) (yr : r = lab y.1)
      (h : Free l r x.2 y.2) : Apart x y :=
    ⟨fun he => h.1 (xl.trans ((congrArg lab he).trans yr.symm)),h.2⟩
  exact ⟨u i,v j,w k,z o,take (eu _) (ev _) ab,take (eu _) (ew _) ac,
    take (eu _) (ez _) ad,take (ev _) (ew _) bc,take (ev _) (ez _) bd,take (ew _) (ez _) cd⟩

private theorem swapFirst {a b c : Fin 4 → Fin L × Fin R} {d : Fin 5 → Fin L × Fin R}
    (h : FourRainbow b a c d) : FourRainbow a b c d := by
  obtain ⟨j,i,k,t,ba,bc,bd,ac,ad,cd⟩ := h
  exact ⟨i,j,k,t,⟨ba.1.symm,ba.2.symm⟩,ac,ad,bc,bd,cd⟩

private theorem swapLast {a b c : Fin 4 → Fin L × Fin R} {d : Fin 5 → Fin L × Fin R}
    (h : FourRainbow a c b d) : FourRainbow a b c d := by
  obtain ⟨i,k,j,t,ac,ab,ad,cb,cd,bd⟩ := h
  exact ⟨i,j,k,t,ab,ac,ad,⟨cb.1.symm,cb.2.symm⟩,bd,cd⟩

private theorem permutations : ∀ a b c : Fin 4, a ≠ 3 → b ≠ 3 → c ≠ 3 →
    a ≠ b → b ≠ c → a ≠ c →
    (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2) ∨
    (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) := by
  intro a b c
  have digits (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases digits a with h|h|h|h <;> subst a <;>
    rcases digits b with h|h|h|h <;> subst b <;>
      rcases digits c with h|h|h|h <;> subst c <;> decide

/-- A terminal rainbow pulls back along a row-wise bijective vertex labeling.
Only injectivity within rows is needed for the right endpoints. -/
theorem transport (t : List Nat) (good : Good t) (p : Fin 4 → Fin 4)
    (hp : Function.Injective p) (p3 : p 3 = 3) (lab : Fin L → Nat)
    (a b c : Fin 4 → Fin L × Fin R) (d : Fin 5 → Fin L × Fin R)
    (ha : Matching a) (hb : Matching b) (hc : Matching c) (hd : Matching d)
    (pa : ((List.finRange 4).map (fun i => lab (a i).1)).Perm (shapeRow t (p 0)))
    (pb : ((List.finRange 4).map (fun i => lab (b i).1)).Perm (shapeRow t (p 1)))
    (pc : ((List.finRange 4).map (fun i => lab (c i).1)).Perm (shapeRow t (p 2)))
    (pd : ((List.finRange 5).map (fun i => lab (d i).1)).Perm (shapeRow t (p 3))) :
    FourRainbow a b c d := by
  have away (i : Fin 4) (hi : i ≠ 3) : p i ≠ 3 := fun e => hi (hp (e.trans p3.symm))
  have sep {i j : Fin 4} (hn : i ≠ j) : p i ≠ p j := fun e => hn (hp e)
  rw [p3] at pd
  obtain H|H|H|H|H|H := permutations (p 0) (p 1) (p 2)
    (away _ (by decide)) (away _ (by decide)) (away _ (by decide))
    (sep (by decide)) (sep (by decide)) (sep (by decide))
  all_goals rw [H.1] at pa; rw [H.2.1] at pb; rw [H.2.2] at pc
  · exact identityPull _ good lab a b c d ha hb hc hd pa pb pc pd
  · exact swapLast (identityPull _ good lab a c b d ha hc hb hd pa pc pb pd)
  · exact swapFirst (identityPull _ good lab b a c d hb ha hc hd pb pa pc pd)
  · exact swapLast (swapFirst (identityPull _ good lab c a b d hc ha hb hd pc pa pb pd))
  · exact swapFirst (swapLast (identityPull _ good lab b c a d hb hc ha hd pb pc pa pd))
  · exact swapFirst (swapLast (swapFirst (identityPull _ good lab c b a d hc hb ha hd pc pb pa pd)))

end AharoniBerger.FiveObstBoards
