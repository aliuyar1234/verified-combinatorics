import AharoniBerger.FiveAlign
import AharoniBerger.FiveReduction

namespace AharoniBerger.FourMixed

abbrev Apart {L R : Nat} (a b : Fin L × Fin R) : Prop :=
  a.1 ≠ b.1 ∧ a.2 ≠ b.2

abbrev Matching {k L R : Nat} (a : Fin k → Fin L × Fin R) : Prop :=
  ∀ i j, i ≠ j → Apart (a i) (a j)

abbrev Separate {s t L R : Nat} (a : Fin s → Fin L × Fin R)
    (b : Fin t → Fin L × Fin R) : Prop := ∀ i j, a i ≠ b j

abbrev Aligned {s t L R : Nat} (a : Fin s → Fin L × Fin R)
    (b : Fin t → Fin L × Fin R) : Prop := ∀ i j, (a i).1 = (b j).1 → j.val = i.val

/-- Reindexed form of the simple 4,4,4,5 problem. Every left endpoint shared
with the first matching occurs at its index in that matching. -/
def Normalized : Prop := ∀ (L R : Nat)
    (f g h : Fin 4 → Fin L × Fin R) (q : Fin 5 → Fin L × Fin R),
    Matching f → Matching g → Matching h → Matching q →
    Separate f g → Separate f h → Separate f q →
    Separate g h → Separate g q → Separate h q →
    Aligned f g → Aligned f h → Aligned f q →
    ∃ i j k t, Apart (f i) (g j) ∧ Apart (f i) (h k) ∧ Apart (f i) (q t) ∧
      Apart (g j) (h k) ∧ Apart (g j) (q t) ∧ Apart (h k) (q t)

private theorem unordered (norm : Normalized) {L R : Nat}
    (f g h : Fin 4 → Fin L × Fin R) (q : Fin 5 → Fin L × Fin R)
    (hf : Matching f) (hg : Matching g) (hh : Matching h) (hq : Matching q)
    (sfg : Separate f g) (sfh : Separate f h) (sfq : Separate f q)
    (sgh : Separate g h) (sgq : Separate g q) (shq : Separate h q) :
    ∃ i j k t, Apart (f i) (g j) ∧ Apart (f i) (h k) ∧ Apart (f i) (q t) ∧
      Apart (g j) (h k) ∧ Apart (g j) (q t) ∧ Apart (h k) (q t) := by
  have align {k : Nat} (b : Fin k → Fin L × Fin R) (hb : Matching b) (hk : 4 ≤ k) :=
    FiveAlign.align (fun i => (f i).1) (fun j => (b j).1)
      (fun i j he => (hf i j he).1) (fun i j he => (hb i j he).1) hk
  obtain ⟨u, hu, au⟩ := align g hg (by decide)
  obtain ⟨v, hv, av⟩ := align h hh (by decide)
  obtain ⟨w, hw, aw⟩ := align q hq (by decide)
  obtain ⟨i, j, k, t, his⟩ := norm L R f (fun i => g (u i)) (fun i => h (v i))
    (fun i => q (w i)) hf (fun i j he => hg _ _ (hu _ _ he))
    (fun i j he => hh _ _ (hv _ _ he)) (fun i j he => hq _ _ (hw _ _ he))
    (fun i j => sfg i (u j)) (fun i j => sfh i (v j)) (fun i j => sfq i (w j))
    (fun i j => sgh (u i) (v j)) (fun i j => sgq (u i) (w j)) (fun i j => shq (v i) (w j))
    au av aw
  exact ⟨i, u j, v k, w t, his⟩

private theorem order : ∀ d : Fin 4, ∃ a b c : Fin 4,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := by decide

theorem mixed_of_normalized (norm : Normalized) : FiveReduction.SimpleMixed := by
  intro L R d E hl hr simple
  obtain ⟨a, b, c, hab, hac, had, hbc, hbd, hcd, exhaustive⟩ := order d
  have shape (r : Fin 4) (hr : r ≠ d) : 4 = FiveReduction.size d r := by
    simp [FiveReduction.size, hr]
  let ia := Fin.cast (shape a had)
  let ib := Fin.cast (shape b hbd)
  let ic := Fin.cast (shape c hcd)
  let id' := Fin.cast (show 5 = FiveReduction.size d d by simp [FiveReduction.size])
  have match_cast {k : Nat} (r : Fin 4) (e : k = FiveReduction.size d r) :
      Matching (fun i => E r (Fin.cast e i)) := by
    intro i j hn
    have hcast : Fin.cast e i ≠ Fin.cast e j := fun he => hn (Fin.ext (congrArg (Fin.val (n := FiveReduction.size d r)) he))
    exact ⟨hl _ _ _ hcast, hr _ _ _ hcast⟩
  obtain ⟨i, j, k, t, hf, hg, hh, hi, hj, hk⟩ := unordered norm
    (fun i => E a (ia i)) (fun j => E b (ib j)) (fun k => E c (ic k)) (fun t => E d (id' t))
    (match_cast _ _) (match_cast _ _) (match_cast _ _) (match_cast _ _)
    (fun i j => simple _ _ _ _ hab) (fun i j => simple _ _ _ _ hac)
    (fun i j => simple _ _ _ _ had) (fun i j => simple _ _ _ _ hbc)
    (fun i j => simple _ _ _ _ hbd) (fun i j => simple _ _ _ _ hcd)
  let p (x : Fin 4) : Fin (FiveReduction.size d x) :=
    if h : x = a then h.symm ▸ ia i
    else if h : x = b then h.symm ▸ ib j
    else if h : x = c then h.symm ▸ ic k
    else if h : x = d then h.symm ▸ id' t else 0
  have pa : p a = ia i := by simp [p]
  have pb : p b = ib j := by simp [p, Ne.symm hab]
  have pc : p c = ic k := by simp [p, Ne.symm hac, Ne.symm hbc]
  have pd : p d = id' t := by simp [p, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  refine ⟨p, ?_⟩
  intro x y hne
  rcases exhaustive x with rfl | rfl | rfl | rfl <;>
    rcases exhaustive y with rfl | rfl | rfl | rfl <;>
    simp only [pa, pb, pc, pd] <;> grind only

end AharoniBerger.FourMixed
