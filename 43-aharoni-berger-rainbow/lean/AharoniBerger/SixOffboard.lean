import AharoniBerger.Four
import AharoniBerger.SixBoard

namespace AharoniBerger.SixOffboard
open Solution

private def swap (d a : Fin 5) : Fin 5 := if a = 0 then d else if a = d then 0 else a

private theorem twice (d a : Fin 5) : swap d (swap d a) = a := by grind [swap]

private theorem inj (d : Fin 5) : Function.Injective (swap d) := fun {a b} h =>
  (twice d a).symm.trans ((congrArg (swap d) h).trans (twice d b))

/-- Every specified edge of five size-seven rows lies in a five-edge rainbow.
Reserving it leaves at least five available slots in each of the other four. -/
theorem pinned (G : MatchingFamily 5 7 L R) (d : Fin 5) (j : Fin 7) :
    ∃ p, G.IsRainbowMatching p ∧ p d = j := by
  let H : MatchingFamily 5 7 L R := {
    edge c := G.edge (swap d c)
    left_inj c := G.left_inj _
    right_inj c := G.right_inj _ }
  have av (c : Fin 4) := safeSlots_two H c.succ (H.edge 0 j) (k := 5) (by decide)
  let s c := (av c).choose
  let K : MatchingFamily 4 5 L R := {
    edge c i := H.edge c.succ (s c i)
    left_inj c a b ne := H.left_inj _ _ _ ((av c).choose_spec.1 a b ne)
    right_inj c a b ne := H.right_inj _ _ _ ((av c).choose_spec.1 a b ne) }
  obtain ⟨r,hr⟩ := ab_n4 _ _ K
  let t : Fin 5 → Fin 7 := Fin.cases j (fun c => s c (r c))
  have ht : H.IsRainbowMatching t := by
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · exact fun ne => False.elim (ne rfl)
    · exact fun _ => (av _).choose_spec.2 _
    · exact fun _ => ⟨((av _).choose_spec.2 _).1.symm,((av _).choose_spec.2 _).2.symm⟩
    · exact fun ne => hr _ _ (fun eq => ne (congrArg Fin.succ eq))
  refine ⟨fun a => t (swap d a),?_,?_⟩
  · intro a b ne
    simpa only [H,twice] using ht (swap d a) (swap d b) (fun eq => ne (inj d eq))
  · by_cases eq : d = 0 <;> simp [swap,t,eq]

def OnShore (F : MatchingFamily 6 7 L R) (e : Fin L × Fin R) :=
  (∃ j, e.1 = (F.edge 0 j).1) ∧ (∃ j, e.2 = (F.edge 0 j).2)

/-- Only anchored families in which a selected endpoint lies outside the
seven edges of the missing color remain after the common-board theorem. -/
def Anchored : Prop := ∀ L R (F : MatchingFamily 6 7 L R) (p : Fin 5 → Fin 7),
  (∀ a b, a ≠ b → (F.edge a.succ (p a)).1 ≠ (F.edge b.succ (p b)).1 ∧
                    (F.edge a.succ (p a)).2 ≠ (F.edge b.succ (p b)).2) →
  (∃ d, ¬ OnShore F (F.edge d.succ (p d))) → F.HasRainbowMatching

end AharoniBerger.SixOffboard

namespace AharoniBerger.Solution

theorem n6_iff_offboard : Target_AB_n6 ↔ SixOffboard.Anchored := by
  refine ⟨fun h L R F _ _ _ => h L R F, ?_⟩
  intro h L R F
  by_cases allOn : ∀ c i, SixOffboard.OnShore F (F.edge c i)
  · let l c i := ((allOn c i).1).choose
    let r c i := ((allOn c i).2).choose
    have hl c i : (F.edge c i).1 = (F.edge 0 (l c i)).1 := ((allOn c i).1).choose_spec
    have hr c i : (F.edge c i).2 = (F.edge 0 (r c i)).2 := ((allOn c i).2).choose_spec
    let G : MatchingFamily 6 7 7 7 := {
      edge c i := (l c i,r c i)
      left_inj c i j ne eq := F.left_inj c i j ne ((hl c i).trans
        ((congrArg (fun k => (F.edge 0 k).1) eq).trans (hl c j).symm))
      right_inj c i j ne eq := F.right_inj c i j ne ((hr c i).trans
        ((congrArg (fun k => (F.edge 0 k).2) eq).trans (hr c j).symm)) }
    obtain ⟨p,hp⟩ := rainbow_six_on_square G
    refine ⟨p,fun a b ne => ?_⟩
    obtain ⟨ha,hb⟩ := hp a b ne
    exact ⟨fun eq => F.left_inj 0 _ _ ha ((hl a _).symm.trans (eq.trans (hl b _))),
           fun eq => F.right_inj 0 _ _ hb ((hr a _).symm.trans (eq.trans (hr b _)))⟩
  · simp only [Classical.not_forall] at allOn
    obtain ⟨c,j,miss⟩ := allOn
    cases c using Fin.cases with
    | zero => exact False.elim (miss ⟨⟨j,rfl⟩,⟨j,rfl⟩⟩)
    | succ d =>
      let G : MatchingFamily 5 7 L R := {
        edge c := F.edge c.succ
        left_inj c := F.left_inj _
        right_inj c := F.right_inj _ }
      obtain ⟨p,hp,hd⟩ := SixOffboard.pinned G d j
      exact h L R F p hp ⟨d,hd ▸ miss⟩

end AharoniBerger.Solution
