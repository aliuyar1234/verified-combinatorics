import AharoniBerger.CoverCert
import AharoniBerger.Global

namespace AharoniBerger.CoverCert

/-- Interpret rows of possibly different widths as a cover-checker model. -/
structure Family (n w : Nat) (b : Bool) where
  width : Fin n → Nat
  lower : ∀ c, w ≤ width c
  edge : (c : Fin n) → Fin (width c) → Edge
  li : ∀ c, Function.Injective (fun i => (edge c i).1)
  ri : ∀ c, Function.Injective (fun i => (edge c i).2)
  disjoint : b = true → ∀ c d i j, c ≠ d → edge c i ≠ edge d j

def Family.model (F : Family n w b) : Model n w b where
  has c e := ∃ (hc : c < n) (i : Fin (F.width ⟨c,hc⟩)), F.edge ⟨c,hc⟩ i = e
  away c hc u v ui vi l r h := by
    let d : Fin n := ⟨c,hc⟩
    let hit (i : Fin (F.width d)) : Fin (l.length+r.length) → Prop :=
      Fin.addCases (fun j => u (F.edge d i).1 = l[j.val]) (fun j => v (F.edge d i).2 = r[j.val])
    have uniq (j) (i k : Fin (F.width d)) (hi : hit i j) (hk : hit k j) : i = k := by
      induction j using Fin.addCases with
      | left j =>
        simp only [hit,Fin.addCases_left] at hi hk
        exact F.li d (ui (hi.trans hk.symm))
      | right j =>
        simp only [hit,Fin.addCases_right] at hi hk
        exact F.ri d (vi (hi.trans hk.symm))
    obtain ⟨i,hi⟩ := Helpers.exists_avoiding (Nat.lt_of_lt_of_le h (F.lower d)) hit uniq
    refine ⟨F.edge d i,⟨hc,i,rfl⟩,?_,?_⟩
    · intro mem
      obtain ⟨j,hj,hv⟩ := List.mem_iff_getElem.mp mem
      exact hi (Fin.castAdd r.length ⟨j,hj⟩) (by simpa only [hit,Fin.addCases_left,Fin.addCases_right] using hv.symm)
    · intro mem
      obtain ⟨j,hj,hv⟩ := List.mem_iff_getElem.mp mem
      exact hi (Fin.natAdd l.length ⟨j,hj⟩) (by simpa only [hit,Fin.addCases_left,Fin.addCases_right] using hv.symm)
  left c _ _ := by
    rintro ⟨hc,i,rfl⟩ ⟨_,j,rfl⟩ h
    exact congrArg (fun k => (F.edge ⟨c,hc⟩ k).2) (F.li _ h)
  right c _ _ := by
    rintro ⟨hc,i,rfl⟩ ⟨_,j,rfl⟩ h
    exact congrArg (fun k => (F.edge ⟨c,hc⟩ k).1) (F.ri _ h)
  disjoint hb _ _ _ ne := by
    rintro ⟨_,i,rfl⟩ ⟨_,j,eq⟩
    exact F.disjoint hb _ _ _ _ (fun h => ne (congrArg Fin.val h)) eq.symm

theorem Family.picks (F : Family n w b) (win : Win F.model) :
    ∃ p : (c : Fin n) → Fin (F.width c), ∀ i j, i ≠ j →
      (F.edge i (p i)).1 ≠ (F.edge j (p j)).1 ∧
      (F.edge i (p i)).2 ≠ (F.edge j (p j)).2 := by
  obtain ⟨q,hq,hd⟩ := win
  have hits (c : Fin n) : ∃ i, F.edge c i = q c.val := (hq c c.isLt).choose_spec
  exact ⟨fun c => (hits c).choose, fun i j h => by
    simpa only [(hits i).choose_spec,(hits j).choose_spec] using
      hd i j i.isLt j.isLt (fun eq => h (Fin.ext eq))⟩

end AharoniBerger.CoverCert
