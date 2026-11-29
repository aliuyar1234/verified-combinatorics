import Std

namespace AharoniBerger.FiveAlign

private def exchange (a b x : Fin m) := if x=a then b else if x=b then a else x

private theorem invol (a b x : Fin m) : exchange a b (exchange a b x) = x := by
  grind [exchange]

private theorem inject (a b : Fin m) (x y : Fin m) (h : x ≠ y) :
    exchange a b x ≠ exchange a b y :=
  fun e => h (by simpa only [invol] using congrArg (exchange a b) e)

/-- Reindex the second list so that any element shared with the first occurs
at the same index in both lists. Unshared elements may occur at any index. -/
theorem align {α : Type u} {k m : Nat} (A : Fin k → α) (B : Fin m → α)
    (ha : ∀ a b, a ≠ b → A a ≠ A b) (hb : ∀ a b, a ≠ b → B a ≠ B b) (hm : k ≤ m) :
    ∃ p : Fin m → Fin m, (∀ x y, x ≠ y → p x ≠ p y) ∧
      ∀ i j, A i = B (p j) → j.val = i.val := by
  classical
  have build (t : Nat) (ht : t ≤ k) :
      ∃ p : Fin m → Fin m, (∀ x y, x ≠ y → p x ≠ p y) ∧
        ∀ i j, i.val < t → A i = B (p j) → j.val = i.val := by
    induction t with
    | zero =>
      exact ⟨id, fun _ _ hn => hn, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ t ih =>
      obtain ⟨p, hp, hs⟩ := ih (by omega)
      let a : Fin k := ⟨t, by omega⟩
      let b : Fin m := ⟨t, by omega⟩
      by_cases h : ∃ z, A a = B (p z)
      · obtain ⟨z, hz⟩ := h
        refine ⟨fun j => p (exchange b z j), fun x y hn => hp _ _ (inject b z x y hn), ?_⟩
        intro i j hlt he
        by_cases hi : i = a
        · subst i
          have h1 : exchange b z j = z := Classical.byContradiction fun hne =>
            hb _ _ (hp _ _ hne) (he.symm.trans hz)
          have h2 := congrArg (exchange b z) h1
          simp only [invol] at h2
          have hz' : exchange b z z = b := by grind [exchange]
          exact congrArg Fin.val (h2.trans hz')
        · have old := hs i (exchange b z j) (by
            have : i.val ≠ t := fun eq => hi (Fin.ext eq)
            omega) he
          have nb : exchange b z j ≠ b := fun eq => hi (Fin.ext (old.symm.trans (congrArg Fin.val eq)))
          have nz : exchange b z j ≠ z := fun eq => ha i a hi (he.trans ((congrArg (fun s => B (p s)) eq).trans hz.symm))
          have fixed : exchange b z j = j := by grind [exchange]
          simpa only [fixed] using old
      · refine ⟨p, hp, ?_⟩
        intro i j hlt he
        by_cases hi : i = a
        · subst i
          exact False.elim (h ⟨j, he⟩)
        · exact hs i j (by have : i.val ≠ t := fun eq => hi (Fin.ext eq); omega) he
  obtain ⟨p, hp, hs⟩ := build k (Nat.le_refl _)
  exact ⟨p,hp,fun i j => hs i j i.isLt⟩

end AharoniBerger.FiveAlign
