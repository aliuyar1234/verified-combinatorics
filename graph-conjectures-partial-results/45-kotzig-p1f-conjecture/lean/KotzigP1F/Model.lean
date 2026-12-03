import Std
import KotzigP1F.Checker

namespace KotzigP1F.Solution

theorem fin_onto {n} (f : Fin n → Fin n) (inj : ∀ {x y}, f x = f y → x = y)
    (z : Fin n) : ∃ x, f x = z := by
  classical
  apply Classical.byContradiction
  intro h
  have nodup : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp (fun ne eq => ne (inj eq)))
  have extra : (z :: (List.finRange n).map f).Nodup :=
    List.nodup_cons.mpr ⟨by simpa using h, nodup⟩
  have := extra.length_le_of_subset (l₂ := List.finRange n) (fun {x} _ => List.mem_finRange x)
  simp at this
  omega

theorem prime_mul_cancel {p : Nat} [NeZero p] (hp : IsPrime p) {d x y : Fin p}
    (hd : d ≠ 0) (eq : d*x = d*y) : x=y := by
  have prod : d*(x-y)=0 := by grind
  have dvd : p ∣ d.val*(x-y).val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val prod)
  have cop : Nat.Coprime p d.val := by
    rcases hp.2 _ (Nat.gcd_dvd_left p d.val) with h|h
    · exact h
    · have dv := Nat.gcd_dvd_right p d.val
      rw [h] at dv
      exact False.elim (hd (Fin.ext (Nat.eq_zero_of_dvd_of_lt dv d.isLt)))
  have delta : x-y=0 := Fin.ext (Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_left dvd) (x-y).isLt)
  grind

/-- Transfer a symbolic construction on labelled vertices to the frozen graph type. -/
theorem of_labelled_tours {n : Nat} {C V : Type} (hn : 0<2*n)
    (color : Fin (2*n-1) → C) (ci : ∀ {x y}, color x=color y → x=y)
    (cs : ∀ c, ∃ i, color i=c)
    (decode : Fin (2*n) → V) (encode : V → Fin (2*n))
    (de : ∀ x, decode (encode x)=x) (ed : ∀ x, encode (decode x)=x)
    (m : C → V → V) (inv : ∀ c x, m c (m c x)=x) (nf : ∀ c x, m c x≠x)
    (dis : ∀ a b x, m a x=m b x → a=b)
    (cov : ∀ x y, x≠y → ∃ a, m a x=y)
    (tour : ∀ a b, a≠b → ∃ l : Fin (2*n) → V, (∀ x, ∃ i, l i=x) ∧
      ∀ i, (if i.val%2=0 then m a (l i) else m b (l i)) =
        l ⟨(i.val+1)%(2*n), Nat.mod_lt _ hn⟩) : HasP1F n := by
  let F : OneFactorization n := {
    mate := fun c x => encode (m (color c) (decode x))
    invol := by intros; simp [de, inv, ed]
    no_fix := by
      intro c x h
      exact nf _ _ (by simpa [de] using congrArg decode h)
    disjoint := by
      intro a b x h
      exact ci (dis _ _ _ (by simpa [de] using congrArg decode h))
    cover := by
      intro x y h
      obtain ⟨a,ha⟩ := cov (decode x) (decode y) (fun e => h (by simpa [ed] using congrArg encode e))
      obtain ⟨c,hc⟩ := cs a
      exact ⟨c,by simp [hc,ha,ed]⟩ }
  refine ⟨F, ?_⟩
  intro a b hab
  obtain ⟨l, ls, step⟩ := tour _ _ (fun h => hab (ci h))
  apply hamilton_of_tour F hn a b (fun i => encode (l i))
  · intro x
    obtain ⟨i,hi⟩ := ls (decode x)
    exact ⟨i,by simp [hi,ed]⟩
  · intro i
    have h := congrArg encode (step i)
    dsimp [F]
    simp only [de]
    split <;> rename_i hi <;> simpa [hi] using h

end KotzigP1F.Solution
