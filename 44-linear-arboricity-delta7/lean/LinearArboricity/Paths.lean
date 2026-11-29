import LinearArboricity.Targets

namespace LinearArboricity.Solution

/-- A graph mapped locally injectively to the integer path is a linear forest. -/
theorem pathLabel_forest {n} (G : SimpleGraph n) (r : Fin n → Nat)
    (step : ∀ u v, G.adj u v → r u + 1 = r v ∨ r v + 1 = r u)
    (uniq : ∀ v a b, G.adj v a → G.adj v b → r a = r b → a = b) : IsLinearForest G := by
  classical
  constructor
  · intro v
    let get (t : Nat) := if h : ∃ u, G.adj v u ∧ r u = t then h.choose else v
    have pick (u : Fin n) (hu : G.adj v u) : get (r u) = u := by
      have h : ∃ w, G.adj v w ∧ r w = r u := ⟨u, hu, rfl⟩
      simp only [get, dite_eq_left h]
      exact uniq v _ _ h.choose_spec.1 hu h.choose_spec.2
    refine ⟨[get (r v + 1), get (r v - 1)], by simp, fun u hu => ?_⟩
    have := pick u hu
    rcases step _ _ hu with h | h
    · simp [h, this]
    · have he : r v - 1 = r u := by omega
      simp [he, this]
  · rintro ⟨k, hk, w, inj, adj⟩
    let L := List.finRange k
    have mem (i : Fin k) : i ∈ L := by simp [L]
    let i := L.maxOn (r ∘ w) (List.ne_nil_of_mem (mem ⟨0, by omega⟩))
    have bound (j : Fin k) : r (w j) ≤ r (w i) :=
      List.le_apply_maxOn_of_mem (f := r ∘ w) (mem j)
    let prev : Fin k := ⟨if i.val = 0 then k-1 else i.val-1, by split <;> omega⟩
    let next : Fin k := ⟨(i.val+1)%k, Nat.mod_lt _ (by omega)⟩
    have hp : (prev.val+1)%k = i.val := by
      simp only [prev]
      split <;> rename_i he
      · rw [show k-1+1 = k by omega, Nat.mod_self, he]
      · rw [show i.val-1+1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    have hne : prev ≠ next := by
      intro e
      have h := congrArg Fin.val e
      simp only [prev, next] at h
      by_cases hh : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hh] at h
        split at h <;> omega
      · rw [show i.val + 1 = k by omega, Nat.mod_self] at h
        split at h <;> omega
    have ha : G.adj (w i) (w prev) := by
      have he := adj prev
      rw [show (⟨_, _⟩ : Fin k) = i from Fin.ext hp] at he
      exact G.symm _ _ he
    have hb : G.adj (w i) (w next) := adj i
    apply inj _ _ hne
    apply uniq _ _ _ ha hb
    have := step _ _ ha
    have := step _ _ hb
    have := bound prev
    have := bound next
    omega

private def ranks (c : Fin 4) (v : Fin 8) : Nat :=
  (#[#[0,1,3,5,7,6,4,2], #[2,0,1,3,5,7,6,4],
     #[4,2,0,1,3,5,7,6], #[6,4,2,0,1,3,5,7]] : Array (Array Nat))[c.val]![v.val]!

private def near (c : Fin 4) (u v : Fin 8) : Prop :=
  ranks c u + 1 = ranks c v ∨ ranks c v + 1 = ranks c u

private instance (c u v) : Decidable (near c u v) := inferInstanceAs (Decidable (_ ∨ _))

private theorem covered : ∀ u v : Fin 8, u ≠ v → ∃ c : Fin 4, near c u v := by decide
private theorem uniqueColor : ∀ c d : Fin 4, ∀ u v, near c u v → near d u v → c = d := by decide
private theorem rank_inj : ∀ c : Fin 4, ∀ a b, ranks c a = ranks c b → a = b := by decide

/-- Eight labels suffice when adjacent vertices and distinct neighbors have different labels.
This includes arbitrary finite covers of the complete graph on eight vertices. -/
theorem lac_square_eight_colorable {n} (G : SimpleGraph n) (p : Fin n → Fin 8)
    (proper : ∀ u v, G.adj u v → p u ≠ p v)
    (localInj : ∀ v a b, G.adj v a → G.adj v b → p a = p b → a = b) :
    LinearArboricityAtMost G 4 := by
  let F (c : Fin 4) : SimpleGraph n := {
    adj := fun u v => G.adj u v ∧ near c (p u) (p v)
    symm := fun _ _ h => ⟨G.symm _ _ h.1, h.2.symm⟩
    loopless := fun v h => G.loopless v h.1 }
  refine ⟨F, ?_, fun _ _ _ h => h.1, fun _ _ _ _ h h' => uniqueColor _ _ _ _ h.2 h'.2, ?_⟩
  · intro c
    apply pathLabel_forest (F c) (ranks c ∘ p) (fun _ _ h => h.2)
    exact fun _ _ _ ha hb he => localInj _ _ _ ha.1 hb.1 (rank_inj _ _ _ he)
  · intro u v h
    obtain ⟨c, hc⟩ := covered _ _ (proper _ _ h)
    exact ⟨c, h, hc⟩

end LinearArboricity.Solution
