import AharoniBerger.Targets
import Std

namespace AharoniBerger.Helpers

theorem fin_le_of_injective {n k : Nat} (f : Fin n → Fin k)
    (hf : Function.Injective f) : n ≤ k := by
  have hn : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr <| (List.nodup_finRange n).imp (fun h he => h (hf he))
  have hs : (List.finRange n).map f ⊆ List.finRange k := fun _ _ => List.mem_finRange _
  simpa using hn.length_le_of_subset hs

theorem exists_outside {n k : Nat} (h : k < n) (f : Fin k → Fin n) :
    ∃ x : Fin n, ∀ j, x ≠ f j := by
  classical
  apply Classical.byContradiction
  intro fail
  have cover (x : Fin n) : ∃ j, x = f j := by
    apply Classical.byContradiction
    exact fun no => fail ⟨x, fun j eq => no ⟨j, eq⟩⟩
  have inj : Function.Injective (fun x => (cover x).choose) := by
    intro a b eq
    exact (cover a).choose_spec.trans ((congrArg f eq).trans (cover b).choose_spec.symm)
  have := fin_le_of_injective _ inj
  omega


theorem exists_avoiding {m k : Nat} (hk : k < m) (conflict : Fin m → Fin k → Prop)
    (unique : ∀ i a b, conflict a i → conflict b i → a = b) :
    ∃ a, ∀ i, ¬ conflict a i := by
  classical
  apply Classical.byContradiction
  intro fail
  have hit (a : Fin m) : ∃ i, conflict a i := by
    apply Classical.byContradiction
    exact fun no => fail ⟨a, fun i hi => no ⟨i, hi⟩⟩
  have inj : Function.Injective (fun a => (hit a).choose) := by
    intro a b eq
    change (hit a).choose = (hit b).choose at eq
    exact unique _ a b (eq ▸ (hit a).choose_spec) (hit b).choose_spec
  have := fin_le_of_injective _ inj
  omega

theorem exists_off_list {m : Nat} (xs : List (Fin m)) (h : xs.length < m) :
    ∃ c, c ∉ xs := by
  classical
  apply Classical.byContradiction
  intro fail
  have hs : List.finRange m ⊆ xs := fun i _ =>
    Classical.byContradiction fun hn => fail ⟨i, hn⟩
  have := (List.nodup_finRange m).length_le_of_subset hs
  simp at this
  omega

end AharoniBerger.Helpers
