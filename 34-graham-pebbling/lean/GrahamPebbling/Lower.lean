import GrahamPebbling.Obstruction

namespace GrahamPebbling

def emptyRoot {n : Nat} (r : Fin n) : Fin n → Nat := fun x => if x=r then 0 else 1

theorem emptyRootFails {n} (G : FinGraph n) (r : Fin n) : ¬ G.RootSolvable (emptyRoot r) r := by
  rintro ⟨D,path,success⟩
  cases path with
  | refl => simp [emptyRoot] at success
  | step h _ =>
    obtain ⟨u,_,_,bad,_⟩ := h
    by_cases eq : u=r <;> simp [emptyRoot,eq] at bad

theorem squareLowerAtEveryRoot (r : Fin 64) : ∃ C : Fin 64 → Nat, totalPebbles C = 63 ∧
    ¬ (lemke.cartesianProd lemke).RootSolvable C r := by
  have size : ∀ v : Fin 64, totalPebbles (emptyRoot v) = 63 := by
    set_option maxRecDepth 4096 in decide
  exact ⟨emptyRoot r, size r, emptyRootFails _ _⟩

end GrahamPebbling
