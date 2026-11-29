import TreePacking.Certificates.Orders
import TreePacking.HalfPacking

namespace TreePacking.PrefixPacking
open HalfPacking Catalog Catalog.Data

private def first {n} (hn : 14 ≤ n) (T : Family n) : Family 14 := fun i => T ⟨i.val,by omega⟩

private theorem base {n k mask} {T : Family n} {hn : 14≤n}
    (bound : k≤14) (L : Layout (first hn T) (sizes k) k mask)
    (mem : ∀ i : Fin 14, Active k i → i.val+1 ∈ sizes k)
    (sum : ∀ u v : Fin k, bitEdge mask u v = true → k-1 ≤ u.val+v.val) :
    Nonempty (Packed T k) := by
  let idx (i : Fin n) (h : Active k i) : Fin 14 := ⟨i.val,by have := h.1; omega⟩
  have good (i : Fin n) (h : Active k i) := mem (idx i h) h
  let f (i : Fin n) (h : Active k i) (u : Fin (i.val+1)) : Fin k :=
    ⟨L.f (idx i h) u,L.bound _ (good i h) u⟩
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i h u v e; exact L.inj _ (good i h) _ _ (congrArg Fin.val e)
  · intro i h u v e; exact sum (f i h u) (f i h v) (L.edge _ (good i h) _ _ e)
  · intro i hi j hj u v x y ne e d eq eq'
    exact L.sep _ _ (good i hi) (good j hj) (fun h => ne (Fin.ext (congrArg (Fin.val (n:=14)) h)))
      _ _ _ _ e d (congrArg Fin.val eq) (congrArg Fin.val eq')

/-- The first fourteen trees may have arbitrary shapes; larger trees need
    one threshold-graph step each. -/
theorem afterFourteen {n} (hn : 14≤n) (T : Family n)
    (ht : ∀ i : Fin n, i.val+1 ≤ 14 → (T i).IsTree)
    (steps : ∀ i : Fin n, 14 < i.val+1 → Nonempty (Step (T i))) : PacksIntoKn T := by
  obtain ⟨I⟩ := input (T:=first hn T) (by decide) (fun i => ht _ (by have := i.isLt; dsimp [first]; omega))
  obtain ⟨odd⟩ := level13 I ⟨0,by decide⟩ (Or.inl rfl)
  obtain ⟨even⟩ := level14 I ⟨0,by decide⟩ (Or.inl rfl)
  have grow (k : Nat) (lo : 13 ≤ k) (hi : k ≤ n) : Nonempty (Packed T k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases k13 : k=13
      · subst k; exact base (by decide) odd (by unfold Active; decide) (by decide)
      by_cases k14 : k=14
      · subst k; exact base (by decide) even (by unfold Active; decide) (by decide)
      obtain ⟨prev⟩ := ih (k-2) (by omega) (by omega) (by omega)
      exact extend (by omega) hi (fun i h => steps i (by omega)) prev
  obtain ⟨a⟩ := grow n (by omega) (by omega)
  obtain ⟨b⟩ := grow (n-1) (by omega) (by omega)
  exact merge a b

end TreePacking.PrefixPacking
