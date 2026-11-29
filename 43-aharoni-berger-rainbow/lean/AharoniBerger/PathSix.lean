import AharoniBerger.Global

namespace AharoniBerger.Cyclic

private theorem short_mod {a m : Nat} (h : a < 2*m) :
    a % m = if a < m then a else a-m := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

-- In odd order take the shift itself. In even order skip the middle left vertex.
private def pos {n : Nat} (d : Fin n) : Fin (n+1) :=
  ⟨if 2*d.val < n+1 then d.val else d.val + (1 - (n+1)%2), by split <;> omega⟩

private theorem pos_inj {n : Nat} : Function.Injective (@pos n) := by
  intro i j eq
  have h := congrArg Fin.val eq
  simp only [pos] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

private theorem end_inj {n : Nat} :
    Function.Injective (fun i : Fin n => ((pos i).val + i.val) % (n+1)) := by
  intro i j h
  change ((pos i).val + i.val)%(n+1) = ((pos j).val + j.val)%(n+1) at h
  rw [short_mod (by have := (pos i).isLt; omega), short_mod (by have := (pos j).isLt; omega)] at h
  simp only [pos] at h
  apply Fin.ext
  split at h <;> split at h <;> repeat first | split at h | omega

end AharoniBerger.Cyclic

namespace AharoniBerger.Solution

/-- Any `n` distinct shifts of the cyclic Latin square of order `n+1` have a full rainbow.
The hypothesis allows each color to list its edges in any order. -/
theorem cyclic_board {n : Nat} (F : MatchingFamily n (n+1) (n+1) (n+1))
    (d : Fin n → Fin (n+1)) (hd : Function.Injective d)
    (row : ∀ c x, ∃ i, F.edge c i = (x, x + d c)) : F.HasRainbowMatching := by
  classical
  obtain ⟨z, hz⟩ := Helpers.exists_outside (Nat.lt_succ_self n) d
  let t := n-z.val
  have nt c : (d c).val ≠ z.val := fun eq => hz c (Fin.ext eq.symm)
  have bound c : (d c).val + t < 2*(n+1) := by dsimp [t]; have := (d c).isLt; omega
  let normal (c : Fin n) : Fin n := ⟨((d c).val+t)%(n+1), by
    rw [Cyclic.short_mod (bound c)]
    have := nt c
    have := (d c).isLt
    dsimp [t]
    split <;> omega⟩
  have inj : Function.Injective normal := by
    intro a b h
    have hh := congrArg Fin.val h
    change ((d a).val+t)%(n+1) = ((d b).val+t)%(n+1) at hh
    rw [Cyclic.short_mod (bound a), Cyclic.short_mod (bound b)] at hh
    apply hd
    apply Fin.ext
    have := (d a).isLt
    have := (d b).isLt
    split at hh <;> split at hh <;> omega
  let x c := Cyclic.pos (normal c)
  let pick c := (row c (x c)).choose
  have edge c : F.edge c (pick c) = (x c, x c + d c) := (row c (x c)).choose_spec
  refine ⟨pick, ?_⟩
  intro a b ne
  rw [edge, edge]
  refine ⟨fun eq => ne (inj (Cyclic.pos_inj eq)), ?_⟩
  intro eq
  apply ne
  apply inj
  apply Cyclic.end_inj
  have hh := congrArg (fun v : Fin (n+1) => (v.val+t)%(n+1)) eq
  simpa only [Fin.val_add, normal, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, x] using hh

end AharoniBerger.Solution
