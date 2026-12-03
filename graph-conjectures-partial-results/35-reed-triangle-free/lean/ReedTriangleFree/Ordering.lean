import ReedTriangleFree.Critical

namespace ReedTriangleFree.FinGraph
variable {n : Nat} {G : FinGraph n}

/-- A connected vertex list built from its root by adjoining one neighbor at a time. -/
inductive Growth (G : FinGraph n) (root : Fin n) : List (Fin n) → Prop
  | start : Growth G root [root]
  | add {xs u v} : Growth G root xs → u ∉ xs → v ∈ xs → G.adj u v = true →
      Growth G root (u :: xs)

theorem Growth.nodup {r xs} (g : Growth G r xs) : xs.Nodup := by
  induction g with
  | start => simp
  | add _ fresh _ _ ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

theorem Growth.root_mem {r xs} (g : Growth G r xs) : r ∈ xs := by
  induction g with
  | start => simp
  | add _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Any set closed along the edges of a grown list contains all or none of it. -/
theorem Growth.propagate {r xs} (g : Growth G r xs) (P : Fin n → Prop)
    (move : ∀ u ∈ xs, ∀ v ∈ xs, G.adj u v = true → P u → P v)
    (seed : ∃ u ∈ xs, P u) : ∀ v ∈ xs, P v := by
  induction g with
  | start => simpa using seed
  | @add xs u w _ _ hw ew ih =>
    have step := ih (fun a ha b hb => move a (by simp [ha]) b (by simp [hb]))
    have rest : ∃ v ∈ xs, P v := by
      obtain ⟨v, hv, pv⟩ := seed
      rcases List.mem_cons.mp hv with eq | hr
      · subst v
        exact ⟨w, hw, move u (by simp) w (by simp [hw]) ew pv⟩
      · exact ⟨v, hr, pv⟩
    have pw := step rest w hw
    intro v hv
    rcases List.mem_cons.mp hv with eq | hr
    · subst v
      exact move w (by simp [hw]) u (by simp) ((G.symm w u).trans ew) pw
    · exact step rest v hr

theorem missing_palette_entry {k : Nat} (xs : List (Fin n)) (c : Fin n → Fin k) (small : xs.length < k) :
    ∃ a : Fin k, ∀ u ∈ xs, c u ≠ a := by
  classical
  apply Classical.byContradiction
  intro hn
  have all : List.finRange k ⊆ xs.map c := by
    intro a _
    exact Classical.byContradiction fun h => hn ⟨a, fun u hu eq => h (List.mem_map.mpr ⟨u, hu, eq⟩)⟩
  have := (List.nodup_finRange k).length_le_of_subset all
  simp at this
  omega

/-- Given two equal-colored vertices outside a grown list, fill the list in reverse order.
The root sees both equal colors and every earlier vertex has an uncolored neighbor. -/
theorem color_growth {k : Nat} (hd : G.MaxDegAtMost k) {x y z : Fin n} (xy : x ≠ y)
    (xz : G.adj z x = true) (yz : G.adj z y = true) {xs : List (Fin n)}
    (g : Growth G z xs) (ox : x ∉ xs) (oy : y ∉ xs) (c : Fin n → Fin k) (eq : c x = c y)
    (proper : ∀ u v, u ∉ xs → v ∉ xs → G.adj u v = true → c u ≠ c v) : G.Colorable k := by
  induction g generalizing c with
  | start =>
    let nbr := (List.finRange n).filter (G.adj z)
    have mx : x ∈ nbr := by simp [nbr, xz]
    have my : y ∈ nbr := by simp [nbr, yz]
    have small : (nbr.erase x).length < k := by
      rw [List.length_erase_of_mem mx]
      have bound : nbr.length ≤ k := hd z
      have pos := List.length_pos_of_mem mx
      omega
    obtain ⟨a, ha⟩ := missing_palette_entry (nbr.erase x) c small
    apply missing_color_extends c (fun u v hu hv => proper u v (by simpa using hu) (by simpa using hv)) a
    intro w ew
    by_cases wx : w = x
    · simpa [wx, eq] using ha y (List.mem_erase_of_ne (Ne.symm xy) |>.mpr my)
    · exact ha w ((List.mem_erase_of_ne wx).mpr (by simp [nbr, ew]))
  | @add tail u w _ fresh hw e ih =>
    let used := ((List.finRange n).filter (G.adj u)).filter fun a => decide (a ∉ tail)
    have small : used.length < k := by
      apply Nat.lt_of_lt_of_le _ (hd u)
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨w, by simp [e], by simp [hw]⟩
    obtain ⟨a, ha⟩ := missing_palette_entry used c small
    let t := fun p => if p = u then a else c p
    have nx : x ≠ u := fun h => ox (by simp [h])
    have ny : y ≠ u := fun h => oy (by simp [h])
    apply ih (fun h => ox (List.mem_cons_of_mem _ h)) (fun h => oy (List.mem_cons_of_mem _ h)) t
      (by simp [t, nx, ny, eq])
    intro p q np nq edge
    by_cases pu : p = u <;> by_cases qu : q = u
    · simp [pu, qu, G.loopless] at edge
    · subst p
      simpa [t, qu] using Ne.symm (ha q (by simp [used, edge, nq]))
    · subst q
      simpa [t, pu] using ha p (by simp [used, np, (G.symm u p).trans edge])
    · simpa [t, pu, qu] using proper p q (by simp [pu, np]) (by simp [qu, nq]) edge

end ReedTriangleFree.FinGraph
