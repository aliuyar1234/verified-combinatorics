import ReedTriangleFree.Ordering

namespace ReedTriangleFree.FinGraph
variable {n k : Nat} {G : FinGraph n}

def neighbors (G : FinGraph n) (v : Fin n) := (List.finRange n).filter (G.adj v)

@[simp] theorem mem_neighbors {x v : Fin n} : x ∈ G.neighbors v ↔ G.adj v x = true := by
  simp [neighbors]

private theorem fill_common {x y : Fin n} (xy : x ≠ y) (xs : List (Fin n))
    (both : ∀ v ∈ xs, G.adj v x = true ∧ G.adj v y = true ∧ G.deg v ≤ k)
    (c : Fin n → Fin k) (eq : c x = c y)
    (proper : ∀ u v, u ∉ xs → v ∉ xs → G.adj u v = true → c u ≠ c v) : G.Colorable k := by
  induction xs generalizing c with
  | nil => exact ⟨c, fun u v => proper u v (by simp) (by simp)⟩
  | cons u tail ih =>
    have ⟨ex, ey, bound⟩ := both u (by simp)
    have nx : x ≠ u := by intro e; simp [e, G.loopless] at ex
    have ny : y ≠ u := by intro e; simp [e, G.loopless] at ey
    have mx := mem_neighbors.mpr ex
    have pos := List.length_pos_of_mem mx
    change (G.neighbors u).length ≤ k at bound
    obtain ⟨a, ha⟩ := missing_palette_entry ((G.neighbors u).erase x) c (by
      rw [List.length_erase_of_mem mx]; omega)
    have safe (v) (ev : G.adj u v = true) : c v ≠ a := by
      by_cases vx : v = x
      · simpa [vx,eq] using ha y ((List.mem_erase_of_ne (Ne.symm xy)).mpr (mem_neighbors.mpr ey))
      · exact ha v ((List.mem_erase_of_ne vx).mpr (mem_neighbors.mpr ev))
    let t := fun v => if v = u then a else c v
    apply ih (fun v hv => both v (by simp [hv])) t (by simp [t,nx,ny,eq])
    intro v w nv nw evw
    by_cases vu : v = u <;> by_cases wu : w = u
    · simp [vu,wu,G.loopless] at evw
    · subst v; simpa [t,wu] using Ne.symm (safe w evw)
    · subst w; simpa [t,vu] using safe v ((G.symm _ _).trans evw)
    · simpa [t,vu,wu] using proper v w (by simp [vu,nv]) (by simp [wu,nw]) evw

/-- A nonadjacent pair cannot have too few private neighbors when all its
common neighbors have degree at most the size of the palette. -/
theorem VertexCritical.private_degree_sum (h : G.VertexCritical k) (hk : 0 < k)
    (x y : Fin n) (xy : x ≠ y) (nonedge : G.adj x y = false)
    (low : ∀ v, G.adj x v = true → G.adj y v = true → G.deg v ≤ k) :
    k ≤ ((G.neighbors x).filter (fun v => !G.adj y v)).length +
      ((G.neighbors y).filter (fun v => !G.adj x v)).length := by
  classical
  apply Nat.le_of_not_gt
  intro small
  let common := (G.neighbors x).filter (G.adj y)
  let keep := fun u => decide (u ≠ x ∧ u ≠ y ∧ u ∉ common)
  obtain ⟨c, hc⟩ := h.color_on hk keep ⟨x, by simp [keep]⟩
  obtain ⟨a, ha⟩ := missing_palette_entry (((G.neighbors x).filter (fun v => !G.adj y v)) ++
      ((G.neighbors y).filter (fun v => !G.adj x v))) c (by simpa using small)
  let t := fun u => if u = x ∨ u = y then a else c u
  have priv (u v) (m : u = x ∨ u = y) (nv : v ∉ common) (e : G.adj u v = true) :
      c v ≠ a := by
    apply ha
    rcases m with ux|uy
    · subst u
      have ey : G.adj y v = false := by simpa [common,e] using nv
      simp [e,ey]
    · subst u
      have ex : G.adj x v = false := by simpa [common,e] using nv
      simp [e,ex]
  apply h.obstruction
  apply fill_common xy common (fun v hv => by
    obtain ⟨hx,hy⟩ := List.mem_filter.mp hv
    have ex := mem_neighbors.mp hx
    exact ⟨(G.symm _ _).trans ex,(G.symm _ _).trans hy,low v ex hy⟩) t (by simp [t])
  intro u v nu nv e
  by_cases um : u = x ∨ u = y <;> by_cases vm : v = x ∨ v = y
  · rcases um with lu|lu <;> rcases vm with lv|lv <;> rw [lu,lv] at e <;>
      simp_all [G.loopless,G.symm y x]
  · simpa [t,um,vm] using Ne.symm (priv u v um nv e)
  · simpa [t,um,vm] using priv v u vm nu ((G.symm _ _).trans e)
  · have ku : keep u = true := by simp_all [keep]
    have kv : keep v = true := by simp_all [keep]
    simpa [t,um,vm] using hc u v (by simp [restrict,ku,kv,e])

end ReedTriangleFree.FinGraph
