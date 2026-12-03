import ReedTriangleFree.Restriction

namespace ReedTriangleFree
namespace FinGraph

variable {n : Nat} (G : FinGraph n)

/-- Pull back the edges to the positions of a vertex list. -/
def onList (xs : List (Fin n)) : FinGraph xs.length where
  adj i j := G.adj xs[i.val] xs[j.val]
  loopless i := G.loopless _
  symm i j := G.symm _ _

theorem deg_onList (xs : List (Fin n)) (i : Fin xs.length) :
    (G.onList xs).deg i = xs.countP (G.adj xs[i.val]) := by
  have mapLabels : (List.finRange xs.length).map (fun j => xs[j.val]) = xs := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  unfold deg
  rw [← List.countP_eq_length_filter]
  simpa only [List.countP_map, Function.comp_def, onList] using congrArg (List.countP (G.adj xs[i.val])) mapLabels

/-- The order and then the total degree of a counterexample are minimized. -/
structure MinimalCounterexample (d k : Nat) : Prop where
  triangleFree : G.TriangleFree
  degreeBound : G.MaxDegAtMost d
  obstruction : ¬ G.Colorable k
  smaller : ∀ m (H : FinGraph m), m < n → H.TriangleFree → H.MaxDegAtMost d → H.Colorable k
  sparser : ∀ H : FinGraph n, ((List.finRange n).map H.deg).sum <
    ((List.finRange n).map G.deg).sum → H.TriangleFree → H.MaxDegAtMost d → H.Colorable k

variable {G} {d k : Nat}

theorem minimal_counterexample (h : ¬ Target_Reed_TriangleFree d k) :
    ∃ (n : Nat) (G : FinGraph n), G.MinimalCounterexample d k := by
  classical
  let Bad (m : Nat) (H : FinGraph m) := H.TriangleFree ∧ H.MaxDegAtMost d ∧ ¬ H.Colorable k
  have existsBad : ∃ m H, Bad m H := by
    apply Classical.byContradiction
    intro hn
    apply h
    intro m H ht hd
    exact Classical.byContradiction fun hc => hn ⟨m, H, ht, hd, hc⟩
  obtain ⟨m, H, bad⟩ := existsBad
  let orders := {m : Nat // ∃ H, Bad m H}
  obtain ⟨order, least⟩ := minimize (fun i : orders => i.val) ⟨m, H, bad⟩
  obtain ⟨F, hF⟩ := order.property
  let graphs := {H : FinGraph order.val // Bad order.val H}
  obtain ⟨core, fewest⟩ := minimize (fun i : graphs => ((List.finRange order.val).map i.val.deg).sum)
    ⟨F, hF⟩
  refine ⟨_, core.val, core.property.1, core.property.2.1, core.property.2.2, ?_, ?_⟩
  · intro m H hm ht hd
    exact Classical.byContradiction fun hc =>
      Nat.not_le_of_lt hm (least ⟨m, H, ht, hd, hc⟩)
  · intro H he ht hd
    exact Classical.byContradiction fun hc =>
      Nat.not_le_of_lt he (fewest ⟨H, ht, hd, hc⟩)

theorem colorOn_of_onList (hk : 0 < k) (s : Fin n → Bool)
    (h : (G.onList ((List.finRange n).filter s)).Colorable k) : (G.restrict s).Colorable k := by
  let xs := (List.finRange n).filter s
  change (G.onList xs).Colorable k at h
  obtain ⟨c, hc⟩ := h
  let idx (v : Fin n) (hv : s v = true) : Fin xs.length :=
    ⟨xs.idxOf v, List.idxOf_lt_length_of_mem (by simp [xs, hv])⟩
  refine ⟨fun v => if hv : s v then c (idx v hv) else ⟨0, hk⟩, ?_⟩
  intro u v e
  simp only [restrict, Bool.and_eq_true] at e
  simp only [e.1.2, e.2, ↓reduceDIte]
  apply hc
  simpa only [onList, idx, List.getElem_idxOf] using e.1.1

/-- Any proper vertex selection has a coloring (unused labels may take any color). -/
theorem MinimalCounterexample.color_on (h : G.MinimalCounterexample d k) (hk : 0 < k)
    (s : Fin n → Bool) (omitted : ∃ v, s v = false) : (G.restrict s).Colorable k := by
  let xs := (List.finRange n).filter s
  have short : xs.length < n := by
    obtain ⟨v, hv⟩ := omitted
    simpa [xs] using (List.length_filter_lt_length_iff_exists (p := s)).mpr ⟨v, List.mem_finRange v, by simp [hv]⟩
  apply colorOn_of_onList hk
  exact h.smaller _ (G.onList xs) short
    (fun _ _ _ => h.triangleFree _ _ _) (fun i => by
      rw [G.deg_onList, List.countP_filter]
      apply Nat.le_trans _ (h.degreeBound xs[i.val])
      simp only [deg, ← List.countP_eq_length_filter (p := G.adj xs[i.val])]
      apply List.countP_mono_left
      simp +contextual)

/-- Deleting any nonempty set of vertices from a vertex-critical obstruction permits a coloring. -/
structure VertexCritical (G : FinGraph n) (k : Nat) : Prop where
  obstruction : ¬ G.Colorable k
  color_on : 0 < k → ∀ s, (∃ v, s v = false) → (G.restrict s).Colorable k

theorem MinimalCounterexample.vertexCritical (h : G.MinimalCounterexample d k) :
    G.VertexCritical k := ⟨h.obstruction, h.color_on⟩

/-- Every color occurs around the deleted vertex, in every coloring of its deletion. -/
theorem missing_color_extends {v : Fin n} (c : Fin n → Fin k)
    (hc : ∀ u w, u ≠ v → w ≠ v → G.adj u w = true → c u ≠ c w)
    (a : Fin k) (ha : ∀ w, G.adj v w = true → c w ≠ a) : G.Colorable k := by
  refine ⟨fun u => if u = v then a else c u, ?_⟩
  intro u w e
  by_cases hu : u = v <;> by_cases hw : w = v
  · simp [hu, hw, G.loopless] at e
  · exact (by simpa [hu, hw] using Ne.symm (ha w (hu ▸ e)))
  · exact (by simpa [hu, hw] using ha u (by simpa [hw, G.symm u v] using e))
  · simpa [hu, hw] using hc u w hu hw e

theorem VertexCritical.min_degree (h : G.VertexCritical k) (hk : 0 < k)
    (v : Fin n) : k ≤ G.deg v := by
  let s := fun u => decide (u ≠ v)
  obtain ⟨c, hc⟩ := h.color_on hk s ⟨v, by simp [s]⟩
  let colors := ((List.finRange n).filter (G.adj v)).map c
  have cover : List.finRange k ⊆ colors := by
    intro a _
    apply Classical.byContradiction
    intro absent
    apply h.obstruction
    apply missing_color_extends (v := v) c (fun u w hu hw e => hc u w (by simp [restrict, s, hu, hw, e])) a
    intro w e eq
    exact absent (List.mem_map.mpr ⟨w, by simp [e], eq⟩)
  simpa [colors, deg] using (List.nodup_finRange k).length_le_of_subset cover

/-- Exchange two palette entries, leaving every other entry fixed. -/
def swapColors {k : Nat} (a b x : Fin k) : Fin k :=
  if x = a then b else if x = b then a else x

theorem swapColors_twice (a b x : Fin k) : swapColors a b (swapColors a b x) = x := by
  by_cases h : x = a <;> by_cases j : x = b <;> simp_all [swapColors]

theorem swapColors_injective (a b : Fin k) {x y : Fin k}
    (h : swapColors a b x = swapColors a b y) : x = y := by
  simpa only [swapColors_twice] using congrArg (swapColors a b) h

/-- Proper induced sides covering every edge of a minimal counterexample cannot
intersect in at most one vertex. The two sides may be disjoint. -/
theorem VertexCritical.no_small_separator (h : G.VertexCritical k)
    (hk : 0 < k) (a b : Fin n → Bool) (ha : ∃ u, a u = false) (hb : ∃ v, b v = false)
    (edges : ∀ u v, G.adj u v = true →
      (a u = true ∧ a v = true) ∨ (b u = true ∧ b v = true))
    (pivot : Fin n) : ∃ w, a w = true ∧ b w = true ∧ w ≠ pivot := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨left, hl⟩ := h.color_on hk a ha
  obtain ⟨right, hr⟩ := h.color_on hk b hb
  let align := swapColors (right pivot) (left pivot)
  have agree (w) (aw : a w = true) (bw : b w = true) : align (right w) = left w := by
    have eq := Classical.byContradiction (p := w = pivot) fun ne => no ⟨w, aw, bw, ne⟩
    simp [eq, align, swapColors]
  apply h.obstruction
  refine ⟨fun w => if a w then left w else align (right w), ?_⟩
  intro u v e
  rcases edges u v e with ⟨au, av⟩ | ⟨bu, bv⟩
  · simpa [au, av] using hl u v (by simp [restrict, e, au, av])
  · have atRight (w) (bw : b w = true) : (if a w then left w else align (right w)) =
        align (right w) := by cases aw : a w <;> simp [aw, agree, bw]
    dsimp only
    rw [atRight u bu, atRight v bv]
    exact fun he => hr u v (by simp [restrict, e, bu, bv]) (swapColors_injective _ _ he)

/-- Distinct vertices of a minimal obstruction have incomparable open neighborhoods. -/
theorem MinimalCounterexample.private_neighbor (h : G.MinimalCounterexample d k) (hk : 0 < k)
    {u v : Fin n} (ne : u ≠ v) :
    ∃ w, G.adj u w = true ∧ G.adj v w = false := by
  classical
  apply Classical.byContradiction
  intro hn
  let s := fun w => decide (w ≠ u)
  obtain ⟨c, hc⟩ := h.color_on hk s ⟨u, by simp [s]⟩
  apply h.obstruction
  apply missing_color_extends (v := u) c
    (fun x y hx hy e => hc x y (by simp [s, restrict, hx, hy, e])) (c v)
  intro w ew
  have wne : w ≠ u := by intro eq; simp [eq, G.loopless] at ew
  have ev : G.adj v w = true := by
    cases e : G.adj v w
    · exact False.elim (hn ⟨w, ew, e⟩)
    · rfl
  exact Ne.symm (hc v w (by simp [s, restrict, ev, Ne.symm ne, wne]))

end FinGraph
end ReedTriangleFree
