import ReedTriangleFree.Restriction

/-! A subdivided K₅,₃ with a cycle on the five terminals. -/
namespace ReedTriangleFree.MaxCut

private def five (f : Fin 5 → Nat) := f 0 + f 1 + f 2 + f 3 + f 4
private def three (f : Fin 3 → Nat) := f 0 + f 1 + f 2
def terminal (i : Fin 5) : Fin 23 := ⟨i.val, by omega⟩
private def hub (j : Fin 3) : Fin 23 := ⟨5+j.val, by omega⟩
private def middle (i : Fin 5) (j : Fin 3) : Fin 23 := ⟨8+3*i.val+j.val, by omega⟩
private def cycleEdges := (List.finRange 5).map fun i => (terminal i, terminal (i+1))
private def paths := (List.finRange 5).flatMap fun i => (List.finRange 3).flatMap fun j =>
  [(terminal i, middle i j), (middle i j, hub j)]

def edges := cycleEdges ++ paths

def graph : FinGraph 23 where
  adj u v := edges.contains (u,v) || edges.contains (v,u)
  loopless := by decide
  symm _ _ := Bool.or_comm ..

set_option maxRecDepth 100000 in
theorem graph_degrees : graph.MaxDegAtMost 5 := by
  unfold FinGraph.MaxDegAtMost
  decide

set_option maxRecDepth 100000 in
theorem graph_triangleFree : graph.TriangleFree := by
  unfold FinGraph.TriangleFree
  decide

theorem graph_threeColorable : graph.Colorable 3 := by
  -- The cycle uses 0,1,0,1,2; hubs use 2. Each middle vertex avoids its terminal and 2.
  let c (v : Fin 23) : Fin 3 := if v.val < 5 then
      if v.val = 4 then 2 else if v.val % 2 = 0 then 0 else 1
    else if v.val < 8 then 2 else if ((v.val-8)/3) % 2 = 0 then 1 else 0
  exact ⟨c, by decide +revert⟩

private def crossed (x y : Bool) : Nat := if x = y then 0 else 1

private def cycleScore (f : Fin 5 → Bool) := five fun i => crossed (f i) (f (i+1))

/-- One summand per listed edge: first the cycle, then both edges of each path. -/
def score (s : Fin 23 → Bool) : Nat :=
  cycleScore (s ∘ terminal) + five fun i => three fun j =>
    crossed (s (terminal i)) (s (middle i j)) + crossed (s (middle i j)) (s (hub j))

private theorem evalFive (f : Fin 5 → Nat) : ((List.finRange 5).map f).sum = five f := by
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = _
  simp [five, Nat.add_assoc]

private theorem evalThree (f : Fin 3 → Nat) : ((List.finRange 3).map f).sum = three f := by
  change f 0 + (f 1 + (f 2 + 0)) = _
  simp [three, Nat.add_assoc]

private theorem weighFlat {α β : Type} (xs : List α) (f : α → List β) (w : β → Nat) :
    ((xs.flatMap f).map w).sum = (xs.map fun x => ((f x).map w).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,List.sum_append]

theorem simple_edge_list : edges.Nodup ∧ ∀ e ∈ edges, (e.2,e.1) ∉ edges := by decide

theorem score_eq_edge_count (s : Fin 23 → Bool) :
    edges.countP (fun e => decide (s e.1 ≠ s e.2)) = score s := by
  let weight := fun e : Fin 23 × Fin 23 => crossed (s e.1) (s e.2)
  have count (es : List (Fin 23 × Fin 23)) :
      es.countP (fun e => decide (s e.1 ≠ s e.2)) = (es.map weight).sum := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.countP_cons,ih,List.map_cons,List.sum_cons]
      by_cases h : s e.1 = s e.2 <;> simp [h,weight,crossed,Nat.add_comm]
  rw [count, edges, List.map_append, List.sum_append]
  unfold score cycleScore
  have addEq {a b c d : Nat} (h : a = c) (j : b = d) : a+b = c+d := by rw [h,j]
  apply addEq
  · rw [cycleEdges,List.map_map,evalFive]
    rfl
  · rw [paths,weighFlat,evalFive]
    apply congrArg five
    funext i
    rw [weighFlat,evalThree]
    apply congrArg three
    funext j
    simp [weight]

private def pathBound (x y : Bool) : Nat := if x = y then 2 else 1

private theorem path_le (x y z : Bool) : crossed x z + crossed z y ≤ pathBound x y := by
  cases x <;> cases y <;> cases z <;> decide

private theorem five_mono {f g : Fin 5 → Nat} (h : ∀ i, f i ≤ g i) : five f ≤ five g := by
  unfold five
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; omega

private theorem three_mono {f g : Fin 3 → Nat} (h : ∀ i, f i ≤ g i) : three f ≤ three g := by
  unfold three
  have := h 0; have := h 1; have := h 2; omega

private def bound (f : Fin 5 → Bool) (g : Fin 3 → Bool) :=
  cycleScore f + five fun i => three fun j => pathBound (f i) (g j)

private theorem score_bound (s : Fin 23 → Bool) : score s ≤ bound (s ∘ terminal) (s ∘ hub) := by
  apply Nat.add_le_add_left
  apply five_mono
  intro i
  apply three_mono
  exact fun j => path_le _ _ _

private def uniform (f : Fin 5 → Bool) : Prop :=
  f 0 = f 1 ∧ f 1 = f 2 ∧ f 2 = f 3 ∧ f 3 = f 4

private theorem core_check (f : Fin 5 → Bool) (g : Fin 3 → Bool) :
    bound f g ≤ 30 ∧ (30 ≤ bound f g → uniform f) := by
  let lookup5 (a b c d e : Bool) (i : Fin 5) :=
    if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
  let lookup3 (a b c : Bool) (i : Fin 3) :=
    if i = 0 then a else if i = 1 then b else c
  have table : ∀ a b c d e x y z : Bool,
      let p := lookup5 a b c d e
      let q := lookup3 x y z
      bound p q ≤ 30 ∧ (30 ≤ bound p q → uniform p) := by
    dsimp only [lookup3, lookup5, uniform]
    decide
  have hf : lookup5 (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi with h|h|h|h|h <;> subst i <;> simp [lookup5]
  have hg : lookup3 (g 0) (g 1) (g 2) = g := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with h|h|h <;> subst i <;> simp [lookup3]
  simpa only [hf, hg] using table (f 0) (f 1) (f 2) (f 3) (f 4) (g 0) (g 1) (g 2)

theorem optimum : (∀ s, score s ≤ 30) ∧ ∃ s, score s = 30 :=
  ⟨fun s => Nat.le_trans (score_bound s) (core_check ..).1,
    ⟨fun v => decide (8 ≤ v.val), by decide⟩⟩

/-- Every maximum cut leaves the five listed cycle vertices on the same side. -/
theorem monochrome_cycle (s : Fin 23 → Bool) (h : ∀ t, score t ≤ score s) :
    ∀ i : Fin 5, s (terminal i) = s (terminal 0) := by
  obtain ⟨t, ht⟩ := optimum.2
  have h30 : 30 ≤ score s := ht ▸ h t
  have hu := (core_check (s ∘ terminal) (s ∘ hub)).2 (Nat.le_trans h30 (score_bound s))
  obtain ⟨h1, h2, h3, h4⟩ := hu
  intro i
  have cases5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases5 with h|h|h|h|h <;> subst i <;> simp_all

theorem cycle_edges : ∀ i, graph.adj (terminal i) (terminal (i+1)) = true := by decide

/-- No second binary label can split both parts of an optimal cut into independent sets. -/
theorem optimum_obstructs_bipartition (s t : Fin 23 → Bool) (h : ∀ p, score p ≤ score s) :
    ∃ u v, graph.adj u v = true ∧ s u = s v ∧ t u = t v := by
  have same := monochrome_cycle s h
  have conflict : ∃ i : Fin 5, t (terminal i) = t (terminal (i+1)) := by
    apply Classical.byContradiction
    intro hn
    have ne (i : Fin 5) := fun he => hn ⟨i, he⟩
    have a := ne 0; have b := ne 1; have c := ne 2; have d := ne 3; have e := ne 4
    change t (terminal 0) ≠ t (terminal 1) at a
    change t (terminal 1) ≠ t (terminal 2) at b
    change t (terminal 2) ≠ t (terminal 3) at c
    change t (terminal 3) ≠ t (terminal 4) at d
    change t (terminal 4) ≠ t (terminal 0) at e
    have parity : ∀ p q r s t : Bool, p ≠ q → q ≠ r → r ≠ s → s ≠ t → t ≠ p → False := by
      intro p q r s t
      cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> simp
    exact parity _ _ _ _ _ a b c d e
  obtain ⟨i, hi⟩ := conflict
  exact ⟨_, _, cycle_edges i, (same i).trans (same (i+1)).symm, hi⟩

end ReedTriangleFree.MaxCut
