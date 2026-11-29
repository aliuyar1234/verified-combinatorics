import CaccettaHaggkvist.Neighborhood

namespace CaccettaHaggkvist.Density

private def kept {n} (G : OrientedGraph n) (d : Nat) (u : Fin n) :=
  ((List.finRange n).filter (G.arc u)).take d

private theorem kept_arc {n d} (G : OrientedGraph n) {u v : Fin n}
    (h : v ∈ kept G d u) : G.arc u v = true :=
  (List.mem_filter.mp ((List.take_sublist ..).subset h)).2

private def trim {n} (G : OrientedGraph n) (d : Nat) : OrientedGraph n where
  arc u v := decide (v ∈ kept G d u)
  loopless u := by simp only [decide_eq_false_iff_not]; intro h; simpa [G.loopless] using kept_arc G h
  asymm u v h := by
    simp only [decide_eq_true_eq] at h
    simp only [decide_eq_false_iff_not]
    intro hr
    have := G.asymm u v (kept_arc G h)
    simp_all [kept_arc G hr]

private theorem trim_degree {n d} (G : OrientedGraph n) (u : Fin n)
    (h : d ≤ G.outDeg u) : (trim G d).outDeg u = d := by
  let l := kept G d u
  let f := (List.finRange n).filter (fun x => decide (x ∈ l))
  have hl : l.Nodup := (List.take_sublist ..).trans List.filter_sublist |>.nodup (List.nodup_finRange n)
  have hf : f.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have hm (v : Fin n) : v ∈ f ↔ v ∈ l := by simp [f]
  have eq := Nat.le_antisymm (hf.length_le_of_subset (fun v hv => (hm v).mp hv))
    (hl.length_le_of_subset (fun v hv => (hm v).mpr hv))
  change f.length = d
  rw [eq]
  exact (List.length_take).trans (Nat.min_eq_left h)

private def copies (n q : Nat) := (List.replicate q (List.finRange n)).flatten

private theorem copies_count (n q : Nat) (f : Fin n → Bool) :
    ((copies n q).filter f).length = q * ((List.finRange n).filter f).length := by
  induction q with
  | zero => simp [copies]
  | succ q ih => simp_all [copies, List.replicate_succ, List.filter_append, Nat.succ_mul, Nat.add_comm]

private theorem copies_length (n q : Nat) : (copies n q).length = q*n := by
  induction q with
  | zero => simp [copies]
  | succ q ih => simp_all [copies, List.replicate_succ, Nat.succ_mul, Nat.add_comm]

theorem restrict_degree {n} (G : OrientedGraph n) (l : List (Fin n)) (u : Fin l.length) :
    (restrictGraph G l).outDeg u = (l.filter (G.arc l[u.val])).length := by
  have hm : (List.finRange l.length).map (fun j => l[j.val]) = l := by
    apply List.ext_getElem <;> simp
  have e := congrArg (fun xs : List (Fin n) => (xs.filter (G.arc l[u.val])).length) hm
  simpa [OrientedGraph.outDeg, List.filter_map, Function.comp_def, restrictGraph] using e

/-- Duplicate every vertex q times and retain exactly p*n arcs out of each clone. -/
theorem regularize {n p q} (G : OrientedGraph n) (hd : G.MinOutDegRatio p q) :
    ∃ (N : Nat) (B : OrientedGraph N) (proj : Fin N → Fin n),
      N = q*n ∧ (∀ u, B.outDeg u = p*n) ∧
      (∀ u v, B.arc u v = true → G.arc (proj u) (proj v) = true) := by
  let l := copies n q
  let H := restrictGraph G l
  refine ⟨l.length, trim H (p*n), (fun i => l[i.val]), copies_length n q, ?_, ?_⟩
  · intro u
    apply trim_degree
    rw [show H.outDeg u = _ from restrict_degree G l u, copies_count]
    exact hd _
  · intro u v h
    exact kept_arc H (of_decide_eq_true h)

/-- A signed degree multiplier disappears after summing over the final vertex. -/
theorem signed_degree_sum {N p q} (B : OrientedGraph N)
    (reg : ∀ u, q * B.outDeg u = p * N) (u : Fin N) (z : Int) :
    s (List.finRange N) (fun v => z * ((q : Int) * indicator (B.arc u v) - p)) = 0 := by
  simp only [Int.sub_eq_add_neg, s_mul, s_add, sum_indicator, s_const, List.length_finRange]
  have e : (q : Int) * (B.outDeg u : Nat) = (p : Int) * N := by exact_mod_cast reg u
  change z * ((q : Int) * (B.outDeg u : Nat) + N * -(p : Int)) = 0
  rw [e, Int.mul_neg, Int.mul_comm (N : Int)]
  rw [Int.add_right_neg, Int.mul_zero]

/-- The six-position certificate consumes exactly these two families of rows. -/
def RegularWitnessBound (p q : Nat) : Prop :=
  ∀ (N : Nat), 0 < N → ∀ B : OrientedGraph N, ¬B.HasDirectedTriangle →
    (∀ x, q * B.outDeg x = p * N) →
    (∀ (parents : List (Fin N)), parents ≠ [] → ∀ w,
      (∀ t ∈ parents, t = w ∨ B.arc t w = true) →
      0 ≤ s (List.finRange N) (locTerm B p q parents)) → False

/-- Induct on the number of available labels in the original graph. The clone
graph can grow, but the common neighborhood misses the label of each parent. -/
private theorem descend {p q n} (hq : 0 < q) (bound : RegularWitnessBound p q)
    (G : OrientedGraph n) (free : ¬G.HasDirectedTriangle)
    (colors : List (Fin n)) {m} (hm : 0 < m) (H : OrientedGraph m)
    (color : Fin m → Fin n) (used : ∀ x, color x ∈ colors)
    (hom : ∀ x y, H.arc x y = true → G.arc (color x) (color y) = true)
    (hd : H.MinOutDegRatio p q) : False := by
  obtain ⟨N, B, proj, order, deg, liftArc⟩ := regularize H hd
  let label (x : Fin N) := color (proj x)
  have maps (x y) (h : B.arc x y = true) : G.arc (label x) (label y) = true :=
    hom _ _ (liftArc _ _ h)
  have noTri : ¬B.HasDirectedTriangle := by
    rintro ⟨a,b,c,h₁,h₂,h₃⟩
    exact free ⟨_,_,_, maps _ _ h₁, maps _ _ h₂, maps _ _ h₃⟩
  have reg (x) : q * B.outDeg x = p * N := by rw [deg, order]; ac_rfl
  apply bound N (order ▸ Nat.mul_pos hq hm) B noTri reg
  intro parents ne w hw
  apply local_sum_of_witness B noTri (fun x => Nat.le_of_eq (reg x).symm) parents
  let S := (List.finRange N).filter (inside B parents)
  by_cases empty : S = []
  · exact ⟨w, hw, by change _ * s S _ ≤ _ * S.length; simp [empty,s]⟩
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil parents ne
  let smaller := colors.filter (fun v => v != label t)
  have lt : smaller.length < colors.length :=
    shorter _ _ _ (used (proj t)) (by simp [label])
  let K := restrictGraph B S
  have small : ¬K.MinOutDegRatio p q := by
    intro counter
    apply descend hq bound G free smaller (List.length_pos_iff.mpr empty) K
      (fun j => label S[j.val]) _ _ counter
    · intro j
      have hs := (List.mem_filter.mp (List.getElem_mem (l := S) j.isLt)).2
      have arc := maps _ _ (List.all_eq_true.mp hs t ht)
      apply List.mem_filter.mpr
      refine ⟨used _, ?_⟩
      apply bne_iff_ne.mpr
      intro eq
      rw [eq, G.loopless] at arc
      contradiction
    · intro x y h
      exact maps _ _ h
  obtain ⟨j,hj⟩ := Classical.not_forall.mp small
  have degK := restrict_degree B S j
  change ¬p * S.length ≤ q * (restrictGraph B S).outDeg j at hj
  rw [degK] at hj
  have hs := (List.mem_filter.mp (List.getElem_mem (l := S) j.isLt)).2
  refine ⟨S[j.val], fun a ha => Or.inr (List.all_eq_true.mp hs a ha), ?_⟩
  change (q : Int) * s S _ ≤ (p : Int) * S.length
  rw [sum_indicator]
  exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hj))
termination_by colors.length
decreasing_by exact lt

theorem regular_witness_implies_target {p q} (hq : 0 < q)
    (bound : RegularWitnessBound p q) : Target_CH_Oriented p q := by
  intro n hn G hd
  apply Classical.byContradiction
  intro free
  exact descend hq bound G free (List.finRange n) hn G id (by simp)
    (fun _ _ h => h) hd

private def expandWeights (l : List α) (w : α → Nat) :=
  l.flatMap (fun x => List.replicate (w x) x)

private theorem expand_length (l : List α) (w : α → Nat) :
    (expandWeights l w).length = (l.map w).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp_all [expandWeights]

private theorem expand_filter (l : List α) (w : α → Nat) (f : α → Bool) :
    (expandWeights l w).filter f = expandWeights (l.filter f) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp_all [expandWeights, List.filter_append]

private theorem sum_scale (l : List α) (w : α → Nat) (q : Nat) :
    (l.map (fun x => q * w x)).sum = q * (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_add]

/-- The weighted construction has exactly q*w(v) clones over each base vertex. -/
theorem weighted_regularize {p q n} (G : OrientedGraph n) (w : Fin n → Nat)
    (hd : ∀ v, 0 < w v → p * ((List.finRange n).map w).sum ≤
      q * (((List.finRange n).filter (G.arc v)).map w).sum) :
    ∃ (N : Nat) (B : OrientedGraph N) (proj : Fin N → Fin n),
      N = q * ((List.finRange n).map w).sum ∧
      (∀ a, ((List.finRange N).filter (fun x => proj x == a)).length = q * w a) ∧
      (∀ u, B.outDeg u = p * ((List.finRange n).map w).sum) ∧
      (∀ u v, B.arc u v = true → G.arc (proj u) (proj v) = true) := by
  let vs := List.finRange n
  let l := expandWeights vs (fun a => q * w a)
  let proj (i : Fin l.length) := l[i.val]
  let H := restrictGraph G l
  let d := p * (vs.map w).sum
  have counts (f : Fin n → Bool) :
      (l.filter f).length = q * ((vs.filter f).map w).sum := by
    rw [show l.filter f = _ from expand_filter .., expand_length, sum_scale]
  refine ⟨l.length, trim H d, proj, (expand_length ..).trans (sum_scale ..), ?_, ?_, ?_⟩
  · intro a
    have hm : (List.finRange l.length).map proj = l := by
      apply List.ext_getElem <;> simp [proj]
    have e := congrArg (fun xs : List (Fin n) => (xs.filter (fun x => x == a)).length) hm
    have hf : vs.filter (fun x => x == a) = [a] := by
      rw [List.filter_beq, (List.nodup_finRange n).count]
      simp
    have hc := counts (fun x => x == a)
    rw [hf] at hc
    simpa [List.filter_map, Function.comp_def] using e.trans hc
  · intro u
    apply trim_degree
    rw [show H.outDeg u = _ from restrict_degree G l u, counts]
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp (List.getElem_mem (l := l) u.isLt)
    obtain ⟨nonzero, same⟩ := List.mem_replicate.mp ha
    apply hd
    rw [same]
    apply Nat.pos_of_ne_zero
    intro zero
    simp [zero] at nonzero
  · intro u v h
    exact kept_arc H (of_decide_eq_true h)

/-- The same reduction proves the weighted statement, including zero weights. -/
theorem weighted_CH_of_regular_witness {p q n} (hq : 0 < q) (bound : RegularWitnessBound p q)
    (G : OrientedGraph n) (free : ¬G.HasDirectedTriangle) (w : Fin n → Nat)
    (pos : 0 < ((List.finRange n).map w).sum) :
    ∃ v, 0 < w v ∧ q * (((List.finRange n).filter (G.arc v)).map w).sum <
      p * ((List.finRange n).map w).sum := by
  let l := expandWeights (List.finRange n) w
  let H := restrictGraph G l
  have small : ¬H.MinOutDegRatio p q := by
    intro hd
    obtain ⟨a,b,c,hab,hbc,hca⟩ := regular_witness_implies_target hq bound l.length
      (by rwa [expand_length]) H hd
    exact free ⟨l[a.val],l[b.val],l[c.val],hab,hbc,hca⟩
  obtain ⟨j,hj⟩ := Classical.not_forall.mp small
  have mem := List.getElem_mem (l := l) j.isLt
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp mem
  have memrep := List.mem_replicate.mp ha
  refine ⟨l[j.val], ?_, ?_⟩
  · rw [memrep.2]
    omega
  · change ¬p * l.length ≤ q * (restrictGraph G l).outDeg j at hj
    rw [restrict_degree] at hj
    have deg : (l.filter (G.arc l[j.val])).length = _ :=
      (congrArg List.length (expand_filter (List.finRange n) w _)).trans (expand_length ..)
    have order : l.length = _ := expand_length (List.finRange n) w
    exact (deg ▸ order ▸ Nat.lt_of_not_ge hj)

end CaccettaHaggkvist.Density
