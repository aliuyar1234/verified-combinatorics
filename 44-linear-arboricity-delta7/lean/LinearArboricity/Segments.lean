import LinearArboricity.Paths

namespace LinearArboricity.Solution

/-- Coordinates for vertex-disjoint paths. A component occupies positions 0 to width. -/
structure Segments (n : Nat) where
  row : Fin n → Nat
  pos : Fin n → Nat
  width : Nat → Nat
  bound : ∀ v, pos v ≤ width (row v)
  inj : ∀ u v, row u = row v → pos u = pos v → u = v

namespace Segments

def used {n} (S : Segments n) (v : Fin n) : Nat :=
  (if 0 < S.pos v then 1 else 0) + (if S.pos v < S.width (S.row v) then 1 else 0)

def edge {n} (S : Segments n) (u v : Fin n) : Prop :=
  S.row u = S.row v ∧ (S.pos u + 1 = S.pos v ∨ S.pos v + 1 = S.pos u)

def singletons (n) : Segments n where
  row := Fin.val
  pos := fun _ => 0
  width := fun _ => 0
  bound _ := Nat.le_refl _
  inj _ _ h _ := Fin.ext h

/-- Orient one component so its selected endpoint comes first. -/
def orient {n} (S : Segments n) (v : Fin n) : Segments n where
  row := S.row
  width := S.width
  pos u := if S.row u = S.row v ∧ S.pos v ≠ 0 then S.width (S.row u) - S.pos u else S.pos u
  bound u := by split <;> have := S.bound u <;> omega
  inj u w hr hp := by
    apply S.inj _ _ hr
    rw [hr] at hp
    split at hp <;> have := S.bound u <;> have := S.bound w <;> rw [hr] at * <;> omega

private theorem orient_used {n} (S : Segments n) (v u) : (S.orient v).used u = S.used u := by
  simp only [orient, used]
  have := S.bound u
  (repeat' split) <;> omega

private theorem orient_first {n} (S : Segments n) (v) (h : S.used v ≤ 1) :
    (S.orient v).pos v = 0 := by
  simp only [orient, true_and, eq_self]
  simp only [used] at h
  split <;> split at h <;> split at h <;> omega

private theorem orient_edges {n} (S : Segments n) (v u w) (h : S.edge u w) :
    (S.orient v).edge u w := by
  obtain ⟨hr,hd⟩ := h
  simp only [edge, orient, hr, true_and]
  have := S.bound u
  have := S.bound w
  rw [hr] at *
  split <;> omega

/-- Join different segments at their free endpoints. -/
private def concatenate {n} (S : Segments n) (a b : Fin n) (_diff : S.row a ≠ S.row b) :
    Segments n where
  row v := if S.row v = S.row b then S.row a else S.row v
  pos v := if S.row v = S.row b then S.width (S.row a) + 1 + S.pos v else S.pos v
  width r := if r = S.row a then S.width r + 1 + S.width (S.row b) else S.width r
  bound v := by have := S.bound v; split <;> split <;> grind
  inj u v hr hp := by
    have := S.bound u
    have := S.bound v
    apply S.inj <;> split at hr <;> split at hr <;> grind

private theorem concatenate_edge {n} (S : Segments n) (a b) (d : S.row a ≠ S.row b)
    (u v) (h : S.edge u v) : (concatenate S a b d).edge u v := by
  obtain ⟨hr,hd⟩ := h
  simp only [edge, concatenate, hr, true_and]
  split <;> omega

/-- Reverse the first segment after orienting it to end at a. -/
private def reverseRow {n} (S : Segments n) (a : Fin n) : Segments n where
  row := S.row
  width := S.width
  pos u := if S.row u = S.row a then S.width (S.row u) - S.pos u else S.pos u
  bound u := by split <;> have := S.bound u <;> omega
  inj u v hr hp := by
    apply S.inj _ _ hr
    rw [hr] at hp
    split at hp <;> have := S.bound u <;> have := S.bound v <;> rw [hr] at * <;> omega

private theorem reverse_used {n} (S : Segments n) (a v) : (reverseRow S a).used v = S.used v := by
  simp only [reverseRow, used]
  have := S.bound v
  (repeat' split) <;> omega

private theorem reverse_edges {n} (S : Segments n) (a u v) (h : S.edge u v) :
    (reverseRow S a).edge u v := by
  obtain ⟨hr,hd⟩ := h
  simp only [edge, reverseRow, hr, true_and]
  have := S.bound u
  have := S.bound v
  rw [hr] at *
  split <;> omega

/-- Adds one edge, preserving all previous adjacencies and accounting exactly for used slots. -/
theorem join {n} (S : Segments n) (a b) (d : S.row a ≠ S.row b)
    (ha : S.used a ≤ 1) (hb : S.used b ≤ 1) :
    ∃ T : Segments n, (∀ u v, S.edge u v → T.edge u v) ∧ T.edge a b ∧
      (∀ v, T.used v = S.used v + (if v = a ∨ v = b then 1 else 0)) ∧
      (∀ v, T.row v = if S.row v = S.row b then S.row a else S.row v) := by
  let A := S.orient a
  let B := A.orient b
  let C := reverseRow B a
  have db : A.row a ≠ A.row b := d
  have da : B.row a ≠ B.row b := d
  have dc : C.row a ≠ C.row b := d
  have oa := orient_first S a ha
  have ob := orient_first A b (by simpa [A, orient_used] using hb)
  have ca : C.pos a = C.width (C.row a) := by
    simp only [C, reverseRow, ite_true, eq_self]
    change _ - (if A.row a = A.row b ∧ A.pos b ≠ 0 then _ else A.pos a) = _
    change A.pos a = 0 at oa
    simp only [db, false_and, ite_false, oa, Nat.sub_zero]
  have cb : C.pos b = 0 := by simpa [C, reverseRow, Ne.symm da] using ob
  have usage (v) : C.used v = S.used v := by simp [C, B, A, reverse_used, orient_used]
  refine ⟨concatenate C a b dc, fun u v h => concatenate_edge _ _ _ _ _ _
    (reverse_edges _ _ _ _ (orient_edges _ _ _ _ (orient_edges _ _ _ _ h))), ?_, ?_, fun _ => rfl⟩
  · simp [edge, concatenate, dc, ca, cb]
  · intro v
    rw [← usage]
    have hv := C.bound v
    have endsA (r : C.row v = C.row a) : C.pos v = C.width (C.row a) ↔ v = a :=
      ⟨fun e => C.inj _ _ r (e.trans ca.symm), fun e => e ▸ ca⟩
    have endsB (r : C.row v = C.row b) : C.pos v = 0 ↔ v = b :=
      ⟨fun e => C.inj _ _ r (e.trans cb.symm), fun e => e ▸ cb⟩
    simp only [used, concatenate]
    by_cases vb : C.row v = C.row b
    · have := endsB vb
      have va : v ≠ a := fun e => dc (e ▸ vb)
      simp [vb, va]
      split <;> split <;> grind
    · by_cases va : C.row v = C.row a
      · have := endsA va
        have nb : v ≠ b := fun e => vb (e ▸ rfl)
        simp [va, nb]
        split <;> split <;> grind
      · have na : v ≠ a := fun e => va (e ▸ rfl)
        have nb : v ≠ b := fun e => vb (e ▸ rfl)
        simp [vb, va, na, nb]

theorem alone {n} (S : Segments n) (v u) (hz : S.used v = 0) (hr : S.row u = S.row v) :
    u = v := by
  apply S.inj _ _ hr
  have h := S.bound u
  rw [hr] at h
  simp only [used] at hz
  (repeat' split at hz) <;> omega

theorem endpointPair {n} (S : Segments n) {v a b} (va : v ≠ a) (vb : v ≠ b)
    (ra : S.row a = S.row v) (rb : S.row b = S.row v)
    (ev : S.used v ≤ 1) (ea : S.used a ≤ 1) (eb : S.used b ≤ 1) : a = b := by
  have extEnd (w) (hw : S.used w ≤ 1) : S.pos w = 0 ∨ S.pos w = S.width (S.row w) := by
    have := S.bound w
    simp only [used] at hw
    (repeat' split at hw) <;> omega
  have := extEnd _ ev
  have := extEnd _ ea
  have := extEnd _ eb
  grind [S.inj]

theorem attachStar {n} (us : List (Fin n)) (S : Segments n) (v : Fin n)
    (room : S.used v + us.length ≤ 2)
    (free : ∀ u ∈ us, S.used u ≤ 1 ∧ S.row u ≠ S.row v)
    (distinct : us.Pairwise (fun a b => S.row a ≠ S.row b)) :
    ∃ T : Segments n, (∀ a b, S.edge a b → T.edge a b) ∧ (∀ u ∈ us, T.edge v u) ∧
      ∀ w, T.used w = S.used w + (if w = v then us.length else if w ∈ us then 1 else 0) := by
  induction us generalizing S with
  | nil => exact ⟨S, fun _ _ h => h, by simp, by simp⟩
  | cons a us ih =>
    have ⟨ha, diff⟩ := free a (by simp)
    have len := room
    simp only [List.length_cons] at len
    obtain ⟨T,keep,edge,usage,rows⟩ := S.join v a (Ne.symm diff) (by omega) ha
    have rest := List.pairwise_cons.mp distinct
    have vr : v ≠ a := fun e => diff (e ▸ rfl)
    have cap : T.used v + us.length ≤ 2 := by rw [usage]; simp; omega
    have stable (u) (hu : u ∈ us) : T.row u = S.row u := by
      rw [rows, ite_eq_right (Ne.symm (rest.1 u hu))]
    have free' (u) (hu : u ∈ us) : T.used u ≤ 1 ∧ T.row u ≠ T.row v := by
      obtain ⟨old, rv⟩ := free u (by simp [hu])
      have uv : u ≠ v := fun e => rv (e ▸ rfl)
      have ua : u ≠ a := fun e => rest.1 u hu (e ▸ rfl)
      simp [usage, uv, ua, stable _ hu, rows v, Ne.symm diff, old, rv]
    have nd : us.Pairwise (fun x y => T.row x ≠ T.row y) := by
      apply rest.2.imp_of_mem
      intro x y hx hy he
      simpa only [stable _ hx, stable _ hy] using he
    obtain ⟨R,keep',added,counts⟩ := ih T cap free' nd
    refine ⟨R, fun _ _ h => keep' _ _ (keep _ _ h), ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact keep' _ _ edge
      · exact added _ h
    · intro w
      have an : a ∉ us := fun h => rest.1 _ h rfl
      rw [counts, usage]
      simp only [List.length_cons, List.mem_cons]
      grind

end Segments
end LinearArboricity.Solution
