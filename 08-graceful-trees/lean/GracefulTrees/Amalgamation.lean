import GracefulTrees.Pendant

namespace GracefulTrees

def leftVertex (A B : RootedPattern) (v : Fin (A.size+1)) : Fin (A.size+B.size+1) :=
  ⟨v.val, by have := v.isLt; omega⟩

def rightVertex (A B : RootedPattern) (u : Fin (A.size+1)) (v : Fin (B.size+1)) :
    Fin (A.size+B.size+1) :=
  if v.val = 0 then leftVertex A B u else ⟨A.size+v.val, by have := v.isLt; omega⟩

/-- Identify vertex zero of the second pattern with vertex `u` of the first. -/
abbrev RootedPattern.joinAt (A B : RootedPattern) (u : Fin (A.size+1)) : RootedPattern where
  size := A.size + B.size
  root := leftVertex A B A.root
  edge := fun e =>
    if h : e.val < A.size then
      let p := A.edge ⟨e.val, h⟩
      (leftVertex A B p.1, leftVertex A B p.2)
    else
      let p := B.edge ⟨e.val-A.size, by have := e.isLt; omega⟩
      (rightVertex A B u p.1, rightVertex A B u p.2)

/-- An alpha cut separates the two labels on every edge. -/
def CrossesCut {A : RootedPattern} (F : RootedLabeling A) (cut : Nat) : Prop :=
  ∀ i, let p := A.edge i
    ((F.label p.1).val ≤ cut ∧ cut < (F.label p.2).val) ∨
    ((F.label p.2).val ≤ cut ∧ cut < (F.label p.1).val)

private def openGap (cut q x : Nat) := if x ≤ cut then x else x+q

private theorem gapInj {cut q x y : Nat} (eq : openGap cut q x = openGap cut q y) : x = y := by
  unfold openGap at eq
  split at eq <;> split at eq <;> omega

/-- The threshold join shifts upper labels of the first component by the edge count
of the second component. Its first edge-weight interval starts above the second. -/
def RootedLabeling.joinAt {A B : RootedPattern} (F : RootedLabeling A) (G : RootedLabeling B)
    (u : Fin (A.size+1)) (cross : CrossesCut F (F.label u).val) (hzero : B.root = 0) :
    RootedLabeling (A.joinAt B u) := by
  let c := (F.label u).val
  let f (v : Fin (A.size+B.size+1)) : Fin (A.size+B.size+1) :=
    if h : v.val ≤ A.size then
      let x := F.label ⟨v.val, by omega⟩
      ⟨openGap c B.size x.val, by have := x.isLt; unfold openGap; split <;> omega⟩
    else
      let x := G.label ⟨v.val-A.size, by have := v.isLt; omega⟩
      ⟨c+x.val, by have := x.isLt; have := (F.label u).isLt; dsimp [c]; omega⟩
  have left (v : Fin (A.size+1)) : (f (leftVertex A B v)).val = openGap c B.size (F.label v).val := by
    simp [f, leftVertex, Nat.le_of_lt_succ v.isLt]
  have gzero : G.label 0 = 0 := hzero ▸ G.zero
  have right (v : Fin (B.size+1)) : (f (rightVertex A B u v)).val = c+(G.label v).val := by
    by_cases h : v.val = 0
    · have ev : v = 0 := Fin.ext h
      subst v
      simp [rightVertex, left, openGap, c, gzero]
    · have lt : ¬ A.size + v.val ≤ A.size := by omega
      simp [rightVertex, h, f, lt]
  have wa (i : Fin A.size) : edgeWeight (fun v => (f v).val)
      (leftVertex A B (A.edge i).1, leftVertex A B (A.edge i).2) =
      edgeWeight (fun v => (F.label v).val) (A.edge i) + B.size := by
    simp only [edgeWeight, left, openGap, absDiff]
    have hi := cross i
    change ((F.label (A.edge i).1).val ≤ c ∧ c < (F.label (A.edge i).2).val) ∨
      ((F.label (A.edge i).2).val ≤ c ∧ c < (F.label (A.edge i).1).val) at hi
    rcases hi with h | h <;> (repeat' split) <;> omega
  have wb (i : Fin B.size) : edgeWeight (fun v => (f v).val)
      (rightVertex A B u (B.edge i).1, rightVertex A B u (B.edge i).2) =
      edgeWeight (fun v => (G.label v).val) (B.edge i) := by
    simp only [edgeWeight, right, absDiff]
    split <;> split <;> omega
  let w := fun e => edgeWeight (fun v => (f v).val) ((A.joinAt B u).edge e)
  have first (e : Fin (A.size+B.size)) (h : e.val < A.size) :
      w e = edgeWeight (fun v => (F.label v).val) (A.edge ⟨e.val,h⟩) + B.size := by
    simpa [w, RootedPattern.joinAt, h] using wa ⟨e.val,h⟩
  have second (e : Fin (A.size+B.size)) (h : ¬ e.val < A.size) :
      w e = edgeWeight (fun v => (G.label v).val) (B.edge ⟨e.val-A.size, by have := e.isLt; omega⟩) := by
    simpa [w, RootedPattern.joinAt, h] using wb ⟨e.val-A.size, by have := e.isLt; omega⟩
  have upper (i : Fin B.size) : edgeWeight (fun v => (G.label v).val) (B.edge i) ≤ B.size := by
    have := (G.label (B.edge i).1).isLt
    have := (G.label (B.edge i).2).isLt
    simp only [edgeWeight, absDiff]
    split <;> omega
  have apart (a : Fin (A.size+1)) (b : Fin (B.size+1)) (hb : b.val ≠ 0) :
      openGap c B.size (F.label a).val ≠ c+(G.label b).val := by
    have nz : (G.label b).val ≠ 0 := fun h =>
      hb (congrArg Fin.val (G.inj b 0 ((Fin.ext h).trans gzero.symm)))
    have := (G.label b).isLt
    unfold openGap
    split <;> omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a b eq
    have e := congrArg Fin.val eq
    change (f a).val = (f b).val at e
    by_cases ha : a.val ≤ A.size <;> by_cases hb : b.val ≤ A.size <;> simp [f, ha, hb] at e
    · have h := congrArg Fin.val (F.inj _ _ (Fin.ext (gapInj e)))
      exact Fin.ext h
    · exact False.elim (apart _ _ (by simp; omega) e)
    · exact False.elim (apart _ _ (by simp; omega) e.symm)
    · have h := congrArg Fin.val (G.inj _ _ (Fin.ext e))
      change a.val-A.size = b.val-A.size at h
      exact Fin.ext (by omega)
  · apply Fin.ext
    change (f (leftVertex A B A.root)).val = 0
    simp [left, F.zero, openGap]
  · intro e
    change 0 < w e
    by_cases h : e.val < A.size
    · rw [first e h]
      have := F.positive ⟨e.val,h⟩
      omega
    · rw [second e h]
      exact G.positive _
  · intro e d eq
    change w e = w d at eq
    have boundDiff (a b : Fin (A.size+B.size)) (ha : a.val < A.size) (hb : ¬ b.val < A.size)
        (h : w a = w b) : False := by
      rw [first a ha, second b hb] at h
      have := F.positive ⟨a.val,ha⟩
      have := upper ⟨b.val-A.size, by have := b.isLt; omega⟩
      omega
    by_cases he : e.val < A.size <;> by_cases hd : d.val < A.size
    · rw [first e he, first d hd] at eq
      have h := congrArg Fin.val (F.distinct _ _ (Nat.add_right_cancel eq))
      exact Fin.ext h
    · exact False.elim (boundDiff e d he hd eq)
    · exact False.elim (boundDiff d e hd he eq.symm)
    · rw [second e he, second d hd] at eq
      have h := congrArg Fin.val (G.distinct _ _ eq)
      change e.val-A.size = d.val-A.size at h
      exact Fin.ext (by omega)

theorem RootedLabeling.joinAt_left_val {A B : RootedPattern}
    (F : RootedLabeling A) (G : RootedLabeling B) (u v : Fin (A.size+1))
    (C : CrossesCut F (F.label u).val) (z : B.root = 0) :
    ((F.joinAt G u C z).label (leftVertex A B v)).val =
      if (F.label v).val ≤ (F.label u).val then (F.label v).val else (F.label v).val+B.size := by
  simp [RootedLabeling.joinAt, leftVertex, Nat.le_of_lt_succ v.isLt, openGap]

theorem RootedLabeling.joinAt_crossesCut {A B : RootedPattern}
    (F : RootedLabeling A) (G : RootedLabeling B) (u : Fin (A.size+1))
    (C : CrossesCut F (F.label u).val) (z : B.root = 0)
    (t : Fin (B.size+1)) (D : CrossesCut G t.val) :
    CrossesCut (F.joinAt G u C z) ((F.label u).val+t.val) := by
  let J := F.joinAt G u C z
  have right (v : Fin (B.size+1)) :
      (J.label (rightVertex A B u v)).val = (F.label u).val + (G.label v).val := by
    by_cases h : v.val = 0
    · have e : v = 0 := Fin.ext h
      subst v
      simp [J,rightVertex,joinAt_left_val,show G.label 0 = 0 from z ▸ G.zero]
    · simp [J,rightVertex,h,RootedLabeling.joinAt,show ¬A.size+v.val≤A.size by omega]
  intro i
  by_cases h : i.val < A.size
  · let j : Fin A.size := ⟨i.val,h⟩
    have hx := C j
    change (_ ≤ _ ∧ _ < _) ∨ (_ ≤ _ ∧ _ < _) at hx
    simp only [RootedPattern.joinAt,h,↓reduceDIte,joinAt_left_val]
    have ht := t.isLt
    dsimp [j] at hx
    (repeat' split) <;> omega
  · let j : Fin B.size := ⟨i.val-A.size, by have hi : i.val < A.size+B.size := i.isLt; omega⟩
    have hx := D j
    change (_ ≤ _ ∧ _ < _) ∨ (_ ≤ _ ∧ _ < _) at hx
    change (_ ≤ _ ∧ _ < _) ∨ (_ ≤ _ ∧ _ < _)
    simp only [RootedPattern.joinAt,h,↓reduceDIte]
    change ((J.label (rightVertex A B u (B.edge j).1)).val ≤ _ ∧ _ <
      (J.label (rightVertex A B u (B.edge j).2)).val) ∨
      ((J.label (rightVertex A B u (B.edge j).2)).val ≤ _ ∧ _ <
      (J.label (rightVertex A B u (B.edge j).1)).val)
    simp only [right]; omega

theorem graceful_threshold_join {n : Nat} {T : FinTree n} {A B : RootedPattern}
    (F : RootedLabeling A) (G : RootedLabeling B) (u : Fin (A.size+1))
    (cross : CrossesCut F (F.label u).val) (hzero : B.root = 0)
    (hT : RealizesPattern T (A.joinAt B u)) : IsGraceful T :=
  graceful_of_realizesPattern (F.joinAt G u cross hzero) hT

end GracefulTrees
