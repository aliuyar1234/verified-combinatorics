import InducibilityP4.Flags

namespace InducibilityP4.Seven

/-- Entries are biased signed integers in fixed-width, little-endian fields. -/
structure PackedMatrix where
  width : Nat
  rows : Array Nat

def PackedMatrix.entry (m : PackedMatrix) (i j : Nat) : Int :=
  let raw := (m.rows[i]?.getD 0 >>> (m.width * j)) % 2 ^ m.width
  (raw : Int) - (2 ^ (m.width - 1) : Nat)

/-- Factors are stored by flag, so each pair accesses two contiguous columns. -/
structure SquareData where
  flags : Nat
  rank : Nat
  factors : PackedMatrix
  gram : PackedMatrix

def dot (rank width a b : Nat) : Int :=
  let base := 2^width
  let bias : Int := (2^(width-1) : Nat)
  let rec go : Nat → Nat → Nat → Int
    | 0, _, _ => 0
    | n+1, x, y =>
      (((x % base : Nat) : Int) - bias) * (((y % base : Nat) : Int) - bias) +
      go n (x >>> width) (y >>> width)
  go rank a b

def SquareData.entryTest (s : SquareData) (i j : Nat) : Bool :=
  s.gram.entry i j == dot s.rank s.factors.width (s.factors.rows[i]?.getD 0) (s.factors.rows[j]?.getD 0)

/-- One scalar feature per digit of a packed column. -/
def digitFeatures {α : Type u} (width : Nat) : Nat → (α → Nat) → List (α → Int)
  | 0, _ => []
  | n+1, encode =>
    (fun d => (((encode d % 2^width : Nat) : Int) - (2^(width-1) : Nat))) ::
    digitFeatures width n (fun d => encode d >>> width)

theorem eval_digitFeatures {α : Type u} (width rank : Nat) (encode : α → Nat)
    (a b : α) :
    Flags.total (digitFeatures width rank encode) (fun f => f a * f b) =
      dot rank width (encode a) (encode b) := by
  induction rank generalizing encode with
  | zero => rfl
  | succ n ih =>
    change _ + Flags.total (digitFeatures width n _) _ = _ + _
    exact congrArg (_ + ·) (ih (fun d => encode d >>> width))

/-- Every numeric table entry is checked against its two integer factor columns. -/
def SquareData.Valid (s : SquareData) :=
    ∀ i j : Fin s.flags, s.entryTest i j = true

theorem SquareData.entry_eq_dot {s : SquareData} (valid : s.Valid) (i j : Fin s.flags) :
    s.gram.entry i.val j.val = dot s.rank s.factors.width
      (s.factors.rows[i.val]?.getD 0) (s.factors.rows[j.val]?.getD 0) :=
  eq_of_beq (valid i j)

private theorem total_mask {α : Type u} (fs : List (α → Int))
    (mask : α → Bool) (a b : α) :
    Flags.total (fs.map (fun f d => if mask d then f d else 0)) (fun f => f a * f b) =
      if mask a && mask b then Flags.total fs (fun f => f a * f b) else 0 := by
  induction fs with
  | nil => simp [Flags.total]
  | cons f fs ih =>
    simp only [List.map_cons]
    change (if mask a then f a else 0) * (if mask b then f b else 0) +
      Flags.total (fs.map (fun f d => if mask d then f d else 0)) (fun f => f a * f b) = _
    rw [ih]
    cases ha : mask a <;> cases hb : mask b <;> simp [Flags.total]

/-- Decode flags of the selected labelled root type; other types contribute zero. -/
def SquareData.features {α : Type u} (s : SquareData) (decode : α → Option (Fin s.flags)) :
    List (α → Int) :=
  let encode := fun d => (decode d).elim 0 (fun i => s.factors.rows[i.val]?.getD 0)
  (digitFeatures s.factors.width s.rank encode).map
    (fun f d => if (decode d).isSome then f d else 0)

/-- A Gram lookup equals the sum of integer factor products for two sampled flags. -/
theorem SquareData.eval_features {α : Type u} {s : SquareData} (valid : s.Valid)
    (decode : α → Option (Fin s.flags)) (a b : α) :
    Flags.total (s.features decode) (fun f => f a * f b) =
      match decode a, decode b with
      | some i, some j => s.gram.entry i.val j.val
      | _, _ => 0 := by
  unfold SquareData.features
  rw [total_mask, eval_digitFeatures]
  cases ha : decode a <;> cases hb : decode b <;>
    simp [SquareData.entry_eq_dot valid]

end InducibilityP4.Seven
