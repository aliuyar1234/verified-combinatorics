import InducibilityP4.SevenGram

namespace InducibilityP4.Seven

/-- The edges in each column are read from the first vertex to the last preceding vertex. -/
def columnBits (adj : α → α → Bool) (y : α) (xs : List α) : Nat :=
  xs.foldr (fun x bits => (adj x y).toNat + 2*bits) 0

def flagBits (adj : α → α → Bool) (prior : List α) : List α → Nat
  | [] => 0
  | y::ys => columnBits adj y prior + (flagBits adj (prior++[y]) ys <<< prior.length)

def flagCode (adj : α → α → Bool) (xs : List α) : Nat := flagBits adj [] xs

private theorem columnBits_map (adj : β → β → Bool) (f : α → β) (xs : List α) (y : α) :
    columnBits adj (f y) (xs.map f) = columnBits (fun a b => adj (f a) (f b)) y xs := by
  induction xs <;> simp_all [columnBits]

private theorem flagBits_map (adj : β → β → Bool) (f : α → β) (xs prior : List α) :
    flagBits adj (prior.map f) (xs.map f) = flagBits (fun a b => adj (f a) (f b)) prior xs := by
  induction xs generalizing prior with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, flagBits, columnBits_map, List.length_map]
    rw [← ih (prior ++ [x])]
    simp

theorem flagCode_map (adj : β → β → Bool) (f : α → β) (xs : List α) :
    flagCode adj (xs.map f) = flagCode (fun a b => adj (f a) (f b)) xs :=
  flagBits_map adj f xs []

/-- Tables use the root size to select a family. Each flag tag encodes a block and a column. -/
structure Book where
  matrices : Array PackedMatrix
  tag : Nat → Nat → Nat

def Book.term (book : Book) (a b : Nat) : Int :=
  if a / 128 = b / 128 then
    (book.matrices[a / 128]?.getD ⟨0,#[]⟩).entry (a % 128) (b % 128)
  else 0

def Book.local (book : Book) (t : Nat) (adj : α → α → Bool) (R L A : List α) : Int :=
  book.term (book.tag t (flagCode adj (R ++ L))) (book.tag t (flagCode adj (R ++ A)))

theorem Book.local_map (book : Book) (t : Nat) (adj : β → β → Bool) (f : α → β)
    (R L A : List α) : book.local t adj (R.map f) (L.map f) (A.map f) =
    book.local t (fun x y => adj (f x) (f y)) R L A := by
  simp only [Book.local, ← List.map_append, flagCode_map]

end InducibilityP4.Seven
