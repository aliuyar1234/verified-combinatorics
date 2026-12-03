namespace InducibilityP4.Seven.Actions

def slices (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (start,len)::tail => ((m >>> start) % (2^len)) + (slices m tail <<< len)

-- Each run specifies consecutive source edge bits; the first run gives the lowest output bits.
def swapSlices : Nat → Nat → List (Nat × Nat)
  | 4, 0 => [(0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1)]
  | 4, 1 => [(1, 1), (0, 1), (2, 2), (5, 1), (4, 1)]
  | 4, 2 => [(0, 1), (3, 2), (1, 2), (5, 1)]
  | 5, 0 => [(0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (7, 1), (6, 1), (8, 2)]
  | 5, 1 => [(1, 1), (0, 1), (2, 2), (5, 1), (4, 1), (6, 1), (8, 1), (7, 1), (9, 1)]
  | 5, 2 => [(0, 1), (3, 2), (1, 2), (5, 3), (9, 1), (8, 1)]
  | 5, 3 => [(0, 3), (6, 3), (3, 3), (9, 1)]
  | 6, 0 => [(0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (7, 1), (6, 1), (8, 2), (11, 1), (10, 1), (12, 3)]
  | 6, 1 => [(1, 1), (0, 1), (2, 2), (5, 1), (4, 1), (6, 1), (8, 1), (7, 1), (9, 2), (12, 1), (11, 1), (13, 2)]
  | 6, 2 => [(0, 1), (3, 2), (1, 2), (5, 3), (9, 1), (8, 1), (10, 2), (13, 1), (12, 1), (14, 1)]
  | 6, 3 => [(0, 3), (6, 3), (3, 3), (9, 4), (14, 1), (13, 1)]
  | 6, 4 => [(0, 6), (10, 4), (6, 4), (14, 1)]
  | _, _ => []

/-- Reindex the upper-triangular bits after swapping neighboring vertices of a 4-, 5- or 6-vertex flag. -/
def swapMask (k i m : Nat) : Nat := slices m (swapSlices k i)

end InducibilityP4.Seven.Actions
