import CaccettaHaggkvist.Batch6

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem digitBound {a b B k : Nat} (ha : a < B) (hb : b < k) :
    a + B*b < B*k := by
  calc
    a+B*b < B+B*b := Nat.add_lt_add_right ha _
    _ = B*(b+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ B*k := Nat.mul_le_mul_left B hb

def left3Key (m : Grid) : Nat := m 0 1 + 3*(m 0 2 + 3*(m 1 2 + 3*(0)))
private theorem left3Linear (p) : GridLinear (fun m => left3Key (reorderGrid p m)) :=
  linear_add (linear_entry (origin p 0) (origin p 1)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 2)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 2)) (linear_scale (linear_zero) 3)) 3)) 3)
theorem left3Bound (m : Grid) (h : ∀ i j, m i j < 3) : left3Key m < 32 := by
  exact Nat.lt_of_lt_of_le (digitBound (h 0 1) (digitBound (h 0 2) (digitBound (h 1 2) (by decide : 0 < 1)))) (by decide)
def right3Key (m : Grid) : Nat := m 3 4 + 3*(m 3 5 + 3*(m 4 5 + 3*(0)))
private theorem right3Linear (p) : GridLinear (fun m => right3Key (reorderGrid p m)) :=
  linear_add (linear_entry (origin p 3) (origin p 4)) (linear_scale (linear_add (linear_entry (origin p 3) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 4) (origin p 5)) (linear_scale (linear_zero) 3)) 3)) 3)
theorem right3Bound (m : Grid) (h : ∀ i j, m i j < 3) : right3Key m < 32 := by
  exact Nat.lt_of_lt_of_le (digitBound (h 3 4) (digitBound (h 3 5) (digitBound (h 4 5) (by decide : 0 < 1)))) (by decide)
def root2Key (m : Grid) : Nat := m 0 1 + 3*(0)
private theorem root2Linear (p) : GridLinear (fun m => root2Key (reorderGrid p m)) :=
  linear_add (linear_entry (origin p 0) (origin p 1)) (linear_scale (linear_zero) 3)
theorem root2Bound (m : Grid) (h : ∀ i j, m i j < 3) : root2Key m < 4 := by
  exact Nat.lt_of_lt_of_le (digitBound (h 0 1) (by decide : 0 < 1)) (by decide)
def left4Key (m : Grid) : Nat := m 0 1 + 3*(m 0 2 + 3*(m 0 3 + 3*(m 1 2 + 3*(m 1 3 + 3*(m 2 3 + 3*(0))))))
private theorem left4Linear (p) : GridLinear (fun m => left4Key (reorderGrid p m)) :=
  linear_add (linear_entry (origin p 0) (origin p 1)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 2)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 3)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 2)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 3)) (linear_scale (linear_add (linear_entry (origin p 2) (origin p 3)) (linear_scale (linear_zero) 3)) 3)) 3)) 3)) 3)) 3)
theorem left4Bound (m : Grid) (h : ∀ i j, m i j < 3) : left4Key m < 1024 := by
  exact Nat.lt_of_lt_of_le (digitBound (h 0 1) (digitBound (h 0 2) (digitBound (h 0 3) (digitBound (h 1 2) (digitBound (h 1 3) (digitBound (h 2 3) (by decide : 0 < 1))))))) (by decide)
def right4Key (m : Grid) : Nat := m 0 1 + 3*(m 0 4 + 3*(m 0 5 + 3*(m 1 4 + 3*(m 1 5 + 3*(m 4 5 + 3*(0))))))
private theorem right4Linear (p) : GridLinear (fun m => right4Key (reorderGrid p m)) :=
  linear_add (linear_entry (origin p 0) (origin p 1)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 4)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 4)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 4) (origin p 5)) (linear_scale (linear_zero) 3)) 3)) 3)) 3)) 3)) 3)
theorem right4Bound (m : Grid) (h : ∀ i j, m i j < 3) : right4Key m < 1024 := by
  exact Nat.lt_of_lt_of_le (digitBound (h 0 1) (digitBound (h 0 4) (digitBound (h 0 5) (digitBound (h 1 4) (digitBound (h 1 5) (digitBound (h 4 5) (by decide : 0 < 1))))))) (by decide)
def left5Key (m : Grid) : Nat := m 0 1 + 3*(m 0 2 + 3*(m 0 3 + 3*(m 0 4 + 3*(m 1 2 + 3*(m 1 3 + 3*(m 1 4 + 3*(m 2 3 + 3*(m 2 4 + 3*(m 3 4 + 3*(0))))))))))
private theorem left5Linear (p) : GridLinear (fun m => left5Key (reorderGrid p m)) :=
  linear_add (linear_entry (origin p 0) (origin p 1)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 2)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 3)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 4)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 2)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 3)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 4)) (linear_scale (linear_add (linear_entry (origin p 2) (origin p 3)) (linear_scale (linear_add (linear_entry (origin p 2) (origin p 4)) (linear_scale (linear_add (linear_entry (origin p 3) (origin p 4)) (linear_scale (linear_zero) 3)) 3)) 3)) 3)) 3)) 3)) 3)) 3)) 3)) 3)
theorem left5Bound (m : Grid) (h : ∀ i j, m i j < 3) : left5Key m < 65536 := by
  exact Nat.lt_of_lt_of_le (digitBound (h 0 1) (digitBound (h 0 2) (digitBound (h 0 3) (digitBound (h 0 4) (digitBound (h 1 2) (digitBound (h 1 3) (digitBound (h 1 4) (digitBound (h 2 3) (digitBound (h 2 4) (digitBound (h 3 4) (by decide : 0 < 1))))))))))) (by decide)
def right5Key (m : Grid) : Nat := m 0 1 + 3*(m 0 2 + 3*(m 0 3 + 3*(m 0 5 + 3*(m 1 2 + 3*(m 1 3 + 3*(m 1 5 + 3*(m 2 3 + 3*(m 2 5 + 3*(m 3 5 + 3*(0))))))))))
private theorem right5Linear (p) : GridLinear (fun m => right5Key (reorderGrid p m)) :=
  linear_add (linear_entry (origin p 0) (origin p 1)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 2)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 3)) (linear_scale (linear_add (linear_entry (origin p 0) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 2)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 3)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 2) (origin p 3)) (linear_scale (linear_add (linear_entry (origin p 2) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 3) (origin p 5)) (linear_scale (linear_zero) 3)) 3)) 3)) 3)) 3)) 3)) 3)) 3)) 3)) 3)
theorem right5Bound (m : Grid) (h : ∀ i j, m i j < 3) : right5Key m < 65536 := by
  exact Nat.lt_of_lt_of_le (digitBound (h 0 1) (digitBound (h 0 2) (digitBound (h 0 3) (digitBound (h 0 5) (digitBound (h 1 2) (digitBound (h 1 3) (digitBound (h 1 5) (digitBound (h 2 3) (digitBound (h 2 5) (digitBound (h 3 5) (by decide : 0 < 1))))))))))) (by decide)
def lastKey (m : Grid) : Nat := m 0 5 + 3*(m 1 5 + 3*(m 2 5 + 3*(m 3 5 + 3*(m 4 5 + 3*(0)))))
private theorem lastLinear (p) : GridLinear (fun m => lastKey (reorderGrid p m)) :=
  linear_add (linear_entry (origin p 0) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 1) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 2) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 3) (origin p 5)) (linear_scale (linear_add (linear_entry (origin p 4) (origin p 5)) (linear_scale (linear_zero) 3)) 3)) 3)) 3)) 3)
theorem lastBound (m : Grid) (h : ∀ i j, m i j < 3) : lastKey m < 256 := by
  exact Nat.lt_of_lt_of_le (digitBound (h 0 5) (digitBound (h 1 5) (digitBound (h 2 5) (digitBound (h 3 5) (digitBound (h 4 5) (by decide : 0 < 1)))))) (by decide)

def laneKey (m : Grid) : Nat := left3Key m + 32*(right3Key m + 32*(root2Key m + 4*(left4Key m + 1024*(right4Key m + 1024*(left5Key m + 65536*(right5Key m + 65536*(lastKey m + 256*(0))))))))
theorem laneLinear (p) : GridLinear (fun m => laneKey (reorderGrid p m)) :=
  linear_add (left3Linear p) (linear_scale (linear_add (right3Linear p) (linear_scale (linear_add (root2Linear p) (linear_scale (linear_add (left4Linear p) (linear_scale (linear_add (right4Linear p) (linear_scale (linear_add (left5Linear p) (linear_scale (linear_add (right5Linear p) (linear_scale (linear_add (lastLinear p) (linear_scale (linear_zero) 256)) 65536)) 65536)) 1024)) 1024)) 4)) 32)) 32)
def laneBase : Nat := 4722366482869645213696
theorem laneBound (m : Grid) (h : ∀ i j, m i j < 3) : laneKey m < laneBase := by
  exact (digitBound (left3Bound m h) (digitBound (right3Bound m h) (digitBound (root2Bound m h) (digitBound (left4Bound m h) (digitBound (right4Bound m h) (digitBound (left5Bound m h) (digitBound (right5Bound m h) (digitBound (lastBound m h) (by decide : 0 < 1)))))))))
def keysOfOrders (m : Grid) := evalBase laneBase (fun p => laneKey (reorderGrid p m)) 720
theorem keysLinear : GridLinear keysOfOrders := linear_evalBase laneLinear laneBase 720

end CaccettaHaggkvist.Canon6
