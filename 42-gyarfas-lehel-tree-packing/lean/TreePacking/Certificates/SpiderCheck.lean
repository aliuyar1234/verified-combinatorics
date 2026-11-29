import TreePacking.Certificates.Pair15
import TreePacking.LeafGate

namespace TreePacking.Catalog.Data

inductive Bridge where
  | direct (top : Move)
  | through (rest : Nat) (top next : Move)
deriving Inhabited

private def oneHost (r : Host) : Hosts := ⟨1,fun _ => r⟩

def bridgeTest (i j : Nat) : Bridge → Bool
  | .direct w => pairTest (oneHost (hosts13.get 0)) i [w]
  | .through rest w v =>
    pairTest (oneHost ⟨15,rest,0⟩) i [w] &&
    rowTest 13 (trees15 13)[j]! (trees15 11).size ⟨15,rest,0⟩ hosts11 (.single v)

theorem bridgeSound {T : Family 15} (I : Input T trees15) (b : Bridge)
    (ok : bridgeTest (I.id 15) (I.id 13) b = true) : PacksIntoKn T := by
  have full (r : Host) (z : r.support=0) (w : Move) :
      (nextBits (oneHost r) [w]).testBit (I.id 13) = true := by
    have h : (I.id 13).val < 1301 := (I.id 13).isLt
    simp [nextBits,hostBits,oneHost,z,Nat.testBit_two_pow_sub_one,h]
  cases b with
  | direct w =>
    exact finishPair I _ [w] ok (full _ rfl _) (fun _ _ => lower13 I)
  | through rest w v =>
    obtain ⟨up,down⟩ := Bool.and_eq_true_iff.mp ok
    apply finishPair I _ [w] up (full _ rfl _)
    intro j _
    apply checkedRow I (k:=13) (by decide) _ hosts11 (.single v) _ (lower11 I)
    have h := rowTest_sound down
    rw [getElem!_pos (trees15 13) (I.id 13).val (I.id 13).isLt] at h
    exact h

abbrev SpiderGate (k : Nat) (allowed : List Nat) (i : Nat) :=
  i ∈ allowed ∨ ∃ w, LeafGate.fourTest k (trees15 k)[i]! w = true

theorem gateBlock {k lo len} (allowed : List Nat) (ws : Array Nat)
    (ok : allBelow (fun d => allowed.contains (lo+d) ||
      LeafGate.fourTest k (trees15 k)[lo+d]! ws[d]!) len = true) :
    Segment (SpiderGate k allowed) lo len := by
  intro i
  have h := allBelow_spec ok i.isLt
  simp only [Bool.or_eq_true] at h
  rcases h with h|h
  · exact Or.inl (List.contains_iff_mem.mp h)
  · exact Or.inr ⟨_,h⟩

theorem smallLeafId {k} {g : FinGraph k} {ids} (i : Fin (trees15 k).size)
    (cp : Nonempty (Copy g (bitEdge (trees15 k)[i]))) (ht : g.IsTree)
    (large : 1<k) (small : g.leafCount ≤ 3) (h : SpiderGate k ids i) : i.val ∈ ids := by
  rcases h with h|⟨w,hw⟩
  · exact h
  · obtain ⟨c⟩ := cp
    rw [getElem!_pos (trees15 k) i.val i.isLt] at hw
    have := LeafGate.excludes large ht c hw
    omega

end TreePacking.Catalog.Data
