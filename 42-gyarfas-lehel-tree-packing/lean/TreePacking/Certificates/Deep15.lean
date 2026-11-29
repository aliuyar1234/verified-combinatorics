import TreePacking.Certificates.Pair15

namespace TreePacking.Catalog.Data

structure TwoMoves where
  mask : Nat
  first : Move
  second : Move
deriving Inhabited

private def oneRest (w : TwoMoves) : Hosts := ⟨1,fun _ => ⟨15,w.mask,0⟩⟩
private def unrestricted11 (hs : Hosts) : Hosts := ⟨hs.size,fun j => {hs.get j with support:=0}⟩

private def twoTest (hs : Hosts) (i j : Nat) (w : TwoMoves) :=
  pairTest (oneRest w) i [w.first] &&
    rowTest 13 (trees15 13)[j]! 235 ((oneRest w).get 0) (unrestricted11 hs) (.single w.second)

def continuationBits (hs : Hosts) : List TwoMoves → Nat
  | [] => 0
  | w::ws => hostBits 235 (hs.get w.second.child) ||| continuationBits hs ws

def deepTest (hs : Hosts) (i j : Nat) (ws : List TwoMoves) := ws.all (twoTest hs i j)

private theorem chooseDeep {hs} (ws : List TwoMoves) (i : Fin 235)
    (h : (continuationBits hs ws).testBit i = true) :
    ∃ w ∈ ws, Allowed (hs.get w.second.child) i := by
  induction ws with
  | nil => simp [continuationBits] at h
  | cons w ws ih =>
    simp only [continuationBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨w,by simp,?_⟩
      by_cases z : (hs.get w.second.child).support=0
      · exact Or.inl z
      · exact Or.inr (by simpa [hostBits,z] using h)
    · obtain ⟨b,hb,a⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,a⟩

theorem twoMovesSound {T : Family 15} (I : Input T trees15) (hs : Hosts) (ws : List TwoMoves)
    (valid : deepTest hs (I.id 15) (I.id 13) ws=true)
    (bit : (continuationBits hs ws).testBit (I.id 11)=true)
    (children : ∀ j : Fin hs.size, Allowed (hs.get j) (I.id 11) → Can I 11 (hs.get j)) : PacksIntoKn T := by
  obtain ⟨w,wm,ok⟩ := chooseDeep ws (I.id 11) bit
  obtain ⟨top,small⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid w wm)
  apply finishPair I (oneRest w) [w.first] top
  · have h : (I.id 13).val < 1301 := (I.id 13).isLt
    simp [nextBits,hostBits,oneRest,Nat.testBit_two_pow_sub_one,h]
  · intro _ _
    have lower := (rowTest_sound (row:=.single w.second) small).1
    rw [getElem!_pos (trees15 13) (I.id 13).val (I.id 13).isLt] at lower
    exact applyMove I (k:=13) (by decide) lower.2 (children ⟨_,lower.1⟩ ok)

end TreePacking.Catalog.Data
