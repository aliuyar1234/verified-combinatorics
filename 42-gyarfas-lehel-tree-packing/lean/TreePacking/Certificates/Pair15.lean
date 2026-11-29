import TreePacking.Certificates.Lower15

namespace TreePacking.Catalog.Data

def root15 : Host := ⟨15,6740140935586185719003103271530575544036230330280485239233408155648,0⟩

-- The neutral support flag permits checking one map independently of whether
-- its residual covers every possible next tree.
private def neutral (hs : Hosts) : Hosts := ⟨hs.size,fun j => { hs.get j with support := 0 }⟩

def pairTest (hs : Hosts) (i : Nat) (ws : List Move) :=
  ws.all fun w => rowTest 15 (trees15 15)[i]! 1301 root15 (neutral hs) (.single w)

def nextBits (hs : Hosts) : List Move → Nat
  | [] => 0
  | w::ws => hostBits 1301 (hs.get w.child) ||| nextBits hs ws

private theorem chooseMove {hs : Hosts} (ws : List Move) (j : Fin 1301)
    (bit : (nextBits hs ws).testBit j = true) : ∃ w ∈ ws, Allowed (hs.get w.child) j := by
  induction ws with
  | nil => simp [nextBits] at bit
  | cons w ws ih =>
    simp only [nextBits,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with h | h
    · refine ⟨w,by simp,?_⟩
      by_cases zero : (hs.get w.child).support = 0
      · exact Or.inl zero
      · exact Or.inr (by simpa [hostBits,zero] using h)
    · obtain ⟨z,hz,a⟩ := ih h
      exact ⟨z,List.mem_cons_of_mem _ hz,a⟩

theorem finishPair {T : Family 15} (I : Input T trees15) (hs : Hosts) (ws : List Move)
    (check : pairTest hs (I.id 15) ws = true)
    (allowed : (nextBits hs ws).testBit (I.id 13) = true)
    (children : ∀ j : Fin hs.size, Allowed (hs.get j) (I.id 13) → Can I 13 (hs.get j)) :
    PacksIntoKn T := by
  obtain ⟨w,hw,ok⟩ := chooseMove ws (I.id 13) allowed
  have test := List.all_eq_true.mp check w hw
  have good := (rowTest_sound (row := .single w) test).1
  rw [getElem!_pos (trees15 15) (I.id 15).val (I.id 15).isLt] at good
  obtain ⟨l⟩ := applyMove I (k:=15) (s:=root15) (by decide) good.2 (children ⟨w.child,good.1⟩ ok)
  obtain ⟨r⟩ := lower14 I
  obtain ⟨p⟩ := combine (m := 15) (h := 6740140935586185719003103271530575554177976749173249900908216352766) (color := 6740140935586185719003103271530575544036230330280485239233408155648) l r
    id (fun x => 13-x) (by decide) (by decide) (by decide) (by decide)
  exact finish p (by decide)

end TreePacking.Catalog.Data
