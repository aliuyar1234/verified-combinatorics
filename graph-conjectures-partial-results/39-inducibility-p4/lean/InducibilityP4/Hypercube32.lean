import InducibilityP4.Blowup

namespace InducibilityP4.Hypercube32

/-- Squaring the 4-cube joins the pairs at Hamming distance one or two. -/
private def squareEdge (x y : Nat) : Bool :=
  let weight := (List.range 4).countP ((x ^^^ y).testBit ·)
  weight == 1 || weight == 2

private def transform (x : Nat) : Nat :=
  (if x.testBit 0 then 1 else 0) ^^^ (if x.testBit 1 then 10 else 0) ^^^
  (if x.testBit 2 then 7 else 0) ^^^ (if x.testBit 3 then 14 else 0)

private def crossEdge (x y : Nat) : Bool :=
  [0, 1, 5, 7, 8, 11].contains (transform x ^^^ y)

private def cubeAdj (a b : Fin 32) : Bool :=
  if a.val / 16 == b.val / 16 then squareEdge (a.val % 16) (b.val % 16)
  else if a.val < 16 then crossEdge a.val (b.val % 16)
  else crossEdge b.val (a.val % 16)

/-- Bit masks for the neighborhoods of the two 4-cube squares in the 32-vertex construction.
The low four bits of a vertex encode the cube coordinate. The high bit selects its copy.
Across copies, a vertex x in the first is adjacent to y in the second precisely when
f(x) xor (y mod 16) belongs to {0,1,5,7,8,11}, where f sends 1,2,4,8 to 1,10,7,14. -/
private def neighborhood : Nat → Nat
  | 0 => 0x9a3177e
  | 1 => 0x6532bbd
  | 2 => 0xac064ddb
  | 3 => 0x5c098ee7
  | 4 => 0x90c571e7
  | 5 => 0x60cab2db
  | 6 => 0x3560d4bd
  | 7 => 0x3a90e87e
  | 8 => 0xca607e17
  | 9 => 0xc590bd2b
  | 10 => 0x903adb4d
  | 11 => 0x6035e78e
  | 12 => 0x5306e771
  | 13 => 0xa309dbb2
  | 14 => 0x95cbdd4
  | 15 => 0x6ac7ee8
  | 16 => 0x177e281b
  | 17 => 0x2bbd1427
  | 18 => 0x4ddbd814
  | 19 => 0x8ee7e428
  | 20 => 0x71e74e82
  | 21 => 0xb2db8d41
  | 22 => 0xd4bd4172
  | 23 => 0xe87e82b1
  | 24 => 0x7e177241
  | 25 => 0xbd2bb182
  | 26 => 0xdb4d824e
  | 27 => 0xe78e418d
  | 28 => 0xe77114d8
  | 29 => 0xdbb228e4
  | 30 => 0xbdd41b28
  | 31 => 0x7ee82714
  | _ => 0

/-- The graph in §6.3 of Bartłomiej Kielak’s 2023 thesis, Generalizations of Turán-type problems. -/
def graph : FinGraph 32 where
  adj := cubeAdj
  irrefl := by decide
  symm := by decide


private def maskAdj (a b : Fin 32) : Bool := (neighborhood a).testBit b

private theorem graph_adj : ∀ a b, graph.adj a b = maskAdj a b := by decide

private def maskCount (row : Nat) : Nat :=
  FinGraph.sumFin (n := 32) (fun i => if row.testBit i then 1 else 0)

-- The census of one byte can be checked on all 256 arguments.
private def byteCount (x : Nat) : Nat :=
  let pairTotals := x - ((x >>> 1) &&& 0x55)
  let nibbleTotals := (pairTotals &&& 0x33) + ((pairTotals >>> 2) &&& 0x33)
  (nibbleTotals + (nibbleTotals >>> 4)) &&& 0x0f

private def bit (x i : Nat) : Nat := if x.testBit i then 1 else 0

set_option maxRecDepth 10000 in
private theorem byteCheck : ∀ x : Fin 256, byteCount x =
    bit x 0 + bit x 1 + bit x 2 + bit x 3 + bit x 4 + bit x 5 + bit x 6 + bit x 7 := by decide

private def blockCount (x k : Nat) : Nat := byteCount ((x >>> k) % 256)

private theorem blockCheck (x k : Nat) : blockCount x k =
    bit x (k + 0) + bit x (k + 1) + bit x (k + 2) + bit x (k + 3)
      + bit x (k + 4) + bit x (k + 5) + bit x (k + 6) + bit x (k + 7) := by
  have h := byteCheck ⟨(x >>> k) % (2^8), Nat.mod_lt _ (by decide)⟩
  simp only [bit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at h
  simpa [blockCount, bit] using h

/-- Count the admissible last vertices eight bits at a time. -/
private def pop32 (x : Nat) : Nat :=
  blockCount x 0 + blockCount x 8 + blockCount x 16 + blockCount x 24

private theorem pop32_eq (x : Nat) : pop32 x = maskCount x := by
  unfold pop32
  simp only [blockCheck]
  change _ = 0 + bit x 0 + bit x 1 + bit x 2 + bit x 3 + bit x 4 + bit x 5 + bit x 6 + bit x 7
      + bit x 8 + bit x 9 + bit x 10 + bit x 11 + bit x 12 + bit x 13 + bit x 14 + bit x 15
      + bit x 16 + bit x 17 + bit x 18 + bit x 19 + bit x 20 + bit x 21 + bit x 22 + bit x 23
      + bit x 24 + bit x 25 + bit x 26 + bit x 27 + bit x 28 + bit x 29 + bit x 30 + bit x 31
  simp [Nat.add_assoc]

private def completions (a b c : Fin 32) : Nat :=
  if maskAdj a b && maskAdj b c && !maskAdj a c then
    -- A valid last vertex meets c and avoids both a and b.
    let excluded := neighborhood a ||| neighborhood b
    let fromC := neighborhood c
    pop32 (fromC &&& (fromC ^^^ excluded))
  else 0

private theorem zeroSum : FinGraph.sumFin (n := 32) (fun _ => 0) = 0 := by decide

private theorem completions_eq (a b c : Fin 32) : completions a b c =
    FinGraph.sumFin (fun d => if graph.isPath4 a b c d then 1 else 0) := by
  unfold completions
  split
  next h =>
    rw [pop32_eq]
    apply congrArg FinGraph.sumFin
    funext d
    apply congrArg (fun p : Bool => if p then 1 else 0)
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, FinGraph.path_iff_edges, graph_adj]
    change ((maskAdj c d && (maskAdj c d ^^ (maskAdj a d || maskAdj b d))) = true) ↔ _
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hab, hbc⟩, hac⟩
    simp [hab, hbc, hac]
    cases maskAdj c d <;> cases maskAdj a d <;> cases maskAdj b d <;> decide
  next h =>
    rw [← zeroSum]
    apply congrArg FinGraph.sumFin
    funext d
    simp only [FinGraph.path_iff_edges, graph_adj]
    split
    · simp_all
    · rfl

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def startsAt (a : Fin 32) : Nat :=
  FinGraph.sumFin fun b => FinGraph.sumFin (completions a b)

private theorem startsAt_eq : ∀ a, startsAt a = 550 := by decide

/-- Every starting vertex extends to exactly 550 directed paths. -/
theorem p4DirectedCount : graph.p4DirectedCount = 17600 := by
  change FinGraph.sumFin (fun a => FinGraph.sumFin (fun b => FinGraph.sumFin (fun c =>
    FinGraph.sumFin (fun d => if graph.isPath4 a b c d then 1 else 0)))) = _
  simp only [← completions_eq]
  change FinGraph.sumFin startsAt = _
  have h : startsAt = fun _ => 550 := funext startsAt_eq
  rw [h]
  decide

end InducibilityP4.Hypercube32
