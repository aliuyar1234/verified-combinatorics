import GracefulTrees.LobsterFourTable

namespace GracefulTrees.Lobster

/-- Look up a verified transition by its shape and boundary ranks. -/
def allowed (w : Block) (a b : Nat) : Bool :=
  fourRows.any fun row => row.word == w && row.src == a && row.dst == b

private theorem hasStep {w a b} (h : allowed w a b = true) : Nonempty (Step w a b) := by
  obtain ⟨row,mem,e⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  rcases e with ⟨⟨rfl,rfl⟩,rfl⟩
  exact ⟨row.step (fourRows_valid mem)⟩

/-- Compute the four reachable ranks once per block. -/
def reachable : List Block → List (Fin 4)
  | [] => [0]
  | w :: ws =>
    let previous := reachable ws
    (List.finRange 4).filter fun b => previous.any fun a => allowed w a.val b.val

def reaches (ws : List Block) (b : Fin 4) : Bool := (reachable ws).contains b

theorem run_of_reaches {ws b} (h : reaches ws b = true) : Run ws b.val := by
  have mem := List.contains_iff_mem.mp h
  clear h
  induction ws generalizing b with
  | nil =>
    have hb : b = 0 := by simpa [reachable] using mem
    subst b
    exact .start
  | cons w ws ih =>
    obtain ⟨a,prev,edge⟩ := List.any_eq_true.mp (List.mem_filter.mp mem).2
    obtain ⟨step⟩ := hasStep edge
    exact .step (ih prev) step

theorem graceful_four_blocks {n ws} {T : FinTree n}
    (h : reaches ws 0 = true) (shape : RealizesPattern T (chain ws).addLeaf) : IsGraceful T :=
  graceful_run (run_of_reaches h) shape

/-- One spine vertex with two heads. Their order has no graph significance. -/
def pairCell (a b : Fin 4) : Block := [[min a.val b.val, max a.val b.val]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pairCell_allowed : ∀ a b : Fin 4, allowed (pairCell a b) a.val b.val = true := by
  decide +kernel

/-- Starting with rank zero, visit the ranks in reverse list order and end at b.
Each consecutive pair supplies the two off-spine head sizes of one vertex. -/
def pairedBlocks : List (Fin 4) → Fin 4 → List Block
  | [], b => [pairCell 0 b]
  | a :: xs, b => pairCell a b :: pairedBlocks xs a

theorem paired_run (xs : List (Fin 4)) (b : Fin 4) : Run (pairedBlocks xs b) b.val := by
  induction xs generalizing b with
  | nil =>
    obtain ⟨step⟩ := hasStep (pairCell_allowed 0 b)
    exact .step .start step
  | cons a xs ih =>
    obtain ⟨step⟩ := hasStep (pairCell_allowed a b)
    exact .step (ih a) step

/-- Any rank sequence with endpoints zero yields a graceful capped lobster.
Every internal spine vertex has degree four. -/
theorem graceful_paired_lobsters {n} {T : FinTree n} (xs : List (Fin 4))
    (shape : RealizesPattern T (chain (pairedBlocks xs 0)).addLeaf) : IsGraceful T :=
  graceful_run (paired_run xs 0) shape

/-- The full 15-symbol alphabet allowed at an internal degree-four spine vertex. -/
def alphabetFour : List (List Nat) :=
  [[], [0], [1], [2], [3], [0,0], [0,1], [0,2], [0,3],
   [1,1], [1,2], [1,3], [2,2], [2,3], [3,3]]

def spacedPair (cell : List Nat) : Block := [cell, [], [], cell]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem spaced_checks :
    alphabetFour.all (fun c => allowed (spacedPair c) 0 0) = true := by decide +kernel

theorem spaced_run (xs : List (List Nat)) (letters : ∀ c ∈ xs, c ∈ alphabetFour) :
    Run (xs.map spacedPair) 0 := by
  induction xs with
  | nil => exact .start
  | cons c cs ih =>
    obtain ⟨s⟩ := hasStep (List.all_eq_true.mp spaced_checks c (letters c List.mem_cons_self))
    exact .step (ih (fun x hx => letters x (List.mem_cons_of_mem _ hx))) s

/-- Replace each letter c of any degree-four word by c,bare,bare,c.
The replacements may be freely mixed and their number is unbounded. -/
theorem graceful_spaced_pairs {n} {T : FinTree n} (xs : List (List Nat))
    (letters : ∀ c ∈ xs, c ∈ alphabetFour)
    (shape : RealizesPattern T (chain (xs.map spacedPair)).addLeaf) : IsGraceful T :=
  graceful_run (spaced_run xs letters) shape

/-- Pair off successive cells, with a single cell at the left cap for odd lengths.
The input list is ordered from the right cap toward the left. -/
def groupPairs : List (List Nat) → List Block
  | [] => []
  | [a] => [[a]]
  | b :: a :: xs => [a,b] :: groupPairs xs

private def seedValues : List Nat → List Nat
  | [] => [0,1]
  | [0] => [0,2,1]
  | [1] => [0,2,1,3]
  | [2] => [0,4,1,3,2]
  | [3] => [0,4,1,2,3,5]
  | [0,0] => [0,3,2,1]
  | [0,1] => [0,4,2,1,3]
  | [0,2] => [0,5,4,1,3,2]
  | [0,3] => [0,6,4,1,2,3,5]
  | [1,1] => [0,5,2,1,3,4]
  | [1,2] => [0,6,3,5,1,4,2]
  | [1,3] => [0,7,2,1,5,4,3,6]
  | [2,2] => [0,7,3,4,6,1,5,2]
  | [2,3] => [0,8,2,3,4,1,6,5,7]
  | [3,3] => [0,9,2,4,6,1,7,5,3,8]
  | _ => []

private def seedLabel (c : List Nat) (i : Fin ((chain [[c]]).size+1)) :
    Fin ((chain [[c]]).size+1) := Fin.ofNat _ ((seedValues c)[i.val]?.getD 0)

private def SeedValid (c : List Nat) : Prop :=
  let P := chain [[c]]
  let f := seedLabel c
  let wt := fun i => edgeWeight (fun v => (f v).val) (P.edge i)
  (∀ i j, f i = f j → i = j) ∧ f P.root = 0 ∧ (∀ i, 0 < wt i) ∧
    (∀ i j, wt i = wt j → i = j)

private instance (c : List Nat) : Decidable (SeedValid c) := by unfold SeedValid; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem seeds : alphabetFour.all (fun c => decide (SeedValid c)) = true := by decide +kernel

/-- The singleton next to the left cap needs only a graceful labeling. Every
remaining pair must take rank zero back to zero. -/
def compatiblePairs : List (List Nat) → Bool
  | [] => true
  | [c] => alphabetFour.contains c
  | b :: a :: xs => allowed [a,b] 0 0 && compatiblePairs xs

private theorem pairTip : ∀ xs, compatiblePairs xs = true →
    PrescribedVertex (chain (groupPairs xs)) (chain (groupPairs xs)).root 0
  | [], _ => Run.start.sound
  | [c], h => by
    have hc : c ∈ alphabetFour := List.contains_iff_mem.mp h
    obtain ⟨inj,z,pos,sep⟩ := of_decide_eq_true (List.all_eq_true.mp seeds c hc)
    exact ⟨_,⟨seedLabel c,inj,z,pos,sep⟩,congrArg Fin.val z⟩
  | b :: a :: xs, h => by
    obtain ⟨edge,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s⟩ := hasStep edge
    exact s.apply (pairTip xs tail)

theorem graceful_compatible_pairs {n xs} {T : FinTree n} (ok : compatiblePairs xs = true)
    (shape : RealizesPattern T (chain (groupPairs xs)).addLeaf) : IsGraceful T := by
  obtain ⟨z,F,tip⟩ := pairTip xs ok
  have hz : (chain (groupPairs xs)).root = z := F.inj _ _ ((Fin.ext tip).trans F.zero.symm)
  subst z
  exact graceful_of_realizesPattern F.addLeaf shape

/-- Within any one of these alphabets the spine word is entirely unrestricted. -/
def freeAlphabets : List (List (List Nat)) :=
  [[[1],[0,1]], [[3],[0,3]], [[0,3],[2,2]], [[0,3],[3,3]], [[1,1],[3,3]],
   [[],[0],[0,0]], [[2],[0,1],[0,2]], [[0,1],[0,2],[1,2]], [[0,1],[1,1],[1,2]],
   [[0,1],[1,2],[1,3]], [[1,2],[1,3],[2,2]]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem free_checks : freeAlphabets.all (fun alphabet =>
    alphabet.all fun a => alphabetFour.contains a && alphabet.all fun b =>
      allowed [a,b] 0 0) = true := by decide +kernel

theorem graceful_free_alphabet {n} {T : FinTree n} (alphabet : List (List Nat))
    (ha : alphabet ∈ freeAlphabets) (xs : List (List Nat)) (letters : ∀ x ∈ xs, x ∈ alphabet)
    (shape : RealizesPattern T (chain (groupPairs xs)).addLeaf) : IsGraceful T := by
  have ok := List.all_eq_true.mp free_checks alphabet ha
  let rec parse : ∀ ys : List (List Nat), (∀ x ∈ ys, x ∈ alphabet) → compatiblePairs ys = true
    | [], _ => rfl
    | [a], h => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok a (h _ List.mem_cons_self))).1
    | b :: a :: ys, h => by
      have aok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok a (h _ (by simp)))).2
      exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp aok b (h _ (by simp)),
        parse ys (fun x hx => h x (by simp [hx]))⟩
  exact graceful_compatible_pairs (parse xs letters) shape

end GracefulTrees.Lobster
