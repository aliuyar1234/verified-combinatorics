import GracefulTrees.ShortMiddle

namespace GracefulTrees.Lobster

/-- A block lists its spine vertices in order, starting at the old end.
Each integer in a cell is the number of leaves on one off-spine head. -/
abbrev Block := List (List Nat)

/-- The spine comes first in the numbering, then each head followed by its leaves.
Entry i of this list is the parent of vertex i+1. -/
def parents (w : Block) : List Nat :=
  w.zipIdx.foldl (fun ps (cell, spine) =>
    cell.foldl (fun ps leaves => ps ++ [spine] ++ List.replicate leaves (ps.length+1)) ps)
    (List.range (w.length-1))

def pattern (w : Block) : RootedPattern where
  size := (parents w).length
  root := Fin.ofNat _ (w.length-1)
  edge := fun i => (Fin.ofNat _ ((parents w)[i.val]), i.succ)

/-- The new block is the outer component of the cut construction. Its first
spine vertex connects to the old tip, and its last becomes the new tip. -/
abbrev attach (P : RootedPattern) (w : Block) := (pattern w).bridge P 0 P.root

/-- A local certificate with the exit oriented into the low band. -/
structure Step (w : Block) (src dst : Nat) where
  zero : Fin ((pattern w).size+1)
  lab : RootedLabeling {pattern w with root := zero}
  cut : Fin ((pattern w).size+1)
  cross : CrossesCut lab cut.val
  entry : (lab.label 0).val + src = cut.val ∨ (lab.label 0).val = cut.val+1+src
  exitLow : (lab.label (pattern w).root).val ≤ cut.val
  exitRank : (lab.label (pattern w).root).val = dst

theorem Step.apply {w src dst P} (s : Step w src dst)
    (old : PrescribedVertex P P.root src) :
    PrescribedVertex (attach P w) (attach P w).root dst := by
  have lim : src ≤ P.size := by
    obtain ⟨_,G,h⟩ := old
    have b : (G.label P.root).val < P.size+1 := (G.label P.root).isLt
    omega
  obtain ⟨z,G,value⟩ : PrescribedVertex P P.root
      (if (s.lab.label 0).val ≤ s.cut.val then P.size-src else src) := by
    split <;> first | exact old.complement | exact old
  have link : absDiff (if (s.lab.label 0).val ≤ s.cut.val then (s.lab.label 0).val
      else (s.lab.label 0).val+P.size+1) (s.cut.val+1+(G.label P.root).val) = P.size+1 := by
    rw [value]
    rcases s.entry with lo | hi <;> unfold absDiff <;> (repeat' split) <;> omega
  let L := s.lab.bridge G s.cut s.cross 0 P.root link
  refine ⟨_,L,?_⟩
  change (L.label ((pattern w).root.castAdd (P.size+1))).val = dst
  rw [RootedLabeling.bridge_left_val, ite_eq_left s.exitLow, s.exitRank]

/-- Read the blocks from the left leaf. The recursion visits the tail first,
so the last attached block is stored at the head of the list. -/
def chain : List Block → RootedPattern
  | [] => junctionPath 0 0
  | w :: ws => attach (chain ws) w

inductive Run : List Block → Nat → Prop where
  | start : Run [] 0
  | step {ws w r s} : Run ws r → Step w r s → Run (w :: ws) s

theorem Run.sound {ws r} (run : Run ws r) : PrescribedVertex (chain ws) (chain ws).root r := by
  induction run with
  | start =>
    let L : RootedLabeling (junctionPath 0 0) :=
      ⟨id, fun _ _ e => e, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    exact ⟨_,L,rfl⟩
  | step _ s ih => exact s.apply ih

/-- Append the right leaf to a run ending at rank zero. -/
theorem graceful_run {n ws} {T : FinTree n} (run : Run ws 0)
    (h : RealizesPattern T (chain ws).addLeaf) : IsGraceful T := by
  obtain ⟨z,F,tip⟩ := run.sound
  have hz : (chain ws).root = z := F.inj _ _ ((Fin.ext tip).trans F.zero.symm)
  subst z
  exact graceful_of_realizesPattern F.addLeaf h

/-- Numeric certificates for the finite part of the automaton. -/
structure Row where
  word : Block
  src : Nat
  dst : Nat
  cut : Nat
  values : List Nat

private def Row.label (r : Row) (i : Fin ((pattern r.word).size+1)) :
    Fin ((pattern r.word).size+1) := Fin.ofNat _ (r.values[i.val]?.getD 0)

private def Row.zero (r : Row) : Fin ((pattern r.word).size+1) := Fin.ofNat _ (r.values.idxOf 0)

def Row.Valid (r : Row) : Prop :=
  let P := pattern r.word
  let f := r.label
  let weight := fun i => edgeWeight (fun v => (f v).val) (P.edge i)
  (∀ i j, f i = f j → i = j) ∧ f r.zero = 0 ∧ (∀ i, 0 < weight i) ∧
  (∀ i j, weight i = weight j → i = j) ∧ r.cut < P.size+1 ∧
  (∀ i, let p := P.edge i
        ((f p.1).val ≤ r.cut ∧ r.cut < (f p.2).val) ∨
        ((f p.2).val ≤ r.cut ∧ r.cut < (f p.1).val)) ∧
  ((f 0).val+r.src = r.cut ∨ (f 0).val = r.cut+1+r.src) ∧
  (f P.root).val ≤ r.cut ∧ (f P.root).val = r.dst

instance (r : Row) : Decidable r.Valid := by unfold Row.Valid; infer_instance

def Row.step (r : Row) (h : r.Valid) : Step r.word r.src r.dst := by
  obtain ⟨inj,z,pos,sep,b,c,en,lo,ex⟩ := h
  exact ⟨r.zero, ⟨r.label,inj,z,pos,sep⟩, ⟨r.cut,b⟩,c,en,lo,ex⟩

end GracefulTrees.Lobster
