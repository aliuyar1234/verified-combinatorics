import AntimagicTrees.Langford
import AntimagicTrees.TreeRoot

namespace AntimagicTrees

abbrev IndexTriple := Nat × Nat × Nat

def tripleIndices (p : IndexTriple) := [p.1, p.2.1, p.2.2]

def admissible (q : Nat) (p : IndexTriple) : Bool :=
  let (i,j,k) := p
  decide (0 < i ∧ i < j ∧ j < k ∧ 2*k < q ∧ (i+j=k ∨ i+j+k=q))

def twins (q : Nat) (p : IndexTriple) : List Nat × List Nat :=
  let (i,j,k) := p
  if i+j=k then ([i,j,q-k],[q-i,q-j,k]) else ([i,j,k],[q-i,q-j,q-k])

theorem twin_zero_sums {q : Nat} {p : IndexTriple} (h : admissible q p = true) :
    ((twins q p).1.sum % q = 0) ∧ ((twins q p).2.sum % q = 0) ∧
    ((twins q p).1 ++ (twins q p).2).Nodup := by
  obtain ⟨i,j,k⟩ := p
  simp [admissible] at h
  by_cases eq : i+j=k
  · have e1 : i+(j+(q-k))=q := by omega
    have e2 : q-i+(q-j+k)=q+q := by omega
    simp [twins,eq,List.nodup_cons,e1,e2]
    omega
  · have es : i+(j+k)=q := by omega
    have e2 : q-i+(q-j+(q-k))=q+q := by omega
    simp [twins,eq,List.nodup_cons,es,e2]
    omega

inductive ResidualShape where
  | fromThree | fromFour | fromFive | twoAndFromSeven
  deriving DecidableEq, Repr

def ResidualShape.contains (sh : ResidualShape) (i : Nat) : Bool :=
  match sh with
  | .fromThree => 3 ≤ i
  | .fromFour => 4 ≤ i
  | .fromFive => 5 ≤ i
  | .twoAndFromSeven => i = 2 ∨ 7 ≤ i

def groundIndices (q : Nat) (sh : ResidualShape) : List Nat :=
  (((List.range ((q-1)/2)).map (·+1)).filter sh.contains)

def maximumPacking (q : Nat) (sh : ResidualShape) (ts : List IndexTriple) : Prop :=
  ts.length = (groundIndices q sh).length/3 ∧
  (ts.flatMap tripleIndices).Nodup ∧
  ts.all (fun t => admissible q t && (tripleIndices t).all sh.contains) = true

instance {q sh ts} : Decidable (maximumPacking q sh ts) := by
  unfold maximumPacking
  infer_instance

def freshIndices (mask : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => !mask.testBit x && freshIndices (mask ||| 2^x) xs

private theorem fresh_nodup (xs : List Nat) (mask : Nat) (hi : freshIndices mask xs = true) :
    xs.Nodup ∧ ∀ y ∈ xs, mask.testBit y = false := by
  induction xs generalizing mask with
  | nil => simp
  | cons x xs ih =>
    simp [freshIndices] at hi
    obtain ⟨nd,bits⟩ := ih _ hi.2
    constructor
    · refine List.nodup_cons.mpr ⟨?_,nd⟩
      intro hx
      have bad := bits x hx
      simp [Nat.testBit_or] at bad
    · intro y hy
      rcases List.mem_cons.mp hy with eq | hy
      · exact eq ▸ hi.1
      · have hb := bits y hy
        simp [Nat.testBit_or] at hb
        exact hb.1

/-- A bit mask records each encountered index. The kernel checks that every bit was fresh. -/
theorem maximumPacking_of_mask {q : Nat} {sh : ResidualShape} {ts : List IndexTriple}
    (size : ts.length = (groundIndices q sh).length/3)
    (distinct : freshIndices 0 (ts.flatMap tripleIndices) = true)
    (valid : ts.all (fun t => admissible q t && (tripleIndices t).all sh.contains) = true) :
    maximumPacking q sh ts := ⟨size,(fresh_nodup _ _ distinct).1,valid⟩

/-- For any perfect Langford sequence, shifting both positions gives type-B triples. -/
def langfordTriple {d t} (P : PerfectLangford d t) (i : Fin t) : IndexTriple :=
  (P.right i-P.left i, d+t+P.left i, d+t+P.right i)

theorem langfordTriple_admissible {d t q} (P : PerfectLangford d t)
    (hwindow : 2*(d+3*t-1) < q) (i : Fin t) :
    admissible q (langfordTriple P i) = true := by
  have diffBound : P.right i-P.left i < d+t := by
    -- The difference list already contains every entry in the target interval.
    -- Bound this individual entry by comparing the full finite lists.
    let pick (j : Fin t) : Fin t := Classical.choose (P.differences (d+j.val) (by omega)
      (by have := j.isLt; omega))
    have hp (j : Fin t) : P.right (pick j)-P.left (pick j) = d+j.val :=
      Classical.choose_spec (P.differences (d+j.val) (by omega) (by have := j.isLt; omega))
    have hx : ∀ a b, pick a = pick b → a = b := by
      intro a b e
      have h1 := hp a
      rw [e,hp b] at h1
      exact Fin.ext (by omega)
    have perm : ((List.finRange t).map pick).Perm (List.finRange t) :=
      perm_of_subset_length (List.pairwise_map.mpr ((List.nodup_finRange t).imp
        (fun h e => h (hx _ _ e)))) (fun j _ => List.mem_finRange j) (by simp)
    obtain ⟨j,_,hj⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange i))
    have h := hp j
    rw [hj] at h
    have := j.isLt
    omega
  obtain ⟨hlt,hub⟩ := P.bounds i
  simp [admissible,langfordTriple]
  omega

end AntimagicTrees
