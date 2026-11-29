import AntimagicTrees.TreeRoot

namespace AntimagicTrees

/-- An arithmetic progression beginning at base+slope*s. Its last offset is stride*width*s. -/
structure Span where
  base : Nat
  slope : Nat
  width : Nat
  stride : Nat
  deriving DecidableEq, Repr

def Span.point (A : Span) (s j : Nat) := A.base + A.slope*s + A.stride*j

def Span.separated (A B : Span) : Prop :=
  (A.base < B.base ∧ A.slope+A.stride*A.width ≤ B.slope) ∨
  (B.base < A.base ∧ B.slope+B.stride*B.width ≤ A.slope) ∨
  (A.stride=2 ∧ B.stride=2 ∧ A.slope%2=0 ∧ B.slope%2=0 ∧ A.base%2 ≠ B.base%2)

instance {A B : Span} : Decidable (A.separated B) := by unfold Span.separated; infer_instance

private theorem before {A B : Span} {s i j : Nat}
    (h1 : A.base < B.base) (h2 : A.slope+A.stride*A.width ≤ B.slope)
    (hi : i ≤ A.width*s) : A.point s i < B.point s j := by
  have h3 := Nat.mul_le_mul_right s h2
  have h4 := Nat.mul_le_mul_left A.stride hi
  rw [Nat.add_mul, Nat.mul_assoc] at h3
  unfold Span.point
  omega

private theorem separated_ne {A B : Span} {s i j}
    (h : A.separated B) (hi : i ≤ A.width*s) (hj : j ≤ B.width*s) :
    A.point s i ≠ B.point s j := by
  rcases h with ⟨l,r⟩ | ⟨l,r⟩ | ⟨sa,sb,pa,pb,ne⟩
  · exact Nat.ne_of_lt (before l r hi)
  · exact Ne.symm (Nat.ne_of_lt (before l r hj))
  · intro e
    have parity (P : Span) (k : Nat) (hs : P.slope%2=0) (st : P.stride=2) :
        P.point s k % 2 = P.base%2 := by
      simp [Span.point, Nat.add_mod, Nat.mul_mod, hs, st]
    have eq := congrArg (· % 2) e
    rw [parity A i pa sa, parity B j pb sb] at eq
    exact ne eq

structure PairRow where
  leftBase : Nat
  leftSlope : Nat
  rightBase : Nat
  rightSlope : Nat
  width : Nat
  deriving DecidableEq, Repr

def PairRow.left (R : PairRow) : Span := ⟨R.leftBase,R.leftSlope,R.width,1⟩
def PairRow.right (R : PairRow) : Span := ⟨R.rightBase,R.rightSlope,R.width,1⟩
def PairRow.diff (R : PairRow) : Span :=
  ⟨R.rightBase-R.leftBase,R.rightSlope-R.leftSlope-R.width,R.width,2⟩

def PairRow.pair (R : PairRow) (s j : Nat) :=
  (R.left.point s j, R.right.point s (R.width*s-j))

def PairRow.expand (R : PairRow) (s : Nat) :=
  (List.range (R.width*s+1)).map (R.pair s)

private theorem pair_difference {R : PairRow} {s j : Nat}
    (hb : R.leftBase ≤ R.rightBase) (hc : R.leftSlope+R.width ≤ R.rightSlope)
    (hj : j ≤ R.width*s) :
    (R.pair s j).2 - (R.pair s j).1 = R.diff.point s (R.width*s-j) := by
  have h : (R.rightSlope-R.leftSlope-R.width) + R.leftSlope + R.width = R.rightSlope := by omega
  have eq := congrArg (· * s) h
  simp only [Nat.add_mul] at eq
  simp [PairRow.pair, PairRow.left, PairRow.right, PairRow.diff, Span.point]
  omega

private def spanBound (A : Span) (base slope : Nat) :=
  A.base < base ∧ A.slope + A.stride*A.width ≤ slope

private instance {A : Span} {b l : Nat} : Decidable (spanBound A b l) := by
  unfold spanBound; infer_instance

private theorem point_bound {A : Span} {b l s j : Nat} (h : spanBound A b l)
    (hj : j ≤ A.width*s) : A.point s j < b+l*s := by
  exact before (B := ⟨b,l,0,1⟩) (j := 0) h.1 h.2 hj

/-- The checks on the two endpoints, the difference, and the optional hook are finite. -/
def rowOK (d m h : Nat) (R : PairRow) : Prop :=
  R.leftBase ≤ R.rightBase ∧ R.leftSlope+R.width ≤ R.rightSlope ∧
  d ≤ R.diff.base ∧ spanBound R.diff (d+m) 4 ∧
  spanBound R.left (2*m+h) 8 ∧ spanBound R.right (2*m+h) 8 ∧
  R.left.separated R.right ∧
  (h=0 ∨ (R.left.separated ⟨2*m-1,8,0,1⟩ ∧ R.right.separated ⟨2*m-1,8,0,1⟩))

instance {d m h R} : Decidable (rowOK d m h R) := by unfold rowOK; infer_instance

def rowsSeparate (A B : PairRow) :=
  A.left.separated B.left ∧ A.left.separated B.right ∧
  A.right.separated B.left ∧ A.right.separated B.right ∧ A.diff.separated B.diff

instance {A B} : Decidable (rowsSeparate A B) := by unfold rowsSeparate; infer_instance

/-- A Langford matching. Its numerical bounds and absence of duplicates imply exact coverage. -/
structure LangfordMatching (d t hook : Nat) where
  pairs : List (Nat × Nat)
  count : pairs.length = t
  positions : (pairs.flatMap fun (a,b) => [a,b]).Nodup
  differences : (pairs.map fun (a,b) => b-a).Nodup
  valid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < 2*t+hook ∧
    (hook=0 ∨ (p.1 ≠ 2*t-1 ∧ p.2 ≠ 2*t-1)) ∧ d ≤ p.2-p.1 ∧ p.2-p.1 < d+t

private theorem size_expand (rows : List PairRow) (s : Nat) :
    (rows.flatMap fun R => R.expand s).length =
      rows.length + (rows.map PairRow.width).sum*s := by
  induction rows with
  | nil => simp
  | cons R rs ih =>
    simp [PairRow.expand, List.flatMap_cons, Nat.add_mul] at *
    omega

private theorem expand_elim {R : PairRow} {s : Nat} {p} (hp : p ∈ R.expand s) :
    ∃ j, j ≤ R.width*s ∧ p = R.pair s j := by
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hp
  exact ⟨j,by simp at hj; omega,eq.symm⟩

private theorem endpoint_nodup (rows : List PairRow) (s : Nat)
    (own : ∀ R ∈ rows, R.left.separated R.right) (sep : rows.Pairwise rowsSeparate) :
    ((rows.flatMap fun R => R.expand s).flatMap fun (a,b) => [a,b]).Nodup := by
  rw [List.flatMap_assoc]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro R hR
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := expand_elim hp
      have he := separated_ne (s := s) (i := j) (j := R.width*s-j) (own R hR) hj (Nat.sub_le ..)
      simpa [PairRow.pair] using he
    · apply List.pairwise_map.mpr
      apply List.pairwise_lt_range.imp_of_mem
      intro i j hi hj lt a ha b hb e
      simp only [List.mem_range] at hi hj
      have h1 := separated_ne (s := s) (i := i) (j := R.width*s-j) (own R hR) (by change _ ≤ R.width*s; omega) (Nat.sub_le ..)
      have h2 := separated_ne (s := s) (i := j) (j := R.width*s-i) (own R hR) (by change _ ≤ R.width*s; omega) (Nat.sub_le ..)
      simp [PairRow.pair] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [PairRow.left,PairRow.right,Span.point] at * <;> omega
  · apply sep.imp
    intro A B hab x hx y hy e
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨q,hq,hn⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,hi,rfl⟩ := expand_elim hp
    obtain ⟨j,hj,rfl⟩ := expand_elim hq
    rcases hab with ⟨hll,hlr,hrl,hrr,_⟩
    simp [PairRow.pair] at hm hn
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
    · exact separated_ne hll hi hj e
    · exact separated_ne hlr hi (Nat.sub_le ..) e
    · exact separated_ne hrl (Nat.sub_le ..) hj e
    · exact separated_ne hrr (Nat.sub_le ..) (Nat.sub_le ..) e

private theorem diff_nodup (rows : List PairRow) (s d m h : Nat)
    (own : ∀ R ∈ rows, rowOK d m h R) (sep : rows.Pairwise rowsSeparate) :
    ((rows.flatMap fun R => R.expand s).map fun (a,b) => b-a).Nodup := by
  rw [List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro R hR
    unfold PairRow.expand
    rw [List.map_map]
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj hlt e
    simp only [List.mem_range] at hi hj
    have ok := own R hR
    change (R.pair s i).2 - (R.pair s i).1 = (R.pair s j).2 - (R.pair s j).1 at e
    rw [pair_difference ok.1 ok.2.1 (by omega), pair_difference ok.1 ok.2.1 (by omega)] at e
    simp [PairRow.diff,Span.point] at e
    omega
  · apply sep.imp_of_mem
    intro A B hA hB hab x hx y hy e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,hi,rfl⟩ := expand_elim hp
    obtain ⟨j,hj,rfl⟩ := expand_elim hq
    change (A.pair s i).2 - (A.pair s i).1 = (B.pair s j).2 - (B.pair s j).1 at e
    have a := own A hA
    have b := own B hB
    rw [pair_difference a.1 a.2.1 hi,pair_difference b.1 b.2.1 hj] at e
    exact separated_ne hab.2.2.2.2 (Nat.sub_le ..) (Nat.sub_le ..) e

/-- A single checked row table builds a matching for every nonnegative expansion size. -/
def expandLangford (d m h : Nat) (rows : List PairRow) (hd : 0 < d) (hm : 0 < m)
    (len : rows.length = m) (wide : (rows.map PairRow.width).sum = 4)
    (ok : ∀ R ∈ rows, rowOK d m h R) (sep : rows.Pairwise rowsSeparate) (s : Nat) :
    LangfordMatching d (m+4*s) h where
  pairs := rows.flatMap fun R => R.expand s
  count := by rw [size_expand,len,wide]
  positions := endpoint_nodup rows s (fun R hr => (ok R hr).2.2.2.2.2.2.1) sep
  differences := diff_nodup rows s d m h ok sep
  valid := by
    intro p hp
    obtain ⟨R,hr,he⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,hj,rfl⟩ := expand_elim he
    rcases ok R hr with ⟨l0,ls,dlow,dhi,_,rhi,_,hole⟩
    have eq := pair_difference l0 ls hj
    have bound := point_bound (s := s) (j := R.width*s-j) dhi (Nat.sub_le ..)
    have high := point_bound (s := s) (j := R.width*s-j) rhi (Nat.sub_le ..)
    have low : d ≤ R.diff.point s (R.width*s-j) := by unfold Span.point; omega
    change R.left.point s j < R.right.point s (R.width*s-j) ∧ _
    change R.right.point s (R.width*s-j) - R.left.point s j = _ at eq
    refine ⟨by omega,by change R.right.point s (R.width*s-j) < _; omega,?_,by change d ≤ R.right.point s (R.width*s-j)-R.left.point s j; omega,
      by change R.right.point s (R.width*s-j)-R.left.point s j < _; omega⟩
    rcases hole with hh | ⟨hl,hr⟩
    · exact Or.inl hh
    · have e : (Span.mk (2*m-1) 8 0 1).point s 0 = 2*(m+4*s)-1 := by simp [Span.point]; omega
      exact Or.inr ⟨e ▸ separated_ne (j := 0) hl hj (Nat.zero_le _),
        e ▸ separated_ne (j := 0) hr (Nat.sub_le ..) (Nat.zero_le _)⟩

end AntimagicTrees
