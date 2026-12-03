import InducibilityP4.SevenSemantic
import InducibilityP4.SevenActionChecksBits
import InducibilityP4.CanonKernel

namespace InducibilityP4.Seven
open Flags

/-- Summing any list of joint changes of flag indices yields another Gram matrix.
A complement action uses the same changed index on each side of the product. -/
theorem SquareData.action_gram (s : SquareData) (valid : s.Valid)
    (actions : List (Fin s.flags → Fin s.flags)) (decode : Diagram → Option (Fin s.flags))
    (left right : Diagram) :
    total (actions.flatMap (fun g => s.features (fun d => (decode d).map g)))
        (fun f => f left * f right) =
      match decode left, decode right with
      | some i, some j => total actions (fun g => s.gram.entry (g i).val (g j).val)
      | _, _ => 0 := by
  induction actions with
  | nil => cases decode left <;> cases decode right <;> rfl
  | cons g gs ih =>
    rw [List.flatMap_cons]
    have append (u v : List (Diagram → Int)) :
        total (u++v) (fun f => f left * f right) =
          total u (fun f => f left * f right) + total v (fun f => f left * f right) := by
      simp [total]
    rw [append, s.eval_features valid, ih]
    cases hl : decode left <;> cases hr : decode right <;> simp [total]

namespace Actions

/-- The upper triangular entries in the order used by the host catalogue. -/
def edges (k : Nat) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun j =>
    ((List.finRange k).filter (· < j)).map (fun i => (i, j))

def slot (i j : Nat) := j * (j - 1) / 2 + i

/-- Each distinct pair of indices can be read back from its bit position. -/
def Layout (k width : Nat) : Prop :=
  ∀ i j : Fin k, i < j →
    slot i.val j.val < width ∧ (edges k)[slot i.val j.val]? = some (i,j)

instance (k w) : Decidable (Layout k w) := inferInstanceAs (Decidable (∀ _ _, _ → _ ∧ _))

private theorem at_bit (k w : Nat) (c : Layout k w) (G : FinGraph k) :
    ∃ m : Fin (2^w), Canon.graph k m.val = G := by
  let bits (i : Fin w) := ((edges k)[i.val]?).any fun e => G.adj e.1 e.2
  let raw := BitVec.ofBoolListLE (List.ofFn bits)
  let m : Fin (2^w) := (raw.cast (List.length_ofFn (f := bits))).toFin
  have bit (i : Fin w) : m.val.testBit i.val = bits i := by
    change (raw.cast _).getLsbD i.val = _
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
    simp [List.getD, i.isLt]
  let H := Canon.graph k m.val
  have upper (i j : Fin k) (h : i < j) : H.adj i j = G.adj i j := by
    obtain ⟨hw,hij⟩ := c i j h
    have e := bit ⟨slot i.val j.val, hw⟩
    simp only [bits, hij, Option.any_some] at e
    have ne : i ≠ j := by intro e; subst j; exact Nat.lt_irrefl _ h
    have neq : (i != j) = true := bne_iff_ne.mpr ne
    simpa [H, Canon.graph, neq, Nat.max_eq_right (Nat.le_of_lt h),
      Nat.min_eq_left (Nat.le_of_lt h), slot] using e
  have he : H.adj = G.adj := by
    funext i j
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact upper i j h
    · have ij : i = j := Fin.ext h
      subst j
      rw [H.irrefl, G.irrefl]
    · rw [H.symm, G.symm i j]
      exact upper j i h
  refine ⟨m, ?_⟩
  have ext {A B : FinGraph k} (h : A.adj = B.adj) : A = B := by
    cases A; cases B; cases h; rfl
  exact ext he

/-- Lookup terminology keeps the mask checks independent of the vertex type. -/
def tag (b : Book) (t : Nat) (adj : α → α → Bool) (R L : List α) :=
  b.tag t (flagCode adj (R ++ L))

def rootBits (adj : α → α → Bool) (R : List α) := flagCode adj R

def roots (t r : Nat) := (List.finRange (t+r)).take t
def arm (t r : Nat) := (List.finRange (t+r)).drop t

/-- Generator numbers below t-1 swap consecutive roots. Number t-1 complements
all edges. A change of root labels can require different actions on different root graphs. -/
structure Tables where
  choose : Nat → Nat → Nat
  act : Nat → Nat → Nat
  allowed : Nat → Nat → Prop

/-- Tests on one flag at a time. The term laws only need columns reachable from the
same root graph. No compatibility condition is needed for the labels inside an arm. -/
structure Laws (b : Book) (t r width : Nat) (a : Tables) : Prop where
  layout : Layout (t+r) width
  allowed : ∀ m : Fin (2^width),
    let adj := (Canon.graph (t+r) m.val).adj
    a.allowed (rootBits adj (roots t r)) (tag b t adj (roots t r) (arm t r))
  rootSwap : ∀ m : Fin (2^width), ∀ i : Fin (t-1),
    let adj := (Canon.graph (t+r) m.val).adj
    tag b t adj (swapAt i.val (roots t r)) (arm t r) =
      a.act (a.choose i.val (rootBits adj (roots t r))) (tag b t adj (roots t r) (arm t r))
  armSwap : ∀ m : Fin (2^width), ∀ i : Fin (r-1),
    let adj := (Canon.graph (t+r) m.val).adj
    tag b t adj (roots t r) (swapAt i.val (arm t r)) = tag b t adj (roots t r) (arm t r)
  complement : ∀ m : Fin (2^width),
    let G := Canon.graph (t+r) m.val
    tag b t G.complement.adj (roots t r) (arm t r) =
      a.act (a.choose (t-1) (rootBits G.adj (roots t r))) (tag b t G.adj (roots t r) (arm t r))
  preserve : ∀ (g s i j : Nat), g ≤ t-1 → a.allowed s i → a.allowed s j →
    b.term (a.act (a.choose g s) i) (a.act (a.choose g s) j) = b.term i j
  transpose : ∀ s i j, a.allowed s i → a.allowed s j → b.term i j = b.term j i


private theorem coordinates {n t r w : Nat} (layout : Layout (t+r) w)
    (G : FinGraph n) (R L : List (Fin n)) (hr : R.length = t) (hl : L.length = r) :
    ∃ (m : Fin (2^w)) (f : Fin (t+r) → Fin n),
      Canon.graph (t+r) m.val = G.pullback f ∧ (roots t r).map f = R ∧ (arm t r).map f = L ∧
      ((R ++ L).Nodup → ∀ i j, f i = f j → i = j) := by
  let xs := R ++ L
  have hx : xs.length = t+r := by simp [xs, hr, hl]
  let f (i : Fin (t+r)) := xs[i.val]'(by rw [hx]; exact i.isLt)
  have whole : (List.finRange (t+r)).map f = xs := by
    apply List.ext_getElem
    · simp [hx]
    · intro i hi hj
      simp [f]
  obtain ⟨m,hm⟩ := at_bit _ _ layout (G.pullback f)
  refine ⟨m,f,hm,?_,?_,?_⟩
  · rw [roots, List.map_take, whole]
    exact List.take_left' hr
  · rw [arm, List.map_drop, whole]
    exact List.drop_left' hr
  · intro nd i j e
    have hnd : xs.Nodup := nd
    exact Fin.ext (hnd.getElem_inj.mp e)

private theorem map_swap (f : α → β) (i) (xs : List α) :
    (swapAt i xs).map f = swapAt i (xs.map f) := (reorder_map f [i] xs).symm

private theorem tag_pull {n k} (G : FinGraph n) (f : Fin k → Fin n) (b : Book) (t)
    (R L : List (Fin k)) :
    tag b t (G.pullback f).adj R L = tag b t G.adj (R.map f) (L.map f) := by
  simp [tag, ← List.map_append, flagCode_map, FinGraph.pullback]

private theorem root_pull {n k} (G : FinGraph n) (f : Fin k → Fin n) (R : List (Fin k)) :
    rootBits (G.pullback f).adj R = rootBits G.adj (R.map f) :=
  (flagCode_map G.adj f R).symm

private theorem complement_pull {n k} (G : FinGraph n) (f : Fin k → Fin n)
    (hf : ∀ i j, f i = f j → i = j) :
    (G.pullback f).complement = G.complement.pullback f := by
  have he : (G.pullback f).complement.adj = (G.complement.pullback f).adj := by
    funext i j
    by_cases h : i = j
    · subst j; simp [FinGraph.irrefl]
    · have hij : f i ≠ f j := fun e => h (hf i j e)
      simp [FinGraph.complement, FinGraph.pullback, h, hij]
  have ext {A B : FinGraph k} (e : A.adj = B.adj) : A = B := by
    cases A; cases B; cases e; rfl
  exact ext he

variable {b : Book} {t r width : Nat} {a : Tables}

/-- The matrix action is chosen by the common roots. The two extensions are independent. -/
theorem Laws.allowed_flag (law : Laws b t r width a) (G : FinGraph n)
    (R L : List (Fin n)) (hr : R.length = t) (hl : L.length = r) :
    a.allowed (rootBits G.adj R) (tag b t G.adj R L) := by
  obtain ⟨m,f,hm,hR,hL,_⟩ := coordinates law.layout G R L hr hl
  have h := law.allowed m
  simpa only [hm, root_pull, tag_pull, hR, hL] using h

private theorem Laws.tag_root (law : Laws b t r width a) (G : FinGraph n)
    (R L : List (Fin n)) (hr : R.length = t) (hl : L.length = r) (i : Fin (t-1)) :
    tag b t G.adj (swapAt i.val R) L =
      a.act (a.choose i.val (rootBits G.adj R)) (tag b t G.adj R L) := by
  obtain ⟨m,f,hm,hR,hL,_⟩ := coordinates law.layout G R L hr hl
  have h := law.rootSwap m i
  simpa only [hm, root_pull, tag_pull, map_swap, hR, hL] using h

private theorem Laws.tag_arm (law : Laws b t r width a) (G : FinGraph n)
    (R L : List (Fin n)) (hr : R.length = t) (hl : L.length = r) (i : Fin (r-1)) :
    tag b t G.adj R (swapAt i.val L) = tag b t G.adj R L := by
  obtain ⟨m,f,hm,hR,hL,_⟩ := coordinates law.layout G R L hr hl
  simpa only [hm, tag_pull, map_swap, hR, hL] using law.armSwap m i

private theorem Laws.tag_complement (law : Laws b t r width a) (G : FinGraph n)
    (R L : List (Fin n)) (hr : R.length = t) (hl : L.length = r) (hn : (R++L).Nodup) :
    tag b t G.complement.adj R L =
      a.act (a.choose (t-1) (rootBits G.adj R)) (tag b t G.adj R L) := by
  obtain ⟨m,f,hm,hR,hL,hf⟩ := coordinates law.layout G R L hr hl
  simpa only [hm, complement_pull G f (hf hn), tag_pull, root_pull, hR, hL] using law.complement m

private theorem prefix_swap (p : List α) (x y : α) (s : List α) :
    swapAt p.length (p ++ x::y::s) = p ++ y::x::s := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [swapAt, ih]

/-- Adjacent swaps generate all changes in the order of a fixed vertex list. -/
theorem perm_invariant (f : List α → β) (k : Nat)
    (hs : ∀ l, l.length = k → ∀ i : Fin (k-1), f (swapAt i.val l) = f l)
    {x y : List α} (p : x.Perm y) (hx : x.length = k) : f x = f y := by
  have withPrefix (u v : List α) (h : u.Perm v) (pre : List α)
      (hl : (pre++u).length = k) : f (pre++u) = f (pre++v) := by
    induction h generalizing pre with
    | nil => rfl
    | cons z _ ih =>
      simpa only [List.append_assoc, List.singleton_append] using
        ih (pre++[z]) (by simpa only [List.append_assoc, List.singleton_append] using hl)
    | swap x y tail =>
      have hi : pre.length < k-1 := by simp [List.length_append] at hl; omega
      simpa only [prefix_swap] using (hs _ hl ⟨pre.length,hi⟩).symm
    | trans h1 _ ih1 ih2 =>
      exact (ih1 pre hl).trans (ih2 pre (by simpa [List.length_append, ← h1.length_eq] using hl))
  exact withPrefix _ _ p [] hx

theorem Laws.root_perm (law : Laws b t r width a) (G : FinGraph n)
    {R R' : List (Fin n)} (L A : List (Fin n)) (p : R.Perm R') (hr : R.length = t)
    (hl : L.length = r) (ha : A.length = r) :
    b.local t G.adj R L A = b.local t G.adj R' L A := by
  apply perm_invariant (fun s => b.local t G.adj s L A) t _ p hr
  intro s h i
  change b.term (tag _ _ _ _ _) (tag _ _ _ _ _) = b.term (tag _ _ _ _ _) (tag _ _ _ _ _)
  rw [law.tag_root G s L h hl i, law.tag_root G s A h ha i]
  exact law.preserve _ _ _ _ (Nat.le_of_lt i.isLt)
    (law.allowed_flag G s L h hl) (law.allowed_flag G s A h ha)

theorem Laws.arm_perm (law : Laws b t r width a) (G : FinGraph n)
    (R : List (Fin n)) {L L' : List (Fin n)} (p : L.Perm L') (hr : R.length = t)
    (hl : L.length = r) : tag b t G.adj R L = tag b t G.adj R L' :=
  perm_invariant _ r (fun s h i => law.tag_arm G R s hr h i) p hl

theorem Laws.local_perm (law : Laws b t r width a) (G : FinGraph n)
    {R R' L L' A A' : List (Fin n)} (p : R.Perm R') (q : L.Perm L') (s : A.Perm A')
    (hr : R.length = t) (hl : L.length = r) (ha : A.length = r) :
    b.local t G.adj R L A = b.local t G.adj R' L' A' := by
  rw [law.root_perm G L A p hr hl ha]
  change b.term (tag _ _ _ _ _) (tag _ _ _ _ _) = b.term (tag _ _ _ _ _) (tag _ _ _ _ _)
  rw [law.arm_perm G R' q (p.length_eq.symm.trans hr) hl,
    law.arm_perm G R' s (p.length_eq.symm.trans hr) ha]

theorem Laws.local_transpose (law : Laws b t r width a) (G : FinGraph n)
    (R L A : List (Fin n)) (hr : R.length = t) (hl : L.length = r) (ha : A.length = r) :
    b.local t G.adj R L A = b.local t G.adj R A L := by
  exact law.transpose _ _ _ (law.allowed_flag G R L hr hl) (law.allowed_flag G R A hr ha)

theorem Laws.local_complement (law : Laws b t r width a) (G : FinGraph n)
    (R L A : List (Fin n)) (hr : R.length = t) (hl : L.length = r) (ha : A.length = r)
    (hnL : (R++L).Nodup) (hnA : (R++A).Nodup) :
    b.local t G.complement.adj R L A = b.local t G.adj R L A := by
  change b.term (tag _ _ _ _ _) (tag _ _ _ _ _) = b.term (tag _ _ _ _ _) (tag _ _ _ _ _)
  rw [law.tag_complement G R L hr hl hnL, law.tag_complement G R A hr ha hnA]
  exact law.preserve _ _ _ _ (Nat.le_refl _) (law.allowed_flag G R L hr hl) (law.allowed_flag G R A hr ha)

private def bits : List Bool → Nat
  | [] => 0
  | x::xs => x.toNat + 2*bits xs

private theorem bits_append (x y : List Bool) :
    bits (x++y) = bits x + (bits y <<< x.length) := by
  induction x with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [List.cons_append, bits, List.length_cons, ih, Nat.shiftLeft_eq, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]

private def pairs (pre : List α) : List α → List (α × α)
  | [] => []
  | y::ys => pre.map (fun x => (x,y)) ++ pairs (pre++[y]) ys

private theorem code_bits (adj : α → α → Bool) (pre xs : List α) :
    flagBits adj pre xs = bits ((pairs pre xs).map (fun e => adj e.1 e.2)) := by
  have col (y : α) (l : List α) : columnBits adj y l = bits (l.map (adj · y)) := by
    induction l with
    | nil => rfl
    | cons x l ih => simpa only [columnBits, List.foldr_cons, List.map_cons, bits] using
        (congrArg (fun k => (adj x y).toNat + 2*k) ih)
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    simp [flagBits, pairs, List.map_map, Function.comp_def, bits_append, col, ih]

private def positions {k} (xs : List (Fin k)) : List Nat :=
  (pairs [] xs).map (fun e => slot (min e.1.val e.2.val) (max e.1.val e.2.val))

private def clean {k} (xs : List (Fin k)) := (pairs [] xs).all (fun e => e.1 != e.2) = true

private instance {k} (xs : List (Fin k)) : Decidable (clean xs) :=
  inferInstanceAs (Decidable (_ = true))

private def project (m : Nat) (p : List Nat) := bits (p.map m.testBit)

private theorem model_bits (m : Nat) (v : List (Fin k)) (h : clean v) :
    flagCode (Canon.graph k m).adj v = project m (positions v) := by
  rw [flagCode, code_bits]
  apply congrArg bits
  simp only [positions, List.map_map]
  apply List.map_congr_left
  intro e he
  simp [Canon.graph, (List.all_eq_true.mp h e he), slot]

private theorem bits_lt (l : List Bool) : bits l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp [bits, Nat.pow_succ] <;> omega

private theorem bits_flip (l : List Bool) : bits (l.map (!·)) = 2^l.length-1-bits l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have := bits_lt l
    cases b <;> simp [bits, Nat.pow_succ, ih] <;> omega

private theorem model_complement_bits (m : Nat) (v : List (Fin k)) (h : clean v) :
    flagCode (Canon.graph k m).complement.adj v =
      2^(positions v).length - 1 - project m (positions v) := by
  rw [flagCode, code_bits]
  unfold project
  rw [← List.length_map (f := m.testBit) (as := positions v), ←bits_flip]
  apply congrArg bits
  simp only [positions, List.map_map]
  apply List.map_congr_left
  intro e he
  have ne := List.all_eq_true.mp h e he
  have neq : e.1 ≠ e.2 := bne_iff_ne.mp ne
  simp [FinGraph.complement, Canon.graph, ne, neq, Function.comp_def, slot]

private theorem bit_low (m p : Nat) : (m.testBit p).toNat = (m >>> p) % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have ht := Nat.mod_lt (m / 2^p) (by decide : 0 < 2)
  by_cases he : m / 2^p % 2 = 1
  · simp [he]
  · have hz : m / 2^p % 2 = 0 := by omega
    simp [hz]

private theorem project_range (m s n : Nat) :
    project m (List.range' s n) = (m >>> s) % 2^n := by
  induction n generalizing s with
  | zero => simp only [List.range'_zero,project,List.map_nil,bits,Nat.pow_zero,Nat.mod_one]
  | succ n ih =>
    change bits ((List.range' s (n+1)).map _) = _
    rw [List.range'_succ]
    change (m.testBit s).toNat + 2*project m (List.range' (s+1) n) = _
    have pw : 2^(n+1) = 2*2^n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [ih, bit_low, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (m >>> s) 1, pw,
      Nat.mod_mul (a := 2) (b := 2^n) (x := m >>> s)]

private theorem slices_eq (m : Nat) (r : List (Nat × Nat)) :
    slices m r = project m (r.flatMap fun e => List.range' e.1 e.2) := by
  induction r with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨start,len⟩
    simp only [List.flatMap_cons, project, List.map_append, bits_append,
      List.length_map, List.length_range']
    change _ = project m (List.range' start len) + (_ <<< len)
    rw [project_range, slices, ih]
    rfl

private theorem base_bits {k w : Nat} (v : List (Fin k)) (m : Nat)
    (hc : clean v) (hp : positions v = List.range' 0 w) :
    flagCode (Canon.graph k m).adj v = m % 2^w := by
  simp [model_bits _ _ hc, hp, project_range]

private theorem flip_bits {k w : Nat} (v : List (Fin k)) (m : Nat)
    (hc : clean v) (hp : positions v = List.range' 0 w) :
    flagCode (Canon.graph k m).complement.adj v = 2^w - 1 - m % 2^w := by
  simp [model_complement_bits _ _ hc, hp, project_range]

private theorem swapped_bits {k : Nat} (v : List (Fin k)) (i m : Nat) (hc : clean v)
    (hp : positions v = (swapSlices k i).flatMap (fun e => List.range' e.1 e.2)) :
    flagCode (Canon.graph k m).adj v = swapMask k i m := by
  rw [model_bits _ _ hc, hp, swapMask, slices_eq]

theorem layout1 : Layout 4 6 := by decide +kernel

theorem base1 (m : Fin (2^6)) :
    flagCode (Canon.graph 4 m.val).adj ((roots 1 3) ++ (arm 1 3)) = m.val := by
  exact (base_bits _ _ (by decide +kernel) (w := 6) (by decide +kernel)).trans (Nat.mod_eq_of_lt m.isLt)

theorem root1 (m : Fin (2^6)) :
    rootBits (Canon.graph 4 m.val).adj (roots 1 3) = m.val % 2^0 :=
  base_bits _ _ (by decide +kernel) (by decide +kernel)

theorem flip1 (m : Fin (2^6)) :
    flagCode (Canon.graph 4 m.val).complement.adj ((roots 1 3) ++ (arm 1 3)) = 2^6 - 1 - m.val := by
  simpa only [Nat.mod_eq_of_lt m.isLt] using
    (flip_bits (w := 6) ((roots 1 3) ++ (arm 1 3)) m.val (by decide +kernel) (by decide +kernel))

theorem rswap1 (m : Fin (2^6)) (i : Fin (1-1)) :
    flagCode (Canon.graph 4 m.val).adj (swapAt i.val (roots 1 3) ++ (arm 1 3)) = swapMask 4 i.val m.val := by
  apply swapped_bits
  · decide +revert +kernel
  · decide +revert +kernel

theorem aswap1 (m : Fin (2^6)) (i : Fin (3-1)) :
    flagCode (Canon.graph 4 m.val).adj ((roots 1 3) ++ swapAt i.val (arm 1 3)) = swapMask 4 (1 + i.val) m.val := by
  apply swapped_bits
  · decide +revert +kernel
  · decide +revert +kernel

theorem layout3 : Layout 5 10 := by decide +kernel

theorem base3 (m : Fin (2^10)) :
    flagCode (Canon.graph 5 m.val).adj ((roots 3 2) ++ (arm 3 2)) = m.val := by
  exact (base_bits _ _ (by decide +kernel) (w := 10) (by decide +kernel)).trans (Nat.mod_eq_of_lt m.isLt)

theorem root3 (m : Fin (2^10)) :
    rootBits (Canon.graph 5 m.val).adj (roots 3 2) = m.val % 2^3 :=
  base_bits _ _ (by decide +kernel) (by decide +kernel)

theorem flip3 (m : Fin (2^10)) :
    flagCode (Canon.graph 5 m.val).complement.adj ((roots 3 2) ++ (arm 3 2)) = 2^10 - 1 - m.val := by
  simpa only [Nat.mod_eq_of_lt m.isLt] using
    (flip_bits (w := 10) ((roots 3 2) ++ (arm 3 2)) m.val (by decide +kernel) (by decide +kernel))

theorem rswap3 (m : Fin (2^10)) (i : Fin (3-1)) :
    flagCode (Canon.graph 5 m.val).adj (swapAt i.val (roots 3 2) ++ (arm 3 2)) = swapMask 5 i.val m.val := by
  apply swapped_bits
  · decide +revert +kernel
  · decide +revert +kernel

theorem aswap3 (m : Fin (2^10)) (i : Fin (2-1)) :
    flagCode (Canon.graph 5 m.val).adj ((roots 3 2) ++ swapAt i.val (arm 3 2)) = swapMask 5 (3 + i.val) m.val := by
  apply swapped_bits
  · decide +revert +kernel
  · decide +revert +kernel

theorem layout5 : Layout 6 15 := by decide +kernel

theorem base5 (m : Fin (2^15)) :
    flagCode (Canon.graph 6 m.val).adj ((roots 5 1) ++ (arm 5 1)) = m.val := by
  exact (base_bits _ _ (by decide +kernel) (w := 15) (by decide +kernel)).trans (Nat.mod_eq_of_lt m.isLt)

theorem root5 (m : Fin (2^15)) :
    rootBits (Canon.graph 6 m.val).adj (roots 5 1) = m.val % 2^10 :=
  base_bits _ _ (by decide +kernel) (by decide +kernel)

theorem flip5 (m : Fin (2^15)) :
    flagCode (Canon.graph 6 m.val).complement.adj ((roots 5 1) ++ (arm 5 1)) = 2^15 - 1 - m.val := by
  simpa only [Nat.mod_eq_of_lt m.isLt] using
    (flip_bits (w := 15) ((roots 5 1) ++ (arm 5 1)) m.val (by decide +kernel) (by decide +kernel))

theorem rswap5 (m : Fin (2^15)) (i : Fin (5-1)) :
    flagCode (Canon.graph 6 m.val).adj (swapAt i.val (roots 5 1) ++ (arm 5 1)) = swapMask 6 i.val m.val := by
  apply swapped_bits
  · decide +revert +kernel
  · decide +revert +kernel

theorem aswap5 (m : Fin (2^15)) (i : Fin (1-1)) :
    flagCode (Canon.graph 6 m.val).adj ((roots 5 1) ++ swapAt i.val (arm 5 1)) = swapMask 6 (5 + i.val) m.val := by
  apply swapped_bits
  · decide +revert +kernel
  · decide +revert +kernel

end Actions
end InducibilityP4.Seven
