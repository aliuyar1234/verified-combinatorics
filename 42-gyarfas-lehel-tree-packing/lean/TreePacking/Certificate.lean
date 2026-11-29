import TreePacking.Layout

namespace TreePacking.Catalog

def sizes : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | k+2 => (k+2) :: sizes k

private theorem sizes_pos {k} (hk : 0 < k) : sizes k = [k] ++ sizes (k-2) := by
  cases k with
  | zero => omega
  | succ k => cases k <;> rfl

structure Masks where
  size : Nat
  lookup : Nat → Nat

instance : GetElem Masks Nat Nat (fun t i => i < t.size) where
  getElem t i _ := t.lookup i

abbrev Trees := Nat → Masks

structure Growth where
  index : Nat
  perm : Nat
deriving Inhabited

abbrev GrowthOK (k src parent dest perm : Nat) :=
  GoodMap (k+1) (k+1) (digit perm) ∧
  (∀ x y : Fin k, bitEdge src x y = true → bitEdge dest (digit perm x) (digit perm y) = true) ∧
  bitEdge dest (digit perm parent) (digit perm k) = true

theorem checkedGrowth {k src dest} (a : Fin k) {perm}
    (ok : GrowthOK k src a dest perm) :
    Nonempty (Transition k (bitEdge src) a (bitEdge dest)) := by
  let f (x : Fin (k+1)) : Fin (k+1) := ⟨digit perm x,ok.1.1 x⟩
  refine ⟨{ren := f, inj := fun x y he => ok.1.2 x y (congrArg Fin.val he),
           old := ok.2.1, newF := ok.2.2, newR := ?_}⟩
  change bitEdge dest (digit perm k) (digit perm a) = true
  simpa only [bitEdge,Nat.min_comm (digit perm k),Nat.max_comm (digit perm k)] using ok.2.2

structure Input {N} (T : Family N) (trees : Trees) where
  id : (k : Nat) → Fin (trees k).size
  copy : ∀ i, Nonempty (Copy (T i) (bitEdge (trees (i.val+1))[id (i.val+1)]))

theorem makeInput {N M} {T : Family N} (ts : Trees) (pos : ∀ k, 0 < (ts k).size)
    (grow : ∀ k, 0 < k → k < M → ∀ (i : Fin (ts k).size) (a : Fin k),
      ∃ j : Fin (ts (k+1)).size, Nonempty (Transition k (bitEdge (ts k)[i]) a (bitEdge (ts (k+1))[j])))
    (lim : N ≤ M) (ht : ∀ i, (T i).IsTree) : Nonempty (Input T ts) := by
  classical
  have existsId (i : Fin N) := classify (fun k => (ts k).size)
    (fun k j => bitEdge (ts k)[j]) ⟨0,pos 1⟩ grow (by have := i.isLt; omega) (T i) (ht i)
  let ids (i : Fin N) := (existsId i).choose
  let which (k : Nat) : Fin (ts k).size :=
    if h : k-1 < N ∧ 0 < k then
      (ids ⟨k-1,h.1⟩).cast (by
        apply congrArg (fun l => (ts l).size)
        change k-1+1 = k
        omega)
    else ⟨0,pos k⟩
  refine ⟨⟨which,?_⟩⟩
  intro i
  have eq : which (i.val+1) = ids i := by apply Fin.ext; simp [which,i.isLt]
  simpa only [eq] using (show Nonempty (Copy (T i) (bitEdge (ts (i.val+1))[ids i])) from (existsId i).choose_spec)

structure Host where
  width : Nat
  mask : Nat
  support : Nat -- zero means all trees; other masks list the allowed indices
deriving Inhabited, DecidableEq

structure Hosts where
  size : Nat
  get : Nat → Host

structure Move where
  child : Nat
  treeMap : Nat
  restMap : Nat
  color : Nat
deriving Inhabited

inductive Row where
  | single (move : Move)
  | cover (moves : List Move)
deriving Inhabited

abbrev Allowed (s : Host) (i : Nat) := s.support = 0 ∨ s.support.testBit i = true

abbrev Valid (k p : Nat) (s r : Host) (w : Move) :=
  GoodMap k s.width (digit w.treeMap) ∧ GoodMap r.width s.width (digit w.restMap) ∧
  InColor k p s.mask w.color true (digit w.treeMap) ∧
  InColor r.width r.mask s.mask w.color false (digit w.restMap)

abbrev Safe (k p : Nat) (s : Host) (prev : Hosts) (w : Move) :=
  w.child < prev.size ∧ Valid k p s (prev.get w.child) w

def Can {N} {T : Family N} {ts : Trees} (_ : Input T ts) (k : Nat) (s : Host) :=
  Nonempty (Layout T (sizes k) s.width s.mask)

theorem applyMove {N T ts} (I : @Input N T ts) {k} (pos : 0 < k) {s r : Host} {w : Move}
    (ok : Valid k (ts k)[I.id k] s r w) (child : Can I (k-2) r) : Can I k s := by
  have cp (i : Fin N) (hi : i.val+1 = k) :
      Nonempty (Copy (T i) (bitEdge (ts k)[I.id k])) := hi ▸ I.copy i
  obtain ⟨a⟩ := singletonLayout (m := k) (mask := (ts k)[I.id k]) cp id
    ⟨fun x => x.isLt, fun _ _ e => Fin.ext e⟩ (fun _ _ e => e)
  obtain ⟨b⟩ := child
  unfold Can
  rw [sizes_pos pos]
  exact combine a b _ _ ok.1 ok.2.1 ok.2.2.1 ok.2.2.2

def ValidRow (k p nextCount : Nat) (s : Host) (prev : Hosts) : Row → Prop
  | .single w => Safe k p s prev w ∧ (prev.get w.child).support = 0
  | .cover ws => (∀ w ∈ ws, Safe k p s prev w) ∧
      ∀ j : Fin nextCount, ∃ w ∈ ws, Allowed (prev.get w.child) j

theorem checkedRow {N T ts} (I : @Input N T ts) {k} (pos : 0 < k)
    (s : Host) (prev : Hosts) (row : Row)
    (v : ValidRow k (ts k)[I.id k] (ts (k-2)).size s prev row)
    (ih : ∀ j : Fin prev.size, Allowed (prev.get j.val) (I.id (k-2)) → Can I (k-2) (prev.get j.val)) :
    Can I k s := by
  have useMove (w : Move) (ok : Safe k (ts k)[I.id k] s prev w)
      (a : Allowed (prev.get w.child) (I.id (k-2))) : Can I k s :=
    applyMove I pos ok.2 (ih ⟨w.child,ok.1⟩ a)
  cases row with
  | single w =>
    exact useMove w v.1 (Or.inl v.2)
  | cover ws =>
    obtain ⟨w,hw,ha⟩ := v.2 (I.id (k-2))
    exact useMove w (v.1 w hw) ha

/-- Kernel reduction of these bounds runs on natural indices. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allBelow p n

theorem allBelow_spec {p n} (h : allBelow p n = true) {x} (hx : x < n) : p x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : x = n
    · simpa [he] using a
    · exact ih b (by omega)

def mapTest (k m code : Nat) := allBelow (fun x =>
  decide (digit code x < m) && (digit (code >>> 64) (digit code x) == x)) k

private theorem mapTest_sound {k m code} (ok : mapTest k m code = true) : GoodMap k m (digit code) := by
  have atX (x : Fin k) := Bool.and_eq_true_iff.mp (allBelow_spec ok x.isLt)
  refine ⟨fun x => of_decide_eq_true (atX x).1, ?_⟩
  intro x y eq
  have a := eq_of_beq (atX x).2
  have b := eq_of_beq (atX y).2
  apply Fin.ext
  exact a.symm.trans ((congrArg (digit (code >>> 64)) eq).trans b)

-- One iteration per set bit of an undirected adjacency mask.
private def visitBits (p : Nat → Bool) : Nat → Nat → Bool
  | 0, mask => mask == 0
  | fuel+1, mask =>
    if mask=0 then true else
      let i := mask.log2
      p i && visitBits p fuel (mask ^^^ (2^i))

private theorem visitBits_sound {p fuel mask} (ok : visitBits p fuel mask = true)
    (j : Nat) (edge : mask.testBit j = true) : p j = true := by
  induction fuel generalizing mask with
  | zero =>
    have e : mask=0 := eq_of_beq ok
    simp [e] at edge
  | succ n ih =>
    by_cases empty : mask=0
    · simp [empty] at edge
    simp only [visitBits,empty,ite_false,Bool.and_eq_true] at ok
    by_cases h : mask.log2 = j
    · exact h ▸ ok.1
    · apply ih ok.2
      simp [Nat.testBit_xor,h,edge]

def pairsTest (k src : Nat) (p : Nat → Nat → Bool) :=
  decide (k ≤ 16) && visitBits (fun i => p (i/16) (i%16)) 136 src

private theorem pairsTest_sound {k src p} (ok : pairsTest k src p = true)
    (sym : ∀ a b, p a b = p b a) (x y : Fin k)
    (e : bitEdge src x y = true) : p x y = true := by
  obtain ⟨bound,tests⟩ := Bool.and_eq_true_iff.mp ok
  have b : k ≤ 16 := of_decide_eq_true bound
  let lo := min x.val y.val
  let hi := max x.val y.val
  have small : hi < 16 := by dsimp [hi]; omega
  have h := visitBits_sound tests (16*lo+hi) e
  change p ((16*lo+hi)/16) ((16*lo+hi)%16) = true at h
  rw [show (16*lo+hi)/16=lo by omega,show (16*lo+hi)%16=hi by omega] at h
  by_cases ord : x.val ≤ y.val
  · simpa [lo,hi,Nat.min_eq_left ord,Nat.max_eq_right ord] using h
  · have ord' : y.val ≤ x.val := by omega
    rw [sym]; simpa [lo,hi,Nat.min_eq_right ord',Nat.max_eq_left ord'] using h

private theorem symmetricBit (s a b : Nat) : bitEdge s a b = bitEdge s b a := by
  simp only [bitEdge,Nat.min_comm a b,Nat.max_comm a b]

def growthTest (k src parent dest perm : Nat) :=
  mapTest (k+1) (k+1) perm &&
  pairsTest k src (fun x y => bitEdge dest (digit perm x) (digit perm y)) &&
  bitEdge dest (digit perm parent) (digit perm k)

theorem growthTest_sound {k src parent dest perm} (ok : growthTest k src parent dest perm = true) :
    GrowthOK k src parent dest perm := by
  obtain ⟨h,e⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨m,p⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨mapTest_sound m, pairsTest_sound p (fun _ _ => symmetricBit _ _ _), e⟩

def colorTest (k src dest color : Nat) (v : Bool) (code : Nat) :=
  pairsTest k src (fun x y =>
    bitEdge dest (digit code x) (digit code y) &&
    (bitEdge color (digit code x) (digit code y) == v))

private theorem colorTest_sound {k src dest color v code} (ok : colorTest k src dest color v code = true) :
    InColor k src dest color v (digit code) := by
  intro x y e
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (pairsTest_sound ok (fun a b => by rw [symmetricBit dest (digit code a) (digit code b),symmetricBit color (digit code a) (digit code b)]) x y e)
  exact ⟨a,eq_of_beq b⟩

def moveTest (k p : Nat) (s : Host) (prev : Hosts) (w : Move) :=
  let r := (prev.get w.child)
  decide (w.child < prev.size) && mapTest k s.width w.treeMap &&
  mapTest r.width s.width w.restMap && colorTest k p s.mask w.color true w.treeMap &&
  colorTest r.width r.mask s.mask w.color false w.restMap

private theorem moveTest_sound {k p s prev w} (ok : moveTest k p s prev w = true) :
    Safe k p s prev w := by
  obtain ⟨h,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i,f⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true i, mapTest_sound f,mapTest_sound g,colorTest_sound r,colorTest_sound b⟩

private def supportUnion (c : Nat) (prev : Hosts) : List Move → Nat
  | [] => 0
  | w::ws =>
    let mask := (prev.get w.child).support
    (if mask=0 then 2^c-1 else mask) ||| supportUnion c prev ws

private theorem coveredBy {c prev} (ws : List Move) (j : Fin c)
    (bit : (supportUnion c prev ws).testBit j = true) :
    ∃ w ∈ ws, Allowed (prev.get w.child) j := by
  induction ws with
  | nil => simp [supportUnion] at bit
  | cons w ws ih =>
    simp only [supportUnion,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with f | t
    · refine ⟨w,by simp,?_⟩
      by_cases h : (prev.get w.child).support = 0
      · exact Or.inl h
      · exact Or.inr (by simpa [h] using f)
    · obtain ⟨v,hv,h⟩ := ih t
      exact ⟨v,List.mem_cons_of_mem _ hv,h⟩

def rowTest (k p c : Nat) (s : Host) (prev : Hosts) : Row → Bool
  | .single w => moveTest k p s prev w && ((prev.get w.child).support == 0)
  | .cover ws => ws.all (moveTest k p s prev) && (supportUnion c prev ws == 2^c-1)

theorem rowTest_sound {k p c s prev row} (ok : rowTest k p c s prev row = true) :
    ValidRow k p c s prev row := by
  cases row with
  | single w =>
    obtain ⟨h,a⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨moveTest_sound h, eq_of_beq a⟩
  | cover ws =>
    obtain ⟨h,a⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨fun w hw => moveTest_sound (List.all_eq_true.mp h w hw),fun j => coveredBy ws j ?_⟩
    rw [eq_of_beq a,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true j.isLt

abbrev Segment (P : Nat → Prop) (start count : Nat) := ∀ i : Fin count, P (start+i.val)

theorem joinSegment {P start n m} (a : Segment P start n) (b : Segment P (start+n) m) :
    Segment P start (n+m) := by
  intro i
  by_cases h : i.val < n
  · exact a ⟨i.val,h⟩
  · have j : i.val-n < m := by have := i.isLt; omega
    have e : start+n+(i.val-n) = start+i.val := by omega
    exact e ▸ b ⟨i.val-n,j⟩


def GrowthClaim (ts : Trees) (k i : Nat) := ∀ a : Fin k, ∃ j : Fin (ts (k+1)).size,
  Nonempty (Transition k (bitEdge (ts k)[i]!) a (bitEdge (ts (k+1))[j]))

def growthBlock (ts : Trees) (k start count : Nat) (ws : Array Growth) :=
  allBelow (fun i => allBelow (fun a =>
    let w := ws[i*k+a]!
    decide (w.index < (ts (k+1)).size) && growthTest k (ts k)[start+i]! a (ts (k+1))[w.index]! w.perm) k) count

theorem growthBlock_sound {ts k lo len ws} (ok : growthBlock ts k lo len ws = true) :
    Segment (GrowthClaim ts k) lo len := by
  intro i a
  let w := ws[i.val*k+a.val]!
  have test := allBelow_spec (allBelow_spec ok i.isLt) a.isLt
  obtain ⟨hi,valid⟩ := Bool.and_eq_true_iff.mp test
  have bound : w.index < (ts (k+1)).size := of_decide_eq_true hi
  refine ⟨⟨w.index,bound⟩,?_⟩
  change Nonempty (Transition k _ a (bitEdge ((ts (k+1))[w.index]'bound)))
  rw [← getElem!_pos (ts (k+1)) w.index bound]
  exact checkedGrowth a (growthTest_sound valid)

structure Item where
  id : Nat
  row : Row

def itemMask : List Item → Nat
  | [] => 0
  | x::xs => (1 <<< x.id) ||| itemMask xs

private theorem itemMem (xs : List Item) (i : Nat) (hi : (itemMask xs).testBit i = true) :
    ∃ x ∈ xs, x.id = i := by
  induction xs with
  | nil => simp [itemMask] at hi
  | cons x xs ih =>
    rw [itemMask,Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with a | b
    · refine ⟨x,by simp,?_⟩
      simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using a
    · obtain ⟨x,h,e⟩ := ih b
      exact ⟨x,List.mem_cons_of_mem _ h,e⟩

abbrev Covers (ts : Trees) (k : Nat) (s : Host) (prev : Hosts) (bits : Nat) :=
  ∀ i : Fin (ts k).size, bits.testBit i = true →
    ∃ row, ValidRow k (ts k)[i] (ts (k-2)).size s prev row

theorem itemBlock {ts k s prev bits} (xs : List Item) (mask : itemMask xs = bits)
    (checks : xs.all (fun x => rowTest k (ts k)[x.id]! (ts (k-2)).size s prev x.row) = true) :
    Covers ts k s prev bits := by
  intro i h
  obtain ⟨x,hx,eq⟩ := itemMem xs i (mask ▸ h)
  have ok := List.all_eq_true.mp checks x hx
  simp only [eq,getElem!_pos (ts k) i.val i.isLt] at ok
  exact ⟨_,rowTest_sound ok⟩

theorem joinCovers {ts k s prev a b}
    (left : Covers ts k s prev a) (right : Covers ts k s prev b) : Covers ts k s prev (a ||| b) := by
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (left i) (right i)

def hostBits (count : Nat) (s : Host) := if s.support=0 then 2^count-1 else s.support

theorem checkedLevel {N T ts} (I : @Input N T ts) {k} (pos : 0 < k)
    (s : Host) (prev : Hosts) (check : Covers ts k s prev (hostBits (ts k).size s))
    (ih : ∀ j : Fin prev.size, Allowed (prev.get j.val) (I.id (k-2)) → Can I (k-2) (prev.get j.val))
    (ha : Allowed s (I.id k)) : Can I k s := by
  have bit : (hostBits (ts k).size s).testBit (I.id k) = true := by
    by_cases h : s.support=0
    · simp [hostBits,h,(I.id k).isLt]
    · simpa [hostBits,h] using ha.resolve_left h
  obtain ⟨row,v⟩ := check _ bit
  exact checkedRow I pos s prev row v ih

def stateTest (ts : Trees) (k : Nat) (s : Host) (prev : Hosts) (xs : List Item) :=
  (itemMask xs == hostBits (ts k).size s) &&
  xs.all (fun x => rowTest k (ts k)[x.id]! (ts (k-2)).size s prev x.row)

theorem stateInterval {N T ts} (I : @Input N T ts) {k} (pos : 0 < k)
    (hosts prev : Hosts) (start count : Nat) (rows : Array (List Item))
    (tests : allBelow (fun d => stateTest ts k (hosts.get (start+d)) prev rows[d]!) count = true)
    (ih : ∀ j : Fin prev.size, Allowed (prev.get j.val) (I.id (k-2)) → Can I (k-2) (prev.get j.val)) :
    Segment (fun j => Allowed (hosts.get j) (I.id k) → Can I k (hosts.get j)) start count := by
  intro d
  obtain ⟨mask,checks⟩ := Bool.and_eq_true_iff.mp (allBelow_spec tests d.isLt)
  exact checkedLevel I pos _ prev (itemBlock rows[d.val]! (eq_of_beq mask) checks) ih

theorem oneSegment {P i} (h : P i) : Segment P i 1 := by
  intro z
  have e : z.val = 0 := by omega
  simpa only [e,Nat.add_zero] using h

end TreePacking.Catalog
