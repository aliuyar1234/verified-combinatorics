import ErdosGyarfas.Local

namespace ErdosGyarfas.ForcingTree

private def slot (i j : Nat) := max i j * max i j + min i j

private theorem belowNext (a : Nat) : a*a+a < (a+1)*(a+1) := by
  simp [Nat.add_mul, Nat.mul_add]

private theorem layerLt {x y : Nat} (h : x < y) : x*x+x < y*y :=
  Nat.lt_of_lt_of_le (belowNext x) (Nat.mul_self_le_mul_self h)

private theorem slot_eq (i j a b : Nat) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro eq
    have hm : max i j = max a b := by
      unfold slot at eq
      rcases Nat.lt_trichotomy (max i j) (max a b) with lt | same | gt
      · have := layerLt lt; omega
      · exact same
      · have := layerLt gt; omega
    unfold slot at eq
    rw [hm] at eq
    have := Nat.add_left_cancel eq
    omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [slot, Nat.max_comm, Nat.min_comm]

/-- The two masks store overrides to the induced path on the first base vertices. -/
structure State where
  size : Nat
  base : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq

def State.lookup (s : State) (i j : Nat) : Option Bool :=
  if s.yes.testBit (slot i j) then some true
  else if s.no.testBit (slot i j) then some false
  else if i < s.base ∧ j < s.base then some (decide (i+1=j ∨ j+1=i)) else none

private def writeBit (m p : Nat) (v : Bool) :=
  if v then m ||| 2^p else m ^^^ (m &&& 2^p)

private theorem readWrite (m p q : Nat) (v : Bool) :
    (writeBit m p v).testBit q = if q = p then v else m.testBit q := by
  by_cases h : p = q <;> cases v <;> simp [writeBit, h, eq_comm]

def State.set (s : State) (a b : Nat) (value : Bool) : State :=
  { s with yes := writeBit s.yes (slot a b) value, no := writeBit s.no (slot a b) (!value) }

private theorem lookupSet (s : State) (a b i j : Nat) (v : Bool) :
    (s.set a b v).lookup i j =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then some v else s.lookup i j := by
  cases v <;> simp only [State.lookup, State.set, readWrite, slot_eq] <;> split <;> simp_all

def State.candidates (s : State) (u : Nat) :=
  (List.range s.size).filter fun i => i != u && s.lookup u i != some false

structure Models {n} (G : FinGraph n) (s : State) (f : Nat → Fin n) : Prop where
  inj : ∀ i j, i < s.size → j < s.size → f i = f j → i = j
  adj : ∀ i j b, i < s.size → j < s.size → s.lookup i j = some b → G.adj (f i) (f j) = b

theorem Models.set {n G s f} (h : @Models n G s f) {a b v}
    (e : G.adj (f a) (f b) = v) : Models G (s.set a b v) f := by
  refine ⟨h.inj, ?_⟩
  intro i j x hi hj hv
  rw [lookupSet] at hv
  split at hv
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := ‹(_ ∧ _) ∨ (_ ∧ _)› <;> cases hv
    · exact e
    · simpa [G.symm (f j) (f i)] using e
  · exact h.adj i j x hi hj hv

/-- Clear the previously meaningless entries for the new name. -/
def State.extend (s : State) : State :=
  ⟨s.size+1, min s.base s.size, s.yes % 2^(s.size*s.size), s.no % 2^(s.size*s.size)⟩

private theorem lookupExtend (s : State) (i j : Nat) :
    s.extend.lookup i j = if i < s.size ∧ j < s.size then s.lookup i j else none := by
  have hs : slot i j < s.size*s.size ↔ i < s.size ∧ j < s.size := by
    unfold slot
    constructor
    · intro lt
      by_cases h : max i j < s.size
      · omega
      · have := Nat.mul_self_le_mul_self (Nat.le_of_not_gt h)
        omega
    · rintro ⟨hi,hj⟩
      have h := layerLt (show max i j < s.size by omega)
      omega
  by_cases h : i < s.size ∧ j < s.size
  · have b : (i < min s.base s.size ∧ j < min s.base s.size) ↔ i < s.base ∧ j < s.base := by omega
    simp [State.lookup, State.extend, hs, h, b]
  · have b : ¬(i < min s.base s.size ∧ j < min s.base s.size) := by omega
    simp [State.lookup, State.extend, hs, h, b]

theorem Models.extend {n G s f} (h : @Models n G s f) {w : Fin n}
    (fresh : ∀ i, i < s.size → f i ≠ w) :
    Models G s.extend (fun i => if i = s.size then w else f i) := by
  refine ⟨?_, ?_⟩
  · intro i j hi hj eq
    change i < s.size+1 at hi
    change j < s.size+1 at hj
    by_cases a : i = s.size <;> by_cases b : j = s.size <;> simp [a,b] at eq ⊢
    · exact False.elim (fresh j (by omega) eq.symm)
    · exact False.elim (fresh i (by omega) eq)
    · exact h.inj i j (by omega) (by omega) eq
  · intro i j x _ _ hv
    rw [lookupExtend] at hv
    split at hv
    · obtain ⟨hi,hj⟩ := ‹i < _ ∧ j < _›
      simpa [Nat.ne_of_lt hi, Nat.ne_of_lt hj] using h.adj i j x hi hj hv
    · contradiction

theorem Models.grow {n G s f} (h : @Models n G s f) (md : G.MinDegAtLeast 3)
    {u} (hu : u < s.size) (few : (s.candidates u).length ≤ 2) :
    ∃ f', Models G (s.extend.set u s.size true) f' := by
  obtain ⟨w,hw,out⟩ := Local.neighborOutside (G := G) (f u) ((s.candidates u).map f)
    (by rw [List.length_map]; have := md (f u); omega)
  have fresh : ∀ i, i < s.size → f i ≠ w := by
    intro i hi eq
    have he : G.adj (f u) (f i) = true := eq ▸ hw
    have ne : i ≠ u := by rintro rfl; simp [G.loopless] at he
    have hn : s.lookup u i ≠ some false := by intro hh; rw [h.adj u i false hu hi hh] at he; contradiction
    apply out
    exact List.mem_map.mpr ⟨i, by simp [State.candidates, hi, ne, hn], eq⟩
  refine ⟨_, (h.extend fresh).set ?_⟩
  simpa [Nat.ne_of_lt hu] using hw

inductive Tree
  | use (index : Nat)
  | cycle (exponent : Nat) (vertices : List Nat)
  | path (vertices : List Nat)
  | split (a b : Nat) (yes no : Tree)
  | grow (u : Nat) (next : Tree)

def Names (s : State) (p : List Nat) :=
  (p.all (· < s.size) = true) ∧ p.Nodup

instance (s p) : Decidable (Names s p) := by unfold Names; infer_instance

private theorem nameBounds {s p} (valid : Names s p) (i : Fin p.length) :
    p[i.val] < s.size := by
  exact of_decide_eq_true (List.all_eq_true.mp valid.1 _ (List.getElem_mem i.isLt))

private theorem nameInj {s p} (valid : Names s p) (i j : Fin p.length)
    (eq : p[i.val] = p[j.val]) : i = j := Fin.ext (valid.2.getElem_inj.mp eq)

private def nextIndex {l} (i : Fin l) : Fin l := ⟨(i.val+1)%l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
private def consecutive {l} (i j : Fin l) := decide (i.val+1 = j.val ∨ j.val+1 = i.val)

def cycleEdges (s : State) (p : List Nat) :=
  (List.range p.length).all fun i => s.lookup p[i]! p[(i+1)%p.length]! == some true

private def pathEdges (s : State) (p : List Nat) :=
  p.zipIdx.all fun (a,i) => p.zipIdx.all fun (b,j) =>
    i == j || s.lookup a b == some (decide (i+1=j ∨ j+1=i))

private theorem cycleEdgeAt {s p} (ok : cycleEdges s p = true) (i : Fin p.length) :
    s.lookup p[i.val] p[(nextIndex i).val] = some true := by
  have e := List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt)
  simpa [nextIndex,getElem!_pos,i.isLt,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)] using e

private theorem pathEdgeAt {s p} (ok : pathEdges s p = true) (i j : Fin p.length) (ne : i ≠ j) :
    s.lookup p[i.val] p[j.val] = some (consecutive i j) := by
  have member (x : Fin p.length) : (p[x.val],x.val) ∈ p.zipIdx := by
    have h := List.getElem_mem (l := p.zipIdx) (n := x.val) (by simp)
    simpa using h
  have row := List.all_eq_true.mp ok _ (member i)
  have pair := List.all_eq_true.mp row _ (member j)
  have h : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
  simpa [consecutive,h] using pair

theorem cycleWitness {n G s f} (h : @Models n G s f) {p : List Nat}
    (len : 3 ≤ p.length) (names : Names s p) (edges : cycleEdges s p = true) :
    G.HasCycleOfLen p.length :=
  ⟨len, fun i => f p[i.val],
    fun i j eq => nameInj names i j (h.inj _ _ (nameBounds names i) (nameBounds names j) eq),
    fun i => h.adj _ _ true (nameBounds names i) (nameBounds names (nextIndex i)) (cycleEdgeAt edges i)⟩

/-- The path leaf refutes the forbidden-induced-path hypothesis. Splitting its unknown
chords implements the chord rule using ordinary binary nodes. -/
def check (k : Nat) (refs : List State) (s : State) : Tree → Bool
  | .use i => decide (refs[i]? = some s)
  | .cycle e p => decide (2 ≤ e ∧ p.length = 2^e ∧ 3 ≤ p.length ∧ Names s p ∧
      cycleEdges s p = true)
  | .path p => decide (p.length = k ∧ 0 < k ∧ Names s p ∧ pathEdges s p = true)
  | .split a b y z => check k refs (s.set a b true) y && check k refs (s.set a b false) z
  | .grow u t => decide (u < s.size ∧ (s.candidates u).length ≤ 2) &&
      check k refs (s.extend.set u s.size true) t

theorem sound {n} {G : FinGraph n} {k} (md : G.MinDegAtLeast 3) (free : 0 < k → G.IsPkFree k)
    (refs : List State) (children : ∀ r ∈ refs, ∀ f, Models G r f → G.HasPow2Cycle)
    (t : Tree) {s f} (h : Models G s f) (ok : check k refs s t = true) : G.HasPow2Cycle := by
  induction t generalizing s f with
  | use i => exact children s (List.mem_of_getElem? (of_decide_eq_true ok)) f h
  | cycle e p =>
    obtain ⟨he,hl,h3,names,edges⟩ := of_decide_eq_true ok
    exact ⟨p.length, ⟨e,he,hl⟩, cycleWitness h h3 names edges⟩
  | path p =>
    obtain ⟨rfl,hk,names,edges⟩ := of_decide_eq_true ok
    apply False.elim ∘ free hk
    refine ⟨fun i => f p[i.val], fun i j eq => nameInj names i j (h.inj _ _ (nameBounds names i) (nameBounds names j) eq), ?_⟩
    intro i j
    by_cases eq : i = j
    · subst j; simp [G.loopless]
    · rw [h.adj _ _ _ (nameBounds names i) (nameBounds names j) (pathEdgeAt edges i j eq)]
      simp [consecutive]
  | split a b y z iy iz =>
    obtain ⟨hy,hz⟩ := Bool.and_eq_true_iff.mp ok
    cases eq : G.adj (f a) (f b) with
    | true => exact iy (h.set eq) hy
    | false => exact iz (h.set eq) hz
  | grow u t ih =>
    obtain ⟨hu,ht⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ub,few⟩ := of_decide_eq_true hu
    obtain ⟨_,model⟩ := h.grow md ub few
    exact ih model ht

def pathState (l : Nat) : State :=
  ⟨l,l,0,0⟩

def Closed (k : Nat) (s : State) : Prop :=
  ∀ {n} (G : FinGraph n), G.MinDegAtLeast 3 → G.IsPkFree k →
    ∀ f, Models G s f → G.HasPow2Cycle

theorem segment {k s} (refs : List State) (children : ∀ r ∈ refs, Closed k r)
    (t : Tree) (ok : check k refs s t = true) : Closed k s :=
  fun G md free f model => sound md (fun _ => free) refs (fun r hr => children r hr G md free) t
    (f := f) model ok

def Certified (k : Nat) : List State → Prop
  | [] => True
  | s :: ss => Closed k s ∧ Certified k ss

theorem fromList {k refs} (h : Certified k refs) : ∀ r ∈ refs, Closed k r := by
  induction refs with
  | nil => simp
  | cons r rs ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

/-- Bootstrap one rung of the ladder from the preceding theorem. -/
theorem rung {n} (pos : 0 < n) (G : FinGraph n) {l} (md : G.MinDegAtLeast 3)
    (free : G.IsPkFree (l+1)) (prev : G.IsPkFree l → G.HasPow2Cycle)
    (cert : Closed (l+1) (pathState l)) : G.HasPow2Cycle := by
  classical
  by_cases has : G.HasInducedPath l
  · obtain ⟨p,inj,edges⟩ := has
    let f (i : Nat) : Fin n := if hi : i < l then p ⟨i,hi⟩ else ⟨0,pos⟩
    apply cert G md free f
    constructor
    · intro i j hi hj eq
      change i < l at hi
      change j < l at hj
      exact congrArg Fin.val (inj ⟨i,hi⟩ ⟨j,hj⟩ (by simpa [f,hi,hj] using eq))
    · intro i j b hi hj val
      change i < l at hi
      change j < l at hj
      simp [State.lookup, pathState, hi, hj] at val
      subst b
      apply Bool.eq_iff_iff.mpr
      simpa [f, hi, hj] using edges ⟨i,hi⟩ ⟨j,hj⟩
  · exact prev has

end ErdosGyarfas.ForcingTree
