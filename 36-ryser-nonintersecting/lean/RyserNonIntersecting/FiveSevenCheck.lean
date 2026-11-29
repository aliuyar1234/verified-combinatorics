import RyserNonIntersecting.Residual

namespace RyserNonIntersecting.FiveSeven
open PartiteHypergraph

abbrev Board := List Nat
abbrev Query := List (Fin 5 × Nat)
def val (r : Nat) (p : Fin 5) := r / 16^p.val % 16
def pack (a b c d e : Nat) := a+16*(b+16*(c+16*(d+16*e)))
private theorem unpack (x : Fin 5 → Nat) (small : ∀ p, x p < 16) (p : Fin 5) :
    val (pack (x 0) (x 1) (x 2) (x 3) (x 4)) p = x p := by
  have cases5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have := small 0; have := small 1; have := small 2; have := small 3; have := small 4
  rcases cases5 p with rfl|rfl|rfl|rfl|rfl <;> simp [val,pack, show ((3 : Fin 5).val) = 3 by rfl, show ((4 : Fin 5).val) = 4 by rfl] <;> omega

def bound (B : Board) (p : Fin 5) := ((B.map (fun a => val a p + 1)).max?.getD 0)
private theorem below {B : Board} {a} (ha : a ∈ B) (p : Fin 5) : val a p < bound B p := by
  have mem := List.mem_map_of_mem (f := fun b => val b p + 1) ha
  generalize h : B.map (fun b => val b p + 1) = l at mem ⊢
  unfold bound
  rw [h]
  cases hl : l.max? with
  | none => simp_all
  | some v =>
    have := List.le_max_of_mem mem
    rw [List.max?_eq_some_max (List.ne_nil_of_mem mem)] at hl
    change val a p < v
    exact (Option.some.inj hl) ▸ this

structure Model (B : Board) (projected : Bool) where
  m : Nat
  H : PartiteHypergraph 5 m
  hi : H.IsIntersecting
  no : ¬H.HasTransversalAtMost 3
  f : Fin 7 → Fin m
  hf : H.ProjectedMatching 0 1 f
  part : Fin 5 → Fin 5
  onto : ∀ p, ∃ j, part j = p
  zero : part 0 = 0
  one : part 1 = 1
  row : (a : Nat) → a ∈ B → Fin m
  old : ∀ a ha, projected = true → ∃ i, f i = row a ha
  pattern : ∀ a ha b hb p, H.edge (row a ha) (part p) = H.edge (row b hb) (part p) ↔ val a p = val b p

private noncomputable def tag (M : Model B t) (e : Fin M.m) (p : Fin 5) := by
  classical
  exact if h : ∃ a, ∃ ha : a ∈ B, M.H.edge e (M.part p) = M.H.edge (M.row a ha) (M.part p)
    then val h.choose p else bound B p

private theorem tag_le (M : Model B t) (e : Fin M.m) (p) : tag M e p ≤ bound B p := by
  unfold tag
  split
  next h => exact Nat.le_of_lt (below h.choose_spec.choose p)
  next => exact Nat.le_refl _

private theorem tag_rel (M : Model B t) (e : Fin M.m) (a) (ha : a ∈ B) (p) :
    tag M e p = val a p ↔ M.H.edge e (M.part p) = M.H.edge (M.row a ha) (M.part p) := by
  classical
  unfold tag
  split
  next h =>
    rw [← M.pattern h.choose h.choose_spec.choose a ha p]
    exact ⟨h.choose_spec.choose_spec.trans, h.choose_spec.choose_spec.symm.trans⟩
  next h =>
    have lt := below ha p
    exact ⟨fun eq => by omega, fun eq => False.elim (h ⟨a,ha,eq⟩)⟩

private def options (B : Board) (proj : Bool) (Q : Query) (p : Fin 5) :=
  let items := if proj && p.val < 2 then [B.length] else List.range (bound B p + 1)
  items.filter (fun v => !(Q.contains (p,v)))
private def remaining (B : Board) (p : Fin 5) (v : Nat) := B.filter fun a => val a p != v

/-- Enumerate the normalized row, discarding already met rows after each coordinate. -/
def candidates (B : Board) (proj : Bool) (Q : Query) : List Nat :=
  let o := options B proj Q
  (o 0).flatMap fun a =>
    let s := remaining B 0 a
    (o 1).flatMap fun b =>
      let t := remaining s 1 b
      (o 2).flatMap fun c =>
        let u := remaining t 2 c
        (o 3).flatMap fun d =>
          let v := remaining u 3 d
          ((o 4).filter (fun e => v.all (fun row => val row 4 == e))).map (pack a b c d)

private theorem candidate_mem (B : Board) (proj : Bool) (Q : Query) (x : Fin 5 → Nat)
    (le : ∀ p, x p ≤ bound B p) (head : proj = true → ∀ p, p.val < 2 → x p = B.length)
    (avoid : ∀ z ∈ Q, x z.1 ≠ z.2) (meets : ∀ a ∈ B, ∃ p, x p = val a p) :
    pack (x 0) (x 1) (x 2) (x 3) (x 4) ∈ candidates B proj Q := by
  have o (p) : x p ∈ options B proj Q p := by
    apply List.mem_filter.mpr
    constructor
    · split
      next yes =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
        simp [head yes.1 p yes.2]
      next => exact List.mem_range.mpr (by have := le p; omega)
    · have h : (p,x p) ∉ Q := fun h => avoid _ h rfl
      simp [h]
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_filter, List.all_eq_true,beq_iff_eq]
  refine ⟨x 0,o _,x 1,o _,x 2,o _,x 3,o _,x 4,⟨o _,?_⟩,rfl⟩
  intro a ha
  simp only [remaining,List.mem_filter,bne_iff_ne] at ha
  obtain ⟨p,hp⟩ := meets a ha.1.1.1.1
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  grind

private def liftRow (M : Model B t) (e : Fin M.m) (x a : Nat) (_ha : a ∈ B ++ [x]) :=
  if old : a ∈ B then M.row a old else e

private theorem extend (M : Model B t) (e : Fin M.m) (s : Bool)
    (old : s = true → t = true) (new : s = true → ∃ i, M.f i = e) (x : Nat)
    (code : ∀ p, val x p = tag M e p) : Nonempty (Model (B ++ [x]) s) := by
  classical
  refine ⟨{M with row := liftRow M e x, old := ?_, pattern := ?_}⟩
  · intro a ha hs
    unfold liftRow
    split
    next h => exact M.old a h (old hs)
    next => exact new hs
  · intro a ha b hb p
    have A : a ∈ B ∨ a = x := by simpa using ha
    have C : b ∈ B ∨ b = x := by simpa using hb
    by_cases oa : a ∈ B <;> by_cases ob : b ∈ B <;> simp only [liftRow,oa,ob,dite_true,dite_false]
    · exact M.pattern a oa b ob p
    · have eq := C.resolve_left ob
      subst b
      rw [code]
      exact ⟨fun h => ((tag_rel M e a oa p).mpr h.symm).symm,fun h => ((tag_rel M e a oa p).mp h.symm).symm⟩
    · have eq := A.resolve_left oa
      subst a
      rw [code,tag_rel]
    · grind

private theorem meetsTag (M : Model B t) (e : Fin M.m) (a) (ha : a ∈ B) : ∃ p, tag M e p = val a p := by
  obtain ⟨q,h⟩ := M.hi e (M.row a ha)
  obtain ⟨p,rfl⟩ := M.onto q
  exact ⟨p,(tag_rel M e a ha p).mpr h⟩

def forceOK (B : Board) (Q : Query) : Bool := Q.length ≤ 3 &&
  (List.finRange 5).all (fun p => bound B p < 16) &&
  Q.all (fun z => B.any (fun a => val a z.1 == z.2))

theorem forceStep (B : Board) (t : Bool) (Q : Query) (ok : forceOK B Q = true)
    (kids : ∀ x ∈ candidates B false Q, Model (B ++ [x]) false → False) : Model B t → False := by
  classical
  intro M
  simp only [forceOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    List.mem_finRange,forall_const,beq_iff_eq] at ok
  let vertex (z : Fin 5 × Nat) := if h : ∃ a ∈ B, val a z.1 = z.2 then
    (M.part z.1,M.H.edge (M.row h.choose h.choose_spec.1) (M.part z.1)) else (M.part z.1,0)
  obtain ⟨e,miss⟩ := avoidingEdge M.no (Q.map vertex) (by simpa using ok.1.1)
  let x := tag M e
  have avoid (z) (hz : z ∈ Q) : x z.1 ≠ z.2 := by
    let h := ok.2 z hz
    intro eq
    have seen := (tag_rel M e h.choose h.choose_spec.1 z.1).mp (eq.trans h.choose_spec.2.symm)
    have := miss (vertex z) (List.mem_map_of_mem hz)
    exact this (by simpa [vertex,h] using seen)
  have mem := candidate_mem B false Q x (tag_le M e) (by simp) avoid (meetsTag M e)
  obtain ⟨N⟩ := extend M e false (by simp) (by simp) _ (unpack x (fun p => Nat.lt_of_le_of_lt (tag_le M e p) (ok.1.2 p)))
  exact kids _ mem N

def projectOK (B : Board) : Bool :=
  B.length < 7 && (List.finRange 5).all (fun p => bound B p < 16) &&
  (bound B 0 == B.length && bound B 1 == B.length)

theorem projectStep (B : Board) (ok : projectOK B = true)
    (kids : ∀ x ∈ candidates B true [], Model (B ++ [x]) true → False) : Model B true → False := by
  classical
  intro M
  simp only [projectOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,beq_iff_eq] at ok
  let rows := B.attach.map fun a => (M.old a.val a.property rfl).choose
  obtain ⟨i,miss⟩ : ∃ i : Fin 7, i ∉ rows := by
    apply Classical.byContradiction
    intro no
    have sub : List.finRange 7 ⊆ rows := fun i _ => Classical.byContradiction fun h => no ⟨i,h⟩
    have le := (List.nodup_finRange 7).length_le_of_subset sub
    simp [rows] at le
    omega
  let e := M.f i
  have fresh (p : Fin 5) (hp : p.val < 2) : tag M e p = B.length := by
    have pp : p = 0 ∨ p = 1 := by omega
    have different (a) (ha : a ∈ B) : M.H.edge e (M.part p) ≠ M.H.edge (M.row a ha) (M.part p) := by
      intro eq
      let witness := M.old a ha rfl
      have inRows : witness.choose ∈ rows := List.mem_map.mpr ⟨⟨a,ha⟩,List.mem_attach ..,rfl⟩
      apply miss
      have eqa : M.H.edge (M.f i) (M.part p) = M.H.edge (M.f witness.choose) (M.part p) := by
        simpa only [witness.choose_spec] using eq
      rcases pp with rfl|rfl
      · exact (M.hf.1 _ _ (by simpa [M.zero] using eqa)) ▸ inRows
      · exact (M.hf.2 _ _ (by simpa [M.one] using eqa)) ▸ inRows
    have none : ¬ ∃ a, ∃ ha : a ∈ B, M.H.edge e (M.part p) = M.H.edge (M.row a ha) (M.part p) :=
      fun ⟨a,ha,h⟩ => different a ha h
    simp only [tag,dite_eq_right none]
    rcases pp with rfl|rfl
    · exact ok.2.1
    · exact ok.2.2
  let x := tag M e
  have mem := candidate_mem B true [] x (tag_le M e) (fun _ => fresh) (by simp) (meetsTag M e)
  obtain ⟨N⟩ := extend M e true (fun h => h) (fun _ => ⟨i,rfl⟩) _ (unpack x
    (fun p => Nat.lt_of_le_of_lt (tag_le M e p) (ok.1.2 p)))
  exact kids _ mem N

private def lookup (l : List Nat) (i : Nat) := l[i]?.getD 0
private def coord (parts : List Nat) (p : Fin 5) : Fin 5 := Fin.ofNat 5 (lookup parts p.val)
private def source (A B rows : List Nat) (b : Nat) := lookup A (lookup rows (B.idxOf b))

def embedOK (A B rows parts : List Nat) : Bool :=
  coord parts 0 == 0 && coord parts 1 == 1 &&
  (List.finRange 5).all (fun p => (List.finRange 5).any (fun q => coord parts q == p)) &&
  B.all (fun b => A.contains (source A B rows b)) &&
  B.all (fun a => B.all (fun b => (List.finRange 5).all (fun p =>
    (val a p == val b p) == (val (source A B rows a) (coord parts p) == val (source A B rows b) (coord parts p)))))

theorem embed (A B : Board) (t : Bool) (rows parts : List Nat) (ok : embedOK A B rows parts = true)
    (closed : Model B t → False) : Model A t → False := by
  intro M
  simp only [embedOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,List.mem_finRange,
    forall_const,true_and,List.contains_iff_mem] at ok
  let s := source A B rows
  have mem (b) (hb : b ∈ B) : s b ∈ A := ok.1.2 b hb
  apply closed {M with
    part := fun p => M.part (coord parts p)
    zero := by rw [ok.1.1.1.1,M.zero]
    one := by rw [ok.1.1.1.2,M.one]
    onto := fun p => by
      obtain ⟨a,ha⟩ := M.onto p
      obtain ⟨b,hb⟩ := ok.1.1.2 a
      exact ⟨b,by rw [hb,ha]⟩
    row := fun a ha => M.row (s a) (mem a ha)
    old := fun a ha h => M.old _ _ h
    pattern := fun a ha b hb p => by
      rw [M.pattern]
      have eq := ok.2 a ha b hb p
      exact ⟨fun h => beq_iff_eq.mp (eq.trans (beq_iff_eq.mpr h)),fun h => beq_iff_eq.mp (eq.symm.trans (beq_iff_eq.mpr h))⟩ }

theorem nilCases {P : Nat → Prop} : ∀ x ∈ ([] : List Nat), P x := by simp

theorem consCases {P : Nat → Prop} {x : Nat} {xs : List Nat} (h : P x) (hs : ∀ y ∈ xs, P y) :
    ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact h
  · exact hs y hy

end RyserNonIntersecting.FiveSeven
