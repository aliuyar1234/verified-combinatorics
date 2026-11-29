import RyserNonIntersecting.White

namespace RyserNonIntersecting.WhiteSearch
open PartiteHypergraph

abbrev Row := List Nat
abbrev Board := List Row
abbrev Query := List (Fin 4 × Nat)
def val (x : Row) (p : Fin 4) := x[p.val]?.getD 0
def disj (x y : Row) := (List.finRange 4).all fun p => val x p != val y p

/-- Labels of a finite board are interpreted injectively in each part. -/
structure Model (B : Board) where
  m : Nat
  H : PartiteHypergraph 4 m
  matching : H.MatchingAtMost 2
  noCover : ¬H.HasTransversalAtMost 5
  label : Fin 4 → Nat → Nat
  inj : ∀ p v w, label p v = label p w → v = w
  present : ∀ a ∈ B, ∃ e, ∀ p, H.edge e p = label p (val a p)

def Model.restrict (M : Model B) (sub : A ⊆ B) : Model A :=
  { M with present := fun a h => M.present a (sub h) }

theorem Model.forceOne (M : Model B) (q : Query) (h : q.length ≤ 5) :
    ∃ e, ∀ z ∈ q, M.H.edge e z.1 ≠ M.label z.1 z.2 := by
  obtain ⟨e,he⟩ := avoidingEdge M.noCover (q.map fun z => (z.1,M.label z.1 z.2)) (by simpa)
  exact ⟨e,fun z hz => he _ (List.mem_map_of_mem hz)⟩

theorem Model.forcePair (M : Model B) (q : Query) (h : q.length ≤ 2) :
    ∃ a b, ¬M.H.EdgesIntersect a b ∧
      (∀ z ∈ q, M.H.edge a z.1 ≠ M.label z.1 z.2) ∧
      (∀ z ∈ q, M.H.edge b z.1 ≠ M.label z.1 z.2) := by
  classical
  let miss (a : Fin M.m) := ∀ z ∈ q, M.H.edge a z.1 ≠ M.label z.1 z.2
  let L := (List.finRange M.m).filter fun e => decide (miss e)
  have mem (e) : e ∈ L ↔ miss e := by simp [L,List.mem_finRange]
  let G := M.H.subgraph L
  apply Classical.byContradiction
  intro impossible
  have hi : G.IsIntersecting := by
    intro i j
    exact Classical.byContradiction fun ne => impossible ⟨_,_,ne,
      (mem _).mp (List.getElem_mem (l := L) i.isLt),(mem _).mp (List.getElem_mem (l := L) j.isLt)⟩
  have small : G.HasTransversalAtMost 3 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨f,hf⟩ := projectedMatching_of_noCover no 0 1
    obtain ⟨s,hs,hit⟩ := White.projectionLemma hi f hf
    exact no ⟨s,by omega,hit⟩
  obtain ⟨s,hs,hit⟩ := small
  apply M.noCover
  refine ⟨(q.map fun z => (z.1,M.label z.1 z.2)) ++ s,by simp; omega,fun e => ?_⟩
  by_cases hm : miss e
  · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem e).mpr hm)
    obtain ⟨p,hp,he⟩ := hit ⟨j,hj⟩
    exact ⟨p,List.mem_append_right _ hp,by simpa [G,subgraph,eq] using he⟩
  · exact Classical.byContradiction fun no => hm (fun z hz eq =>
      no ⟨_,List.mem_append_left _ (List.mem_map_of_mem hz),eq⟩)

/-- A prescribed finite equality pattern can be assigned arbitrary labels. -/
noncomputable def fromPattern (H : PartiteHypergraph 4 m) (hm : H.MatchingAtMost 2)
    (no : ¬ H.HasTransversalAtMost 5) (B : Board)
    (e : (a : Row) → a ∈ B → Fin m)
    (rel : ∀ a ha b hb p, H.edge (e a ha) p = H.edge (e b hb) p ↔ val a p = val b p) :
    Model B := by
  classical
  let seen (p : Fin 4) (v : Nat) := ∃ a ∈ B, val a p = v
  let idx (p v) (h : seen p v) := e h.choose h.choose_spec.1
  let lim (p : Fin 4) := 1 + ((List.finRange m).map fun i => H.edge i p).sum
  have bound i p : H.edge i p < lim p := by
    have hx : H.edge i p ∈ (List.finRange m).map (fun j => H.edge j p) :=
      List.mem_map_of_mem (a := i) (List.mem_finRange _)
    have le (a : Nat) (l : List Nat) (h : a ∈ l) : a ≤ l.sum := by
      induction l with
      | nil => simp at h
      | cons b l ih => rcases List.mem_cons.mp h with rfl|h <;> simp [List.sum_cons] <;>
                          first | omega | exact Nat.le_trans (ih h) (Nat.le_add_left ..)
    have := le _ _ hx
    dsimp [lim]; omega
  let lab p v := if h : seen p v then H.edge (idx p v h) p else lim p + v
  have eq (a : Row) (ha : a ∈ B) (p) : lab p (val a p) = H.edge (e a ha) p := by
    have h : seen p (val a p) := ⟨a,ha,rfl⟩
    exact (dite_eq_left h).trans ((rel _ _ _ _ _).mpr h.choose_spec.2)
  refine ⟨m,H,hm,no,lab,?_,fun a ha => ⟨e a ha,fun p => (eq a ha p).symm⟩⟩
  intro p v w he
  by_cases hv : seen p v <;> by_cases hw : seen p w
  · have h := (rel hv.choose hv.choose_spec.1 hw.choose hw.choose_spec.1 p).mp (by simpa [lab,hv,hw,idx] using he)
    exact hv.choose_spec.2.symm.trans (h.trans hw.choose_spec.2)
  · have := bound (idx p v hv) p
    simp [lab,hv,hw] at he; omega
  · have := bound (idx p w hw) p
    simp [lab,hv,hw] at he; omega
  · simpa [lab,hv,hw] using he

abbrev Labels := Fin 4 → Nat → Nat
def Faithful (l : Labels) := ∀ p u v, l p u = l p v → u = v

/-- A tag smaller than the bound names an old vertex. The bound itself names
a fresh vertex. Tags only record equalities that the current board can see. -/
def Tags (l : Labels) (d x a : Fin 4 → Nat) :=
  ∀ p, x p ≤ d p ∧ ∀ v < d p, x p = v ↔ a p = l p v

theorem tag_exists (l : Labels) (hl : Faithful l) (d a : Fin 4 → Nat) :
    ∃ x, Tags l d x a := by
  classical
  let seen p := ∃ v < d p, a p = l p v
  let x p := if h : seen p then h.choose else d p
  refine ⟨x,fun p => ?_⟩
  by_cases h : seen p
  · refine ⟨by simpa [x,h] using Nat.le_of_lt h.choose_spec.1,?_⟩
    intro v _
    simp only [x,dite_eq_left h]
    exact ⟨fun eq => eq ▸ h.choose_spec.2,fun eq => hl _ _ _ (h.choose_spec.2.symm.trans eq)⟩
  · simp only [x,dite_eq_right h,Nat.le_refl,true_and]
    intro v hv
    exact ⟨fun eq => False.elim (by omega),fun eq => False.elim (h ⟨v,hv,eq⟩)⟩

private def swap (u v z : Nat) := if z = u then v else if z = v then u else z
private theorem swap_inj (u v x y) (h : swap u v x = swap u v y) : x = y := by
  unfold swap at h; grind

theorem tag_lift {l : Labels} (hl : Faithful l) {d x a} (hx : Tags l d x a) :
    ∃ l' : Labels, Faithful l' ∧ (∀ p v, v < d p → l' p v = l p v) ∧
      ∀ p, l' p (x p) = a p := by
  let l' p v := if x p = d p then swap (l p (d p)) (a p) (l p v) else l p v
  refine ⟨l',fun p u v eq => ?_,fun p v hv => ?_,fun p => ?_⟩
  · by_cases h : x p = d p <;> simp [l',h] at eq
    · exact hl _ _ _ (swap_inj _ _ _ _ eq)
    · exact hl _ _ _ eq
  · by_cases h : x p = d p
    · have ne : l p v ≠ l p (d p) := fun eq => (Nat.ne_of_lt hv) (hl _ _ _ eq)
      have na : l p v ≠ a p := fun eq => (Nat.ne_of_lt hv) (((hx p).2 v hv).mpr eq.symm ▸ h)
      simp [l',h,swap,ne,na]
    · simp [l',h]
  · by_cases h : x p = d p
    · simp [l',h,swap]
    · have lt := Nat.lt_of_le_of_ne (hx p).1 h
      simpa [l',h] using (((hx p).2 _ lt).mp rfl).symm

def asRow (x : Fin 4 → Nat) : Row := (List.finRange 4).map x
@[simp] theorem val_asRow (x : Fin 4 → Nat) (p : Fin 4) : val (asRow x) p = x p := by
  simp [val,asRow,p.isLt]

theorem lift_one (M : Model B) {d x} {a : Fin M.m}
    (bound : ∀ b ∈ B, ∀ p, val b p < d p)
    (hx : Tags M.label d x (M.H.edge a)) : Nonempty (Model (asRow x :: B)) := by
  obtain ⟨l,inj,old,real⟩ := tag_lift M.inj hx
  refine ⟨{ M with label := l, inj := inj, present := ?_ }⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact ⟨a,fun p => by simpa using (real p).symm⟩
  · obtain ⟨i,hi⟩ := M.present b hb
    exact ⟨i,fun p => (hi p).trans (old _ _ (bound _ hb p)).symm⟩

def secondTag (d x y : Fin 4 → Nat) (p : Fin 4) :=
  if x p = d p ∧ y p = d p then d p + 1 else y p

theorem lift_pair (M : Model B) {d x y} {a b : Fin M.m} (miss : ¬M.H.EdgesIntersect a b)
    (bound : ∀ c ∈ B, ∀ p, val c p < d p)
    (hx : Tags M.label d x (M.H.edge a)) (hy : Tags M.label d y (M.H.edge b)) :
    Nonempty (Model (asRow (secondTag d x y) :: asRow x :: B)) := by
  obtain ⟨l,inj,old,real⟩ := tag_lift M.inj hx
  let d' p := if x p = d p then d p + 1 else d p
  have hy' : Tags l d' (secondTag d x y) (M.H.edge b) := by
    intro p
    have lx := (hx p).1
    have ly := (hy p).1
    by_cases ex : x p = d p <;> by_cases ey : y p = d p
    all_goals simp only [secondTag,d',ex,ey,ite_true,ite_false,and_self,and_false,false_and] <;> constructor
    all_goals first | omega | skip
    all_goals intro v hv
    all_goals by_cases vl : v < d p
    all_goals first
      | rw [old _ _ vl]; have he := (hy p).2 v vl; grind
      | have ev : v = x p := by omega
        subst v
        rw [real]
        have ne : M.H.edge b p ≠ M.H.edge a p := fun e => miss ⟨p,e.symm⟩
        grind
  obtain ⟨l',inj',old',real'⟩ := tag_lift inj hy'
  have le (p) : d p ≤ d' p := by simp [d']; split <;> omega
  refine ⟨{ M with label := l', inj := inj', present := ?_ }⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact ⟨b,fun p => by simpa using (real' p).symm⟩
  rcases List.mem_cons.mp hc with rfl|hc
  · refine ⟨a,fun p => ?_⟩
    have u := (hx p).1
    have lt : x p < d' p := by dsimp [d']; split <;> omega
    simpa [old' _ _ lt] using (real p).symm
  · obtain ⟨i,hi⟩ := M.present c hc
    exact ⟨i,fun p => (hi p).trans ((old' _ _ (Nat.lt_of_lt_of_le (bound _ hc p) (le p))).trans
      (old _ _ (bound _ hc p))).symm⟩

end RyserNonIntersecting.WhiteSearch
