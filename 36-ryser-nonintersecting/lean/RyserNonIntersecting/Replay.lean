import RyserNonIntersecting.Forcing

namespace RyserNonIntersecting.Replay

/-- A part is represented by the list of labels of the old rows in that part.
The list of parts has exactly five entries in the rank-five application. -/
abbrev Row := List Nat
abbrev Board := List Row
abbrev Query := List (Nat × Nat)

def atPart (a : Row) (i : Nat) : Nat := a[i]?.getD 0

def bounds (r : Nat) (A : Board) : Row :=
  (List.range r).map fun i => A.foldl (fun n a => max n (atPart a i + 1)) 0

def choices : Row → List Row
  | [] => [[]]
  | d :: ds => (List.range (d+1)).flatMap fun x => (choices ds).map (x :: ·)

def hits (x : Row) (q : Query) : Bool := q.any fun (i,v) => atPart x i == v

def overlap (x y : Row) : Nat :=
  (x.zipWith (· == ·) y).count true

def permits (k : Nat) (A : Board) (x : Row) : Bool :=
  A.all fun a => let n := overlap x a; 0 < n && (n ≤ k || x == a)

private theorem memChoices {x d : Row} (h : x.length = d.length)
    (hb : ∀ i, i < x.length → atPart x i ≤ atPart d i) : x ∈ choices d := by
  induction x generalizing d with
  | nil => cases d <;> simp_all [choices]
  | cons x xs ih =>
    cases d with
    | nil => simp at h
    | cons y ys =>
      have hxy := hb 0 (by simp)
      change x ≤ y at hxy
      apply List.mem_flatMap.mpr
      refine ⟨x, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨xs, ?_, rfl⟩⟩
      apply ih (by simpa using h)
      intro i hi
      exact hb (i+1) (by simpa using hi)

private def swapTo (d v z : Nat) : Nat :=
  if v < d then z else if z = v then d else if z = d then v else z

private theorem swapTwice (d v z : Nat) : swapTo d v (swapTo d v z) = z := by
  unfold swapTo
  grind

private theorem swapBound (d v : Nat) : swapTo d v v ≤ d := by
  unfold swapTo
  grind

private theorem swapOld {d v z : Nat} (h : z < d) : swapTo d v z = z := by
  unfold swapTo
  split <;> simp_all <;> grind

private theorem foldBound {as : Board} (a : Row) (i n : Nat) :
    a ∈ as → atPart a i < as.foldl (fun n a => max n (atPart a i + 1)) n := by
  have mono (ls : Board) (base : Nat) : base ≤ ls.foldl (fun n a => max n (atPart a i + 1)) base := by
    induction ls generalizing base with
    | nil => exact Nat.le_refl _
    | cons b bs ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _)
  induction as generalizing n with
  | nil => simp
  | cons b bs ih =>
    intro h
    rcases List.mem_cons.mp h with e | rest
    · subst b
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)) (mono bs _)
    · exact ih _ rest

def values {r m : Nat} (H : PartiteHypergraph r m) (a : Fin m) : Row :=
  (List.finRange r).map (H.edge a)

private theorem getValues (H : PartiteHypergraph r m) (a : Fin m) (i : Fin r) :
    atPart (values H a) i = H.edge a i := by
  simp [values, atPart, i.isLt]

private theorem values_congr {r : Nat} {a b : Fin r → Nat}
    (f : Fin r → Nat → Nat) (h : ∀ i v w, f i v = f i w ↔ v = w) :
    overlap ((List.finRange r).map (fun i => f i (a i)))
      ((List.finRange r).map (fun i => f i (b i))) =
    overlap ((List.finRange r).map a) ((List.finRange r).map b) := by
  generalize List.finRange r = ls
  induction ls with
  | nil => rfl
  | cons i is ih =>
    by_cases e : a i = b i
    · have he := (h i _ _).2 e
      simpa [overlap, List.zipWith, e, he] using ih
    · have he := fun hh => e ((h i _ _).1 hh)
      have ef : (f i (a i) == f i (b i)) = false := beq_eq_false_iff_ne.mpr he
      simpa [overlap, List.zipWith, e, ef] using ih

structure Model (r k : Nat) (A : Board) where
  m : Nat
  H : PartiteHypergraph r m
  intersect : H.IsIntersecting
  noCover : ¬ H.HasTransversalAtMost (r-1)
  limited : ∀ a b, let x := values H a; let y := values H b
                   0 < overlap x y ∧ (overlap x y ≤ k ∨ x = y)
  present : ∀ a ∈ A, ∃ e, values H e = a

private def castQuery (r : Nat) (q : Query) : List (Fin r × Nat) :=
  q.filterMap fun (i,v) => if h : i < r then some (⟨i,h⟩,v) else none

theorem step (M : Model r k A) (q : Query) (len : q.length ≤ r-1)
    (valid : ∀ p ∈ q, p.1 < r ∧ p.2 < atPart (bounds r A) p.1) :
    ∃ x ∈ choices (bounds r A), hits x q = false ∧ permits k A x = true ∧
      Nonempty (Model r k (x :: A)) := by
  obtain ⟨w, hw⟩ := PartiteHypergraph.avoidingEdge M.noCover (castQuery r q)
    (Nat.le_trans (List.length_filterMap_le _ _) len)
  let d (i : Fin r) := atPart (bounds r A) i
  let f (i : Fin r) := swapTo (d i) (M.H.edge w i)
  have inv (i) (z) : f i (f i z) = z := swapTwice ..
  have inj (i v z) : f i v = f i z ↔ v = z :=
    ⟨fun e => (inv i v).symm.trans ((congrArg (f i) e).trans (inv i z)), congrArg _⟩
  let G : PartiteHypergraph r M.m := ⟨fun a i => f i (M.H.edge a i)⟩
  have old (a) (ha : values M.H a ∈ A) : values G a = values M.H a := by
    apply List.map_congr_left
    intro i _
    apply swapOld
    have h := foldBound (values M.H a) i 0 ha
    simpa [d, bounds, atPart, List.getElem?_eq_getElem, i.isLt, values] using h
  have lim (a b) : 0 < overlap (values G a) (values G b) ∧
      (overlap (values G a) (values G b) ≤ k ∨ values G a = values G b) := by
    have he := values_congr (a := M.H.edge a) (b := M.H.edge b) f inj
    change overlap (values G a) (values G b) = _ at he
    rw [he]
    obtain ⟨pos, hh | hh⟩ := M.limited a b
    · exact ⟨pos, Or.inl hh⟩
    · refine ⟨pos, Or.inr (List.map_congr_left fun i _ => ?_)⟩
      apply (inj i _ _).2
      simpa only [getValues] using congrArg (fun x => atPart x i) hh
  refine ⟨values G w, ?_, ?_, ?_, ⟨⟨M.m, G, ?_, ?_, lim, ?_⟩⟩⟩
  · apply memChoices (by simp [values, bounds])
    intro j hj
    have hj' : j < r := by simpa [values] using hj
    exact (getValues G w ⟨j,hj'⟩) ▸ swapBound _ _
  · apply List.any_eq_false.mpr
    intro ⟨i,v⟩ hp
    obtain ⟨hi,hv⟩ := valid _ hp
    have mem : (⟨i,hi⟩,v) ∈ castQuery r q := List.mem_filterMap.mpr ⟨_,hp,by simp [hi]⟩
    have hn := hw _ mem
    have e : f ⟨i,hi⟩ v = v := swapOld hv
    have g := getValues G w ⟨i,hi⟩
    simp only [beq_iff_eq]
    rw [show atPart (values G w) i = _ from g, ← e]
    exact fun h => hn ((inj _ _ _).1 h)
  · apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨e,rfl⟩ := M.present a ha
    rw [← old e ha]
    simpa using lim w e
  · intro a b
    obtain ⟨i,h⟩ := M.intersect a b
    exact ⟨i, (inj i _ _).2 h⟩
  · rintro ⟨S,hs,hit⟩
    apply M.noCover
    let g (p : Fin r × Nat) := (p.1, f p.1 p.2)
    refine ⟨S.map g, by simpa using hs, ?_⟩
    intro a
    obtain ⟨p,hp,he⟩ := hit a
    exact ⟨g p, List.mem_map_of_mem hp, (inv _ _).symm.trans (congrArg (f _) he)⟩
  · intro y hy
    rcases List.mem_cons.mp hy with e | hy
    · exact ⟨w,e.symm⟩
    · obtain ⟨e,rfl⟩ := M.present y hy
      exact ⟨e,old e hy⟩

inductive Tree where
  | node (query : Query) (children : List Tree)

private def pairAll (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => p x y && pairAll p xs ys
  | _, _ => false

private theorem pairAll_spec (p : α → β → Bool) (xs : List α) (ys : List β)
    (h : pairAll p xs ys = true) (x : α) (hx : x ∈ xs) : ∃ y, p x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp [pairAll] at h
    | cons b bs =>
      obtain ⟨hab,ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hx with e | e
      · exact ⟨b,e ▸ hab⟩
      · exact ih bs ht e

def candidates (r k : Nat) (A : Board) (q : Query) :=
  (choices (bounds r A)).filter fun x => !hits x q && permits k A x

def check (r k : Nat) : Nat → Board → Tree → Bool
  | 0, _, _ => false
  | fuel+1, A, .node q kids =>
    q.length ≤ r-1 && q.all (fun (i,v) => i < r && v < atPart (bounds r A) i) &&
    pairAll (fun x t => check r k fuel (x::A) t) (candidates r k A q) kids

theorem check_sound (r k fuel : Nat) (A : Board) (t : Tree)
    (h : check r k fuel A t = true) (M : Model r k A) : False := by
  induction fuel generalizing A t with
  | zero => contradiction
  | succ fuel ih =>
    cases t with
    | node q kids =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨x,hx,hh,hp,⟨next⟩⟩ := step M q h.1.1 (fun ⟨i,v⟩ hq => h.1.2 (i,v) hq)
      have hc : x ∈ candidates r k A q := List.mem_filter.mpr ⟨hx,by simp [hh,hp]⟩
      obtain ⟨kid,hkid⟩ := pairAll_spec _ _ _ h.2 x hc
      exact ih _ kid hkid next

end RyserNonIntersecting.Replay
