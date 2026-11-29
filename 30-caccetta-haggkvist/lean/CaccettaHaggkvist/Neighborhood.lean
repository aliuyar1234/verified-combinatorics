import CaccettaHaggkvist.BlowupDensity
import CaccettaHaggkvist.Targets

namespace CaccettaHaggkvist.Density

def indicator (b : Bool) : Int := if b then 1 else 0

theorem sum_indicator (l : List α) (f : α → Bool) :
    s l (fun x => indicator (f x)) = ((l.filter f).length : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [s, indicator, h] at * <;> omega

def restrictGraph {n} (G : OrientedGraph n) (l : List (Fin n)) :
    OrientedGraph l.length where
  arc i j := G.arc l[i.val] l[j.val]
  loopless i := G.loopless _
  asymm i j := G.asymm _ _

private theorem sum_filter (l : List α) (f : α → Bool) (g : α → Int) :
    s (l.filter f) g = s l (fun x => if f x then g x else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [s, h] at * <;> exact ih

theorem shorter (f : α → Bool) (l : List α) (t : α) (ht : t ∈ l) (hf : f t = false) :
    (l.filter f).length < l.length := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    have le := List.length_filter_le f l
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [hf]; omega
    · specialize ih ht
      cases h : f a
      · simpa only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.length_cons] using Nat.lt_succ_of_lt ih
      · simpa only [List.filter_cons, h, ↓reduceIte, List.length_cons] using Nat.succ_lt_succ ih

private theorem small_vertex {n p q} (G : OrientedGraph n) (hf : ¬G.HasDirectedTriangle)
    (ih : ∀ k, k < n → 0 < k → ∀ H : OrientedGraph k, H.MinOutDegRatio p q → H.HasDirectedTriangle)
    (l : List (Fin n)) (hp : 0 < l.length) (hlt : l.length < n) :
    ∃ u ∈ l, (q : Int) * s l (fun x => indicator (G.arc u x)) < (p : Int)*l.length := by
  let H := restrictGraph G l
  have hh : ¬H.MinOutDegRatio p q := by
    intro h
    obtain ⟨a,b,c,hab,hbc,hca⟩ := ih _ hlt hp H h
    exact hf ⟨l[a.val],l[b.val],l[c.val],hab,hbc,hca⟩
  apply Classical.byContradiction
  intro h
  apply hh; intro i
  have hmem := List.getElem_mem (l := l) i.isLt
  have hbound : (p : Int)*l.length ≤ (q : Int)*s l (fun x => indicator (G.arc l[i.val] x)) := by
    apply Int.le_of_not_gt; intro hbad; exact h ⟨_,hmem,hbad⟩
  rw [sum_indicator] at hbound
  have hmap : (List.finRange l.length).map (fun j => l[j.val]) = l := by
    apply List.ext_getElem <;> simp
  have heq : H.outDeg i = (l.filter (G.arc l[i.val])).length := by
    unfold OrientedGraph.outDeg
    have e := congrArg (fun xs : List (Fin n) => (xs.filter (G.arc l[i.val])).length) hmap
    simpa [List.filter_map, Function.comp_def, H, restrictGraph] using e
  rw [heq]; omega

def inside {n} (G : OrientedGraph n) (parents : List (Fin n)) (v : Fin n) : Bool :=
  parents.all (fun t => G.arc t v)

def allowed {n} (G : OrientedGraph n) (parents : List (Fin n)) (v : Fin n) : Bool :=
  parents.all (fun t => !(G.arc v t))

def locTerm {n} (G : OrientedGraph n) (p q : Nat) (parents : List (Fin n)) (v : Fin n) : Int :=
  if inside G parents v then 0 else (q : Int)*indicator (allowed G parents v) - p

private theorem dominated {n} (G : OrientedGraph n) (hf : ¬G.HasDirectedTriangle)
    (parents : List (Fin n)) (w : Fin n) (hw : ∀ t ∈ parents, t = w ∨ G.arc t w = true)
    (x : Fin n) (hx : G.arc w x = true) : allowed G parents x = true := by
  apply List.all_eq_true.mpr; intro t ht
  rcases hw t ht with rfl | he
  · simp [G.asymm _ _ hx]
  · cases h : G.arc x t
    · rfl
    · exact False.elim (hf ⟨t,w,x,he,hx,h⟩)

theorem local_sum_of_witness {n p q} (G : OrientedGraph n) (hf : ¬G.HasDirectedTriangle)
    (hd : G.MinOutDegRatio p q) (parents : List (Fin n))
    (variant : ∃ u, (∀ t ∈ parents, t = u ∨ G.arc t u = true) ∧
      (q : Int)*s ((List.finRange n).filter (inside G parents)) (fun x => indicator (G.arc u x))
        ≤ (p : Int)*((List.finRange n).filter (inside G parents)).length) :
    0 ≤ s (List.finRange n) (locTerm G p q parents) := by
  let vs := List.finRange n
  obtain ⟨u, hu, hlocal⟩ := variant
  let f := inside G parents
  let out := fun x => indicator (G.arc u x)
  have hglobal : (p : Int)*vs.length ≤ (q : Int)*s vs out := by
    have hh := hd u
    change p*n ≤ q*((List.finRange n).filter (G.arc u)).length at hh
    simp only [vs,out,sum_indicator,List.length_finRange]; omega
  have hterm (x : Fin n) : 0 ≤ locTerm G p q parents x +
      (p : Int) - (q : Int)*out x - (p : Int)*indicator (f x) +
      (q : Int)*(if f x then out x else 0) := by
    have hd' := dominated G hf parents u hu x
    cases ha : G.arc u x <;> cases hb : inside G parents x <;> cases hc : allowed G parents x <;>
      simp_all [locTerm,f,out,indicator] <;> omega
  have ht := s_nonneg vs _ hterm
  simp only [Int.sub_eq_add_neg, s_add, s_mul, s_neg, s_const, sum_indicator, ←sum_filter] at ht
  change (q : Int)*s (vs.filter f) out ≤ (p : Int)*(vs.filter f).length at hlocal
  rw [Int.mul_comm (vs.length : Int)] at ht
  change 0 ≤ s vs _
  omega

theorem local_sum {n p q} (G : OrientedGraph n) (hf : ¬G.HasDirectedTriangle)
    (hd : G.MinOutDegRatio p q)
    (ih : ∀ k, k < n → 0 < k → ∀ H : OrientedGraph k, H.MinOutDegRatio p q → H.HasDirectedTriangle)
    (parents : List (Fin n)) (ne : parents ≠ []) (w : Fin n)
    (hw : ∀ t ∈ parents, t = w ∨ G.arc t w = true) :
    0 ≤ s (List.finRange n) (locTerm G p q parents) := by
  let vs := List.finRange n
  let S := vs.filter (inside G parents)
  have variant : ∃ u, (∀ t ∈ parents, t = u ∨ G.arc t u = true) ∧
      (q : Int)*s S (fun x => indicator (G.arc u x)) ≤ (p : Int)*S.length := by
    by_cases hs : S = []
    · exact ⟨w, hw, by simp [hs,s]⟩
    · have ltN : S.length < n := by
        obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil parents ne
        have hnot : inside G parents t = false := by
          cases h : inside G parents t
          · rfl
          · exact absurd (List.all_eq_true.mp h t ht) (by simp [G.loopless])
        have hmem : t ∈ vs := by simp [vs]
        have hl := shorter (inside G parents) vs t hmem hnot
        simpa [S,vs] using hl
      obtain ⟨u,hu,hu'⟩ := small_vertex G hf ih S (by exact List.length_pos_iff.mpr hs) ltN
      exact ⟨u,fun t ht => Or.inr (List.all_eq_true.mp (List.mem_filter.mp hu).2 t ht),Int.le_of_lt hu'⟩
  exact local_sum_of_witness G hf hd parents variant

end CaccettaHaggkvist.Density
