import ReedTriangleFree.Restriction

namespace ReedTriangleFree
namespace FinGraph

variable {n : Nat} (G : FinGraph n)

/-- Enumerate independent subsets by branching on inclusion of the next vertex. -/
def independentSets : List (Fin n) → List (List (Fin n))
  | [] => [[]]
  | u :: us =>
    let rest := independentSets us
    rest ++ (rest.filter fun xs => xs.all fun v => !(G.adj u v)).map (u :: ·)

theorem independentSets_complete (s : Fin n → Bool)
    (hs : ∀ u v, s u = true → s v = true → G.adj u v = false) (vs : List (Fin n)) :
    vs.filter s ∈ G.independentSets vs := by
  induction vs with
  | nil => simp [independentSets]
  | cons u us ih =>
    cases h : s u with
    | false => simp [independentSets, h, ih]
    | true =>
      simp [independentSets, h, ih]
      exact Or.inr fun x _ hx => hs u x h hx

/-- Finite search for an independent set whose deletion leaves maximum degree at most d. -/
def hasIndependentDeletion (d : Nat) : Bool :=
  (G.independentSets (List.finRange n)).any fun xs =>
    (List.finRange n).all fun v => xs.contains v ||
      decide (((List.finRange n).countP fun w => G.adj v w && !xs.contains w) ≤ d)

theorem independentDeletion_complete (s : Fin n → Bool) (d : Nat)
    (hs : ∀ u v, s u = true → s v = true → G.adj u v = false)
    (degree : ∀ v, s v = false → G.neighborsIn s v false ≤ d) :
    G.hasIndependentDeletion d = true := by
  let xs := (List.finRange n).filter s
  have membership (w : Fin n) : xs.contains w = s w := by
    cases h : s w <;> simp_all [xs]
  apply List.any_eq_true.mpr
  refine ⟨xs, G.independentSets_complete s hs _, List.all_eq_true.mpr ?_⟩
  intro v _
  change (xs.contains v || decide (((List.finRange n).countP fun w => G.adj v w && !xs.contains w) ≤ d)) = true
  simp only [membership]
  cases h : s v
  · simpa [neighborsIn] using degree v h
  · simp

/-- A maximal independent set, expressed as independence plus domination of its complement. -/
theorem maximal_independent :
    ∃ s : Fin n → Bool, (∀ u v, s u = true → s v = true → G.adj u v = false) ∧
      ∀ u, s u = false → ∃ v, s v = true ∧ G.adj u v = true := by
  classical
  let Sets := {s : Fin n → Bool // ∀ u v, s u = true → s v = true → G.adj u v = false}
  let empty : Sets := ⟨fun _ => false, by simp⟩
  let out (s : Fin n → Bool) := (List.finRange n).filter (fun v => !s v)
  obtain ⟨S, best⟩ := minimize (fun s : Sets => (out s.val).length) empty
  refine ⟨S.val,S.property,fun u hu => ?_⟩
  apply Classical.byContradiction
  intro no
  have away (v) (hv : S.val v = true) : G.adj u v = false := by
    cases e : G.adj u v
    · rfl
    · exact False.elim (no ⟨v,hv,e⟩)
  let t := fun v => decide (v = u) || S.val v
  have ind : ∀ a b, t a = true → t b = true → G.adj a b = false := by
    intro a b ha hb
    simp only [t,Bool.or_eq_true,decide_eq_true_eq] at ha hb
    rcases ha with e|ha <;> rcases hb with f|hb
    · simp [e,f,G.loopless]
    · simpa [e] using away b hb
    · simpa [f,G.symm a u] using away a ha
    · exact S.property a b ha hb
  have smaller : ((out S.val).filter (fun w => decide (w ≠ u))).length < (out S.val).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨u, by simp [out,hu],by simp⟩
  have same : out t = (out S.val).filter (fun w => decide (w ≠ u)) := by
    simp [out,t,List.filter_filter]
  have least := best (⟨t,ind⟩ : Sets)
  change (out S.val).length ≤ (out t).length at least
  rw [same] at least
  omega

end FinGraph

namespace IndependentBarrier

private def steps : List Nat := [1,4,7,10,13]

def graph : FinGraph 14 where
  adj u v := steps.contains ((14+v.val-u.val)%14)
  loopless := by decide
  symm := by decide

theorem regular : ∀ v, graph.deg v = 5 := by decide

theorem triangleFree : graph.TriangleFree := by unfold FinGraph.TriangleFree; decide

theorem colorable : graph.Colorable 3 := by
  let c (u : Fin 14) : Fin 3 := if u.val = 12 then 0 else if u.val = 13 then 1
    else ⟨(2*u.val)%3, Nat.mod_lt _ (by decide)⟩
  exact ⟨c, by decide +revert⟩

set_option maxRecDepth 100000 in
/-- Even 5-regularity and triangle-freeness do not guarantee this stronger partition. -/
theorem no_independent_deletion :
    ¬ ∃ s : Fin 14 → Bool,
      (∀ u v, s u = true → s v = true → graph.adj u v = false) ∧
      (∀ v, s v = false → graph.neighborsIn s v false ≤ 3) := by
  rintro ⟨s, hi, hd⟩
  have absent : graph.hasIndependentDeletion 3 = false := by decide
  rw [graph.independentDeletion_complete s 3 hi hd] at absent
  contradiction

end IndependentBarrier
end ReedTriangleFree
