import ErdosGyarfas.PathGirth

namespace ErdosGyarfas.GirthForcing
open ForcingTree

def Impossible (k g : Nat) (s : State) : Prop :=
  ∀ {n} (G : FinGraph n), G.MinDegAtLeast 3 → G.IsPkFree k →
    (∀ l, l < g → ¬G.HasCycleOfLen l) → ∀ f, Models G s f → False

/-- A leaf records either a cycle below the assumed girth or a forbidden induced path. -/
def check (k g : Nat) (refs : List State) (s : State) : Tree → Bool
  | .use i => decide (refs[i]? = some s)
  | .split a b y z => check k g refs (s.set a b true) y && check k g refs (s.set a b false) z
  | .grow u t => decide (u < s.size ∧ (s.candidates u).length ≤ 2) &&
      check k g refs (s.extend.set u s.size true) t
  | .cycle _ p => decide (p.length < g ∧ 3 ≤ p.length ∧ Names s p ∧ cycleEdges s p = true)
  | .path p => decide (p.length = k ∧ Names s p ∧ ∀ i j : Fin p.length, i ≠ j →
      s.lookup p[i.val] p[j.val] = some (decide (i.val+1=j.val ∨ j.val+1=i.val)))

theorem block {k g s} (refs : List State) (children : ∀ r ∈ refs, Impossible k g r)
    (t : Tree) (ok : check k g refs s t = true) : Impossible k g s := by
  intro n G md free none f model
  induction t generalizing s f with
  | use i => exact children s (List.mem_of_getElem? (of_decide_eq_true ok)) G md free none f model
  | grow u t ih =>
    obtain ⟨bound,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ub,few⟩ := of_decide_eq_true bound
    obtain ⟨_,h⟩ := model.grow md ub few
    exact ih rest _ h
  | split a b y z iy iz =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    cases e : G.adj (f a) (f b) with
    | true => exact iy yes f (model.set e)
    | false => exact iz no f (model.set e)
  | cycle e p =>
    obtain ⟨below,lo,names,edges⟩ := of_decide_eq_true ok
    exact none _ below (cycleWitness model lo names edges)
  | path p =>
    obtain ⟨rfl,⟨bounded,distinct⟩,edges⟩ := of_decide_eq_true ok
    have bound (i : Fin p.length) : p[i.val] < s.size :=
      of_decide_eq_true (List.all_eq_true.mp bounded _ (List.getElem_mem i.isLt))
    apply free
    refine ⟨fun i => f p[i.val],?_,?_⟩
    · intro i j eq
      exact Fin.ext (distinct.getElem_inj.mp (model.inj _ _ (bound i) (bound j) eq))
    · intro i j
      by_cases same : i = j
      · subst j; simp [G.loopless]
      · rw [model.adj _ _ _ (bound i) (bound j) (edges i j same)]
        simp

def Certified (k g : Nat) : List State → Prop
  | [] => True
  | s :: ss => Impossible k g s ∧ Certified k g ss

theorem fromList {k g refs} (h : Certified k g refs) : ∀ r ∈ refs, Impossible k g r := by
  induction refs with
  | nil => simp
  | cons r rs ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

theorem minimalCycle {n k} {G : FinGraph n} {l} (c : G.HasCycleOfLen l) (hl : l ≤ k) :
    ∃ g, g ≤ k ∧ G.HasCycleOfLen g ∧ ∀ j, j < g → ¬G.HasCycleOfLen j := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases prior : ∃ j, j < l ∧ G.HasCycleOfLen j
    · obtain ⟨j,hj,cj⟩ := prior
      exact ih j hj cj (by omega)
    · exact ⟨l,hl,c,fun j hj cj => prior ⟨j,hj,cj⟩⟩

end ErdosGyarfas.GirthForcing
