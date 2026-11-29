import ErdosGyarfas.ForcingTree

namespace ErdosGyarfas.PathGirth

structure Chain {n} (G : FinGraph n) (l : Nat) where
  vertex : Fin l → Fin n
  inj : ∀ i j, vertex i = vertex j → i = j
  edge : ∀ i j : Fin l, i.val + 1 = j.val → G.adj (vertex i) (vertex j) = true

theorem chordCycle {n l} {G : FinGraph n} (p : Chain G l) (i j : Fin l)
    (apart : i.val+2 ≤ j.val) (chord : G.adj (p.vertex j) (p.vertex i) = true) :
    G.HasCycleOfLen (j.val-i.val+1) := by
  let length := j.val-i.val+1
  let atPos (a : Fin length) : Fin l := ⟨i.val+a.val, by have := a.isLt; dsimp [length] at this; omega⟩
  refine ⟨by omega,fun a => p.vertex (atPos a),?_,?_⟩
  · intro a b eq
    have same := congrArg Fin.val (p.inj _ _ eq)
    exact Fin.ext (Nat.add_left_cancel same)
  · intro a
    change G.adj (p.vertex (atPos a)) (p.vertex (atPos ⟨(a.val+1)%length, _⟩)) = true
    by_cases last : a.val+1 = length
    · have eq : atPos a = j := Fin.ext (by change i.val+a.val=j.val; dsimp [length] at last; omega)
      have first : atPos ⟨(a.val+1)%length,Nat.mod_lt _ (by dsimp [length]; omega)⟩ = i := by
        apply Fin.ext
        simp [atPos,last]
      simpa only [eq,first] using chord
    · apply p.edge
      have lt : a.val+1 < length := by have := a.isLt; omega
      simp [atPos,Nat.mod_eq_of_lt lt,Nat.add_assoc]

private theorem induced {n l k} {G : FinGraph n} (p : Chain G l) (bound : l ≤ k)
    (none : ∀ L, L ≤ k → ¬G.HasCycleOfLen L) : G.HasInducedPath l := by
  refine ⟨p.vertex,p.inj,?_⟩
  intro i j
  constructor
  · intro e
    have distinct := Local.distinct e
    have ne : i.val ≠ j.val := fun eq => distinct (congrArg p.vertex (Fin.ext eq))
    apply Classical.byContradiction
    intro absent
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact none _ (by have := j.isLt; omega) (chordCycle p i j (by omega) (Local.reverse e))
    · exact none _ (by have := i.isLt; omega) (chordCycle p j i (by omega) e)
  · rintro (forward | backward)
    · exact p.edge i j forward
    · exact Local.reverse (p.edge j i backward)

private theorem extend {n l k} {G : FinGraph n} (p : Chain G (l+1))
    (bound : l+1 ≤ k) (md : G.MinDegAtLeast 2)
    (none : ∀ L, L ≤ k → ¬G.HasCycleOfLen L) : Nonempty (Chain G (l+2)) := by
  let second : Fin (l+1) := ⟨min 1 l,by omega⟩
  obtain ⟨w,edge,out⟩ := Local.neighborOutside (G := G) (p.vertex 0) [p.vertex second]
    (by have := md (p.vertex 0); simp; omega)
  have fresh (i : Fin (l+1)) : w ≠ p.vertex i := by
    intro eq
    by_cases zero : i.val = 0
    · have same : i = 0 := Fin.ext zero
      exact (Local.distinct edge).symm (eq.trans (congrArg p.vertex same))
    by_cases one : i.val = 1
    · have same : i = second := Fin.ext (by have := i.isLt; dsimp [second]; omega)
      exact out (by simp [eq,same])
    · have cycle := chordCycle p 0 i (by simp; omega) (by simpa [eq] using Local.reverse edge)
      exact none _ (by have := i.isLt; simp; omega) cycle
  refine ⟨⟨Fin.cases w p.vertex,?_,?_⟩⟩
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · intro eq; exact False.elim (fresh b eq)
    · intro eq; exact False.elim (fresh a eq.symm)
    · intro eq; exact congrArg Fin.succ (p.inj a b eq)
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · intro eq
      have same : b = 0 := Fin.ext (by simpa using eq.symm)
      subst b
      exact Local.reverse edge
    · simp
    · intro eq
      exact p.edge a b (by simpa using eq)

theorem shortCycle {n k} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 2)
    (free : G.IsPkFree k) : ∃ L, L ≤ k ∧ G.HasCycleOfLen L := by
  apply Classical.byContradiction
  intro no
  have none : ∀ L, L ≤ k → ¬G.HasCycleOfLen L := fun L h c => no ⟨L,h,c⟩
  have build (t : Nat) (ht : t+1 ≤ k) : Nonempty (Chain G (t+1)) := by
    induction t with
    | zero =>
      exact ⟨⟨fun _ => ⟨0,pos⟩,fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega), fun i j h => by
        have := i.isLt; have := j.isLt; omega⟩⟩
    | succ t ih =>
      obtain ⟨p⟩ := ih (by omega)
      exact extend p (by omega) md none
  cases k with
  | zero => exact free ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t =>
    obtain ⟨p⟩ := build t (Nat.le_refl _)
    exact free (induced p (Nat.le_refl _) none)

open ForcingTree

private def cyclic (l i j : Nat) :=
  decide (i+1=j ∨ j+1=i ∨ (i=0 ∧ j=l-1) ∨ (i=l-1 ∧ j=0))

def seedCheck (l : Nat) (s : State) :=
  decide (s.size = l) && (List.range l).all fun i => (List.range l).all fun j =>
    match s.lookup i j with
    | none => true
    | some b => b == cyclic l i j

theorem shortestSeed {n l s} {G : FinGraph n} (cyc : G.HasCycleOfLen l)
    (minimal : ∀ t, t < l → ¬G.HasCycleOfLen t) (ok : seedCheck l s = true) :
    ∃ f, Models G s f := by
  obtain ⟨size,rows⟩ := Bool.and_eq_true_iff.mp ok
  have hs := of_decide_eq_true size
  obtain ⟨lo,p,inj,edges⟩ := cyc
  let f (i : Nat) := p ⟨i%l,Nat.mod_lt _ (by omega)⟩
  have follow (i j : Fin l) (eq : i.val+1 = j.val) : G.adj (p i) (p j) = true := by
    have same : (⟨(i.val+1)%l,Nat.mod_lt _ (by omega)⟩ : Fin l) = j :=
      Fin.ext (by simp [eq,Nat.mod_eq_of_lt j.isLt])
    simpa only [same] using edges i
  let chain : Chain G l := ⟨p,inj,follow⟩
  have wrapEdge (i j : Fin l) (hi : i.val = l-1) (hj : j.val = 0) : G.adj (p i) (p j) = true := by
    have same : (⟨(i.val+1)%l,Nat.mod_lt _ (by omega)⟩ : Fin l) = j :=
      Fin.ext (by simp [show i.val+1=l by omega,hj])
    simpa only [same] using edges i
  refine ⟨f,?_,?_⟩
  · intro i j hi hj eq
    rw [hs] at hi hj
    have same := congrArg Fin.val (inj _ _ eq)
    simpa [f,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using same
  · intro i j b hi hj hv
    rw [hs] at hi hj
    have entry := List.all_eq_true.mp (List.all_eq_true.mp rows i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    have eq : b = cyclic l i j := by simpa [hv] using entry
    rw [eq]
    simp only [f,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
    apply Bool.eq_iff_iff.mpr
    simp only [cyclic,decide_eq_true_eq]
    constructor
    · intro e
      have neq : i ≠ j := by rintro rfl; simp [G.loopless] at e
      apply Classical.byContradiction
      intro bad
      rcases Nat.lt_or_gt_of_ne neq with lt | gt
      · exact minimal (j-i+1) (by omega) (chordCycle chain ⟨i,hi⟩ ⟨j,hj⟩ (by simp; omega) (Local.reverse e))
      · exact minimal (i-j+1) (by omega) (chordCycle chain ⟨j,hj⟩ ⟨i,hi⟩ (by simp; omega) e)
    · rintro (eq|eq|⟨a,b⟩|⟨a,b⟩)
      · exact follow ⟨i,hi⟩ ⟨j,hj⟩ eq
      · exact Local.reverse (follow ⟨j,hj⟩ ⟨i,hi⟩ eq)
      · exact Local.reverse (wrapEdge ⟨j,hj⟩ ⟨i,hi⟩ b a)
      · exact wrapEdge ⟨i,hi⟩ ⟨j,hj⟩ a b

end ErdosGyarfas.PathGirth
