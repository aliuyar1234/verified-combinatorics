import ErdosGyarfas.Diameter4
import ErdosGyarfas.DiameterForcing

namespace ErdosGyarfas.Diameter4
open ForcingTree
abbrev Reach {n} (G : FinGraph n) (d : Nat) (a b : Fin n) :=
  ∃ t, t ≤ d ∧ WalkOfLength G t a b

/-- In addition to a power-of-two cycle, a move can yield a cycle
discharged by the girth, bipartite coloring, or claw-free hypothesis. -/
inductive Alternative
  | shorter (girth : Nat)
  | odd
  | fourToEight

def Alternative.holds (a : Alternative) (L : Nat) : Prop :=
  match a with
  | .shorter g => L < g
  | .odd => L % 2 = 1
  | .fourToEight => 4 ≤ L ∧ L ≤ 8

instance (a L) : Decidable (Alternative.holds a L) := by
  cases a <;> unfold Alternative.holds <;> infer_instance

abbrev Outcome {n} (G : FinGraph n) (g : Alternative) :=
  ∃ L, (g.holds L ∨ IsPow2AtLeast4 L) ∧ G.HasCycleOfLen L

abbrev Closed (g : Alternative) (s : State) :=
  ∀ {n} (G : FinGraph n), G.MinDegAtLeast 3 → G.HasDiamAtMost4 →
    ∀ f, Models G s f → Outcome G g

inductive Witness
  | skip
  | cycle (vertices : List Nat)
  | last (child : Witness)
  | prior (i : Nat)
  | step (children : List Witness)
  deriving Inhabited

def check (g : Alternative) (refs : List State) (s : State) (d u v : Nat) (w : Witness) : Bool :=
  match w with
  | .skip => decide (d = 0 ∧ u ≠ v)
  | .cycle p => decide ((g.holds p.length ∨ p.length = 4 ∨ p.length = 8 ∨ p.length = 16) ∧
      3 ≤ p.length ∧ Names s p ∧ cycleEdges s p = true)
  | .prior i => decide (refs[i]? = some s)
  | .last child => match d with
    | 1 => decide (u ≠ v) && (s.lookup u v == some false || check g refs (s.set u v true) 0 v v child)
    | _ => false
  | .step cs => match d with
    | 0 => false
    | t+1 => decide (u ≠ v) && (List.range (s.size+1)).all fun i =>
        (i == u || decide (i < s.size ∧ s.lookup u i = some false)) || check g refs ((s.named i).set u i true) t i v (cs[i]?.getD .skip)
termination_by d

private theorem zeroEq {n a b} {G : FinGraph n} (h : WalkOfLength G 0 a b) : a = b := by
  cases h
  rfl

theorem checked {n g refs s d u v w} {G : FinGraph n} (md : G.MinDegAtLeast 3)
    (diam : G.HasDiamAtMost4) (prior : ∀ r ∈ refs, Closed g r)
    {f} (h : Models G s f) (hu : u < s.size) (hv : v < s.size)
    (reach : Reach G d (f u) (f v)) (ok : check g refs s d u v w = true) : Outcome G g := by
  cases w with
  | skip =>
    rw [check] at ok
    obtain ⟨rfl,ne⟩ := of_decide_eq_true ok
    obtain ⟨t,lt,walk⟩ := reach
    obtain rfl : t = 0 := by omega
    have eq : f u = f v := zeroEq walk
    exact False.elim (ne (h.inj _ _ hu hv eq))
  | cycle p =>
    rw [check] at ok
    obtain ⟨len,lo,ns,es⟩ := of_decide_eq_true ok
    refine ⟨_,?_,cycleWitness h lo ns es⟩
    rcases len with small | four | eight | sixteen
    · exact Or.inl small
    · exact Or.inr ⟨2,by decide,four⟩
    · exact Or.inr ⟨3,by decide,eight⟩
    · exact Or.inr ⟨4,by decide,sixteen⟩
  | prior i =>
    rw [check] at ok
    exact prior _ (List.mem_of_getElem? (of_decide_eq_true ok)) G md diam _ h
  | last child =>
    cases d with
    | zero => simp [check] at ok
    | succ d => cases d with
      | succ d => simp [check] at ok
      | zero =>
        rw [check] at ok
        obtain ⟨ne,valid⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨t,le,walk⟩ := reach
        cases t with
        | zero => exact False.elim (of_decide_eq_true ne (h.inj _ _ hu hv (zeroEq walk)))
        | succ t =>
          obtain rfl : t = 0 := by omega
          cases walk with
          | cons edge rest =>
            have adj : Local.Edge G (f u) (f v) := zeroEq rest ▸ edge
            have possible : s.lookup u v ≠ some false := fun hf => by
              have e := h.adj u v false hu hv hf
              rw [adj] at e
              contradiction
            exact checked (d := 0) (w := child) md diam prior (h.set adj) hv hv ⟨0,by decide,.nil _⟩ (by simpa [possible] using valid)
  | step cs =>
    cases d with
    | zero => simp [check] at ok
    | succ d =>
      rw [check] at ok
      obtain ⟨ne,all⟩ := Bool.and_eq_true_iff.mp ok
      have diff := of_decide_eq_true ne
      obtain ⟨t,le,walk⟩ := reach
      cases t with
      | zero =>
        have eq : f u = f v := zeroEq walk
        exact False.elim (diff (h.inj _ _ hu hv eq))
      | succ t =>
        cases walk with
        | cons edge rest =>
          obtain ⟨i,hi,q,m,eq,old⟩ := h.name _
          have bound := namedIndex hi
          have adj : Local.Edge G (q u) (q i) := by simpa [eq,old u hu] using edge
          have neq : i ≠ u := by rintro rfl; exact Local.distinct adj rfl
          have possible : ¬(i < s.size ∧ s.lookup u i = some false) := by
            rintro ⟨hi',hf⟩
            have nonedge := h.adj u i false hu hi' hf
            have yes : G.adj (f u) (f i) = true := by simpa [old u hu,old i hi'] using adj
            rw [yes] at nonedge
            contradiction
          have child := List.all_eq_true.mp all i (List.mem_range.mpr (by omega))
          apply checked md diam prior (m.set adj) bound (namedOld hv) _
            (show check _ _ _ _ _ _ _ = true by simpa [neq,possible] using child)
          exact ⟨t,by omega,by simpa [eq,old v hv] using rest⟩
termination_by d

theorem pathSeed {n l s} {G : FinGraph n} (w : G.HasInducedPath l)
    (ok : (decide (s.size = l ∧ 0 < l) && (List.range l).all fun i => (List.range l).all fun j =>
      match s.lookup i j with
      | none => true
      | some b => b == decide (i+1=j ∨ j+1=i)) = true) : ∃ f, Models G s f := by
  obtain ⟨f,inj,adj⟩ := w
  obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,pos⟩ := of_decide_eq_true bounds
  let q (i : Nat) := f ⟨i%l,Nat.mod_lt _ pos⟩
  refine ⟨q,?_,?_⟩
  · intro i j hi hj eq
    have := congrArg Fin.val (inj _ _ eq)
    simpa [q,Nat.mod_eq_of_lt (size ▸ hi),Nat.mod_eq_of_lt (size ▸ hj)] using this
  · intro i j b hi hj hv
    rw [size] at hi hj
    have v := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    have be : b = decide (i+1=j ∨ j+1=i) := by simpa [hv] using v
    rw [be]
    apply Bool.eq_iff_iff.mpr
    simpa [q,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using adj ⟨i%l,Nat.mod_lt _ pos⟩ ⟨j%l,Nat.mod_lt _ pos⟩

end ErdosGyarfas.Diameter4
