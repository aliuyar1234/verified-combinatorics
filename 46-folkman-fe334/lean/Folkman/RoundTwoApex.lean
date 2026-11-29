import Folkman.RoundTwoData
import Folkman.Apex

namespace Folkman.Solution.RoundTwo

abbrev apex : Vertex := ⟨top, by decide⟩

instance (a b : Vertex) : Decidable (candidate.adj a b) := by
  change Decidable (a ≠ b ∧ Punctured.join (label a) (label b) ∧ Punctured.join (label b) (label a))
  infer_instance

def paint (mask : Fin 1024) (u v : Vertex) : Bool :=
  let a := label u % 5
  let b := label v % 5
  let hi := max a b
  mask.val.testBit (hi * (hi - 1) / 2 + min a b)

def Agrees (col : Vertex → Vertex → Bool) (mask : Fin 1024) :=
  ∀ u v : Vertex, u.val < top → v.val < top → candidate.adj u v →
    col u v = paint mask u v

private def edgeStep (m : Fin 1024) (x y : State) : Bool := decide (
  x.1.val < top ∧ y.1.val < top ∧ candidate.adj apex x.1 ∧ candidate.adj apex y.1 ∧
  candidate.adj x.1 y.1 ∧ paint m x.1 y.1 = x.2 ∧ y.2 = !x.2)

private def path (m : Fin 1024) (u v : State) : List State → Bool
  | [] => decide (u = v)
  | h :: t => edgeStep m u h && path m h v t

private theorem path_sound {col m} (agree : Agrees col m)
    (no : ¬ HasMonoTriangle candidate col) {u v : State} {p : List State}
    (ok : path m u v p) (h : col apex u.1 = u.2) : col apex v.1 = v.2 := by
  induction p generalizing u with
  | nil =>
    have eq : u = v := of_decide_eq_true ok
    exact eq ▸ h
  | cons x xs ih =>
    obtain ⟨step, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hu,hx,au,ax,ux,c,e⟩ := of_decide_eq_true step
    apply ih rest
    have f : col apex x.1 ≠ u.2 :=
      fun bad => no ⟨apex,u.1,x.1,u.2,au,ux,ax,h,(agree _ _ hu hx ux).trans c,bad⟩
    rw [e]
    cases h₁ : col apex x.1 <;> cases h₂ : u.2 <;> simp_all

private def valid (w : Witness) : Bool :=
  path w.mask (w.pivot,false) (w.pivot,true) w.fromFalse &&
  path w.mask (w.pivot,true) (w.pivot,false) w.fromTrue

private theorem validAll : witnesses.all valid := by decide +kernel

private def mono (m : Fin 1024) (t : Vertex × Vertex × Vertex) : Bool :=
  let (a,b,c) := t
  decide (a.val < top ∧ b.val < top ∧ c.val < top ∧
    candidate.adj a b ∧ candidate.adj b c ∧ candidate.adj a c ∧
    paint m b c = paint m a b ∧ paint m a c = paint m a b)

-- Classify all 1,024 colorings of the ten pairs of vertex classes.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem covered : ∀ m : Fin 1024,
    (witnesses.map Witness.mask).contains m || coreTriangles.any (mono m) := by decide +kernel

theorem template_forces_triangle {col m} (agree : Agrees col m) :
    HasMonoTriangle candidate col := by
  apply Classical.byContradiction
  intro no
  rcases Bool.or_eq_true_iff.mp (covered m) with hw | ht
  · obtain ⟨w,mem,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hw)
    subst m
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp validAll w mem)
    cases h : col apex w.pivot with
    | false => exact Bool.noConfusion (h.symm.trans (path_sound agree no l h))
    | true => exact Bool.noConfusion (h.symm.trans (path_sound agree no r h))
  · obtain ⟨⟨a,b,c⟩,_,ht⟩ := List.any_eq_true.mp ht
    obtain ⟨ha,hb,hc,ab,bc,ac,h₁,h₂⟩ := of_decide_eq_true ht
    exact no ⟨a,b,c,paint _ a b,ab,bc,ac,agree _ _ ha hb ab,
      (agree _ _ hb hc bc).trans h₁,(agree _ _ ha hc ac).trans h₂⟩

def RigidCore : Prop := ∀ col : Vertex → Vertex → Bool,
  (∀ u v, col u v = col v u) → ¬ HasMonoTriangle candidate col → ∃ m, Agrees col m

theorem upper_of_rigidCore (rigid : RigidCore) : FolkmanUpper order := by
  refine ⟨candidate, candidate_k4Free, ?_⟩
  intro col symm
  apply Classical.byContradiction
  intro no
  obtain ⟨m,h⟩ := rigid col symm no
  exact no (template_forces_triangle h)

end Folkman.Solution.RoundTwo
