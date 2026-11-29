import Folkman.Punctured

namespace Folkman.Solution.Punctured

abbrev Vertex := Fin 656
abbrev State := Vertex × Bool

instance (a b : Nat) : Decidable (join a b) := by unfold join; infer_instance
instance (a b : Vertex) : Decidable (candidate.adj a b) := by
  change Decidable (_ ∧ join _ _ ∧ join _ _)
  infer_instance

def paint (mask : Fin 1024) (u v : Vertex) : Bool :=
  let a := label u % 5
  let b := label v % 5
  let hi := max a b
  mask.val.testBit (hi * (hi - 1) / 2 + min a b)

def Agrees (col : Vertex → Vertex → Bool) (mask : Fin 1024) :=
  ∀ u v : Vertex, u.val < 655 → v.val < 655 → candidate.adj u v →
    col u v = paint mask u v

structure Witness where
  mask : Fin 1024
  pivot : Vertex
  fromFalse : List State
  fromTrue : List State

def witnesses : List Witness := [
  ⟨236, 2, [(3, true), (0, false), (17, true), (59, false), (2, true)], [(5, false), (186, true), (31, false), (20, true), (2, false)]⟩,
  ⟨242, 2, [(3, true), (183, false), (39, true), (42, false), (2, true)], [(5, false), (7, true), (48, false), (59, true), (2, false)]⟩,
  ⟨348, 2, [(5, true), (186, false), (31, true), (45, false), (2, true)], [(20, false), (50, true), (29, false), (59, true), (2, false)]⟩,
  ⟨369, 0, [(17, true), (47, false), (26, true), (56, false), (0, true)], [(3, false), (31, true), (51, false), (350, true), (0, false)]⟩,
  ⟨410, 0, [(3, true), (31, false), (174, true), (350, false), (0, true)], [(17, false), (16, true), (15, false), (56, true), (0, false)]⟩,
  ⟨425, 3, [(0, true), (56, false), (26, true), (12, false), (3, true)], [(10, false), (8, true), (28, false), (183, true), (3, false)]⟩,
  ⟨598, 3, [(10, true), (8, false), (28, true), (183, false), (3, true)], [(0, false), (56, true), (26, false), (12, true), (3, false)]⟩,
  ⟨613, 0, [(17, true), (16, false), (15, true), (56, false), (0, true)], [(3, false), (31, true), (174, false), (350, true), (0, false)]⟩,
  ⟨654, 0, [(3, true), (31, false), (51, true), (350, false), (0, true)], [(17, false), (47, true), (26, false), (56, true), (0, false)]⟩,
  ⟨675, 2, [(20, true), (50, false), (29, true), (59, false), (2, true)], [(5, false), (186, true), (31, false), (45, true), (2, false)]⟩,
  ⟨781, 2, [(5, true), (7, false), (48, true), (59, false), (2, true)], [(3, false), (183, true), (39, false), (42, true), (2, false)]⟩,
  ⟨787, 2, [(5, true), (186, false), (31, true), (20, false), (2, true)], [(3, false), (0, true), (17, false), (59, true), (2, false)]⟩]

def coreTriangles : List (Vertex × Vertex × Vertex) := [
  (0, 1, 3), (0, 1, 73), (0, 1, 235), (0, 3, 6), (0, 3, 138), (0, 6, 63), (1, 2, 3), (1, 2, 59), (1, 3, 183), (2, 3, 21)]


private def edgeStep (m : Fin 1024) (x y : State) : Bool := decide (
  x.1.val < 655 ∧ y.1.val < 655 ∧ candidate.adj 655 x.1 ∧ candidate.adj 655 y.1 ∧
  candidate.adj x.1 y.1 ∧ paint m x.1 y.1 = x.2 ∧ y.2 = !x.2)

private def path (m : Fin 1024) (u v : State) : List State → Bool
  | [] => decide (u = v)
  | h :: t => edgeStep m u h && path m h v t

private theorem path_sound {col m} (agree : Agrees col m)
    (no : ¬ HasMonoTriangle candidate col) {u v : State} {p : List State}
    (ok : path m u v p) (h : col 655 u.1 = u.2) : col 655 v.1 = v.2 := by
  induction p generalizing u with
  | nil =>
    have eq : u = v := of_decide_eq_true ok
    exact eq ▸ h
  | cons x xs ih =>
    obtain ⟨step, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hu,hx,au,ax,ux,c,e⟩ := of_decide_eq_true step
    apply ih rest
    have f : col 655 x.1 ≠ u.2 :=
      fun bad => no ⟨655,u.1,x.1,u.2,au,ux,ax,h,(agree _ _ hu hx ux).trans c,bad⟩
    rw [e]
    cases h₁ : col 655 x.1 <;> cases h₂ : u.2 <;> simp_all

private def valid (w : Witness) : Bool :=
  path w.mask (w.pivot,false) (w.pivot,true) w.fromFalse &&
  path w.mask (w.pivot,true) (w.pivot,false) w.fromTrue

private theorem validAll : witnesses.all valid := by decide +kernel

private def mono (m : Fin 1024) (t : Vertex × Vertex × Vertex) : Bool :=
  let (a,b,c) := t
  decide (a.val < 655 ∧ b.val < 655 ∧ c.val < 655 ∧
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
    cases h : col 655 w.pivot with
    | false => exact Bool.noConfusion (h.symm.trans (path_sound agree no l h))
    | true => exact Bool.noConfusion (h.symm.trans (path_sound agree no r h))
  · obtain ⟨⟨a,b,c⟩,_,ht⟩ := List.any_eq_true.mp ht
    obtain ⟨ha,hb,hc,ab,bc,ac,h₁,h₂⟩ := of_decide_eq_true ht
    exact no ⟨a,b,c,paint _ a b,ab,bc,ac,agree _ _ ha hb ab,
      (agree _ _ hb hc bc).trans h₁,(agree _ _ ha hc ac).trans h₂⟩

def RigidCore : Prop := ∀ col : Vertex → Vertex → Bool,
  (∀ u v, col u v = col v u) → ¬ HasMonoTriangle candidate col → ∃ m, Agrees col m

theorem upper656_of_rigidCore (rigid : RigidCore) : FolkmanUpper 656 := by
  refine ⟨candidate, candidate_k4Free, ?_⟩
  intro col symm
  apply Classical.byContradiction
  intro no
  obtain ⟨m,h⟩ := rigid col symm no
  exact no (template_forces_triangle h)

end Folkman.Solution.Punctured
