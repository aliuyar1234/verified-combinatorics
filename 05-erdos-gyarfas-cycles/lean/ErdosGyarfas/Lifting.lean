import ErdosGyarfas.Strips

namespace ErdosGyarfas.Lifting

open Local Strips
variable {n : Nat} {G : FinGraph n}

/-- A vertex of the underlying cycle offers either a compulsory edge or a triangle detour. -/
inductive Block (α : Type) where
  | fixed (base : α)
  | triangle (base spare : α)

def support {α} : List (Block α) → List α
  | [] => []
  | .fixed x :: bs => x :: support bs
  | .triangle x s :: bs => x :: s :: support bs

def detours {α} : List (Block α) → Nat
  | [] => 0
  | .fixed _ :: bs => detours bs
  | .triangle _ _ :: bs => detours bs + 1

inductive Tour (G : FinGraph n) : Fin n → List (Block (Fin n)) → Fin n → Prop where
  | nil (x) : Tour G x [] x
  | fixed {x y z bs} : Edge G x y → Tour G y bs z → Tour G x (.fixed x :: bs) z
  | triangle {x s y z bs} : Edge G x y → Edge G x s → Edge G s y → Tour G y bs z →
      Tour G x (.triangle x s :: bs) z

private theorem chooseWalk {x bs z} (tour : Tour G x bs z) {t} (ht : t ≤ detours bs) :
    ∃ xs, Walk G x xs z ∧ xs.Sublist (support bs) ∧ xs.length = bs.length + t := by
  induction tour generalizing t with
  | nil =>
    have eq : t = 0 := Nat.eq_zero_of_le_zero ht
    subst t
    exact ⟨[], .nil _, .slnil, rfl⟩
  | @fixed x y z bs xy rest ih =>
    obtain ⟨xs, w, sub, len⟩ := ih ht
    exact ⟨x::xs, .step xy w, sub.cons_cons x, by simp [len]; omega⟩
  | @triangle x s y z bs xy xs' sy rest ih =>
    cases t with
    | zero =>
      obtain ⟨xs, w, sub, len⟩ := ih (Nat.zero_le _)
      exact ⟨x::xs, .step xy w, (sub.cons s).cons_cons x, by simp [len]⟩
    | succ u =>
      obtain ⟨xs, w, sub, len⟩ := ih (show u ≤ detours bs by simpa [detours] using ht)
      exact ⟨x::s::xs, .step xs' (.step sy w), (sub.cons_cons s).cons_cons x, by simp [len]; omega⟩

theorem interval {x bs} (tour : Tour G x bs x) (simple : (support bs).Nodup)
    {L} (hl : 3 ≤ L) (lower : bs.length ≤ L) (upper : L ≤ bs.length + detours bs) :
    G.HasCycleOfLen L := by
  obtain ⟨xs, w, sub, len⟩ := chooseWalk tour (t := L - bs.length) (by omega)
  have eq : xs.length = L := by omega
  exact eq ▸ walkCycle w (simple.sublist sub) (by omega)

/-- At each core vertex we specify its entry, spare and exit port in that order. -/
structure Ports (α : Type) where
  entry : α
  spare : α
  exitPort : α

def blocks {α} (ports : List (Ports α)) : List (Block α) :=
  ports.flatMap fun p => [.triangle p.entry p.spare, .fixed p.exitPort]

inductive CoreWalk (G : FinGraph n) : Fin n → List (Ports (Fin n)) → Fin n → Prop where
  | nil (x) : CoreWalk G x [] x
  | step {p y z ps} : Edge G p.entry p.exitPort → Edge G p.entry p.spare →
      Edge G p.spare p.exitPort → Edge G p.exitPort y → CoreWalk G y ps z →
      CoreWalk G p.entry (p::ps) z

/-- A cycle through disjoint triangles joined by one edge at each transition. -/
def TriangleRing (G : FinGraph n) (m : Nat) : Prop :=
  ∃ x ps, CoreWalk G x ps x ∧ (support (blocks ps)).Nodup ∧ ps.length = m

private theorem toTour {x ps z} (w : CoreWalk G x ps z) : Tour G x (blocks ps) z := by
  induction w with
  | nil => exact .nil _
  | step a b c d _ ih => exact .triangle a b c (.fixed d ih)

private theorem counts {α} (ps : List (Ports α)) :
    (blocks ps).length = 2 * ps.length ∧ detours (blocks ps) = ps.length := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    change (_ :: _ :: blocks ps).length = _ ∧ detours (blocks ps) + 1 = _
    simp [ih, Nat.mul_add]

theorem triangleRingInterval {m L} (ring : TriangleRing G m)
    (hl : 3 ≤ L) (lower : 2*m ≤ L) (upper : L ≤ 3*m) : G.HasCycleOfLen L := by
  obtain ⟨x, ps, w, nd, rfl⟩ := ring
  obtain ⟨size, choices⟩ := counts ps
  exact interval (toTour w) nd hl (by omega) (by omega)

def HitsGapInterval (m : Nat) : Prop := ∃ k, 2 ≤ k ∧ 2*m ≤ 2^k ∧ 2^k ≤ 3*m

theorem ringForcesPower {m} (ring : TriangleRing G m) (hit : HitsGapInterval m) :
    G.HasPow2Cycle := by
  obtain ⟨k, hk, lo, hi⟩ := hit
  have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  exact ⟨2^k, ⟨k, hk, rfl⟩, triangleRingInterval ring (by omega) lo hi⟩

end ErdosGyarfas.Lifting
