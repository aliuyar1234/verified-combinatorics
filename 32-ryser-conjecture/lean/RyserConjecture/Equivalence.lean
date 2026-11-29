import RyserConjecture.Targets

namespace RyserConjecture
namespace EdgeColoring

private theorem reachTrans {C : EdgeColoring n r} {c u v w}
    (h : C.ColorReach c u v) (g : C.ColorReach c v w) : C.ColorReach c u w := by
  induction h with
  | refl => exact g
  | step hne hc _ ih => exact .step hne hc (ih g)

private theorem reachSymm {C : EdgeColoring n r} {c u v}
    (h : C.ColorReach c u v) : C.ColorReach c v u := by
  induction h with
  | refl => exact .refl _
  | step hne hc _ ih =>
    exact reachTrans ih (.step (Ne.symm hne) ((C.symm _ _).trans hc) (.refl _))

private noncomputable def pick (P : Fin n → Prop) (h : ∃ u, P u) : Fin n :=
  Classical.choose h

private noncomputable def rep (C : EdgeColoring n r) (c : Fin r) (u : Fin n) :=
  pick (C.ColorReach c u) ⟨u, .refl _⟩

private theorem repReach (C : EdgeColoring n r) (c : Fin r) (u : Fin n) :
    C.ColorReach c u (rep C c u) :=
  Classical.choose_spec (p := C.ColorReach c u) ⟨u, .refl _⟩

private theorem repEq {C : EdgeColoring n r} {c u v} (h : C.ColorReach c u v) :
    rep C c u = rep C c v := by
  have e : C.ColorReach c u = C.ColorReach c v :=
    funext fun _ => propext ⟨reachTrans (reachSymm h), reachTrans h⟩
  unfold rep
  congr 1

private theorem ofRyser {r : Nat} (hr : 0 < r) (h : Target_Ryser_Intersecting r) :
    Target_Gyarfas_MonoCover r := by
  intro n C
  let H : PartiteHypergraph r n := ⟨fun u c => (rep C c u).val⟩
  have hi : H.IsIntersecting := by
    intro u v
    by_cases e : u = v
    · subst v
      exact ⟨⟨0, hr⟩, rfl⟩
    · exact ⟨C.col u v, congrArg Fin.val (repEq (.step e rfl (.refl v) :
          C.ColorReach (C.col u v) u v))⟩
  obtain ⟨S, hs, hit⟩ := h n H hi
  cases n with
  | zero => exact ⟨[], by simp, fun u => Fin.elim0 u⟩
  | succ n =>
    let f (p : Fin r × Nat) : Fin r × Fin (n+1) := (p.1, Fin.ofNat (n+1) p.2)
    refine ⟨S.map f, by simpa using hs, ?_⟩
    intro u
    obtain ⟨p, hp, eq⟩ := hit u
    refine ⟨f p, List.mem_map_of_mem hp, ?_⟩
    change (rep C p.1 u).val = p.2 at eq
    have he : (f p).2 = rep C p.1 u := by
      apply Fin.ext
      change p.2 % (n+1) = _
      rw [← eq, Nat.mod_eq_of_lt (rep C p.1 u).isLt]
    change C.ColorReach p.1 (f p).2 u
    rw [he]
    exact reachSymm (repReach C p.1 u)

end EdgeColoring

private theorem ofGyarfas {r : Nat} (h : Target_Gyarfas_MonoCover r) :
    Target_Ryser_Intersecting r := by
  classical
  intro m H hi
  let choosePart (a b : Fin m) := Classical.choose (hi a b)
  let C : EdgeColoring m r := {
    col := fun a b => if a.val ≤ b.val then choosePart a b else choosePart b a
    symm := fun a b => by
      by_cases e : a = b
      · subst b
        rfl
      · have ne : a.val ≠ b.val := fun h => e (Fin.ext h)
        split <;> split <;> first | rfl | omega }
  have share (a b : Fin m) : H.edge a (C.col a b) = H.edge b (C.col a b) := by
    change H.edge a (if _ then _ else _) = H.edge b (if _ then _ else _)
    split
    · exact Classical.choose_spec (hi a b)
    · exact (Classical.choose_spec (hi b a)).symm
  have path {c u v} (hh : C.ColorReach c u v) : H.edge u c = H.edge v c := by
    induction hh with
    | refl => rfl
    | step _ hc _ ih => exact (hc ▸ share _ _).trans ih
  obtain ⟨S, hs, hit⟩ := h m C
  let f (p : Fin r × Fin m) := (p.1, H.edge p.2 p.1)
  refine ⟨S.map f, by simpa using hs, ?_⟩
  intro u
  obtain ⟨p, hp, reach⟩ := hit u
  exact ⟨f p, List.mem_map_of_mem hp, (path reach).symm⟩

theorem ryser_iff_gyarfas {r : Nat} (hr : 0 < r) :
    Target_Ryser_Intersecting r ↔ Target_Gyarfas_MonoCover r :=
  ⟨EdgeColoring.ofRyser hr, ofGyarfas⟩

theorem ryser_r6_iff_gyarfas_r6 : Target_Ryser_r6_nu1 ↔ Target_Gyarfas_r6 :=
  ryser_iff_gyarfas (by decide)

end RyserConjecture
