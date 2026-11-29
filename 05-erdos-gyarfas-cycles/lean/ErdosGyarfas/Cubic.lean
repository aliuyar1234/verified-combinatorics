import ErdosGyarfas.Krausz
import ErdosGyarfas.Lifting

namespace ErdosGyarfas.Cubic

open Local Neighborhood Krausz Lifting
variable {n : Nat} {G : FinGraph n}

/-- Vertices in the same triangle, including equality. -/
def Together (G : FinGraph n) (v w : Fin n) := v = w ∨ ∃ t, Triangle G v w t

theorem symmetric {a b : Fin n} (h : Together G a b) : Together G b a := by
  rcases h with rfl | ⟨t,ab,at',bt⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨t,reverse ab,bt,at'⟩

/-- The fiber of a cubic port consists of its triangle. Its one external edge is forced. -/
theorem ports {v : Fin n} (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) (cu : G.IsCubic) :
    ∃ a b c, Triangle G v a b ∧ Edge G v c ∧
      (∀ w, Together G v w ↔ w = v ∨ w = a ∨ w = b) ∧
      (∀ w, Edge G v w ∧ ¬Together G v w ↔ w = c) := by
  obtain ⟨a,b,c,tri,vc,ac,bc,nac,nbc,all⟩ := degreeThree cf hc (cu v)
  have external : ¬Together G v c := by
    rintro (h | ⟨t,_,vt,ct⟩)
    · exact distinct vc h
    rcases (all t).mp vt with rfl | rfl | rfl
    · exact nac (reverse ct)
    · exact nbc (reverse ct)
    · exact distinct ct rfl
  have fiber (w) : Together G v w ↔ w = v ∨ w = a ∨ w = b := by
    constructor
    · rintro (rfl | ⟨t,vw,vt,wt⟩)
      · exact Or.inl rfl
      rcases (all w).mp vw with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (external (Or.inr ⟨t,vw,vt,wt⟩))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨b,tri⟩
      · exact Or.inr ⟨a,tri.2.1,tri.1,reverse tri.2.2⟩
  refine ⟨a,b,c,tri,vc,fiber,?_⟩
  intro w
  constructor
  · rintro ⟨vw,apart⟩
    rcases (all w).mp vw with rfl | rfl | rfl
    · exact False.elim (apart ((fiber _).mpr (by simp)))
    · exact False.elim (apart ((fiber _).mpr (by simp)))
    · rfl
  · rintro rfl
    exact ⟨vc,external⟩

theorem triangleFiber (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4)
    (cu : G.IsCubic) {v a b : Fin n} (tri : Triangle G v a b) (w : Fin n) :
    Together G v w ↔ w = v ∨ w = a ∨ w = b := by
  obtain ⟨p,q,c,pq,_,fiber,_⟩ := ports (v := v) cf hc cu
  have ha := (fiber a).mp (Or.inr ⟨b,tri⟩)
  have hb := (fiber b).mp (Or.inr ⟨a,tri.2.1,tri.1,reverse tri.2.2⟩)
  rw [fiber w]
  have da := distinct tri.1
  have db := distinct tri.2.1
  have dab := distinct tri.2.2
  grind

theorem transitive (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) (cu : G.IsCubic)
    {x y z : Fin n} (xy : Together G x y) (yz : Together G y z) : Together G x z := by
  rcases xy with rfl | ⟨s,tri⟩
  · exact yz
  rw [triangleFiber cf hc cu tri]
  rw [triangleFiber cf hc cu (show Triangle G y x s from ⟨reverse tri.1,tri.2.2,tri.2.1⟩)] at yz
  grind

theorem extUnique (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) (cu : G.IsCubic)
    {v x y : Fin n} (vx : Edge G v x) (vy : Edge G v y)
    (hx : ¬Together G v x) (hy : ¬Together G v y) : x = y := by
  obtain ⟨_,_,c,_,_,_,all⟩ := ports (v := v) cf hc cu
  exact ((all x).mp ⟨vx,hx⟩).trans ((all y).mp ⟨vy,hy⟩).symm

/-- Incidence representation of the contraction. Its vertices are triangle classes,
and its edges are two-element orbits of the external-port involution. -/
structure Contraction (G : FinGraph n) where
  mate : Fin n → Fin n
  mates : ∀ v w, mate v = w ↔ Edge G v w ∧ ¬Together G v w
  involution : ∀ v, mate (mate v) = v
  fiber : ∀ v, ∃ a b, Triangle G v a b ∧
    ∀ w, Together G v w ↔ w = v ∨ w = a ∨ w = b
  trans : ∀ {a b c}, Together G a b → Together G b c → Together G a c
  simple : ∀ {a b}, Together G a b → Together G (mate a) (mate b) → a = b

noncomputable def contraction (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) (cu : G.IsCubic) :
    Contraction G := by
  have one (v : Fin n) : ∃ w, Edge G v w ∧ ¬Together G v w := by
    obtain ⟨_,_,c,_,_,_,all⟩ := ports (v := v) cf hc cu
    exact ⟨c,(all c).mpr rfl⟩
  let mate := fun v => Classical.choose (one v)
  have edge (v) : Edge G v (mate v) ∧ ¬Together G v (mate v) := Classical.choose_spec (one v)
  have spec (v w) : mate v = w ↔ Edge G v w ∧ ¬Together G v w := by
    constructor
    · rintro rfl
      exact edge v
    · intro h
      exact extUnique cf hc cu (edge v).1 h.1 (edge v).2 h.2
  have inv (v) : mate (mate v) = v := (spec _ _).mpr
    ⟨reverse (edge v).1,fun h => (edge v).2 (symmetric h)⟩
  refine ⟨mate,spec,inv,?_,transitive cf hc cu,?_⟩
  · intro v
    obtain ⟨a,b,_,tri,_,fiber,_⟩ := ports (v := v) cf hc cu
    exact ⟨a,b,tri,fiber⟩
  · intro a b same across
    apply Classical.byContradiction
    intro ne
    have distinctM : mate a ≠ mate b := fun he => ne ((inv a).symm.trans ((congrArg mate he).trans (inv b)))
    obtain ⟨_,ab,_,_⟩ := same.resolve_left ne
    obtain ⟨_,mm,_,_⟩ := across.resolve_left distinctM
    have amb : a ≠ mate b := by
      intro h
      exact (edge b).2 (h ▸ symmetric same)
    have bma : b ≠ mate a := by
      intro h
      exact (edge a).2 (h ▸ same)
    exact hc (cycle4 a (mate a) (mate b) b (distinct (edge a).1) amb ne distinctM
      (Ne.symm bma) (Ne.symm (distinct (edge b).1)) (edge a).1 mm (reverse (edge b).1) (reverse ab))


def entryOr (ps : List (Ports (Fin n))) (z : Fin n) : Fin n :=
  match ps with
  | [] => z
  | p::_ => p.entry

theorem walkEntry {x ps z} (w : CoreWalk G x ps z) : entryOr ps z = x := by
  cases w <;> rfl

def joins (C : Contraction G) : List (Ports (Fin n)) → Fin n → Prop
  | [], _ => True
  | p::ps, z => C.mate p.exitPort = entryOr ps z ∧ joins C ps z

/-- A simple cycle of the contraction in incidence coordinates. Each listed
triangle gives a core vertex. Its entry and exit specify the two used edges.
Disjoint triples ensure distinct core vertices, including across closure. -/
def ContractedCycle (C : Contraction G) (m : Nat) :=
  2 ≤ m ∧ ∃ x ps, CoreWalk G x ps x ∧ (support (blocks ps)).Nodup ∧
    joins C ps x ∧ ps.length = m

theorem toRing {C : Contraction G} {m} (cycle : ContractedCycle C m) : TriangleRing G m := by
  obtain ⟨_,x,ps,w,nd,_,len⟩ := cycle
  exact ⟨x,ps,w,nd,len⟩

end ErdosGyarfas.Cubic
