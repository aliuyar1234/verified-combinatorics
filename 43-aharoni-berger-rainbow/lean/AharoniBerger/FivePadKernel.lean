import AharoniBerger.FiveObstBoards

namespace AharoniBerger.FiveObstBoards

open Left (shapeRow)

/-- A vertex map giving a bijection of each residual row onto a terminal row. -/
def HasMaps (s : List Nat) : Prop := ∀ x z : Nat, x ≠ z →
  x ∈ shapeRow s (0 : Fin 4) → x ∈ shapeRow s (1 : Fin 4) →
  z ∈ shapeRow s (0 : Fin 4) → z ∈ shapeRow s (2 : Fin 4) →
  ∃ t ∈ terminals, ∃ (p : Fin 4 → Fin 4) (lab : Nat → Nat),
    Function.Injective p ∧ p 3 = 3 ∧
    ∀ c, ((resRow s x z c).map lab).Perm (shapeRow t (p c))

private def rowCode (w : Nat) (c : Fin 4) : Fin 4 :=
  ⟨(w / 16 / 4^c.val) % 4, Nat.mod_lt _ (by decide)⟩

private def vertexCode (w a : Nat) := (w / 4096 / 8^a) % 8

private def entries (s : List Nat) (x z w : Nat) : Bool :=
  let p := rowCode w
  decide (w%16 < terminals.length ∧ (∀ a b, p a = p b → a=b) ∧ p 3 = 3 ∧
    ∀ c, ((resRow s x z c).map (vertexCode w)).Perm (shapeRow terminals[w%16]! (p c)))

private def selected (s : List Nat) (x z : Nat) : Bool :=
  decide (x ≠ z ∧ x ∈ shapeRow s (0:Fin 4) ∧ x ∈ shapeRow s (1:Fin 4) ∧
    z ∈ shapeRow s (0:Fin 4) ∧ z ∈ shapeRow s (2:Fin 4))

/-- Layout of an entry: terminal number, four base-four color images,
then a base-eight image for every padded vertex. -/
def checked (s tab : List Nat) : Bool :=
  (List.range s.length).all fun x => (List.range s.length).all fun z =>
    !selected s x z || entries s x z tab[x*s.length+z]!

theorem of_checked (s tab : List Nat) (ok : checked s tab = true) : HasMaps s := by
  intro x z hx hx0 hx1 hz0 hz2
  have ix := (List.mem_filter.mp hx0).1
  have iz := (List.mem_filter.mp hz0).1
  have fact := List.all_eq_true.mp (List.all_eq_true.mp ok x ix) z iz
  have cond : x ≠ z ∧ x ∈ shapeRow s (0:Fin 4) ∧ x ∈ shapeRow s (1:Fin 4) ∧
      z ∈ shapeRow s (0:Fin 4) ∧ z ∈ shapeRow s (2:Fin 4) := ⟨hx,hx0,hx1,hz0,hz2⟩
  change (!selected s x z || entries s x z tab[x*s.length+z]!) = true at fact
  have good : selected s x z = true := decide_eq_true cond
  simp only [good,Bool.not_true,Bool.false_or,entries,decide_eq_true_eq] at fact
  obtain ⟨hidx,hp,h3,hrows⟩ := fact
  refine ⟨_,?_,_,_,fun {_ _} h => hp _ _ h,h3,hrows⟩
  rw [getElem!_pos terminals _ hidx]
  exact List.getElem_mem _

end AharoniBerger.FiveObstBoards
