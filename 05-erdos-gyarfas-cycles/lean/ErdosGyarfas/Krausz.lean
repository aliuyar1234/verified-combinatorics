import ErdosGyarfas.Neighborhood

namespace ErdosGyarfas.Krausz

open Local Neighborhood
variable {n : Nat} {G : FinGraph n}

def hub (G : FinGraph n) (a b x : Fin n) : Prop :=
  x = a ∨ x = b ∨ Edge G a x ∧ Edge G b x

def IsHub (G : FinGraph n) (h : Fin n → Prop) :=
  ∃ a b, Edge G a b ∧ h = hub G a b

def Through (G : FinGraph n) (v : Fin n) (h : Fin n → Prop) :=
  ∃ w, Edge G v w ∧ h = hub G v w

private theorem flip (G : FinGraph n) (a b : Fin n) : hub G a b = hub G b a := by
  funext x
  apply propext
  simp [hub, or_left_comm, and_comm]

theorem triangleHub (hc : ¬G.HasCycleOfLen 4) {a b c : Fin n} (tri : Triangle G a b c)
    (x : Fin n) : hub G a b x ↔ x = a ∨ x = b ∨ x = c := by
  obtain ⟨ab,ac,bc⟩ := tri
  constructor
  · rintro (ha | hb | ⟨ax,bx⟩)
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Claw.commonUnique hc (distinct ab) ax bx ac bc))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨ac,bc⟩)

private theorem turn (hc : ¬G.HasCycleOfLen 4) {a b c : Fin n} (tri : Triangle G a b c) :
    hub G a b = hub G a c := by
  funext x
  apply propext
  rw [triangleHub hc tri, triangleHub hc ⟨tri.2.1, tri.1, reverse tri.2.2⟩]
  exact or_congr Iff.rfl or_comm

theorem incident (hc : ¬G.HasCycleOfLen 4) {v : Fin n} {h : Fin n → Prop} :
    IsHub G h ∧ h v ↔ Through G v h := by
  constructor
  · rintro ⟨⟨a,b,ab,rfl⟩,ha | hb | ⟨av,bv⟩⟩
    · subst v
      exact ⟨b,ab,rfl⟩
    · subst v
      exact ⟨a,reverse ab,flip G _ _⟩
    · exact ⟨a, reverse av, (turn hc ⟨ab,av,bv⟩).trans (flip G _ _)⟩
  · rintro ⟨w,vw,rfl⟩
    exact ⟨⟨v,w,vw,rfl⟩, Or.inl rfl⟩

private theorem different {v a b : Fin n} (va : Edge G v a) (ba : b ≠ a) (nab : ¬Edge G a b) :
    hub G v a ≠ hub G v b := by
  intro eq
  have h : hub G v b b := Or.inr (Or.inl rfl)
  rw [← eq] at h
  rcases h with h | h | ⟨_,ab⟩
  · subst b
    exact nab (reverse va)
  · exact ba h
  · exact nab ab

/-- Each edge of the line graph corresponds to a pair of incidences in one hub. -/
theorem lineAdjacency (hc : ¬G.HasCycleOfLen 4) {a b : Fin n} (ab : a ≠ b) :
    Edge G a b ↔ ∃ h, IsHub G h ∧ h a ∧ h b := by
  constructor
  · intro adj
    exact ⟨hub G a b, ⟨a,b,adj,rfl⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · rintro ⟨h,H,ha,hb⟩
    obtain ⟨w,aw,rfl⟩ := (incident hc).mp ⟨H,ha⟩
    rcases hb with eq | rfl | ⟨adj,_⟩
    · exact False.elim (ab eq.symm)
    · exact aw
    · exact adj

theorem uniqueSharedHub (hc : ¬G.HasCycleOfLen 4) {a b : Fin n} (ab : a ≠ b)
    {h : Fin n → Prop} (H : IsHub G h) (ha : h a) (hb : h b) : h = hub G a b := by
  obtain ⟨w,aw,rfl⟩ := (incident hc).mp ⟨H,ha⟩
  rcases hb with eq | rfl | ⟨e,f⟩
  · exact False.elim (ab eq.symm)
  · rfl
  · exact turn hc ⟨aw,e,f⟩

theorem endpoints {v : Fin n} (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4)
    (md : G.MinDegAtLeast 3) : ∃ h j : Fin n → Prop, h ≠ j ∧
      (∀ i, IsHub G i ∧ i v ↔ i = h ∨ i = j) ∧
      (∃ a b, Triangle G v a b ∧ h = hub G v a) := by
  have low := md v
  have high := Claw.maxDegreeFour cf hc v
  rcases (show G.deg v = 3 ∨ G.deg v = 4 by omega) with deg | deg
  · obtain ⟨a,b,c,tri,vc,ac,_,nac,_,all⟩ := degreeThree cf hc deg
    refine ⟨hub G v a, hub G v c, different tri.1 ac.symm nac, ?_, ⟨a,b,tri,rfl⟩⟩
    intro i
    rw [incident hc]
    constructor
    · rintro ⟨w,vw,rfl⟩
      rcases (all w).mp vw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl (turn hc tri).symm
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨a,tri.1,rfl⟩
      · exact ⟨c,vc,rfl⟩
  · obtain ⟨a,b,c,d,tri,trj,nd,nac,_,_,_,all⟩ := degreeFour cf hc deg
    have ac : a ≠ c := fun h => (List.nodup_cons.mp nd).1 (by rw [h]; simp)
    refine ⟨hub G v a, hub G v c, different tri.1 ac.symm nac, ?_, ⟨a,b,tri,rfl⟩⟩
    intro i
    rw [incident hc]
    constructor
    · rintro ⟨w,vw,rfl⟩
      rcases (all w).mp vw with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl (turn hc tri).symm
      · exact Or.inr rfl
      · exact Or.inr (turn hc trj).symm
    · rintro (rfl | rfl)
      · exact ⟨a,tri.1,rfl⟩
      · exact ⟨c,trj.1,rfl⟩

theorem hubSize (hc : ¬G.HasCycleOfLen 4) {h : Fin n → Prop} (H : IsHub G h) :
    (∃ a b, a ≠ b ∧ ∀ x, h x ↔ x = a ∨ x = b) ∨
    (∃ a b c, Triangle G a b c ∧ ∀ x, h x ↔ x = a ∨ x = b ∨ x = c) := by
  obtain ⟨a,b,ab,rfl⟩ := H
  by_cases h : ∃ c, Edge G a c ∧ Edge G b c
  · obtain ⟨c,ac,bc⟩ := h
    exact Or.inr ⟨a,b,c,⟨ab,ac,bc⟩,triangleHub hc ⟨ab,ac,bc⟩⟩
  · exact Or.inl ⟨a,b,distinct ab,fun x => ⟨fun hx => hx.elim Or.inl
        (fun hh => hh.elim Or.inr (fun both => False.elim (h ⟨x,both⟩))),
        fun hx => hx.elim Or.inl (fun hb => Or.inr (Or.inl hb))⟩⟩

def Two (h : Fin n → Prop) := ∃ a b, a ≠ b ∧ ∀ x, h x ↔ x = a ∨ x = b

def Three (G : FinGraph n) (h : Fin n → Prop) :=
  ∃ a b c, Triangle G a b c ∧ ∀ x, h x ↔ x = a ∨ x = b ∨ x = c

private theorem exclusive {h : Fin n → Prop} (t : Three G h) : ¬ Two h := by
  obtain ⟨a,b,c,tri,all⟩ := t
  rintro ⟨x,y,_,two⟩
  have ha := (two a).mp ((all a).mpr (by simp))
  have hb := (two b).mp ((all b).mpr (by simp))
  have hc := (two c).mp ((all c).mpr (by simp))
  have ab := distinct tri.1
  have ac := distinct tri.2.1
  have bc := distinct tri.2.2
  grind

/-- Incidence specification of a simple graph H with degrees two and three.
Vertices of G index the edges of H. Suppressing each degree-two vertex gives
a cubic multigraph; the last field guarantees one subdivision per affected edge. -/
structure PartialSubdivision (G : FinGraph n) : Prop where
  twoEndpoints : ∀ v, ∃ h j : Fin n → Prop, h ≠ j ∧
    ∀ i, IsHub G i ∧ i v ↔ i = h ∨ i = j
  degree : ∀ h, IsHub G h → Two h ∨ Three G h
  lineGraph : ∀ a b, a ≠ b → (Edge G a b ↔ ∃ h, IsHub G h ∧ h a ∧ h b)
  simple : ∀ a b, a ≠ b → ∀ h j, IsHub G h → IsHub G j → h a → h b → j a → j b → h = j
  separated : ∀ v h j, h ≠ j → IsHub G h → IsHub G j → h v → j v → Two h → ¬Two j

theorem partialSubdivision (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4)
    (md : G.MinDegAtLeast 3) : PartialSubdivision G := by
  constructor
  · intro v
    obtain ⟨h,j,d,inc,_⟩ := endpoints (v := v) cf hc md
    exact ⟨h,j,d,inc⟩
  · exact fun _ => hubSize hc
  · exact fun _ _ h => lineAdjacency hc h
  · intro a b ab h j H J ha hb ja jb
    exact (uniqueSharedHub hc ab H ha hb).trans (uniqueSharedHub hc ab J ja jb).symm
  · intro v h j diff H J hv jv twoH twoJ
    obtain ⟨i,k,_,inc,a,b,tri,rfl⟩ := endpoints (v := v) cf hc md
    have three : Three G (hub G v a) := ⟨v,a,b,tri,triangleHub hc tri⟩
    have hi := (inc h).mp ⟨H,hv⟩
    have ji := (inc j).mp ⟨J,jv⟩
    rcases hi with rfl | rfl
    · exact exclusive three twoH
    rcases ji with rfl | rfl
    · exact exclusive three twoJ
    · exact diff rfl

end ErdosGyarfas.Krausz
