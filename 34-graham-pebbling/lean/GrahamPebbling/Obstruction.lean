import GrahamPebbling.Defs

namespace GrahamPebbling

-- Pulaj–Wood–Yerger labels are shifted down by one.
private def edges : List (Fin 8 × Fin 8) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (2, 5), (2, 7), (3, 6), (4, 6), (4, 7), (6, 7)]
def lemke : FinGraph 8 where
  adj u v := edges.contains (u,v) || edges.contains (v,u)
  symm _ _ := Bool.or_comm ..
  loopless := by decide

def violatingPile (i : Fin 8) : Nat := (if i = 3 then 1 else 0) + (if i = 4 then 9 else 0) + (if i = 5 then 1 else 0) + (if i = 6 then 1 else 0) + (if i = 7 then 1 else 0)

private def weight (C : Fin 8 → Nat) := 4*C 0 + 8*C 1 + 4*C 2 + 2*C 3 + 1*C 4 + 2*C 5 + 2*C 6 + 2*C 7

-- Each counter records moves along one edge pointing closer to vertex 1.
private def forward (C : Fin 8 → Nat) : Prop :=
  ∃ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat,
    C 0 + 2*f8 = 0 + f4 ∧
    C 1 = 0 + f8 + f9 ∧
    C 2 + 2*f9 = 0 + f5 + f6 + f7 ∧
    C 3 + 2*f5 = 1 + f0 ∧
    C 4 + 2*f0 + 2*f1 + 2*f2 + 2*f3 = 9 ∧
    C 5 + 2*f6 = 1 + f1 ∧
    C 6 + 2*f4 = 1 + f2 ∧
    C 7 + 2*f7 = 1 + f3

private def change (C : Fin 8 → Nat) (u v i : Fin 8) :=
  if i = u then C i - 2 else if i = v then C i + 1 else C i

private theorem casesEdge : ∀ u v, lemke.adj u v = true → (u=4 ∧ v=3) ∨ (u=4 ∧ v=5) ∨ (u=4 ∧ v=6) ∨ (u=4 ∧ v=7) ∨ (u=6 ∧ v=0) ∨ (u=3 ∧ v=2) ∨ (u=5 ∧ v=2) ∨ (u=7 ∧ v=2) ∨ (u=0 ∧ v=1) ∨ (u=2 ∧ v=1) ∨ (u=1 ∧ v=2) ∨ (u=2 ∧ v=3) ∨ (u=3 ∧ v=4) ∨ (u=5 ∧ v=6) ∨ (u=2 ∧ v=5) ∨ (u=2 ∧ v=7) ∨ (u=3 ∧ v=6) ∨ (u=6 ∧ v=7) ∨ (u=1 ∧ v=0) ∨ (u=5 ∧ v=4) ∨ (u=6 ∧ v=5) ∨ (u=0 ∧ v=6) ∨ (u=6 ∧ v=3) ∨ (u=6 ∧ v=4) ∨ (u=7 ∧ v=4) ∨ (u=7 ∧ v=6) := by decide

private theorem preserved {C D} (step : lemke.PebbleStep C D)
    (ok : weight C ≤ 15 ∨ forward C) : weight D ≤ 15 ∨ forward D := by
  obtain ⟨u,v,e,h,hu,hv,other⟩ := step
  have update : D = change C u v := by
    funext i
    by_cases a : i=u
    · subst i; simpa [change] using hu
    · by_cases b : i=v
      · subst i; simpa [change,a] using hv
      · simpa [change,a,b] using other i a b
  rw [update]
  rcases ok with low | flow
  · left
    rcases casesEdge u v e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp +decide [weight,change] at low ⊢ <;> omega
  · obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,h0,h1,h2,h3,h4,h5,h6,h7⟩ := flow
    rcases casesEdge u v e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · right; refine ⟨f0+1,f1,f2,f3,f4,f5,f6,f7,f8,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1+1,f2,f3,f4,f5,f6,f7,f8,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1,f2+1,f3,f4,f5,f6,f7,f8,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1,f2,f3+1,f4,f5,f6,f7,f8,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1,f2,f3,f4+1,f5,f6,f7,f8,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1,f2,f3,f4,f5+1,f6,f7,f8,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1,f2,f3,f4,f5,f6+1,f7,f8,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1,f2,f3,f4,f5,f6,f7+1,f8,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8+1,f9,?_⟩
      simp +decide [change]; omega
    · right; refine ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9+1,?_⟩
      simp +decide [change]; omega
    all_goals left; simp +decide [weight,change]; omega

/-- The published 13-pebble, five-site obstruction blocks the proposed two-pebble fiber rule. -/
theorem thirteenCannotDeliverTwo : ¬ lemke.RootReachableAt violatingPile 1 2 := by
  rintro ⟨D,reach,success⟩
  have initial : weight violatingPile ≤ 15 ∨ forward violatingPile := by
    right; refine ⟨0,0,0,0,0,0,0,0,0,0,?_⟩; decide
  have invariant {A B} (path : lemke.PebbleReach A B)
      (h : weight A ≤ 15 ∨ forward A) : weight B ≤ 15 ∨ forward B := by
    induction path with
    | refl => exact h
    | step e _ ih => exact ih (preserved e h)
  rcases invariant reach initial with low | flow
  · unfold weight at low; omega
  · obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,h0,h1,h2,h3,h4,h5,h6,h7⟩ := flow
    omega

theorem violatingPileSize : totalPebbles violatingPile = 13 := by decide

end GrahamPebbling
