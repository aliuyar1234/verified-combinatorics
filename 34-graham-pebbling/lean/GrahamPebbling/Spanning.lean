import GrahamPebbling.Targets

namespace GrahamPebbling

/-- Edge inclusion on a common labelled vertex set. -/
def FinGraph.Spans {n} (G H : FinGraph n) :=
  ∀ ⦃u v⦄, G.adj u v = true → H.adj u v = true

theorem FinGraph.Spans.reach {n} {G H : FinGraph n} (incl : G.Spans H) {C D}
    (path : G.PebbleReach C D) : H.PebbleReach C D := by
  induction path with
  | refl => exact .refl _
  | step h _ ih =>
    obtain ⟨u,v,e,rest⟩ := h
    exact .step ⟨u,v,incl e,rest⟩ ih

theorem FinGraph.Spans.bound {n} {G H : FinGraph n} (incl : G.Spans H) {k}
    (bound : G.PebblingLe k) : H.PebblingLe k := by
  intro C r size
  obtain ⟨D,path,target⟩ := bound C r size
  exact ⟨D,incl.reach path,target⟩

theorem FinGraph.Spans.product {n m} {A G : FinGraph n} {B H : FinGraph m}
    (left : A.Spans G) (right : B.Spans H) :
    (A.cartesianProd B).Spans (G.cartesianProd H) := by
  intro u v e
  by_cases hm : 0 < m
  · simp only [FinGraph.cartesianProd,hm,dite_true,Bool.or_eq_true,Bool.and_eq_true] at e ⊢
    rcases e with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨h,right k⟩
    · exact Or.inr ⟨h,left k⟩
  · simp [FinGraph.cartesianProd,hm] at e

/-- Checking every pair in a spanning family suffices for the frozen order-eight target. -/
theorem orderEightOfSpanningFamily (family : FinGraph 8 → Prop)
    (covers : ∀ G : FinGraph 8, G.Connected → G.PebblingLe 8 → ∃ A, family A ∧ A.Spans G)
    (pairs : ∀ A B, family A → family B → (A.cartesianProd B).PebblingLe 64) :
    Target_GrahamPebbling_Class0_Order8 := by
  intro G H cg ch pg ph
  obtain ⟨A,fa,ag⟩ := covers G cg pg
  obtain ⟨B,fb,bh⟩ := covers H ch ph
  exact (ag.product bh).bound (pairs A B fa fb)

end GrahamPebbling
