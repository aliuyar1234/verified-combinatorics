import AharoniBerger.SixBoardTransport

namespace AharoniBerger.CoverNormalize

def next (m t x : Nat) := if x = t ∧ x < m then t+1 else t

def Valid (m : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | t, x::xs => (x = m ∨ x ≤ t ∧ x < m) ∧ Valid m (next m t x) xs

def decode (p : Fin m → Fin m) (x : Nat) : Option (Fin m) :=
  if h : x < m then some (p ⟨x,h⟩) else none

private def swap (a b i : Fin m) := if i = a then b else if i = b then a else i

private theorem swap_inj (a b : Fin m) : Function.Injective (swap a b) := by
  intro i j h
  grind [swap]

/-- Rename diagonal slots in order of first occurrence. Earlier names are
fixed at every step. The digit m represents an endpoint outside the diagonal. -/
theorem normalize (raw : List (Option (Fin m))) (t : Nat) (p : Fin m → Fin m)
    (hp : Function.Injective p) :
    ∃ (xs : List Nat) (q : Fin m → Fin m), Function.Injective q ∧
      (∀ i : Fin m, i.val < t → q i = p i) ∧ Valid m t xs ∧ xs.map (decode q) = raw := by
  induction raw generalizing t p with
  | nil => exact ⟨[],p,hp,fun _ _ => rfl,trivial,rfl⟩
  | cons z zs ih =>
    cases z with
    | none =>
      obtain ⟨ys,q,hq,fix,hv,he⟩ := ih t p hp
      exact ⟨m::ys,q,hq,fix,⟨Or.inl rfl,by simpa [next] using hv⟩,by simp [decode,he]⟩
    | some z =>
      obtain ⟨a,ha⟩ := SixBoard.onto p hp z
      by_cases old : a.val < t
      · obtain ⟨ys,q,hq,fix,hv,he⟩ := ih t p hp
        refine ⟨a.val::ys,q,hq,fix,⟨Or.inr ⟨by omega,a.isLt⟩,?_⟩,?_⟩
        · simpa [next,show a.val ≠ t by omega] using hv
        · simp [decode,a.isLt,fix a old,ha,he]
      · have ht : t < m := by have := a.isLt; omega
        let i : Fin m := ⟨t,ht⟩
        let p' := p ∘ swap i a
        obtain ⟨ys,q,hq,fix,hv,he⟩ := ih (t+1) p' (hp.comp (swap_inj i a))
        refine ⟨t::ys,q,hq,?_,⟨Or.inr ⟨Nat.le_refl _,i.isLt⟩,by simpa [next,ht] using hv⟩,?_⟩
        · intro j hj
          rw [fix j (by omega)]
          have hji : j ≠ i := fun eq => by subst j; exact (Nat.lt_irrefl t) hj
          have hja : j ≠ a := fun eq => by subst j; omega
          simp [p',swap,hji,hja]
        · have eq : q i = z := (fix i (Nat.lt_succ_self t)).trans (by simp [p',swap,ha])
          simp only [List.map_cons,he,List.cons.injEq,and_true,decode,dite_true,ht,↓reduceDIte]
          exact congrArg some eq

end AharoniBerger.CoverNormalize
