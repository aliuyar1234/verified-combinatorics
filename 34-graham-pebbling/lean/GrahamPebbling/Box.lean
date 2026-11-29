import GrahamPebbling.WeightFunction

namespace GrahamPebbling
namespace BoxProof
variable {n : Nat} {G : FinGraph n} {r : Fin n}

structure Row (G : FinGraph n) (r : Fin n) where
  w : Fin n → Nat
  valid : ValidWeight G r w

def sumRows : List (Nat × Row G r) → Row G r
  | [] => ⟨fun _ => 0, by
      have zero := validScale 0 (strategyValid (G := G) (r := r) (w := fun _ => 0)
        ⟨rfl, by intro x h; contradiction⟩)
      simpa using zero⟩
  | (k,row)::xs =>
    let rest := sumRows xs
    ⟨fun v => k*row.w v + rest.w v, validAdd (validScale k row.valid) rest.valid⟩

theorem extended {b w : Fin n → Nat} (base : ValidWeight G r b)
    (parent : Fin n → Fin n) (under : ∀ v, b v ≤ w v)
    (edge : ∀ v, b v < w v → G.adj v (parent v) = true ∧ 2*w v ≤ w (parent v)) :
    ValidWeight G r w := by
  let f := fun v => w v - b v
  have eq : (fun v => b v + f v) = w := by
    funext v; simp only [f]; have := under v; omega
  rw [← eq]
  apply extendValid b f base
  intro x pos
  have h : b x < w x := by simp only [f] at pos; omega
  obtain ⟨e,k⟩ := edge x h
  exact Or.inr ⟨_,e,by simpa only [congrFun eq] using k⟩

def setAt (a : Fin n → Nat) (v : Fin n) (k : Nat) := fun u => if u=v then k else a u

def Reject (G : FinGraph n) (r : Fin n) (k : Nat) (lo hi : Fin n → Nat) :=
  ∀ C : Fin n → Nat, (∀ v, lo v ≤ C v) → (∀ v, C v ≤ hi v) →
    k ≤ totalPebbles C → ¬ G.RootSolvable C r → False

theorem cut {k lo hi} (v : Fin n) (m : Nat)
    (left : Reject G r k lo (setAt hi v m))
    (right : Reject G r k (setAt lo v (m+1)) hi) : Reject G r k lo hi := by
  intro C low high mass fail
  by_cases h : C v ≤ m
  · apply left C low _ mass fail
    intro u; by_cases e : u=v <;> simp [setAt,e,h,high]
  · apply right C _ high mass fail
    intro u; by_cases e : u=v
    · subst u; simp only [setAt,ite_true]; omega
    · simp [setAt,e,low]

theorem leaf {k lo hi} (row : Row G r) (d : Nat)
    (check : totalPebbles row.w + score (fun v => d-row.w v) hi <
      d*k + score (fun v => row.w v-d) lo) : Reject G r k lo hi := by
  intro C lower upper mass fail
  exact boxContradiction row.valid lower upper check mass fail

theorem finish {k} (h : Reject G r k (fun _ => 0) (fun v => if v=r then 0 else k))
    (C : Fin n → Nat) (mass : k ≤ totalPebbles C) : G.RootSolvable C r := by
  apply boundedSuffices _ C mass
  intro A cap enough
  apply Classical.byContradiction
  intro fail
  have empty : A r = 0 := by
    apply Classical.byContradiction; intro nonzero
    exact fail ⟨A,.refl _,by omega⟩
  apply h A (by simp) _ enough fail
  intro v; by_cases e : v=r <;> simp [e,empty,cap]

end BoxProof
end GrahamPebbling
