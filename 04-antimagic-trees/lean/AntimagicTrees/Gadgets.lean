import AntimagicTrees.TreeRoot

namespace AntimagicTrees

/-- The chosen vertex has residue zero under the same labeling that separates all vertices. -/
def GracefulAt {n} (T : FinTree n) (r : Fin n) :=
  ∃ f, IsValidEdgeBijection T f ∧ (∀ u v, vertexSum T f u%n=vertexSum T f v%n → u=v) ∧
    vertexSum T f r%n=0

theorem GracefulAt.edgeGraceful {n} {T : FinTree n} {r} (h : GracefulAt T r) : IsEdgeGraceful T := by
  obtain ⟨f,hf,inj,_⟩ := h; exact ⟨f,hf,inj⟩

theorem gracefulAt_of_rooted {n} (T : FinTree n) (r : Fin n) (g : Fin n → Fin n)
    (hg : RootBijection r g) (inj : ∀ u v, rootedSum T r g u%n=rootedSum T r g v%n → u=v)
    (root : rootedSum T r g r%n=0) : GracefulAt T r := by
  let f := edgeLabels T r g
  have agree (v) : vertexSum T f v=rootedSum T r g v := by
    rw [vertexSum_rooted T r v f]
    unfold rootedSum
    have hm : ((children T r v).map fun w => f (parentEdge T r w)) =
        ((children T r v).map fun w => (g w).val) := by
      apply List.map_congr_left
      intro w hw
      exact edgeLabels_parent T r w g ((mem_nonroots ..).1 (List.mem_filter.mp hw).1)
    rw [hm]; by_cases vr : v=r <;> simp [f,vr,hg.1,edgeLabels_parent]
  exact ⟨f,edgeLabels_valid T r hg,fun u v e => inj u v (by rwa [←agree,←agree]),by rw [agree,root]⟩

private theorem swapped_sums_injective {n} {T : FinTree n} {r a b : Fin n} {g : Fin n → Fin n}
    (hg : RootBijection r g) (hab : a ≠ b)
    (ha : rootedSum T r g a % n = (g b).val)
    (hb : rootedSum T r g b % n = (g a).val)
    (hfix : ∀ v, v ≠ a → v ≠ b → rootedSum T r g v % n = (g v).val) :
    ∀ u v, rootedSum T r g u%n=rootedSum T r g v%n → u=v := by
  let swap := fun x : Fin n => if x = a then b else if x = b then a else x
  have twice (x) : swap (swap x) = x := by
    by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all [swap,Ne.symm hab]
  have eval (x) : rootedSum T r g x % n = (g (swap x)).val := by
    by_cases xa : x = a
    · simpa [swap,xa] using ha
    · by_cases xb : x = b
      · simpa [swap,xb,Ne.symm hab] using hb
      · simpa [swap,xa,xb] using hfix x xa xb
  intro u v h
  rw [eval,eval] at h
  have e := congrArg swap (hg.2.1 _ _ (Fin.ext h))
  rwa [twice,twice] at e

theorem two_unary_swap {n} {T : FinTree n} {r a b : Fin n} {g : Fin n → Fin n}
    (hg : RootBijection r g) (hab : a ≠ b)
    (ha : rootedSum T r g a % n = (g b).val)
    (hb : rootedSum T r g b % n = (g a).val)
    (hfix : ∀ v, v ≠ a → v ≠ b → rootedSum T r g v % n = (g v).val) :
    IsEdgeGraceful T := by
  exact (edgeGraceful_iff_rooted T r).2 ⟨g,hg,swapped_sums_injective hg hab ha hb hfix⟩

theorem two_unary_swap_at {n} {T : FinTree n} {r a b : Fin n} {g : Fin n → Fin n}
    (hg : RootBijection r g) (ar : a≠r) (br : b≠r) (hab : a ≠ b)
    (ha : rootedSum T r g a % n = (g b).val)
    (hb : rootedSum T r g b % n = (g a).val)
    (hfix : ∀ v, v ≠ a → v ≠ b → rootedSum T r g v % n = (g v).val) :
    GracefulAt T r := by
  apply gracefulAt_of_rooted T r g hg (swapped_sums_injective hg hab ha hb hfix)
  rw [hfix r (Ne.symm ar) (Ne.symm br),hg.1]

/-- The two-child common-parent core uses indices 1 and 2. Input and output lists
    themselves keep track of distinctness and the two sums that exchange labels. -/
theorem common_two_child_core (q : Nat) (hq : 5 ≤ q) :
    [1,q-1,q-2,2].Nodup ∧
    (1 + (q-1)) % q = 0 ∧ (1 + (q-2)) % q = q-1 ∧ ((q-1)+2) % q = 1 := by
  have pos : 0 < q := by omega
  have l1 : 1+(q-1) = q := by omega
  have l2 : 1+(q-2) = q-1 := by omega
  have l3 : (q-1)+2 = 1+q := by omega
  simp [List.nodup_cons,l1,l2,l3,Nat.mod_eq_of_lt (show q-1<q by omega),
    Nat.mod_eq_of_lt (show 1<q by omega)]
  omega

def augmentedSum {α : Type} [DecidableEq α] (s : α → Nat) (q : Nat) (w : α) : Option α → Nat
  | none => q
  | some v => if v = w then s v+q else s v

/-- A largest-label extension preserves all old residues. This is the exact
    condition on integer sums needed to distinguish the newly attached leaf. -/
theorem leaf_extension_iff {α : Type} [DecidableEq α] (s : α → Nat) (q : Nat) (w : α)
    (hi : ∀ u v, s u % q = s v % q → u = v) :
    let extended := augmentedSum s q w
    (∀ u v, extended u = extended v → u = v) ↔
      s w ≠ 0 ∧ ∀ v, v ≠ w → s v ≠ q := by
  dsimp only
  unfold augmentedSum
  constructor
  · intro inj
    constructor
    · intro h
      have := inj (some w) none (by simp [h])
      contradiction
    · intro v hv eq
      have := inj (some v) none (by simp [hv,eq])
      contradiction
  · rintro ⟨pos,others⟩ u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v =>
        by_cases e : v = w
        · subst v; simp at h; omega
        · simp [e] at h; exact False.elim (others v e h.symm)
    | some u =>
      cases v with
      | none =>
        by_cases e : u = w
        · subst u; simp at h; omega
        · simp [e] at h; exact False.elim (others u e h)
      | some v =>
        have eq := congrArg (fun x => x % q) h
        apply congrArg some
        apply hi
        by_cases hu : u = w <;> by_cases hv : v = w <;> simp [hu,hv] at eq ⊢ <;> assumption

/-- The zero residue at the attachment vertex suffices for leaf extension. -/
theorem leaf_extension_root_zero {α : Type} [DecidableEq α] (s : α → Nat) (q : Nat) (w : α)
    (hi : ∀ u v, s u % q = s v % q → u = v) (hz : s w % q = 0) (hp : 0 < s w) :
    let extended := augmentedSum s q w
    ∀ u v, extended u = extended v → u = v := by
  apply (leaf_extension_iff s q w hi).2
  refine ⟨by omega,fun v hv e => hv (hi v w ?_)⟩
  simp [e,hz]

/-- Injective residues away from two zero vertices suffice if their natural sums differ. -/
theorem two_zero_residues_antimagic {n} {T : FinTree n} {f : Fin n × Fin n → Nat}
    (hf : IsValidEdgeBijection T f) (q : Nat) (r z : Fin n)
    (hres : ∀ u v, vertexSum T f u % q = vertexSum T f v % q →
      u = v ∨ (u = r ∧ v = z) ∨ (u = z ∧ v = r))
    (hsep : vertexSum T f r ≠ vertexSum T f z) : IsAntimagic T := by
  refine ⟨f,hf,fun u v eq => ?_⟩
  rcases hres u v (congrArg (fun x => x % q) eq) with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact he
  · exact False.elim (hsep eq)
  · exact False.elim (hsep eq.symm)

end AntimagicTrees
