import KotzigP1F.Defs

namespace KotzigP1F.Solution

/-- An automorphism fixing three distinct vertices acts identically on vertices.
The two edges from the first vertex pin down two colours. Their alternating
walk visits the entire graph and is fixed step by step. -/
theorem fixed_three {n : Nat} (F : OneFactorization n) (perfect : F.IsPerfect)
    (v : Fin (2*n) → Fin (2*n)) (c : Fin (2*n-1) → Fin (2*n-1))
    (preserves : ∀ a x, v (F.mate a x) = F.mate (c a) (v x))
    {x y z : Fin (2*n)} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (fx : v x=x) (fy : v y=y) (fz : v z=z) : ∀ u, v u=u := by
  obtain ⟨a,ha⟩ := F.cover x y xy
  obtain ⟨b,hb⟩ := F.cover x z xz
  have fixed a t (h : F.mate a x=t) (ft : v t=t) : c a=a := by
    apply F.disjoint _ _ x
    simpa [h,fx,ft] using (preserves a x).symm
  have fa := fixed a y ha fy
  have fb := fixed b z hb fz
  have ne : a≠b := fun e => yz (ha.symm.trans (e ▸ hb))
  have walk k : v (F.altWalk a b x k)=F.altWalk a b x k := by
    induction k with
    | zero => exact fx
    | succ k ih => rw [OneFactorization.altWalk]; split <;> simp [preserves,fa,fb,ih]
  intro u
  obtain ⟨k,_,rfl⟩ := perfect a b ne x u
  exact walk k

end KotzigP1F.Solution
