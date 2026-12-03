import KotzigP1F.Model

namespace KotzigP1F.Solution

/-- Every nonempty set closed under both matching involutions contains every vertex. -/
def ConnectedPair {V : Type} (f g : V → V) : Prop :=
  ∀ S : V → Prop, (∀ x, S x → S (f x)) → (∀ x, S x → S (g x)) →
    ∀ x y, S x → S y

private theorem least {P : Nat → Prop} (ex : ∃ i, P i) :
    ∃ j, P j ∧ ∀ i, i<j → ¬P i := by
  classical
  obtain ⟨i,hi⟩ := ex
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ k, k<i ∧ P k
    · obtain ⟨k,hk,hp⟩ := earlier
      exact ih k hk hp
    · exact ⟨i,hi,fun k hk hp => earlier ⟨k,hk,hp⟩⟩

theorem hamilton_of_connected {n} (F : OneFactorization n) {a b} (ab : a≠b)
    (conn : ConnectedPair (F.mate a) (F.mate b)) : F.IsHamiltonPair a b := by
  classical
  intro root y
  let w := F.altWalk a b root
  let c (k : Nat) := if k%2=0 then a else b
  have step k : w (k+1)=F.mate (c k) (w k) := by
    dsimp [w,c]; rw [OneFactorization.altWalk]; split <;> rfl
  have back k : F.mate (c k) (w (k+1))=w k := by rw [step,F.invol]
  have diff k : c k≠c (k+1) := by
    simp only [c]; split <;> split <;> first | assumption | exact Ne.symm ab | omega
  have n1 k : w (k+1)≠w k := by rw [step]; exact F.no_fix _ _
  have n2 k : w (k+2)≠w k := by
    intro h
    apply diff k
    apply F.disjoint _ _ (w (k+1))
    rw [back,← step,h]
  let P j := ∃ i, i<j ∧ w i=w j
  obtain ⟨j,⟨⟨i,hi,he⟩, bound⟩, minimal⟩ := least (P := fun j => P j ∧ j≤2*n) (by
    apply Classical.byContradiction
    intro no
    let f (k : Fin (2*n+1)) := w k.val
    have inj {u v} (eq : f u=f v) : u=v := by
      apply Fin.ext
      dsimp [f] at eq
      by_cases h : u.val<v.val
      · exact False.elim (no ⟨v.val,⟨u.val,h,eq⟩,by omega⟩)
      by_cases h' : v.val<u.val
      · exact False.elim (no ⟨u.val,⟨v.val,h',eq.symm⟩,by omega⟩)
      omega
    have nodup : ((List.finRange (2*n+1)).map f).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (inj eq)))
    have len := nodup.length_le_of_subset (l₂ := List.finRange (2*n))
      (fun {x} _ => List.mem_finRange x)
    simp at len
    omega)
  have unique {u v} (hu : u<j) (hv : v<j) (eq : w u=w v) : u=v := by
    by_cases h : u<v
    · exact False.elim (minimal v hv ⟨⟨u,h,eq⟩,by omega⟩)
    by_cases h' : v<u
    · exact False.elim (minimal u hu ⟨⟨v,h',eq.symm⟩,by omega⟩)
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have start : i=0 := by
    apply Classical.byContradiction
    intro nz
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have hprev : F.mate (c t) (w (u+1))=w t := by rw [he,back]
    by_cases eq : c t=c u
    · rw [eq,back] at hprev
      have := unique (by omega) (by omega) hprev
      omega
    · have eq' : c t=c (u+1) := by
        simp only [c] at eq ⊢
        split at eq <;> split at eq <;> split <;> split <;> first | rfl | contradiction | omega
      rw [eq',← step] at hprev
      have gap : u+2<t+1 := by
        apply Classical.byContradiction
        intro contra
        have same : u+2=t+1 := by omega
        exact n1 (u+1) (by rw [same]; exact he.symm)
      have := unique gap (by omega) hprev
      have same : u+3=t+1 := by omega
      exact n2 (u+1) (by rw [same]; exact he.symm)
  subst i
  have endOdd : t%2=1 := by
    apply Classical.byContradiction
    intro hn
    have eq : c t=c 0 := by simp [c,show t%2=0 by omega]
    have hprev : F.mate (c t) (w 0)=w t := by rw [he,back]
    rw [eq,← step] at hprev
    have pos : 0<t := by
      apply Classical.byContradiction
      intro hz
      have tt : t=0 := by omega
      exact n1 0 (by simpa [tt] using he.symm)
    have := unique (by omega) (by omega) hprev
    omega
  let S v := ∃ k, k<t+1 ∧ w k=v
  have closed d (hd : d=a ∨ d=b) : ∀ x, S x → S (F.mate d x) := by
    rintro _ ⟨k,hk,rfl⟩
    by_cases eq : d=c k
    · rw [eq,← step]
      by_cases last : k=t
      · exact ⟨0,by omega,by simpa [last] using he⟩
      · exact ⟨k+1,by omega,rfl⟩
    · cases k with
      | zero =>
        have dt : d=c t := by simpa [c,endOdd] using hd.resolve_left (by simpa [c] using eq)
        exact ⟨t,by omega,by rw [dt,he,back]⟩
      | succ k =>
        have dk : d=c k := by
          rcases hd with rfl|rfl <;> simp only [c] at eq ⊢ <;>
            split at eq <;> split <;> first | rfl | contradiction | omega
        exact ⟨k,by omega,by rw [dk,back]⟩
  obtain ⟨k,hk,hy⟩ := conn S (closed a (.inl rfl)) (closed b (.inr rfl))
    root y ⟨0,by omega,rfl⟩
  exact ⟨k,by omega,hy⟩

end KotzigP1F.Solution
