import RyserNonIntersecting.Forcing

namespace RyserNonIntersecting.PartiteHypergraph

/-- The rows select distinct vertices in each of the two projected parts. -/
def ProjectedMatching (H : PartiteHypergraph r m) (p q : Fin r) (f : Fin n → Fin m) : Prop :=
  (∀ i j, H.edge (f i) p = H.edge (f j) p → i = j) ∧
  (∀ i j, H.edge (f i) q = H.edge (f j) q → i = j)

private theorem addRow {H : PartiteHypergraph r m} {p q : Fin r} {f : Fin n → Fin m}
    (hf : H.ProjectedMatching p q f) {a : Fin m}
    (hp : ∀ i, H.edge (f i) p ≠ H.edge a p) (hq : ∀ i, H.edge (f i) q ≠ H.edge a q) :
    ∃ g : Fin (n+1) → Fin m, H.ProjectedMatching p q g := by
  let g (i : Fin (n+1)) := if h : i.val < n then f ⟨i.val,h⟩ else a
  have inj (s : Fin r) (hs : ∀ i j, H.edge (f i) s = H.edge (f j) s → i = j)
      (fresh : ∀ i, H.edge (f i) s ≠ H.edge a s) (i j : Fin (n+1))
      (e : H.edge (g i) s = H.edge (g j) s) : i = j := by
    apply Fin.ext
    unfold g at e
    split at e <;> split at e
    · exact congrArg (Fin.val (n := n)) (hs _ _ e)
    · exact False.elim (fresh _ e)
    · exact False.elim (fresh _ e.symm)
    · omega
  exact ⟨g,inj p hf.1 hp,inj q hf.2 hq⟩

private theorem augment {H : PartiteHypergraph r m} {p q : Fin r} {n : Nat}
    (hn : ¬H.HasTransversalAtMost n) (f : Fin n → Fin m) (hf : H.ProjectedMatching p q f) :
    ∃ g : Fin (n+1) → Fin m, H.ProjectedMatching p q g := by
  classical
  let Free (todo : List (Fin n)) (v : Nat) := ∃ g : Fin n → Fin m,
    H.ProjectedMatching p q g ∧ (∀ i, H.edge (g i) q = H.edge (f i) q) ∧
    (∀ i ∈ todo, g i = f i) ∧ (∀ i, H.edge (g i) p ≠ v)
  have loop (todo : List (Fin n)) (nodup : todo.Nodup)
      (free : ∀ i, i ∉ todo → Free todo (H.edge (f i) p)) :
      ∃ g : Fin (n+1) → Fin m, H.ProjectedMatching p q g := by
    induction hsize : todo.length using Nat.strongRecOn generalizing todo with
    | ind size ih =>
      let vertex (i : Fin n) : Fin r × Nat :=
        if i ∈ todo then (p,H.edge (f i) p) else (q,H.edge (f i) q)
      let S := (List.finRange n).map vertex
      obtain ⟨a,avoid⟩ := avoidingEdge hn S (by simp [S])
      have av (i) := avoid (vertex i) (List.mem_map_of_mem (l := List.finRange n) (List.mem_finRange i))
      have fa : Free todo (H.edge a p) := by
        by_cases e : ∃ i, H.edge (f i) p = H.edge a p
        · obtain ⟨i,eq⟩ := e
          have hi : i ∉ todo := by
            intro h
            exact (by simpa [vertex,h] using av i : H.edge a p ≠ H.edge (f i) p) eq.symm
          exact eq ▸ free i hi
        · exact ⟨f,hf,fun _ => rfl,fun _ _ => rfl,fun i eq => e ⟨i,eq⟩⟩
      obtain ⟨g,hg,rights,fixed,miss⟩ := fa
      by_cases hright : ∃ j, H.edge a q = H.edge (f j) q
      · obtain ⟨j,ej⟩ := hright
        have hj : j ∈ todo := by
          apply Classical.byContradiction
          intro no
          exact (by simpa [vertex,no] using av j : H.edge a q ≠ H.edge (f j) q) ej
        let rem := todo.erase j
        have shorter : rem.length < size := by
          have hl := List.length_erase_of_mem hj
          have hpos := List.length_pos_of_mem hj
          dsimp [rem]
          omega
        refine ih rem.length shorter rem (nodup.erase _) ?_ rfl
        intro i hi
        by_cases eq : i = j
        · subst i
          let g' (k : Fin n) := if k = j then a else g k
          have right' (k) : H.edge (g' k) q = H.edge (f k) q := by
            by_cases hk : k = j <;> simp_all [g']
          have left' (k l) (e : H.edge (g' k) p = H.edge (g' l) p) : k = l := by
            by_cases hk : k = j <;> by_cases hl : l = j <;>
              simp_all [g'] <;> first | exact hg.1 _ _ e | grind
          refine ⟨g',⟨left',fun k l e => hf.2 k l ((right' k).symm.trans (e.trans (right' l)))⟩,
            right',?_,?_⟩
          · intro k hk
            have hkj : k ≠ j := by
              intro eq
              subst k
              exact nodup.not_mem_erase hk
            simp [g',hkj,fixed k (List.mem_of_mem_erase hk)]
          · intro k eq
            by_cases hk : k = j
            · have h := miss j
              rw [fixed j hj] at h
              exact h (by simpa [g',hk] using eq.symm)
            · have e : k = j := hg.1 k j (by simpa [g',hk,fixed j hj] using eq)
              exact hk e
        · have hnot : i ∉ todo := fun h => hi ((List.mem_erase_of_ne eq).2 h)
          obtain ⟨g₀,hm,hr,hf₀,hv⟩ := free i hnot
          exact ⟨g₀,hm,hr,fun k hk => hf₀ k (List.mem_of_mem_erase hk),hv⟩
      · exact addRow hg miss (fun i e => hright ⟨i,e.symm.trans (rights i)⟩)
  exact loop (List.finRange n) (List.nodup_finRange _) (fun i h => False.elim (h (List.mem_finRange i)))

/-- A failed t-cover forces t+1 rows that are disjoint on any chosen pair of parts. -/
theorem projectedMatching_of_noCover {H : PartiteHypergraph r m} {t : Nat}
    (hn : ¬ H.HasTransversalAtMost t) (p q : Fin r) :
    ∃ f : Fin (t+1) → Fin m, H.ProjectedMatching p q f := by
  induction t with
  | zero =>
    exact augment hn (fun i => Fin.elim0 i) ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    have h : ¬H.HasTransversalAtMost t := by
      rintro ⟨S,hs,hit⟩
      exact hn ⟨S,by omega,hit⟩
    obtain ⟨f,hf⟩ := ih h
    exact augment hn f hf

end RyserNonIntersecting.PartiteHypergraph
