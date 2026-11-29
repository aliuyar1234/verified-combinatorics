import LinearArboricity.Defs

namespace LinearArboricity.Solution

theorem minimumWitness {α : Type} {P : α → Prop} (f : α → Nat) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  obtain ⟨a,ha⟩ := h
  suffices go : ∀ t a, f a = t → P a → ∃ c, P c ∧ ∀ b, P b → f c ≤ f b from go _ a rfl ha
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro a e ha
    by_cases smaller : ∃ b, P b ∧ f b < t
    · obtain ⟨b,hb,lt⟩ := smaller
      exact ih _ lt b rfl hb
    · exact ⟨a,ha,fun b hb => Nat.le_of_not_gt (fun lt => smaller ⟨b,hb,e ▸ lt⟩)⟩

private def Reps {k n} (G : SimpleGraph n) (L : Fin k → List (Fin n))
    (I : List (Fin k)) (r : Fin k → Fin n) :=
  (∀ i ∈ I, r i ∈ L i) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.adj (r i) (r j)

private def LayerReps {k n} (G : SimpleGraph n) (L : Fin k → List (Fin n))
    (I B : List (Fin k)) (X : List (Fin n)) (s r : Fin k → Fin n) :=
  Reps G L I r ∧ (∀ i ∈ B, r i = s i) ∧
    ∀ i ∈ I, i ∉ B → ∀ x ∈ X, ¬ G.adj x (r i)

/-- Bound on the number of distinct neighbors of the two ends of any edge. -/
def EdgeNeighborhoodAtMost {n} (G : SimpleGraph n) (d : Nat) :=
  ∀ a b, G.adj a b → ∃ L : List (Fin n), L.length ≤ d ∧ ∀ v, G.adj a v ∨ G.adj b v → v ∈ L

private theorem undominated {n k d} (G : SimpleGraph n) (degree : EdgeNeighborhoodAtMost G d)
    (L : Fin k → List (Fin n)) (distinct : ∀ i, (L i).Nodup)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ L i, v ∉ L j)
    (size : ∀ i, d ≤ (L i).length) (positive : 0 < d)
    (A : List (Fin k)) (nd : A.Nodup) (D : List (Fin n × Fin n)) (short : D.length < A.length)
    (edges : ∀ e ∈ D, G.adj e.1 e.2) :
    ∃ i ∈ A, ∃ v ∈ L i, ∀ e ∈ D, ¬ (G.adj e.1 v ∨ G.adj e.2 v) := by
  classical
  let N (e : Fin n × Fin n) := if h : G.adj e.1 e.2 then (degree _ _ h).choose else []
  have lim e : (N e).length ≤ d := by
    dsimp [N]; split <;> rename_i h
    · exact (degree _ _ h).choose_spec.1
    · simp
  have spec e (he : e ∈ D) v (adj : G.adj e.1 v ∨ G.adj e.2 v) : v ∈ N e := by
    simp only [N,dite_eq_left (edges _ he)]; exact (degree _ _ (edges _ he)).choose_spec.2 _ adj
  have ndAll : (A.flatMap L).Nodup := List.pairwise_flatMap.mpr
    ⟨fun i _ => distinct i,nd.imp (by intro i j ne v hv w hw e; exact disjoint i j ne _ hv (e ▸ hw))⟩
  have lower (J : List (Fin k)) : J.length*d ≤ (J.flatMap L).length := by
    induction J with
    | nil => simp
    | cons i J ih => simp only [List.length_cons,Nat.add_mul,List.flatMap_cons,List.length_append,Nat.one_mul]; have := size i; omega
  have upper (Y : List (Fin n × Fin n)) : (Y.flatMap N).length ≤ Y.length*d := by
    induction Y with
    | nil => simp
    | cons v Y ih => simp only [List.length_cons,Nat.add_mul,List.flatMap_cons,List.length_append,Nat.one_mul]; have h : (N v).length ≤ d := lim v; omega
  apply Classical.byContradiction
  intro no
  have incl : A.flatMap L ⊆ D.flatMap N := by
    intro v hv
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hv
    apply Classical.byContradiction
    intro absent
    exact no ⟨i,hi,v,mem,fun x hx adj => absent (List.mem_flatMap.mpr ⟨x,hx,spec x hx _ adj⟩)⟩
  have lt := Nat.mul_lt_mul_of_pos_right short positive
  have lim := Nat.le_trans (lower A) (Nat.le_trans (ndAll.length_le_of_subset incl) (upper D))
  omega

/-- Keep the representatives in B fixed. Every other representative avoids the
old pivots X. A new pivot minimizes its number of blocking representatives
among all such transversals. Replacing a newly fixed representative by a free
vertex would contradict that minimum. Thus each unsuccessful extension fixes
at least one more block. -/
private theorem augment {n k d} (G : SimpleGraph n) (degree : EdgeNeighborhoodAtMost G d)
    (L : Fin k → List (Fin n)) (distinct : ∀ i, (L i).Nodup)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ L i, v ∉ L j)
    (size : ∀ i, d ≤ (L i).length) (positive : 0 < d)
    (I : List (Fin k)) (nd : I.Nodup) (t : Fin k) (fresh : t ∉ I)
    (start : ∃ r, Reps G L I r) : ∃ r, Reps G L (t :: I) r := by
  classical
  apply Classical.byContradiction
  intro fail
  let free (y : Fin n) (r : Fin k → Fin n) := ∀ i ∈ I, ¬ G.adj y (r i)
  let blocked (B : List (Fin k)) (X : List (Fin n)) (s : Fin k → Fin n) :=
    ∀ r, LayerReps G L I B X s r → ∀ i ∈ t :: B, ∀ y ∈ L i,
      (∀ x ∈ X, ¬ G.adj x y) → ¬ free y r
  have go (fuel : Nat) : ∀ (B : List (Fin k)) (X : List (Fin n)) s (pivot : Fin k → Fin n),
      I.length - B.length = fuel → B ⊆ I → B.Nodup → (∀ j ∈ B, G.adj (pivot j) (s j)) →
      (∀ z ∈ X, ∃ j ∈ B, pivot j = z) →
      (∃ r, LayerReps G L I B X s r) → blocked B X s → False := by
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro B X s pivot eq sub ndB edges onto has barrier
      have ft : t ∉ B := fun h => fresh (sub h)
      let D := B.map fun j => (pivot j,s j)
      obtain ⟨i,hi,x,hx,avoid⟩ := undominated G degree L distinct disjoint size positive
        (t :: B) (List.nodup_cons.mpr ⟨ft,ndB⟩) D (by simp [D]) (by
          intro e he; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he; exact edges _ hj)
      have incidence j (hj : j ∈ B) := avoid (pivot j,s j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
      have ax z (hz : z ∈ X) : ¬ G.adj z x := by
        obtain ⟨j,hj,rfl⟩ := onto _ hz
        exact fun h => incidence _ hj (.inl h)
      have ab j (hj : j ∈ B) : ¬ G.adj x (s j) := fun e => incidence _ hj (.inr (G.symm _ _ e))
      let hits (r : Fin k → Fin n) := I.filter fun j => decide (G.adj x (r j))
      have hit r j : j ∈ hits r ↔ j ∈ I ∧ G.adj x (r j) := by simp [hits]
      obtain ⟨r,hr,minimal⟩ := minimumWitness (fun r => (hits r).length) has
      let H := hits r
      have nonempty : 0 < H.length := by
        apply Nat.pos_of_ne_zero
        intro z
        apply barrier r hr i hi x hx ax
        intro j hj h
        have mem := (hit r j).mpr ⟨hj,h⟩
        change j ∈ H at mem
        rw [List.length_eq_zero_iff.mp z] at mem
        contradiction
      have sep j (hj : j ∈ H) : j ∉ B := by
        intro mem
        exact ab _ mem ((hr.2.1 _ mem) ▸ ((hit ..).mp hj).2)
      have sub' : H ++ B ⊆ I := by
        intro j hj
        rcases List.mem_append.mp hj with mem | mem
        · exact ((hit ..).mp mem).1
        · exact sub mem
      have nd' : (H ++ B).Nodup := List.pairwise_append.mpr
        ⟨nd.filter _,ndB,fun j hj w hw e => sep j hj (e ▸ hw)⟩
      have old (u) (hu : LayerReps G L I (H ++ B) (x :: X) r u) : LayerReps G L I B X s u := by
        refine ⟨hu.1,fun j hj => (hu.2.1 j (List.mem_append_right _ hj)).trans (hr.2.1 _ hj),?_⟩
        intro j hj notB z hz
        by_cases m : j ∈ H
        · rw [hu.2.1 _ (List.mem_append_left _ m)]
          exact hr.2.2 _ hj notB _ hz
        · exact hu.2.2 _ hj (by simp [m,notB]) _ (by simp [hz])
      have rep : LayerReps G L I (H ++ B) (x :: X) r r := by
        refine ⟨hr.1,by simp,?_⟩
        intro j hj hn z hz
        simp only [List.mem_append,not_or] at hn
        rcases List.mem_cons.mp hz with rfl | hz
        · exact fun h => hn.1 ((hit ..).mpr ⟨hj,h⟩)
        · exact hr.2.2 _ hj hn.2 _ hz
      refine ih (I.length - (H ++ B).length) (by
        have := nd'.length_le_of_subset sub'; simp at this ⊢; omega)
        (H ++ B) (x :: X) r (fun j => if j ∈ H then x else pivot j) rfl sub' nd' ?_ ?_ ⟨r,rep⟩ ?_
      · intro j hj
        rcases List.mem_append.mp hj with h | h
        · simpa [h] using ((hit ..).mp h).2
        · have no : j ∉ H := fun m => sep _ m h
          simpa [no,hr.2.1 _ h] using edges _ h
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos nonempty
          exact ⟨j,List.mem_append_left _ hj,by simp [hj]⟩
        · obtain ⟨j,hj,e⟩ := onto _ hz
          exact ⟨j,List.mem_append_right _ hj,by simp [show j ∉ H from fun h => sep _ h hj,e]⟩
      intro u hu j hj y hy clean fy
      have prior := old u hu
      have cleanOld z (hz : z ∈ X) := clean z (List.mem_cons_of_mem _ hz)
      by_cases mem : j ∈ t :: B
      · exact barrier _ prior _ mem _ hy cleanOld fy
      have inH : j ∈ H := by
        simp only [List.mem_cons,List.mem_append] at hj mem
        grind
      let v p := if p = j then y else u p
      have valid : LayerReps G L I B X s v := by
        refine ⟨⟨?_,?_⟩,?_,?_⟩
        · intro p hp; by_cases e : p = j <;> simp [v,e,hy,prior.1.1 _ hp]
        · intro p hp q hq ne
          by_cases e : p = j <;> by_cases f : q = j <;> simp only [v,e,f,ite_true,ite_false]
          · exact False.elim (ne (e.trans f.symm))
          · exact fy _ hq
          · exact fun h => fy _ hp (G.symm _ _ h)
          · exact prior.1.2 _ hp _ hq ne
        · intro p hp
          have e : p ≠ j := fun e => sep _ inH (e ▸ hp)
          simpa [v,e] using prior.2.1 _ hp
        · intro p hp nb z hz
          by_cases e : p = j
          · simpa [v,e] using cleanOld _ hz
          · simpa [v,e] using prior.2.2 _ hp nb _ hz
      have fewer : hits v ⊆ H.erase j := by
        intro p hp
        obtain ⟨ip,adj⟩ := (hit ..).mp hp
        have ne : p ≠ j := by rintro rfl; exact clean x (by simp) (by simpa [v] using adj)
        apply (List.mem_erase_of_ne ne).mpr
        apply Classical.byContradiction
        intro nh
        have nb : p ∉ B := by
          intro hb
          exact ab _ hb (by simpa [v,ne,prior.2.1 _ hb] using adj)
        exact hu.2.2 _ ip (by simp [nh,nb]) x (by simp) (by simpa [v,ne] using adj)
      have le := List.Nodup.length_le_of_subset (nd.filter _ : (hits v).Nodup) fewer
      rw [List.length_erase_of_mem inH] at le
      change (hits v).length ≤ H.length - 1 at le
      have low : H.length ≤ (hits v).length := minimal v valid
      omega
  obtain ⟨r,hr⟩ := start
  apply go _ [] [] r r rfl (by simp) (by simp) (by simp) (by simp) ⟨r,hr,by simp,by simp⟩
  intro u hu j hj y hy _ fy
  have e : j = t := by simpa using hj
  subst j
  apply fail
  let v p := if p = t then y else u p
  refine ⟨v,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | m
    · simp [v,hy]
    · have ne : p ≠ t := fun e => fresh (e ▸ m)
      simpa [v,ne] using hu.1.1 _ m
  · intro p hp q hq ne
    rcases List.mem_cons.mp hp with rfl | m <;> rcases List.mem_cons.mp hq with rfl | l
    · exact False.elim (ne rfl)
    · simpa [v,Ne.symm ne] using fy _ l
    · simpa [v,ne] using fun h => fy _ m (G.symm _ _ h)
    · have p' : p ≠ t := fun e => fresh (e ▸ m)
      have q' : q ≠ t := fun e => fresh (e ▸ l)
      simpa [v,p',q'] using hu.1.2 _ m _ l ne

/-- The adjacent-neighborhood form of the independent transversal criterion. -/
theorem edgeNeighborhood_transversal {n k d} (G : SimpleGraph n) (degree : EdgeNeighborhoodAtMost G d)
    (L : Fin k → List (Fin n)) (distinct : ∀ i, (L i).Nodup)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ L i, v ∉ L j)
    (pos : 0 < d) (inhabitedBlock : ∀ i, L i ≠ []) (size : ∀ i, d ≤ (L i).length) :
    ∃ r : Fin k → Fin n, (∀ i, r i ∈ L i) ∧ ∀ i j, i ≠ j → ¬ G.adj (r i) (r j) := by
  let s i := (L i).head (inhabitedBlock i)
  have go (I : List (Fin k)) (nd : I.Nodup) : ∃ r, Reps G L I r := by
      induction I with
      | nil => exact ⟨s,by simp [Reps]⟩
      | cons t I ih =>
        obtain ⟨fr,di⟩ := List.nodup_cons.mp nd
        exact augment G degree L distinct disjoint size pos I di t fr (ih di)
  obtain ⟨r,hr⟩ := go _ (List.nodup_finRange k)
  exact ⟨r,fun i => hr.1 i (by simp),fun i j => hr.2 i (by simp) j (by simp)⟩

/-- Haxell's independent transversal theorem for disjoint nonempty finite blocks.
Vertices outside the blocks are allowed. -/
theorem haxell_independent_transversal {n k d} (G : SimpleGraph n) (degree : DegreeAtMost G d)
    (L : Fin k → List (Fin n)) (distinct : ∀ i, (L i).Nodup)
    (disjoint : ∀ i j, i ≠ j → ∀ v ∈ L i, v ∉ L j)
    (inhabitedBlock : ∀ i, L i ≠ []) (size : ∀ i, 2*d ≤ (L i).length) :
    ∃ r : Fin k → Fin n, (∀ i, r i ∈ L i) ∧ ∀ i j, i ≠ j → ¬ G.adj (r i) (r j) := by
  by_cases pos : 0 < d
  · apply edgeNeighborhood_transversal G (d := 2*d) _ L distinct disjoint (by omega) inhabitedBlock size
    intro a b _
    obtain ⟨A,ha,ca⟩ := degree a
    obtain ⟨B,hb,cb⟩ := degree b
    exact ⟨A ++ B,by simp; omega,fun v h => List.mem_append.mpr (h.imp (ca v) (cb v))⟩
  · let s i := (L i).head (inhabitedBlock i)
    refine ⟨s,fun _ => List.head_mem _,?_⟩
    intro i j _ adj
    obtain ⟨S,lim,mem⟩ := degree (s i)
    have hh := mem _ adj
    have := List.length_pos_of_mem hh
    omega

end LinearArboricity.Solution
