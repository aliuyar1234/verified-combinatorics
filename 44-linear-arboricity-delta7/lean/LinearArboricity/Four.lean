import LinearArboricity.Regular
import LinearArboricity.Spokes

namespace LinearArboricity.Solution

private def total {n} (S : Fin 3 → Segments n) (v) :=
  (S 0).used v + (S 1).used v + (S 2).used v

private structure Invariant {n} (G : SimpleGraph n) (A : List (Fin n)) (S : Fin 3 → Segments n) : Prop where
  cover : ∀ u ∈ A, ∀ v ∈ A, G.adj u v → ∃ c, (S c).edge u v
  dormant : ∀ v, v ∉ A → total S v = 0
  count : ∀ v, ∃ L : List (Fin n), L.Nodup ∧ (∀ u ∈ L, u ∈ A ∧ G.adj v u) ∧ L.length = total S v

private theorem of_three {n} (S : Fin 3 → Segments n) (v) (h : total S v = 0) (c : Fin 3) :
    (S c).used v = 0 := by
  unfold total at h
  match c with | 0 | 1 | 2 => omega

private theorem smallBucket {α} (L : List α) (nd : L.Nodup)
    (h : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → b ≠ c → a ≠ c → False) : L.length ≤ 2 := by
  match L with
  | [] | [_] | [_,_] => simp
  | a :: b :: c :: R =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    exact False.elim (h a (by simp) b (by simp) c (by simp) nd.1.1 nd.2.1.1 nd.1.2.1)

private theorem grow {n} (G : SimpleGraph n) (reg : Regular G 4)
    (A : List (Fin n)) (S : Fin 3 → Segments n) (ok : Invariant G A S)
    (v : Fin n) (unseen : v ∉ A) : ∃ T, Invariant G (v :: A) T := by
  classical
  obtain ⟨N, nd, len, nb⟩ := reg v
  let w (i : Fin 4) := N[i.val]'(by omega)
  have listInj (i j) (e : w i = w j) : i = j := Fin.ext ((List.nodup_iff_eq_of_getElem_eq.mp nd) _ _ _ _ e)
  have spec u : G.adj v u ↔ ∃ i, w i = u := by
    rw [← nb, List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨⟨i,by omega⟩,e⟩
    · rintro ⟨i,e⟩
      exact ⟨i.val,by omega,e⟩
  have inc i : G.adj v (w i) := (spec _).mpr ⟨i,rfl⟩
  have budget i : total S (w i) ≤ 3 := by
    obtain ⟨L,ld,mem,length⟩ := ok.count (w i)
    obtain ⟨K,kd,kl,ks⟩ := reg (w i)
    have nd' : (v :: L).Nodup := List.nodup_cons.mpr ⟨fun h => unseen (mem _ h).1,ld⟩
    have le := nd'.length_le_of_subset (l₂ := K) (by
      intro x hx
      apply (ks _).mpr
      rcases List.mem_cons.mp hx with rfl | h
      · exact G.symm _ _ (inc _)
      · exact (mem _ h).2)
    simp at le
    omega
  obtain ⟨col, free, separate, maxTwo⟩ := selectSpokes S w listInj budget
  let ids (c : Fin 3) := (List.finRange 4).filter fun i => decide (col i = c ∧ w i ∈ A)
  let bucket (c) := (ids c).map w
  have inIds (i c) : i ∈ ids c ↔ col i = c ∧ w i ∈ A := by simp [ids]
  have inBucket (u c) : u ∈ bucket c ↔ ∃ i, w i = u ∧ col i = c ∧ u ∈ A := by
    simp only [bucket, List.mem_map, inIds]; grind
  have ndI (c) : (ids c).Nodup := (List.nodup_finRange 4).filter _
  have short (c) : (ids c).length ≤ 2 := by
    apply smallBucket _ (ndI c)
    intro a ha b hb d hd ab bd ad
    exact maxTwo _ _ _ ab bd ad (((inIds ..).mp ha).1.trans ((inIds ..).mp hb).1.symm)
      (((inIds ..).mp ha).1.trans ((inIds ..).mp hd).1.symm)
  have alone (c) := of_three S v (ok.dormant _ unseen) c
  have join (c) := (S c).attachStar (bucket c) v
    (by simpa [alone, bucket] using short c)
    (by
      intro u hu
      obtain ⟨i,rfl,rfl,mem⟩ := (inBucket ..).mp hu
      exact ⟨free i, fun e => unseen (by simpa only [(S _).alone v _ (alone _) e] using mem)⟩)
    (by
      apply List.pairwise_map.mpr
      apply (ndI c).imp_of_mem
      intro i j hi hj ne
      have eq₁ := ((inIds ..).mp hi).1
      have eq₂ := ((inIds ..).mp hj).1
      simpa only [eq₁] using separate _ _ ne (eq₁.trans eq₂.symm))
  let T c := (join c).choose
  have keep c := (join c).choose_spec.1
  have added c := (join c).choose_spec.2.1
  have usage c := (join c).choose_spec.2.2
  have bin c u (h : u ∈ bucket c) : u ∈ A ∧ G.adj v u := by
    obtain ⟨i,rfl,_,ha⟩ := (inBucket ..).mp h
    exact ⟨ha,inc i⟩
  have exclusive c d u (hc : u ∈ bucket c) (hd : u ∈ bucket d) : c = d := by
    obtain ⟨i,hi,ci,_⟩ := (inBucket ..).mp hc
    obtain ⟨j,hj,cj,_⟩ := (inBucket ..).mp hd
    exact ci.symm.trans ((listInj _ _ (hi.trans hj.symm)) ▸ cj)
  have enlarged u (mem : u ∈ A) (adj : G.adj v u) : ∃ c, (T c).edge v u := by
    obtain ⟨i, he⟩ := (spec _).mp adj
    exact ⟨col i, added _ _ ((inBucket ..).mpr ⟨i,he,rfl,mem⟩)⟩
  have tot (u) : total T u = total S u +
      (if u = v then (bucket 0).length + (bucket 1).length + (bucket 2).length
       else if ∃ c, u ∈ bucket c then 1 else 0) := by
    simp only [total, T, usage]
    by_cases uv : u = v
    · simp [uv]; omega
    · simp only [ite_eq_right uv]
      by_cases mem : ∃ c, u ∈ bucket c
      · obtain ⟨c,hc⟩ := mem
        rw [ite_eq_left (show ∃ d, u ∈ bucket d from ⟨c,hc⟩)]
        have only (d) : u ∈ bucket d ↔ d = c := ⟨fun hd => exclusive _ _ _ hd hc, fun he => he ▸ hc⟩
        simp only [only]
        have law : ∀ d : Fin 3, (if 0 = d then 1 else 0) + (if 1 = d then 1 else 0) +
            (if 2 = d then 1 else 0) = 1 := by decide
        have := law c
        omega
      · have none (c) : u ∉ bucket c := fun hc => mem ⟨c,hc⟩
        simp [none]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx y hy adj
    by_cases xv : x = v
    · subst x
      by_cases yv : y = v
      · exact False.elim (G.loopless _ (yv ▸ adj))
      · exact enlarged _ ((List.mem_cons.mp hy).resolve_left yv) adj
    · have xm := (List.mem_cons.mp hx).resolve_left xv
      by_cases yv : y = v
      · subst y
        obtain ⟨c,hc⟩ := enlarged _ xm (G.symm _ _ adj)
        exact ⟨c,hc.1.symm,hc.2.symm⟩
      · obtain ⟨c,hc⟩ := ok.cover _ xm _ ((List.mem_cons.mp hy).resolve_left yv) adj
        exact ⟨c,keep _ _ _ hc⟩
  · intro u hu
    simp only [List.mem_cons, not_or] at hu
    have no : ¬ ∃ c, u ∈ bucket c := by rintro ⟨c,h⟩; exact hu.2 (bin _ _ h).1
    simp [tot, hu.1, ok.dormant _ hu.2, no]
  · intro u
    by_cases uv : u = v
    · subst u
      let all := bucket 0 ++ (bucket 1 ++ bucket 2)
      have ndB c : (bucket c).Nodup := (ndI _).map w (fun _ _ he eq => he (listInj _ _ eq))
      have ndAll : all.Nodup := by
        have sep (i j : Fin 3) (ij : i ≠ j) : ∀ x ∈ bucket i, ∀ y ∈ bucket j, x ≠ y := by
          intro x hx y hy e; exact ij (exclusive _ _ _ (e ▸ hx) hy)
        apply List.pairwise_append.mpr
        refine ⟨ndB 0, List.pairwise_append.mpr ⟨ndB 1, ndB 2, sep _ _ (by decide)⟩, ?_⟩
        intro x hx y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact sep 0 1 (by decide) _ hx _ hy
        · exact sep 0 2 (by decide) _ hx _ hy
      refine ⟨all, ndAll, ?_, by simp [all, tot, ok.dormant _ unseen,Nat.add_assoc]⟩
      intro x hx
      simp only [all,List.mem_append] at hx
      rcases hx with h | h | h <;> exact ⟨List.mem_cons_of_mem _ (bin _ _ h).1,(bin _ _ h).2⟩
    · obtain ⟨L,ld,hm,hl⟩ := ok.count u
      by_cases mem : ∃ c, u ∈ bucket c
      · obtain ⟨c,hc⟩ := mem
        refine ⟨v :: L, List.nodup_cons.mpr ⟨fun h => unseen (hm _ h).1,ld⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact ⟨by simp,G.symm _ _ (bin _ _ hc).2⟩
          · exact ⟨List.mem_cons_of_mem _ (hm _ h).1, (hm _ h).2⟩
        · simp [tot, uv, hl, show ∃ d, u ∈ bucket d from ⟨c,hc⟩]
      · exact ⟨L,ld,fun x h => ⟨List.mem_cons_of_mem _ (hm _ h).1,(hm _ h).2⟩,by simp [tot, uv, hl, mem]⟩

/-- Three linear forests suffice at maximum degree four. -/
theorem lac_delta4 : Target_LAC_Delta4 := by
  apply (regularReduction 4 3).mpr
  intro n G reg
  classical
  have build (A : List (Fin n)) : ∃ S, Invariant G A S := by
    induction A with
    | nil =>
      exact ⟨fun _ => Segments.singletons n, by
        constructor
        · simp
        · simp [total, Segments.used, Segments.singletons]
        · intro v; exact ⟨[],by simp,by simp,by simp [total, Segments.used, Segments.singletons]⟩⟩
    | cons v A ih =>
      obtain ⟨S,hs⟩ := ih
      by_cases h : v ∈ A
      · have eq (u) : u ∈ v :: A ↔ u ∈ A := by simp; grind
        exact ⟨S, fun u hu w hw => hs.cover u ((eq _).mp hu) w ((eq _).mp hw),
          fun u hu => hs.dormant u (fun e => hu ((eq _).mpr e)), by
            intro u; obtain ⟨L,ld,hm,hl⟩ := hs.count u
            exact ⟨L,ld,fun x hx => ⟨(eq _).mpr (hm _ hx).1,(hm _ hx).2⟩,hl⟩⟩
      · exact grow _ reg _ _ hs _ h
  obtain ⟨S,hs⟩ := build (List.finRange n)
  have cov u v (h : G.adj u v) := hs.cover u (by simp) v (by simp) h
  let color (u v : Fin n) : Fin 3 :=
    if (S 0).edge u v then 0 else if (S 1).edge u v then 1 else 2
  have sym (c u v) : (S c).edge u v ↔ (S c).edge v u := by
    unfold Segments.edge; grind
  let F (c : Fin 3) : SimpleGraph n := {
    adj := fun u v => G.adj u v ∧ color u v = c
    symm := fun u v h => ⟨G.symm _ _ h.1, by simpa only [color, ← sym 0 u v, ← sym 1 u v] using h.2⟩
    loopless := fun v h => G.loopless v h.1 }
  have edge c u v (hf : (F c).adj u v) : (S c).edge u v := by
    have he := hf.2
    obtain ⟨j,hj⟩ := cov _ _ hf.1
    change (if (S 0).edge u v then (0 : Fin 3) else if (S 1).edge u v then 1 else 2) = c at he
    match j with | 0 | 1 | 2 => grind
  refine ⟨F, ?_, fun _ _ _ h => h.1, fun _ _ _ _ a b => a.2.symm.trans b.2,
    fun u v h => ⟨_,h,rfl⟩⟩
  intro c
  apply pathLabel_forest _ (S c).pos (fun u v h => (edge c u v h).2)
  exact fun v a b ha hb eq => (S c).inj _ _ ((edge c _ _ ha).1.symm.trans (edge c _ _ hb).1) eq

end LinearArboricity.Solution
