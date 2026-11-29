import RyserNonIntersecting.Residual

namespace RyserNonIntersecting.White
open PartiteHypergraph

private theorem pigeon {f : Fin n → Fin k} (inj : ∀ x y, f x = f y → x = y) : n ≤ k := by
  have nd : ((List.finRange n).map f).Nodup := (List.nodup_finRange n).map (f := f) (fun ⦃a b⦄ ne eq => ne (inj a b eq))
  have sub : (List.finRange n).map f ⊆ List.finRange k := fun _ _ => List.mem_finRange _
  simpa using nd.length_le_of_subset sub

private theorem avoidThree (A B C : Fin 4 → Prop)
    (ha : ∀ i j, A i → A j → i = j) (hb : ∀ i j, B i → B j → i = j)
    (hc : ∀ i j, C i → C j → i = j) : ∃ i, ¬A i ∧ ¬B i ∧ ¬C i := by
  classical
  apply Classical.byContradiction
  intro h
  let f (i : Fin 4) : Fin 3 := if A i then 0 else if B i then 1 else 2
  have inj (i j) (eq : f i = f j) : i = j := by
    by_cases ai : A i <;> by_cases aj : A j <;> by_cases bi : B i <;> by_cases bj : B j <;>
      simp_all [f] <;> grind
  have := pigeon inj
  omega

private theorem meet4 {H : PartiteHypergraph 4 m} {a b : Fin m} (h : H.EdgesIntersect a b) :
    H.edge a 0 = H.edge b 0 ∨ H.edge a 1 = H.edge b 1 ∨
      H.edge a 2 = H.edge b 2 ∨ H.edge a 3 = H.edge b 3 := by
  obtain ⟨i,hi⟩ := h
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  grind

private theorem star {α : Type} (x y : α → Nat) (h : ∀ a b, x a = x b ∨ y a = y b) :
    (∀ a b, x a = x b) ∨ (∀ a b, y a = y b) := by
  classical
  by_cases u : ∀ a b, x a = x b
  · exact Or.inl u
  · simp only [Classical.not_forall] at u
    obtain ⟨i,j,ne⟩ := u
    have fixed (k) : y k = y i := by
      have := h k i
      have := h k j
      have := h i j
      grind
    exact .inr (fun a b => (fixed a).trans (fixed b).symm)

private theorem starCover {H : PartiteHypergraph 4 m} (hi : H.IsIntersecting)
    (f : Fin 4 → Fin m) (base : H.ProjectedMatching 0 1 f)
    (p q : Fin 4) (parts : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = p ∨ i = q)
    (common : ∀ i, H.edge (f i) p = H.edge (f 0) p) : H.HasTransversalAtMost 2 := by
  let c := H.edge (f 0) p
  let Miss := {a : Fin m // H.edge a p ≠ c}
  have labels (a b : Miss) : H.edge a.val p = H.edge b.val p ∨ H.edge a.val q = H.edge b.val q := by
    apply Classical.byContradiction
    intro no
    obtain ⟨k,hk⟩ := hi a.val b.val
    have small (i j : Fin 4) (perm : ∀ t : Fin 4, t = i ∨ t = j ∨ t = p ∨ t = q)
        (same : H.edge a.val i = H.edge b.val i)
        (injI : ∀ x y, H.edge (f x) i = H.edge (f y) i → x = y)
        (injJ : ∀ x y, H.edge (f x) j = H.edge (f y) j → x = y) : False := by
      obtain ⟨s,si,sj,sk⟩ := avoidThree
        (fun t => H.edge (f t) i = H.edge a.val i)
        (fun t => H.edge (f t) j = H.edge a.val j)
        (fun t => H.edge (f t) j = H.edge b.val j)
        (fun _ _ ex ey => injI _ _ (ex.trans ey.symm))
        (fun _ _ ex ey => injJ _ _ (ex.trans ey.symm))
        (fun _ _ ex ey => injJ _ _ (ex.trans ey.symm))
      have missA := a.property
      have missB := b.property
      obtain ⟨u,hu⟩ := hi (f s) a.val
      obtain ⟨v,hv⟩ := hi (f s) b.val
      have pc : H.edge (f s) p = c := common s
      rcases perm u with rfl|rfl|rfl|rfl <;> rcases perm v with rfl|rfl|rfl|rfl <;> grind
    rcases parts k with rfl|rfl|rfl|rfl
    · exact small 0 1 parts hk base.1 base.2
    · exact small 1 0 (fun i => by have := parts i; grind) hk base.2 base.1
    · exact no (.inl hk)
    · exact no (.inr hk)
  classical
  by_cases ex : Nonempty Miss
  · obtain ⟨a⟩ := ex
    have finish (j : Fin 4) (h : ∀ b : Miss, H.edge b.val j = H.edge a.val j) :
        H.HasTransversalAtMost 2 := by
      refine ⟨[(p,c),(j,H.edge a.val j)],by simp,fun b => ?_⟩
      by_cases hit : H.edge b p = c
      · exact ⟨(p,c),by simp,hit⟩
      · exact ⟨(j,H.edge a.val j),by simp,h ⟨b,hit⟩⟩
    rcases star _ _ labels with h|h
    · exact finish p (fun b => h b a)
    · exact finish q (fun b => h b a)
  · exact ⟨[(p,c)],by simp,fun b => ⟨(p,c),by simp,Classical.byContradiction fun h => ex ⟨⟨b,h⟩⟩⟩⟩

theorem projectionLemma {H : PartiteHypergraph 4 m} (hi : H.IsIntersecting)
    (f : Fin 4 → Fin m) (base : H.ProjectedMatching 0 1 f) : H.HasTransversalAtMost 2 := by
  have labels (a b) : H.edge (f a) 2 = H.edge (f b) 2 ∨ H.edge (f a) 3 = H.edge (f b) 3 := by
    rcases meet4 (hi (f a) (f b)) with eq|eq|eq|eq
    · rw [base.1 _ _ eq]; simp
    · rw [base.2 _ _ eq]; simp
    · exact .inl eq
    · exact .inr eq
  rcases star _ _ labels with h|h
  · exact starCover hi f base 2 3 (by decide) (fun i => h i 0)
  · exact starCover hi f base 3 2 (by decide) (fun i => h i 0)

private theorem dropOne (P : Fin (n+1) → Prop) (unique : ∀ i j, P i → P j → i = j) :
    ∃ g : Fin n → Fin (n+1), (∀ i j, g i = g j → i = j) ∧ ∀ i, ¬ P (g i) := by
  classical
  by_cases has : ∃ i, P i
  · obtain ⟨k,hk⟩ := has
    let g (i : Fin n) : Fin (n+1) := ⟨if i.val < k.val then i.val else i.val+1,by split <;> omega⟩
    have val (i) : (g i).val = (if i.val < k.val then i.val else i.val+1) := rfl
    refine ⟨g,fun i j eq => Fin.ext (by have := congrArg Fin.val eq; simp only [val] at this; split at this <;> split at this <;> omega),?_⟩
    intro i h
    have e := congrArg Fin.val (unique _ _ h hk)
    simp only [val] at e
    split at e <;> omega
  · exact ⟨Fin.castSucc,fun i j h => Fin.ext (congrArg (fun t : Fin (n+1) => t.val) h),fun i h => has ⟨_,h⟩⟩

private def labelPart (i : Fin 2) : Fin 4 := if i = 0 then 2 else 3
private def labelsOf (H : PartiteHypergraph 4 m) (f : Fin n → Fin m) : PartiteHypergraph 2 n :=
  ⟨fun i j => H.edge (f i) (labelPart j)⟩

/-- If at most one label hits the label of e, only three rows need to
be discarded to obtain a projected matching disjoint from e. -/
private theorem shrink {H : PartiteHypergraph 4 m} (f : Fin (n+3) → Fin m)
    (base : H.ProjectedMatching 0 1 f) (e : Fin m)
    (h : ¬ ∃ i j, i ≠ j ∧
      (H.edge (f i) 2 = H.edge e 2 ∨ H.edge (f i) 3 = H.edge e 3) ∧
      (H.edge (f j) 2 = H.edge e 2 ∨ H.edge (f j) 3 = H.edge e 3)) :
    ∃ pos : Fin n → Fin (H.disjointRows e).length, (H.residual e).ProjectedMatching 0 1 pos := by
  obtain ⟨g,ig,ng⟩ := dropOne (fun i => H.edge (f i) 0 = H.edge e 0)
    (fun _ _ a b => base.1 _ _ (a.trans b.symm))
  obtain ⟨u,iu,nu⟩ := dropOne (fun i => H.edge (f (g i)) 1 = H.edge e 1)
    (fun _ _ a b => ig _ _ (base.2 _ _ (a.trans b.symm)))
  obtain ⟨v,iv,nv⟩ := dropOne (fun i => H.edge (f (g (u i))) 2 = H.edge e 2 ∨
    H.edge (f (g (u i))) 3 = H.edge e 3) (fun i j hi hj => iu _ _ (ig _ _
      (Classical.byContradiction fun ne => h ⟨_,_,ne,hi,hj⟩)))
  let b (i : Fin n) := f (g (u (v i)))
  have miss (i) : b i ∈ H.disjointRows e := by
    apply mem_disjointRows.mpr
    intro meet
    exact (meet4 meet).elim (ng _) (fun z => z.elim (nu _) (nv i))
  have idx (i) := List.mem_iff_getElem.mp (miss i)
  let pos (i : Fin n) : Fin (H.disjointRows e).length :=
    ⟨Classical.choose (idx i),(Classical.choose_spec (idx i)).1⟩
  have val (i j) : (H.residual e).edge (pos i) j = H.edge (b i) j := by
    change H.edge _ _ = _
    rw [(Classical.choose_spec (idx i)).2]
  have proj : (H.residual e).ProjectedMatching 0 1 pos := by
    constructor <;> intro i j eq <;> rw [val,val] at eq
    · exact iv _ _ (iu _ _ (ig _ _ (base.1 _ _ eq)))
    · exact iv _ _ (iu _ _ (ig _ _ (base.2 _ _ eq)))
  exact ⟨pos,proj⟩

/-- Count label incidences against a projected matching on the opposite two parts. -/
theorem descend {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost k)
    (no : ¬H.HasTransversalAtMost t) (f : Fin (n+3) → Fin m)
    (base : H.ProjectedMatching 0 1 f) (cost : k+d ≤ t) (count : n+3 < 2*(d+1)) :
    ∃ e, ∃ pos : Fin n → Fin (H.disjointRows e).length, (H.residual e).ProjectedMatching 0 1 pos := by
  classical
  apply Classical.byContradiction
  intro impossible
  let L := labelsOf H f
  have covered : L.HasTransversalAtMost k := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨z,iz⟩ := projectedMatching_of_noCover bad 0 1
    have l (a b) (eq : H.edge (f (z a)) 2 = H.edge (f (z b)) 2) : a = b := iz.1 _ _ eq
    have r (a b) (eq : H.edge (f (z a)) 3 = H.edge (f (z b)) 3) : a = b := iz.2 _ _ eq
    have inj (a b) (eq : z a = z b) : a = b := l _ _ (by rw [eq])
    apply hm
    refine ⟨fun i => f (z i), fun i j ne meet => ?_⟩
    rcases meet4 meet with eq|eq|eq|eq
    · exact ne (inj _ _ (base.1 _ _ eq))
    · exact ne (inj _ _ (base.2 _ _ eq))
    · exact ne (l _ _ eq)
    · exact ne (r _ _ eq)
  obtain ⟨T,size,hit⟩ := covered
  let lift (p : Fin 2 × Nat) := (labelPart p.1,p.2)
  let avoids (e : Fin m) := ∀ p ∈ T, H.edge e (labelPart p.1) ≠ p.2
  let rows := (List.finRange m).filter (fun a => decide (avoids a))
  have mem (a : Fin m) : a ∈ rows ↔ avoids a := by simp [rows,List.mem_finRange a]
  let G := labelsOf H (fun i : Fin rows.length => rows[i.val])
  have bad : ¬G.HasTransversalAtMost d := by
    rintro ⟨U,su,hu⟩
    apply no
    refine ⟨(T++U).map lift, by simp; omega, fun a => ?_⟩
    by_cases ha : avoids a
    · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((mem a).2 ha)
      obtain ⟨p,hp,he⟩ := hu ⟨j,hj⟩
      exact ⟨lift p,List.mem_map_of_mem (List.mem_append_right _ hp),by simpa [G,labelsOf,lift,eq] using he⟩
    · apply Classical.byContradiction
      intro missed
      exact ha (fun p hp eq => missed ⟨lift p,List.mem_map_of_mem (List.mem_append_left _ hp),eq⟩)
  obtain ⟨g,proj⟩ := projectedMatching_of_noCover bad 0 1
  let row (i : Fin (d+1)) := rows[(g i).val]
  let meets (j : Fin (n+3)) (i : Fin (d+1)) := H.edge (f j) 2 = H.edge (row i) 2 ∨
    H.edge (f j) 3 = H.edge (row i) 3
  have unique (j i k) (a : meets j i) (b : meets j k) : i = k := by
    obtain ⟨p,hp,he⟩ := hit j
    have avoid (t) := (mem (row t)).1 (List.getElem_mem ..) p hp
    have eq : H.edge (f j) (labelPart p.1) = p.2 := he
    have ab (x y) (h : H.edge (row x) 2 = H.edge (row y) 2) := proj.1 x y h
    have cd (x y) (h : H.edge (row x) 3 = H.edge (row y) 3) := proj.2 x y h
    by_cases z : p.1 = 0 <;> simp [labelPart,z] at eq avoid <;> unfold meets at a b <;>
      have := avoid i <;> have := avoid k <;> grind
  have two (i) : ∃ a b, a ≠ b ∧ meets a i ∧ meets b i := by
    apply Classical.byContradiction
    intro single
    exact impossible ⟨row i,shrink f base (row i) single⟩
  let left (i) := Classical.choose (two i)
  let right (i) := Classical.choose (Classical.choose_spec (two i))
  have spec (i) : left i ≠ right i ∧ meets (left i) i ∧ meets (right i) i :=
    Classical.choose_spec (Classical.choose_spec (two i))
  let pack (x : Fin (2*(d+1))) : Fin (n+3) :=
    if h : x.val < d+1 then left ⟨x.val,by omega⟩ else right ⟨x.val-(d+1),by omega⟩
  have inj (x y) (eq : pack x = pack y) : x = y := by
    dsimp only [pack] at eq
    split at eq <;> split at eq
    all_goals rename_i hx hy
    · have := unique _ _ _ (spec _).2.1 (eq ▸ (spec _).2.1)
      exact Fin.ext (congrArg (fun t : Fin (d+1) => t.val) this.symm)
    · have h := unique _ _ _ (spec _).2.1 (eq ▸ (spec _).2.2)
      exact False.elim ((spec _).1 (h ▸ eq))
    · have h := unique _ _ _ (spec _).2.2 (eq ▸ (spec _).2.1)
      exact False.elim ((spec _).1 (h ▸ eq.symm))
    · have := unique _ _ _ (spec _).2.2 (eq ▸ (spec _).2.2)
      have hv := congrArg Fin.val this
      simp only at hv
      omega
  have := pigeon inj
  omega

theorem four_two : Target_Ryser_r4_nu2 := by
  intro m H hm
  apply Classical.byContradiction
  intro no
  obtain ⟨f,base⟩ := projectedMatching_of_noCover no 0 1
  obtain ⟨e,pos,proj⟩ := descend (n := 4) (d := 3) hm no f base (by decide) (by decide)
  exact no (lift_residual_cover (projectionLemma (intersecting_of_one (residual_matching hm e)) pos proj))

/-- A ten-cover extremizer would contain nested seven- and four-row projections. -/
theorem obstruction_four_three {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 3)
    (no : ¬H.HasTransversalAtMost 9) :
    ∃ e, ∃ f : Fin 7 → Fin (H.disjointRows e).length, (H.residual e).ProjectedMatching 0 1 f ∧
      ∃ b, let D := (H.residual e).residual b
           (∃ g : Fin 4 → Fin ((H.residual e).disjointRows b).length, D.ProjectedMatching 0 1 g) ∧
           D.HasTransversalAtMost 2 ∧ ¬D.HasTransversalAtMost 1 := by
  obtain ⟨f,base⟩ := projectedMatching_of_noCover no 0 1
  obtain ⟨e,g,proj⟩ := descend (n := 7) (d := 5) hm no f base (by decide) (by decide)
  have no5 (h : (H.residual e).HasTransversalAtMost 5) : False := no (lift_residual_cover h)
  have hm2 := residual_matching hm e
  obtain ⟨b,h,proj'⟩ := descend (n := 4) (d := 3) hm2 no5 g proj (by decide) (by decide)
  exact ⟨e,g,proj,b,⟨h,proj'⟩,projectionLemma (intersecting_of_one (residual_matching hm2 b)) h proj',
    fun short => no5 (lift_residual_cover short)⟩

end RyserNonIntersecting.White
