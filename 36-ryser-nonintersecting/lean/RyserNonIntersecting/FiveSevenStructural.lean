import RyserNonIntersecting.FiveSevenCheck

namespace RyserNonIntersecting.FiveSevenStructural

open PartiteHypergraph FiveSeven

private abbrev seed : Board := [256,273,4130,4147,65604]

private structure Frame where
  p : Fin 5
  q : Fin 5
  s : Fin 5
  all : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = p ∨ j = q ∨ j = s

private def Frame.rotate (F : Frame) : Frame :=
  ⟨F.q,F.s,F.p,fun j => by have := F.all j; grind⟩

private structure Situation where
  m : Nat
  H : PartiteHypergraph 5 m
  f : Fin 7 → Fin m
  hf : H.ProjectedMatching 0 1 f
  hi : H.IsIntersecting
  no : ¬H.HasTransversalAtMost 3
  close : Model seed true → False

private abbrev X (U : Situation) (F : Frame) (i : Fin 7) := U.H.edge (U.f i) F.p
private abbrev Y (U : Situation) (F : Frame) (i : Fin 7) := U.H.edge (U.f i) F.q
private abbrev Z (U : Situation) (F : Frame) (i : Fin 7) := U.H.edge (U.f i) F.s

private def cell (U : Situation) (F : Frame) (x y z : Nat) (i : Fin 7) :=
  X U F i = x ∧ Y U F i = y ∧ Z U F i = z

private abbrev group (P : Fin 7 → Prop) [DecidablePred P] := (List.finRange 7).filter fun i => decide (P i)

private theorem meet (U : Situation) (F : Frame) (i j) :
    X U F i = X U F j ∨ Y U F i = Y U F j ∨ Z U F i = Z U F j := by
  obtain ⟨p,h⟩ := U.hi (U.f i) (U.f j)
  rcases F.all p with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (congrArg (X U F) (U.hf.1 _ _ h))
  · exact Or.inl (congrArg (X U F) (U.hf.2 _ _ h))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

private def head (U : Situation) (e : Fin U.m) (i : Fin 7) :=
  U.H.edge (U.f i) 0 = U.H.edge e 0 ∨ U.H.edge (U.f i) 1 = U.H.edge e 1

private theorem hit (U : Situation) (F : Frame) (e : Fin U.m) (i) :
    head U e i ∨ X U F i = U.H.edge e F.p ∨ Y U F i = U.H.edge e F.q ∨ Z U F i = U.H.edge e F.s := by
  obtain ⟨p,h⟩ := U.hi (U.f i) e
  have := F.all p
  unfold head
  grind

private theorem headFew (U : Situation) (e : Fin U.m) :
    ∃ u v : Fin 7, ∀ i, head U e i → i = u ∨ i = v := by
  classical
  have pick (p : Fin 5) (inj : ∀ i j, U.H.edge (U.f i) p = U.H.edge (U.f j) p → i = j) :
      ∃ u : Fin 7, ∀ i, U.H.edge (U.f i) p = U.H.edge e p → i = u := by
    by_cases ex : ∃ u, U.H.edge (U.f u) p = U.H.edge e p
    · obtain ⟨u,hu⟩ := ex
      exact ⟨u,fun i h => inj i u (h.trans hu.symm)⟩
    · exact ⟨0,fun i h => False.elim (ex ⟨i,h⟩)⟩
  obtain ⟨u,hu⟩ := pick 0 U.hf.1
  obtain ⟨v,hv⟩ := pick 1 U.hf.2
  exact ⟨u,v,fun i h => h.imp (hu i) (hv i)⟩

private theorem avoid (U : Situation) (F : Frame) (x y z : Nat) :
    ∃ e, U.H.edge e F.p ≠ x ∧ U.H.edge e F.q ≠ y ∧ U.H.edge e F.s ≠ z := by
  obtain ⟨e,h⟩ := avoidingEdge U.no [(F.p,x),(F.q,y),(F.s,z)] (by simp)
  exact ⟨e,h (F.p,x) (by simp),h (F.q,y) (by simp),h (F.s,z) (by simp)⟩

private theorem cellFew (U : Situation) (F : Frame) (x y z : Nat) :
    ∃ u v : Fin 7, ∀ i, cell U F x y z i → i = u ∨ i = v := by
  obtain ⟨e,ex,ey,ez⟩ := avoid U F x y z
  obtain ⟨u,v,h⟩ := headFew U e
  refine ⟨u,v,fun i hcell => h i ?_⟩
  have := hit U F e i
  obtain ⟨_,_,_⟩ := hcell
  grind

private theorem seedCases {a : Nat} (h : a ∈ seed) :
    a = 256 ∨ a = 273 ∨ a = 4130 ∨ a = 4147 ∨ a = 65604 := by simpa using h

/-- Embed two copies of each of two tail triples and one copy of the third.
The projected coordinates distinguish all five rows. -/
private theorem realize (U : Situation) (F : Frame) (x y z u v w : Nat)
    (ux : u ≠ x) (vy : v ≠ y) (wz : w ≠ z)
    (a b c d e : Fin 7) (ab : a ≠ b) (cd : c ≠ d)
    (aa : cell U F u y z a) (bb : cell U F u y z b)
    (cc : cell U F x v z c) (dd : cell U F x v z d) (ee : cell U F x y w e) : False := by
  let row (k : Nat) : Fin 7 :=
    if k = 256 then a else if k = 273 then b else if k = 4130 then c else if k = 4147 then d else e
  let part (p : Fin 5) : Fin 5 := [0,1,F.p,F.q,F.s][p.val]
  have xs (k) (h : k ∈ seed) : X U F (row k) = if val k 2 = 0 then x else u := by
    rcases seedCases h with rfl|rfl|rfl|rfl|rfl <;> first | exact aa.1 | exact bb.1 | exact cc.1 | exact dd.1 | exact ee.1
  have ys (k) (h : k ∈ seed) : Y U F (row k) = if val k 3 = 0 then y else v := by
    rcases seedCases h with rfl|rfl|rfl|rfl|rfl <;> first | exact aa.2.1 | exact bb.2.1 | exact cc.2.1 | exact dd.2.1 | exact ee.2.1
  have zs (k) (h : k ∈ seed) : Z U F (row k) = if val k 4 = 0 then z else w := by
    rcases seedCases h with rfl|rfl|rfl|rfl|rfl <;> first | exact aa.2.2 | exact bb.2.2 | exact cc.2.2 | exact dd.2.2 | exact ee.2.2
  have eqrow (k l) (hk : k ∈ seed) (hl : l ∈ seed) : row k = row l ↔ k = l := by
    rcases seedCases hk with rfl|rfl|rfl|rfl|rfl <;> rcases seedCases hl with rfl|rfl|rfl|rfl|rfl <;>
      simp [row] <;> grind [cell]
  have spec : ∀ k ∈ seed, ∀ l ∈ seed,
      (val k 0 = val l 0 ↔ k = l) ∧ (val k 1 = val l 1 ↔ k = l) ∧
      ∀ p ∈ ([2,3,4] : List (Fin 5)), val k p ≤ 1 := by decide +kernel
  apply U.close
  refine { m := U.m, H := U.H, hi := U.hi, no := U.no, f := U.f, hf := U.hf,
           part := part, zero := rfl, one := rfl, onto := ?_, row := fun k _ => U.f (row k),
           old := fun k _ _ => ⟨row k,rfl⟩, pattern := ?_ }
  · intro j
    rcases F.all j with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩
  · intro k hk l hl p
    have hh := spec k hk l hl
    have inv := spec l hl k hk
    have rr := eqrow k l hk hl
    have cs : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases cs with rfl|rfl|rfl|rfl|rfl
    · exact (Iff.intro (U.hf.1 _ _) (congrArg (fun i => U.H.edge (U.f i) 0))).trans (rr.trans hh.1.symm)
    · exact (Iff.intro (U.hf.2 _ _) (congrArg (fun i => U.H.edge (U.f i) 1))).trans (rr.trans hh.2.1.symm)
    · change X U F (row k) = X U F (row l) ↔ _
      rw [xs k hk,xs l hl]
      have := hh.2.2 2 (by simp)
      have := inv.2.2 2 (by simp)
      grind
    · change Y U F (row k) = Y U F (row l) ↔ _
      rw [ys k hk,ys l hl]
      have := hh.2.2 3 (by simp)
      have := inv.2.2 3 (by simp)
      grind
    · change Z U F (row k) = Z U F (row l) ↔ _
      rw [zs k hk,zs l hl]
      have := hh.2.2 4 (by simp)
      have := inv.2.2 4 (by simp)
      grind

/-- Avoid the common tail vertex. The remaining rows contain a three-row
matching on the other two tail parts, since two vertices cannot cover them.
Each original projected row must hit the heads of at least one of these three. -/
private theorem star (U : Situation) (F : Frame) (x : Nat) (hx : ∀ i, X U F i = x) : False := by
  classical
  let L := (List.finRange U.m).filter fun e => U.H.edge e F.p != x
  have mem (e) : e ∈ L ↔ U.H.edge e F.p ≠ x := by simp [L,List.mem_finRange]
  let G := U.H.subgraph L
  have no : ¬G.HasTransversalAtMost 2 := by
    rintro ⟨Q,small,cov⟩
    apply U.no
    refine ⟨(F.p,x)::Q,by simp; omega,fun e => ?_⟩
    by_cases yes : U.H.edge e F.p = x
    · exact ⟨_,List.mem_cons_self,yes⟩
    · obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp ((mem _).2 yes)
      obtain ⟨v,hv,eq⟩ := cov ⟨j,hj⟩
      exact ⟨v,List.mem_cons_of_mem _ hv,by simpa [G,subgraph,h] using eq⟩
  obtain ⟨g,hg⟩ := projectedMatching_of_noCover no F.q F.s
  let e (j : Fin 3) := L[(g j).val]
  have outside (j) : U.H.edge (e j) F.p ≠ x := (mem _).1 (List.getElem_mem ..)
  have someHead (i) : head U (e 0) i ∨ head U (e 1) i ∨ head U (e 2) i := by
    have step (j) : head U (e j) i ∨ Y U F i = G.edge (g j) F.q ∨ Z U F i = G.edge (g j) F.s := by
      rcases hit U F (e j) i with h|h|h|h
      · exact .inl h
      · exact False.elim (outside j (h.symm.trans (hx i)))
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have a := step 0
    have b := step 1
    have c := step 2
    have hq := hg.1
    have hs := hg.2
    grind
  obtain ⟨a,b,ab⟩ := headFew U (e 0)
  obtain ⟨c,d,cd⟩ := headFew U (e 1)
  obtain ⟨e',f,ef⟩ := headFew U (e 2)
  have sub : List.finRange 7 ⊆ [a,b,c,d,e',f] := by
    intro i _
    have := someHead i
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind
  have := (List.nodup_finRange 7).length_le_of_subset sub
  simp_all

private theorem pick (U : Situation) (F : Frame) (x y z u v w : Nat)
    (ux : u ≠ x) (vy : v ≠ y) (wz : w ≠ z)
    (A B C : List (Fin 7)) (ad : A.Nodup) (bd : B.Nodup)
    (ha : ∀ i ∈ A, cell U F u y z i) (hb : ∀ i ∈ B, cell U F x v z i)
    (hc : ∀ i ∈ C, cell U F x y w i) (la : 2 ≤ A.length) (lb : 2 ≤ B.length)
    (lc : 1 ≤ C.length) : False := by
  apply realize U F x y z u v w ux vy wz A[0] A[1] B[0] B[1] C[0]
  · exact (List.pairwise_iff_getElem.mp ad) 0 1 (by omega) (by omega) (by decide)
  · exact (List.pairwise_iff_getElem.mp bd) 0 1 (by omega) (by omega) (by decide)
  all_goals first | apply ha; exact List.getElem_mem .. | apply hb; exact List.getElem_mem .. | apply hc; exact List.getElem_mem ..

/-- If all but two projected rows lie at the three neighbors of a center,
two different neighbors must each occur twice. -/
private theorem triad (U : Situation) (F : Frame) (x y z u v w : Nat)
    (ux : u ≠ x) (vy : v ≠ y) (wz : w ≠ z) (i₁ i₂ : Fin 7)
    (cover : ∀ i, i = i₁ ∨ i = i₂ ∨ cell U F u y z i ∨ cell U F x v z i ∨ cell U F x y w i) : False := by
  classical
  let A := group (cell U F u y z)
  let B := group (cell U F x v z)
  let C := group (cell U F x y w)
  have spec (a b c i) : i ∈ group (cell U F a b c) ↔ cell U F a b c i := by simp [group,List.mem_finRange]
  have two (a b c) : (group (cell U F a b c)).length ≤ 2 := by
    obtain ⟨j,k,h⟩ := cellFew U F a b c
    have sub : group (cell U F a b c) ⊆ [j,k] := fun i hi => by simpa using h i ((spec ..).1 hi)
    exact List.Nodup.length_le_of_subset ((List.nodup_finRange 7).filter _) sub
  have sub : List.finRange 7 ⊆ [i₁,i₂] ++ A ++ B ++ C := by
    intro i _
    rcases cover i with rfl|rfl|h|h|h
    · simp
    · simp
    · simp [A,(spec ..).2 h]
    · simp [B,(spec ..).2 h]
    · simp [C,(spec ..).2 h]
  have count := (List.nodup_finRange 7).length_le_of_subset sub
  simp only [List.length_finRange,List.length_append,List.length_cons,List.length_nil] at count
  have ha : A.length ≤ 2 := two ..
  have hb : B.length ≤ 2 := two ..
  have hc : C.length ≤ 2 := two ..
  have pos : 1 ≤ A.length ∧ 1 ≤ B.length ∧ 1 ≤ C.length := by omega
  have doubled : (2 ≤ A.length ∧ 2 ≤ B.length) ∨ (2 ≤ B.length ∧ 2 ≤ C.length) ∨
      (2 ≤ C.length ∧ 2 ≤ A.length) := by omega
  have pa (i) : i ∈ A → cell U F u y z i := (spec ..).1
  have pb (i) : i ∈ B → cell U F x v z i := (spec ..).1
  have pc (i) : i ∈ C → cell U F x y w i := (spec ..).1
  rcases doubled with h|h|h
  · exact pick U F x y z u v w ux vy wz A B C ((List.nodup_finRange 7).filter _) ((List.nodup_finRange 7).filter _) pa pb pc h.1 h.2 pos.2.2
  · exact pick U F.rotate y z x v w u vy wz ux B C A ((List.nodup_finRange 7).filter _) ((List.nodup_finRange 7).filter _)
      (fun i hi => ⟨(pb i hi).2.1,(pb i hi).2.2,(pb i hi).1⟩)
      (fun i hi => ⟨(pc i hi).2.1,(pc i hi).2.2,(pc i hi).1⟩)
      (fun i hi => ⟨(pa i hi).2.1,(pa i hi).2.2,(pa i hi).1⟩) h.1 h.2 pos.1
  · exact pick U F.rotate.rotate z x y w u v wz ux vy C A B ((List.nodup_finRange 7).filter _) ((List.nodup_finRange 7).filter _)
      (fun i hi => ⟨(pc i hi).2.2,(pc i hi).1,(pc i hi).2.1⟩)
      (fun i hi => ⟨(pa i hi).2.2,(pa i hi).1,(pa i hi).2.1⟩)
      (fun i hi => ⟨(pb i hi).2.2,(pb i hi).1,(pb i hi).2.1⟩) h.1 h.2 pos.2.1

/-- A row avoiding the center can hit at most two projected heads. Every
other projected row agrees with it in its sole coordinate outside the center. -/
private theorem center (U : Situation) (F : Frame) (x y z : Nat)
    (near : ∀ i, (X U F i = x ∧ Y U F i = y) ∨ (X U F i = x ∧ Z U F i = z) ∨ (Y U F i = y ∧ Z U F i = z)) : False := by
  obtain ⟨e,ux,vy,wz⟩ := avoid U F x y z
  obtain ⟨a,b,ab⟩ := headFew U e
  apply triad U F x y z _ _ _ ux vy wz a b
  intro i
  have := near i
  have := hit U F e i
  have := ab i
  unfold cell
  grind

/-- Two triples with only one common coordinate leave two possible opposite
pairs for rows outside that vertex. Both pairs occurring gives four parity
corners. A single pair gives a center, and no outside rows gives a star. -/
private theorem hinge (U : Situation) (F : Frame) (a b : Fin 7) (xx : X U F a = X U F b)
    (yy : Y U F a ≠ Y U F b) (zz : Z U F a ≠ Z U F b) : False := by
  let x := X U F a
  let y := Y U F a
  let z := Z U F a
  let Y' := Y U F b
  let Z' := Z U F b
  let E (i : Fin 7) := X U F i = x
  let A (i : Fin 7) := Y U F i = y ∧ Z U F i = Z'
  let B (i : Fin 7) := Y U F i = Y' ∧ Z U F i = z
  have outside (i) : E i ∨ A i ∨ B i := by
    have := meet U F i a
    have := meet U F i b
    dsimp only [E,A,B,x,y,z,Y',Z']
    grind
  by_cases oa : ∃ i, ¬E i ∧ A i
  · obtain ⟨c,nc,ac⟩ := oa
    by_cases ob : ∃ i, ¬E i ∧ B i
    · obtain ⟨d,nd,bd⟩ := ob
      have cross : X U F c = X U F d := by
        have := meet U F c d
        dsimp only [A,B,y,z,Y',Z'] at ac bd
        grind
      obtain ⟨i₁,i₂,exception⟩ := cellFew U F (X U F c) Y' z
      apply triad U F x y Z' (X U F c) Y' z nc (Ne.symm yy) zz i₁ i₂
      intro i
      have := outside i
      have := meet U F i c
      have := meet U F i d
      have := exception i
      dsimp only [cell,E,A,B,x,y,z,Y',Z'] at *
      grind
    · apply center U F x y Z'
      intro i
      have := outside i
      have := meet U F i c
      have ex : ¬ (¬E i ∧ B i) := fun h => ob ⟨i,h⟩
      dsimp only [E,A,B,x,y,z,Y',Z'] at *
      grind
  · by_cases ob : ∃ i, ¬E i ∧ B i
    · obtain ⟨d,nd,bd⟩ := ob
      apply center U F x Y' z
      intro i
      have := outside i
      have := meet U F i d
      have ex : ¬ (¬E i ∧ A i) := fun h => oa ⟨i,h⟩
      dsimp only [E,A,B,x,y,z,Y',Z'] at *
      grind
    · apply star U F x
      intro i
      rcases outside i with h|h|h
      · exact h
      · exact Classical.byContradiction (fun ne => oa ⟨i,ne,h⟩)
      · exact Classical.byContradiction (fun ne => ob ⟨i,ne,h⟩)

/-- Reduction to one five-row pattern. Two additional projected rows are
still guaranteed in every model of this seed. -/
theorem of_seed (closed : FiveSeven.Model [256,273,4130,4147,65604] true → False)
    {H : PartiteHypergraph 5 m} (hi : H.IsIntersecting)
    (f : Fin 7 → Fin m) (hf : H.ProjectedMatching 0 1 f) : H.HasTransversalAtMost 3 := by
  apply Classical.byContradiction
  intro no
  let U : Situation := ⟨m,H,f,hf,hi,no,closed⟩
  let F : Frame := ⟨2,3,4,by decide⟩
  apply center U F (X U F 0) (Y U F 0) (Z U F 0)
  intro i
  have hx := hinge U F i 0
  have hy := hinge U F.rotate i 0
  have hz := hinge U F.rotate.rotate i 0
  change (Y U F i = Y U F 0) → (Z U F i ≠ Z U F 0) → (X U F i ≠ X U F 0) → False at hy
  change (Z U F i = Z U F 0) → (X U F i ≠ X U F 0) → (Y U F i ≠ Y U F 0) → False at hz
  have := meet U F i 0
  grind

end RyserNonIntersecting.FiveSevenStructural
