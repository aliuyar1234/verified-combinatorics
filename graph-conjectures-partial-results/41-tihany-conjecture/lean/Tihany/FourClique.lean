import Tihany.TriangleChain

namespace Tihany.Solution

private def skipIndex {k : Nat} (z : Fin (k+1)) (i : Fin k) : Fin (k+1) :=
  ⟨if i.val < z.val then i.val else i.val+1,by split <;> omega⟩

private theorem skip_ne {k} (z : Fin (k+1)) (i : Fin k) : skipIndex z i ≠ z := by
  intro eq
  have v := congrArg Fin.val eq
  simp only [skipIndex] at v
  split at v <;> omega

private theorem skip_inj {k} (z : Fin (k+1)) (i j : Fin k) (e : skipIndex z i = skipIndex z j) :
    i=j := by
  have v := congrArg Fin.val e
  apply Fin.ext
  simp only [skipIndex] at v
  split at v <;> split at v <;> omega

private theorem skip_covers {k} (z y : Fin (k+1)) (ne : y ≠ z) : ∃ i, skipIndex z i = y := by
  have d : y.val ≠ z.val := fun eq => ne (Fin.ext eq)
  by_cases lt : y.val < z.val
  · exact ⟨⟨y.val, by omega⟩,Fin.ext (by simp [skipIndex,lt])⟩
  · refine ⟨⟨y.val-1, by omega⟩,Fin.ext ?_⟩
    simp only [skipIndex]
    split <;> omega

/-- Color the indexed block with s colors, then give each remaining vertex
    its own color. A lower bound of s+k requires k vertices outside. -/
theorem order_from_colored_block {n m s k : Nat} (G : FinGraph n)
    (hchi : G.ChromaticAtLeast (s+k)) (f : Fin m → Fin n)
    (inj : ∀ i j, i≠j → f i≠f j) (base : Fin m → Fin s)
    (proper : ∀ i j, G.adj (f i) (f j) = true → base i ≠ base j) : m+k ≤ n := by
  classical
  let mask (x : Fin n) := decide (InImage f x)
  let all := List.finRange n
  let outside := all.filter (fun x => !mask x)
  have insideCount : m ≤ (all.filter mask).length := by
    have sub : (List.finRange m).map f ⊆ all.filter mask := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (show InImage f (f i) from ⟨i,rfl⟩)⟩
    simpa using List.Nodup.length_le_of_subset ((List.nodup_finRange m).map f inj) sub
  have sum : n = (all.filter mask).length + outside.length := by
    simpa [outside,all,List.countP_eq_length_filter] using List.length_eq_countP_add_countP mask (l := all)
  apply Nat.le_of_not_gt
  intro few
  apply hchi (s+outside.length) (by omega)
  have mem (x : Fin n) (out : ¬InImage f x) : x ∈ outside := by simp [outside,all,mask,out,List.mem_finRange]
  let color (x : Fin n) : Fin (s+outside.length) := if h : InImage f x then
    ⟨(base h.choose).val,by have := (base h.choose).isLt; omega⟩ else
    ⟨s+outside.idxOf x,by have := List.idxOf_lt_length_of_mem (mem x h); omega⟩
  refine ⟨color,fun x y e eq => ?_⟩
  have v := congrArg (Fin.val (n := s+outside.length)) eq
  by_cases a : InImage f x <;> by_cases b : InImage f y <;>
    simp only [color,a,b,dite_true,dite_false] at v
  · exact proper a.choose b.choose (by simpa [a.choose_spec,b.choose_spec] using e) (Fin.ext v)
  · have := (base a.choose).isLt
    omega
  · have := (base b.choose).isLt
    omega
  · have ix : outside.idxOf x = outside.idxOf y := by omega
    have eqxy : x=y := by
      have hx := List.getElem_idxOf (xs := outside) (x := x) (List.idxOf_lt_length_of_mem (mem x a))
      have hy := List.getElem_idxOf (xs := outside) (x := y) (List.idxOf_lt_length_of_mem (mem y b))
      exact hx.symm.trans ((getElem_congr (c := outside) rfl ix (List.idxOf_lt_length_of_mem (mem x a))).trans hy)
    simp [eqxy,G.loopless] at e

private theorem four_rows {n : Nat} (G : FinGraph n) (hchi : G.ChromaticAtLeast 8)
    (four : G.HasClique 4) (cap : ¬G.HasClique 5) (no : ¬G.IsTihanySplittable 3 6) :
    ∃ R : Fin 4 → Fin 5 → Fin n,
      (∀ i j a b, R i a = R j b → i=j ∧ a=b) ∧
      (∀ i a b, G.adj (R i a) (R i b) = false) ∧
      ∀ i j a, i≠j → G.adj (R i a) (R j 0) = true := by
  classical
  obtain ⟨q,qInj,qAdj⟩ := four
  have row (i : Fin 4) : ∃ f : Fin 4 → Fin n,
      (∀ a b, f a = f b → a=b) ∧ (∀ a b, f a ≠ q b) ∧
      (∀ a, G.adj (f a) (q i) = false) ∧
      ∀ a b, b ≠ i → G.adj (f a) (q b) = true := by
    let T (j : Fin 3) := q (skipIndex i j)
    have tri : CliqueMap G T := fun a b ne => qAdj _ _ (fun eq => ne (skip_inj i a b eq))
    obtain ⟨c,_,rep⟩ := clique_complement_colors T tri hchi no
    let color := skipIndex (c (q i))
    let f (a : Fin 4) := (rep (color a)).choose
    have label (a) : c (f a) = color a := (rep (color a)).choose_spec.1
    have near (a b) (ne : b ≠ i) : G.adj (f a) (q b) = true := by
      obtain ⟨j,rfl⟩ := skip_covers i b ne
      exact (rep (color a)).choose_spec.2 j
    refine ⟨f,?_,?_,?_,near⟩
    · intro a b eq
      exact skip_inj _ a b ((label a).symm.trans ((congrArg c eq).trans (label b)))
    · intro a b eq
      by_cases bi : b=i
      · subst b
        exact skip_ne (c (q i)) a ((label a).symm.trans (congrArg c eq))
      · have e := near a b bi
        simp [eq,G.loopless] at e
    · intro a
      cases e : G.adj (f a) (q i) with
      | false => rfl
      | true =>
        apply False.elim
        apply cap (joined_clique (f := q) qAdj (g := fun _ : Fin 1 => f a)
          (fun u v ne => False.elim (ne (Subsingleton.elim u v))) ?_)
        intro b _
        by_cases bi : b=i
        · simpa [bi] using e
        · exact near a b bi
  let fan (i : Fin 4) := (row i).choose
  have uniqueRow (i j a b : Fin 4) (eq : fan i a = fan j b) : i=j := by
    apply Classical.byContradiction
    intro ne
    have yes := (row j).choose_spec.2.2.2 b i ne
    have nope := (row i).choose_spec.2.2.1 a
    change G.adj (fan j b) (q i) = true at yes
    change G.adj (fan i a) (q i) = false at nope
    simp [eq,yes] at nope
  have stable (i a b : Fin 4) : G.adj (fan i a) (fan i b) = false := by
    let T (j : Fin 3) := q (skipIndex i j)
    have tri : CliqueMap G T := fun u v ne => qAdj _ _ (fun eq => ne (skip_inj i u v eq))
    have near (t j) : G.adj (fan i t) (T j) = true := (row i).choose_spec.2.2.2 t _ (skip_ne i j)
    cases e : G.adj (fan i a) (fan i b) with
    | false => rfl
    | true => exact False.elim (cap (five_clique_of_common_edge tri e (near a) (near b)))
  let R (i : Fin 4) : Fin 5 → Fin n := Fin.cases (q i) (fan i)
  refine ⟨R,?_,?_,?_⟩
  · intro i j a b
    cases a using Fin.cases <;> cases b using Fin.cases
    · intro eq
      exact ⟨Classical.byContradiction (fun ne => qInj i j ne eq),rfl⟩
    · intro eq
      exact False.elim ((row j).choose_spec.2.1 _ _ eq.symm)
    · intro eq
      exact False.elim ((row i).choose_spec.2.1 _ _ eq)
    · intro eq
      have same := uniqueRow _ _ _ _ eq
      subst j
      exact ⟨rfl,congrArg Fin.succ ((row i).choose_spec.1 _ _ eq)⟩
  · intro i a b
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact G.loopless _
    · rw [G.symm]; exact (row i).choose_spec.2.2.1 _
    · exact (row i).choose_spec.2.2.1 _
    · exact stable i _ _
  · intro i j a ne
    cases a using Fin.cases
    · exact qAdj _ _ ne
    · exact (row i).choose_spec.2.2.2 _ _ ne.symm

private structure ColoredBlock {n : Nat} (G : FinGraph n) (m p : Nat) where
  vertex : Fin m → Fin n
  color : Fin m → Fin p
  inj : ∀ i j, i≠j → vertex i≠vertex j
  proper : ∀ i j, G.adj (vertex i) (vertex j) = true → color i≠color j

private def rowBlock {n} (G : FinGraph n) (R : Fin 4 → Fin 5 → Fin n)
    (inj : ∀ i j a b, R i a = R j b → i=j ∧ a=b)
    (stable : ∀ i a b, G.adj (R i a) (R i b) = false) : ColoredBlock G 20 4 where
  vertex u := R ⟨u.val/5,by omega⟩ ⟨u.val%5,by omega⟩
  color u := ⟨u.val/5,by omega⟩
  inj i j ne eq := by
    obtain ⟨a,b⟩ := inj _ _ _ _ eq
    have d := congrArg Fin.val a
    have m := congrArg Fin.val b
    apply ne (Fin.ext ?_)
    change i.val/5 = j.val/5 at d
    change i.val%5 = j.val%5 at m
    omega
  proper i j e eq := by rw [eq,stable] at e; contradiction

theorem order_at_least_twenty_four_36 {n : Nat} (G : FinGraph n) (hchi : G.ChromaticAtLeast 8)
    (four : G.HasClique 4) (cap : ¬G.HasClique 5) (no : ¬G.IsTihanySplittable 3 6) : 24 ≤ n := by
  obtain ⟨R,inj,stable,_⟩ := four_rows G hchi four cap no
  let b := rowBlock G R inj stable
  exact order_from_colored_block (k := 4) G hchi b.vertex b.inj b.color b.proper

private def ColoredBlock.add {n m p} {G : FinGraph n} (b : ColoredBlock G m p) (x : Fin n) (c : Fin p)
    (fresh : ∀ i, x≠b.vertex i) (ok : ∀ i, G.adj x (b.vertex i) = true → c≠b.color i) :
    ColoredBlock G (m+1) p where
  vertex := Fin.cases x b.vertex
  color := Fin.cases c b.color
  inj i j ne := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (ne rfl)
    · exact fresh _
    · exact Ne.symm (fresh _)
    · exact b.inj _ _ (fun eq => ne (congrArg Fin.succ eq))
  proper i j := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [G.loopless]
    · exact ok _
    · intro e; exact Ne.symm (ok _ (G.symm _ _ ▸ e))
    · exact b.proper _ _

private theorem five_covered {n} {f : Fin 5 → Fin n} (inj : ∀ i j, i≠j → f i≠f j)
    (L : List (Fin n)) (cover : ∀ i, f i ∈ L) : 5 ≤ L.length := by
  have sub : (List.finRange 5).map f ⊆ L := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact cover i
  simpa using List.Nodup.length_le_of_subset ((List.nodup_finRange 5).map f inj) sub

-- Five link-neighbors fit in one row of length five plus at most one
-- outside vertex. Thus at most one row index can miss the given vertex.
private theorem at_most_one_miss {n} {G : FinGraph n} {x : Fin n} (R : Fin 5 → Fin n)
    {f : Fin 5 → Fin n} (inj : ∀ i j, i≠j → f i≠f j)
    (edge : ∀ i, G.adj x (f i) = true)
    (unique : ∀ i j, (¬ InImage R (f i)) → (¬ InImage R (f j)) → f i=f j)
    (a b : Fin 5) (ha : G.adj x (R a) = false) (hb : G.adj x (R b) = false) : a=b := by
  classical
  apply Classical.byContradiction
  intro ne
  let keep (i : Fin 5) := decide (i≠a ∧ i≠b)
  let good := (List.finRange 5).filter keep
  have count : good.length ≤ 3 := by
    let gone := (List.finRange 5).filter (fun i => !keep i)
    have sub : [a,b] ⊆ gone := by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> simp [gone,keep,List.mem_finRange]
    have two := List.Nodup.length_le_of_subset (show [a,b].Nodup by simp [ne]) sub
    have sum : 5 = good.length + gone.length := by
      simpa [good,gone,List.countP_eq_length_filter] using List.length_eq_countP_add_countP keep (l := List.finRange 5)
    simp only [List.length_cons,List.length_nil] at two
    omega
  let z := if h : ∃ i, ¬ InImage R (f i) then f h.choose else x
  have cover (i) : f i ∈ z :: good.map R := by
    by_cases hit : InImage R (f i)
    · obtain ⟨j,eq⟩ := hit
      have near := edge i
      rw [← eq] at near
      have ja : j≠a := fun e => by simp_all
      have jb : j≠b := fun e => by simp_all
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,by simp [good,keep,List.mem_finRange,ja,jb],eq⟩)
    · have h : ∃ j, ¬InImage R (f j) := ⟨i,hit⟩
      exact List.mem_cons.mpr (Or.inl (by simp only [z,dite_eq_left h]; exact unique i _ hit h.choose_spec))
  have := five_covered inj _ cover
  simp only [List.length_cons,List.length_map] at this
  omega

private def triple {n} (u v x : Fin n) (i : Fin 3) := (#v[u,v,x])[i]

private theorem triple_clique {n} {G : FinGraph n} {u v x : Fin n}
    (uv : G.adj u v = true) (ux : G.adj u x = true) (vx : G.adj v x = true) :
    CliqueMap G (triple u v x) := by
  intro i j ne
  match i,j with
  | ⟨0,_⟩,⟨0,_⟩ | ⟨1,_⟩,⟨1,_⟩ | ⟨2,_⟩,⟨2,_⟩ => exact False.elim (ne rfl)
  | ⟨0,_⟩,⟨1,_⟩ => exact uv
  | ⟨0,_⟩,⟨2,_⟩ => exact ux
  | ⟨1,_⟩,⟨2,_⟩ => exact vx
  | ⟨1,_⟩,⟨0,_⟩ => exact G.symm _ _ ▸ uv
  | ⟨2,_⟩,⟨0,_⟩ => exact G.symm _ _ ▸ ux
  | ⟨2,_⟩,⟨1,_⟩ => exact G.symm _ _ ▸ vx

private theorem tri_witness {n} {G : FinGraph n} (hchi : G.ChromaticAtLeast 8)
    (cap : ¬G.HasClique 5) (no : ¬G.IsTihanySplittable 3 6) {u v x : Fin n}
    (uv : G.adj u v = true) (ux : G.adj u x = true) (vx : G.adj v x = true) :
    ∃ f : Fin 5 → Fin n, (∀ i j, i≠j → f i≠f j) ∧
      (∀ i, G.adj u (f i) = true ∧ G.adj v (f i) = true ∧ G.adj x (f i) = true) ∧
      ∀ i j, G.adj (f i) (f j) = false := by
  let T := triple u v x
  have clique : CliqueMap G T := triple_clique uv ux vx
  obtain ⟨f,inj,near,stable⟩ := obstruction_36_at_clique_four hchi cap no T clique
  exact ⟨f,inj,fun i => ⟨G.symm _ _ ▸ near i 0,G.symm _ _ ▸ near i 1,G.symm _ _ ▸ near i 2⟩,stable⟩

-- The link of an anchor edge has two stable rows and a residual clique.
-- A residual vertex seeing both rows would have at most three neighbors.
private theorem link_complete {n} (G : FinGraph n) (D B : Fin n → Prop)
    (A C : Fin 5 → Fin n)
    (cover : ∀ z, D z → InImage A z ∨ InImage C z ∨ B z)
    (inA : ∀ i, D (A i)) (inC : ∀ i, D (C i))
    (stA : ∀ i j, G.adj (A i) (A j) = false) (stC : ∀ i j, G.adj (C i) (C j) = false)
    (cl : ∀ x y, B x → B y → x≠y → G.adj x y = true)
    (hits : ∀ z, B z → (∃ i, G.adj z (A i) = true) ∧ (∃ i, G.adj z (C i) = true))
    (neighbors : ∀ z, D z → ∃ f : Fin 5 → Fin n, (∀ i j, i≠j → f i≠f j) ∧
      (∀ i, D (f i) ∧ G.adj z (f i) = true) ∧ (∀ i j, G.adj (f i) (f j) = false))
    (tf : ∀ x y z, D x → D y → D z → G.adj x y = true → G.adj x z = true → G.adj y z = false) :
    ∀ i j, G.adj (A i) (C j) = true := by
  classical
  have rowMiss (R U : Fin 5 → Fin n) (st : ∀ i j, G.adj (R i) (R j) = false)
      (inc : ∀ i, D (R i)) (cov : ∀ z, D z → InImage R z ∨ InImage U z ∨ B z)
      (i a b) (ha : G.adj (R i) (U a) = false) (hb : G.adj (R i) (U b) = false) : a=b := by
    obtain ⟨f,inj,near,stable⟩ := neighbors _ (inc i)
    apply at_most_one_miss U inj (fun j => (near j).2) _ a b ha hb
    have out (j) (h : ¬InImage U (f j)) : B (f j) := by
      rcases cov _ (near j).1 with ⟨a,eq⟩|hit|o
      · have e := (near j).2
        simp [←eq,st] at e
      · exact False.elim (h hit)
      · exact o
    intro j k hj hk
    exact Classical.byContradiction (fun ne => Bool.noConfusion
      ((stable j k).symm.trans (cl _ _ (out j hj) (out k hk) ne)))
  have swapped (z) (dz : D z) : InImage C z ∨ InImage A z ∨ B z := by
    rcases cover z dz with a|c|b
    · exact Or.inr (Or.inl a)
    · exact Or.inl c
    · exact Or.inr (Or.inr b)
  have empty (z) (dz : D z) (bz : B z) : False := by
    obtain ⟨⟨a,ea⟩,⟨c,ec⟩⟩ := hits z bz
    obtain ⟨f,inj,near,stable⟩ := neighbors z dz
    let w := if h : ∃ i, B (f i) then f h.choose else z
    have cov (i) : f i ∈ [A a,C c,w] := by
      rcases cover _ (near i).1 with ⟨p,eq⟩|⟨p,eq⟩|bi
      · have ep : G.adj z (A p) = true := eq ▸ (near i).2
        have same := rowMiss C A stC inC swapped c p a
          (tf z _ _ dz (inC c) (inA p) ec ep) (tf z _ _ dz (inC c) (inA a) ec ea)
        simp [←eq,same]
      · have ep : G.adj z (C p) = true := eq ▸ (near i).2
        have same := rowMiss A C stA inA cover a p c
          (tf z _ _ dz (inA a) (inC p) ea ep) (tf z _ _ dz (inA a) (inC c) ea ec)
        simp [←eq,same]
      · have h : ∃ j, B (f j) := ⟨i,bi⟩
        have same : f i=f h.choose := Classical.byContradiction (fun ne => Bool.noConfusion
          ((stable i _).symm.trans (cl _ _ bi h.choose_spec ne)))
        simp [w,h,same]
    have := five_covered inj _ cov
    simp at this
  intro i j
  obtain ⟨f,inj,near,_⟩ := neighbors _ (inA i)
  have image (k) : InImage C (f k) := by
    rcases cover _ (near k).1 with ⟨p,eq⟩|c|b
    · have e := (near k).2
      simp [←eq,stA] at e
    · exact c
    · exact False.elim (empty _ (near k).1 b)
  by_cases ed : G.adj (A i) (C j) = true
  · exact ed
  let U := (List.finRange 5).erase j
  have cov (k) : f k ∈ U.map C := by
    obtain ⟨p,eq⟩ := image k
    have ne : p≠j := fun h => ed (by rw [←h,eq]; exact (near k).2)
    exact List.mem_map.mpr ⟨p,(List.mem_erase_of_ne ne).mpr (List.mem_finRange _),eq⟩
  have := five_covered inj _ cov
  simp [U,List.length_erase_of_mem (List.mem_finRange j)] at this

/-- At equality in the 24-vertex fan bound, four leftover vertices must
    form a clique. Their links to pairs of anchors force all rows to join
    completely, producing a forbidden five-clique. -/
theorem order_at_least_twenty_five_36 {n : Nat} (G : FinGraph n) (hchi : G.ChromaticAtLeast 8)
    (four : G.HasClique 4) (cap : ¬G.HasClique 5) (no : ¬G.IsTihanySplittable 3 6) : 25 ≤ n := by
  classical
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨R,inj,stable,anchor⟩ := four_rows G hchi four cap no
  let P := rowBlock G R inj stable
  let B (z : Fin n) := ¬∃ i a, R i a=z
  have fresh (z) (bz : B z) (i) : z ≠ P.vertex i := fun eq => bz ⟨_,_,eq.symm⟩
  have hits (z) (bz : B z) (i : Fin 4) : ∃ a, G.adj z (R i a) = true := by
    apply Classical.byContradiction
    intro none
    let p := P.add z i (fresh z bz) (fun j e eq => none ⟨⟨j.val%5,by omega⟩,by rw [eq]; exact e⟩)
    have := order_from_colored_block (k := 4) G hchi p.vertex p.inj p.color p.proper
    omega
  have cl (z w) (bz : B z) (bw : B w) (ne : z≠w) : G.adj z w = true := by
    apply Classical.byContradiction
    intro nonedge
    let raised : ColoredBlock G 20 5 := ⟨P.vertex,fun i => (P.color i).castSucc,P.inj,
      fun i j e eq => P.proper i j e (Fin.ext (congrArg (Fin.val (n := 5)) eq))⟩
    let first := raised.add z (Fin.last 4) (fresh z bz)
      (fun i _ => Ne.symm (Fin.ne_of_lt (Fin.castSucc_lt_last (P.color i))))
    have out (i) : w≠first.vertex i := by
      cases i using Fin.cases
      · exact ne.symm
      · exact fresh w bw _
    have valid (i) (e : G.adj w (first.vertex i) = true) : Fin.last 4 ≠ first.color i := by
      cases i using Fin.cases
      · exact False.elim (nonedge (G.symm _ _ ▸ e))
      · exact Ne.symm (Fin.ne_of_lt (Fin.castSucc_lt_last (P.color _)))
    let p := first.add w (Fin.last 4) out valid
    have := order_from_colored_block (k := 3) G hchi p.vertex p.inj p.color p.proper
    omega
  have across (i j : Fin 4) (ij : i≠j) :
      ∀ a b, G.adj (R i a) (R j b) = true := by
    have pick : ∀ i j : Fin 4, i≠j → ∃ u v : Fin 4, u≠v ∧ i≠u ∧ i≠v ∧ j≠u ∧ j≠v ∧
        ∀ k : Fin 4, k=i ∨ k=j ∨ k=u ∨ k=v := by decide
    obtain ⟨p,q,pq,ip,iq,jp,jq,exhaust⟩ := pick i j ij
    let u := R p 0
    let v := R q 0
    let D (x) := G.adj u x = true ∧ G.adj v x = true
    have uv : G.adj u v = true := anchor _ _ 0 pq
    refine link_complete G D B (R i) (R j) ?_ ?_ ?_ (stable i) (stable j) cl
      (fun z bz => ⟨hits z bz i,hits z bz j⟩) ?_ ?_
    · intro z dz
      by_cases bz : B z
      · exact Or.inr (Or.inr bz)
      obtain ⟨k,a,eq⟩ := Classical.not_not.mp bz
      rcases exhaust k with rfl|rfl|rfl|rfl
      · exact Or.inl ⟨a,eq⟩
      · exact Or.inr (Or.inl ⟨a,eq⟩)
      · have e := dz.1; simp [u,←eq,stable] at e
      · have e := dz.2; simp [v,←eq,stable] at e
    · intro a
      exact ⟨G.symm _ _ ▸ anchor _ _ a ip,G.symm _ _ ▸ anchor _ _ a iq⟩
    · intro a
      exact ⟨G.symm _ _ ▸ anchor _ _ a jp,G.symm _ _ ▸ anchor _ _ a jq⟩
    · intro z dz
      obtain ⟨f,inj,near,st⟩ := tri_witness hchi cap no uv dz.1 dz.2
      exact ⟨f,inj,fun k => ⟨⟨(near k).1,(near k).2.1⟩,(near k).2.2⟩,st⟩
    · intro x y z dx dy dz xy xz
      cases yz : G.adj y z with
      | false => rfl
      | true =>
        apply False.elim (cap (five_clique_of_common_edge (triple_clique uv dx.1 dx.2) yz _ _))
        · intro a
          match a with
          | ⟨0,_⟩ => exact G.symm _ _ ▸ dy.1
          | ⟨1,_⟩ => exact G.symm _ _ ▸ dy.2
          | ⟨2,_⟩ => exact G.symm _ _ ▸ xy
        · intro a
          match a with
          | ⟨0,_⟩ => exact G.symm _ _ ▸ dz.1
          | ⟨1,_⟩ => exact G.symm _ _ ▸ dz.2
          | ⟨2,_⟩ => exact G.symm _ _ ▸ xz
  have outside : ∃ z, B z := by
    apply Classical.byContradiction
    intro none
    have rep (z : Fin n) : ∃ i a, R i a=z := Classical.byContradiction (fun b => none ⟨z,b⟩)
    apply hchi 4 (by decide)
    refine ⟨fun z => (rep z).choose,?_⟩
    intro x y e eq
    obtain ⟨a,ha⟩ := (rep x).choose_spec
    obtain ⟨b,hb⟩ := (rep y).choose_spec
    change (rep x).choose = (rep y).choose at eq
    rw [←ha,←hb,eq,stable] at e
    contradiction
  obtain ⟨z,bz⟩ := outside
  let f (i) := R i (hits z bz i).choose
  apply cap (joined_clique (f := f) (fun i j ne => across i j ne _ _)
    (g := fun _ : Fin 1 => z) (fun a b ne => False.elim (ne (Subsingleton.elim a b))) ?_)
  exact fun i _ => (hits z bz i).choose_spec

end Tihany.Solution
