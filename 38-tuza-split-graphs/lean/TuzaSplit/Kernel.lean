import TuzaSplit.Elimination

namespace TuzaSplit.Kernel

/-- A triangle of the first graph is witnessed by a triangle of the second.
Every edge of the witness projects to an edge of the original triangle. -/
def Sim (G : FinGraph n) (H : FinGraph m) : Prop :=
  ∃ project : Edge m → Option (Edge n), ∀ t, G.IsTri t →
    ∃ s, H.IsTri s ∧ ∀ e ∈ triEdges s, ∃ d ∈ triEdges t, project e = some d

private theorem canonical {G : FinGraph n} {t : Triangle n} (ht : G.IsTri t)
    {e : Edge n} (hit : HitsTri e t) : EGP.key e.1 e.2 ∈ triEdges t := by
  have ab : t.1 < t.2.1 := ht.1
  have bc : t.2.1 < t.2.2 := ht.2.1
  have ord {e : Edge n} (m : e ∈ triEdges t) : e.1 ≤ e.2 := by
    simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> dsimp <;> omega
  rcases hit with m|m
  · simpa [EGP.key,ord m] using m
  · rw [EGP.key_comm]; simpa [EGP.key,ord m] using m

private theorem adjacent {G : FinGraph n} {t : Triangle n} (ht : G.IsTri t)
    {e : Edge n} (he : e ∈ triEdges t) : G.adj e.1 e.2 = true := by
  simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> first | exact ht.2.2.1 | exact ht.2.2.2.1 | exact ht.2.2.2.2

theorem simBounds {G : FinGraph n} {H : FinGraph m} (sim : Sim G H) :
    (∀ v, H.TriPackingAtMost v → G.TriPackingAtMost v) ∧
    (∀ c, H.HasTriCoverAtMost c → G.HasTriCoverAtMost c) := by
  classical
  obtain ⟨f,rep⟩ := sim
  constructor
  · intro v hv ⟨p,hp,dis⟩
    let s i := (rep _ (hp i)).choose
    have spec i := (rep _ (hp i)).choose_spec
    apply hv
    refine ⟨s,fun i => (spec i).1,fun i j ne e hi hj => ?_⟩
    obtain ⟨a,ha,fa⟩ := (spec i).2 e hi
    obtain ⟨b,hb,fb⟩ := (spec j).2 e hj
    obtain rfl := Option.some.inj (fa.symm.trans fb)
    exact dis i j ne _ ha hb
  · intro c ⟨C,len,_,hit⟩
    let raw := C.filterMap (fun e => f (EGP.key e.1 e.2))
    let out := raw.filter (fun e => G.adj e.1 e.2)
    refine ⟨out,Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filterMap_le ..) len),
      fun e he => (List.mem_filter.mp he).2,?_⟩
    intro t ht
    obtain ⟨s,hs,proj⟩ := rep t ht
    obtain ⟨e,he,hh⟩ := hit s hs
    obtain ⟨d,hd,fd⟩ := proj _ (canonical hs hh)
    exact ⟨d,List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨e,he,fd⟩,adjacent ht hd⟩,.inl hd⟩

private theorem full_subset {a b : List α} (nd : a.Nodup) (sub : a ⊆ b)
    (size : a.length = b.length) : b ⊆ a := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have more := (List.nodup_cons.mpr ⟨hn,nd⟩).length_le_of_subset (l₂ := b)
    (fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ hx) (fun u => sub u))
  simp at more
  omega

/-- Split the matching by its chosen center vertices. All remaining matched
bases have distinct representatives, and every uncovered center uses only those bases. -/
theorem representatives (Z : List (α × β)) [DecidableEq α] :
    ∃ L R : List (α × β), L ++ R ⊆ Z ∧ (L ++ R).Pairwise Konig.Independent ∧
      ∀ z ∈ Z, z.1 ∈ L.map Prod.fst ∨ z.2 ∈ R.map Prod.snd := by
  classical
  obtain ⟨M,P,D,sub,ind,cov,len⟩ := Konig.packing_cover Z
  let pred := fun z : α × β => P.contains z.1
  let L := M.filter pred
  let R := M.filter (fun z => !pred z)
  have per : (L++R).Perm M := List.filter_append_perm ..
  have ind' : (L++R).Pairwise Konig.Independent := by
    apply (per.pairwise_iff (fun h => ⟨Ne.symm h.1,Ne.symm h.2⟩)).mpr ind
  have sub' : L++R ⊆ Z := fun _ h => sub (per.mem_iff.mp h)
  have ⟨l,r,_⟩ := List.pairwise_append.mp ind'
  have left : (L.map Prod.fst).Nodup := List.pairwise_map.mpr (l.imp fun h => h.1)
  have right : (R.map Prod.snd).Nodup := List.pairwise_map.mpr (r.imp fun h => h.2)
  have inP : L.map Prod.fst ⊆ P := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    simpa [L,pred] using (List.mem_filter.mp hz).2
  have inD : R.map Prod.snd ⊆ D := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have hz' := List.mem_filter.mp hz
    have no : z.1 ∉ P := by simpa [pred] using hz'.2
    exact (cov z (sub hz'.1)).resolve_left no
  have eq := per.length_eq
  have a := left.length_le_of_subset inP
  have b := right.length_le_of_subset inD
  simp only [List.length_append,List.length_map] at a b eq
  have allP := full_subset left inP (by simp; omega)
  have allD := full_subset right inD (by simp; omega)
  exact ⟨L,R,sub',ind',fun z hz => (cov z hz).imp (fun h => allP h) (fun h => allD h)⟩


private theorem lookup_mem [DecidableEq α] {M : List (α × β)} {x : α} {e : β}
    (h : M.lookup x = some e) : (x,e) ∈ M := by
  obtain ⟨A,B,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem lookup_of_mem [DecidableEq α] {M : List (α × β)} {x : α} {e : β}
    (ind : M.Pairwise Konig.Independent) (h : (x,e) ∈ M) : M.lookup x = some e := by
  induction M with
  | nil => simp at h
  | cons p M ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · have ne := ((List.pairwise_cons.mp ind).1 _ h).1
      change p.fst ≠ x at ne
      have diff : (x == p.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm ne)
      simp [List.lookup,diff,ih (List.pairwise_cons.mp ind).2 h]

def allow (cl : Fin n → Bool) (P : List (Fin n)) (R : List (Fin n × Edge n))
    (a b : Fin n) : Bool :=
  cl a || P.contains a || (R.lookup a).any (fun e => e.1 == b || e.2 == b)

def narrow (G : FinGraph n) (cl : Fin n → Bool) (P : List (Fin n)) (R : List (Fin n × Edge n)) :
    FinGraph n where
  adj a b := G.adj a b && (allow cl P R a b && allow cl P R b a)
  loopless a := by simp [G.loopless]
  symm a b := by rw [G.symm]; simp [Bool.and_comm]

private theorem realTriple (G : FinGraph n) {x a b : Fin n} (lt : a < b)
    (xa : G.adj x a = true) (xb : G.adj x b = true) (ab : G.adj a b = true) :
    G.IsTri (EGP.triple x (a,b)) := by
  have na : x ≠ a := by rintro rfl; simp [G.loopless] at xa
  have nb : x ≠ b := by rintro rfl; simp [G.loopless] at xb
  simp only [EGP.triple]
  split <;> (try split) <;> simp only [FinGraph.IsTri] <;> grind [G.symm]

private theorem subsetSim {G H : FinGraph n}
    (h : ∀ x y, G.adj x y = true → H.adj x y = true) : Sim G H := by
  refine ⟨some,fun t ht => ⟨t,⟨ht.1,ht.2.1,h _ _ ht.2.2.1,h _ _ ht.2.2.2.1,h _ _ ht.2.2.2.2⟩,
    fun e he => ⟨e,he,rfl⟩⟩⟩

/-- Project each representative spoke back to its assigned base. -/
theorem narrowSim (G : FinGraph n) (cl : Fin n → Bool) (P : List (Fin n))
    (R : List (Fin n × Edge n)) (ind : R.Pairwise Konig.Independent)
    (legal : ∀ z ∈ R, cl z.1 = false ∧ z.1 ∉ P ∧
      G.adj z.1 z.2.1 = true ∧ G.adj z.1 z.2.2 = true)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false)
    (covers : ∀ x a b, cl x = false → cl a = true → cl b = true → a < b →
      G.adj x a = true → G.adj x b = true → x ∈ P ∨ ∃ y, (y,(a,b)) ∈ R) :
    Sim G (narrow G cl P R) := by
  let H := narrow G cl P R
  let project (d : Edge n) := (R.lookup d.1).getD ((R.lookup d.2).getD d)
  let keep (a : Fin n) := cl a = true ∨ a ∈ P
  have none (a : Fin n) (ha : keep a) : R.lookup a = none := by
    cases h : R.lookup a with
    | none => rfl
    | some e =>
      have ⟨outside,absent,_⟩ := legal _ (lookup_mem h)
      rcases ha with h|h <;> grind
  have ordinary (a b : Fin n) (ha : keep a) (hb : keep b) :
      H.adj a b = G.adj a b ∧ project (a,b) = (a,b) := by
    have na := none a ha
    have nb := none b hb
    rcases ha with ha|ha <;> rcases hb with hb|hb <;>
      simp [H,narrow,allow,ha,hb,project,na,nb]
  have retain t (ht : G.IsTri t) (ka : keep t.1) (kb : keep t.2.1) (kc : keep t.2.2) :
      ∃ s, H.IsTri s ∧ ∀ d ∈ triEdges s, ∃ e ∈ triEdges t, some (project d) = some e := by
    refine ⟨t,⟨ht.1,ht.2.1,(ordinary _ _ ka kb).1.trans ht.2.2.1,
      (ordinary _ _ kb kc).1.trans ht.2.2.2.1,(ordinary _ _ ka kc).1.trans ht.2.2.2.2⟩,fun d hd => ⟨d,hd,?_⟩⟩
    simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl <;> simp [ordinary _ _ ka kb,ordinary _ _ ka kc,ordinary _ _ kb kc]
  refine ⟨fun d => some (project d),?_⟩
  intro t ht
  rcases tri_classify G cl hind t ht with all|⟨x,⟨a,b⟩,rfl,cx,ca,cb,lt,xa,xb⟩
  · exact retain _ ht (.inl all.1) (.inl all.2.1) (.inl all.2.2)
  rcases covers x a b cx ca cb lt xa xb with wideMem|⟨y,hy⟩
  · apply retain _ ht <;> unfold EGP.triple <;> split <;> (try split) <;>
      first | exact .inl ca | exact .inl cb | exact .inr wideMem
  have assign := lookup_of_mem ind hy
  have ⟨cy,_,ya,yb⟩ := legal _ hy
  have hya : H.adj y a = true := by simp [H,narrow,allow,assign,ca,ya]
  have hyb : H.adj y b = true := by simp [H,narrow,allow,assign,cb,yb]
  have hab := (ordinary a b (.inl ca) (.inl cb)).1.trans (complete _ _ (Fin.ne_of_lt lt) ca cb)
  have base := ((EGP.triple_spec (e := (a,b)) lt (v := x) (by grind) (by grind)).2.2 _).mpr (.inl rfl)
  refine ⟨EGP.triple y (a,b),realTriple H lt hya hyb hab,fun d hd => ⟨(a,b),base,?_⟩⟩
  have cases := ((EGP.triple_spec (e := (a,b)) lt (v := y) (by grind) (by grind)).2.2 _).mp hd
  rcases cases with rfl|rfl|rfl
  · exact congrArg some (ordinary a b (.inl ca) (.inl cb)).2
  · rcases EGP.key_cases y a with eq|eq <;> simp [project,eq,assign,none a (.inl ca)]
  · rcases EGP.key_cases y b with eq|eq <;> simp [project,eq,assign,none b (.inl cb)]


def pull (G : FinGraph n) (f : Fin m → Fin n) : FinGraph m where
  adj a b := G.adj (f a) (f b)
  loopless a := G.loopless (f a)
  symm a b := G.symm (f a) (f b)

private def image (f : Fin m → Fin n) (t : Triangle m) : Triangle n :=
  (f t.1,f t.2.1,f t.2.2)

private theorem images (f : Fin m → Fin n) (t : Triangle m) :
    triEdges (image f t) = (triEdges t).map (fun e => (f e.1,f e.2)) := rfl

private theorem compact (G : FinGraph n) (V : List (Fin n)) (ordered : V.Pairwise (· < ·))
    (active : ∀ a b, G.adj a b = true → a ∈ V) :
    let f := fun i : Fin V.length => V[i.val]
    Sim (pull G f) G ∧ Sim G (pull G f) := by
  classical
  let f (i : Fin V.length) := V[i.val]
  have inc (i j : Fin V.length) (h : i < j) : f i < f j :=
    List.pairwise_iff_getElem.mp ordered _ _ i.isLt j.isLt h
  have inj (i j : Fin V.length) (h : f i = f j) : i = j := by
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · have := inc i j lt; omega
    · exact Fin.ext eq
    · have := inc j i gt; omega
  let idx (x : Fin n) : Option (Fin V.length) :=
    if h : ∃ i, f i = x then some h.choose else none
  have inv (i : Fin V.length) : idx (f i) = some i := by
    have ex : ∃ j, f j = f i := ⟨i,rfl⟩
    simp [idx,ex,inj _ _ ex.choose_spec]
  constructor
  · refine ⟨fun (a,b) => do return (← idx a,← idx b), fun t ht => ?_⟩
    refine ⟨image f t,⟨inc _ _ ht.1,inc _ _ ht.2.1,ht.2.2⟩,?_⟩
    intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ((images f t) ▸ he)
    exact ⟨d,hd,by simp [inv]⟩
  · refine ⟨fun (a,b) => some (f a,f b),fun ⟨a,b,c⟩ ht => ?_⟩
    have ⟨ab,bc,adj,bc',ac⟩ := ht
    have pos (x : Fin n) (h : x ∈ V) : ∃ i, f i = x := by
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨i,hi⟩,eq⟩
    obtain ⟨i,rfl⟩ := pos a (active _ _ adj)
    obtain ⟨j,rfl⟩ := pos b (active _ _ bc')
    obtain ⟨l,rfl⟩ := pos c (active _ _ ((G.symm _ _).trans ac))
    have refl (i j : Fin V.length) (h : f i < f j) : i < j := by
      rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
      · exact lt
      · have := Fin.ext eq; grind
      · have := inc j i gt; omega
    let t : Triangle V.length := (i,j,l)
    refine ⟨t,⟨refl _ _ ab,refl _ _ bc,adj,bc',ac⟩,fun d hd => ⟨(f d.1,f d.2),?_,rfl⟩⟩
    change _ ∈ triEdges (image f t)
    rw [images]
    exact List.mem_map.mpr ⟨d,hd,rfl⟩

/-- The retained original labels identify the clique and all independent vertices.
The two lists distinguish intact centers and degree-two representatives. -/
structure Exact (G : FinGraph n) (cl : Fin n → Bool) where
  wide : List (Fin n)
  reps : List (Fin n × Edge n)
  independent : (reps.map Prod.fst ++ wide).Nodup
  outside : ∀ a ∈ reps.map Prod.fst ++ wide, cl a = false
  repEdges : ∀ z ∈ reps, z.2.1 < z.2.2 ∧ cl z.2.1 = true ∧ cl z.2.2 = true ∧
    G.adj z.1 z.2.1 = true ∧ G.adj z.1 z.2.2 = true
  matching : ∃ M : List (Fin n × Edge n), wide = M.map Prod.fst ∧
    (M ++ reps).Pairwise Konig.Independent ∧ ∀ z ∈ M ++ reps,
      z.2.1 < z.2.2 ∧ cl z.2.1 = true ∧ cl z.2.2 = true ∧
      G.adj z.1 z.2.1 = true ∧ G.adj z.1 z.2.2 = true
  incidenceCover : ∀ x a b, cl x = false → cl a = true → cl b = true → a < b →
    G.adj x a = true → G.adj x b = true → x ∈ wide ∨ ∃ y, (y,(a,b)) ∈ reps
  degreeTwo : ∀ z ∈ reps, ∀ b, (narrow G cl wide reps).adj z.1 b = true ↔ b = z.2.1 ∨ b = z.2.2
  intact : ∀ a b, (cl a = true ∨ a ∈ wide) → cl b = true →
    (narrow G cl wide reps).adj a b = G.adj a b
  size : wide.length + reps.length ≤ chooseTwo ((List.finRange n).filter cl).length
  vertices : List (Fin n)
  ordered : vertices.Pairwise (· < ·)
  kept : ∀ x, x ∈ vertices ↔ cl x = true ∨ x ∈ reps.map Prod.fst ++ wide
  cardinality : vertices.length = ((List.finRange n).filter cl).length + wide.length + reps.length
  total : vertices.length ≤ ((List.finRange n).filter cl).length +
    chooseTwo ((List.finRange n).filter cl).length
  packing : ∀ v, G.TriPackingAtMost v ↔
    (pull (narrow G cl wide reps) (fun i : Fin vertices.length => vertices[i.val])).TriPackingAtMost v
  covering : ∀ v, G.HasTriCoverAtMost v ↔
    (pull (narrow G cl wide reps) (fun i : Fin vertices.length => vertices[i.val])).HasTriCoverAtMost v

theorem exactKernel (G : FinGraph n) (cl : Fin n → Bool)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false) : Nonempty (Exact G cl) := by
  classical
  let V := (List.finRange n).filter cl
  have ord : (List.finRange n).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simpa using lt
  have cv (x) : x ∈ V ↔ cl x = true := by simp [V]
  let Z := (List.finRange n).flatMap fun x => ((pairs V).filter fun e =>
    !cl x && cl e.1 && cl e.2 && decide (e.1 < e.2) && G.adj x e.1 && G.adj x e.2).map fun e => (x,e)
  have member (z : Fin n × Edge n) : z ∈ Z ↔ z.2 ∈ pairs V ∧ cl z.1 = false ∧
      cl z.2.1 = true ∧ cl z.2.2 = true ∧ z.2.1 < z.2.2 ∧
      G.adj z.1 z.2.1 = true ∧ G.adj z.1 z.2.2 = true := by
    obtain ⟨x,e⟩ := z
    simp [Z,and_assoc]
    grind
  obtain ⟨L,R,sub,ind,cover⟩ := representatives Z
  let P := L.map Prod.fst
  let T := R.map Prod.fst ++ P
  have eligible z (h : z ∈ L++R) := (member z).mp (sub h)
  have left z (h : z ∈ L) := eligible z (List.mem_append_left _ h)
  have right z (h : z ∈ R) := eligible z (List.mem_append_right _ h)
  have ⟨dl,dr,cross⟩ := List.pairwise_append.mp ind
  have legal z (hz : z ∈ R) : cl z.1 = false ∧ z.1 ∉ P ∧ G.adj z.1 z.2.1 = true ∧
      G.adj z.1 z.2.2 = true := by
    have ⟨_,cx,_,_,_,adj⟩ := right z hz
    refine ⟨cx,?_,adj⟩
    intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    exact (cross a ha z hz).1 eq
  have card : P.length + R.length ≤ chooseTwo V.length := by
    have nd : ((L++R).map Prod.snd).Nodup := List.pairwise_map.mpr (ind.imp fun h => h.2)
    have h := nd.length_le_of_subset (l₂ := pairs V) (fun z hz => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact (eligible a ha).1)
    simpa [P,pairs_length] using h
  have nd : T.Nodup := by
    have d : (P ++ R.map Prod.fst).Nodup := by
      simpa [P] using (show ((L++R).map Prod.fst).Nodup from List.pairwise_map.mpr (ind.imp fun h => h.1))
    exact (List.perm_append_comm (l₁ := P) (l₂ := R.map Prod.fst)).nodup_iff.mp d
  have outside x (h : x ∈ T) : cl x = false := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact (right z hz).2.1
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact (left z hz).2.1
  let W := (List.finRange n).filter fun x => cl x || T.contains x
  have kept x : x ∈ W ↔ cl x = true ∨ x ∈ T := by simp [W]
  have count := List.Nodup.length_le_of_subset (l₁ := W) ((List.nodup_finRange n).filter (fun x => cl x || T.contains x))
    (l₂ := V++T) (fun x hx => List.mem_append.mpr (((kept x).mp hx).imp_left ((cv x).mpr)))
  let H := narrow G cl P R
  have covered x a b (cx : cl x = false) (ca : cl a = true) (cb : cl b = true)
      (lt : a < b) (xa : G.adj x a = true) (xb : G.adj x b = true) :
      x ∈ P ∨ ∃ y, (y,(a,b)) ∈ R := by
    have ez := pair_mem (ord.filter cl) ((cv _).mpr ca) ((cv _).mpr cb) lt
    rcases cover (x,(a,b)) ((member _).mpr ⟨ez,cx,ca,cb,lt,xa,xb⟩) with h|h
    · exact .inl h
    · obtain ⟨⟨y,e⟩,hy,eq⟩ := List.mem_map.mp h
      change e = (a,b) at eq; subst e; exact .inr ⟨y,hy⟩
  have down := simBounds (narrowSim G cl P R dr legal complete hind covered)
  have up := simBounds (subsetSim (G := H) (H := G) (fun _ _ h => (Bool.and_eq_true_iff.mp h).1))
  have active (a b) (h : H.adj a b = true) : a ∈ W := by
    apply (kept _).mpr
    have allowA : allow cl P R a b = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
    by_cases ha : cl a = true
    · exact .inl ha
    by_cases hp : a ∈ P
    · exact .inr (List.mem_append_right _ hp)
    cases hr : R.lookup a with
    | none => simp [allow,ha,hp,hr] at allowA
    | some e => exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a,e),lookup_mem hr,rfl⟩))
  have completeCount : (V++T).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_finRange n).filter _,nd,fun a ha b hb eq => by
      subst b; exact Bool.noConfusion (((cv _).mp ha).symm.trans (outside a hb))⟩
  have count' := completeCount.length_le_of_subset (l₂ := W) (fun x hx => (kept _).mpr
    ((List.mem_append.mp hx).imp_left ((cv x).mp)))
  have sizeEq : W.length = V.length + P.length + R.length := by
    simp only [List.length_append,T,List.length_map] at count count'
    omega
  have ww := compact H W (ord.filter _) active
  have fwd := simBounds ww.1
  have rev := simBounds ww.2
  refine ⟨⟨P,R,nd,outside,?_,?_,covered,?_,?_,card,W,ord.filter _,kept,sizeEq,?_,?_,?_⟩⟩
  · intro z hz
    have ⟨_,_,a,b,lt,adj⟩ := right z hz
    exact ⟨lt,a,b,adj⟩
  · refine ⟨L,rfl,ind,fun z hz => ?_⟩
    have ⟨_,_,a,b,lt,adj⟩ := eligible z hz
    exact ⟨lt,a,b,adj⟩
  · rintro ⟨x,e⟩ hz b
    have ⟨cx,hp,xa,xb⟩ := legal _ hz
    have ⟨_,_,ca,cb,_,_⟩ := right _ hz
    have lk := lookup_of_mem dr hz
    dsimp only at cx hp xa xb ca cb
    constructor
    · intro h
      have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
      change allow cl P R x b = true at ok
      have ab : e.1 = b ∨ e.2 = b := by simpa [allow,cx,hp,lk] using ok
      exact ab.imp Eq.symm Eq.symm
    · rintro (rfl|rfl) <;> simp [narrow,allow,lk,ca,cb,xa,xb]
  · intro a b ha hb
    rcases ha with ha|ha <;> simp [narrow,allow,ha,hb]
  · change W.length ≤ V.length + chooseTwo V.length
    simp only [T,List.length_append,List.length_map] at count
    omega
  · intro v
    exact ⟨fun h => fwd.1 v (up.1 v h),fun h => down.1 v (rev.1 v h)⟩
  · intro v
    exact ⟨fun h => fwd.2 v (up.2 v h),fun h => down.2 v (rev.2 v h)⟩


def Exact.graph {G : FinGraph n} {cl : Fin n → Bool} (X : Exact G cl) :=
  pull (narrow G cl X.wide X.reps) (fun i : Fin X.vertices.length => X.vertices[i.val])

theorem Exact.split {G : FinGraph n} {cl : Fin n → Bool} (X : Exact G cl)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false) :
    X.graph.IsSplitCliqueAtMost ((List.finRange n).filter cl).length := by
  let f (i : Fin X.vertices.length) := X.vertices[i.val]
  have inc (i j : Fin X.vertices.length) (lt : i < j) : f i < f j :=
    List.pairwise_iff_getElem.mp X.ordered _ _ i.isLt j.isLt lt
  have inj (i j : Fin X.vertices.length) (h : f i = f j) : i = j := by
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · have := inc i j lt; omega
    · exact Fin.ext eq
    · have := inc j i gt; omega
  let L := (List.finRange X.vertices.length).filter (fun i => cl (f i))
  have all : (L.map f).Nodup := List.pairwise_map.mpr
    (((List.nodup_finRange X.vertices.length).filter (fun i => cl (f i))).imp
      (fun {i j} ne eq => ne (inj i j eq)))
  have sz := all.length_le_of_subset (l₂ := (List.finRange n).filter cl) (fun a ha => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hi).2⟩)
  refine ⟨fun i => cl (f i),by simpa [L] using sz,?_,?_⟩
  · intro i j ne ci cj
    exact (X.intact _ _ (.inl ci) cj).trans (complete _ _ (fun eq => ne (inj i j eq)) ci cj)
  · intro i j ci cj
    change (G.adj (f i) (f j) && _) = false
    simp [hind _ _ ci cj]

end TuzaSplit.Kernel
