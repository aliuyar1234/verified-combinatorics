import TuzaSplit.Elimination

namespace TuzaSplit.Pattern

abbrev Pair := Nat × Nat
abbrev Triple := Nat × Nat × Nat

structure State where
  size : Nat
  spokes : List Pair
  deriving Inhabited

def edge (k : Nat) (p : State) (i j : Nat) : Bool :=
  (i < k && j < k && i != j) || p.spokes.contains (i,j) || p.spokes.contains (j,i)

structure Real (k : Nat) (p : State) (G : FinGraph n) (cl : Fin n → Bool)
    (f : Nat → Fin n) : Prop where
  size : k ≤ p.size
  inj : ∀ i j, i < p.size → j < p.size → f i = f j → i = j
  span : ∀ x, cl x = true ↔ ∃ i, i < k ∧ f i = x
  bounded : ∀ e ∈ p.spokes, e.1 < p.size ∧ e.2 < p.size
  adj : ∀ i j, i < p.size → j < p.size → edge k p i j = true → G.adj (f i) (f j) = true

def Closed (k v : Nat) (p : State) : Prop :=
  ∀ n (G : FinGraph n) (cl : Fin n → Bool) (f : Nat → Fin n),
    (∀ x y, cl x = false → cl y = false → G.adj x y = false) →
    Real k p G cl f → G.TriPackingAtMost v → G.HasTriCoverAtMost (2*v)

def sides (t : Triple) : List Pair := [(t.1,t.2.1),(t.1,t.2.2),(t.2.1,t.2.2)]

def packingOK (k v : Nat) (p : State) (ts : List Triple) : Bool :=
  v < ts.length && ts.all (fun (a,b,c) =>
    a < b && b < c && c < p.size && edge k p a b && edge k p a c && edge k p b c) &&
  decide (ts.flatMap sides).Nodup

private def liftEdge (f : Nat → Fin n) (e : Pair) := EGP.key (f e.1) (f e.2)

private def liftTri (f : Nat → Fin n) (t : Triple) :=
  EGP.triple (f t.1) (EGP.key (f t.2.1) (f t.2.2))

private theorem lift_spec (f : Nat → Fin n) {a b c : Nat}
    (ab : f a ≠ f b) (bc : f b ≠ f c) (ac : f a ≠ f c) :
    let t := liftTri f (a,b,c)
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      ∀ e, e ∈ triEdges t ↔ e ∈ (sides (a,b,c)).map (liftEdge f) := by
  dsimp only [liftTri]
  cases h : decide (f b ≤ f c) with
  | true =>
    have le := of_decide_eq_true h
    have eq : EGP.key (f b) (f c) = (f b,f c) := by simp [EGP.key,le]
    rw [eq]
    have ⟨u,w,s⟩ := EGP.triple_spec (v := f a) (e := (f b,f c)) (by dsimp; omega) ab ac
    exact ⟨u,w,fun e => by rw [s]; simp [sides,liftEdge,eq]; grind⟩
  | false =>
    have lt : f c < f b := by have := of_decide_eq_false h; omega
    have eq : EGP.key (f b) (f c) = (f c,f b) := by simp [EGP.key,show ¬f b ≤ f c by omega]
    rw [eq]
    have ⟨u,w,s⟩ := EGP.triple_spec (v := f a) (e := (f c,f b)) lt ac ab
    exact ⟨u,w,fun e => by rw [s]; simp [sides,liftEdge,eq]; grind⟩

theorem closePacking (ok : packingOK k v p ts = true) : Closed k v p := by
  intro n G cl f hind frame hv
  simp only [packingOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨count,good⟩,nd⟩ := ok
  have info {t} (ht : t ∈ ts) := good t ht
  have sorted {t} (ht : t ∈ ts) {e} (he : e ∈ sides t) :
      e.1 < e.2 ∧ e.2 < p.size := by
    have g := info ht
    rcases t with ⟨a,b,c⟩
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> dsimp at * <;> omega
  have spec {t} (ht : t ∈ ts) :
      (liftTri f t).1 < (liftTri f t).2.1 ∧ (liftTri f t).2.1 < (liftTri f t).2.2 ∧
      ∀ e, e ∈ triEdges (liftTri f t) ↔ e ∈ (sides t).map (liftEdge f) := by
    obtain ⟨i,j,l⟩ := t
    have ⟨⟨⟨⟨⟨ij,jl⟩,lim⟩,_⟩,_⟩,_⟩ := info ht
    change i < j at ij
    change j < l at jl
    change l < p.size at lim
    exact lift_spec f (a := i) (b := j) (c := l)
      (fun h => by have := frame.inj i j (by omega) (by omega) h; omega)
      (fun h => by have := frame.inj j l (by omega) lim h; omega)
      (fun h => by have := frame.inj i l (by omega) lim h; omega)
  have valid : ∀ t ∈ ts, G.IsTri (liftTri f t) := by
    intro t ht
    have ⟨ab,bc,keys⟩ := spec ht
    have on (e) (he : e ∈ triEdges (liftTri f t)) : G.adj e.1 e.2 = true := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((keys _).mp he)
      have sz := sorted ht hz
      have adj : edge k p z.1 z.2 = true := by
        have g := info ht
        simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl <;> grind
      have h := frame.adj _ _ (by omega) sz.2 adj
      rcases EGP.key_cases (f z.1) (f z.2) with eq|eq <;> simp [liftEdge,eq,G.symm (f z.2) (f z.1),h]
    let u := liftTri f t
    exact ⟨ab,bc,on (u.1,u.2.1) (by simp [u,triEdges]),on (u.2.1,u.2.2) (by simp [u,triEdges]),on (u.1,u.2.2) (by simp [u,triEdges])⟩
  have dis : (ts.map (liftTri f)).Pairwise TriEdgeDisjoint := by
    apply List.pairwise_map.mpr
    have cross := (List.pairwise_flatMap.mp (show (ts.flatMap sides).Nodup by simpa using nd)).2
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt e he he'
    have h₁ := List.getElem_mem (l := ts) hi
    have h₂ := List.getElem_mem (l := ts) hj
    obtain ⟨z,hz,ez⟩ := List.mem_map.mp (((spec h₁).2.2 _).mp he)
    obtain ⟨w,hw,ew⟩ := List.mem_map.mp (((spec h₂).2.2 _).mp he')
    have ne := List.pairwise_iff_getElem.mp cross i j hi hj lt z hz w hw
    have hz' := sorted h₁ hz
    have hw' := sorted h₂ hw
    have eq := ez.trans ew.symm
    dsimp [liftEdge] at eq
    rcases EGP.key_cases (f z.1) (f z.2) with e₁|e₁ <;>
      rcases EGP.key_cases (f w.1) (f w.2) with e₂|e₂ <;> rw [e₁,e₂] at eq
    all_goals
      have ea := congrArg Prod.fst eq
      dsimp only at ea
      have a := frame.inj _ _ (by omega) (by omega) ea
      have eb := congrArg Prod.snd eq
      dsimp only at eb
      have b := frame.inj _ _ (by omega) (by omega) eb
      first | exact ne (Prod.ext a b) | exact ne (Prod.ext b a) | omega
  have h := packing_length_le G _ (fun _ h => by obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h; exact valid t ht) dis hv
  simp at h
  omega


def grow (p : State) (i j c : Nat) : State :=
  ⟨max p.size (c+1),(i,c)::(j,c)::p.spokes⟩

def bought (C : List Pair) (i j : Nat) : Bool :=
  C.contains (i,j) || C.contains (j,i)

private theorem key_adj (G : FinGraph n) (a b : Fin n) :
    G.adj (EGP.key a b).1 (EGP.key a b).2 = G.adj a b := by
  rcases EGP.key_cases a b with h|h <;> rw [h]
  exact G.symm _ _

theorem grow_real {G : FinGraph n} {cl : Fin n → Bool} {f : Nat → Fin n} (h : Real k p G cl f) (i j : Nat) (hi : i < k) (hj : j < k)
    (x : Fin n) (xa : G.adj (f i) x = true) (xb : G.adj (f j) x = true) :
    ∃ c g, c ≤ p.size ∧ Real k (grow p i j c) G cl g ∧ g c = x ∧
      ∀ l, l < p.size → g l = f l := by
  let c := if ex : ∃ l, l < p.size ∧ f l = x then ex.choose else p.size
  have lim : c ≤ p.size := by
    dsimp [c]; split <;> rename_i he
    · exact Nat.le_of_lt he.choose_spec.1
    · exact Nat.le_refl _
  have old : c < p.size → f c = x := by
    dsimp [c]; split <;> rename_i he
    · exact fun _ => he.choose_spec.2
    · omega
  have fresh : c = p.size → ∀ l, l < p.size → f l ≠ x := by
    dsimp [c]; split <;> rename_i he
    · have := he.choose_spec.1; omega
    · exact fun _ l hl eq => he ⟨l,hl,eq⟩
  let g := fun l => if l < p.size then f l else x
  have agree (l) (hl : l < p.size) : g l = f l := by simp [g,hl]
  have gx : g c = x := by dsimp [g]; split <;> grind
  have ks := h.size
  refine ⟨c,g,lim,⟨by simp [grow]; omega,?_,?_,?_,?_⟩,gx,agree⟩
  · intro a b ha hb eq
    simp only [grow] at ha hb
    by_cases aold : a < p.size <;> by_cases bold : b < p.size
    · exact h.inj a b aold bold (by rwa [agree _ aold,agree _ bold] at eq)
    · have cb : c = p.size := by omega
      simp [g,aold,bold] at eq
      exact False.elim (fresh cb a aold eq)
    · have ca : c = p.size := by omega
      simp [g,aold,bold] at eq
      exact False.elim (fresh ca b bold eq.symm)
    · omega
  · intro y
    rw [h.span]
    exact exists_congr fun a => and_congr_right fun ha => by rw [agree _ (by omega)]
  · intro e he
    simp only [grow,List.mem_cons] at he ⊢
    rcases he with rfl|rfl|he <;> first | dsimp; omega | have := h.bounded e he; omega
  · intro a b ha hb adj
    have base (i j) (hi : i < p.size) (hj : j < p.size) (e : edge k p i j = true) :
        G.adj (g i) (g j) = true := by rw [agree _ hi,agree _ hj]; exact h.adj _ _ hi hj e
    have newA : G.adj (g i) (g c) = true := by rw [gx,agree _ (by omega)]; exact xa
    have newB : G.adj (g j) (g c) = true := by rw [gx,agree _ (by omega)]; exact xb
    simp [edge,grow,Bool.or_eq_true] at adj
    rcases adj with ((⟨⟨ak,bk⟩,ne⟩|ab|ab|ab)|ba|ba|ba)
    · exact base _ _ (by omega) (by omega) (by simp [edge,ak,bk,ne])
    all_goals first
      | obtain ⟨rfl,rfl⟩ := ab; assumption
      | obtain ⟨rfl,rfl⟩ := ba; rw [G.symm]; assumption
      | have sz := h.bounded _ ab; exact base _ _ sz.1 sz.2 (by simp [edge,ab])
      | have sz := h.bounded _ ba; exact base _ _ sz.2 sz.1 (by simp [edge,ba])

/-- A cover that fails exposes two more spokes, possibly at a previously unnamed center. -/
theorem closeCover (C : List Pair) (bounds : ∀ e ∈ C, e.1 < p.size ∧ e.2 < p.size) (cost : C.length ≤ 2*v)
    (next : ∀ i j c, i < k → j < k → i ≠ j → c ≤ p.size → i ≠ c → j ≠ c →
      bought C i j = false → bought C i c = false → bought C j c = false →
      Closed k v (grow p i j c)) : Closed k v p := by
  intro n G cl f hind model hv
  classical
  let lifted := (C.map (liftEdge f)).filter (fun e => G.adj e.1 e.2)
  by_cases cover : ∀ t, G.IsTri t → ∃ e ∈ lifted, HitsTri e t
  · exact ⟨lifted,Nat.le_trans (by simpa [lifted] using
      (List.length_filter_le (fun e : Edge n => G.adj e.1 e.2) (C.map (liftEdge f)))) cost,
      fun e he => (List.mem_filter.mp he).2,cover⟩
  obtain ⟨t,hm⟩ := Classical.not_forall.mp cover
  have ⟨ht,miss⟩ := Classical.not_imp.mp hm
  have repr : ∃ x a b, t = EGP.triple x (a,b) ∧ cl a = true ∧ cl b = true ∧
      a < b ∧ x ≠ a ∧ x ≠ b ∧ G.adj x a = true ∧ G.adj x b = true := by
    rcases tri_classify G cl hind t ht with all|⟨x,⟨a,b⟩,rfl,hx,ha,hb,lt,xa,xb⟩
    · have ab : t.1 < t.2.1 := ht.1
      have bc : t.2.1 < t.2.2 := ht.2.1
      exact ⟨t.1,t.2.1,t.2.2,by simp [EGP.triple,ab],all.2.1,all.2.2,bc,
        Fin.ne_of_lt ab,Fin.ne_of_lt (Nat.lt_trans ab bc),ht.2.2.1,ht.2.2.2.2⟩
    · exact ⟨x,a,b,rfl,ha,hb,lt,by grind,by grind,xa,xb⟩
  obtain ⟨x,a,b,rfl,ha,hb,ab,xa,xb,adjA,adjB⟩ := repr
  obtain ⟨i,hi,rfl⟩ := (model.span _).mp ha
  obtain ⟨j,hj,rfl⟩ := (model.span _).mp hb
  obtain ⟨c,g,hc,model',gx,agree⟩ := grow_real model i j hi hj x
    ((G.symm _ _).trans adjA) ((G.symm _ _).trans adjB)
  have ks := model.size
  have gi := agree i (by omega)
  have gj := agree j (by omega)
  have keys := (EGP.triple_spec (e := (f i,f j)) ab xa xb).2.2
  have no (u w : Nat) (hit : liftEdge g (u,w) ∈ triEdges (EGP.triple x (f i,f j)))
      (adj : G.adj (g u) (g w) = true) : bought C u w = false := by
    cases hbuy : bought C u w with
    | false => rfl
    | true =>
      exfalso
      apply miss
      have hmem : (u,w) ∈ C ∨ (w,u) ∈ C := by simpa [bought] using hbuy
      have raw : liftEdge g (u,w) ∈ C.map (liftEdge f) := by
        rcases hmem with hh|hh
        · have h := bounds _ hh
          exact List.mem_map.mpr ⟨_,hh,by simp [liftEdge,agree u h.1,agree w h.2]⟩
        · have h := bounds _ hh
          exact List.mem_map.mpr ⟨_,hh,by simp [liftEdge,agree u h.2,agree w h.1,EGP.key_comm (f w)]⟩
      exact ⟨_,List.mem_filter.mpr ⟨raw,(key_adj G _ _).trans adj⟩,.inl hit⟩
  have ij : i ≠ j := by rintro rfl; exact Nat.lt_irrefl _ ab
  have ic : i ≠ c := by rintro rfl; exact xa (gx.symm.trans gi)
  have jc : j ≠ c := by rintro rfl; exact xb (gx.symm.trans gj)
  apply next i j c hi hj ij hc ic jc _ _ _ n G cl g hind model' hv
  · apply no
    · apply (keys _).mpr; left; simp [liftEdge,gi,gj,EGP.key,show f i ≤ f j by omega]
    · rw [gi,gj]
      exact model.adj i j (by omega) (by omega) (by simp [edge,hi,hj,ij])
  · apply no
    · apply (keys _).mpr; right; left; simp [liftEdge,gi,gx,EGP.key_comm]
    · rw [gi,gx,G.symm]; exact adjA
  · apply no
    · apply (keys _).mpr; right; right; simp [liftEdge,gj,gx,EGP.key_comm]
    · rw [gj,gx,G.symm]; exact adjB


def index (w : List Nat) (i : Nat) := w[i]?.getD 0

def mapOK (k : Nat) (p q : State) (w : List Nat) : Bool :=
  w.length == q.size && decide w.Nodup && k ≤ q.size &&
  w.all (· < p.size) &&
  (List.range k).all (fun i => index w i < k && (w.take k).contains i) &&
  q.spokes.all (fun (i,j) => i < q.size && j < q.size && edge k p (index w i) (index w j))

theorem transport (ok : mapOK k p q w = true) (done_ : Closed k v q) : Closed k v p := by
  intro n G cl f hind frame hv
  simp only [mapOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨len,nd⟩,kq⟩,bound⟩,cliq⟩,sp⟩ := ok
  have ix (i) (h : i < q.size) : index w i = w[i]'(by omega) := by simp [index,show i < w.length by omega]
  have small (i) (hi : i < q.size) : index w i < p.size := by rw [ix _ hi]; exact bound _ (List.getElem_mem ..)
  have inj (i j) (hi : i < q.size) (hj : j < q.size) (eq : index w i = index w j) : i = j := by
    rw [ix _ hi,ix _ hj] at eq
    rcases Nat.lt_trichotomy i j with lt|same|gt
    · exact False.elim ((List.pairwise_iff_getElem.mp nd i j (by omega) (by omega) lt) eq)
    · exact same
    · exact False.elim ((List.pairwise_iff_getElem.mp nd j i (by omega) (by omega) gt) eq.symm)
  apply done_ n G cl (fun i => f (index w i)) hind _ hv
  refine ⟨kq,fun i j hi hj eq => inj i j hi hj (frame.inj _ _ (small _ hi) (small _ hj) eq),?_,?_,?_⟩
  · intro x
    rw [frame.span]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (cliq i hi).2
      have jk : j < k := by simp at hj; omega
      exact ⟨j,jk,congrArg f (by simpa [ix j (by omega),List.getElem_take] using eq)⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_,(cliq j hj).1,rfl⟩
  · rintro ⟨a,b⟩ h
    exact (sp _ h).1
  · intro i j hi hj e
    simp only [edge,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,
      List.contains_iff_mem] at e
    rcases e with (⟨⟨ik,jk⟩,ne⟩|h)|h
    · apply frame.adj _ _ (small i hi) (small j hj)
      have diff : index w i ≠ index w j := fun eq => ne (inj i j hi hj eq)
      simp [edge,(cliq _ ik).1,(cliq _ jk).1,diff]
    · exact frame.adj _ _ (small i hi) (small j hj) (sp _ h).2
    · rw [G.symm]
      exact frame.adj _ _ (small j hj) (small i hi) (sp _ h).2

structure Reply (k v : Nat) where
  i : Nat
  j : Nat
  c : Nat
  child : State
  labels : List Nat
  win : Closed k v child

def repliesOK (k v : Nat) (p : State) (C : List Pair) (rs : List (Reply k v)) : Bool :=
  C.length ≤ 2*v && C.all (fun (i,j) => i < p.size && j < p.size) &&
  rs.all (fun r => mapOK k (grow p r.i r.j r.c) r.child r.labels) &&
  (List.range k).all (fun i => (List.range k).all (fun j => i == j || bought C i j ||
    (List.range (p.size+1)).all (fun c => i == c || j == c || bought C i c || bought C j c ||
      rs.any (fun r => r.c == c && ((r.i == i && r.j == j) || (r.i == j && r.j == i))))))

private theorem flipGrow (h : Closed k v (grow p j i c)) : Closed k v (grow p i j c) := by
  intro n G cl f hind frame hv
  apply h n G cl f hind _ hv
  refine ⟨frame.size,frame.inj,frame.span,?_,?_⟩
  · intro e he
    apply frame.bounded e
    simpa [grow, or_left_comm,or_comm,or_assoc] using he
  · intro a b ha hb e
    apply frame.adj a b ha hb
    simpa [grow,edge,Bool.or_left_comm,Bool.or_comm,Bool.or_assoc] using e

theorem closeReplies (h : repliesOK k v p C rs = true) : Closed k v p := by
  simp only [repliesOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨cost,bound⟩,maps⟩,cases⟩ := h
  apply closeCover C (fun ⟨_,_⟩ he => bound _ he) cost
  intro i j c hi hj ij hc ic jc m₁ m₂ m₃
  have miss := cases i hi j hj
  simp [ij,m₁,List.all_eq_true] at miss
  have found := miss c (by omega)
  simp [ic,jc,m₂,m₃] at found
  obtain ⟨r,hr,rc,orient⟩ := found
  have closed : Closed k v (grow p r.i r.j r.c) := transport (maps _ hr) r.win
  rw [rc] at closed
  rcases orient with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at closed
  · exact closed
  · exact flipGrow closed

def root (k : Nat) : State := ⟨k,[]⟩

theorem rootSound (G : FinGraph n) (cl : Fin n → Bool) (v : Nat)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false)
    (hv : G.TriPackingAtMost v)
    (win : let k := ((List.finRange n).filter cl).length; Closed k v (root k)) :
    G.HasTriCoverAtMost (2*v) := by
  cases n with
  | zero => exact ⟨[],by simp,by simp,fun t => Fin.elim0 t.1⟩
  | succ n =>
    let xs := (List.finRange (n+1)).filter cl
    let f (i : Nat) := xs[i]?.getD 0
    have ix (i) (h : i < xs.length) : f i = xs[i] := by simp [f,h]
    have col (i) (h : i < xs.length) : cl (f i) = true := by
      rw [ix i h]; exact (List.mem_filter.mp (List.getElem_mem (l := xs) h)).2
    have nd := (List.nodup_finRange (n+1)).filter cl
    have inj (i j) (hi : i < xs.length) (hj : j < xs.length) (eq : f i = f j) : i = j := by
      rw [ix _ hi,ix _ hj] at eq
      rcases Nat.lt_trichotomy i j with lt|same|gt
      · exact False.elim ((List.pairwise_iff_getElem.mp nd i j hi hj lt) eq)
      · exact same
      · exact False.elim ((List.pairwise_iff_getElem.mp nd j i hj hi gt) eq.symm)
    apply win (n+1) G cl f hind _ hv
    refine ⟨Nat.le_refl _,inj,?_,by simp [root],?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (show x ∈ xs from
          List.mem_filter.mpr ⟨List.mem_finRange x,hx⟩)
        exact ⟨i,hi,(ix i hi).trans eq⟩
      · rintro ⟨i,hi,rfl⟩
        exact col i hi
    · intro i j hi hj e
      have ne : i ≠ j := by intro eq; subst j; simp [edge,root] at e
      exact complete _ _ (fun eq => ne (inj i j hi hj eq)) (col i hi) (col j hj)

end TuzaSplit.Pattern
