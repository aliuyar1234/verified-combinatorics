import ErdosGyarfas.PatternTree

namespace ErdosGyarfas.RowForcing

open ForcingTree PatternTree

/-- All pairs among the old vertices are decided. Only the newest vertex has
a partially known neighborhood. The graph being modeled can have any order. -/
structure Layout where
  rows : List (List Nat)
  yes : Nat
  no : Nat
  deriving DecidableEq

abbrev Layout.last (s : Layout) := s.rows.length
abbrev Layout.size (s : Layout) := s.last+1
private def one (i : Nat) := 1 <<< i
private def low (n : Nat) := one n - 1
private def mask (xs : List Nat) := xs.foldr (fun i m => one i ||| m) 0

private theorem one_eq (i : Nat) : one i = 2^i := by simp [one,Nat.shiftLeft_eq]
private theorem mask_at (xs : List Nat) (i : Nat) : (mask xs).testBit i = decide (i ∈ xs) := by
  induction xs with
  | nil => simp [mask]
  | cons a xs ih =>
    change (one a ||| mask xs).testBit i = _
    simp [one_eq,Nat.testBit_two_pow,ih,eq_comm]

def posRow (s : Layout) (x : Nat) :=
  if x = s.last then s.yes % one s.last else
    mask s.rows[x]! % one s.last ||| (if s.yes.testBit x then one s.last else 0)

def knownRow (s : Layout) (x : Nat) :=
  if x = s.last then (s.yes ||| s.no) % one s.last ||| one s.last else
  low s.last ||| (if (s.yes ||| s.no).testBit x then one s.last else 0)

structure Realizes {n} (G : FinGraph n) (s : Layout) (f : Nat → Fin n) : Prop where
  inj : ∀ i j, i < s.size → j < s.size → f i = f j → i = j
  old : ∀ i j, i < s.last → j < s.last → G.adj (f i) (f j) = decide (j ∈ s.rows[i]!)
  yes : ∀ i, i < s.last → s.yes.testBit i = true → G.adj (f s.last) (f i) = true
  no : ∀ i, i < s.last → s.no.testBit i = true → G.adj (f s.last) (f i) = false

private theorem Realizes.row {n G s f} (m : @Realizes n G s f) {x y}
    (hx : x < s.size) (hy : y < s.size) (known : (knownRow s x).testBit y = true) :
    G.adj (f x) (f y) = (posRow s x).testBit y := by
  by_cases ex : x = s.last
  · subst x
    by_cases ey : y = s.last
    · subst y; simp [posRow,one_eq,G.loopless]
    · have ly : y < s.last := by dsimp [Layout.size] at hy; omega
      have se : s.last ≠ y := Ne.symm ey
      simp [knownRow,one_eq,ly,se] at known
      simp [posRow,one_eq,ly]
      cases ep : s.yes.testBit y with
      | true => exact m.yes y ly ep
      | false => exact m.no y ly (by simpa [ep] using known)
  · have lx : x < s.last := by dsimp [Layout.size] at hx; omega
    by_cases ey : y = s.last
    · subst y
      rw [G.symm]
      cases ep : s.yes.testBit x with
      | true => simpa [posRow,ex,one_eq,ep] using m.yes x lx ep
      | false =>
        have hn : s.no.testBit x = true := by
          cases en : s.no.testBit x <;> simp [knownRow,ex,one_eq,low,ep,en] at *
        simpa [posRow,ex,one_eq,ep] using m.no x lx hn
    · have ly : y < s.last := by dsimp [Layout.size] at hy; omega
      cases ep : s.yes.testBit x <;>
        simpa [posRow,ex,one_eq,Nat.testBit_two_pow,Ne.symm ey,ep,ly,mask_at] using m.old x y lx ly

def Layout.set (s : Layout) (j : Nat) (v : Bool) : Layout :=
  if v then {s with yes := s.yes ||| one j} else {s with no := s.no ||| one j}

private theorem Realizes.set {n G s f} (m : @Realizes n G s f) {j v}
    (edge : G.adj (f s.last) (f j) = v) : Realizes G (s.set j v) f := by
  cases v with
  | false =>
    refine ⟨m.inj,m.old,m.yes,?_⟩
    intro i hi hh
    change (s.no ||| one j).testBit i = true at hh
    simp [one_eq,Nat.testBit_two_pow] at hh
    rcases hh with old | rfl
    · exact m.no i hi old
    · exact edge
  | true =>
    refine ⟨m.inj,m.old,?_,m.no⟩
    intro i hi hh
    change (s.yes ||| one j).testBit i = true at hh
    simp [one_eq,Nat.testBit_two_pow] at hh
    rcases hh with old | rfl
    · exact m.yes i hi old
    · exact edge

private def full (s : Layout) := (s.yes ||| s.no) &&& low s.last == low s.last

private theorem full_at {s i} (h : full s = true) (hi : i < s.last) :
    s.yes.testBit i = true ∨ s.no.testBit i = true := by
  have eq : (s.yes ||| s.no) &&& low s.last = low s.last := beq_iff_eq.mp h
  have bits := congrArg (fun m => Nat.testBit m i) eq
  simpa [low,one_eq,hi] using bits

private def neighbors (s : Layout) (u : Nat) :=
  (List.range s.size).filter fun j => (posRow s u).testBit j

private def fullRows (s : Layout) :=
  (s.rows.zipIdx.map fun (row,i) =>
    (row.filter (· < s.last)) ++ if s.yes.testBit i then [s.last] else []) ++
  [(List.range s.last).filter (fun i => s.yes.testBit i)]

def Layout.grow (s : Layout) (u : Nat) := Layout.mk (fullRows s) (one u) 0

private theorem growSize (s : Layout) (u : Nat) : (s.grow u).last = s.size := by
  simp [Layout.grow,Layout.last,Layout.size,fullRows]

private theorem fullRows_mem {s i j} (hi : i < s.size) (hj : j < s.size) :
    j ∈ (fullRows s)[i]! ↔ (posRow s i).testBit j = true := by
  by_cases eq : i = s.last
  · subst i
    simp [fullRows,Layout.last,posRow,one_eq]
  · have lt : i < s.last := by dsimp [Layout.size] at hi; omega
    have sel : (fullRows s)[i]! = (s.rows[i]!.filter (· < s.last)) ++
        (if s.yes.testBit i then [s.last] else []) := by
      have b : i < (fullRows s).length := by simp [fullRows,Layout.last] at *; omega
      rw [getElem!_pos (fullRows s) i b,getElem!_pos s.rows i lt]
      unfold fullRows at b ⊢
      erw [List.getElem_append_left (by simpa only [List.length_map,List.length_zipIdx] using lt)]
      simp
    rw [sel]
    by_cases jl : j = s.last
    · subst j; cases h : s.yes.testBit i <;> simp [posRow,eq,h,one_eq]
    · have lj : j < s.last := by dsimp [Layout.size] at hj; omega
      cases h : s.yes.testBit i <;>
        simp [posRow,eq,h,one_eq,mask_at,jl,Ne.symm jl,lj]

private theorem knownFull {s x y} (complete : full s = true) (hx : x < s.size) (hy : y < s.size) :
    (knownRow s x).testBit y = true := by
  by_cases xx : x = s.last <;> by_cases yy : y = s.last
  · simp [knownRow,xx,yy,one_eq]
  · have ly : y < s.last := by dsimp [Layout.size] at hy; omega
    simp [knownRow,xx,one_eq,ly,full_at complete ly]
  · have lx : x < s.last := by dsimp [Layout.size] at hx; omega
    simp [knownRow,xx,yy,low,one_eq,full_at complete lx]
  · have ly : y < s.last := by dsimp [Layout.size] at hy; omega
    simp [knownRow,xx,low,one_eq,ly]

private theorem Realizes.grow {n G s f} (m : @Realizes n G s f) {u}
    (md : G.MinDegAtLeast 3) (hu : u < s.size) (complete : full s = true)
    (few : (neighbors s u).length ≤ 2) : ∃ f', Realizes G (s.grow u) f' := by
  obtain ⟨w,e,apart⟩ := Local.neighborOutside (G := G) (f u) ((neighbors s u).map f)
    (by rw [List.length_map]; have := md (f u); omega)
  have fresh (j : Nat) (hj : j < s.size) : f j ≠ w := by
    intro eq
    apply apart
    refine List.mem_map.mpr ⟨j,?_,eq⟩
    have bit := m.row hu hj (knownFull complete hu hj)
    have hw : (posRow s u).testBit j = true := bit.symm.trans (eq ▸ e)
    simp [neighbors,hj,hw]
  let f' (j : Nat) := if j = s.size then w else f j
  refine ⟨f',?_,?_,?_,?_⟩
  · intro i j hi hj eq
    change i < (s.grow u).last+1 at hi
    change j < (s.grow u).last+1 at hj
    rw [growSize] at hi hj
    by_cases a : i = s.size <;> by_cases b : j = s.size <;> simp [f',a,b] at eq ⊢
    · exact False.elim (fresh j (by omega) eq.symm)
    · exact False.elim (fresh i (by omega) eq)
    · exact m.inj i j (by omega) (by omega) eq
  · intro i j hi hj
    rw [growSize] at hi hj
    have actual := m.row hi hj (knownFull complete hi hj)
    change G.adj (f' i) (f' j) = decide (j ∈ (fullRows s)[i]!)
    apply Bool.eq_iff_iff.mpr
    simp only [f',ite_eq_right (Nat.ne_of_lt hi),ite_eq_right (Nat.ne_of_lt hj),actual,decide_eq_true_eq]
    exact (fullRows_mem hi hj).symm
  · intro i hi h
    have eq : u = i := by simpa [Layout.grow,one_eq,Nat.testBit_two_pow] using h
    subst i
    simpa [growSize,f',Nat.ne_of_lt hu] using Local.reverse e
  · simp [Layout.grow]

private def names (s : Layout) (p : List Nat) := (p.all (· < s.size) = true) ∧ p.Nodup
private instance (s p) : Decidable (names s p) := by unfold names; infer_instance

private theorem bound {s p} (h : names s p) {i} (hi : i < p.length) : p[i]! < s.size := by
  simpa [hi] using of_decide_eq_true (List.all_eq_true.mp h.1 _ (List.getElem_mem hi))

private def rowMatches (s : Layout) (x domain wanted : Nat) :=
  (posRow s x &&& domain == wanted) && (knownRow s x &&& domain == domain)

private theorem Realizes.matches {n G s f} (m : @Realizes n G s f)
    {x y dom wanted} (hx : x < s.size) (hy : y < s.size)
    (member : dom.testBit y = true) (ok : rowMatches s x dom wanted = true) :
    G.adj (f x) (f y) = wanted.testBit y := by
  obtain ⟨pe,ke⟩ := Bool.and_eq_true_iff.mp ok
  have pos := congrArg (fun z : Nat => z.testBit y) (beq_iff_eq.mp pe)
  have known := congrArg (fun z : Nat => z.testBit y) (beq_iff_eq.mp ke)
  exact (m.row hx hy (by simpa [member] using known)).trans (by simpa [member] using pos)

private def mapped (p ids : List Nat) (limit : Nat) :=
  (ids.filter (· < limit)).map fun i => p[i]!

private theorem mapped_mem {p ids : List Nat} (distinct : p.Nodup) {limit j}
    (le : limit ≤ p.length) (hj : j < limit) :
    p[j]! ∈ mapped p ids limit ↔ j ∈ ids := by
  constructor
  · intro h
    obtain ⟨i,member,eq⟩ := List.mem_map.mp h
    obtain ⟨hi,b⟩ := List.mem_filter.mp member
    have bi : i < limit := of_decide_eq_true b
    have li : i < p.length := Nat.lt_of_lt_of_le bi le
    have lj : j < p.length := Nat.lt_of_lt_of_le hj le
    have same : i = j := distinct.getElem_inj.mp (by simpa [li,lj] using eq)
    exact same ▸ hi
  · intro mem
    exact List.mem_map.mpr ⟨j,by simp [mem,hj],rfl⟩

private def boundary (s : Layout) (x y : Nat) (v : Bool) :=
  (knownRow s x).testBit y && ((posRow s x).testBit y == v)

private theorem Realizes.boundary {n G s f} (m : @Realizes n G s f) {x y v}
    (hx : x < s.size) (hy : y < s.size) (ok : boundary s x y v = true) :
    G.adj (f x) (f y) = v := by
  obtain ⟨known,pos⟩ := Bool.and_eq_true_iff.mp ok
  exact (m.row hx hy known).trans (beq_iff_eq.mp pos)

def fits (small big : Layout) (p : List Nat) :=
  decide (p.length = small.size ∧ names big p) &&
  let domain := mask (p.take small.last)
  (List.range small.last).all fun i =>
    rowMatches big p[i]! domain (mask (mapped p small.rows[i]! small.last)) &&
    (!small.yes.testBit i || boundary big p[small.last]! p[i]! true) &&
    (!small.no.testBit i || boundary big p[small.last]! p[i]! false)

private theorem Realizes.fit {n G big f} (m : @Realizes n G big f) {small p}
    (ok : fits small big p = true) : Realizes G small (fun i => f p[i]!) := by
  obtain ⟨head,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨len,ns⟩ := of_decide_eq_true head
  have br (i : Nat) (h : i < small.size) : p[i]! < big.size := bound ns (len ▸ h)
  have bl : small.last < small.size := Nat.lt_succ_self _
  have checks (i : Nat) (hi : i < small.last) := List.all_eq_true.mp rows i (List.mem_range.mpr hi)
  constructor
  · intro i j hi hj eq
    have same := m.inj _ _ (br i hi) (br j hj) eq
    have li := len ▸ hi
    have lj := len ▸ hj
    exact ns.2.getElem_inj.mp (by simpa [show i < p.length from li,show j < p.length from lj] using same)
  · intro i j hi hj
    have hit : p[j]! ∈ p.take small.last := by
      have bj : j < p.length := len ▸ Nat.lt_trans hj bl
      have hj' : j < (p.take small.last).length := by rw [List.length_take]; omega
      simpa [bj] using List.getElem_mem (l := p.take small.last) (n := j) hj'
    have matched := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checks i hi)).1 |>.1
    have actual := m.matches (br i (Nat.lt_trans hi bl)) (br j (Nat.lt_trans hj bl))
      (show (mask (p.take small.last)).testBit p[j]! = true by rw [mask_at]; exact decide_eq_true hit) matched
    rw [mask_at] at actual
    apply actual.trans
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact mapped_mem ns.2 (by omega) hj
  · intro i hi yes
    have agrees := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checks i hi)).1).2
    exact m.boundary (br _ bl) (br i (Nat.lt_trans hi bl)) (by simpa [yes] using agrees)
  · intro i hi no
    have agrees := (Bool.and_eq_true_iff.mp (checks i hi)).2
    exact m.boundary (br _ bl) (br i (Nat.lt_trans hi bl)) (by simpa [no] using agrees)

private def pathNeighbors (l i : Nat) :=
  (if 0 < i then [i-1] else []) ++ (if i+1 < l then [i+1] else [])

private theorem pathNeighbor_mem {l i j} (hi : i < l) (hj : j < l) :
    j ∈ pathNeighbors l i ↔ i+1=j ∨ j+1=i := by
  unfold pathNeighbors
  split <;> split <;> simp_all <;> omega

private def pathCheck (k : Nat) (s : Layout) (p : List Nat) :=
  decide (p.length = k ∧ names s p) &&
  let domain := mask p
  (List.range p.length).all fun i =>
    rowMatches s p[i]! domain (mask (mapped p (pathNeighbors p.length i) p.length))

private theorem pathSound {n G s f} (m : @Realizes n G s f) {k p}
    (ok : pathCheck k s p = true) : G.HasInducedPath k := by
  obtain ⟨start,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rfl,ns⟩ := of_decide_eq_true start
  refine ⟨fun i => f p[i.val]!,?_,?_⟩
  · intro i j eq
    have same := m.inj _ _ (bound ns i.isLt) (bound ns j.isLt) eq
    exact Fin.ext (ns.2.getElem_inj.mp (by simpa [i.isLt,j.isLt] using same))
  · intro i j
    have actual := m.matches (bound ns i.isLt) (bound ns j.isLt)
      (show (mask p).testBit p[j.val]! = true by simp [mask_at])
      (List.all_eq_true.mp rows i.val (List.mem_range.mpr i.isLt))
    rw [actual,mask_at,decide_eq_true_eq,mapped_mem ns.2 (Nat.le_refl _) j.isLt]
    exact pathNeighbor_mem i.isLt j.isLt

private def edge (s : Layout) (a b : Nat) :=
  if a = s.last then b != s.last && s.yes.testBit b
  else if b = s.last then s.yes.testBit a else s.rows[a]!.contains b

private theorem Realizes.edge {n G s f} (m : @Realizes n G s f) {a b}
    (ha : a < s.size) (hb : b < s.size) (ok : edge s a b = true) : G.adj (f a) (f b) = true := by
  unfold RowForcing.edge at ok
  by_cases ea : a = s.last
  · subst a
    have both : b ≠ s.last ∧ s.yes.testBit b = true := by simpa  using ok
    obtain ⟨ne,yes⟩ := both
    have lt : b < s.last := by dsimp [Layout.size] at hb; omega
    exact m.yes b lt yes
  · have la : a < s.last := by dsimp [Layout.size] at ha; omega
    by_cases eb : b = s.last
    · subst b
      exact Local.reverse (m.yes a la (by simpa [ea] using ok))
    · have lb : b < s.last := by dsimp [Layout.size] at hb; omega
      rw [m.old a b la lb]
      simpa [ea,eb] using ok

private def cycleCheck (e : Nat) (s : Layout) (p : List Nat) :=
  decide (2 ≤ e ∧ p.length = 2^e ∧ 3 ≤ p.length ∧ names s p) &&
  (List.range p.length).all fun i => edge s p[i]! p[(i+1)%p.length]!

private theorem cycleSound {n G s f} (m : @Realizes n G s f) {e p}
    (ok : cycleCheck e s p = true) : G.HasPow2Cycle := by
  obtain ⟨start,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨he,hl,h3,ns⟩ := of_decide_eq_true start
  refine ⟨p.length,⟨e,he,hl⟩,h3,fun i => f p[i.val]!,?_,?_⟩
  · intro i j eq
    have same := m.inj _ _ (bound ns i.isLt) (bound ns j.isLt) eq
    exact Fin.ext (ns.2.getElem_inj.mp (by simpa [i.isLt,j.isLt] using same))
  · intro i
    exact m.edge (bound ns i.isLt) (bound ns (Nat.mod_lt _ (by omega)))
      (List.all_eq_true.mp rows i.val (List.mem_range.mpr i.isLt))

def Closed (k : Nat) (s : Layout) : Prop :=
  ∀ {n} (G : FinGraph n), G.MinDegAtLeast 3 → G.IsPkFree k → ∀ f, Realizes G s f → G.HasPow2Cycle
abbrev Fact (k : Nat) := {s : Layout // Closed k s}

def valid (k : Nat) (refs : List Layout) (s : Layout) : Rule → Bool
  | .witness (.cycle e p) => cycleCheck e s p
  | .witness (.path p) => pathCheck k s p
  | .witness _ => false
  | .same i => match refs[i]? with | some r => decide (r=s) | none => false
  | .graft i p => match refs[i]? with | some r => fits r s p | none => false
  | .grow u t => decide (u < s.size ∧ full s = true ∧ (neighbors s u).length ≤ 2) && valid k refs (s.grow u) t
  | .split a b y z =>
      let j := if a = s.last then b else a
      decide ((a = s.last ∨ b = s.last) ∧ j < s.last) &&
      valid k refs (s.set j true) y && valid k refs (s.set j false) z

theorem discharge {k s} (refs : List (Fact k)) (t : Rule) (ok : valid k (refs.map Subtype.val) s t = true) : Closed k s := by
  induction t generalizing s with
  | witness t =>
    intro n G md free f model
    cases t with
    | cycle e p => exact cycleSound model ok
    | path p => exact False.elim (free (pathSound model ok))
    | _ => contradiction
  | same i =>
    cases found : refs[i]? with
    | none => simp [valid,found] at ok
    | some fact =>
      have eq : fact.val = s := by simpa [valid,List.getElem?_map,found] using ok
      subst s; intro n G; exact fact.property G
  | graft i p =>
    intro n G md free f model
    cases found : refs[i]? with
    | none => simp [valid,found] at ok
    | some fact => exact fact.property G md free _ (model.fit (by simpa [valid,List.getElem?_map,found] using ok))
  | split a b y z iy iz =>
    obtain ⟨tests,no⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,yes⟩ := Bool.and_eq_true_iff.mp tests
    intro n G md free f model
    cases edge : G.adj (f s.last) (f (if a=s.last then b else a)) with
    | true => exact iy yes G md free f (model.set edge)
    | false => exact iz no G md free f (model.set edge)
  | grow u t ih =>
    obtain ⟨test,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hu,comp,few⟩ := of_decide_eq_true test
    intro n G md free f model
    obtain ⟨f',h⟩ := model.grow md hu comp few
    exact ih rest G md free f' h

/-- For a root growth, cache the concrete rows once. The equality in the
validator checks the supplied rows against the old graph before using them. -/
inductive Segment
  | plain (t : Rule)
  | fresh (u : Nat) (next : Layout) (t : Rule)

def verifies (k : Nat) (refs : List Layout) (s : Layout) : Segment → Bool
  | .plain t => valid k refs s t
  | .fresh u next t => decide (u < s.size ∧ full s = true ∧ (neighbors s u).length ≤ 2 ∧
      s.grow u = next) && valid k refs next t

theorem checked {k s} (refs : List (Fact k)) (seg : Segment)
    (ok : verifies k (refs.map Subtype.val) s seg = true) : Closed k s := by
  cases seg with
  | plain t => exact discharge refs t ok
  | fresh u next t =>
    obtain ⟨beginning,tree⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hu,complete,few,rfl⟩ := of_decide_eq_true beginning
    intro n G md free f model
    obtain ⟨f',h⟩ := model.grow md hu complete few
    exact discharge refs t tree G md free f' h

def pathSeedCheck (l : Nat) (s : Layout) :=
  decide (s.size=l) && (List.range s.last).all fun i =>
    (List.range s.last).all (fun j => decide ((j ∈ s.rows[i]!) ↔ (i+1=j ∨ j+1=i))) &&
    (!s.yes.testBit i || decide (i+1=s.last)) &&
    (!s.no.testBit i || decide (i+1≠s.last))

theorem pathRoot {l k s} (cert : Closed k s) (ok : pathSeedCheck l s = true) :
    ForcingTree.Closed k (ForcingTree.pathState l) := by
  intro n G md free f model
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp ok
  have hs := of_decide_eq_true size
  have orig {i j} (hi : i < l) (hj : j < l) :
      G.adj (f i) (f j) = decide (i+1=j ∨ j+1=i) := by
    apply model.adj i j _ hi hj
    simp [ForcingTree.pathState,ForcingTree.State.lookup,hi,hj]
  apply cert G md free f
  constructor
  · intro i j hi hj eq
    exact model.inj i j (hs ▸ hi) (hs ▸ hj) eq
  · intro i j hi hj
    have info := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))).1 |>.1
    have match' := of_decide_eq_true (List.all_eq_true.mp info j (List.mem_range.mpr hj))
    rw [orig (by dsimp [Layout.size] at hs;omega) (by dsimp [Layout.size] at hs;omega)]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using match'.symm
  · intro i hi e
    have info := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))).1).2
    have adj : i+1=s.last := by simpa [e] using info
    rw [orig (by dsimp [Layout.size] at hs;omega) (by dsimp [Layout.size] at hs;omega)]
    simp [adj]
  · intro i hi e
    have info := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))).2
    have ne : i+1≠s.last := by simpa [e] using info
    rw [orig (by dsimp [Layout.size] at hs;omega) (by dsimp [Layout.size] at hs;omega)]
    simp [ne,show s.last+1≠i by omega]

end ErdosGyarfas.RowForcing
