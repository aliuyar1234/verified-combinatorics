import ErdosGyarfas.PackedForcing

namespace ErdosGyarfas.PackedForcing

private theorem one_eq (i : Nat) : one i = 2^i := by simp [one,Nat.shiftLeft_eq]
private theorem bit_one (i j : Nat) : (one i).testBit j = decide (i = j) := by
  simp [one_eq,Nat.testBit_two_pow]

-- The mask of a range of decoded names, used only in the soundness proof.
private def nameMask (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, i => one (atPos p i) ||| nameMask p t (i+1)

private theorem maskBit {p t i x} :
    (nameMask p t i).testBit x = true ↔ ∃ j, i ≤ j ∧ j < i+t ∧ atPos p j = x := by
  induction t generalizing i with
  | zero => simp [nameMask]; omega
  | succ t ih =>
    simp only [nameMask,Nat.testBit_or, Bool.or_eq_true,bit_one,decide_eq_true_eq,ih]
    constructor
    · rintro (h | ⟨j,lo,hi,h⟩)
      · exact ⟨i,by omega,by omega,h⟩
      · exact ⟨j,by omega,by omega,h⟩
    · rintro ⟨j,lo,hi,h⟩
      by_cases eq : j = i
      · exact Or.inl (eq ▸ h)
      · exact Or.inr ⟨j,by omega,by omega,h⟩

private structure ScanFacts (size p : Nat) (test : Nat → Nat → Bool) (finish : Nat → Bool)
    (t i seen : Nat) : Prop where
  item : ∀ j, i ≤ j → j < i+t →
    atPos p j < size ∧ test j (atPos p j) = true ∧ seen.testBit (atPos p j) = false
  inj : ∀ j h, i ≤ j → j < i+t → i ≤ h → h < i+t → atPos p j = atPos p h → j = h
  finalMask : finish (seen ||| nameMask p t i) = true

private theorem scanSound {size p test finish t i seen}
    (ok : scan size p test finish t i seen = true) : ScanFacts size p test finish t i seen := by
  induction t generalizing i seen with
  | zero =>
    exact ⟨by intros; omega,by intros; omega,by simpa [scan,nameMask] using ok⟩
  | succ t ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨bounds,valid⟩ := Bool.and_eq_true_iff.mp head
    obtain ⟨lt,unused⟩ := Bool.and_eq_true_iff.mp bounds
    have bound := of_decide_eq_true lt
    have fresh : seen.testBit (atPos p i) = false := by simpa using unused
    have tail := ih rest
    have other {j} (lo : i < j) (hi : j < i+(t+1)) :
        atPos p i ≠ atPos p j ∧ seen.testBit (atPos p j) = false := by
      have h := (tail.item j (by omega) (by omega)).2.2
      simp only [Nat.testBit_or,bit_one,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
      exact ⟨h.2,h.1⟩
    constructor
    · intro j lo hi
      by_cases e : j = i
      · subst j; exact ⟨bound,valid,fresh⟩
      · have sub := tail.item j (by omega) (by omega)
        exact ⟨sub.1,sub.2.1,(other (by omega) hi).2⟩
    · intro j h lj hj lh hh eq
      by_cases ej : j = i
      · subst j
        by_cases eh : h = i
        · exact eh.symm
        · exact False.elim ((other (by omega) hh).1 eq)
      · by_cases eh : h = i
        · subst h; exact False.elim ((other (by omega) hj).1 eq.symm)
        · exact tail.inj _ _ (by omega) (by omega) (by omega) (by omega) eq
    · simpa only [nameMask,Nat.or_assoc] using tail.finalMask

structure Realizes {n} (G : FinGraph n) (s : Layout) (f : Nat → Fin n) : Prop where
  inj : ∀ i j, i ≤ s.last → j ≤ s.last → f i = f j → i = j
  old : ∀ i j, i < s.last → j < s.last → G.adj (f i) (f j) = (oldRow s i).testBit j
  yes : ∀ i, i < s.last → s.yes.testBit i = true → G.adj (f s.last) (f i) = true
  no : ∀ i, i < s.last → s.no.testBit i = true → G.adj (f s.last) (f i) = false

private theorem realizesRow {n G s f} (m : @Realizes n G s f) {x y}
    (hx : x ≤ s.last) (hy : y ≤ s.last) (k : (known s x).testBit y = true) :
    G.adj (f x) (f y) = (row s x).testBit y := by
  by_cases ex : x = s.last
  · subst x
    by_cases ey : y = s.last
    · subst y; simp [row,one_eq,G.loopless]
    · have ly : y < s.last := by omega
      simp [known,one_eq,Ne.symm ey] at k
      simp [row,one_eq,ly]
      cases ep : s.yes.testBit y with
      | true => exact m.yes y ly ep
      | false => exact m.no y ly (by simpa [ep] using k)
  · have lx : x < s.last := by omega
    by_cases ey : y = s.last
    · subst y
      rw [G.symm]
      cases ep : s.yes.testBit x with
      | true => simpa [row,ex,one_eq,ep] using m.yes x lx ep
      | false =>
        have hn : s.no.testBit x = true := by
          cases en : s.no.testBit x <;> simp [known,ex,one_eq,ep,en] at *
        simpa [row,oldRow,ex,one_eq,ep] using m.no x lx hn
    · have ly : y < s.last := by omega
      cases ep : s.yes.testBit x <;>
        simpa [row,ex,one_eq,Nat.testBit_two_pow,Ne.symm ey,ep] using m.old x y lx ly

private theorem realizesEdge {n G s f} (m : @Realizes n G s f) {a b}
    (ha : a ≤ s.last) (hb : b ≤ s.last) (h : edge s a b = true) : G.adj (f a) (f b) = true := by
  by_cases ea : a = s.last
  · subst a
    have both : b ≠ s.last ∧ s.yes.testBit b = true := by simpa [edge] using h
    exact m.yes b (by omega) both.2
  · by_cases eb : b = s.last
    · subst b
      exact Local.reverse (m.yes a (by omega) (by simpa [edge,ea] using h))
    · have lb : b < s.last := by omega
      rw [m.old a b (by omega) lb]
      simpa [edge,ea,eb,oldRow,one_eq,lb,Nat.add_comm] using h

private theorem edge_row {s : Layout} {a b} (ha : a ≤ s.last) (hb : b ≤ s.last) :
    edge s a b = (row s a).testBit b := by
  by_cases ea : a = s.last
  · subst a
    by_cases eb : b = s.last
    · subst b; simp [edge,row,one_eq]
    · have lt : b < s.last := by omega
      simp [edge,row,one_eq,eb,lt]
  · by_cases eb : b = s.last
    · subst b
      cases h : s.yes.testBit a <;> simp [edge,row,oldRow,one_eq,ea,h]
    · have lt : b < s.last := by omega
      cases h : s.yes.testBit a <;> simp [edge,row,oldRow,one_eq,ea,eb,Ne.symm eb,lt,h,Nat.add_comm]

private theorem actualRow {n G s f} (m : @Realizes n G s f) {x y dom wanted}
    (hx : x ≤ s.last) (hy : y ≤ s.last) (member : dom.testBit y = true)
    (ok : matchRow s x dom wanted = true) : G.adj (f x) (f y) = wanted.testBit y := by
  obtain ⟨pe,ke⟩ := Bool.and_eq_true_iff.mp ok
  have p := congrArg (fun z : Nat => z.testBit y) (beq_iff_eq.mp pe)
  have k := congrArg (fun z : Nat => z.testBit y) (beq_iff_eq.mp ke)
  exact (realizesRow m hx hy (by simpa [member] using k)).trans (by simpa [member] using p)

private theorem cycleSound {n G s f} (m : @Realizes n G s f) {e p}
    (h : cycle s e p = true) : G.HasPow2Cycle := by
  obtain ⟨bounds,ok⟩ := Bool.and_eq_true_iff.mp h
  have lo : 2 ≤ e := of_decide_eq_true (Bool.and_eq_true_iff.mp bounds).1
  have sc := scanSound ok
  have valid (i : Fin (2^e)) := sc.item i.val (Nat.zero_le _) (by simp)
  refine ⟨2^e,⟨e,lo,rfl⟩,by have := Nat.pow_le_pow_right (by decide : 0 < 2) lo; omega,
    fun i => f (atPos p i.val),?_,?_⟩
  · intro i j eq
    apply Fin.ext
    apply sc.inj _ _ (Nat.zero_le _) (by simp) (Nat.zero_le _) (by simp)
    exact m.inj _ _ (Nat.le_of_lt_succ (valid i).1) (Nat.le_of_lt_succ (valid j).1) eq
  · intro i
    let j : Fin (2^e) := ⟨(i.val+1)%(2^e),Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    exact realizesEdge m (Nat.le_of_lt_succ (valid i).1) (Nat.le_of_lt_succ (valid j).1) (valid i).2.1

private theorem pathSound {n G s f} (m : @Realizes n G s f) {k p dom}
    (h : path s k p dom = true) : G.HasInducedPath k := by
  have sc := scanSound h
  have domain : nameMask p k 0 = dom := by simpa using sc.finalMask
  have valid (i : Fin k) := sc.item i.val (Nat.zero_le _) (by simp)
  have inj {i j : Nat} (hi : i < k) (hj : j < k) :
      atPos p i = atPos p j ↔ i = j :=
    ⟨sc.inj i j (Nat.zero_le _) (by simpa using hi) (Nat.zero_le _) (by simpa using hj),
     fun eq => congrArg (atPos p) eq⟩
  refine ⟨fun i => f (atPos p i.val),?_,?_⟩
  · intro i j eq
    exact Fin.ext ((inj i.isLt j.isLt).mp (m.inj _ _ (Nat.le_of_lt_succ (valid i).1)
      (Nat.le_of_lt_succ (valid j).1) eq))
  · intro i j
    have mem : dom.testBit (atPos p j.val) = true :=
      domain ▸ (maskBit.mpr ⟨j.val,Nat.zero_le _,by simp,rfl⟩)
    have actual := actualRow m (Nat.le_of_lt_succ (valid i).1) (Nat.le_of_lt_succ (valid j).1)
      mem (valid i).2.1
    rw [actual]
    change (((if 0<i.val then one (atPos p (i.val-1)) else 0) |||
      (if i.val+1<k then one (atPos p (i.val+1)) else 0)).testBit (atPos p j.val) = true) ↔ _
    have prev : i.val-1 < k := by have := i.isLt; omega
    by_cases b : i.val+1 < k
    · by_cases a : 0 < i.val <;> simp [a,b,bit_one,inj prev j.isLt,inj b j.isLt] <;> omega
    · by_cases a : 0 < i.val <;> simp [a,b,bit_one,inj prev j.isLt] <;> omega

private theorem mappedBit {p bits t i x} :
    (mapRow p bits t i).testBit x = true ↔
      ∃ j, i ≤ j ∧ j < i+t ∧ bits.testBit j = true ∧ atPos p j = x := by
  induction t generalizing i with
  | zero => simp [mapRow]; omega
  | succ t ih =>
    rw [mapRow]
    split
    next eq =>
      have zero := beq_iff_eq.mp eq
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists]
      intro j ⟨lo,_,hit,_⟩
      have bt := congrArg (fun z : Nat => z.testBit (j-i)) zero
      simp [Nat.testBit_shiftRight,show i+(j-i)=j by omega,hit] at bt
    next =>
      simp only [Nat.testBit_or,Bool.or_eq_true,ih]
      cases h : bits.testBit i <;> simp [bit_one] <;> constructor
      · rintro ⟨j,lo,hi,yes,same⟩
        exact ⟨j,by omega,by omega,yes,same⟩
      · rintro ⟨j,lo,hi,yes,same⟩
        have ne : j ≠ i := fun eq => by subst j; simp [h] at yes
        exact ⟨j,by omega,by omega,yes,same⟩
      · rintro (same | ⟨j,lo,hi,yes,same⟩)
        · exact ⟨i,by omega,by omega,h,same⟩
        · exact ⟨j,by omega,by omega,yes,same⟩
      · rintro ⟨j,lo,hi,yes,same⟩
        by_cases eq : j = i
        · exact Or.inl (eq ▸ same)
        · exact Or.inr ⟨j,by omega,by omega,yes,same⟩

private theorem realizesGraft {n G s f} (m : @Realizes n G s f) {r p dom}
    (h : graft s r p dom = true) : Realizes G r (fun j => f (atPos p j)) := by
  obtain ⟨wh,scanOK⟩ := Bool.and_eq_true_iff.mp h
  have wb := of_decide_eq_true wh
  have sc := scanSound scanOK
  have domain : nameMask p r.last 0 = dom := by simpa using sc.finalMask
  have item {i} (hi : i < r.last) := sc.item i (Nat.zero_le _) (by simpa using hi)
  have bound {i} (hi : i ≤ r.last) : atPos p i ≤ s.last := by
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact Nat.le_of_lt_succ (item lt).1
    · exact wb
  have tests {i} (hi : i < r.last) := Bool.and_eq_true_iff.mp (item hi).2.1
  have tests' {i} (hi : i < r.last) := Bool.and_eq_true_iff.mp (tests hi).1
  have tests'' {i} (hi : i < r.last) := Bool.and_eq_true_iff.mp (tests' hi).1
  have different {i} (hi : i < r.last) : atPos p i ≠ atPos p r.last := by simpa using (tests'' hi).1
  have same {i j} (hi : i < r.last) (hj : j < r.last) :=
    sc.inj i j (Nat.zero_le _) (by simpa using hi) (Nat.zero_le _) (by simpa using hj)
  constructor
  · intro i j hi hj eq
    have eq' := m.inj _ _ (bound hi) (bound hj) eq
    rcases Nat.lt_or_eq_of_le hi with li | rfl <;> rcases Nat.lt_or_eq_of_le hj with lj | rfl
    · exact same li lj eq'
    · exact False.elim (different li eq')
    · exact False.elim (different lj eq'.symm)
    · rfl
  · intro i j hi hj
    have mem : dom.testBit (atPos p j) = true := domain ▸ (maskBit.mpr ⟨j,Nat.zero_le _,by simpa using hj,rfl⟩)
    rw [actualRow m (bound (Nat.le_of_lt hi)) (bound (Nat.le_of_lt hj)) mem (tests'' hi).2]
    apply Bool.eq_iff_iff.mpr
    rw [mappedBit]
    constructor
    · rintro ⟨a,_,ha,yes,eq⟩
      have same' := same (by simpa using ha) hj eq
      exact same' ▸ yes
    · intro yes; exact ⟨j,Nat.zero_le _,by simpa using hj,yes,rfl⟩
  · intro i hi yes
    apply realizesEdge m wb (bound (Nat.le_of_lt hi))
    simpa [yes] using (tests' hi).2
  · intro i hi no
    have v : (known s (atPos p r.last)).testBit (atPos p i) = true ∧
        edge s (atPos p r.last) (atPos p i) = false := by simpa [no] using (tests hi).2
    exact (realizesRow m wb (bound (Nat.le_of_lt hi)) v.1).trans
      ((edge_row wb (bound (Nat.le_of_lt hi))).symm.trans v.2)

private theorem splitYes {n G s f} (m : @Realizes n G s f) {j}
    (adj : G.adj (f s.last) (f j) = true) : Realizes G {s with yes := s.yes ||| one j} f := by
  refine ⟨m.inj,m.old,?_,m.no⟩
  intro i hi h
  change (s.yes ||| one j).testBit i = true at h
  simp only [Nat.testBit_or,bit_one,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | rfl
  · exact m.yes i hi h
  · exact adj

private theorem splitNo {n G s f} (m : @Realizes n G s f) {j}
    (adj : G.adj (f s.last) (f j) = false) : Realizes G {s with no := s.no ||| one j} f := by
  refine ⟨m.inj,m.old,m.yes,?_⟩
  intro i hi h
  change (s.no ||| one j).testBit i = true at h
  simp only [Nat.testBit_or,bit_one,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | rfl
  · exact m.no i hi h
  · exact adj

def Closed (k : Nat) (s : Layout) := ∀ {n} (G : FinGraph n), G.MinDegAtLeast 3 → G.IsPkFree k →
  ∀ f, Realizes G s f → G.HasPow2Cycle

abbrev Fact (k : Nat) := {s : Layout // Closed k s}

private theorem sound {k s} (refs : List (Fact k)) (t : Rule)
    (ok : valid k (refs.map Subtype.val) s t = true) : Closed k s := by
  induction t generalizing s with
  | cycle e p => intro n G _ _ f h; exact cycleSound h ok
  | path p dom => intro n G _ free f h; exact False.elim (free (pathSound h ok))
  | same i =>
    cases eq : refs[i]? with
    | none => simp [valid,eq] at ok
    | some fact =>
      have same : fact.val = s := by simpa [valid,List.getElem?_map,eq] using ok
      subst s; intro n G; exact fact.property G
  | graft i p dom =>
    intro n G md free f h
    cases eq : refs[i]? with
    | none => simp [valid,eq] at ok
    | some fact => exact fact.property G md free _ (realizesGraft h (by simpa [valid,List.getElem?_map,eq] using ok))
  | split j y z iy iz =>
    obtain ⟨first,neg⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,pos⟩ := Bool.and_eq_true_iff.mp first
    intro n G md free f h
    cases e : G.adj (f s.last) (f j) with
    | true => exact iy pos G md free f (splitYes h e)
    | false => exact iz neg G md free f (splitNo h e)

private theorem allKnown {s : Layout} (full : s.yes ||| s.no = one s.last - 1)
    {i j} (hi : i ≤ s.last) (hj : j ≤ s.last) : (known s i).testBit j = true := by
  by_cases a : i = s.last <;> by_cases b : j = s.last
  · simp [known,a,b,bit_one]
  · have lt : j < s.last := by omega
    simp [known,a,full,one_eq,lt]
  · have lt : i < s.last := by omega
    simp [known,a,b,full,one_eq,lt]
  · have lt : j < s.last := by omega
    simp [known,a,one_eq,lt]

private theorem freshSound {n G s f} (m : @Realizes n G s f) (md : G.MinDegAtLeast 3)
    {u next} (hu : u ≤ s.last) (full : s.yes ||| s.no = one s.last-1)
    (few : ((List.range (s.last+1)).filter (edge s u)).length ≤ 2)
    (size : next.last=s.last+1) (yes : next.yes=one u) (no : next.no=0)
    (rows : ((List.range (s.last+1)).all fun i => oldRow next i == row s i) = true) :
    ∃ q, Realizes G next q := by
  let neighbors := (List.range (s.last+1)).filter (edge s u)
  obtain ⟨w,adj,avoid⟩ := Local.neighborOutside (G := G) (f u) (neighbors.map f)
    (by rw [List.length_map]; have := md (f u); change neighbors.length < _; exact Nat.lt_of_le_of_lt few (by omega))
  have apart (i) (hi : i ≤ s.last) : f i ≠ w := by
    intro eq
    have actual := realizesRow m hu hi (allKnown full hu hi)
    have pos : edge s u i = true := (edge_row hu hi).trans (actual.symm.trans (eq ▸ adj))
    apply avoid
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),pos⟩,eq⟩
  let q (i) := if i=next.last then w else f i
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i j hi hj eq
    by_cases a : i=next.last <;> by_cases b : j=next.last <;> simp only [q,a,b,ite_true,ite_false] at eq
    · exact a.trans b.symm
    · exact False.elim (apart j (by omega) eq.symm)
    · exact False.elim (apart i (by omega) eq)
    · exact m.inj _ _ (by omega) (by omega) eq
  · intro i j hi hj
    have bi : i ≤ s.last := by omega
    have bj : j ≤ s.last := by omega
    have value := realizesRow m bi bj (allKnown full bi bj)
    have r := beq_iff_eq.mp (List.all_eq_true.mp rows i (List.mem_range.mpr (by omega)))
    simpa [q,Nat.ne_of_lt hi,Nat.ne_of_lt hj,r] using value
  · intro i hi h
    have same : u=i := by simpa [yes,bit_one] using h
    subst i
    simpa [q,Nat.ne_of_lt hi] using Local.reverse adj
  · simp [no]

theorem checked {k s} (refs : List (Fact k)) (seg : Segment)
    (ok : verifies k (refs.map Subtype.val) s seg = true) : Closed k s := by
  cases seg with
  | plain t => exact sound refs t ok
  | fresh u next t =>
    simp only [verifies,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨hu,full⟩,few⟩,size⟩,yes⟩,no⟩,rows⟩,tree⟩ := ok
    intro n G md free f h
    obtain ⟨q,hq⟩ := freshSound h md hu full few size yes no rows
    exact sound refs t tree G md free q hq

def pathSeedCheck (l : Nat) (s : Layout) :=
  decide (s.last+1=l) && (List.range s.last).all fun i =>
    (List.range s.last).all (fun j => (oldRow s i).testBit j == decide (i+1=j ∨ j+1=i)) &&
    (!s.yes.testBit i || decide (i+1=s.last)) && (!s.no.testBit i || decide (i+1≠s.last))

theorem pathRoot {l k s} (cert : Closed k s) (ok : pathSeedCheck l s = true) :
    ForcingTree.Closed k (ForcingTree.pathState l) := by
  intro n G md free f model
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp ok
  have len := of_decide_eq_true size
  have orig {i j} (hi : i < l) (hj : j < l) :
      G.adj (f i) (f j) = decide (i+1=j ∨ j+1=i) := by
    apply model.adj i j _ hi hj
    simp [ForcingTree.pathState,ForcingTree.State.lookup,hi,hj]
  apply cert G md free f
  constructor
  · intro i j hi hj eq
    apply model.inj i j _ _ eq <;> change _ < l <;> omega
  · intro i j hi hj
    have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))).1).1
    exact (orig (by omega) (by omega)).trans (beq_iff_eq.mp (List.all_eq_true.mp v j (List.mem_range.mpr hj))).symm
  · intro i hi e
    have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))).1).2
    have eq : i+1=s.last := by simpa [e] using v
    simp [orig (i := s.last) (j := i) (by omega) (by omega),eq]
  · intro i hi e
    have v := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))).2
    have ne : i+1≠s.last := by simpa [e] using v
    simp [orig (i := s.last) (j := i) (by omega) (by omega),ne,show s.last+1≠i by omega]

end ErdosGyarfas.PackedForcing
