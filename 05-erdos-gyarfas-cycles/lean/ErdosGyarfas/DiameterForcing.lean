import ErdosGyarfas.ForcingTree

namespace ErdosGyarfas.ForcingTree

def State.named (s : State) (i : Nat) := if i = s.size then s.extend else s

theorem Models.name {n G s f} (h : @Models n G s f) (w : Fin n) :
    ∃ i, i ≤ s.size ∧ ∃ g, Models G (s.named i) g ∧ g i = w ∧
      ∀ j, j < s.size → g j = f j := by
  classical
  by_cases named : ∃ i, i < s.size ∧ f i = w
  · obtain ⟨i,hi,eq⟩ := named
    exact ⟨i,Nat.le_of_lt hi,f,by simpa [State.named,Nat.ne_of_lt hi] using h,eq,fun _ _ => rfl⟩
  · refine ⟨s.size,Nat.le_refl _,(fun i => if i = s.size then w else f i),?_,by simp,?_⟩
    · simp only [State.named]
      exact h.extend (fun i hi eq => named ⟨i,hi,eq⟩)
    · intro j hj
      simp [Nat.ne_of_lt hj]

theorem namedOld {s : State} {i u : Nat} (hu : u < s.size) :
    u < (s.named i).size := by
  unfold State.named
  split <;> try simp only [State.extend]
  all_goals omega

theorem namedIndex {s : State} {i} (hi : i ≤ s.size) : i < (s.named i).size := by
  unfold State.named
  split <;> try simp only [State.extend]
  all_goals omega

abbrev Link := Nat × Nat

def State.record (s : State) (edges : List Link) :=
  edges.foldl (fun t e => t.set e.1 e.2 true) s

private theorem Models.record {n G s f} (h : @Models n G s f) (edges : List Link)
    (real : ∀ e ∈ edges, G.adj (f e.1) (f e.2) = true) : Models G (s.record edges) f := by
  induction edges generalizing s with
  | nil => exact h
  | cons e es ih =>
    exact ih (h.set (real e (by simp))) (fun p hp => real p (by simp [hp]))

def State.possible (s : State) (es : List Link) :=
  es.all fun (a,b) => a != b && s.lookup a b != some false

private theorem Models.possible {n G s f} (h : @Models n G s f) (es : List Link)
    (bounded : ∀ e ∈ es, e.1 < s.size ∧ e.2 < s.size)
    (real : ∀ e ∈ es, G.adj (f e.1) (f e.2) = true) : s.possible es = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ he
  have hr := real (a,b) he
  obtain ⟨ha,hb⟩ := bounded (a,b) he
  have ne : a ≠ b := by rintro rfl; simp [G.loopless] at hr
  have hn : s.lookup a b ≠ some false := by intro hf; rw [h.adj a b false ha hb hf] at hr; contradiction
  simp [ne, hn]

/-- A branch is covered when impossible or when its resulting state has a supplied proof. -/
def covered (refs : List State) (s : State) (edges : List Link) :=
  !s.possible edges || decide (s.record edges ∈ refs)

def diamCheck (refs : List State) (s : State) (u v : Nat) :=
  decide (u < s.size ∧ v < s.size ∧ u ≠ v) &&
  covered refs s [(u,v)] &&
  (List.range (s.size+1)).all fun i =>
    let t := s.named i
    covered refs t [(u,i),(i,v)] &&
    (List.range (t.size+1)).all fun j =>
      decide (i = v ∨ j = u) || covered refs (t.named j) [(u,i),(i,j),(j,v)]

private theorem useCovered {n G s f} (h : @Models n G s f) {refs es}
    (ok : covered refs s es = true)
    (bounded : ∀ e ∈ es, e.1 < s.size ∧ e.2 < s.size)
    (real : ∀ e ∈ es, G.adj (f e.1) (f e.2) = true) :
    ∃ r ∈ refs, ∃ g, Models G r g := by
  have mem : s.record es ∈ refs := by simpa [covered,h.possible es bounded real] using ok
  exact ⟨_,mem,f,h.record es real⟩

theorem diamStep {n G s f} (h : @Models n G s f) (diam : G.HasDiamAtMost3)
    {refs u v} (ok : diamCheck refs s u v = true) : ∃ r ∈ refs, ∃ g, Models G r g := by
  obtain ⟨⟨limits,direct⟩,more⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨hu,hv,ne⟩ := of_decide_eq_true limits
  rcases diam (f u) (f v) with eq | edge | ⟨w,e1,e2⟩ | ⟨x,y,e1,e2,e3⟩
  · exact False.elim (ne (h.inj u v hu hv eq))
  · apply useCovered h direct <;> simp_all
  · obtain ⟨i,hi,g,m,gw,old⟩ := h.name w
    have ci := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp more i (List.mem_range.mpr (by omega)))).1
    have bu := namedOld (i := i) hu
    have bv := namedOld (i := i) hv
    have bi := namedIndex hi
    apply useCovered m ci
    · simp [bu,bv,bi]
    · simp [gw,old u hu,old v hv,e1,e2]
  · obtain ⟨i,hi,g,m,gx,old⟩ := h.name x
    obtain ⟨j,hj,q,m',qy,prior⟩ := m.name y
    have more' := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp more i (List.mem_range.mpr (by omega)))).2
    have cj := List.all_eq_true.mp more' j (List.mem_range.mpr (by omega))
    have bu := namedOld (i := i) hu
    have bv := namedOld (i := i) hv
    have bi := namedIndex hi
    by_cases iv : i = v
    · have xv : x = f v := gx.symm.trans (iv ▸ old v hv)
      apply useCovered h direct <;> simp_all
    by_cases ju : j = u
    · have yu : y = f u := qy.symm.trans (ju ▸ (prior u bu).trans (old u hu))
      apply useCovered h direct <;> simp_all
    have cov : covered refs ((s.named i).named j) [(u,i),(i,j),(j,v)] = true := by
      simpa [iv,ju] using cj
    apply useCovered m' cov
    · simp [namedOld (i := j) bu,namedOld (i := j) bv,namedOld (i := j) bi,namedIndex hj]
    · simp [prior u bu,prior v bv,prior i bi,old u hu,old v hv,gx,qy,e1,e2,e3]

def degreeCheck (refs : List State) (s : State) (u : Nat) (avoid : List Nat) :=
  decide (u < s.size ∧ avoid.length ≤ 2) &&
  (List.range (s.size+1)).all fun i =>
    decide (i ∈ avoid ∧ i < s.size) || covered refs (s.named i) [(u,i)]

theorem degreeStep {n G s f} (h : @Models n G s f) (md : G.MinDegAtLeast 3)
    {refs u avoid} (ok : degreeCheck refs s u avoid = true) : ∃ r ∈ refs, ∃ g, Models G r g := by
  obtain ⟨limits,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hu,few⟩ := of_decide_eq_true limits
  obtain ⟨w,edge,out⟩ := Local.neighborOutside (G := G) (f u) (avoid.map f)
    (by rw [List.length_map]; have := md (f u); omega)
  obtain ⟨i,hi,g,m,gw,old⟩ := h.name w
  have no : ¬(i ∈ avoid ∧ i < s.size) := by
    rintro ⟨mem,lt⟩
    exact out (List.mem_map.mpr ⟨i,mem,(old i lt).symm.trans gw⟩)
  have cov := List.all_eq_true.mp all i (List.mem_range.mpr (by omega))
  apply useCovered m (show covered refs (s.named i) [(u,i)] = true by simpa [no] using cov)
  · simp [namedOld (i := i) hu,namedIndex hi]
  · simpa [gw,old u hu] using edge

abbrev AllowedLength (g l : Nat) :=
  if g = 3 then l = 4 ∨ l = 8 else l < g ∨ l = 8

def ShortClosed (g : Nat) (s : State) : Prop :=
  ∀ {n} (G : FinGraph n), G.MinDegAtLeast 3 → G.HasDiamAtMost3 →
    ∀ f, Models G s f → ∃ L, AllowedLength g L ∧ G.HasCycleOfLen L

inductive Move
  | degree (u : Nat) (avoid : List Nat)
  | diameter (u v : Nat)

def checkMove (m : Move) (s : State) (refs : List State) : Bool :=
  match m with
  | .degree u avoid => degreeCheck refs s u avoid
  | .diameter u v => diamCheck refs s u v

abbrev Leaf := State × List Nat

def leafCheck (g : Nat) (l : Leaf) :=
  decide (AllowedLength g l.2.length ∧ 3 ≤ l.2.length ∧ Names l.1 l.2 ∧
    cycleEdges l.1 l.2 = true)

theorem shortStep {g s} (m : Move) (refs : List State) (prior : ∀ r ∈ refs, ShortClosed g r)
    (leaves : List Leaf)
    (ok : (checkMove m s (refs ++ leaves.map Prod.fst) && leaves.all (leafCheck g)) = true) :
    ShortClosed g s := by
  intro n G md diam f h
  obtain ⟨move,all⟩ := Bool.and_eq_true_iff.mp ok
  have found : ∃ r ∈ refs ++ leaves.map Prod.fst, ∃ q, Models G r q := by
    cases m with
    | degree u a => exact degreeStep h md move
    | diameter u v => exact diamStep h diam move
  obtain ⟨r,mem,q,model⟩ := found
  rcases List.mem_append.mp mem with older | leaf
  · exact prior r older G md diam q model
  · obtain ⟨⟨t,p⟩,member,rfl⟩ := List.mem_map.mp leaf
    obtain ⟨length,lo,names,edges⟩ := of_decide_eq_true (List.all_eq_true.mp all (t,p) member)
    exact ⟨_,length,cycleWitness model lo names edges⟩

def seedCheck (l : Nat) (s : State) :=
  decide (s.size = l) && (List.range l).all fun i => (List.range l).all fun j =>
    match s.lookup i j with
    | none => true
    | some b => b && decide ((i+1)%l = j ∨ (j+1)%l = i)

theorem seed {n} {G : FinGraph n} {l s} (cycle : G.HasCycleOfLen l)
    (ok : seedCheck l s = true) : ∃ f, Models G s f := by
  obtain ⟨lo,p,inj,edges⟩ := cycle
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp ok
  have hs := of_decide_eq_true size
  let f (i : Nat) := p ⟨i%l,Nat.mod_lt _ (by omega)⟩
  refine ⟨f,?_,?_⟩
  · intro i j hi hj eq
    have := congrArg Fin.val (inj _ _ eq)
    simpa [f,Nat.mod_eq_of_lt (hs ▸ hi),Nat.mod_eq_of_lt (hs ▸ hj)] using this
  · intro i j b hi hj hv
    have bi : i < l := hs ▸ hi
    have bj : j < l := hs ▸ hj
    have pair := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr bi)) j (List.mem_range.mpr bj)
    simp [hv] at pair
    obtain ⟨rfl,next | prev⟩ := pair
    · simpa [f,Nat.mod_eq_of_lt bi,Nat.mod_eq_of_lt bj,next] using edges ⟨i,bi⟩
    · rw [G.symm]
      simpa [f,Nat.mod_eq_of_lt bi,Nat.mod_eq_of_lt bj,prev] using edges ⟨j,bj⟩

end ErdosGyarfas.ForcingTree
