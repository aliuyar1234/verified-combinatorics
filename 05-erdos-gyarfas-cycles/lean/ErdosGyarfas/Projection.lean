import ErdosGyarfas.Cubic

namespace ErdosGyarfas.Projection

open Local Neighborhood Strips Lifting Cubic
variable {n : Nat} {G : FinGraph n}
abbrev Vertex := Fin n

private def Route (G : FinGraph n) (xs : List (Fin n)) (z : Fin n) := Walk G (xs.headD z) xs z

private theorem first {x xs z} (w : Walk G x xs z) : xs.headD z = x := by cases w <;> rfl

private theorem peel {a as z} (r : Route G (a::as) z) : Edge G a (as.headD z) ∧ Route G as z := by
  cases r with
  | step edge rest => rw [first rest]; exact ⟨edge, by unfold Route; rw [first rest]; exact rest⟩

private def EndsApart (G : FinGraph n) (xs : List (Fin n)) (z : Fin n) :=
  ∀ pre v, xs = pre ++ [v] → ¬Together G v z

private theorem endsTail {a as z} (end' : EndsApart G (a::as) z) : EndsApart G as z :=
  fun pre v eq => end' (a::pre) v (congrArg (a :: ·) eq)

private inductive Packed : List (Ports (Fin n)) → List (Fin n) → Prop where
  | nil : Packed [] []
  | short {p ps xs} : Packed ps xs → Packed (p::ps) (p.entry::p.exitPort::xs)
  | long {p ps xs} : Packed ps xs → Packed (p::ps) (p.entry::p.spare::p.exitPort::xs)

private theorem avoidNext {a z : Fin n} {xs : List (Fin n)} (ax : a ∉ xs) (az : a ≠ z) :
    a ≠ xs.headD z := by
  cases xs with
  | nil => exact az
  | cons x rs => exact fun h => ax (by simp [h])

private theorem pack (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) (cu : G.IsCubic)
    (xs : List (Fin n)) (z prev : Fin n) (r : Route G xs z) (nd : xs.Nodup)
    (end' : EndsApart G xs z) (rz : z ∉ xs.tail)
    (inc : Edge G prev (xs.headD z)) (ext : ¬Together G prev (xs.headD z))
    (turn : prev ≠ xs.tail.headD z) :
    ∃ ps, CoreWalk G (xs.headD z) ps z ∧ Packed ps xs ∧ joins (contraction cf hc cu) ps z := by
  cases xs with
  | nil => exact ⟨[], .nil _, .nil, True.intro⟩
  | cons a as =>
    obtain ⟨ab, ra⟩ := peel r
    have inside : Together G a (as.headD z) := by
      apply Classical.byContradiction
      intro h
      exact turn (extUnique cf hc cu (reverse inc) ab (fun he => ext (symmetric he)) h)
    cases as with
    | nil => exact False.elim (end' [] a rfl inside)
    | cons b bs =>
      obtain ⟨bv, rb⟩ := peel ra
      have tri : ∃ s, Triangle G a b s := inside.resolve_left (distinct ab)
      obtain ⟨s, tri⟩ := tri
      have nb := List.nodup_cons.mp (List.nodup_cons.mp nd).2
      have bz : b ≠ z := fun h => rz (by simp [h])
      have restz : z ∉ bs := fun h => rz (List.mem_cons_of_mem _ h)
      have last := endsTail (endsTail end')
      by_cases hnext : Together G b (bs.headD z)
      · cases bs with
        | nil => exact False.elim ((endsTail end') [] b rfl hnext)
        | cons c cs =>
          obtain ⟨cv, rc⟩ := peel rb
          have eq : c = s := by
            have hb := (triangleFiber cf hc cu (show Triangle G b a s from
              ⟨reverse tri.1,tri.2.2,tri.2.1⟩) c).mp hnext
            have ac : a ≠ c := fun he => (List.nodup_cons.mp nd).1 (by simp [he])
            have bc := distinct bv
            grind
          subst c
          have apart : ¬Together G s (cs.headD z) := by
            cases cs with
            | nil => exact last [] s rfl
            | cons d ds =>
              intro h
              have mem := (triangleFiber cf hc cu (show Triangle G s a b from
                ⟨reverse tri.2.1, reverse tri.2.2,tri.1⟩) d).mp h
              simp only [List.nodup_cons, List.mem_cons, not_or] at nd
              grind
          have nc := List.nodup_cons.mp nb.2
          have sz : s ≠ z := fun he => restz (by simp [he])
          have subz : z ∉ cs := fun h => restz (List.mem_cons_of_mem _ h)
          have tailmem {u : Fin n} (h : u ∈ cs.tail) : u ∈ cs := List.mem_of_mem_tail h
          obtain ⟨ps, w, packing, links⟩ := pack cf hc cu cs z s rc nc.2 (endsTail last)
            (fun h => subz (tailmem h)) cv apart (avoidNext (fun h => nc.1 (tailmem h)) sz)
          exact ⟨⟨a,b,s⟩::ps,.step (p := ⟨a,b,s⟩) tri.2.1 tri.1 tri.2.2 cv w,.long packing,
            ((contraction cf hc cu).mates _ _).mpr ⟨cv,apart⟩ |>.trans (walkEntry w).symm, links⟩
      · obtain ⟨ps,w,packing,links⟩ := pack cf hc cu bs z b rb nb.2 last
          (fun h => restz (List.mem_of_mem_tail h)) bv hnext
          (avoidNext (fun h => nb.1 (List.mem_of_mem_tail h)) bz)
        exact ⟨⟨a,s,b⟩::ps,.step (p := ⟨a,s,b⟩) tri.1 tri.2.1 (reverse tri.2.2) bv w,.short packing,
          ((contraction cf hc cu).mates _ _).mpr ⟨bv,hnext⟩ |>.trans (walkEntry w).symm, links⟩
termination_by xs.length

private theorem supportWitness {x z ps xs} (w : CoreWalk G x ps z) (pk : Packed ps xs)
    {u} (hu : u ∈ support (blocks ps)) :
    ∃ e f, e ∈ xs ∧ f ∈ xs ∧ e ≠ f ∧ Together G u e ∧ Together G u f := by
  induction pk generalizing x u with
  | nil => simp [blocks,support] at hu
  | @short p ps xs _ ih | @long p ps xs _ ih =>
    cases w with
    | step ee es se _ rest =>
      change u ∈ p.entry::p.spare::p.exitPort::support (blocks ps) at hu
      have eS : Together G p.entry p.spare := Or.inr ⟨p.exitPort,es,ee,se⟩
      have eF : Together G p.entry p.exitPort := Or.inr ⟨p.spare,ee,es,reverse se⟩
      have sF : Together G p.spare p.exitPort := Or.inr ⟨p.entry,se,reverse es,reverse ee⟩
      simp only [List.mem_cons] at hu
      rcases hu with h | h | h | h
      · subst u
        exact ⟨_,_,by simp,by simp,distinct ee,Or.inl rfl,eF⟩
      · subst u
        exact ⟨_,_,by simp,by simp,distinct ee,symmetric eS,sF⟩
      · subst u
        exact ⟨_,_,by simp,by simp,distinct ee,symmetric eF,Or.inl rfl⟩
      · obtain ⟨e,f,he,hf,ne,ue,uf⟩ := ih rest h
        exact ⟨e,f,by simp [he],by simp [hf],ne,ue,uf⟩

private theorem supportSimple (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) (cu : G.IsCubic)
    {x z ps xs} (w : CoreWalk G x ps z) (pk : Packed ps xs) (nd : xs.Nodup) :
    (support (blocks ps)).Nodup := by
  induction pk generalizing x with
  | nil => exact List.nodup_nil
  | @short p ps xs pk ih | @long p ps xs pk ih =>
    cases w with
    | step ee es se _ rest =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at nd
      have missE : p.entry ∉ xs := by grind
      have missF : p.exitPort ∉ xs := by grind
      have tailSimple : xs.Nodup := by grind
      have away (u : Fin n) (eu : Together G p.entry u) : u ∉ support (blocks ps) := by
        intro mem
        obtain ⟨i,j,hi,hj,ne,ui,uj⟩ := supportWitness rest pk mem
        have fiber := triangleFiber cf hc cu (show Triangle G p.entry p.exitPort p.spare from
          ⟨ee,es,reverse se⟩)
        have ci := (fiber i).mp (transitive cf hc cu eu ui)
        have cj := (fiber j).mp (transitive cf hc cu eu uj)
        grind
      have miss1 := away _ (Or.inl rfl)
      have miss2 := away _ (Or.inr ⟨p.exitPort,es,ee,se⟩)
      have miss3 := away _ (Or.inr ⟨p.spare,ee,es,reverse se⟩)
      change (p.entry::p.spare::p.exitPort::support (blocks ps)).Nodup
      simp [List.nodup_cons, distinct ee, distinct es, distinct se, miss1, miss2, miss3,
        ih rest tailSimple]

private theorem packedBounds {ps : List (Ports (Fin n))} {xs} (pk : Packed ps xs) :
    2*ps.length ≤ xs.length ∧ xs.length ≤ 3*ps.length := by
  induction pk <;> simp_all [Nat.mul_add] <;> omega

private def next {L : Nat} (i : Fin L) : Fin L :=
  ⟨if i.val+1 < L then i.val+1 else 0, by split <;> omega⟩

private def rot {L : Nat} (d i : Fin L) : Fin L :=
  ⟨if d.val+i.val < L then d.val+i.val else d.val+i.val-L, by split <;> omega⟩

private theorem rotInj {L} (d : Fin L) {i j : Fin L} (h : rot d i = rot d j) : i = j := by
  have eq := congrArg Fin.val h
  simp only [rot] at eq
  apply Fin.ext
  split at eq <;> split at eq <;> omega

private theorem commuteNext {L} (d i : Fin L) : rot d (next i) = next (rot d i) := by
  apply Fin.ext
  simp only [rot, next]
  grind

private theorem oriented {L} (h4 : 4 ≤ L) (cycle : G.HasCycleOfLen L)
    (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) (cu : G.IsCubic) :
    ∃ (g : Fin L → Fin n), (∀ i j, g i = g j → i = j) ∧
      (∀ i, Edge G (g i) (g (next i))) ∧ ¬Together G (g ⟨L-1,by omega⟩) (g ⟨0,by omega⟩) := by
  obtain ⟨_,f,inj,adj⟩ := cycle
  have edges (i) : Edge G (f i) (f (next i)) := by
    have he := adj i
    unfold next
    split
    · rename_i hl
      simpa [Nat.mod_eq_of_lt hl,Edge] using he
    · rename_i hl
      have eq : i.val+1=L := by omega
      simpa [Edge,eq] using he
  have outside : ∃ i, ¬Together G (f i) (f (next i)) := by
    apply Classical.byContradiction
    intro no
    have every (i) : Together G (f i) (f (next i)) :=
      Classical.byContradiction (fun hn => no ⟨i,hn⟩)
    let i0 : Fin L := ⟨0,by omega⟩
    let i1 : Fin L := ⟨1,by omega⟩
    let i2 : Fin L := ⟨2,by omega⟩
    let i3 : Fin L := ⟨3,by omega⟩
    have t01 : Together G (f i0) (f i1) := by simpa [i0,i1,next,show 1<L by omega] using every i0
    have t12 : Together G (f i1) (f i2) := by simpa [i1,i2,next,show 2<L by omega] using every i1
    have t23 : Together G (f i2) (f i3) := by simpa [i2,i3,next,show 3<L by omega] using every i2
    have t02 := transitive cf hc cu t01 t12
    obtain ⟨a,b,_,_,_,fiber,_⟩ := ports (v := f i0) cf hc cu
    have h1 := (fiber _).mp t01
    have h2 := (fiber _).mp t02
    have h3 := (fiber _).mp (transitive cf hc cu t02 t23)
    have distinctI (i j : Fin L) (h : i.val ≠ j.val) : f i ≠ f j :=
      fun eq => h (congrArg Fin.val (inj i j eq))
    have d01 := distinctI i0 i1 (show (0 : Nat) ≠ 1 by decide)
    have d02 := distinctI i0 i2 (show (0 : Nat) ≠ 2 by decide)
    have d03 := distinctI i0 i3 (show (0 : Nat) ≠ 3 by decide)
    have d12 := distinctI i1 i2 (show (1 : Nat) ≠ 2 by decide)
    have d13 := distinctI i1 i3 (show (1 : Nat) ≠ 3 by decide)
    have d23 := distinctI i2 i3 (show (2 : Nat) ≠ 3 by decide)
    grind
  obtain ⟨i,hi⟩ := outside
  let d := next i
  refine ⟨fun j => f (rot d j), fun j k h => rotInj d (inj _ _ h), ?_, ?_⟩
  · intro j
    change Edge G (f (rot d j)) (f (rot d (next j)))
    rw [commuteNext]
    exact edges _
  · have hl : rot d ⟨L-1,by omega⟩ = i := by
      apply Fin.ext
      simp only [d,rot,next]
      split <;> split <;> omega
    have hz : rot d ⟨0,by omega⟩ = d := by
      apply Fin.ext
      simp [rot,d.isLt]
    simpa [hl,hz,d] using hi

private theorem routeOfNext {xs : List (Fin n)} {z} (edges : ∀ i (hi : i < xs.length),
    Edge G xs[i] (xs[i+1]?.getD z)) : Route G xs z := by
  induction xs with
  | nil => exact .nil _
  | cons a as ih =>
    apply Walk.step (y := as.headD z)
    · have e := edges 0 (by simp)
      cases as <;> simpa using e
    · apply ih
      intro j hj
      exact edges (j+1) (by simp [hj])

theorem project {L} (h4 : 4 ≤ L) (cycle : G.HasCycleOfLen L)
    (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) (cu : G.IsCubic) :
    ∃ m, ContractedCycle (contraction cf hc cu) m ∧ 2*m ≤ L ∧ L ≤ 3*m := by
  obtain ⟨g,inj,edges,outside⟩ := oriented h4 cycle cf hc cu
  let xs := List.ofFn g
  let i0 : Fin L := ⟨0,by omega⟩
  let i1 : Fin L := ⟨1,by omega⟩
  let il : Fin L := ⟨L-1,by omega⟩
  have size : xs.length = L := List.length_ofFn
  have index (j) (hj : j < xs.length) : xs[j] = g ⟨j,by omega⟩ := List.getElem_ofFn hj
  have nd : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have he := (index i hi).symm.trans (eq.trans (index j hj))
    exact Nat.ne_of_lt lt (congrArg Fin.val (inj _ _ he))
  have zero : xs.headD (g i0) = g i0 := by
    have h := index 0 (by omega)
    cases eq : xs with
    | nil => simp [eq] at size; omega
    | cons a as => simpa [eq,i0] using h
  have one : xs.tail.headD (g i0) = g i1 := by
    have h := index 1 (by omega)
    cases eq : xs with
    | nil => simp [eq] at size; omega
    | cons a as =>
      cases as with
      | nil => simp [eq] at size; omega
      | cons b bs => simpa [eq,i1] using h
  have noRoot : g i0 ∉ xs.tail := by
    cases eq : xs with
    | nil => simp
    | cons a as =>
      simp [eq] at zero nd
      simpa [←zero] using nd.1
  have route : Route G xs (g i0) := by
    apply routeOfNext
    intro i hi
    rw [index]
    have e := edges ⟨i,by omega⟩
    by_cases hj : i+1 < xs.length
    · rw [List.getElem?_eq_getElem hj, Option.getD_some, index]
      simpa [next,show i+1<L by omega] using e
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
      simpa [next,i0,show ¬i+1<L by omega] using e
  have end' : EndsApart G xs (g i0) := by
    intro pre v eq
    have last : xs.getLast? = some v := by simp [eq]
    rw [List.getLast?_eq_getElem?, size, List.getElem?_eq_getElem (by omega), index] at last
    have he : g il = v := Option.some.inj last
    rw [←he]
    exact outside
  have inc : Edge G (g il) (xs.headD (g i0)) := by
    rw [zero]
    simpa [next,il,i0,show ¬L-1+1<L by omega] using edges il
  have turn : g il ≠ xs.tail.headD (g i0) := by
    rw [one]
    intro eq
    have he := congrArg Fin.val (inj il i1 eq)
    simp only [il,i1] at he
    omega
  obtain ⟨ps,w,pk,links⟩ := pack cf hc cu xs (g i0) (g il) route nd end' noRoot inc
    (by rw [zero]; exact outside) turn
  rw [zero] at w
  have bounds := packedBounds pk
  exact ⟨ps.length, ⟨by omega,_,ps,w,supportSimple cf hc cu w pk nd,links,rfl⟩, size ▸ bounds⟩

end ErdosGyarfas.Projection
