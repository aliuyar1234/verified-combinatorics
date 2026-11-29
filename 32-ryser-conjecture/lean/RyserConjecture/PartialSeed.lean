import RyserConjecture.SeedReduction

namespace RyserConjecture.Replay

set_option maxHeartbeats 1000000

abbrev Part4 := Fin 4
private def firstPart (p : Part4) : Fin 6 := ⟨p.val,by omega⟩

/-- A partial board describes only the equalities in four columns on the
indicated initial rows of a six-matching. The remaining rows already exist. -/
structure PartialSeed (k : Nat) (A : Board) where
  model : Model 6 k []
  row : Fin 6 → Fin model.m
  part : Fin 6 → Fin 6
  perm : ((List.finRange 6).map part).Perm (List.finRange 6)
  matching : model.H.ProjectedMatching (part 4) (part 5) row
  size : A.length ≤ 6
  pattern : ∀ (a b : Fin A.length) (p : Part4),
    model.H.edge (row ⟨a.val,by omega⟩) (part (firstPart p)) =
      model.H.edge (row ⟨b.val,by omega⟩) (part (firstPart p)) ↔
      atPart A[a.val] p = atPart A[b.val] p

theorem partialSeed_empty (M : Model 6 k []) : Nonempty (PartialSeed k []) := by
  obtain ⟨f,hm⟩ := PartiteHypergraph.projectedMatching_of_noCover M.noCover 4 5
  exact ⟨⟨M,f,id,by simp,hm,by decide,fun a => Fin.elim0 a⟩⟩

def seedOptions (A : Board) (i : Nat) : List Nat :=
  (List.range (A.length+1)).filter fun v => v == A.length || A.any (fun a => atPart a i == v)

def seedNext (A : Board) : Board :=
  ((seedOptions A 0).flatMap fun w => (seedOptions A 1).flatMap fun x =>
    (seedOptions A 2).flatMap fun y => (seedOptions A 3).map fun z => [w,x,y,z]).filter
      fun x => A.all fun a => 0 < overlap a x

private theorem seedCandidate {A : Board} (v : Part4 → Nat) (opts : ∀ p : Part4, v p ∈ seedOptions A p)
    (hit : ∀ a ∈ A, 0 < overlap a [v 0,v 1,v 2,v 3]) :
    [v 0,v 1,v 2,v 3] ∈ seedNext A := by
  apply List.mem_filter.mpr
  refine ⟨?_,List.all_eq_true.mpr fun a ha => decide_eq_true (hit a ha)⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,opts 0,List.mem_flatMap.mpr ⟨_,opts 1,List.mem_flatMap.mpr ⟨_,opts 2,?_⟩⟩⟩
  exact List.mem_map.mpr ⟨_,opts 3,rfl⟩

theorem partialSeed_next (S : PartialSeed k A) (short : A.length < 6)
    (bounded : ∀ a ∈ A, a.length = 4 ∧ ∀ p : Part4, atPart a p < A.length) :
    ∃ x ∈ seedNext A, Nonempty (PartialSeed k (A ++ [x])) := by
  classical
  let next : Fin 6 := ⟨A.length,short⟩
  let val (j : Fin 6) (p : Part4) := S.model.H.edge (S.row j) (S.part (firstPart p))
  let old (i : Fin A.length) : Fin 6 := ⟨i.val,by omega⟩
  let same (p : Part4) := ∃ j : Fin A.length, val (old j) p = val next p
  let v (p : Part4) := if h : same p then atPart A[h.choose.val] p else A.length
  have rel (j : Fin A.length) (p : Part4) :
      val (old j) p = val next p ↔ atPart A[j.val] p = v p := by
    by_cases h : same p
    · have e := h.choose_spec
      change (val (old j) p = val next p) ↔ _
      rw [show v p = atPart A[h.choose.val] p from dite_eq_left h]
      exact (show val (old j) p = val next p ↔ val (old j) p = val (old h.choose) p from
        ⟨fun t => t.trans e.symm,fun t => t.trans e⟩).trans (S.pattern j h.choose p)
    · have l := (bounded A[j.val] (List.getElem_mem ..)).2 p
      simp only [v,dite_eq_right h]
      exact ⟨fun e => False.elim (h ⟨j,e⟩),fun e => by omega⟩
  let x := [v 0,v 1,v 2,v 3]
  have get (p : Part4) : atPart x p = v p := by
    obtain ⟨j,hj⟩ := p
    change j < 4 at hj
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j => cases j with
          | zero => rfl
          | succ j => omega
  have opts (p : Part4) : v p ∈ seedOptions A p := by
    by_cases h : same p
    · have hmem : A[h.choose.val] ∈ A := List.getElem_mem h.choose.isLt
      have lt := (bounded _ hmem).2 p
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by simp only [v,dite_eq_left h]; omega),?_⟩
      simp only [Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨_,hmem,by simp [v,h]⟩)
    · simp [seedOptions,v,h]
  have meets (a : Row) (ha : a ∈ A) : 0 < overlap a x := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    let index : Fin A.length := ⟨j,hj⟩
    obtain ⟨i,he⟩ := S.model.intersect (S.row (old index)) (S.row next)
    obtain ⟨p,_,hp⟩ := List.mem_map.mp (S.perm.mem_iff.mpr (List.mem_finRange i))
    rw [← hp] at he
    have ne : old index ≠ next := fun e => by
      have := congrArg Fin.val e
      change j = A.length at this
      omega
    have h4 : p ≠ 4 := fun e => ne (S.matching.1 _ _ (e ▸ he))
    have h5 : p ≠ 5 := fun e => ne (S.matching.2 _ _ (e ▸ he))
    let q : Part4 := ⟨p.val,by omega⟩
    have h := (rel index q).1 he
    have hl := (bounded A[j] ha).1
    have hx : q.val < (A[j].zipWith (· == ·) x).length := by simp [hl,x]
    apply List.count_pos_iff.mpr
    apply List.mem_iff_getElem.mpr
    refine ⟨q.val,hx,?_⟩
    have hjp : q.val < A[j].length := by omega
    have hxp : q.val < x.length := by dsimp [x]; omega
    have eq : atPart A[j] q = atPart x q := h.trans (get q).symm
    simpa [List.getElem_zipWith,atPart,hjp,hxp] using (beq_iff_eq.mpr eq)
  refine ⟨x,seedCandidate v opts meets,⟨{S with size := by simp; omega,pattern := ?_}⟩⟩
  intro a b p
  have index (j : Fin (A ++ [x]).length) : j.val < A.length ∨ j.val = A.length := by
    have := j.isLt
    simp at this
    omega
  rcases index a with ha | ha <;> rcases index b with hb | hb
  · simpa [List.getElem_append_left,ha,hb] using S.pattern ⟨a.val,ha⟩ ⟨b.val,hb⟩ p
  · simpa [List.getElem_append_left,ha,hb,List.getElem_append_right,get,next,old,val] using rel ⟨a.val,ha⟩ p
  · apply Iff.trans eq_comm
    apply Iff.trans _ eq_comm
    simpa [List.getElem_append_left,ha,hb,List.getElem_append_right,get,next,old,val] using rel ⟨b.val,hb⟩ p
  · simp [ha,hb]


def seedEntry (A : Board) (a p : Nat) := atPart (A[a]?.getD []) p

private def reorderRow (code : Nat) (j : Fin 6) : Fin 6 :=
  ⟨((code >>> (3*j.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩

private def reorderCol (code : Nat) (j : Fin 4) : Fin 4 :=
  ⟨(code >>> (18+2*j.val)) % 4, Nat.mod_lt _ (by decide)⟩

private def allParts (code : Nat) (p : Fin 6) : Fin 6 :=
  if h : p.val < 4 then firstPart (reorderCol code ⟨p.val,h⟩) else p

def orbitCheck (A B : Board) (code : Nat) : Bool :=
  B.length ≤ 6 &&
  decide (∀ a b, reorderRow code a = reorderRow code b → a = b) &&
  decide (((List.finRange 6).map (allParts code)).Perm (List.finRange 6)) &&
  (List.finRange 6).all (fun a => a.val ≥ B.length || (reorderRow code a).val < A.length) &&
  (List.finRange 6).all fun a => a.val ≥ B.length || (List.finRange 6).all fun b =>
    b.val ≥ B.length || (List.finRange 4).all fun p =>
      (seedEntry A (reorderRow code a) (reorderCol code p) == seedEntry A (reorderRow code b) (reorderCol code p)) ==
      (seedEntry B a p == seedEntry B b p)

theorem partialSeed_orbit (S : PartialSeed k A) (h : orbitCheck A B code = true) :
    Nonempty (PartialSeed k B) := by
  simp only [orbitCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨size,inj⟩,perm⟩,bound⟩,pattern⟩ := h
  let ρ := reorderRow code
  let σ := allParts code
  refine ⟨{model := S.model, row := fun j => S.row (ρ j), part := fun i => S.part (σ i),
           perm := ?_, matching := ?_, size := size, pattern := ?_}⟩
  · have hh := (perm.map S.part).trans S.perm
    simpa [List.map_map,Function.comp_def,σ] using hh
  · constructor
    · intro a b hab
      exact inj _ _ (S.matching.1 _ _ hab)
    · intro a b hab
      exact inj _ _ (S.matching.2 _ _ hab)
  · intro a b p
    let ja : Fin 6 := ⟨a.val,by omega⟩
    let jb : Fin 6 := ⟨b.val,by omega⟩
    have ha : ¬ B.length ≤ ja.val := Nat.not_le.mpr a.isLt
    have hb : ¬ B.length ≤ jb.val := Nat.not_le.mpr b.isLt
    have ra := (bound ja).resolve_left ha
    have rb := (bound jb).resolve_left hb
    have hp := (((pattern ja).resolve_left ha jb).resolve_left hb p)
    have e := S.pattern ⟨_,ra⟩ ⟨_,rb⟩ (reorderCol code p)
    have sp : σ (firstPart p) = firstPart (reorderCol code p) := by simp [σ,allParts,firstPart,p.isLt]
    rw [sp]
    apply e.trans
    simpa [seedEntry,ja,jb,ra,rb,List.getElem?_eq_getElem,a.isLt,b.isLt] using
      (Bool.eq_iff_iff.mp hp)

def seedValues (A : Board) (a i : Fin 6) : Nat :=
  if i.val < 4 then seedEntry A a i else a.val

def finishedBoard (A : Board) : Board :=
  (List.finRange 6).map fun a => (List.finRange 6).map (seedValues A a)

theorem partialSeed_complete (S : PartialSeed k A) (size : A.length = 6) :
    Nonempty (Model 6 k (finishedBoard A)) := by
  apply model_of_seed_pattern S.model S.part S.perm S.row
  intro i a b
  by_cases hi : i.val < 4
  · have ha : a.val < A.length := by rw [size]; exact a.isLt
    have hb : b.val < A.length := by rw [size]; exact b.isLt
    have e := S.pattern ⟨_,ha⟩ ⟨_,hb⟩ ⟨i.val,hi⟩
    simpa [firstPart,seedValues,hi,seedEntry,ha,hb] using e
  · have tailPos : i = 4 ∨ i = 5 := by omega
    rcases tailPos with rfl|rfl
    · exact ⟨fun e => congrArg Fin.val (S.matching.1 _ _ e),fun e => congrArg (fun j => S.model.H.edge (S.row j) (S.part 4)) (Fin.ext e)⟩
    · exact ⟨fun e => congrArg Fin.val (S.matching.2 _ _ e),fun e => congrArg (fun j => S.model.H.edge (S.row j) (S.part 5)) (Fin.ext e)⟩

end RyserConjecture.Replay
