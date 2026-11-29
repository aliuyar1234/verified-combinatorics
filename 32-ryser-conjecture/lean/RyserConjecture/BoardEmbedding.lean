import RyserConjecture.SeedOrbit

namespace RyserConjecture.Replay

private def whichRow (code j : Nat) := (code >>> (5*j)) % 32
private def whichPart (code : Nat) (p : Fin 6) : Fin 6 :=
  ⟨((code >>> (3*p.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩
private def lookupLabel (code p v : Nat) := (code >>> (4*(16*p+v))) % 16
private def entry (A : Board) (j i : Nat) := atPart (A[j]?.getD []) i

def embeddingCheck (A B : Board) (rows parts enc dec : Nat) : Bool :=
  decide (((List.finRange 6).map (whichPart parts)).Perm (List.finRange 6)) &&
  B.all (fun b => b.length == 6) &&
  (List.range B.length).all fun j => whichRow rows j < A.length &&
    (List.finRange 6).all fun (p : Fin 6) =>
      let a := entry A (whichRow rows j) (whichPart parts p)
      let b := entry B j p
      lookupLabel enc p a == b && lookupLabel dec p b == a

/-- The backward label map proves injectivity on all the vertices used by
the embedded rows. Unused labels impose no condition on the certificate. -/
theorem embedding_sound (A B : Board) (rows parts enc dec : Nat)
    (h : embeddingCheck A B rows parts enc dec = true) (closed : Model 6 k B → False) :
    Model 6 k A → False := by
  classical
  intro M
  simp only [embeddingCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,List.mem_range,forall_const,beq_iff_eq] at h
  let row (j : Fin B.length) := A[whichRow rows j]'((h.2 j j.isLt).1)
  have present (j : Fin B.length) : ∃ e, values M.H e = row j := M.present _ (List.getElem_mem ..)
  let edge (j : Fin B.length) := (present j).choose
  let pmap := whichPart parts
  have source (j : Fin B.length) (p : Fin 6) :
      M.H.edge (edge j) (pmap p) = entry A (whichRow rows j) (pmap p) := by
    have e := congrArg (fun z => atPart z (pmap p)) (present j).choose_spec
    simpa [edge,entry,row,atPart,values,(pmap p).isLt,(h.2 j j.isLt).1] using e
  let target (j : Fin B.length) (p : Fin 6) := entry B j p
  have pattern (p a b) : M.H.edge (edge a) (pmap p) = M.H.edge (edge b) (pmap p) ↔
      target a p = target b p := by
    rw [source,source]
    obtain ⟨fa,ba⟩ := (h.2 a a.isLt).2 p
    obtain ⟨fb,bb⟩ := (h.2 b b.isLt).2 p
    exact ⟨fun e => fa.symm.trans ((congrArg (lookupLabel enc p) e).trans fb),
      fun e => ba.symm.trans ((congrArg (lookupLabel dec p) e).trans bb)⟩
  obtain ⟨T⟩ := model_of_seed_pattern M pmap h.1.1 edge target pattern
  have same : ((List.finRange B.length).map fun j => (List.finRange 6).map (target j)) = B := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp only [List.getElem_map,List.getElem_finRange,Fin.cast_mk]
    have len := h.1.2 B[j] (List.getElem_mem hj')
    apply List.ext_getElem (by simpa using len.symm)
    intro i hi hi'
    simp [target,entry,atPart,hi']
  exact closed (same ▸ T)

end RyserConjecture.Replay
