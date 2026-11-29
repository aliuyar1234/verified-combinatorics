import RyserNonIntersecting.WhiteModel

namespace RyserNonIntersecting.WhiteSearch.Domains

def full := 2^128-1
private def lower (p : Nat) := 2^(16*p)-1
def slot (p : Nat) := (2^16-1) <<< (16*p)
def pos (p : Fin 8) (x : Fin 8 → Fin 16) := 16*p.val+(x p).val
def holds (d : Nat) (x : Fin 8 → Fin 16) :=
  ∀ p, d.testBit (pos p x) = true
def hitsClause (c : Nat) (x : Fin 8 → Fin 16) :=
  ∃ p, c.testBit (pos p x) = true

theorem fullbit (j : Fin 8) (x : Fin 8 → Fin 16) :
    full.testBit (pos j x) = true := by
  have h : pos j x < 128 := by dsimp [pos]; omega
  exact (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true h)

theorem slotbit (p j : Fin 8) (x : Fin 8 → Fin 16) :
    (slot p).testBit (pos j x) = decide (p=j) := by
  simp only [slot,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases e : p=j
  · subst j
    simp [pos,(x p).isLt]
  · have ne : p.val ≠ j.val := fun h => e (Fin.ext h)
    by_cases h : j.val < p.val
    · have hl : ¬16*p.val ≤ pos j x := by dsimp [pos]; omega
      simp [hl,e]
    · have hl : ¬pos j x - 16*p.val < 16 := by dsimp [pos]; omega
      simp [hl,e]

private theorem lowbit (p j : Fin 8) (x : Fin 8 → Fin 16) :
    (lower p).testBit (pos j x) = decide (j.val < p.val) := by
  simp only [lower,Nat.testBit_two_pow_sub_one]
  apply decide_eq_decide.mpr
  dsimp [pos]
  omega

private def branch (d c : Nat) (p : Fin 8) :=
  d &&& (full ^^^ (lower p &&& c)) &&& ((full ^^^ slot p) ||| c)

private def next (d c : Nat) :=
  (List.finRange 8).filterMap fun (p : Fin 8) =>
    if d &&& c &&& slot p != 0 then some (branch d c p) else none

private theorem branchExists {x : Fin 8 → Fin 16} (hd : holds d x) (hc : hitsClause c x) :
    ∃ n ∈ next d c, holds n x := by
  classical
  let P (t : Nat) := ∃ h : t < 8, c.testBit (pos ⟨t,h⟩ x) = true
  have ex : ∃ t, P t := by obtain ⟨p,h⟩ := hc; exact ⟨p,p.isLt,h⟩
  have minimal (t : Nat) (ht : P t) : ∃ s, P s ∧ ∀ j < s, ¬ P j := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases smaller : ∃ j < t, P j
      · obtain ⟨j,hj,h⟩ := smaller
        exact ih j hj h
      · exact ⟨t,ht,fun j hj h => smaller ⟨j,hj,h⟩⟩
  obtain ⟨s,⟨hs,bit⟩,least⟩ := minimal ex.choose ex.choose_spec
  let p : Fin 8 := ⟨s,hs⟩
  have nz : d &&& c &&& slot p ≠ 0 := by
    intro h
    have := congrArg (fun m : Nat => m.testBit (pos p x)) h
    simp [Nat.testBit_and,hd p,show c.testBit (pos p x) = true from bit,slotbit] at this
  refine ⟨branch d c p,List.mem_filterMap.mpr ⟨p,List.mem_finRange p,by simp [nz]⟩,?_⟩
  intro j
  have clear : (lower p &&& c).testBit (pos j x) = false := by
    rw [Nat.testBit_and,lowbit]
    by_cases h : j.val < p.val
    · have hn : c.testBit (pos j x) ≠ true := fun eh => least j.val h ⟨j.isLt,eh⟩
      simp [h,Bool.eq_false_iff.mpr hn]
    · simp [h]
  by_cases e : p=j
  · subst j
    simp [branch,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,clear,fullbit,slotbit,hd p,
      show c.testBit (pos p x) = true from bit]
  · simp [branch,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,clear,fullbit,slotbit,hd j,e]

private def pushPart (d c common : Nat) (p : Fin 8) (todo : List Nat) : List Nat :=
  if common &&& slot p != 0 then branch d c p :: todo else todo

private def nextStack (d c : Nat) (ds : List Nat) : List Nat :=
  let common := d &&& c
  if common = 0 then ds else
    pushPart d c common 0 (pushPart d c common 1 (pushPart d c common 2
      (pushPart d c common 3 (pushPart d c common 4 (pushPart d c common 5 (pushPart d c common 6 (pushPart d c common 7 ds)))))))

private theorem nextStack_eq (d c : Nat) (ds : List Nat) : nextStack d c ds = next d c ++ ds := by
  let f (p : Fin 8) := if d &&& c &&& slot p != 0 then some (branch d c p) else none
  have push (p : Fin 8) (ps : List (Fin 8)) :
      (p::ps).filterMap f ++ ds = pushPart d c (d &&& c) p (ps.filterMap f ++ ds) := by
    by_cases h : d &&& c &&& slot p = 0 <;> simp [f,pushPart,h]
  change _ = (List.finRange 8).filterMap f ++ ds
  rw [show List.finRange 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [push,List.filterMap_nil,List.nil_append]
  by_cases h : d &&& c = 0
  · simp [nextStack,h,pushPart]
  · simp [nextStack,h]

def packedClauses : List Nat → Nat
  | [] => 0
  | c::cs => (full ^^^ (c &&& full)) ||| (packedClauses cs <<< 128)

private def clauseAt (data i : Nat) := full ^^^ ((data >>> (128*i)) &&& full)

private theorem packedBit (cs : List Nat) (i j : Nat) (hj : j < 128) :
    (packedClauses cs).testBit (128*i+j) = !((cs[i]?.getD full).testBit j) := by
  have fj : full.testBit j = true := (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true hj)
  induction cs generalizing i with
  | nil => simp [packedClauses,fj]
  | cons c cs ih =>
    cases i with
    | zero => simp only [packedClauses,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,
                         Nat.testBit_shiftLeft,Nat.zero_add,Nat.mul_zero,fj,List.getElem?_cons_zero,
                         Option.getD_some,Bool.and_true,Bool.true_xor]
              simp [Nat.not_le.mpr hj]
    | succ i =>
      have big : 128 ≤ 128*(i+1)+j := by omega
      have fz : full.testBit (128*(i+1)+j) = false :=
        (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_false (Nat.not_lt.mpr big))
      simp only [packedClauses,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,
                 fz,Bool.and_false,Bool.false_xor,Bool.false_or,List.getElem?_cons_succ]
      simpa [big,show 128*(i+1)+j-128=128*i+j by omega] using ih i

private theorem unpackHit (cs : List Nat) (i : Nat) (x : Fin 8 → Fin 16)
    (h : ∀ c ∈ cs, hitsClause c x) : hitsClause (clauseAt (packedClauses cs) i) x := by
  have hit : hitsClause (cs[i]?.getD full) x := by
    cases e : cs[i]? with
    | none => exact ⟨0,fullbit _ _⟩
    | some c => exact h _ (List.mem_of_getElem? e)
  obtain ⟨p,hp⟩ := hit
  have lt : pos p x < 128 := by dsimp [pos]; omega
  exact ⟨p,by simp [clauseAt,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,packedBit cs i _ lt,fullbit,hp]⟩

def run (data : Nat) : Nat → Nat → List Nat → Bool
  | 0,_,ds => ds.isEmpty
  | n+1,code,ds => match ds with
    | [] => true
    | d::rest =>
      let c := clauseAt data (code % 65536)
      run data n (code >>> 16) (nextStack d c rest)

theorem run_sound (clauses : List Nat) (x : Fin 8 → Fin 16)
    (hc : ∀ c ∈ clauses, hitsClause c x) (n code ds)
    (ok : run (packedClauses clauses) n code ds = true) (live : ∃ d ∈ ds, holds d x) : False := by
  induction n generalizing code ds with
  | zero => cases ds <;> simp_all [run]
  | succ n ih =>
    cases ds with
    | nil => simp at live
    | cons d rest =>
      let c := clauseAt (packedClauses clauses) (code % 65536)
      have hit : hitsClause c x := unpackHit clauses _ x hc
      change run (packedClauses clauses) n (code >>> 16) (nextStack d c rest) = true at ok
      rw [nextStack_eq] at ok
      apply ih _ _ ok
      obtain ⟨z,hz,alive⟩ := live
      rcases List.mem_cons.mp hz with rfl | h
      · obtain ⟨u,hu,good⟩ := branchExists alive hit
        exact ⟨u,List.mem_append_left _ hu,good⟩
      · exact ⟨z,List.mem_append_right _ h,alive⟩


end RyserNonIntersecting.WhiteSearch.Domains
