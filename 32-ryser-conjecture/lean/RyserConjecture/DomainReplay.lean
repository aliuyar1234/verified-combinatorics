import RyserConjecture.Replay

namespace RyserConjecture.Replay.Domains

private def full := 2^96-1
private def lower (p : Nat) := 2^(16*p)-1
private def slot (p : Nat) := (2^16-1) <<< (16*p)
private def pos (p : Fin 6) (x : Fin 6 → Fin 16) := 16*p.val+(x p).val
private def holds (d : Nat) (x : Fin 6 → Fin 16) :=
  ∀ p, d.testBit (pos p x) = true
private def hitsClause (c : Nat) (x : Fin 6 → Fin 16) :=
  ∃ p, c.testBit (pos p x) = true

private theorem fullbit (j : Fin 6) (x : Fin 6 → Fin 16) :
    full.testBit (pos j x) = true := by
  have h : pos j x < 96 := by dsimp [pos]; omega
  exact (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true h)

private theorem slotbit (p j : Fin 6) (x : Fin 6 → Fin 16) :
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

private theorem lowbit (p j : Fin 6) (x : Fin 6 → Fin 16) :
    (lower p).testBit (pos j x) = decide (j.val < p.val) := by
  simp only [lower,Nat.testBit_two_pow_sub_one]
  apply decide_eq_decide.mpr
  dsimp [pos]
  omega

private def branch (d c : Nat) (p : Fin 6) :=
  d &&& (full ^^^ (lower p &&& c)) &&& ((full ^^^ slot p) ||| c)

private def next (d c : Nat) :=
  (List.finRange 6).filterMap fun (p : Fin 6) =>
    if d &&& c &&& slot p != 0 then some (branch d c p) else none

private theorem branchExists {x : Fin 6 → Fin 16} (hd : holds d x) (hc : hitsClause c x) :
    ∃ n ∈ next d c, holds n x := by
  classical
  let P (t : Nat) := ∃ h : t < 6, c.testBit (pos ⟨t,h⟩ x) = true
  have ex : ∃ t, P t := by obtain ⟨p,h⟩ := hc; exact ⟨p,p.isLt,h⟩
  have minimal (t : Nat) (ht : P t) : ∃ s, P s ∧ ∀ j < s, ¬ P j := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases smaller : ∃ j < t, P j
      · obtain ⟨j,hj,h⟩ := smaller
        exact ih j hj h
      · exact ⟨t,ht,fun j hj h => smaller ⟨j,hj,h⟩⟩
  obtain ⟨s,⟨hs,bit⟩,least⟩ := minimal ex.choose ex.choose_spec
  let p : Fin 6 := ⟨s,hs⟩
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

private def pushPart (d c common : Nat) (p : Fin 6) (todo : List Nat) : List Nat :=
  if common &&& slot p != 0 then branch d c p :: todo else todo

private def nextStack (d c : Nat) (ds : List Nat) : List Nat :=
  let common := d &&& c
  if common = 0 then ds else
    pushPart d c common 0 (pushPart d c common 1 (pushPart d c common 2
      (pushPart d c common 3 (pushPart d c common 4 (pushPart d c common 5 ds)))))

private theorem nextStack_eq (d c : Nat) (ds : List Nat) : nextStack d c ds = next d c ++ ds := by
  let f (p : Fin 6) := if d &&& c &&& slot p != 0 then some (branch d c p) else none
  have push (p : Fin 6) (ps : List (Fin 6)) :
      (p::ps).filterMap f ++ ds = pushPart d c (d &&& c) p (ps.filterMap f ++ ds) := by
    by_cases h : d &&& c &&& slot p = 0 <;> simp [f,pushPart,h]
  change _ = (List.finRange 6).filterMap f ++ ds
  rw [show List.finRange 6 = [0,1,2,3,4,5] by decide]
  simp only [push,List.filterMap_nil,List.nil_append]
  by_cases h : d &&& c = 0
  · simp [nextStack,h,pushPart]
  · simp [nextStack,h]

private def packedClauses : List Nat → Nat
  | [] => 0
  | c::cs => (full ^^^ (c &&& full)) ||| (packedClauses cs <<< 96)

private def clauseAt (data i : Nat) := full ^^^ ((data >>> (96*i)) &&& full)

private theorem packedBit (cs : List Nat) (i j : Nat) (hj : j < 96) :
    (packedClauses cs).testBit (96*i+j) = !((cs[i]?.getD full).testBit j) := by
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
      have big : 96 ≤ 96*(i+1)+j := by omega
      have fz : full.testBit (96*(i+1)+j) = false :=
        (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_false (Nat.not_lt.mpr big))
      simp only [packedClauses,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,
                 fz,Bool.and_false,Bool.false_xor,Bool.false_or,List.getElem?_cons_succ]
      simpa [big,show 96*(i+1)+j-96=96*i+j by omega] using ih i

private theorem unpackHit (cs : List Nat) (i : Nat) (x : Fin 6 → Fin 16)
    (h : ∀ c ∈ cs, hitsClause c x) : hitsClause (clauseAt (packedClauses cs) i) x := by
  have hit : hitsClause (cs[i]?.getD full) x := by
    cases e : cs[i]? with
    | none => exact ⟨0,fullbit _ _⟩
    | some c => exact h _ (List.mem_of_getElem? e)
  obtain ⟨p,hp⟩ := hit
  have lt : pos p x < 96 := by dsimp [pos]; omega
  exact ⟨p,by simp [clauseAt,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,packedBit cs i _ lt,fullbit,hp]⟩

private def run (data : Nat) : Nat → Nat → List Nat → Bool
  | 0,_,ds => ds.isEmpty
  | n+1,code,ds => match ds with
    | [] => true
    | d::rest =>
      let c := clauseAt data (code % 256)
      run data n (code >>> 8) (nextStack d c rest)

private theorem run_sound (clauses : List Nat) (x : Fin 6 → Fin 16)
    (hc : ∀ c ∈ clauses, hitsClause c x) (n code ds)
    (ok : run (packedClauses clauses) n code ds = true) (live : ∃ d ∈ ds, holds d x) : False := by
  induction n generalizing code ds with
  | zero => cases ds <;> simp_all [run]
  | succ n ih =>
    cases ds with
    | nil => simp at live
    | cons d rest =>
      let c := clauseAt (packedClauses clauses) (code % 256)
      have hit : hitsClause c x := unpackHit clauses _ x hc
      change run (packedClauses clauses) n (code >>> 8) (nextStack d c rest) = true at ok
      rw [nextStack_eq] at ok
      apply ih _ _ ok
      obtain ⟨z,hz,alive⟩ := live
      rcases List.mem_cons.mp hz with rfl | h
      · obtain ⟨u,hu,good⟩ := branchExists alive hit
        exact ⟨u,List.mem_append_left _ hu,good⟩
      · exact ⟨z,List.mem_append_right _ h,alive⟩


private def union (xs : List Nat) := xs.foldr (· ||| ·) 0
private theorem unionbit (xs : List Nat) (j : Nat) :
    (union xs).testBit j = xs.any (fun n => n.testBit j) := by
  induction xs with
  | nil => simp [union]
  | cons n ns ih => simpa [union,List.any_cons] using congrArg ((n.testBit j) || ·) ih

private def rowBits (r : Row) :=
  union ((List.finRange 6).map fun (i : Fin 6) => 2^(16*i.val + (atPart r i % 16)))

private theorem rowBit (r : Row) (j : Fin 6) (x : Fin 6 → Fin 16) :
    (rowBits r).testBit (pos j x) = decide (atPart r j % 16 = (x j).val) := by
  rw [rowBits,unionbit]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n,hn,hit⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    have e : 16*i.val+atPart r i%16 = pos j x := decide_eq_true_eq.mp (Nat.testBit_two_pow.symm.trans hit)
    dsimp [pos] at e
    have eq : i.val = j.val := by
      have := (x j).isLt
      have := Nat.mod_lt (atPart r i) (by decide : 0 < 16)
      omega
    have h : i = j := Fin.ext eq
    subst i
    omega
  · intro h
    exact ⟨_,List.mem_map_of_mem (a := j) (List.mem_finRange j),
      Nat.testBit_two_pow.trans (decide_eq_true (by dsimp [pos]; rw [h]))⟩

private def queryBits (q : Query) :=
  union (q.map fun (p,v) => 2^(16*p+v))

private def domain (b : Row) (q : Query) :=
  (union ((List.finRange 6).map fun (i : Fin 6) => (2^(atPart b i + 1)-1) <<< (16*i.val))) &&&
    (full ^^^ queryBits q)

private def omitted (r : Row) (q : Query) : Nat :=
  ((q.find? fun (p,v) => atPart r p == v).getD (0,0)).1 % 6

private def clauses (A : Board) (q : Query) (kids : Board) : List Nat :=
  A.flatMap (fun r => [rowBits r,full ^^^ (rowBits r ||| slot (omitted r q))]) ++
  kids.map (fun r => full ^^^ rowBits r)

private theorem choicesBound {ds x : Row} (h : x ∈ choices ds) :
    ds.length = x.length ∧ ∀ i < x.length, atPart x i ≤ atPart ds i := by
  induction ds generalizing x with
  | nil =>
    have e : x = [] := by simpa [choices] using h
    simp [e]
  | cons d ds ih =>
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨len,lo⟩ := ih ht
    refine ⟨by simp [len],?_⟩
    intro i hi
    cases i with
    | zero => exact Nat.le_of_lt_succ (List.mem_range.mp ha)
    | succ i => exact lo _ (by simpa using hi)

private theorem initial {b x : Row} {q : Query} (tag : Fin 6 → Fin 16)
    (eq : ∀ p, (tag p).val = atPart x p)
    (fit : ∀ p : Fin 6, atPart x p ≤ atPart b p)
    (valid : ∀ pair ∈ q, pair.1 < 6 ∧ pair.2 < 16)
    (avoid : hits x q = false) : holds (domain b q) tag := by
  intro p
  have db : (union ((List.finRange 6).map (fun (i : Fin 6) => (2^(atPart b i+1)-1) <<< (16*i.val)))).testBit
      (pos p tag) = true := by
    rw [unionbit,List.any_eq_true]
    refine ⟨_,List.mem_map_of_mem (a := p) (List.mem_finRange p),?_⟩
    simp only [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq,pos]
    have := fit p
    rw [eq]
    omega
  have qb : (queryBits q).testBit (pos p tag) = false := by
    rw [queryBits,unionbit,List.any_eq_false]
    intro m hm
    obtain ⟨⟨i,v⟩,hv,rfl⟩ := List.mem_map.mp hm
    have bound := (valid _ hv).2
    have miss := List.any_eq_false.mp avoid (i,v) hv
    simp only [Nat.testBit_two_pow,pos]
    intro h
    have h := decide_eq_true_eq.mp h
    change (16*i+v : Nat) = 16*p.val+(tag p).val at h
    have : i = p.val := by have := (tag p).isLt; omega
    subst i
    have e : atPart x p = v := by rw [← eq]; omega
    simp [e] at miss
  simp only [domain,Nat.testBit_and,Nat.testBit_xor,db,qb,fullbit,Bool.true_xor,Bool.not_false,Bool.true_and]

private theorem hitClauses {A kids : Board} {q : Query} {x : Row} (tag : Fin 6 → Fin 16)
    (eq : ∀ p, (tag p).val = atPart x p) (M : Model 6 4 (x::A))
    (old : ∀ r ∈ A, r ≠ x ∧ ∀ p : Fin 6, atPart r p < 16)
    (listed : ∀ r ∈ kids, r ≠ x ∧ r.length = 6 ∧ ∀ p : Fin 6, atPart r p < 16) :
    ∀ c ∈ clauses A q kids, hitsClause c tag := by
  obtain ⟨w,hw⟩ := M.present x (by simp)
  have coord (a : Fin M.m) (p : Fin 6) : atPart (values M.H a) p = M.H.edge a p := by
    simp [atPart,values,p.isLt]
  intro c hc
  rcases List.mem_append.mp hc with left | right
  · obtain ⟨r,hr,member⟩ := List.mem_flatMap.mp left
    obtain ⟨a,ha⟩ := M.present r (List.mem_cons_of_mem _ hr)
    obtain ⟨different,small⟩ := old _ hr
    have correspond (p : Fin 6) :
        (rowBits r).testBit (pos p tag) = decide (M.H.edge a p = M.H.edge w p) := by
      have h1 := (congrArg (fun r => atPart r p) ha).symm.trans (coord a p)
      have h2 := (congrArg (fun r => atPart r p) hw).symm.trans (coord w p)
      rw [rowBit,Nat.mod_eq_of_lt (small p),eq,h1,h2]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · obtain ⟨p,e⟩ := M.intersect a w
      exact ⟨p,(correspond p).trans (decide_eq_true e)⟩
    · let skip : Fin 6 := ⟨omitted r q,Nat.mod_lt _ (by decide)⟩
      have someNe : ∃ p, M.H.edge a p ≠ M.H.edge w p := by
        apply Classical.byContradiction
        intro no
        apply different
        exact ha.symm.trans ((List.map_congr_left fun p _ => Classical.byContradiction (fun ne => no ⟨p,ne⟩)).trans hw)
      obtain ⟨p,ne⟩ := someNe
      have ex : ∃ j, j ≠ skip ∧ M.H.edge a j ≠ M.H.edge w j := by
        by_cases h : p = skip
        · subst p
          exact PartiteHypergraph.secondDifference M.intersect M.noCover ne
        · exact ⟨p,h,ne⟩
      obtain ⟨j,other,ne⟩ := ex
      refine ⟨j,?_⟩
      change (full ^^^ (rowBits r ||| slot skip.val)).testBit _ = true
      simp [Nat.testBit_xor,Nat.testBit_or,slotbit,fullbit,correspond,ne,Ne.symm other]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp right
    obtain ⟨ne,len,small⟩ := listed _ hr
    have lx : x.length = 6 := by rw [←hw]; simp [values]
    have ex : ∃ p : Fin 6, atPart r p ≠ atPart x p := by
      apply Classical.byContradiction
      intro hn
      apply ne
      apply List.ext_getElem (len.trans lx.symm)
      intro j h1 h2
      have h : j < 6 := by omega
      have e : atPart r j = atPart x j := Classical.byContradiction fun miss => hn ⟨⟨j,h⟩,miss⟩
      simpa [atPart,h1,h2] using e
    obtain ⟨p,ne⟩ := ex
    exact ⟨p,by simp [Nat.testBit_xor,fullbit,rowBit,Nat.mod_eq_of_lt (small p),eq,ne]⟩


private def localCheck (A kids : Board) (q : Query) (steps prog : Nat) :=
  let b := bounds 6 A
  q.length ≤ 5 && q.all (fun (i,v) => i < 6 && v < atPart b i) &&
  b.all (· < 16) && A.all (fun a => hits a q && a.all (· < 16)) &&
  kids.all (fun a => a.length == 6 && a.all (· < 16)) &&
  run (packedClauses (clauses A q kids)) steps prog [domain b q]

private theorem coordinateSmall (a : Row) (h : a.all (· < 16) = true) (p : Fin 6) :
    atPart a p < 16 := by
  by_cases hi : p.val < a.length
  · simpa [atPart,hi] using decide_eq_true_eq.mp (List.all_eq_true.mp h _ (List.getElem_mem hi))
  · simp [atPart,List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem localSound (M : Model 6 4 A)
    (ok : localCheck A kids q steps prog = true) :
    ∃ x ∈ kids, Nonempty (Model 6 4 (x::A)) := by
  let b := bounds 6 A
  simp only [localCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨len,qok⟩,boundsOk⟩,old⟩,listed⟩,checked⟩ := ok
  obtain ⟨x,hx,avoid,_,⟨S⟩⟩ := step M q len (fun ⟨i,v⟩ h => qok _ h)
  by_cases found : x ∈ kids
  · exact ⟨x,found,⟨S⟩⟩
  obtain ⟨lx,hfit⟩ := choicesBound hx
  have lb : b.length = 6 := by simp [b,bounds]
  have sx : x.length = 6 := lx.symm.trans lb
  have under (p : Fin 6) : atPart b p < 16 := coordinateSmall b (List.all_eq_true.mpr fun a ha =>
    decide_eq_true (boundsOk a ha)) p
  have fit (p : Fin 6) : atPart x p ≤ atPart b p := hfit _ (by omega)
  let tag (p : Fin 6) : Fin 16 := ⟨atPart x p,Nat.lt_of_le_of_lt (fit p) (under p)⟩
  have valid (pair) (h : pair ∈ q) : pair.1 < 6 ∧ pair.2 < 16 := by
    obtain ⟨hi,hv⟩ := qok pair h
    exact ⟨hi,Nat.lt_trans hv (under ⟨_,hi⟩)⟩
  have dom := initial tag (fun _ => rfl) fit valid avoid
  apply False.elim
  apply run_sound (clauses A q kids) tag _ steps prog _ checked ⟨_,by simp [b],dom⟩
  apply hitClauses tag (fun _ => rfl) S
  · intro a ha
    refine ⟨fun eq => ?_,coordinateSmall _ (List.all_eq_true.mpr fun v hv => decide_eq_true ((old a ha).2 v hv))⟩
    have := (old a ha).1
    simp_all
  · intro a ha
    exact ⟨fun e => found (e ▸ ha),(listed a ha).1,coordinateSmall _
      (List.all_eq_true.mpr fun v hv => decide_eq_true ((listed a ha).2 v hv))⟩

inductive DomainTree where
  | known (board : Board) (closed : Model 6 4 board → False)
  | node (q : Query) (steps code : Nat) (children : List (Row × DomainTree))

def domainCheck : Nat → Board → DomainTree → Bool
  | 0,_,_ => false
  | _+1,A,.known b _ => A == b
  | fuel+1,A,.node q n c kids =>
    localCheck A (kids.map Prod.fst) q n c && kids.all fun (x,sub) => domainCheck fuel (x::A) sub

theorem domainCheck_sound (fuel : Nat) (A : Board) (t : DomainTree)
    (ok : domainCheck fuel A t = true) (M : Model 6 4 A) : False := by
  induction fuel generalizing A t with
  | zero => contradiction
  | succ n ih =>
    cases t with
    | known b h =>
      have eq : A = b := beq_iff_eq.mp ok
      exact h (eq ▸ M)
    | node q steps prog kids =>
      obtain ⟨valid,all⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨x,hx,⟨child⟩⟩ := localSound M valid
      obtain ⟨⟨_,t⟩,ht,rfl⟩ := List.mem_map.mp hx
      exact ih _ t (List.all_eq_true.mp all _ ht) child

private def digitsRow (word : Nat) : Row :=
  (List.range 6).map fun i => (word >>> (4*i)) % 16

private def digitsQuery (word : Nat) : Query :=
  (List.range 5).map fun i =>
    let n := word >>> (7*i)
    (n % 8,(n >>> 3) % 16)

private def decode (refs : List DomainTree) : Nat → Nat → List (Row × DomainTree) → List (Row × DomainTree)
  | 0,_,s => s
  | fuel+1,data,s =>
    let row := digitsRow data
    if data.testBit 67 then
      let i := (data >>> 24) % 65536
      decode refs fuel (data >>> 68) ((row,refs[i]?.getD (.node [] 0 0 [])) :: s)
    else
      let q := digitsQuery (data >>> 24)
      let children := (data >>> 59) % 256
      let steps := (data >>> 68) % 1048576
      let tailData := data >>> 88
      let sub := DomainTree.node q steps (tailData % (1 <<< (8*steps))) (s.take children)
      decode refs fuel (tailData >>> (8*steps)) ((row,sub) :: s.drop children)

theorem domainPacked_sound (fuel words data : Nat) (A : Board) (refs : List DomainTree)
    (h : domainCheck fuel A ((decode refs words data []).headD ([],.node [] 0 0 [])).2 = true) :
    Model 6 4 A → False := domainCheck_sound fuel A _ h

end RyserConjecture.Replay.Domains
