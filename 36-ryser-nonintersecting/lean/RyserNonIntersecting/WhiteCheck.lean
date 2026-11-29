import RyserNonIntersecting.WhiteDomains

namespace RyserNonIntersecting.WhiteSearch
open PartiteHypergraph Domains

abbrev Point := Fin 8 → Fin 16
def slotOf (side : Bool) (p : Fin 4) : Fin 8 := ⟨(if side then 4 else 0) + p.val, by split <;> omega⟩
def encode (x y : Fin 4 → Nat) (i : Fin 8) : Fin 16 :=
  ⟨(if i.val < 4 then x ⟨i.val % 4,by omega⟩ else y ⟨i.val % 4,by omega⟩) % 16,by omega⟩

private theorem value_slot (x y : Fin 4 → Nat) (side p)
    (h : (if side = true then y p else x p) < 16) :
    ((encode x y) (slotOf side p)).val = (if side = true then y p else x p) := by
  cases side <;> simp [slotOf,encode,Nat.mod_eq_of_lt,p.isLt,show ¬4+p.val<4 by omega] at * <;>
    first | omega | simpa [Nat.mod_eq_of_lt,p.isLt] using Nat.mod_eq_of_lt h

def bit (side : Bool) (p : Fin 4) (v : Nat) := 2^(16*(slotOf side p).val+v)
def mask (side : Bool) (a : Row) :=
  (List.finRange 4).foldr (fun p z => bit side p (val a p) ||| z) 0

private theorem mask_hit (side : Bool) (a : Row) (point : Point) (p : Fin 4)
    (eq : (point (slotOf side p)).val = val a p) :
    hitsClause (mask side a) point := by
  refine ⟨slotOf side p,?_⟩
  have aux (ps : List (Fin 4)) (hp : p ∈ ps) :
      (ps.foldr (fun i z => bit side i (val a i) ||| z) 0).testBit (pos (slotOf side p) point) = true := by
    induction ps with
    | nil => simp at hp
    | cons i ps ih =>
      rcases List.mem_cons.mp hp with rfl|hp
      · simp [bit,Nat.testBit_or,pos,eq]
      · simp [Nat.testBit_or,ih hp]
  exact aux _ (List.mem_finRange _)

private theorem hit_left (h : hitsClause c pt) : hitsClause (c ||| d) pt := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by simp [Nat.testBit_or,hi]⟩
private theorem hit_right (h : hitsClause d pt) : hitsClause (c ||| d) pt := by
  rw [Nat.or_comm]; exact hit_left h

/-- The complement of one specified row, confined to the four slots for that row. -/
def different (side : Bool) (a : Row) :=
  (List.finRange 4).foldr (fun p z => ((slot (slotOf side p).val ^^^ bit side p (val a p)) ||| z)) 0

private theorem diff_hit (side : Bool) (a : Row) (pt : Point) (p : Fin 4)
    (ne : (pt (slotOf side p)).val ≠ val a p) : hitsClause (different side a) pt := by
  refine ⟨slotOf side p,?_⟩
  have aux (ps : List (Fin 4)) (hp : p ∈ ps) :
      (ps.foldr (fun i z => (slot (slotOf side i).val ^^^ bit side i (val a i)) ||| z) 0).testBit
        (pos (slotOf side p) pt) = true := by
    induction ps with
    | nil => simp at hp
    | cons i ps ih =>
      rcases List.mem_cons.mp hp with rfl|hp
      · simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_xor,slotbit,decide_true,Bool.true_xor]; simp [bit,pos,Ne.symm ne]
      · simp [Nat.testBit_or,ih hp]
  exact aux _ (List.mem_finRange _)

def differentAt (side : Bool) (p : Fin 4) (v : Nat) :=
  slot (slotOf side p).val ^^^ bit side p v

private theorem diff_at_hit (side : Bool) (p : Fin 4) (v : Nat) (pt : Point)
    (ne : (pt (slotOf side p)).val ≠ v) : hitsClause (differentAt side p v) pt := by
  exact ⟨slotOf side p,by simp only [differentAt,Nat.testBit_xor,slotbit,decide_true,Bool.true_xor]; simp [bit,pos,Ne.symm ne]⟩

private theorem anyMeet (M : Model B) (i j k : Fin M.m) :
    M.H.EdgesIntersect i j ∨ M.H.EdgesIntersect i k ∨ M.H.EdgesIntersect j k := by
  apply Classical.byContradiction
  intro h
  apply M.matching
  let f (a : Fin 3) := if a = 0 then i else if a = 1 then j else k
  refine ⟨f,?_⟩
  intro a b n ⟨p,eq⟩
  have cases3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases cases3 a with rfl|rfl|rfl <;> rcases cases3 b with rfl|rfl|rfl <;>
    simp_all [f,EdgesIntersect] <;> grind

def disjointPairs (B : Board) : List (Row × Row) :=
  match B with
  | [] => []
  | a::bs => ((bs.filter (disj a)).map (fun b => (a,b))) ++ disjointPairs bs

private theorem pair_spec {z} (h : z ∈ disjointPairs B) :
    z.1 ∈ B ∧ z.2 ∈ B ∧ ∀ p, val z.1 p ≠ val z.2 p := by
  induction B with
  | nil => simp [disjointPairs] at h
  | cons a bs ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      obtain ⟨hb,dis⟩ := List.mem_filter.mp hb
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hb,fun p => by simpa [disj] using
        (List.all_eq_true.mp dis p (List.mem_finRange _))⟩
    · obtain ⟨ha,hb,hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hd⟩

def limits (B : Board) : Row :=
  asRow fun p => B.foldr (fun a n => max (val a p + 1) n) 0
private theorem in_bounds (b : Row) (hb : b ∈ B) (p) : val b p < val (limits B) p := by
  simp only [limits,val_asRow]
  induction B with
  | nil => simp at hb
  | cons a bs ih =>
    rcases List.mem_cons.mp hb with rfl|h <;> simp [List.foldr_cons] <;>
      first | omega | exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

def WitnessRow (M : Model B) (side : Bool) (pt : Point) (a : Fin M.m) : Prop :=
  ∀ p v, v < val (limits B) p → ((pt (slotOf side p)).val = v ↔ M.H.edge a p = M.label p v)

private theorem edge_hits (M : Model B) {i j : Fin M.m} (hw : WitnessRow M side pt i) (hc : c ∈ B)
    (real : ∀ p, M.H.edge j p = M.label p (val c p))
    (meet : M.H.EdgesIntersect i j) : hitsClause (mask side c) pt := by
  obtain ⟨p,eq⟩ := meet
  exact mask_hit _ _ _ p ((hw _ _ (in_bounds _ hc _)).mpr (eq.trans (real p)))

private theorem old_pair (M : Model B) {i : Fin M.m} (hw : WitnessRow M side pt i) {z}
    (hz : z ∈ disjointPairs B) : hitsClause (mask side z.1 ||| mask side z.2) pt := by
  obtain ⟨ha,hb,hd⟩ := pair_spec hz
  obtain ⟨j,hj⟩ := M.present _ ha
  obtain ⟨k,hk⟩ := M.present _ hb
  rcases anyMeet M i j k with h|h|⟨p,eq⟩
  · exact hit_left (edge_hits M hw ha hj h)
  · exact hit_right (edge_hits M hw hb hk h)
  · exact False.elim (hd p (M.inj _ _ _ ((hj p).symm.trans (eq.trans (hk p)))))

private theorem both_rows (M : Model B) {i j : Fin M.m} (hx : WitnessRow M false pt i) (hy : WitnessRow M true pt j)
    (miss : ¬M.H.EdgesIntersect i j) (ha : a ∈ B) :
    hitsClause (mask false a ||| mask true a) pt := by
  obtain ⟨k,hk⟩ := M.present _ ha
  rcases anyMeet M i j k with h|h|h
  · exact False.elim (miss h)
  · exact hit_left (edge_hits M hx ha hk h)
  · exact hit_right (edge_hits M hy ha hk h)

abbrev Child := Row × Row

def add (B : Board) (a : Row) := if a ∈ B then B else B ++ [a]
def second (B : Board) (k : Child) :=
  asRow (secondTag (val (limits B)) (val k.1) (val k.2))
def childBoard (B : Board) (pair : Bool) (k : Child) :=
  let C := add B k.1
  if pair then add C (second B k) else C

private theorem add_sub (B : Board) (a : Row) : add B a ⊆ a::B := by
  intro z hz
  unfold add at hz
  split at hz <;> simp_all <;> grind

private theorem asRow_val {a : Row} (h : a.length = 4) : asRow (val a) = a := by
  apply List.ext_getElem (by simp [asRow,h])
  intro i hi hj
  simp [asRow,val,hj]

private theorem negative_row (pt : Point) (side : Bool) (x : Fin 4 → Nat) (a : Row)
    (tag : ∀ p, (pt (slotOf side p)).val = x p) (proper : a.length = 4)
    (h : asRow x ≠ a) : hitsClause (different side a) pt := by
  classical
  have ex : ∃ p, x p ≠ val a p := by
    apply Classical.byContradiction; intro no
    have eq : x = val a := funext fun p => Classical.byContradiction fun ne => no ⟨p,ne⟩
    exact h (eq ▸ asRow_val proper)
  obtain ⟨p,ne⟩ := ex
  exact diff_hit _ _ _ p (tag p ▸ ne)

private theorem forbid_pair (M : Model B) {a b : Fin M.m} {x y : Fin 4 → Nat}
    (miss : ¬M.H.EdgesIntersect a b) (hx : Tags M.label (val (limits B)) x (M.H.edge a))
    (hy : Tags M.label (val (limits B)) y (M.H.edge b)) (k : Child)
    (close : Model (childBoard B true k) → False) : ¬(asRow x = k.1 ∧ asRow y = k.2) := by
  rintro ⟨ex,ey⟩
  obtain ⟨N⟩ := lift_pair M miss (fun _ h => in_bounds _ h) hx hy
  apply close
  apply N.restrict
  intro z hz
  have w := add_sub _ _ hz
  change z ∈ second B k :: add B k.1 at w
  rcases List.mem_cons.mp w with rfl|h
  · have back (u : Fin 4 → Nat) : val (asRow u) = u := funext (val_asRow u)
    simp [second,←ex,←ey,back]
  · have mem := add_sub _ _ h
    exact List.mem_cons_of_mem _ (ex ▸ mem)

def pairClauses (B : Board) (side : Bool) :=
  (disjointPairs B).map fun (a,b) => mask side a ||| mask side b

def extraClauses (B : Board) :=
  (B.map fun a => mask false a ||| mask true a) ++
  (List.finRange 4).flatMap fun p => (List.range (val (limits B) p)).map fun v =>
    differentAt false p v ||| differentAt true p v

def childClauses (pair : Bool) (k : Child) :=
  if pair then [different false k.1 ||| different true k.2,
                different false k.2 ||| different true k.1]
  else [different false k.1]

def clauses (B : Board) (pair : Bool) (kids : List Child) :=
  pairClauses B false ++ (if pair then pairClauses B true ++ extraClauses B else []) ++
  kids.flatMap (childClauses pair)

-- A unary mask restricts one slot. The initial domain intersects these
-- masks with the old-or-fresh bound in every coordinate.
def start (B : Board) (q : Query) :=
  (List.finRange 8).foldr (fun i z =>
    let p : Fin 4 := ⟨i.val%4,by omega⟩
    let vs := (List.range (val (limits B) p + 1)).filter fun v => (p,v) ∉ q
    let mask := vs.foldr (fun v m => 2^(16*i.val+v) ||| m) 0
    mask ||| z) 0

private theorem fold_or_bit {α : Type} (ls : List α) (f : α → Nat) (n : Nat) (a : α)
    (mem : a ∈ ls) (hit : (f a).testBit n = true) :
    (ls.foldr (fun x m => f x ||| m) 0).testBit n = true := by
  induction ls with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · simp [Nat.testBit_or,hit]
    · simp [Nat.testBit_or,ih h]

private theorem start_ok (B : Board) (q : Query) (pt : Point)
    (ok : ∀ i, let p : Fin 4 := ⟨i.val%4,by omega⟩
               (pt i).val ≤ val (limits B) p ∧ (p,(pt i).val) ∉ q) :
    holds (start B q) pt := by
  intro i
  apply fold_or_bit (a := i) (mem := List.mem_finRange i)
  apply fold_or_bit (a := (pt i).val)
  · simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by have := (ok i).1; omega,(ok i).2⟩
  · simp [pos]

def checked (B : Board) (pair : Bool) (q : Query) (kids : List Child) (steps code : Nat) :=
  q.length ≤ (if pair then 2 else 5) &&
  (List.finRange 4).all (fun p => val (limits B) p < 16) &&
  q.all (fun z => z.2 < val (limits B) z.1) &&
  kids.all (fun k => k.1.length == 4 && (!pair || k.2.length == 4)) &&
  run (packedClauses (clauses B pair kids)) steps code [start B q]

theorem step (B : Board) (pair : Bool) (q : Query) (kids : List Child) (steps code : Nat)
    (ok : checked B pair q kids steps code = true)
    (close : ∀ k ∈ kids, Model (childBoard B pair k) → False) : Model B → False := by
  classical
  intro M
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const] at ok
  obtain ⟨⟨⟨⟨size,bound⟩,qvalid⟩,proper⟩,finished⟩ := ok
  let avoid (e : Fin M.m) := ∀ z ∈ q, M.H.edge e z.1 ≠ M.label z.1 z.2
  have get : ∃ a b, avoid a ∧ avoid b ∧ (pair = true → ¬M.H.EdgesIntersect a b) := by
    cases pair with
    | true =>
      obtain ⟨a,b,miss,ha,hb⟩ := M.forcePair q size
      exact ⟨a,b,ha,hb,fun _ => miss⟩
    | false =>
      obtain ⟨a,ha⟩ := M.forceOne q size
      exact ⟨a,a,ha,ha,by simp⟩
  obtain ⟨a,b,avoidA,avoidB,separate⟩ := get
  let d := val (limits B)
  obtain ⟨x,hx⟩ := tag_exists M.label M.inj d (M.H.edge a)
  obtain ⟨y,hy⟩ := tag_exists M.label M.inj d (M.H.edge b)
  let pt := encode x y
  have smallX (p) : x p < 16 := Nat.lt_of_le_of_lt (hx p).1 (bound p)
  have smallY (p) : y p < 16 := Nat.lt_of_le_of_lt (hy p).1 (bound p)
  have tx (p) : (pt (slotOf false p)).val = x p := value_slot x y false p (smallX p)
  have ty (p) : (pt (slotOf true p)).val = y p := value_slot x y true p (smallY p)
  have wx : WitnessRow M false pt a := fun p v hv => tx p ▸ (hx p).2 v hv
  have wy : WitnessRow M true pt b := fun p v hv => ty p ▸ (hy p).2 v hv
  have startLive : holds (start B q) pt := by
    apply start_ok
    intro i
    let p : Fin 4 := ⟨i.val%4,by omega⟩
    by_cases h : i.val < 4
    · have eq : slotOf false p = i := Fin.ext (by simp [p,slotOf,Nat.mod_eq_of_lt h])
      have rt : (pt i).val = x p := eq ▸ tx p
      exact ⟨rt ▸ (hx p).1,fun hit => avoidA _ hit (((hx p).2 _ (qvalid _ hit)).mp rt.symm)⟩
    · have eq : slotOf true p = i := Fin.ext (by dsimp [p,slotOf]; omega)
      have rt : (pt i).val = y p := eq ▸ ty p
      exact ⟨rt ▸ (hy p).1,fun hit => avoidB _ hit (((hy p).2 _ (qvalid _ hit)).mp rt.symm)⟩
  apply run_sound (clauses B pair kids) pt _ steps code _ finished ⟨_,List.mem_cons_self,startLive⟩
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · rcases List.mem_append.mp h with base|extra
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp base
      exact old_pair M wx hz
    · cases pair with
      | false => simp at extra
      | true =>
        rcases List.mem_append.mp extra with other|extra
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp other
          exact old_pair M wy hz
        rcases List.mem_append.mp extra with meet|diff
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp meet
          exact both_rows M wx wy (separate rfl) hr
        · obtain ⟨p,_,hs⟩ := List.mem_flatMap.mp diff
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
          have lt := List.mem_range.mp hv
          by_cases ex : (pt (slotOf false p)).val = v
          · apply hit_right
            apply diff_at_hit
            intro ey
            exact separate rfl ⟨p,((wx p v lt).mp ex).trans ((wy p v lt).mp ey).symm⟩
          · exact hit_left (diff_at_hit _ _ _ _ ex)
  · obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp h
    have pk := proper k hk
    have first : k.1.length = 4 := beq_iff_eq.mp pk.1
    cases pair with
    | false =>
      have eq : c = different false k.1 := by simpa [childClauses] using mem
      subst c
      apply negative_row pt false x k.1 tx first
      intro ex
      obtain ⟨N⟩ := lift_one M (fun _ h => in_bounds _ h) hx
      exact close k hk (N.restrict (ex ▸ add_sub B k.1))
    | true =>
      have secondLen : k.2.length = 4 := by simpa using pk.2
      have alt : c = different false k.1 ||| different true k.2 ∨
                 c = different false k.2 ||| different true k.1 := by simpa [childClauses] using mem
      rcases alt with rfl|rfl
      · by_cases ex : asRow x = k.1
        · exact hit_right (negative_row pt true y k.2 ty secondLen (fun ey =>
            forbid_pair M (separate rfl) hx hy k (close k hk) ⟨ex,ey⟩))
        · exact hit_left (negative_row pt false x _ tx first ex)
      · by_cases ey : asRow y = k.1
        · apply hit_left
          exact negative_row pt false x _ tx secondLen (fun ex =>
            forbid_pair M (fun ⟨p,e⟩ => separate rfl ⟨p,e.symm⟩) hy hx k (close k hk) ⟨ey,ex⟩)
        · exact hit_right (negative_row pt true y _ ty first ey)

end RyserNonIntersecting.WhiteSearch
