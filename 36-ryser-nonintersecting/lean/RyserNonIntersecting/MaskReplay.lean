import RyserNonIntersecting.Replay

namespace RyserNonIntersecting.Replay

private def volume (ds : Row) := ds.prod

private def index : Row → Row → Nat
  | _::ds, v::xs => v * volume ds + index ds xs
  | _, _ => 0

private def fits : Row → Row → Prop
  | [], [] => True
  | d::ds,x::xs => x < d ∧ fits ds xs
  | _, _ => False

private theorem index_lt {ds xs} (h : fits ds xs) : index ds xs < volume ds := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp_all [index,volume,fits]
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨hd,hs⟩ := h
      have ht := ih hs
      have hm := Nat.mul_le_mul_right (volume ds) hd
      simp only [index,volume,List.prod_cons] at *
      rw [Nat.succ_mul] at hm
      omega

/-- Replicate one block of bits at each selected position. -/
private def blocks (s base : Nat) : List Bool → Nat
  | [] => 0
  | b::bs => (if b then base else 0) ||| ((blocks s base bs) <<< s)

private theorem block_hi {s base : Nat} (hb : ∀ j, s ≤ j → base.testBit j = false)
    (bs : List Bool) (j : Nat) (hj : bs.length*s ≤ j) : (blocks s base bs).testBit j = false := by
  induction bs generalizing j with
  | nil => simp [blocks]
  | cons b bs ih =>
    simp only [List.length_cons,Nat.succ_mul] at hj
    have hsj : s ≤ j := by omega
    have ht := ih (j-s) (by omega)
    cases b <;> simp [blocks, Nat.testBit_shiftLeft, hsj, hb j hsj,ht]

private theorem block_bit {s base : Nat} (hb : ∀ j, s ≤ j → base.testBit j = false)
    (bs : List Bool) (v j : Nat) (hj : j < s) :
    (blocks s base bs).testBit (v*s+j) = (bs[v]?.getD false && base.testBit j) := by
  induction bs generalizing v with
  | nil => simp [blocks]
  | cons b bs ih =>
    cases v with
    | zero => cases b <;> simp [blocks, Nat.testBit_shiftLeft, Nat.not_le.mpr hj]
    | succ v =>
      have hsj : s ≤ (v+1)*s+j := by rw [Nat.succ_mul]; omega
      have eq : (v+1)*s+j-s = v*s+j := by rw [Nat.succ_mul]; omega
      cases b <;> simp [blocks, Nat.testBit_shiftLeft, hsj,hb _ hsj,eq,ih]

private def full (ds : Row) := 2^(volume ds)-1

/-- A bit for each possible row selecting label v in part i. -/
private def col : Row → Nat → Nat → Nat
  | [], _, _ => 0
  | d::ds, 0, v => blocks (volume ds) (full ds) ((List.range d).map (· == v))
  | d::ds, i+1, v => blocks (volume ds) (col ds i v) (List.replicate d true)

private theorem col_hi (ds : Row) (i v j : Nat) (h : volume ds ≤ j) :
    (col ds i v).testBit j = false := by
  induction ds generalizing i j with
  | nil => simp [col]
  | cons d ds ih =>
    cases i with
    | zero =>
      apply block_hi (fun j hj => by simp [full,Nat.not_lt.mpr hj])
      simpa [volume] using h
    | succ i =>
      apply block_hi (fun j hj => by
        exact ih i j hj)
      simpa [volume] using h

private theorem col_bit {ds xs : Row} (h : fits ds xs) (i v : Nat) (hi : i < ds.length) :
    (col ds i v).testBit (index ds xs) = (atPart xs i == v) := by
  induction ds generalizing xs i with
  | nil => simp at hi
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨hx,hs⟩ := h
      have ht := index_lt hs
      cases i with
      | zero =>
        rw [col,index,block_bit (fun j hj => by simp [full,Nat.not_lt.mpr hj]) _ _ _ ht]
        simp [atPart, full, ht, hx]
      | succ i =>
        rw [col,index,block_bit (col_hi ds i v) _ _ _ ht]
        simpa [atPart, hx] using ih hs i (by simpa using hi)

private def union (ms : List Nat) := ms.foldr (· ||| ·) 0

private theorem union_bit (ms : List Nat) (j : Nat) :
    (union ms).testBit j = ms.any (fun m => m.testBit j) := by
  induction ms with
  | nil => simp [union]
  | cons m ms ih => simpa [union,List.any_cons] using congrArg (m.testBit j || ·) ih

private def threshold (univ : Nat) : Nat → List Nat → Nat
  | 0,_ => univ
  | _+1,[] => 0
  | t+1,b::bs => (b &&& threshold univ t bs) ||| threshold univ (t+1) bs

private theorem threshold_bit (u j) (h : u.testBit j = true) (n) (ms : List Nat) :
    (threshold u n ms).testBit j = decide (n ≤ (ms.map (fun m => m.testBit j)).count true) := by
  induction ms generalizing n with
  | nil => cases n <;> simp [threshold,h]
  | cons a as ih =>
    cases n with
    | zero => simp [threshold,h]
    | succ n =>
      cases e : a.testBit j <;> simp [threshold,ih,e] <;> omega

private def rowCols (ds a : Row) := (List.range ds.length).map fun i => col ds i (atPart a i)

private theorem fits_length {ds x} (h : fits ds x) : x.length = ds.length := by
  induction ds generalizing x with
  | nil => cases x <;> simp_all [fits]
  | cons d ds ih => cases x <;> simp_all [fits]

private theorem choices_fit {ds x : Row} (h : x ∈ choices ds) : fits (ds.map (·+1)) x := by
  induction ds generalizing x with
  | nil => simp [choices] at h; subst x; trivial
  | cons d ds ih =>
    obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨xs,hs,rfl⟩ := List.mem_map.mp hx
    exact ⟨List.mem_range.mp hv,ih hs⟩

private theorem colBits {ds x} (h : fits ds x) (a : Row) (ha : a.length = ds.length) :
    (rowCols ds a).map (fun m => m.testBit (index ds x)) = x.zipWith (· == ·) a := by
  have hx := fits_length h
  apply List.ext_getElem
  · simp [rowCols,hx,ha]
  · intro i h₁ h₂
    have hi : i < ds.length := by simpa [rowCols] using h₁
    simp [rowCols,List.getElem_zipWith,col_bit h _ _ hi,atPart,
      show i < a.length by omega, show i < x.length by omega]

private def inter (u : Nat) (ms : List Nat) := ms.foldr (· &&& ·) u

private theorem inter_bit (u j) (h : u.testBit j = true) (ms : List Nat) :
    (inter u ms).testBit j = ms.all (fun m => m.testBit j) := by
  induction ms with
  | nil => simpa [inter] using h
  | cons m ms ih => simpa [inter,List.all_cons] using congrArg (m.testBit j && ·) ih

private def rowMask (ds a : Row) := inter (full ds) (rowCols ds a)

private theorem rowMask_bit {ds x} (h : fits ds x) (a : Row) (ha : a.length = ds.length) :
    (rowMask ds a).testBit (index ds x) = true ↔ x = a := by
  have hu : (full ds).testBit (index ds x) = true := by simp [full,index_lt h]
  rw [rowMask,inter_bit _ _ hu,List.all_eq_true]
  constructor
  · intro he
    apply List.ext_getElem ((fits_length h).trans ha.symm)
    intro i hx hia
    have hi : i < ds.length := by omega
    have hm : col ds i (atPart a i) ∈ rowCols ds a :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    simpa [col_bit h _ _ hi,atPart,hx,hia] using he _ hm
  · rintro rfl m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    simp [col_bit h _ _ (List.mem_range.mp hi)]

private def allowed (ds : Row) (k : Nat) (A : Board) (q : Query) : Nat :=
  let u := full ds
  let forbidden := union (q.map fun (i,v) => col ds i v)
  let perRow := A.map fun a =>
    let cs := rowCols ds a
    union cs &&& ((u ^^^ threshold u (k+1) cs) ||| rowMask ds a)
  (u ^^^ forbidden) &&& inter u perRow

private theorem allowed_bit {ds x} (h : fits ds x) (k) (A : Board) (q : Query)
    (ha : ∀ a ∈ A, a.length = ds.length) (hq : ∀ p ∈ q, p.1 < ds.length)
    (avoid : hits x q = false) (ok : permits k A x = true) :
    (allowed ds k A q).testBit (index ds x) = true := by
  let j := index ds x
  have hu : (full ds).testBit j = true := by simp [full,j,index_lt h]
  have hn : (union (q.map fun (i,v) => col ds i v)).testBit j = false := by
    rw [union_bit,List.any_eq_false]
    intro m hm
    obtain ⟨⟨i,v⟩,hp,rfl⟩ := List.mem_map.mp hm
    have ne := List.any_eq_false.mp avoid (i,v) hp
    simpa [j,col_bit h _ _ (hq _ hp)] using ne
  change (allowed ds k A q).testBit j = true
  simp only [allowed,Nat.testBit_and,Nat.testBit_xor,hu,hn,inter_bit _ _ hu,
    Bool.true_xor,Bool.not_false,Bool.true_and,List.all_map,List.all_eq_true]
  intro a ham
  have good := List.all_eq_true.mp ok a ham
  have hc := colBits h a (ha a ham)
  have hpos : (union (rowCols ds a)).testBit j = true := by
    rw [union_bit,List.any_eq_true]
    have ht : true ∈ (rowCols ds a).map (fun m => m.testBit j) := by
      rw [show (rowCols ds a).map (fun m => m.testBit j) = _ from hc]
      apply List.count_pos_iff.mp
      simpa [overlap] using (Bool.and_eq_true_iff.mp good).1
    obtain ⟨v,hv,he⟩ := List.mem_map.mp ht
    exact ⟨v,hv,he⟩
  have hk := (Bool.and_eq_true_iff.mp good).2
  simp only [Bool.or_eq_true, decide_eq_true_eq,beq_iff_eq] at hk
  change ((_ &&& _) : Nat).testBit j = true
  rw [Nat.testBit_and, hpos, Bool.true_and, Nat.testBit_or, Nat.testBit_xor, hu,
    threshold_bit _ _ hu, show (rowCols ds a).map (fun m => m.testBit j) = _ from hc]
  rcases hk with cap | same
  · have : ¬ k+1 ≤ (x.zipWith (· == ·) a).count true := by change overlap x a ≤ k at cap; unfold overlap at cap; omega
    simp [this]
  · simp [(rowMask_bit h a (ha a ham)).2 same,j]

inductive MaskTree (r k : Nat) where
  | known (board : Board) (closed : Model r k board → False)
  | node (query : Query) (children : List (Row × MaskTree r k))

def maskCheck (r k : Nat) : Nat → Board → MaskTree r k → Bool
  | 0, _, _ => false
  | _+1,A,.known B _ => A == B
  | fuel+1,A,.node q kids =>
    let b := bounds r A
    let ds := b.map (·+1)
    let legal := allowed ds k A q
    let found := union (kids.map fun p => rowMask ds p.1)
    q.length ≤ r-1 && q.all (fun (i,v) => i < r && v < atPart b i) &&
    (legal &&& found == legal) &&
    kids.all fun (x,t) => x.length == r && maskCheck r k fuel (x::A) t

theorem maskCheck_sound (r k fuel : Nat) (A : Board) (t : MaskTree r k)
    (h : maskCheck r k fuel A t = true) (M : Model r k A) : False := by
  induction fuel generalizing A t with
  | zero => contradiction
  | succ fuel ih =>
    cases t with
    | known B closed =>
      have e : A = B := beq_iff_eq.mp h
      exact closed (e ▸ M)
    | node q kids =>
      simp only [maskCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
      obtain ⟨x,hx,hh,hp,⟨next⟩⟩ := step M q h.1.1.1 (fun ⟨i,v⟩ hi => h.1.1.2 _ hi)
      let ds := (bounds r A).map (·+1)
      have hd : ds.length = r := by simp [ds,bounds]
      have fit : fits ds x := choices_fit hx
      have ha (a) (ham : a ∈ A) : a.length = ds.length := by
        obtain ⟨e,rfl⟩ := M.present a ham
        simp [values,hd]
      have hc := allowed_bit fit k A q ha (fun p hp => by rw [hd]; exact (h.1.1.2 p hp).1) hh hp
      have he := congrArg (fun m : Nat => m.testBit (index ds x)) h.1.2
      change ((allowed ds k A q &&& union (kids.map fun p => rowMask ds p.1)).testBit (index ds x)) = (allowed ds k A q).testBit (index ds x) at he
      simp only [Nat.testBit_and, hc, Bool.true_and, union_bit,List.any_eq_true] at he
      obtain ⟨m,hm,ht⟩ := he
      obtain ⟨⟨y,t⟩,hy,rfl⟩ := List.mem_map.mp hm
      obtain ⟨len,sub⟩ := h.2 (y,t) hy
      have ex := (rowMask_bit fit y (len.trans hd.symm)).1 ht
      subst y
      exact ih _ _ sub next

end RyserNonIntersecting.Replay
