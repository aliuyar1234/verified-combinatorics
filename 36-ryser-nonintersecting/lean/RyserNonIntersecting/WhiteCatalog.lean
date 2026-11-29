import RyserNonIntersecting.WhiteModel

namespace RyserNonIntersecting.WhiteSearch
open PartiteHypergraph

private def rotate (flip : Bool) (p : Fin 4) : Fin 4 :=
  if !flip then p else if p = 2 then 3 else if p = 3 then 2 else p

private theorem rotate_inv (flip : Bool) (p : Fin 4) : rotate flip (rotate flip p) = p := by
  revert flip p; decide +kernel

def align (H : PartiteHypergraph 4 m) (flip : Bool) : PartiteHypergraph 4 m :=
  ⟨fun a p => H.edge a (rotate flip p)⟩
private theorem align_matching (H : PartiteHypergraph 4 m) (hm : H.MatchingAtMost 2) (flip) :
    (align H flip).MatchingAtMost 2 := by
  intro ⟨f,hf⟩
  apply hm
  exact ⟨f,fun i j ne ⟨p,eq⟩ => hf i j ne ⟨rotate flip p,by simpa [align,rotate_inv]⟩⟩
private theorem align_no (H : PartiteHypergraph 4 m) (no : ¬H.HasTransversalAtMost 5) (flip) :
    ¬(align H flip).HasTransversalAtMost 5 := by
  rintro ⟨S,hs,hit⟩
  apply no
  refine ⟨S.map (fun p => (rotate flip p.1,p.2)),by simpa,fun i => ?_⟩
  obtain ⟨p,hp,eq⟩ := hit i
  exact ⟨_,List.mem_map_of_mem hp,eq⟩

def digit (w i : Nat) := (w >>> (3*i)) % 8
def part (s : List Nat) (i : Nat) := s[i]?.getD 0

def patterns : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (patterns n).flatMap fun w => ((w ++ [n]).eraseDups).map fun v => w ++ [v]

private theorem patterns_complete (n : Nat) (f : Fin n → Nat) :
    ∃ w ∈ patterns n, w.length = n ∧ (∀ i ∈ w, i < n) ∧
    ∀ a b : Fin n, part w a.val = part w b.val ↔ f a = f b := by
  classical
  induction n with
  | zero => exact ⟨[],by decide,rfl,by simp,fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨w,hw,len,small,rel⟩ := ih (fun i => f i.castSucc)
    let seen := ∃ i : Fin n, f i.castSucc = f (Fin.last n)
    let v := if h : seen then part w h.choose.val else n
    have old (i : Fin n) : part w i.val ∈ w := by
      have hi : i.val < w.length := by omega
      simp [part,hi,List.getElem_mem]
    have matchLast (i : Fin n) : part w i.val = v ↔ f i.castSucc = f (Fin.last n) := by
      by_cases h : seen
      · simp only [v,dite_eq_left h]
        rw [rel,h.choose_spec]
      · have lt := small _ (old i)
        simp only [v,dite_eq_right h]
        exact ⟨fun eq => False.elim (by omega),fun eq => False.elim (h ⟨i,eq⟩)⟩
    have vv : v ∈ w ++ [n] := by
      by_cases h : seen <;> simp [v,h,old]
    refine ⟨w++[v],List.mem_flatMap.mpr ⟨w,hw,List.mem_map.mpr ⟨v,?_,rfl⟩⟩,by simp [len],?_,?_⟩
    · simpa using vv
    · intro z hz
      rcases List.mem_append.mp hz with h|h
      · have := small _ h; omega
      · have eq : z = v := by simpa using h
        rcases List.mem_append.mp vv with hv|hv
        · have := small _ hv; omega
        · simp_all
    · have prev (i : Fin n) : part (w++[v]) i.castSucc.val = part w i.val := by
        simp [part,List.getElem?_append,i.isLt,len]
      have last : part (w++[v]) (Fin.last n).val = v := by simp [part,len]
      intro a b
      refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
      · simp
      · simpa only [last,prev,eq_comm] using matchLast j
      · simpa only [last,prev] using matchLast i
      · simpa only [prev] using rel i j

abbrev Column := Fin 7 → Nat
def col (w : Nat) (i : Fin 7) := digit w i.val
def pick (w : Nat) (i : Fin 7) : Fin 7 := ⟨col w i % 7,by omega⟩
def EqPattern (g h : Column) := ∀ i j, g i = g j ↔ h i = h j
def injective (w : Nat) := ((List.finRange 7).map (pick w)).Nodup

private theorem inj_pick {w} (h : injective w) {i j} (eq : pick w i = pick w j) : i = j := by
  have diff (s t : Fin 7) (lt : s.val < t.val) : pick w s ≠ pick w t := by
    have := List.pairwise_iff_getElem.mp h s.val t.val (by simp) (by simp) lt
    simpa using this
  by_cases lt : i.val < j.val
  · exact False.elim (diff _ _ lt eq)
  · by_cases gt : j.val < i.val
    · exact False.elim (diff _ _ gt eq.symm)
    · exact Fin.ext (by omega)

def maps (g h : Column) (fwd back : Nat) :=
  (List.finRange 7).all fun i => digit fwd (g i) == h i && digit back (h i) == g i

private theorem maps_rel {g h fwd back} (ok : maps g h fwd back = true) : EqPattern g h := by
  simp only [maps,List.all_eq_true,List.mem_finRange,forall_const,Bool.and_eq_true,beq_iff_eq] at ok
  intro i j
  exact ⟨fun eq => (ok i).1.symm.trans ((congrArg (digit fwd) eq).trans (ok j).1),
         fun eq => (ok i).2.symm.trans ((congrArg (digit back) eq).trans (ok j).2)⟩

def checkList (f : α → β → Bool) : List α → List β → Bool
  | [],ys => ys.isEmpty
  | _::_,[] => false
  | x::xs,y::ys => f x y && checkList f xs ys

theorem list_lookup (f : α → β → Bool) (xs : List α) (ys : List β)
    (ok : checkList f xs ys = true) : ∀ x ∈ xs, ∃ y, f x y = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp [checkList] at ok
    | cons b ys =>
      simp only [checkList,Bool.and_eq_true] at ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨b,ok.1⟩
      · exact ih ys ok.2 x h

private instance (w : Nat) : Decidable (injective w) := inferInstanceAs (Decidable (List.Nodup _))

-- Tables encode a permutation in 21 bits and each label map in 21 bits.
def firstCheck (shapes : List Nat) (w : List Nat) (z : Nat) :=
  let index := z%16
  let perm := z>>>4
  decide (index < shapes.length) && decide (injective perm) &&
    maps (fun i => part w (pick perm i).val) (col (part shapes index)) (z>>>25) (z>>>46)

abbrev Shape := Nat × Nat
def seedRow (s : Shape) (i : Fin 7) : Row := [i.val,i.val,col s.1 i,col s.2 i]
def seedBoard (s : Shape) := (List.finRange 7).map (seedRow s)

private theorem realize (H : PartiteHypergraph 4 m) (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 5) (s : Shape) (f : Fin 7 → Fin m)
    (hf : H.ProjectedMatching 0 1 f) (p2 : EqPattern (fun i => H.edge (f i) 2) (col s.1))
    (p3 : EqPattern (fun i => H.edge (f i) 3) (col s.2)) : Nonempty (Model (seedBoard s)) := by
  have mem (a : Row) (h : a ∈ seedBoard s) : ∃ i, seedRow s i = a := by
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact ⟨i,e⟩
  let idx (a : Row) (h : a ∈ seedBoard s) := (mem a h).choose
  refine ⟨fromPattern H hm no _ (fun a h => f (idx a h)) ?_⟩
  intro a ha b hb p
  let i := idx a ha
  let j := idx b hb
  have ea : seedRow s i = a := (mem a ha).choose_spec
  have eb : seedRow s j = b := (mem b hb).choose_spec
  change H.edge (f i) p = H.edge (f j) p ↔ val a p = val b p
  rw [←ea,←eb]
  have cases4 : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases cases4 p with rfl|rfl|rfl|rfl
  · exact ⟨fun h => congrArg Fin.val (hf.1 _ _ h),fun h => congrArg (fun t => H.edge (f t) 0) (Fin.ext h)⟩
  · exact ⟨fun h => congrArg Fin.val (hf.2 _ _ h),fun h => congrArg (fun t => H.edge (f t) 1) (Fin.ext h)⟩
  · exact p2 i j
  · exact p3 i j

def triple (code : Nat) (i : Fin 3) : Fin 7 := ⟨digit code i.val % 7,by omega⟩
def badTriple (u v : Column) (code : Nat) :=
  decide (∀ i j : Fin 3, i ≠ j → let a := triple code i; let b := triple code j
                                  a ≠ b ∧ u a ≠ u b ∧ v a ≠ v b)

def secondCheck (catalog : List Shape) (first : Nat) (w : List Nat) (z : Nat) :=
  let u := col first
  let v := fun i : Fin 7 => part w i.val
  if z%2 = 0 then badTriple u v (z>>>1)
  else
    let index := (z>>>1)%256
    let flip := z.testBit 9
    let perm := z>>>10
    let s := catalog[index]?.getD (0,0)
    index < catalog.length && decide (injective perm) &&
      maps ((if flip then v else u) ∘ pick perm) (col s.1) (z>>>31) (z>>>52) &&
      maps ((if flip then u else v) ∘ pick perm) (col s.2) (z>>>73) (z>>>94)

private theorem second_sound (H : PartiteHypergraph 4 m) (hm : H.MatchingAtMost 2)
    (no : ¬H.HasTransversalAtMost 5) (f : Fin 7 → Fin m) (hf : H.ProjectedMatching 0 1 f)
    {shapes : List Shape} (closed : ∀ s ∈ shapes, Model (seedBoard s) → False)
    {c w cert} (ok : secondCheck shapes c w cert = true)
    (hc : EqPattern (fun i => H.edge (f i) 2) (col c))
    (hw : EqPattern (fun i => H.edge (f i) 3) (fun i => part w i.val)) : False := by
  unfold secondCheck at ok
  dsimp only at ok
  split at ok
  · have h := decide_eq_true_eq.mp ok
    apply hm
    refine ⟨fun i => f (triple (cert>>>1) i),?_⟩
    intro i j ne ⟨p,eq⟩
    obtain ⟨ni,nu,nv⟩ := h i j ne
    have cases4 : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
    rcases cases4 p with rfl|rfl|rfl|rfl
    · exact ni (hf.1 _ _ eq)
    · exact ni (hf.2 _ _ eq)
    · exact nu ((hc _ _).mp eq)
    · exact nv ((hw _ _).mp eq)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hi,inj⟩,m1⟩,m2⟩ := ok
    let index := (cert>>>1)%256
    let s := shapes[index]?.getD (0,0)
    let perm := pick (cert>>>10)
    let flip := cert.testBit 9
    have mem : s ∈ shapes := by simp [s,index,hi,List.getElem_mem]
    apply closed s mem
    let G := align H flip
    have base : G.ProjectedMatching 0 1 (f ∘ perm) := by
      constructor <;> intro i j eq
      · exact inj_pick inj (hf.1 _ _ (by simpa [G,align,rotate,Function.comp_def] using eq))
      · exact inj_pick inj (hf.2 _ _ (by simpa [G,align,rotate,Function.comp_def] using eq))
    apply Classical.choice (realize G (align_matching H hm flip) (align_no H no flip) s (f ∘ perm) base ?_ ?_)
    · intro i j
      have h := maps_rel m1 i j
      cases ef : cert.testBit 9 <;> simp only [ef,Bool.false_eq_true,ite_false,ite_true,
        Function.comp_apply] at h <;> simp [G,align,rotate,flip,ef,perm,s,index] <;>
        first | exact (hc _ _).trans h | exact (hw _ _).trans h
    · intro i j
      have h := maps_rel m2 i j
      cases ef : cert.testBit 9 <;> simp only [ef,Bool.false_eq_true,ite_false,ite_true,
        Function.comp_apply] at h <;> simp [G,align,rotate,flip,ef,perm,s,index] <;>
        first | exact (hc _ _).trans h | exact (hw _ _).trans h

theorem catalog_sound (shapes : List Nat) (catalog : List Shape)
    (first : ∀ w ∈ patterns 7, ∃ cert, firstCheck shapes w cert = true)
    (second : ∀ c ∈ shapes, ∀ w ∈ patterns 7, ∃ cert, secondCheck catalog c w cert = true)
    (closed : ∀ s ∈ catalog, Model (seedBoard s) → False)
    (H : PartiteHypergraph 4 m) (hm : H.MatchingAtMost 2) (no : ¬H.HasTransversalAtMost 5)
    (f : Fin 7 → Fin m) (hf : H.ProjectedMatching 0 1 f) : False := by
  obtain ⟨w,hw,_,_,rel⟩ := patterns_complete 7 (fun i => H.edge (f i) 2)
  obtain ⟨z,ok⟩ := first w hw
  simp only [firstCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hi,inj⟩,mp⟩ := ok
  let c := part shapes (z%16)
  let g := f ∘ pick (z>>>4)
  have base : H.ProjectedMatching 0 1 g :=
    ⟨fun _ _ eq => inj_pick inj (hf.1 _ _ eq),fun _ _ eq => inj_pick inj (hf.2 _ _ eq)⟩
  have hc : EqPattern (fun i => H.edge (g i) 2) (col c) := fun i j =>
    (rel _ _).symm.trans (maps_rel mp i j)
  obtain ⟨v,hv,_,_,rel'⟩ := patterns_complete 7 (fun i => H.edge (g i) 3)
  have mem : c ∈ shapes := by simp [c,part,hi,List.getElem_mem]
  obtain ⟨cert,test⟩ := second c mem v hv
  exact second_sound H hm no g base closed test hc (fun i j => (rel' i j).symm)

theorem lookup_chunks {xs : List α} {P : α → Prop} (width count : Nat)
    (enough : 0 < width ∧ xs.length ≤ width * count)
    (chunks : ∀ i, i < count → ∀ x ∈ (xs.drop (width*i)).take width, P x) : ∀ x ∈ xs, P x := by
  intro x hx
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hx
  let i := j / width
  have hi : i < count := (Nat.div_lt_iff_lt_mul enough.1).mpr (by rw [Nat.mul_comm]; omega)
  have modlt := Nat.mod_lt j enough.1
  have split := Nat.mod_add_div j width
  have off : j % width + width * i = j := split
  have valid : j % width < ((xs.drop (width*i)).take width).length := by
    simp only [List.length_take,List.length_drop]; omega
  have member := List.getElem_mem (l := (xs.drop (width*i)).take width) valid
  have same : ((xs.drop (width*i)).take width)[j%width] = x := by
    simp only [List.getElem_take,List.getElem_drop]
    simpa [Nat.add_comm,off] using eq
  exact chunks i hi x (same ▸ member)

theorem list_cons_all {P : α → Prop} {x : α} {xs : List α} (hx : P x)
    (hs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact hx
  · exact hs _ h

end RyserNonIntersecting.WhiteSearch
