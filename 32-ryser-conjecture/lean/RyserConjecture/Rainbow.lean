import RyserConjecture.Projection
import RyserConjecture.MaskReplay

namespace RyserConjecture.Replay

/-- Possible next rows while revealing a six-matching on the last two parts.
The label of a vertex in the matching is the index of its first occurrence. -/
private def products : List (List Nat) → List Row
  | [] => [[]]
  | vs::ds => vs.flatMap fun v => (products ds).map (v::·)

def rainbowNext (A : Board) : Board :=
  let n := A.length
  let opts := (List.range 4).map fun i => (List.range (n+1)).filter fun v => v == n || A.any (fun a => atPart a i == v)
  ((products opts).map (· ++ [n,n])).filter fun x => A.all fun a => overlap x a == 1

def RainbowModel : Nat → Board → Prop
  | 0,A => Nonempty (Model 6 1 A)
  | n+1,A => ∃ x ∈ rainbowNext A, RainbowModel n (x::A)

private theorem products4 {a b c d : List Nat} {w x y z : Nat}
    (h₀ : w ∈ a) (h₁ : x ∈ b) (h₂ : y ∈ c) (h₃ : z ∈ d) :
    [w,x,y,z] ∈ products [a,b,c,d] := by
  apply List.mem_flatMap.mpr
  refine ⟨w,h₀,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,h₁,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨y,h₂,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  apply List.mem_flatMap.mpr
  exact ⟨z,h₃,List.mem_map.mpr ⟨[],by simp [products],rfl⟩⟩

private def label (ls : List Nat) (v : Nat) := if v ∈ ls then ls.idxOf v else ls.length+v
private def recover (ls : List Nat) (i : Nat) := if h : i < ls.length then ls[i] else i-ls.length

private theorem recover_label (ls : List Nat) (v : Nat) : recover ls (label ls v) = v := by
  by_cases h : v ∈ ls
  · simp [label,recover,h,List.idxOf_lt_length_of_mem h]
  · simp [label,recover,h,show ¬ls.length+v < ls.length by omega]

private theorem idx_le (ls : List Nat) (i : Nat) (hi : i < ls.length) : ls.idxOf ls[i] ≤ i := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [List.getElem_cons_succ,List.idxOf_cons]
      split <;> omega

private theorem equalCounts (a b : Fin r → Nat) (f : Fin r → Nat → Nat)
    (inj : ∀ i u v, f i u = f i v ↔ u = v) :
    overlap ((List.finRange r).map fun i => f i (a i)) ((List.finRange r).map fun i => f i (b i)) =
    overlap ((List.finRange r).map a) ((List.finRange r).map b) := by
  simp only [overlap,List.zipWith_map, List.zipWith_self]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases e : a i = b i
  · simp [e]
  · simp [e,beq_eq_false_iff_ne.mpr (fun h => e ((inj i _ _).1 h))]

private theorem get_values (H : PartiteHypergraph r m) (a : Fin m) (i : Fin r) :
    atPart (values H a) i = H.edge a i := by simp [values,atPart,i.isLt]

private theorem rainbow_of_model (M : Model 6 1 []) : RainbowModel 6 [] := by
  obtain ⟨f,matchP⟩ := PartiteHypergraph.projectedMatching_of_noCover M.noCover 4 5
  let ls (i : Fin 6) := (List.finRange 6).map fun j => M.H.edge (f j) i
  let tag (i : Fin 6) := label (ls i)
  have inv (i v) : recover (ls i) (tag i v) = v := recover_label _ _
  have inj (i u v) : tag i u = tag i v ↔ u = v :=
    ⟨fun e => (inv i u).symm.trans ((congrArg (recover (ls i)) e).trans (inv i v)),congrArg _⟩
  let G : PartiteHypergraph 6 M.m := ⟨fun a i => tag i (M.H.edge a i)⟩
  let base : Model 6 1 [] := {
    m := M.m, H := G
    intersect := fun a b => by
      obtain ⟨i,e⟩ := M.intersect a b
      exact ⟨i, (inj i _ _).2 e⟩
    noCover := by
      rintro ⟨S,hs,hit⟩
      apply M.noCover
      let g (p : Fin 6 × Nat) := (p.1,recover (ls p.1) p.2)
      refine ⟨S.map g,by simpa using hs,?_⟩
      intro a
      obtain ⟨p,hp,h⟩ := hit a
      exact ⟨g p,List.mem_map_of_mem hp,(inv _ _).symm.trans (congrArg (recover (ls p.1)) h)⟩
    limited := fun a b => by
      have he := equalCounts (M.H.edge a) (M.H.edge b) tag inj
      change overlap (values G a) (values G b) = overlap (values M.H a) (values M.H b) at he
      dsimp only
      rw [he]
      obtain ⟨h,g | e⟩ := M.limited a b
      · exact ⟨h,Or.inl g⟩
      · refine ⟨h,Or.inr (List.map_congr_left fun i _ => (inj i _ _).2 ?_)⟩
        simpa only [get_values] using congrArg (fun x => atPart x i) e
    present := by simp }
  let row (i : Fin 6) := values G (f i)
  have labelProp (j i : Fin 6) : ∃ k : Fin 6, k.val ≤ j.val ∧
      G.edge (f j) i = k.val ∧ M.H.edge (f k) i = M.H.edge (f j) i := by
    have len : (ls i).length = 6 := by simp [ls]
    have atj : (ls i)[j.val]'(by omega) = M.H.edge (f j) i := by simp [ls]
    have mem : M.H.edge (f j) i ∈ ls i :=
      List.mem_map_of_mem (a := j) (List.mem_finRange j)
    let k := (ls i).idxOf (M.H.edge (f j) i)
    have lo : k < (ls i).length := List.idxOf_lt_length_of_mem mem
    have ej := idx_le (ls i) j.val (by omega)
    rw [atj] at ej
    refine ⟨⟨k,by omega⟩,ej,by simp [G,tag,label,mem,k],?_⟩
    have g := List.getElem_idxOf (xs := ls i) lo
    change (ls i)[k] = _ at g
    simpa only [ls,List.getElem_map,List.getElem_finRange,Fin.cast_mk] using g
  have tailEq (j : Fin 6) (i : Fin 6)
      (h : ∀ a b, M.H.edge (f a) i = M.H.edge (f b) i → a=b) : G.edge (f j) i = j.val := by
    obtain ⟨k,_,eq,g⟩ := labelProp j i
    exact eq.trans (congrArg Fin.val (h _ _ g))
  have build (fuel : Nat) (A : Board) (size : fuel + A.length = 6)
      (rows : ∀ a, a ∈ A ↔ ∃ j : Fin 6, j.val < A.length ∧ row j = a) :
      RainbowModel fuel A := by
    induction fuel generalizing A with
    | zero =>
      refine ⟨{ base with present := ?_ }⟩
      intro a ha
      obtain ⟨j,_,eq⟩ := (rows a).1 ha
      exact ⟨f j,eq⟩
    | succ fuel ih =>
      let j : Fin 6 := ⟨A.length,by omega⟩
      let x := row j
      have mem (i : Fin 6) : G.edge (f j) i ∈ (List.range (A.length+1)).filter
          (fun v => v == A.length || A.any (fun a => atPart a i == v)) := by
        obtain ⟨k,le,eq,g⟩ := labelProp j i
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp [j] at le; omega),?_⟩
        simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true]
        by_cases e : k.val = j.val
        · exact Or.inl (eq.trans e)
        · refine Or.inr ⟨row k,(rows _).2 ⟨k,by dsimp [j] at *; omega,rfl⟩,?_⟩
          exact (get_values G (f k) i).trans ((inj i _ _).2 g)
      have tail4 := tailEq j 4 matchP.1
      have tail5 := tailEq j 5 matchP.2
      have shape : x = [G.edge (f j) 0,G.edge (f j) 1,G.edge (f j) 2,G.edge (f j) 3,A.length,A.length] := by
        simp [x,row,values,show List.finRange 6 = [0,1,2,3,4,5] by decide,tail4,tail5,j]
      refine ⟨x,List.mem_filter.mpr ⟨?_,?_⟩,ih (x::A) (by simp; omega) ?_⟩
      · apply List.mem_map.mpr
        refine ⟨[G.edge (f j) 0,G.edge (f j) 1,G.edge (f j) 2,G.edge (f j) 3],?_,shape.symm⟩
        change _ ∈ products [_,_,_,_]
        apply products4
        · simpa only [show ((0 : Fin 6) : Nat) = 0 by decide] using mem 0
        · simpa only [show ((1 : Fin 6) : Nat) = 1 by decide] using mem 1
        · simpa only [show ((2 : Fin 6) : Nat) = 2 by decide] using mem 2
        · simpa only [show ((3 : Fin 6) : Nat) = 3 by decide] using mem 3
      · apply List.all_eq_true.mpr
        intro a ha
        obtain ⟨k,hk,rfl⟩ := (rows a).1 ha
        have lim := base.limited (f j) (f k)
        change 0 < overlap x (row k) ∧ (overlap x (row k) ≤ 1 ∨ x = row k) at lim
        have ne : x ≠ row k := by
          intro e
          have h := congrArg (fun z => atPart z (4 : Fin 6)) e
          change atPart (values G (f j)) (4 : Fin 6) = atPart (values G (f k)) (4 : Fin 6) at h
          rw [get_values,get_values,tail4,tailEq k 4 matchP.1] at h
          change A.length = k.val at h
          omega
        change (overlap x (row k) == 1) = true
        apply beq_iff_eq.mpr
        exact Nat.le_antisymm (lim.2.resolve_right ne) lim.1
      · intro a
        simp only [List.mem_cons,List.length_cons,rows]
        constructor
        · rintro (rfl | ⟨k,hk,he⟩)
          · exact ⟨j,by simp [j],rfl⟩
          · exact ⟨k,by omega,he⟩
        · rintro ⟨k,hk,rfl⟩
          by_cases e : k.val = A.length
          · exact Or.inl (congrArg row (show k = j from Fin.ext e))
          · exact Or.inr ⟨k,by omega,rfl⟩
  exact build 6 [] rfl (by simp)

theorem linearModel_of_rainbow (closed : ¬ RainbowModel 6 []) : Model 6 1 [] → False :=
  fun m => closed (rainbow_of_model m)

inductive RainbowTree where
  | known (fuel : Nat) (A : Board) (closed : ¬ RainbowModel fuel A)
  | leaf (proofTree : MaskTree 6 1)
  | next (kids : List RainbowTree)

private def together (f : Row → RainbowTree → Bool) : Board → List RainbowTree → Bool
  | [],[] => true
  | x::xs,t::ts => f x t && together f xs ts
  | _,_ => false

private theorem together_spec (f : Row → RainbowTree → Bool) (xs : Board) (ts : List RainbowTree)
    (h : together f xs ts = true) (x) (hx : x ∈ xs) : ∃ t, f x t = true := by
  induction xs generalizing ts with
  | nil => simp at hx
  | cons a as ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hx with e | e
      · exact ⟨t,e ▸ ha⟩
      · exact ih ts ht e

def rainbowCheck : Nat → Board → RainbowTree → Bool
  | n,A,.known k B _ => n == k && A == B
  | 0,A,.leaf t => maskCheck 6 1 3 A t
  | n+1,A,.next kids => together (fun x t => rainbowCheck n (x::A) t) (rainbowNext A) kids
  | _,_,_ => false

theorem rainbowCheck_sound (fuel : Nat) (A : Board) (t : RainbowTree) (h : rainbowCheck fuel A t = true) :
    ¬ RainbowModel fuel A := by
  induction fuel generalizing A t with
  | zero =>
    cases t with
    | known k B closed => simp_all [rainbowCheck]
    | next => contradiction
    | leaf t => exact fun ⟨M⟩ => maskCheck_sound 6 1 3 A t h M
  | succ n ih =>
    cases t with
    | known k B closed => simp_all [rainbowCheck]
    | leaf => contradiction
    | next kids =>
      intro ⟨x,hx,sub⟩
      obtain ⟨t,ht⟩ := together_spec _ _ _ h x hx
      exact ih _ t ht sub

end RyserConjecture.Replay
