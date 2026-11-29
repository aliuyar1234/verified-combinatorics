import TuranK4Minus.OrbitRule
import TuranK4Minus.JointBound

namespace TuranK4Minus.MatrixScore
open FlagBound Orders Layout7 DotScore Components Canon7 Group7 Contracted RouteEval RouteFacts

/-- The finite score sees the Gram entries. Their integer factors supply positivity
for the sampling theorem on graphs of arbitrary order. -/
structure Gram where
  coef : Nat → Nat → Nat → Int
  weight : Nat → Nat
  dot : Nat → Nat → Nat → Int
  correct : ∀ t, t<14 → ∀ a b, dot t a b =
    s (List.range Factors.dimensions[t]!) (fun j => coef t j a * coef t j b)

def Gram.row (m : Gram) (t j : Nat) : Row :=
  if t=0 then .one (fun H => m.coef t j (Factors.flag1 (GramRecord.flagMask 4 4 H)))
  else if t<3 then .three (fun H => m.coef t j (Factors.flag3 (GramRecord.flagMask 5 10 H)))
  else .five (fun H => m.coef t j (Factors.flag5 (GramRecord.flagMask 6 20 H)))

def Gram.rows (m : Gram) := (List.range 14).flatMap fun t =>
  (List.range Factors.dimensions[t]!).map fun j => (m.weight t,m.row t j)

def part : Kind → Part | .one => .one | .three => .three | .five => .five
def Gram.value (m : Gram) (k : Kind) (ids : Nat × Nat) :=
  s (types k) (fun t => (m.weight t : Int)*m.dot t ids.1 ids.2)

private theorem term_eq (m : Gram) (t : Nat) (ht : t<14) (G : Hypergraph3 7)
    (l : Layout) (hl : l ∈ layouts) :
    s (List.range Factors.dimensions[t]!) (fun j => rowValue (m.row t j) G l) =
      m.dot t (keys (family t) G l).1 (keys (family t) G l).2 := by
  have len := (arranged_perm 7 labels l rfl hl).length_eq.symm
  match l with
  | [a,b,c,d,e,f,g] =>
    rw [m.correct t ht]
    congr 1; funext j
    by_cases h : t=0
    · simp [family,Gram.row,h,keys,rowValue,Row.term]
    · by_cases h' : t<3 <;> simp [family,Gram.row,h,h',keys,rowValue,Row.term]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    _::_::_::_::_::_::_::_::_ => simp [labels] at len <;> omega

private theorem sums_flat (l : List α) (g : α → List β) (f : β → Int) :
    s (l.flatMap g) f = s l (fun t => s (g t) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [s] using congrArg (s (g a) f + ·) ih

theorem at_layout (m : Gram) (p q : Nat) (G : Hypergraph3 7) (l : Layout) (hl : l ∈ layouts) :
    raw p q m.rows G l = edgeTerm p q G l +
      s [.one,.three,.five] (fun k => m.value k (keys k G l)) := by
  have rowEq : raw p q m.rows G l = edgeTerm p q G l +
      s m.rows (fun wr => (wr.1 : Int)*rowValue wr.2 G l) := by
    have len := (arranged_perm 7 labels l rfl hl).length_eq.symm
    match l with
    | [_,_,_,_,_,_,_] => rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
      _::_::_::_::_::_::_::_::_ => simp [labels] at len <;> omega
  rw [rowEq]; congr 1
  rw [Gram.rows,sums_flat]
  have eqt (t) (ht : t ∈ List.range 14) : s ((List.range Factors.dimensions[t]!).map (fun j => (m.weight t,m.row t j)))
      (fun wr => (wr.1 : Int)*rowValue wr.2 G l) =
      (m.weight t : Int)*m.dot t (keys (family t) G l).1 (keys (family t) G l).2 := by
    rw [← term_eq m t (List.mem_range.mp ht) G l hl,← s_mul]
    simp only [s,List.map_map,Function.comp_def]
  have sums : s (List.range 14) (fun t => s ((List.range Factors.dimensions[t]!).map (fun j => (m.weight t,m.row t j)))
      (fun wr => (wr.1 : Int)*rowValue wr.2 G l)) =
      s (List.range 14) (fun t => (m.weight t : Int)*m.dot t (keys (family t) G l).1 (keys (family t) G l).2) :=
    congrArg List.sum (List.map_congr_left eqt)
  rw [sums]
  have groups : List.range 14 = ([.one,.three,.five] : List Kind).flatMap types := by decide
  change s (List.range 14) _ = _
  rw [groups,sums_flat]
  apply congrArg List.sum; apply List.map_congr_left; intro k _
  apply congrArg List.sum; apply List.map_congr_left; intro t ht
  have fam (u : Kind) : ∀ v ∈ types u, family v = u := by
    cases u <;> simp [types,family] <;> intros <;> omega
  rw [fam k t ht]

private theorem projection_id (k : Kind) (l : Layout) (m : Nat) (p : Fin 5040)
    (orient : l.map (vertex p) = labels) :
    (keys k (graph m) l).1 = idOf k (Orbit.image p m &&& prefixMask k) := by
  have he := keys_map k (graph (Orbit.image p m)) (vertex p) l
  rw [ImageGraph.pull_image,orient] at he
  rw [he,Prefix7.keys]
  cases k
  · simpa only [prefixMask,idOf] using congrArg Factors.flag1 (Nat.and_two_pow_sub_one_eq_mod _ 4).symm
  · simpa only [prefixMask,idOf] using congrArg Factors.flag3 (Nat.and_two_pow_sub_one_eq_mod _ 10).symm
  · simpa only [prefixMask,idOf] using congrArg Factors.flag5 (Nat.and_two_pow_sub_one_eq_mod _ 20).symm

def Gram.rule (m : Gram) (k : Kind) : OrbitRule.Rule (part k) where
  term G l := m.value k (keys k G l)
  value a b := m.value k (idOf k a,idOf k b)
  map G u l := by rw [keys_map]
  reference mask e h := by
    simp only [refTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    have hkind : (part k).kind=k := by cases k <;> rfl
    rw [hkind] at h
    have first := projection_id k e.1 mask (asPerm e.2.1) h.1.1.1.1.1
    have other := projection_id k (swapTails k e.1) mask (asPerm e.2.2) h.1.1.1.1.2
    have swap : (keys k (graph mask) (swapTails k e.1)).1 = (keys k (graph mask) e.1).2 := by
      generalize e.1=l
      match l with
      | [_,_,_,_,_,_,_] => cases k <;> rfl
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
        _::_::_::_::_::_::_::_::_ => rfl
    rw [swap] at other
    simp only [asPerm,Nat.mod_eq_of_lt h.1.1.1.2,Nat.mod_eq_of_lt h.1.1.2] at first other
    have eq : keys k (graph mask) e.1 =
        (idOf k (Orbit.image e.2.1 mask &&& prefixMask k),idOf k (Orbit.image e.2.2 mask &&& prefixMask k)) :=
      Prod.ext first other
    rw [eq]
    cases k <;> rfl

end TuranK4Minus.MatrixScore
