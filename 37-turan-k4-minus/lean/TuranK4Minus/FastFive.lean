import TuranK4Minus.ShapeKernel
namespace TuranK4Minus.FastFive
open FlagBound Components Active5 DotScore DegreeRecord Factors Check7

def owner (i : Nat) :=
  if i<starts[8]! then
    if i<starts[5]! then (if i<starts[4]! then 3 else 4)
    else if i<starts[6]! then 5 else if i<starts[7]! then 6 else 7
  else if i<starts[11]! then (if i<starts[9]! then 8 else if i<starts[10]! then 9 else 10)
  else if i<starts[12]! then 11 else if i<starts[13]! then 12 else 13

private theorem member (i) : owner i ∈ types .five := by
  unfold owner
  split <;> (repeat' split) <;> decide

private theorem unique (i : Nat) (t : Nat) (ht : t ∈ types .five) (h : starts[t]! ≤ i ∧ i<starts[t]!+dimensions[t]!) :
    owner i=t := by
  have bound : ∀ t ∈ types .five, starts[t]!+dimensions[t]! ≤ 2048 := by decide +kernel
  have hi := bound t ht
  have all : ∀ i : Fin 2048, ∀ t ∈ types .five, starts[t]! ≤ i.val ∧ i.val<starts[t]!+dimensions[t]! →
      owner i.val=t := by decide +kernel
  exact all ⟨i,by omega⟩ t ht h

private theorem matrix_lookup (a b : Nat) :
    matrix packedLookup .five (a,b) = (q : Int)*packedLookup.dot (owner a) a b := by
  unfold matrix
  congr 1
  let f t := packedLookup.dot t a b
  have one : s (types .five) f = s (types .five) (fun t => if t=owner a then f t else 0) := by
    apply congrArg List.sum; apply List.map_congr_left
    intro t ht
    by_cases eq : t=owner a
    · simp [eq]
    · have off : ¬(starts[t]!≤a ∧ a<starts[t]!+dimensions[t]!) := fun h => eq (unique a t ht h).symm
      have z : ¬(starts[t]! ≤ a ∧ a < starts[t]!+dimensions[t]! ∧ starts[t]! ≤ b ∧ b < starts[t]!+dimensions[t]!) :=
        fun h => off ⟨h.1,h.2.1⟩
      simp only [f,packedLookup,z,ite_false,eq]
  change s (types .five) f = _
  rw [one,Variations.select (types .five) (owner a) f (by decide),ite_eq_left (member a)]

private theorem symmetric (a b : Nat) : matrix packedLookup .five (a,b) = matrix packedLookup .five (b,a) := by
  unfold matrix
  congr 1; apply congrArg List.sum; apply List.map_congr_left; intro t ht
  have bound : ∀ t ∈ types .five, t<14 := by decide
  simp only [packedLookup.eq_sum t (bound t ht)]
  congr 1; funext j; exact Int.mul_comm _ _

def pairTerm (ex : Nat) (e : Nat × Nat) :=
  let a := Factors.flag5 (((ex*Orbit.kernels e.1) >>> 1394) &&& 1048575)
  let b := Factors.flag5 (((ex*Orbit.kernels e.2) >>> 1394) &&& 1048575)
  (q : Int)*packedLookup.dot (owner a) a b

private theorem pair_correct (ex : Nat) (e : Nat × Nat) : pairTerm ex e = fastPiece ex e :=
  (matrix_lookup _ _).symm

def half (m : Nat) := (ActiveData.active m).filter fun e => e.1 < e.2

private theorem doubled : ∀ m : Fin 1024, ActiveData.active m =
    (half m).flatMap (fun e => [e,(e.2,e.1)]) := by decide +kernel

private theorem sum_double (l : List (Nat × Nat)) (ex : Nat) :
    s (l.flatMap (fun e => [e,(e.2,e.1)])) (fastPiece ex) = 2*s l (pairTerm ex) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have swap : fastPiece ex a = fastPiece ex (a.2,a.1) := symmetric _ _
    change fastPiece ex a + (fastPiece ex (a.2,a.1) +
      s (l.flatMap (fun e => [e,(e.2,e.1)])) (fastPiece ex)) = 2*(pairTerm ex a + s l _)
    rw [ih,← swap,pair_correct]; omega

def eval (m ex : Nat) := 2*s (half (m &&& 1023)) (pairTerm ex)
theorem eq_active (m ex : Nat) : eval m ex = Active5.eval m ex := by
  have h : (m &&& 1023)<1024 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  unfold Active5.eval
  rw [doubled ⟨_,h⟩,sum_double]; rfl

def check (k : Part) (j : Nat) :=
  let t := table k
  let m := t.mask j
  let ex := t.expanded j
  let score := match k with
    | .five => eval m ex
    | _ => RouteEval.evaluate k ex
  (ex == ImageGraph.expandedMask m) && (score == ScoreTable.signed (t.score j))

theorem check_eq (k : Part) (j) : check k j = fastShapeOK k j := by
  cases k <;> simp only [check,fastShapeOK,eq_active]

end TuranK4Minus.FastFive
