import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Triangular
noncomputable def piece (g start len : Nat) := total (List.range len) fun k =>
  if cls (start+k)=g then total shifts (fun d => raw d (start+k)) else 0

theorem joinPieces {g start a b : Nat} {left right : Int}
    (hl : piece g start a=left) (hr : piece g (start+a) b=right) : piece g start (a+b)=left+right := by
  rw [← hl,← hr]; unfold piece; rw [List.range_add]
  have app (xs ys : List Nat) (f : Nat → Int) : total (xs++ys) f=total xs f+total ys f := by simp [total]
  rw [app,total_map]; simp only [Nat.add_assoc]
end Folkman.Solution.RoundTwo.Record
