import GracefulTrees.LongExterior

namespace GracefulTrees
open PathArithmetic

def rootedPathOfSequence {d e : Nat} {f : Seq} (F : Good (d+e+1) f) (zero : f d=0) :
    RootedLabeling (junctionPath d e) where
  label i := ⟨f i.val,F.bound i.val i.isLt⟩
  inj i j eq := Fin.ext (F.inj _ _ i.isLt j.isLt (congrArg Fin.val eq))
  zero := Fin.ext zero
  positive i := by
    have hi : i.val < d+e := i.isLt
    have ne : f i.val ≠ f (i.val+1) := fun h => by
      have := F.inj _ _ (by omega) (by omega) h; omega
    change 0 < absDiff (f i.val) (f (i.val+1)); unfold absDiff; split <;> omega
  distinct i j h := Fin.ext (F.distinct _ _
    (by have hi : i.val<d+e := i.isLt; omega) (by have hj : j.val<d+e := j.isLt; omega) h)

/-- Put the hub in the inner block of a two-block alpha path. The room required
for the exterior arm depends only on a+m, regardless of the continuation c. -/
theorem inner_block_spider_internal_zero (a m c p : Nat) (hm : 0<m)
    (short : c/2 ≤ (a+m-1)/2) (regular : c/2=0 ∨ a+m≠4*(c/2)+1)
    (room : (a+m-1)/2 ≤ p) (nontrivial : 2 ≤ a+m) :
    Nonempty (RootedLabeling ((junctionPath c (a+m)).bridge (junctionPath p 0)
      ⟨c+m,by change c+m<c+(a+m)+1; omega⟩ 0)) := by
  let n := a+m
  let r := c/2
  obtain ⟨g,G,B,h⟩ := alphaStart n r (by dsimp [n]; omega) short regular
  let f := rev (c+1) (zig (c+1))
  have H := revGood (zigGood (c+1))
  have C : Alpha (c+1) f r := by simpa [f,r] using revAlpha (zigAlpha (c+1))
  have z : f c=0 := by simp [f,rev,zig]
  let s := graft (c+1) n r f (comp n g)
  let t := r+1+(n-2-(n-1)/2)
  have eq : c+n+1=c+1+n := by omega
  have V : Good (c+n+1) s := by
    rw [eq]; apply graftGood H (compGood G) C (by dsimp [r]; omega) (by dsimp [n]; omega)
    change absDiff (lift r n (f (c+1-1))) (r+1+comp n g 0)=n
    simp [z,lift,comp,h,absDiff]; dsimp [r,n] at *; omega
  have A : Alpha (c+n+1) s t := by
    rw [eq]; apply graftAlpha C (compAlpha G B) (by dsimp [n]; omega)
    left; simp [z,comp,h]; dsimp [r,n] at *; omega
  let F : RootedLabeling (junctionPath c n) := rootedPathOfSequence V (by simp [s,graft,z,lift])
  let u : Fin (c+n+1) := ⟨c+m,by dsimp [n]; omega⟩
  let k : Fin (c+n+1) := ⟨t,by dsimp [t,r,n]; omega⟩
  have cut : CrossesCut F k.val := by
    intro i; exact A i.val (by have hi : i.val<c+n := i.isLt; omega)
  have val : (F.label u).val=r+1+comp n g (m-1) := by
    change graft (c+1) n r f (comp n g) (c+m)=_
    simp [graft,show ¬c+m<c+1 by omega,show c+m-(c+1)=m-1 by omega]
  have limit := (compGood G).bound (m-1) (by dsimp [n]; omega)
  apply alpha_attach_long_arm F k cut u p <;> rw [val] <;> dsimp only [k,t,n] at * <;> omega

end GracefulTrees
