import MMSConjecture.PoolLift
import MMSConjecture.SparseSupport
import MMSConjecture.Deletion

namespace MMSConjecture.PoolSignGeometry

private theorem all_nonneg (l : List Int) (k : Nat) (t : Int) (ht : 0≤t) (h : ∀ a∈l,0≤a) :
    countAt k l t=binom l.length k := by
  induction l generalizing k t with
  | nil => cases k <;> simp [countAt,sublistsOfLen,binom,ht]
  | cons a l ih =>
    have ha := h a (by simp)
    have rest := fun z (hz : z∈l) => h z (by simp [hz])
    cases k with
    | zero => simp [countAt,sublistsOfLen,binom,ht]
    | succ k => rw [count_step,ih k (t+a) (by omega) rest,ih (k+1) t ht rest,List.length_cons,binom]

theorem positive_subset_bound (w : Fin n→Int) (k : Nat) :
    binom ((List.finRange n).countP (fun i => decide (0<w i))) k≤nonnegKSubsetCount k w := by
  let l := (List.finRange n).map w
  let pos := fun x : Int => decide (0<x)
  let xs := l.filter pos
  let ys := l.filter (fun x => !pos x)
  have h : (ys++xs).Perm l := (List.perm_append_comm).trans (List.filter_append_perm pos l)
  have len : xs.length=(List.finRange n).countP (fun i => decide (0<w i)) := by
    simp [xs,←List.countP_eq_length_filter,l,List.countP_map,Function.comp_def,pos]
  have nn (x) (hx : x∈xs) : 0≤x := by
    have hp : 0<x := of_decide_eq_true (List.mem_filter.mp hx).2
    omega
  rw [←len,←all_nonneg xs k 0 (by decide) nn,←count_weights,←countAt_perm h]
  exact count_le_prepend _ _ _ _

theorem from_support_cases {n : Nat} (hn : 8≤n)
    (cases : ∀ p, n<8*p → binom p 8<binom (n-1) 7 → p≤n →
      ∀ w : Fin n→Int, 0≤totalSum w → (List.finRange n).countP (fun i => decide (0<w i))=p →
        binom (n-1) 7≤nonnegKSubsetCount 8 w) : MMSHolds n 8 := by
  intro w hw
  let p := (List.finRange n).countP fun i => decide (0<w i)
  have hle : p≤n := by simpa [p] using (List.countP_le_length (p:=fun i : Fin n => decide (0<w i)) (l:=List.finRange n))
  by_cases small : 8*p≤n
  · exact mms_sparse_positive w (by decide : 0<8) hn hw (by simpa [p,Nat.mul_comm] using small)
  by_cases large : binom (n-1) 7≤binom p 8
  · exact Nat.le_trans large (positive_subset_bound w 8)
  exact cases p (by omega) (by omega) hle w hw rfl

end MMSConjecture.PoolSignGeometry
