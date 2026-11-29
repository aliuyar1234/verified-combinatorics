import GracefulTrees.PathArithmetic

namespace GracefulTrees.PathArithmetic

private theorem allWeights {q f} (F : Good (q+1) f) (w : Nat) (hw : 1≤w ∧ w≤q) :
    ∃ i, i<q ∧ weight f i=w := by
  have range (i : Fin q) : 0<weight f i ∧ weight f i≤q := by
    have hi := i.isLt; have a := F.bound i (by omega); have b := F.bound (i.val+1) (by omega)
    have ne : f i.val≠f (i.val+1) := fun eq => by
      have := F.inj _ _ (by omega) (by omega) eq; omega
    unfold weight absDiff; split <;> omega
  let encode (i : Fin q) : Fin q := ⟨weight f i-1,by have := range i; omega⟩
  have inj (i j : Fin q) (h : encode i=encode j) : i=j := by
    have e := congrArg Fin.val h; change weight f i-1=weight f j-1 at e
    have x := range i; have y := range j
    exact Fin.ext (F.distinct _ _ (by have := i.isLt; omega) (by have := j.isLt; omega) (by omega))
  let all := List.finRange q
  let t : Fin q := ⟨w-1,by omega⟩
  have nd : (all.map encode).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h e => h (inj _ _ e))
  by_cases h : t∈all.map encode
  · obtain ⟨i,_,z⟩ := List.mem_map.mp h
    have e := congrArg Fin.val z; change weight f i-1=w-1 at e
    exact ⟨i,i.isLt,by have := range i; omega⟩
  · have b := (List.nodup_cons.mpr ⟨h,nd⟩).length_le_of_subset (l₂:=all) (fun _ _ => List.mem_finRange _)
    simp [all] at b; omega

private def Term (f : Seq) (k i : Nat) :=
  (i%2=0 → f i+i/2=k) ∧ (i%2=1 → f i=k+(i+1)/2)

/-- An alpha path starting at the cut has one possible order of labels. The edge
weights from that endpoint are 1,2,...,q. -/
theorem endpoint_cut_order {q k f} (F : Good (q+1) f) (C : Alpha (q+1) f k) (start : f 0=k)
    (i : Nat) (hi : i≤q) :
    (i%2=0 → f i+i/2=k) ∧ (i%2=1 → f i=k+(i+1)/2) := by
  change Term f k i
  induction i using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [Term,start]
    | succ n =>
      have form (j : Nat) (hj : j≤n) := ih j (by omega) (by omega)
      have used (x : Nat) (bounds : k≤x+n/2 ∧ x≤k+(n+1)/2) : ∃ j, j≤n ∧ f j=x := by
        by_cases lo : x≤k
        · let j := 2*(k-x)
          have short : j≤n := by dsimp [j]; omega
          have h := (form j short).1 (by dsimp [j]; omega)
          exact ⟨j,short,by dsimp [j] at h ⊢; omega⟩
        · let j := 2*(x-k)-1
          have short : j≤n := by dsimp [j]; omega
          have h := (form j short).2 (by dsimp [j]; omega)
          exact ⟨j,short,by dsimp [j] at h ⊢; omega⟩
      obtain ⟨e,he,we⟩ := allWeights F (n+1) ⟨by omega,by omega⟩
      have cr := C e (by omega)
      have either : (k≤f e+n/2 ∧ f e≤k+(n+1)/2) ∨
          (k≤f (e+1)+n/2 ∧ f (e+1)≤k+(n+1)/2) := by
        unfold Cross at cr; unfold weight absDiff at we; split at we <;> omega
      have upper : e≤n := by
        rcases either with h | h
        · obtain ⟨j,hj,eq⟩ := used _ h
          have := F.inj _ _ (by omega) (by omega) eq; omega
        · obtain ⟨j,hj,eq⟩ := used _ h
          have := F.inj _ _ (by omega) (by omega) eq; omega
      have same : e=n := by
        by_cases less : e<n
        · have a := form e (by omega); have b := form (e+1) (by omega)
          unfold Term at a b; unfold weight absDiff at we; split at we <;> omega
        · omega
      subst e; have h := form n (by omega)
      unfold Term at h ⊢; unfold Cross at cr; unfold weight absDiff at we; split at we <;> omega

/-- Exactly the unit continuation admits the two simultaneous endpoint and
internal-extremum constraints used in the proposed threshold join. -/
theorem endpoint_cut_feasible_iff (m c : Nat) (hm : 0<m) (hc : 0<c) :
    (∃ (f : Seq) (k : Nat), Good (m+c+1) f ∧ Alpha (m+c+1) f k ∧ f 0=k ∧
      f m=(if m%2=0 then 0 else m+c)) ↔ c=1 := by
  constructor
  · rintro ⟨f,k,F,C,h,extreme⟩
    by_cases short : c=1
    · exact short
    have a := endpoint_cut_order F C h m (by omega)
    have b := endpoint_cut_order F C h (m+2) (by omega)
    have small := F.bound (m+2) (by omega)
    split at extreme <;> omega
  · rintro rfl
    let n := m+2; let k := (m+1)/2
    have C : Alpha n (zig n) k := by simpa [n,k] using zigAlpha n
    refine ⟨inv n k (zig n),k,invGood (zigGood n) C (by dsimp [n,k]; omega),
      invAlpha (zigGood n) C,by simp [inv,zig],?_⟩
    dsimp [inv,zig,n,k]; (repeat' split) <;> omega

end GracefulTrees.PathArithmetic
