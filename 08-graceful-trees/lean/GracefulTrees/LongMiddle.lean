import GracefulTrees.UnitMiddle
import GracefulTrees.LongExterior

namespace GracefulTrees
open PathArithmetic

/-- Disjoint adjacent pairs each use a different label below the cut. -/
private theorem pathCutLower {a b : Nat} (G : RootedLabeling (junctionPath a b))
    (s : Fin (a+b+1)) (C : CrossesCut G s.val) : (a+b+1)/2 ≤ s.val+1 := by
  let p := (a+b+1)/2
  let vertex (i : Fin p) : Fin (a+b+1) :=
    let e : Fin (a+b) := ⟨2*i.val, by have := i.isLt; dsimp [p] at *; omega⟩
    if (G.label e.castSucc).val ≤ s.val then e.castSucc else e.succ
  have low (i : Fin p) : (G.label (vertex i)).val ≤ s.val := by
    let e : Fin (a+b) := ⟨2*i.val,by have := i.isLt; dsimp [p] at *; omega⟩
    have h := C e
    change ((_ ≤ _ ∧ _ < _) ∨ (_ ≤ _ ∧ _ < _)) at h
    change (G.label (if (G.label e.castSucc).val ≤ s.val then e.castSucc else e.succ)).val ≤ s.val
    split <;> first | assumption | exact ((h.resolve_left (by simp_all))).1
  let code (i : Fin p) : Fin (s.val+1) := ⟨(G.label (vertex i)).val,by have := low i; omega⟩
  have inj (i j : Fin p) (eq : code i=code j) : i=j := by
    have e := congrArg Fin.val eq
    have v := congrArg Fin.val (G.inj _ _ (Fin.ext e) : vertex i=vertex j)
    apply Fin.ext
    simp only [vertex] at v
    (repeat' split at v) <;> simp only [Fin.val_castSucc,Fin.val_succ] at v <;> omega
  have nd : ((List.finRange p).map code).Nodup := List.pairwise_map.mpr ((List.nodup_finRange p).imp fun h e => h (inj _ _ e))
  have bound := nd.length_le_of_subset (l₂:=List.finRange (s.val+1)) (fun _ _ => List.mem_finRange _)
  simpa [p] using bound

/-- Vertex at the end of the one-edge continuation. -/
abbrev unit_middle_tip (m a b : Nat) : Fin ((unit_middle_core m a b).size+1) :=
  leftVertex (UnitMiddleSpine m) (junctionPath a b).zeroFirst (Fin.last (m+1))

/-- The unit continuation has maximum label, and the cut is within one
of half the total edge count. -/
theorem unit_middle_core_alpha (m a b : Nat) (ok : a≠2 ∨ b≠2) :
    ∃ (F : RootedLabeling (unit_middle_core m a b)) (t : Fin ((unit_middle_core m a b).size+1)),
      CrossesCut F t.val ∧ (F.label (unit_middle_tip m a b)).val=m+1+(a+b) ∧
      m+1+(a+b) ≤ t.val+(m+a+b)/2+2 := by
  let A := UnitMiddleSpine m
  let B := (junctionPath a b).zeroFirst
  let k := (m+1)/2
  obtain ⟨L,C,labels⟩ := unit_middle_spine_alpha m
  have endpoint : (L.label 0).val=k := by rw [labels]; simp [k,inv,zig]
  obtain ⟨G,s,D,upper⟩ := alpha_path_prescribed_zero a b ok
  have lower := pathCutLower G s D
  have cutB : CrossesCut G.zeroFirst s.val := by
    intro i; simpa only [RootedPattern.zeroFirst,RootedLabeling.zeroFirst,swapTwice] using D i
  let J := L.joinAt G.zeroFirst 0 C rfl
  let p := (unit_middle_core m a b).root
  let w := unit_middle_tip m a b
  let N := m+1+(a+b)
  have cut : CrossesCut J (k+s.val) := by
    rw [←endpoint]; exact L.joinAt_crossesCut G.zeroFirst 0 C rfl s cutB
  have values (v : Fin (m+2)) : (J.label (leftVertex A B v)).val =
      if inv (m+2) k (zig (m+2)) v.val ≤ k then inv (m+2) k (zig (m+2)) v.val
      else inv (m+2) k (zig (m+2)) v.val + (a+b) := by
    rw [RootedLabeling.joinAt_left_val,endpoint,labels]
  have vp : (J.label p).val = if m%2=0 then 0 else N := by
    rw [values]
    change (if inv (m+2) k (zig (m+2)) m≤k then inv (m+2) k (zig (m+2)) m
      else inv (m+2) k (zig (m+2)) m+(a+b)) = if m%2=0 then 0 else N
    dsimp [inv,zig,k,N]; (repeat' split) <;> omega
  have vw : (J.label w).val = if m%2=0 then N else 0 := by
    rw [values]; dsimp [inv,zig,k,N]; (repeat' split) <;> omega
  by_cases even : m%2=0
  · have zero : J.label p=0 := Fin.ext (by simpa [even] using vp)
    let F : RootedLabeling (unit_middle_core m a b) := ⟨J.label,J.inj,zero,J.positive,J.distinct⟩
    exact ⟨F,⟨k+s.val,by change k+s.val<N+1; dsimp [N,k]; omega⟩,cut,by simpa [even,F,w] using vw,
      by change N ≤ k+s.val+(m+a+b)/2+2; dsimp [N,k]; omega⟩
  · have top : (J.label p).val=N := by simpa [even] using vp
    let F := J.atMaximum p top
    let t := N-1-(k+s.val)
    have crossing : CrossesCut F t := by
      intro i
      have h := cut i
      let e := (A.joinAt B 0).edge i
      change ((_ ≤ _ ∧ _ < _) ∨ (_ ≤ _ ∧ _ < _)) at h
      change ((J.label e.1).val ≤ k+s.val ∧ k+s.val < (J.label e.2).val) ∨
        ((J.label e.2).val ≤ k+s.val ∧ k+s.val < (J.label e.1).val) at h
      change ((J.label e.1).rev.val ≤ t ∧ t < (J.label e.2).rev.val) ∨
        ((J.label e.2).rev.val ≤ t ∧ t < (J.label e.1).rev.val)
      change (N+1-((J.label e.1).val+1) ≤ t ∧ t < N+1-((J.label e.2).val+1)) ∨
        (N+1-((J.label e.2).val+1) ≤ t ∧ t < N+1-((J.label e.1).val+1))
      have x : (J.label e.1).val<N+1 := (J.label e.1).isLt
      have y : (J.label e.2).val<N+1 := (J.label e.2).isLt
      dsimp [t,N,k] at *; omega
    refine ⟨F,⟨t,by change t<N+1; dsimp [t]; omega⟩,crossing,?_,?_⟩
    · change N+1-((J.label w).val+1)=N; rw [vw,ite_eq_right even]; omega
    · change N ≤ t+(m+a+b)/2+2; dsimp [t,N,k]; omega

/-- With p+2 edges beyond the prescribed zero, attach p+1 new vertices at the tip. -/
theorem long_middle_spider_internal_zero (m a b p : Nat) (ok : a≠2 ∨ b≠2)
    (room : (m+a+b)/2+1 ≤ p) :
    Nonempty (RootedLabeling ((unit_middle_core m a b).bridge (junctionPath p 0)
      (unit_middle_tip m a b) 0)) := by
  obtain ⟨F,t,C,tip,bound⟩ := unit_middle_core_alpha m a b ok
  apply alpha_attach_long_arm F t C _ p
  · rw [tip]; have h : t.val<m+1+(a+b)+1 := t.isLt; omega
  · rw [tip]; omega

/-- The exterior bridge adds p+1 edges. Half the underlying path length
suffices regardless of the hub label. -/
theorem half_path_exterior_spider_zero (a m c p : Nat) (ok : a+m≠2 ∨ c≠2)
    (room : (a+m+c)/2 ≤ p) :
    Nonempty (RootedLabeling ((junctionPath (a+m) c).bridge (junctionPath p 0)
      ⟨a,by change a<a+m+c+1; omega⟩ 0)) := by
  obtain ⟨F,t,C,upper⟩ := alpha_path_prescribed_zero (a+m) c ok
  have lower := pathCutLower F t C
  let u : Fin (a+m+c+1) := ⟨a,by omega⟩
  apply alpha_attach_long_arm F t C u p
  · omega
  · have h : (F.label u).val < a+m+c+1 := (F.label u).isLt; omega

end GracefulTrees
