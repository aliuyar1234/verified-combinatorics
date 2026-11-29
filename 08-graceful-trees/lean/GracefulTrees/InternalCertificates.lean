import GracefulTrees.ShortMiddle

namespace GracefulTrees

/-- Hub first, then each arm in outward order. Zero is prescribed at distance
m from the hub on the third arm, leaving c edges to its tip. -/
abbrev internalThreeSpider (a b m c : Nat) : RootedPattern :=
  {threeArmSpider a b (m+c) with root := ⟨a+b+m, by change a+b+m<a+b+(m+c)+1; omega⟩}

private def rowLabel (P : RootedPattern) (values : List Nat) (v : Fin (P.size+1)) :=
  Fin.ofNat (P.size+1) (values[v.val]?.getD 0)

private def checked {P : RootedPattern} (f : Fin (P.size+1) → Fin (P.size+1))
    (h : (∀ i j, f i=f j → i=j) ∧ f P.root=0 ∧
      (∀ i, 0 < edgeWeight (fun v => (f v).val) (P.edge i)) ∧
      (∀ i j, edgeWeight (fun v => (f v).val) (P.edge i) =
        edgeWeight (fun v => (f v).val) (P.edge j) → i=j)) : RootedLabeling P :=
  ⟨f,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

/-- The twelve cases requiring separate witnesses in the range 1 through 40. -/
def roundFourResiduals : List (Nat × Nat × Nat × Nat) :=
  [(1,1,3,3),
   (1,1,4,2),
   (1,1,4,5),
   (1,1,5,4),
   (1,1,8,6),
   (1,4,1,2),
   (1,4,11,9),
   (3,3,2,6),
   (3,3,10,7),
   (4,4,1,3),
   (4,4,1,6),
   (4,4,13,12)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem residual_internal_zero (a b m c : Nat) (mem : (a,b,m,c) ∈ roundFourResiduals) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  simp only [roundFourResiduals,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨checked (rowLabel _ [6,3,1,2,8,0,7,5,4]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [2,6,5,4,3,8,0,7,1]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [2,8,9,10,1,11,0,5,6,4,7,3]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [7,4,5,6,10,1,11,0,8,3,9,2]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [4,11,12,13,3,14,2,15,1,16,0,6,10,5,8,7,9]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [6,3,2,7,5,4,0,8,1]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [12,13,10,15,11,14,6,19,7,18,8,17,9,16,2,25,0,24,3,23,1,20,5,21,4,22]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [1,13,2,12,10,3,11,14,0,6,7,5,8,4,9]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [8,11,12,10,15,7,16,14,9,13,3,21,2,22,1,23,0,17,6,18,5,19,4,20]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [12,1,11,2,10,5,8,3,9,0,4,6,7]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [15,1,13,3,14,2,11,4,12,0,6,10,5,8,7,9]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [14,20,13,21,16,17,15,19,18,5,27,6,29,3,28,4,31,1,30,2,33,0,32,12,22,11,23,10,24,9,25,8,26,7]) (by decide +kernel)⟩

/-- Finite complement of the shifted block and prescribed tip inequalities. -/
def roundFiveResiduals : List (Nat × Nat × Nat × Nat) :=
  [(1,1,1,3),
   (1,1,4,2),
   (1,1,4,5),
   (1,1,8,6),
   (1,1,11,8),
   (1,1,14,10),
   (3,3,2,6),
   (3,3,3,6),
   (3,3,4,5),
   (4,4,1,3),
   (4,4,1,6),
   (4,4,2,6),
   (4,4,2,7),
   (4,4,4,8),
   (4,4,13,12),
   (4,6,2,8),
   (5,5,1,6),
   (5,5,1,7),
   (8,8,2,11),
   (8,8,4,12),
   (9,9,2,12),
   (9,9,3,12)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem round_five_residual_internal_zero (a b m c : Nat) (mem : (a,b,m,c) ∈ roundFiveResiduals) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  simp only [roundFiveResiduals,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨checked (rowLabel _ [5,1,2,0,6,4,3]) (by decide +kernel)⟩
  · exact residual_internal_zero _ _ _ _ (by decide)
  · exact residual_internal_zero _ _ _ _ (by decide)
  · exact residual_internal_zero _ _ _ _ (by decide)
  · exact ⟨checked (rowLabel _ [15,6,7,5,16,4,17,3,18,2,19,1,20,0,21,14,8,13,9,12,10,11]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [13,14,15,10,17,11,16,12,4,23,3,24,2,25,1,26,0,18,9,19,8,20,7,21,6,22,5]) (by decide +kernel)⟩
  · exact residual_internal_zero _ _ _ _ (by decide)
  · exact ⟨checked (rowLabel _ [11,6,10,2,8,9,7,5,12,0,15,1,14,3,13,4]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [5,12,3,11,8,6,7,9,4,10,0,15,1,14,2,13]) (by decide +kernel)⟩
  · exact residual_internal_zero _ _ _ _ (by decide)
  · exact residual_internal_zero _ _ _ _ (by decide)
  · exact ⟨checked (rowLabel _ [5,12,6,11,2,9,8,10,7,13,0,16,1,15,3,14,4]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [1,15,3,13,2,14,5,12,4,16,0,17,11,6,10,7,9,8]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [7,14,6,15,5,11,10,12,9,13,8,19,0,20,2,17,1,18,4,16,3]) (by decide +kernel)⟩
  · exact residual_internal_zero _ _ _ _ (by decide)
  · exact ⟨checked (rowLabel _ [8,12,9,11,10,13,7,14,6,15,5,19,0,20,2,17,1,18,4,16,3]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [14,5,13,6,12,2,9,10,8,11,7,0,17,1,16,3,15,4]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [17,1,16,2,15,3,6,13,5,14,4,0,18,12,7,11,8,10,9]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [1,27,3,24,2,25,5,23,4,26,9,20,8,21,7,22,6,28,0,29,19,10,18,11,17,12,16,13,15,14]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [11,22,10,23,9,24,8,25,7,19,14,20,13,17,16,18,15,21,12,31,0,32,2,29,1,30,4,27,3,28,6,26,5]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [12,20,9,23,10,22,7,25,8,24,21,11,18,14,19,13,16,15,17,31,0,32,2,29,1,30,4,27,3,28,6,26,5]) (by decide +kernel)⟩
  · exact ⟨checked (rowLabel _ [22,11,23,10,24,9,25,8,26,7,13,21,14,20,15,19,16,18,17,12,32,0,33,2,30,1,31,4,28,3,29,6,27,5]) (by decide +kernel)⟩

theorem prescribed_junction_5_5 :
    PrescribedVertex (junctionPath 5 5) (junctionPath 5 5).root 7 := by
  let P := {junctionPath 5 5 with root := 2}
  let F := checked (rowLabel P [1,9,0,10,3,7,2,8,5,6,4]) (by decide +kernel)
  exact ⟨2,F,rfl⟩

theorem prescribed_junction_9_9 :
    PrescribedVertex (junctionPath 9 9) (junctionPath 9 9).root 12 := by
  let P := {junctionPath 9 9 with root := 12}
  let F := checked (rowLabel P [6,13,5,14,4,10,9,11,8,12,7,18,0,17,1,16,2,15,3]) (by decide +kernel)
  exact ⟨12,F,rfl⟩

end GracefulTrees
