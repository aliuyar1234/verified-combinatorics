import AntimagicTrees.FourPairedArms

namespace AntimagicTrees

/-- Small endpoint of the two length-three arms family. The two
three-child vertices are adjacent and all remaining unmarked vertices are leaves. -/
theorem four_paired_arms_eleven (T : FinTree 11) (r h a b c d : Fin 11)
    (nd : [r,h,a,b,c,d].Nodup) (ph : parent T r h=r)
    (pa : parent T r a=r) (pc : parent T r c=r) (pb : parent T r b=a) (pd : parent T r d=c)
    (sizes : ∀ v, (children T r v).length =
      if v=r ∨ v=h then 3 else if v∈[a,b,c,d] then 1 else 0) : GracefulAt T d := by
  simp at nd
  let es : List (Fin 11 × List Nat) :=
    [(r,[2,8,9]),(h,[4,6,5]),(a,[7]),(b,[3]),(c,[10]),(d,[1])]
  let B := putBlocks es
  have value v : B v=if v=r then [2,8,9] else if v=h then [4,6,5] else if v=a then [7]
      else if v=b then [3] else if v=c then [10] else if v=d then [1] else [] := by
    simp only [B,es,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    repeat' split <;> grind only
  have len v : (children T r v).length=(B v).length := by rw [sizes,value]; simp; grind
  have perm : ((List.finRange 11).flatMap B).Perm ((List.range 10).map (·+1)) := by
    apply (putBlocks_perm es).trans
    change [2,8,9,4,6,5,7,3,10,1].Perm [1,2,3,4,5,6,7,8,9,10]
    decide
  let marks : List (Fin 11 × Nat) := [(h,9),(a,2),(b,7),(c,8),(d,10)]
  have belongs z (hz : z∈marks) : z.1≠r ∧ z.2∈B (parent T r z.1) := by
    simp [marks] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [B,putBlocks,es,ph,pa,pb,pc,pd] <;> grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len perm marks
    (by simp [marks]; grind) (by simp [marks]) belongs
  have gr := hg.1
  have gh : (g h).val=9 := fixed (h,9) (by simp [marks])
  have ga : (g a).val=2 := fixed (a,2) (by simp [marks])
  have gb : (g b).val=7 := fixed (b,7) (by simp [marks])
  have gc : (g c).val=8 := fixed (c,8) (by simp [marks])
  have gd : (g d).val=10 := fixed (d,10) (by simp [marks])
  let move v := if v=r then c else if v=h then a else if v=a then h else if v=b then d
                else if v=c then b else if v=d then r else v
  have inj u v (e : move u=move v) : u=v := by unfold move at e; grind (splits := 20) only
  have H v : rootedSum T r g v%11=(g (move v)).val := by
    unfold rootedSum
    rw [(blocks v).sum_nat,value]; unfold move
    by_cases vr : v=r
    · subst v; grind
    by_cases vh : v=h
    · subst v; grind
    by_cases va : v=a
    · subst v; grind
    by_cases vb : v=b
    · subst v; grind
    by_cases vc : v=c
    · subst v; grind
    by_cases vd : v=d
    · subst v; grind
    simp [vr,vh,va,vb,vc,vd,Nat.mod_eq_of_lt (g v).isLt]
  let f := edgeLabels T r g
  have sums v : vertexSum T f v=rootedSum T r g v :=
    rootedSum_agrees T r v g f hg.1 (fun w hw => edgeLabels_parent T r w g hw)
  refine ⟨f,edgeLabels_valid T r hg,fun u v e => inj u v (hg.2.1 _ _ (Fin.ext ?_)),?_⟩
  · rwa [←H,←H,←sums,←sums]
  · rw [sums,H]; simpa [move,nd,Ne.symm] using gr

end AntimagicTrees
