import GracefulTrees.SpiderArithmetic
import GracefulTrees.EqualArms

namespace GracefulTrees
open PathArithmetic

abbrev UnitMiddleSpine (m : Nat) : RootedPattern where
  size := m+1
  root := ⟨2*((m+1)/2),by omega⟩
  edge := fun i => (i.castSucc,i.succ)

private def centre (m : Nat) : Fin (m+2) := ⟨m,by omega⟩

/-- The threshold-end construction, with one edge beyond the prescribed zero.
The exterior pair can have arbitrary lengths, including two and two. -/
abbrev unit_middle_core (m a b : Nat) : RootedPattern :=
  let A := UnitMiddleSpine m
  let B := (junctionPath a b).zeroFirst
  { A.joinAt B 0 with root := leftVertex A B (centre m) }

theorem unit_middle_spine_alpha (m : Nat) :
    ∃ L : RootedLabeling (UnitMiddleSpine m), CrossesCut L (L.label 0).val ∧
      ∀ i, (L.label i).val = inv (m+2) ((m+1)/2) (zig (m+2)) i.val := by
  let k := (m+1)/2
  let seq := inv (m+2) k (zig (m+2))
  have C₀ : Alpha (m+2) (zig (m+2)) k := by simpa [k] using zigAlpha (m+2)
  have F := invGood (zigGood _) C₀ (by dsimp [k]; omega)
  have C := invAlpha (zigGood _) C₀
  let A := UnitMiddleSpine m
  let l (i : Fin (m+2)) : Fin (m+2) := ⟨seq i.val,F.bound _ i.isLt⟩
  have z : seq (2*k)=0 := by dsimp [seq,inv,zig,k]; (repeat' split) <;> omega
  let L : RootedLabeling A := by
    refine ⟨l,fun i j eq => Fin.ext (F.inj _ _ i.isLt j.isLt (congrArg Fin.val eq)),Fin.ext z,?_,?_⟩
    · intro i; have hi : i.val<m+1 := i.isLt
      have sep : seq i.val≠seq (i.val+1) := fun eq => by
        have := F.inj _ _ (by omega) (by omega) eq; omega
      change 0<absDiff (seq i.val) (seq (i.val+1)); unfold absDiff; split <;> omega
    · intro i j eq; exact Fin.ext (F.distinct _ _ (by have h : i.val<m+1 := i.isLt; omega)
        (by have h : j.val<m+1 := j.isLt; omega) eq)
  have endpoint : (L.label 0).val=k := by change seq (0 : Fin (m+2)).val=k; simp [seq,inv,zig]
  have cut : CrossesCut L (L.label 0).val := by
    rw [endpoint]; intro i; exact C i.val (by have h : i.val<m+1 := i.isLt; omega)
  exact ⟨L,cut,fun _ => rfl⟩

theorem unit_middle_core_zero (m a b : Nat) : Nonempty (RootedLabeling (unit_middle_core m a b)) := by
  let k := (m+1)/2
  let seq := inv (m+2) k (zig (m+2))
  let A := UnitMiddleSpine m
  obtain ⟨L,cut,labels⟩ := unit_middle_spine_alpha m
  have endpoint : (L.label 0).val=k := by rw [labels]; simp [inv,zig,k]
  have pair : Nonempty (RootedLabeling (junctionPath a b)) := by
    by_cases ok : a≠2 ∨ b≠2
    · obtain ⟨G,_,_,_⟩ := alpha_path_prescribed_zero a b ok; exact ⟨G⟩
    have ha : a=2 := by omega
    have hb : b=2 := by omega
    subst a; subst b
    let f (i : Fin 5) := (#[1,4,0,2,3] : Array (Fin 5))[i.val]!
    exact ⟨⟨f,by decide,rfl,by decide,by decide⟩⟩
  obtain ⟨G⟩ := pair
  let B := (junctionPath a b).zeroFirst
  let J := L.joinAt G.zeroFirst 0 cut rfl
  let p := leftVertex A B (centre m)
  by_cases even : m%2=0
  · have eq : (A.joinAt B 0).root=p := by
      apply Fin.ext; change 2*((m+1)/2)=m; omega
    exact ⟨⟨J.label,J.inj,by change J.label p=0; rw [← eq]; exact J.zero,J.positive,J.distinct⟩⟩
  have top : seq m=m+1 := by
    dsimp [seq,inv,zig,k]; (repeat' split) <;> omega
  have max : (J.label p).val=(A.joinAt B 0).size := by
    change ((L.joinAt G.zeroFirst 0 cut rfl).label (leftVertex A B (centre m))).val=m+1+B.size
    rw [L.joinAt_left_val,labels]
    change (if seq m≤(L.label 0).val then seq m else seq m+B.size)=m+1+B.size
    rw [top,endpoint]; simp [show ¬m+1≤k by dsimp [k]; omega]
  exact ⟨J.atMaximum p max⟩

theorem graceful_unit_middle_triple {n} {T : FinTree n} (a b m l d e : Nat)
    (ok : d≠2 ∨ e≠2)
    (hT : RealizesPattern T ((junctionPath d e).joinAt
      (((unit_middle_core m a b).addPath l).zeroFirst) (junctionPath d e).root)) : IsGraceful T := by
  obtain ⟨F,k,C,_⟩ := alpha_path_prescribed_zero d e ok
  obtain ⟨G⟩ := unit_middle_core_zero m a b
  exact graceful_zero_alpha_join F (G.addPath l).zeroFirst k C rfl hT

end GracefulTrees
