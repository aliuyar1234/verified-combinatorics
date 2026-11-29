import AntimagicTrees.Gadgets
import AntimagicTrees.Relabel
import AntimagicTrees.FourPackingObstruction

namespace AntimagicTrees

private def subdividedStarAdj (u v : Fin 57) : Bool :=
  decide ((u=0 ∧ v≠0 ∧ v≠56) ∨ (v=0 ∧ u≠0 ∧ u≠56) ∨
          (u=1 ∧ v=56) ∨ (u=56 ∧ v=1))

private def armToCenter (u : Fin 57) : List (Fin 57) :=
  if u=56 then [56,1] else if u=0 then [] else [u]

private def starPath (u v : Fin 57) :=
  armToCenter u ++ [0] ++ (armToCenter v).reverse

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def subdividedStar : FinTree 57 where
  adj := subdividedStarAdj
  symm := by decide +kernel
  loopless := by decide
  edgeCount_eq := by decide +kernel
  connected u v := by
    have ends : ∀ a b, (starPath a b).head?=some a ∧ (starPath a b).getLast?=some b := by
      decide +kernel
    have steps : ∀ a b, ∀ i : Fin ((starPath a b).length-1),
        subdividedStarAdj ((starPath a b)[i.val]!) ((starPath a b)[i.val+1]!)=true := by
      decide +kernel
    refine ⟨starPath u v,(ends u v).1,(ends u v).2,?_⟩
    intro i hi
    simpa [getElem!_pos,hi,show i<(starPath u v).length by omega] using
      steps u v ⟨i,by omega⟩

/-- The at-most-four bound cannot guarantee zero at a branching vertex,
even at the first order covered by the large packing theorem. -/
theorem branching_zero_counterexample :
    ∃ T : FinTree 57, T.deg2Count=1 ∧ ∀ r, 3≤T.deg r → ¬ GracefulAt T r := by
  refine ⟨subdividedStar,by decide +kernel,?_⟩
  intro r branch
  have unique : ∀ v, 3≤subdividedStar.deg v → v=0 := by decide +kernel
  obtain rfl := unique r branch
  rintro ⟨f,hf,_,zero⟩
  let es := subdividedStar.edges
  let hit := fun e : Fin 57 × Fin 57 => decide (e.1=0 ∨ e.2=0)
  have split : es = es.filter hit ++ [(1,56)] := by decide +kernel
  have mem : (1,56)∈es := by decide +kernel
  have bounds := hf.1 _ mem
  have all : (es.map f).Perm ((List.range 56).map (·+1)) := by
    apply perm_of_subset_length
    · exact List.pairwise_map.mpr ((edgeList_nodup _).imp_of_mem fun ha hb ne eq =>
        ne (hf.2 _ _ ha hb eq))
    · intro y hy
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
      have h := hf.1 _ he
      exact List.mem_map.mpr ⟨f e-1,List.mem_range.mpr (by omega),by omega⟩
    · simp [es,FinTree.edges,subdividedStar.edgeCount_eq]
  have total := all.sum_nat
  rw [split,List.map_append,List.sum_append_nat] at total
  have value : ((List.range 56).map (·+1)).sum=1596 := by decide
  rw [value] at total
  change vertexSum subdividedStar f 0 + (f (1,56)+0) = 1596 at total
  omega

/-- Incoming labels a,b,c lie along a chain of three sites, and d enters
the separate singleton arm of the same two-child parent. Nonadjacency
forces the swaps a ↔ c and b ↔ d. The regular parent needs a+d=0. -/
theorem tight_three_one_swaps_impossible (q : Nat) (odd : q%2=1) (a b c d : Int)
    (first : (a+b)%(q:Int)=c%q) (second : (b+c)%(q:Int)=d%q)
    (parentZero : (a+d)%(q:Int)=0) : c%(q:Int)=0 := by
  have combine : (2*c)%(q:Int)=0 := by
    have h : (c+c)%(q:Int)=(a+d)%(q:Int) := calc
      _ = (c%q+c%q)%(q:Int) := Int.add_emod _ _ _
      _ = ((a+b)+c)%(q:Int) := by rw [Int.add_emod (a+b) c,first]
      _ = (a+(b+c))%(q:Int) := by rw [Int.add_assoc]
      _ = (a%q+d%q)%(q:Int) := by rw [Int.add_emod a,second]
      _ = (a+d)%(q:Int) := (Int.add_emod ..).symm
    simpa [Int.two_mul] using h.trans parentZero
  have coprime : (2:Nat).gcd q=1 := by
    rw [Nat.gcd_rec,odd]
    decide
  exact (unit_scale_zero_iff q 2 coprime c).mp combine

end AntimagicTrees
