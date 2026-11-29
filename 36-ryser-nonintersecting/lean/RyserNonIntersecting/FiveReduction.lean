import RyserNonIntersecting.SeedPattern

namespace RyserNonIntersecting.Replay

private def order (bs : List Bool) (i : Fin 5) : Fin 5 :=
  let xs := List.finRange 5
  let agree := fun t : Fin 5 => bs[t.val]?.getD false
  ((xs.filter agree ++ xs.filter (fun t => !agree t))[i.val]?).getD 0

private theorem sorted (b₀ b₁ b₂ b₃ b₄ : Bool) :
    let bs := [b₀,b₁,b₂,b₃,b₄]
    ((List.finRange 5).map (order bs)).Perm (List.finRange 5) ∧
      ∀ i : Fin 5, (bs[(order bs i).val]?.getD false = true ↔ i.val < bs.count true) := by
  revert b₀ b₁ b₂ b₃ b₄
  decide +kernel

def pairBoard (k : Nat) : Board :=
  [(List.finRange 5).map fun i => if i.val < k then 0 else 1,[0,0,0,0,0]]

private theorem sortedPair (M : Model 5 k []) (a b : Fin M.m)
    (size : overlap (values M.H a) (values M.H b) = k) : Nonempty (Model 5 k (pairBoard k)) := by
  let eq (i : Fin 5) := M.H.edge a i == M.H.edge b i
  let bs := (List.finRange 5).map eq
  have fr : List.finRange 5 = [0,1,2,3,4] := by decide
  have spec := sorted (eq 0) (eq 1) (eq 2) (eq 3) (eq 4)
  have same : bs = [eq 0,eq 1,eq 2,eq 3,eq 4] := by simp [bs,fr]
  rw [← same] at spec
  have count : bs.count true = k := by simpa [values,overlap,List.zipWith_map,List.zipWith_self,bs,eq] using size
  have agrees (i) : M.H.edge a (order bs i) = M.H.edge b (order bs i) ↔ i.val < k := by
    have := spec.2 i
    rw [count] at this
    simpa [bs,eq,(order bs i).isLt] using this
  let edge (t : Fin 2) := if t = 0 then b else a
  let seed (t : Fin 2) (i : Fin 5) : Nat := if t = 0 ∧ ¬i.val < k then 1 else 0
  have pattern (i u v) : M.H.edge (edge u) (order bs i) = M.H.edge (edge v) (order bs i) ↔
      seed u i = seed v i := by
    have ag := agrees i
    by_cases x : u = 0 <;> by_cases y : v = 0 <;> by_cases z : i.val < k <;>
      simp [edge,seed,x,y,z] <;> grind only
  obtain ⟨next⟩ := model_of_seed_pattern M _ spec.1 edge seed pattern
  have rowEq : ((List.finRange 5).map (seed 0)) = (List.finRange 5).map
      (fun i : Fin 5 => if i.val < k then 0 else 1) := by
    apply List.map_congr_left
    intro i _
    by_cases h : i.val < k <;> simp [seed,h]
  have zeroEq : ((List.finRange 5).map (seed 1)) = [0,0,0,0,0] := by simp [fr,seed]
  simpa only [show List.finRange 2 = [0,1] from by decide,List.map_cons,List.map_nil,rowEq,zeroEq,pairBoard] using (Nonempty.intro next)

theorem reduceCap (M : Model 5 (k+1) []) (close : Model 5 (k+1) (pairBoard (k+1)) → False) :
    Nonempty (Model 5 k []) := by
  refine ⟨{ M with limited := ?_ }⟩
  intro a b
  obtain ⟨pos,cap | same⟩ := M.limited a b
  · refine ⟨pos,Or.inl ?_⟩
    have ne (eq : overlap (values M.H a) (values M.H b) = k+1) :=
      close (Classical.choice (sortedPair M a b eq))
    change overlap (values M.H a) (values M.H b) ≤ k
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne cap ne)
  · exact ⟨pos,.inr same⟩

theorem zeroCap (M : Model 5 0 []) : False := by
  obtain ⟨a,_⟩ := PartiteHypergraph.avoidingEdge M.noCover [] (by decide)
  obtain ⟨b,miss⟩ := PartiteHypergraph.avoidingEdge M.noCover [(0,M.H.edge a 0)] (by simp)
  obtain ⟨pos,low | same⟩ := M.limited a b
  · omega
  · have eq := congrArg (fun x => atPart x 0) same
    exact miss (0,M.H.edge a 0) (by simp) (by simpa [atPart,values,eq_comm] using eq)

end RyserNonIntersecting.Replay
