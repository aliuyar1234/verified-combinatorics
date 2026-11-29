import AntimagicTrees.Gadgets

namespace AntimagicTrees

def liftEdge {q : Nat} (e : Fin q × Fin q) : Fin (q+1) × Fin (q+1) := (e.1.castSucc,e.2.castSucc)

def addLeafLabels {q : Nat} (f : Fin q × Fin q → Nat) (e : Fin (q+1) × Fin (q+1)) : Nat :=
  Fin.lastCases q (fun u => Fin.lastCases q (fun v => f (u,v)) e.2) e.1

/-- For a given leaf attachment, a concrete witness on the smaller tree lifts to the
    frozen antimagic predicate whenever the exact sum criterion holds. -/
theorem antimagic_add_leaf {q : Nat} (U : FinTree q) (T : FinTree (q+1)) (w : Fin q)
    (edges : T.edges.Perm (U.edges.map liftEdge ++ [(w.castSucc,Fin.last q)]))
    (f : Fin q × Fin q → Nat) (hf : IsValidEdgeBijection U f)
    (hi : ∀ a b, vertexSum U f a % q = vertexSum U f b % q → a = b)
    (hp : 0 < vertexSum U f w) (away : ∀ v, v ≠ w → vertexSum U f v ≠ q) :
    IsAntimagic T := by
  let leaf := Fin.last q
  let newEdge := (w.castSucc,leaf)
  have low (u : Fin q) : u.castSucc ≠ Fin.last q := by
    intro h
    have eq := congrArg Fin.val h
    have := u.isLt
    change u.val = q at eq
    omega
  have castEq (i j : Fin q) : i.castSucc = j.castSucc ↔ i = j :=
    ⟨fun h => Fin.ext (congrArg (fun x : Fin (q+1) => x.val) h),fun h => h ▸ rfl⟩
  have filt : (U.edges.filter fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  have hq : 0 < q := Nat.zero_lt_of_lt w.isLt
  have oldLabel (e : Fin q × Fin q) : addLeafLabels f (liftEdge e) = f e := by
    simp [addLeafLabels,liftEdge]
  have newLabel : addLeafLabels f newEdge = q := by simp [addLeafLabels,newEdge,leaf]
  have repr (e) (he : e ∈ T.edges) : (∃ d ∈ U.edges, liftEdge d = e) ∨ e = newEdge := by
    simpa [List.mem_append,newEdge,leaf] using edges.mem_iff.mp he
  have bij : IsValidEdgeBijection T (addLeafLabels f) := by
    constructor
    · intro e he
      rcases repr e he with ⟨d,hd,rfl⟩ | rfl
      · rw [oldLabel]; have := hf.1 d hd; omega
      · rw [newLabel]; omega
    · intro e e' he he' eq
      rcases repr e he with ⟨d,hd,rfl⟩ | rfl <;> rcases repr e' he' with ⟨c,hc,rfl⟩ | rfl
      · rw [oldLabel,oldLabel] at eq
        rw [hf.2 _ _ hd hc eq]
      · rw [oldLabel,newLabel] at eq; have := hf.1 _ hd; omega
      · rw [oldLabel,newLabel] at eq; have := hf.1 _ hc; omega
      · rfl
  let sum := vertexSum U f
  let ext := augmentedSum sum q w
  have inj : ∀ i j, ext i = ext j → i = j :=
    (leaf_extension_iff sum q w hi).2 ⟨Nat.ne_of_gt hp,away⟩
  let index : Fin (q+1) → Option (Fin q) := fun i => Fin.lastCases none some i
  have agree (i : Fin (q+1)) : vertexSum T (addLeafLabels f) i = ext (index i) := by
    unfold vertexSum
    rw [((edges.filter (fun e => decide (e.1=i ∨ e.2=i))).map (addLeafLabels f)).sum_nat]
    rw [List.filter_append,List.filter_map,List.map_append,List.sum_append,List.map_map]
    induction i using Fin.lastCases with
    | last =>
      simp [liftEdge,Function.comp_def, addLeafLabels, ext,augmentedSum,index, low,filt]
    | cast i =>
      by_cases h : w=i
      · subst i
        simp [liftEdge, Function.comp_def, addLeafLabels, ext, augmentedSum, index, sum,
          vertexSum, castEq]
      · simp [liftEdge, Function.comp_def, addLeafLabels, ext, augmentedSum, index, sum,
          vertexSum, castEq, h, Ne.symm h, Ne.symm (low i)]

  refine ⟨_,bij,fun a b e => ?_⟩
  have eq := inj _ _ ((agree a).symm.trans (e.trans (agree b)))
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp_all [index]

end AntimagicTrees
