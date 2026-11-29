import AntimagicTrees.Gadgets
import AntimagicTrees.Blocks

namespace AntimagicTrees

def reflectLabels (q : Nat) (xs : List Nat) := xs.map (fun x => q-x)

theorem reflect_sum (q : Nat) (xs : List Nat) (bound : ∀ x ∈ xs, x≤q) :
    (reflectLabels q xs).sum+xs.sum=xs.length*q := by
  induction xs with
  | nil => simp [reflectLabels]
  | cons x xs ih =>
    have h := ih (fun y hy => bound y (by simp [hy]))
    have hx := bound x (by simp)
    simp only [reflectLabels,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at h ⊢
    omega

theorem reflect_zero (q : Nat) (xs : List Nat) (bound : ∀ x ∈ xs, x≤q) (zero : xs.sum%q=0) :
    (reflectLabels q xs).sum%q=0 := by
  have e := congrArg (fun x => x%q) (reflect_sum q xs bound)
  simpa [Nat.add_mod,zero] using e

theorem reflect_ground (q : Nat) :
    (reflectLabels q ((List.range (q-1)).map (·+1))).Perm ((List.range (q-1)).map (·+1)) := by
  let ground := (List.range (q-1)).map (·+1)
  have mem (x) : x ∈ ground ↔ 0<x ∧ x<q := by
    constructor
    · intro hm; obtain ⟨i,hi,e⟩ := List.mem_map.mp hm; simp at hi; omega
    · rintro ⟨lo,hi⟩; exact List.mem_map.mpr ⟨x-1,List.mem_range.mpr (by omega),by omega⟩
  have nd : ground.Nodup := List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h e => by omega)
  apply (List.perm_ext_iff_of_nodup (l₂ := ground) ?_ nd).2
  · intro x
    constructor
    · intro h; obtain ⟨v,hv,e⟩ := List.mem_map.mp h; have := (mem v).1 hv; apply (mem x).2; omega
    · intro h; have := (mem x).1 h
      exact List.mem_map.mpr ⟨q-x,(mem _).2 ⟨by omega,by omega⟩,by omega⟩
  · apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro x y hx hy ne e
    have := (mem x).1 hx; have := (mem y).1 hy; omega

theorem opposite_residue (q x y : Nat) (hq : 0<q) (zero : (x+y)%q=0) :
    x%q=if y%q=0 then 0 else q-y%q := by
  have zx := Nat.mod_lt x hq; have zy := Nat.mod_lt y hq
  rw [Nat.add_mod] at zero
  by_cases low : x%q+y%q<q
  · rw [Nat.mod_eq_of_lt low] at zero; split <;> omega
  · have e : x%q+y%q=q+(x%q+y%q-q) := by omega
    rw [e,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at zero; split <;> omega

theorem complement_edge_sum {q} (T : FinTree q) (f : Fin q × Fin q → Nat)
    (hf : IsValidEdgeBijection T f) (v : Fin q) :
    vertexSum T (fun e => q-f e) v + vertexSum T f v=T.deg v*q := by
  let incident := T.edges.filter (fun e => decide (e.1=v ∨ e.2=v))
  have len : incident.length=T.deg v := by
    have h := vertexSum_rooted T v v (fun _ => 1)
    change (incident.map (fun _ => 1)).sum = _ at h
    simp [List.map_const',List.sum_replicate_nat] at h
    have d := degree_children T v v
    simp at d; exact h.trans d.symm
  have bnd x (hx : x ∈ incident.map f) : x≤q := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    have := (hf.1 e (List.mem_filter.mp he).1).2; omega
  have h := reflect_sum q (incident.map f) bnd
  simp only [List.length_map,len] at h
  simpa [vertexSum,reflectLabels,List.map_map,Function.comp_def,incident] using h

theorem reflected_edge_graceful {q} (T : FinTree q) (f : Fin q × Fin q → Nat) (hf : IsValidEdgeBijection T f)
    (hi : ∀ u v, vertexSum T f u%q=vertexSum T f v%q → u=v) (hq : 0<q) :
    IsValidEdgeBijection T (fun e => q-f e) ∧
      ∀ u v, vertexSum T (fun e => q-f e) u%q=vertexSum T (fun e => q-f e) v%q → u=v := by
  constructor
  · constructor
    · intro e he; have := hf.1 e he; change 1≤q-f e ∧ q-f e≤q-1; omega
    · intro a b ha hb e; change q-f a=q-f b at e; apply hf.2 a b ha hb; have := hf.1 a ha; have := hf.1 b hb; omega
  · intro u v e
    have eq (w) : vertexSum T f w%q=if vertexSum T (fun e => q-f e) w%q=0 then 0
        else q-vertexSum T (fun e => q-f e) w%q := by
      apply opposite_residue _ _ _ hq
      rw [Nat.add_comm,complement_edge_sum T f hf w]; simp
    exact hi u v (by rw [eq u,eq v,e])

end AntimagicTrees
