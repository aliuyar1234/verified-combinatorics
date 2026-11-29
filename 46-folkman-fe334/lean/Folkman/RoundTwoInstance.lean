import Folkman.RoundTwoMatrix
import Folkman.RoundTwoOrbits
import Folkman.RoundTwoWeights

namespace Folkman.Solution.RoundTwo
open Punctured.Orbit

private def edgePair (t : Cell) : Pair := (vertexFor t.a,vertexFor t.b)
private def classKey (t : Cell) : Nat :=
  let a := t.a.val%5
  let b := t.b.val%5
  b*(b-1)/2+a

def inClass (k : Fin 10) : List Cell := edgeReps.filter (fun s => decide (classKey s = k.val))
def expanded (k : Fin 10) : List Pair :=
  (inClass k).flatMap fun s => (List.finRange 13).map fun r => edgePair (move r s)
def edgeClasses := (List.finRange 10).map expanded

def toTriangle (w : Int) (t : Cell) : Option WeightedTriangle :=
  let a := vertexFor t.a
  let b := vertexFor t.b
  let c := vertexFor t.c
  if h : candidate.adj a b ∧ candidate.adj b c ∧ candidate.adj a c then
    some ⟨a,b,c,h.1,h.2.1,h.2.2,w⟩
  else none

def actualTriangles : List WeightedTriangle := triangleReps.zipIdx.flatMap fun (s,i) =>
  (List.finRange 13).filterMap fun r => toTriangle (weightAt i) (move r s)

theorem triangle_saved {s : Cell} (hs : s ∈ triangleReps) (r : Rotation) (w : Int) :
    (toTriangle w (move r s)).isSome := by
  have h := move_triangle ((triangle_reps _).mp hs).1 r
  simp [toTriangle,edge_adj h.1,edge_adj h.2.1,edge_adj h.2.2]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem weights_cover_representatives : triangleReps.length = weightCount := by decide +kernel

private theorem expanded_length (k : Fin 10) :
    (expanded k).length = (inClass k).length * 13 := by
  unfold expanded
  generalize inClass k = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
      ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm 13]

def sizes : Array Nat := #[320, 325, 320, 328, 328, 323, 320, 325, 325, 321]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem sizes_ok : ∀ k : Fin 10, (inClass k).length = sizes[k.val]! := by decide +kernel

theorem expanded_size (k : Fin 10) : (expanded k).length = sizes[k.val]! * 13 := by
  rw [expanded_length,sizes_ok]

private theorem edge_count : edgeClasses.flatten.length ≤ 50000 := by
  rw [List.length_flatten]
  simp only [edgeClasses,List.map_map,Function.comp_def,expanded_size]
  decide +kernel

private theorem key_move (r : Rotation) (s : Cell) : classKey (move r s) = classKey s := by
  simp [classKey,move,rotation_class]

private theorem key_index {u v : Vertex} (hu : u.val < top) (hv : v.val < top)
    (ord : label u%5 < label v%5) :
    classKey ⟨residueOf u,residueOf v,residueOf u⟩ = pairIndex (u,v) := by
  simp [classKey,residueOf,pairIndex,Nat.mod_eq_of_lt (vertex_decode u hu).1,
    Nat.mod_eq_of_lt (vertex_decode v hv).1,Nat.max_eq_right (Nat.le_of_lt ord),
    Nat.min_eq_left (Nat.le_of_lt ord)]

private theorem index_rev (u v : Vertex) : pairIndex (u,v) = pairIndex (v,u) := by
  simp only [pairIndex]; rw [Nat.max_comm,Nat.min_comm]

private theorem covered_key {e : Pair} (h : CorePair e) :
    ∃ k : Fin 10, k.val = pairIndex e ∧ ∃ g ∈ expanded k, SameEdge e g := by
  obtain ⟨u,v⟩ := e
  obtain ⟨hu,hv,uv⟩ := h
  have forward (a b : Vertex) (ha : a.val < top) (hb : b.val < top)
      (edge : candidate.adj a b) (ord : label a%5 < label b%5) :
      ∃ k : Fin 10, k.val = pairIndex (a,b) ∧ (a,b) ∈ expanded k := by
    let t : Cell := ⟨residueOf a,residueOf b,residueOf a⟩
    obtain ⟨hs,back,_⟩ := edge_expansion (ordered_of_graph ha hb edge ord)
    have key : classKey (representative t) = pairIndex (a,b) := by
      rw [← key_move (offset t),reconstruct]
      exact key_index ha hb ord
    have lim := valid_index (a,b) ⟨ha,hb,edge⟩
    let k : Fin 10 := ⟨pairIndex (a,b),lim⟩
    refine ⟨k,rfl,List.mem_flatMap.mpr ⟨representative t,List.mem_filter.mpr ⟨hs,by simpa [k] using key⟩,
      List.mem_map.mpr ⟨offset t,by simp,?_⟩⟩⟩
    rw [reconstruct]
    exact Prod.ext (vertex_decode a ha).2.2 (vertex_decode b hb).2.2
  by_cases ord : label u%5 < label v%5
  · obtain ⟨k,hk,mem⟩ := forward u v hu hv uv ord
    exact ⟨k,hk,_,mem,Or.inl rfl⟩
  · have ne : label u%5 ≠ label v%5 := (core_facts hu hv uv).2
    obtain ⟨k,hk,mem⟩ := forward v u hv hu (candidate.symm u v uv) (by omega)
    exact ⟨k,hk.trans (index_rev v u),_,mem,Or.inr rfl⟩

/-- The remaining inequality uses the actual stored integer weights on the
actual graph. The ordering, incidence, class coverage, and edge budget are fixed. -/
def MatrixBound : Prop := ∀ x : Pair → Int, (∀ a b, x (a,b) = x (b,a)) →
  49 * Gram.total edgeClasses (fun g => PairBounds.dispersion g x) ≤
  2 * (actualTriangles.map (energyTerm x)).sum + 4 * (edgeClasses.flatten.map (fun e => (x e)^2)).sum

theorem integerCertificate_of_matrixBound (bound : MatrixBound) : IntegerCertificate := by
  apply integerCertificate_of_dispersion actualTriangles edgeClasses 49 (by decide) edge_count _ bound
  intro e f he hf eq
  obtain ⟨k,hk,a,ha,ea⟩ := covered_key he
  obtain ⟨l,hl,b,hb,fb⟩ := covered_key hf
  have same : l = k := Fin.ext (hl.trans (eq.symm.trans hk.symm))
  subst l
  refine ⟨expanded k,List.mem_map.mpr ⟨k,by simp,rfl⟩,a,ha,b,hb,ea,fb,?_⟩
  rw [expanded_size]
  exact (by decide : ∀ j : Fin 10, (200000 : Int) ≤ 49 * (sizes[j.val]! * 13 : Nat)) k

end Folkman.Solution.RoundTwo
