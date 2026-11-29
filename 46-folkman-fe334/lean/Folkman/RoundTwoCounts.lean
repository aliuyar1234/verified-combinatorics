import Folkman.RoundTwoInstance
import Folkman.Basis

namespace Folkman.Solution.RoundTwo
open Punctured.Orbit

private theorem has_length {f : α → Option β} {xs : List α} (h : ∀ x ∈ xs, (f x).isSome) :
    (xs.filterMap f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have rest := ih (fun x hx => h x (by simp [hx]))
    cases e : f a <;> simp_all

theorem class_size (k : Fin 10) : (expanded k).length = Basis.counts k := by
  rw [expanded_size]
  exact (by decide : ∀ j : Fin 10, sizes[j.val]! * 13 = Basis.counts j) k

theorem total_base_edges : edgeClasses.flatten.length = 42055 := by
  rw [List.length_flatten]
  simp only [edgeClasses,List.map_map,Function.comp_def,class_size]
  decide +kernel

theorem total_base_triangles : actualTriangles.length = 244257 := by
  have each {s : Cell} (mem : s ∈ triangleReps) (i : Nat) :
      ((List.finRange 13).filterMap (fun r => toTriangle (weightAt i) (move r s))).length = 13 := by
    rw [has_length (fun r _ => triangle_saved mem r _)]
    exact List.length_finRange
  unfold actualTriangles
  rw [List.length_flatMap]
  have hmap : (triangleReps.zipIdx.map fun si =>
      ((List.finRange 13).filterMap fun r => toTriangle (weightAt si.2) (move r si.1)).length) =
      triangleReps.zipIdx.map (fun _ => 13) := by
    apply List.map_congr_left
    intro si mem
    obtain ⟨s,i⟩ := si
    obtain ⟨_,_,hs⟩ := List.mem_zipIdx mem
    apply each
    change s ∈ triangleReps
    rw [hs]
    exact List.getElem_mem _
  rw [show (triangleReps.zipIdx.map (fun a =>
    ((List.finRange 13).filterMap (fun r => toTriangle (weightAt a.2) (move r a.1))).length)) = _ from hmap]
  have consts {α : Type} (xs : List α) : (xs.map (fun _ => (13 : Nat))).sum = xs.length*13 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [consts,List.length_zipIdx,weights_cover_representatives]
  decide

end Folkman.Solution.RoundTwo
