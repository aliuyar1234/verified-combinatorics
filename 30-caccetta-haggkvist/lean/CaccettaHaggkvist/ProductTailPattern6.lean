import CaccettaHaggkvist.ProductTail6
import CaccettaHaggkvist.ProductPattern6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def productStemPositions : List (Fin 6) := [0,1,2,3,4]
def stemEmbedding (i : Fin 5) : Fin 6 := ⟨i.val, by omega⟩
private theorem stem_embedding : (List.finRange 5).map stemEmbedding = productStemPositions := by decide

def productDot : List Int → List Int → Int
  | x::xs,y::ys => x*y + productDot xs ys
  | _,_ => 0

theorem productDot_map (xs : List α) (f g : α → Int) :
    productDot (xs.map f) (xs.map g) = s xs (fun x => f x * g x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,productDot,ih]; rfl

private theorem prefix_map (g : TailGroup r) (p q) (R : β → β → E) (f : α → β) (xs : List α) :
    prefixSum g p q R (xs.map f) = prefixSum g p q (fun x y => R (f x) (f y)) xs := by
  simp only [prefixSum,ProductBlock.eval_map]

def prev1 (p q t h : Nat) (grp : TailGroup 1) := prefixSum grp p q
  (fun (i j : Fin 6) => cell (pattern1 t h 0) i j) productStemPositions

def last1 (p q t v : Nat) (grp : TailGroup 1) := rootTerm
  (fun (i j : Fin 6) => cell (pattern1 t 0 v) i j) (productStemPositions.take 1) p q grp.last 5

theorem patternTail1 (groups : List (TailGroup 1)) (p q t h v : Nat) :
  groupScore (fun _ => tailBlocks groups) p q (pattern1 t h v) =
    productDot (groups.map (prev1 p q t h)) (groups.map (last1 p q t v)) := by
  unfold groupScore
  change groupEval (fun _ => tailBlocks groups) p q
    (fun (i j : Fin 6) => cell (pattern1 t h v) i j) (productStemPositions++[5]) = _
  rw [tail_factor (fun _ => groups) _ _ _ _ _ (by decide) (by rfl),productDot_map]
  congr 1; funext grp
  congr 1
  · unfold prev1
    rw [← stem_embedding,prefix_map,prefix_map]
    have he : (fun (i j : Fin 5) => cell (pattern1 t h v) (stemEmbedding i) (stemEmbedding j)) =
        (fun (i j : Fin 5) => cell (pattern1 t h 0) (stemEmbedding i) (stemEmbedding j)) := by
      funext ⟨i,hi⟩ ⟨j,hj⟩
      match i,j with
      | 0,0 | 0,1 | 0,2 | 0,3 | 0,4 | 1,0 | 1,1 | 1,2 | 1,3 | 1,4 | 2,0 | 2,1 | 2,2 | 2,3 | 2,4 | 3,0 | 3,1 | 3,2 | 3,3 | 3,4 | 4,0 | 4,1 | 4,2 | 4,3 | 4,4 => rfl
      | a+5,_ => omega
      | _,b+5 => omega
    rw [he]

def prev2 (p q t h : Nat) (grp : TailGroup 2) := prefixSum grp p q
  (fun (i j : Fin 6) => cell (pattern2 t h 0) i j) productStemPositions

def last2 (p q t v : Nat) (grp : TailGroup 2) := rootTerm
  (fun (i j : Fin 6) => cell (pattern2 t 0 v) i j) (productStemPositions.take 2) p q grp.last 5

theorem patternTail2 (groups : List (TailGroup 2)) (p q t h v : Nat) :
  groupScore (fun _ => tailBlocks groups) p q (pattern2 t h v) =
    productDot (groups.map (prev2 p q t h)) (groups.map (last2 p q t v)) := by
  unfold groupScore
  change groupEval (fun _ => tailBlocks groups) p q
    (fun (i j : Fin 6) => cell (pattern2 t h v) i j) (productStemPositions++[5]) = _
  rw [tail_factor (fun _ => groups) _ _ _ _ _ (by decide) (by rfl),productDot_map]
  congr 1; funext grp
  congr 1
  · unfold prev2
    rw [← stem_embedding,prefix_map,prefix_map]
    have he : (fun (i j : Fin 5) => cell (pattern2 t h v) (stemEmbedding i) (stemEmbedding j)) =
        (fun (i j : Fin 5) => cell (pattern2 t h 0) (stemEmbedding i) (stemEmbedding j)) := by
      funext ⟨i,hi⟩ ⟨j,hj⟩
      match i,j with
      | 0,0 | 0,1 | 0,2 | 0,3 | 0,4 | 1,0 | 1,1 | 1,2 | 1,3 | 1,4 | 2,0 | 2,1 | 2,2 | 2,3 | 2,4 | 3,0 | 3,1 | 3,2 | 3,3 | 3,4 | 4,0 | 4,1 | 4,2 | 4,3 | 4,4 => rfl
      | a+5,_ => omega
      | _,b+5 => omega
    rw [he]

def prev3 (p q t h : Nat) (grp : TailGroup 3) := prefixSum grp p q
  (fun (i j : Fin 6) => cell (pattern3 t h 0) i j) productStemPositions

def last3 (p q t v : Nat) (grp : TailGroup 3) := rootTerm
  (fun (i j : Fin 6) => cell (pattern3 t 0 v) i j) (productStemPositions.take 3) p q grp.last 5

theorem patternTail3 (groups : List (TailGroup 3)) (p q t h v : Nat) :
  groupScore (fun _ => tailBlocks groups) p q (pattern3 t h v) =
    productDot (groups.map (prev3 p q t h)) (groups.map (last3 p q t v)) := by
  unfold groupScore
  change groupEval (fun _ => tailBlocks groups) p q
    (fun (i j : Fin 6) => cell (pattern3 t h v) i j) (productStemPositions++[5]) = _
  rw [tail_factor (fun _ => groups) _ _ _ _ _ (by decide) (by rfl),productDot_map]
  congr 1; funext grp
  congr 1
  · unfold prev3
    rw [← stem_embedding,prefix_map,prefix_map]
    have he : (fun (i j : Fin 5) => cell (pattern3 t h v) (stemEmbedding i) (stemEmbedding j)) =
        (fun (i j : Fin 5) => cell (pattern3 t h 0) (stemEmbedding i) (stemEmbedding j)) := by
      funext ⟨i,hi⟩ ⟨j,hj⟩
      match i,j with
      | 0,0 | 0,1 | 0,2 | 0,3 | 0,4 | 1,0 | 1,1 | 1,2 | 1,3 | 1,4 | 2,0 | 2,1 | 2,2 | 2,3 | 2,4 | 3,0 | 3,1 | 3,2 | 3,3 | 3,4 | 4,0 | 4,1 | 4,2 | 4,3 | 4,4 => rfl
      | a+5,_ => omega
      | _,b+5 => omega
    rw [he]

def prev4 (p q t h : Nat) (grp : TailGroup 4) := prefixSum grp p q
  (fun (i j : Fin 6) => cell (pattern4 t h 0) i j) productStemPositions

def last4 (p q t v : Nat) (grp : TailGroup 4) := rootTerm
  (fun (i j : Fin 6) => cell (pattern4 t 0 v) i j) (productStemPositions.take 4) p q grp.last 5

theorem patternTail4 (groups : List (TailGroup 4)) (p q t h v : Nat) :
  groupScore (fun _ => tailBlocks groups) p q (pattern4 t h v) =
    productDot (groups.map (prev4 p q t h)) (groups.map (last4 p q t v)) := by
  unfold groupScore
  change groupEval (fun _ => tailBlocks groups) p q
    (fun (i j : Fin 6) => cell (pattern4 t h v) i j) (productStemPositions++[5]) = _
  rw [tail_factor (fun _ => groups) _ _ _ _ _ (by decide) (by rfl),productDot_map]
  congr 1; funext grp
  congr 1
  · unfold prev4
    rw [← stem_embedding,prefix_map,prefix_map]
    have he : (fun (i j : Fin 5) => cell (pattern4 t h v) (stemEmbedding i) (stemEmbedding j)) =
        (fun (i j : Fin 5) => cell (pattern4 t h 0) (stemEmbedding i) (stemEmbedding j)) := by
      funext ⟨i,hi⟩ ⟨j,hj⟩
      match i,j with
      | 0,0 | 0,1 | 0,2 | 0,3 | 0,4 | 1,0 | 1,1 | 1,2 | 1,3 | 1,4 | 2,0 | 2,1 | 2,2 | 2,3 | 2,4 | 3,0 | 3,1 | 3,2 | 3,3 | 3,4 | 4,0 | 4,1 | 4,2 | 4,3 | 4,4 => rfl
      | a+5,_ => omega
      | _,b+5 => omega
    rw [he]

end CaccettaHaggkvist.Canon6
