"""Prove the separation of the last test position for each root size."""

from gen_product_data import emit

s = """def productStemPositions : List (Fin 6) := [0,1,2,3,4]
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
"""
for r in range(1, 5):
    s += f"""
def prev{r} (p q t h : Nat) (grp : TailGroup {r}) := prefixSum grp p q
  (fun (i j : Fin 6) => cell (pattern{r} t h 0) i j) productStemPositions

def last{r} (p q t v : Nat) (grp : TailGroup {r}) := rootTerm
  (fun (i j : Fin 6) => cell (pattern{r} t 0 v) i j) (productStemPositions.take {r}) p q grp.last 5

theorem patternTail{r} (groups : List (TailGroup {r})) (p q t h v : Nat) :
  groupScore (fun _ => tailBlocks groups) p q (pattern{r} t h v) =
    productDot (groups.map (prev{r} p q t h)) (groups.map (last{r} p q t v)) := by
  unfold groupScore
  change groupEval (fun _ => tailBlocks groups) p q
    (fun (i j : Fin 6) => cell (pattern{r} t h v) i j) (productStemPositions++[5]) = _
  rw [tail_factor (fun _ => groups) _ _ _ _ _ (by decide) (by rfl),productDot_map]
  congr 1; funext grp
  apply congrArg₂ Int.mul
  · unfold prev{r}
    rw [← stem_embedding,prefix_map,prefix_map]
    have he : (fun (i j : Fin 5) => cell (pattern{r} t h v) (stemEmbedding i) (stemEmbedding j)) =
        (fun (i j : Fin 5) => cell (pattern{r} t h 0) (stemEmbedding i) (stemEmbedding j)) := by
      funext ⟨i,hi⟩ ⟨j,hj⟩
      match i,j with
"""
    s += (
        "      | "
        + " | ".join(f"{i},{j}" for i in range(5) for j in range(5))
        + " => rfl\n      | a+5,_ => omega\n      | _,b+5 => omega\n    rw [he]\n"
    )
s = s.replace("  apply congrArg₂ Int.mul", "  congr 1")
emit("ProductTailPattern6", ["ProductTail6", "ProductPattern6"], s)
