import TuranK4Minus.FlagBound

namespace TuranK4Minus.Orders
open FlagBound

def arrangements [DecidableEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, l => l.flatMap fun a => (arrangements n (l.erase a)).map (a::·)

theorem ordered_mem [DecidableEq α] (xs : List α) : xs ∈ arrangements xs.length xs := by
  induction xs with
  | nil => simp [arrangements]
  | cons a l ih =>
    apply List.mem_flatMap.mpr; refine ⟨a,by simp,List.mem_map.mpr ⟨l,?_,rfl⟩⟩
    simpa using ih

theorem arranged_perm [DecidableEq α] (k : Nat) (xs ys : List α) (len : xs.length = k)
    (mem : ys ∈ arrangements k xs) : xs.Perm ys := by
  induction k generalizing xs ys with
  | zero => simp_all [arrangements]
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    exact (List.perm_cons_erase ha).trans ((ih _ _ (by simp [List.length_erase_of_mem ha,len]) hl).cons a)

private theorem flat_congr (xs : List α) (f g : α → List β) (h : ∀ x, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (h a).append ih

theorem perm_arrangements [DecidableEq α] (n) {xs ys : List α} (h : xs.Perm ys) :
    (arrangements n xs).Perm (arrangements n ys) := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    apply (h.flatMap_right _).trans
    apply flat_congr
    intro a
    exact (ih (h.erase a)).map _

private theorem erase_map [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ a b, f a = f b → a=b) (a : α) (xs : List α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x=a
    · simp [e]
    · have ne : f x ≠ f a := fun h => e (inj _ _ h)
      simp [e, ne, ih]

theorem arrangements_map [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ a b, f a = f b → a=b) (n) (xs : List α) :
    arrangements n (xs.map f) = (arrangements n xs).map (List.map f) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [arrangements,List.flatMap_map,List.map_flatMap,Function.comp_def,
      erase_map f inj, ih,List.map_map,List.map_cons]

private theorem lift_word (a : α) (w : List Nat) (xs : List α) :
    moves (w.map Nat.succ) (a::xs) = a::moves w xs := by
  induction w generalizing xs with
  | nil => rfl
  | cons i w ih => exact ih (swapAt i xs)

theorem to_word {xs ys : List α} (h : xs.Perm ys) : ∃ w, moves w xs = ys := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | cons a _ ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨w.map Nat.succ,(lift_word ..).trans (congrArg (a::·) hw)⟩
  | swap => exact ⟨[0],rfl⟩
  | trans _ _ h₁ h₂ =>
    obtain ⟨w,hw⟩ := h₁; obtain ⟨v,hv⟩ := h₂
    exact ⟨w++v,by simp only [moves,List.foldl_append] at *; rw [hw,hv]⟩

def labels : List (Fin 7) := [0,1,2,3,4,5,6]

set_option maxHeartbeats 2500000 in
theorem all_orders {p q : Nat} (rows : List (Nat × Row))
    (finite : ∀ G : Hypergraph3 7, G.K4MinusFree →
      s (arrangements 7 labels) (raw p q rows G) ≤ 0) : Target_Turan_K4Minus p q := by
  let ps := arrangements 7 labels
  have perm (l : {x // x ∈ ps}) := arranged_perm 7 labels l.val rfl l.property
  let word (l : {x // x ∈ ps}) := Classical.choose (to_word (perm l))
  have spec (l : {x // x ∈ ps}) : moves (word l) labels = l.val := Classical.choose_spec (to_word (perm l))
  have ne : ps ≠ [] := by
    have hm : labels ∈ ps := ordered_mem labels
    intro eq; simp [eq] at hm
  apply all_orders_of_local rows (ps.attach.map word) (by simp [ne])
  intro G hf
  have eq : s (ps.attach.map word) (fun w => raw p q rows G (moves w labels)) = s ps (raw p q rows G) := by
    simp only [s,List.map_map,Function.comp_def,spec,List.map_subtype,List.unattach_attach]
  change s (ps.attach.map word) (fun w => raw p q rows G (moves w labels)) ≤ 0
  rw [eq]
  exact finite G hf

end TuranK4Minus.Orders
