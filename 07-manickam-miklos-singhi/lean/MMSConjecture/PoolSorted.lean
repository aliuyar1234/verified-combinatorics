import MMSConjecture.PoolSignGeometry

namespace MMSConjecture.PoolSignGeometry
open PoolProfile

def natMass (xs : List α) (f : α→Nat) := (xs.map f).sum

theorem mass_congr (l : List α) {f g : α→Nat} (h : ∀ a∈l,f a=g a) : natMass l f=natMass l g := by
  unfold natMass; rw [List.map_congr_left h]

theorem mass_flat (xs : List α) (ys : α → List β) (f : β → Nat) :
    natMass (xs.flatMap ys) f=natMass xs (fun a => natMass (ys a) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,natMass,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *; rw [ih]

theorem mass_map (xs : List α) (f : α→β) (g : β→Nat) : natMass (xs.map f) g=natMass xs (fun x => g (f x)) := by
  simp [natMass,List.map_map,Function.comp_def]

theorem mass_scale (xs : List α) (c : Nat) (f : α→Nat) : natMass xs (fun x => c*f x)=c*natMass xs f := by
  induction xs with
  | nil => simp [natMass]
  | cons x xs ih => simp only [natMass,List.map_cons,List.sum_cons,Nat.mul_add] at *; rw [ih]

private theorem select_perm (f : Int→Nat) {a b : List Int} (p : a.Perm b) (k : Nat) (t : Int) :
    selectValue f k a t=selectValue f k b t := by
  induction p generalizing k t with
  | nil => rfl
  | cons a hp ih => cases k with
    | zero => rfl
    | succ k => simp only [selectValue,ih]
  | swap a b l => cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => simp only [selectValue]; omega
      | succ k => simp only [selectValue]; rw [show t+b+a=t+a+b by omega]; omega
  | trans _ _ ih jh => exact (ih _ _).trans (jh _ _)

private theorem sum_select (xs : List α) (w : α→Int) (f : Int→Nat) (k : Nat) (t : Int) :
    natMass (sublistsOfLen k xs) (fun e => f (t+isum e w))=selectValue f k (xs.map w) t := by
  induction xs generalizing k t with
  | nil => cases k <;> simp [sublistsOfLen,selectValue,natMass,isum]
  | cons a xs ih => cases k with
    | zero => simp [sublistsOfLen,selectValue,natMass,isum]
    | succ k =>
      simp only [sublistsOfLen,natMass,isum,List.map_cons,List.map_append,List.sum_append,List.map_map,
        Function.comp_def,List.sum_cons,←Int.add_assoc,selectValue] at *; rw [ih,ih]

private theorem original (w : List Int) : (List.range w.length).map (atIndex w)=w := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp [atIndex,hj]

private theorem choice_apply (w : List Int) (k : Nat) (f : Int→Nat) (t : Int) :
    natMass (choose w.length k) (fun e => f (t+selected w e))=selectValue f k w t := by
  simpa only [choose,selected,original] using sum_select (List.range w.length) (atIndex w) f k t

private theorem choice_perm {w z : List Int} (h : w.Perm z) (k : Nat) (f : Int→Nat) :
    natMass (choose w.length k) (fun e => f (selected w e))=
      natMass (choose z.length k) (fun e => f (selected z e)) := by
  simpa only [Int.zero_add] using (choice_apply w k f 0).trans ((select_perm f h k 0).trans (choice_apply z k f 0).symm)

def equivalent (w z : Twin (List Int)) := w.wide.Perm z.wide ∧ w.unit.Perm z.unit

theorem twin_perm {w z : Twin (List Int)} (h : equivalent w z) (k : Twin Nat) (f : Int→Nat) :
    natMass (choicesTwin (dim w) k) (fun e => f (selectedTwin w e)) =
      natMass (choicesTwin (dim z) k) (fun e => f (selectedTwin z e)) := by
  simp only [choicesTwin,dim,mass_flat,mass_map,selectedTwin]
  calc
    _ = natMass (choose w.wide.length k.wide) (fun a =>
      natMass (choose z.unit.length k.unit) (fun b => f (selected w.wide a+selected z.unit b))) :=
      mass_congr _ (fun a _ => choice_perm h.2 _ (fun b => f (selected w.wide a+b)))
    _ = _ := choice_perm h.1 _ (fun a => natMass (choose z.unit.length k.unit) (fun b => f (a+selected z.unit b)))

theorem choice_equivalent (w z : Weights) (hp : equivalent w.pos z.pos) (hn : equivalent w.neg z.neg) (shape : Shape) (f : Int→Nat) :
    natMass (choices ⟨dim w.pos,dim w.neg⟩ shape) (fun e => f (edgeValue w e))=
    natMass (choices ⟨dim z.pos,dim z.neg⟩ shape) (fun e => f (edgeValue z e)) := by
  simp only [choices,mass_flat,mass_map,edgeValue]
  calc
    _ = natMass (choicesTwin (dim w.pos) shape.pos) (fun a =>
      natMass (choicesTwin (dim z.neg) shape.neg) (fun b => f (selectedTwin w.pos a-selectedTwin z.neg b))) :=
      mass_congr _ (fun a _ => twin_perm hn _ (fun b => f (selectedTwin w.pos a-b)))
    _ = _ := twin_perm hp _ (fun a => natMass (choicesTwin (dim z.neg) shape.neg) (fun b => f (a-selectedTwin z.neg b)))

def hit (v : Int) := (decide (0≤v)).toNat

theorem score_expand (d : Design) (w : Weights) :
    PoolCone.score (model d) (fun e => decide (0≤edgeValue w e))=
      natMass d.kinds (fun k => k.charge*natMass (choices d.sizes k.shape) (fun e => hit (edgeValue w e))) := by
  change natMass (items d) _=_
  simp only [items,mass_flat,mass_map]
  apply mass_congr; intro k _
  rw [←mass_scale]; apply mass_congr; intro e _
  by_cases h : 0≤edgeValue w e <;> simp [hit,h]

private def sorted (l : List Int) := l.mergeSort (fun x y => decide (x≥y))
private theorem sorted_perm (l : List Int) : (sorted l).Perm l := List.mergeSort_perm _ _
private theorem sorted_order (l : List Int) : (sorted l).Pairwise (·≥·) := by
  have h := List.pairwise_mergeSort (le:=fun a b : Int => decide (a≥b))
    (fun a b c hab hbc => by simp_all; omega) (fun a b => by simp; omega) l
  simpa [sorted] using h

private def sortTwin (w : Twin (List Int)) : Twin (List Int) := ⟨sorted w.wide,sorted w.unit⟩
private theorem equiv_sorted (w : Twin (List Int)) : equivalent w (sortTwin w) :=
  ⟨(sorted_perm _).symm,(sorted_perm _).symm⟩

theorem local_unordered (d : Design) (root : PoolCone.Excludes (model d) [] []) (w : Weights)
    (size : d.sizes=⟨dim w.pos,dim w.neg⟩) (pp : nonnegative w.pos) (np : nonnegative w.neg) (ht : total w.neg≤total w.pos) :
    d.target≤PoolCone.score (model d) (fun e => decide (0≤edgeValue w e)) := by
  let z : Weights := ⟨sortTwin w.pos,sortTwin w.neg⟩
  have eqdim (u : Twin (List Int)) : dim (sortTwin u)=dim u := by
    simp only [dim,sortTwin,(sorted_perm _).length_eq]
  have eqs : d.sizes=⟨dim z.pos,dim z.neg⟩ := by simpa only [z,eqdim] using size
  have order (u : Twin (List Int)) : ordered (sortTwin u) := ⟨sorted_order _,sorted_order _⟩
  have nn (u : Twin (List Int)) (hu : nonnegative u) : nonnegative (sortTwin u) :=
    ⟨fun v hv => hu.1 v ((sorted_perm _).mem_iff.mp hv), fun v hv => hu.2 v ((sorted_perm _).mem_iff.mp hv)⟩
  have tot (u : Twin (List Int)) : total (sortTwin u)=total u := by
    simp only [total,sortTwin,int_sum_perm (sorted_perm _)]
  have h := local_sorted d root z eqs (order _) (order _) (nn _ pp) (nn _ np) (by simpa only [z,tot] using ht)
  rw [score_expand] at h ⊢
  have eq : natMass d.kinds (fun k => k.charge*natMass (choices d.sizes k.shape) (fun e => hit (edgeValue w e))) =
      natMass d.kinds (fun k => k.charge*natMass (choices d.sizes k.shape) (fun e => hit (edgeValue z e))) := by
    apply mass_congr; intro k _
    exact congrArg (Nat.mul k.charge) (by simpa only [←size,←eqs] using choice_equivalent w z (equiv_sorted _) (equiv_sorted _) k.shape hit)
  rwa [eq]

end MMSConjecture.PoolSignGeometry
