import MMSConjecture.PoolSorted

namespace MMSConjecture.PoolSignGeometry
open PoolProfile

abbrev Label := Bool × Nat
abbrev Assigned := List (Label × Int)

def labelKeys (e : Twin (List Nat)) : List Label :=
  e.wide.map (fun j => (false,j)) ++ e.unit.map (fun j => (true,j))

def positions (d : Twin Nat) : Twin (List Nat) := ⟨List.range d.wide,List.range d.unit⟩

def labels (d : Twin Nat) (width : Nat) : List Label :=
  (List.range d.wide).flatMap (fun j => List.replicate width (false,j)) ++ (List.range d.unit).map (fun j => (true,j))

def groupSum (rows : Assigned) (j : Label) := isum rows (fun z => if z.1=j then z.2 else 0)

def groupWeights (rows : Assigned) (d : Twin Nat) : Twin (List Int) :=
  ⟨(List.range d.wide).map (fun i => groupSum rows (false,i)),
   (List.range d.unit).map (fun i => groupSum rows (true,i))⟩

theorem grouped_dims (rows : Assigned) (d : Twin Nat) : dim (groupWeights rows d)=d := by
  cases d; simp [dim,groupWeights]

private theorem key_nodup (d : Twin Nat) : (labelKeys (positions d)).Nodup := by
  unfold labelKeys positions
  rw [List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_range (n:=d.wide)).imp (fun h same => h (congrArg Prod.snd same))
  · rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_range (n:=d.unit)).imp (fun h same => h (congrArg Prod.snd same))
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    simp at he

private theorem choose_spec {xs s : List α} {k : Nat} (h : s∈sublistsOfLen k xs) : s.Sublist xs ∧ s.length=k := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [sublistsOfLen]
  | cons a xs ih => cases k with
    | zero => simp [sublistsOfLen] at h; subst s; simp
    | succ k =>
      rcases List.mem_append.mp h with hl|hr
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
        have hh := ih ht; exact ⟨hh.1.cons_cons _,by simp [hh.2]⟩
      · have hh := ih hr; exact ⟨hh.1.cons _,hh.2⟩

def contained (d : Twin Nat) (e : Twin (List Nat)) :=
  e.wide.Sublist (List.range d.wide) ∧ e.unit.Sublist (List.range d.unit)

theorem choice_contained (d k : Twin Nat) (e : Twin (List Nat)) (h : e∈choicesTwin d k) : contained d e := by
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hb
  exact ⟨(choose_spec ha).1,(choose_spec hb').1⟩

theorem box_contained (d k : Shape) (e : Box) (h : e∈choices d k) : contained d.pos e.pos ∧ contained d.neg e.neg := by
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hb
  exact ⟨choice_contained _ _ _ ha,choice_contained _ _ _ hb'⟩

private theorem selected_rows (rows : Assigned) (keys : List Label) (nd : keys.Nodup) :
    isum rows (fun z => if keys.contains z.1 then z.2 else 0)=isum keys (groupSum rows) := by
  induction keys with
  | nil => simp [isum,List.map_const']
  | cons a keys ih =>
    have h := List.nodup_cons.mp nd
    change isum rows _=groupSum rows a + isum keys (groupSum rows)
    rw [←ih h.2,groupSum,←isum_add]
    apply isum_congr; intro z _
    by_cases he : z.1=a
    · simp [he,h.1]
    · by_cases hs : z.1∈keys <;> simp [he,hs]

theorem selection (rows : Assigned) (d : Twin Nat) (e : Twin (List Nat)) (ok : contained d e) :
    isum rows (fun z => if (labelKeys e).contains z.1 then z.2 else 0)=selectedTwin (groupWeights rows d) e := by
  have sub : (labelKeys e).Sublist (labelKeys (positions d)) := (ok.1.map _).append (ok.2.map _)
  rw [selected_rows _ _ (sub.nodup (key_nodup _))]
  simp only [labelKeys,isum,List.map_append,List.sum_append,List.map_map,Function.comp_def,selectedTwin,selected]
  congr 1
  · apply congrArg List.sum; apply List.map_congr_left
    intro i hi; have hh := List.mem_range.mp (ok.1.subset hi)
    simp [groupWeights,atIndex,hh]
  · apply congrArg List.sum; apply List.map_congr_left
    intro i hi; have hh := List.mem_range.mp (ok.2.subset hi)
    simp [groupWeights,atIndex,hh]

private theorem label_member (d : Twin Nat) (width : Nat) (key : Label) (h : key∈labels d width) :
    key∈labelKeys (positions d) := by
  rcases List.mem_append.mp h with hm|hm
  · obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hm
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hb
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · exact List.mem_append_right _ hm

theorem group_total (rows : Assigned) (d : Twin Nat) (width : Nat) (perm : (rows.map Prod.fst).Perm (labels d width)) :
    total (groupWeights rows d)=(rows.map Prod.snd).sum := by
  have h := selection rows d (positions d) ⟨List.Sublist.refl _,List.Sublist.refl _⟩
  have eq : isum rows (fun z => if (labelKeys (positions d)).contains z.1 then z.2 else 0)=isum rows Prod.snd := by
    apply isum_congr; intro z hz
    have mem := label_member d width z.1 (perm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))
    simp [mem]
  rw [eq] at h
  have he := grouped_dims rows d
  have hw := congrArg Twin.wide he
  have hu := congrArg Twin.unit he
  change (groupWeights rows d).wide.length=d.wide at hw
  change (groupWeights rows d).unit.length=d.unit at hu
  simp only [positions,selectedTwin,←hw,←hu,range_selected] at h
  exact h.symm

theorem grouped_nonneg (rows : Assigned) (d : Twin Nat) (h : ∀ z∈rows,0≤z.2) : nonnegative (groupWeights rows d) := by
  have nn (j : Label) : 0≤groupSum rows j := by
    unfold groupSum isum
    induction rows with
    | nil => exact Int.le_refl _
    | cons a xs ih =>
      change 0≤(if a.1=j then a.2 else 0)+_
      exact Int.add_nonneg (by split <;> first | exact h a (by simp) | exact Int.le_refl _)
        (ih (fun z hz => h z (by simp [hz])))
  constructor <;> (intro v hv; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; exact nn _)

def negateRows (rows : Assigned) : Assigned := rows.map fun z => (z.1,-z.2)

theorem negate_sum (rows : Assigned) : ((negateRows rows).map Prod.snd).sum = -(rows.map Prod.snd).sum := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp only [negateRows,List.map_cons,List.sum_cons] at *; omega

theorem negate_select (rows : Assigned) (keys : List Label) :
    isum (negateRows rows) (fun z => if keys.contains z.1 then z.2 else 0) =
      -(isum rows (fun z => if keys.contains z.1 then z.2 else 0)) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    change (if keys.contains a.1 then -a.2 else 0) + isum (negateRows rows) _ =
      -((if keys.contains a.1 then a.2 else 0)+isum rows _)
    rw [ih]
    cases h : keys.contains a.1 <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,Int.zero_add,Int.neg_add]

end MMSConjecture.PoolSignGeometry
