import TreePacking.HalfPacking

namespace TreePacking.DoubleStars
open HalfPacking

/-- Label the two centres by the last label and by q. The q highest
    remaining labels are the leaves of the latter centre. -/
private def branch (k q u v : Nat) :=
  (u=k-1 ∧ (v=q ∨ q+v<k-1)) ∨ (u=q ∧ k-1 ≤ q+v)

private theorem stepOfLabels {k q} {t : FinGraph k} (qsmall : 2*q ≤ k-2) (hk : 2 ≤ k)
    (f : Fin k → Fin k) (inj : ∀ u v, f u = f v → u=v)
    (edges : ∀ u v, t.adj u v = true →
      branch k q (f u).val (f v).val ∨ branch k q (f v).val (f u).val) : Nonempty (Step t) := by
  let r (x : Fin (k-2)) : Fin k := ⟨if x.val+1=q then k-1 else x.val+1,by split <;> omega⟩
  have dis (u v : Fin k) (x y : Fin (k-2)) (b : branch k q u v) (h : k-3 ≤ x.val+y.val)
      (ex : u=r x) (ey : v=r y) : False := by
    subst u; subst v
    simp only [branch,r] at b
    split at b <;> split at b <;> omega
  refine ⟨⟨f,r,inj,?_,?_,?_,?_⟩⟩
  · intro x y e; apply Fin.ext
    have e' := congrArg Fin.val e; dsimp [r] at e'; split at e' <;> split at e' <;> omega
  · intro u v e; have := edges u v e; unfold branch at this; omega
  · intro x y h; dsimp [r]; split <;> split <;> omega
  · intro u v x y e h ex ey
    rcases edges u v e with b|b
    · exact dis _ _ _ _ b h ex ey
    · exact dis _ _ _ _ b (by omega) ey ex

/-- The two sets of pendant vertices, with the smaller set on the q side. -/
theorem stepOfLists {k} {t : FinGraph k} (c d : Fin k)
    (big small : List (Fin k)) (hs : small.length ≤ big.length)
    (len : big.length + small.length + 2 = k)
    (cover : ∀ v : Fin k, v=c ∨ v=d ∨ v∈big ∨ v∈small)
    (disj : ∀ v ∈ big, v ∉ small) (cent : c≠d)
    (cb : c∉big) (cs : c∉small) (db : d∉big) (ds : d∉small)
    (E : ∀ u v, t.adj u v = true →
      (u=c ∧ (v=d ∨ v∈big)) ∨ (u=d ∧ (v=c ∨ v∈small)) ∨
      (v=c ∧ (u=d ∨ u∈big)) ∨ (v=d ∧ (u=c ∨ u∈small))) : Nonempty (Step t) := by
  let q := small.length
  let pos (v : Fin k) : Nat := if v=c then k-1 else if v=d then q else if v∈small then
    k-1-q + small.idxOf v else if big.idxOf v < q then big.idxOf v else big.idxOf v+1
  have bc : pos c = k-1 := by simp [pos]
  have bd : pos d = q := by simp [pos,Ne.symm cent]
  have bs (v) (h : v∈small) : pos v = k-1-q+small.idxOf v := by
    have nc : v≠c := fun he => cs (he ▸ h)
    have nd : v≠d := fun he => ds (he ▸ h)
    simp [pos,nc,nd,h]
  have bb (v) (h : v∈big) : pos v = if big.idxOf v < q then big.idxOf v else big.idxOf v+1 := by
    have nc : v≠c := fun he => cb (he ▸ h)
    have nd : v≠d := fun he => db (he ▸ h)
    simp [pos,nc,nd,disj v h]
  have rangeS (v) (h : v∈small) : k-1 ≤ q+pos v ∧ pos v < k-1 := by
    rw [bs v h]; have := List.idxOf_lt_length_of_mem h; dsimp [q] at *; omega
  have rangeB (v) (h : v∈big) : q+pos v < k-1 ∧ pos v ≠ q := by
    rw [bb v h]; have := List.idxOf_lt_length_of_mem h; dsimp [q] at *; split <;> omega
  let f (v : Fin k) : Fin k := ⟨pos v,by
    rcases cover v with rfl|rfl|h|h
    · rw [bc]; omega
    · rw [bd]; dsimp [q]; omega
    · have := rangeB _ h; omega
    · have := rangeS _ h; omega⟩
  have idxInj {l : List (Fin k)} {u v} (hu : u∈l) (hv : v∈l) (he : l.idxOf u=l.idxOf v) : u=v := by
    have a := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
    have b := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
    exact a.symm.trans ((getElem_congr_idx he).trans b)
  apply stepOfLabels (q:=q) (by dsimp [q]; omega) (by omega) f
  · intro u v eq; have eq' : pos u=pos v := congrArg Fin.val eq
    have low : 2*q ≤ k-2 := by dsimp [q]; omega
    rcases cover u with rfl|rfl|hu|hu <;> rcases cover v with rfl|rfl|hv|hv
    all_goals try rfl
    all_goals try have ru := rangeS _ hu
    all_goals try have lu := rangeB _ hu
    all_goals try have rv := rangeS _ hv
    all_goals try have lv := rangeB _ hv
    all_goals try omega
    · apply idxInj hu hv; rw [bb _ hu,bb _ hv] at eq'; split at eq' <;> split at eq' <;> omega
    · apply idxInj hu hv; rw [bs _ hu,bs _ hv] at eq'; omega
  · intro u v e; change branch k q (pos u) (pos v) ∨ branch k q (pos v) (pos u)
    rcases E u v e with ⟨rfl,h|h⟩|⟨rfl,h|h⟩|⟨rfl,h|h⟩|⟨rfl,h|h⟩
    all_goals unfold branch
    all_goals first | (subst_vars; omega) | (have := rangeB _ h; omega) | (have := rangeS _ h; omega)

/-- The centres and the side of each leaf describe a double star of any size. -/
theorem stepOfCentres {k} {t : FinGraph k} (c d : Fin k) (neq : c≠d) (side : Fin k → Bool)
    (edges : ∀ u v, t.adj u v=true →
      (u=c ∧ (v=d ∨ (v≠c ∧ v≠d ∧ side v=true))) ∨
      (u=d ∧ (v=c ∨ (v≠c ∧ v≠d ∧ side v=false))) ∨
      (v=c ∧ (u=d ∨ (u≠c ∧ u≠d ∧ side u=true))) ∨
      (v=d ∧ (u=c ∨ (u≠c ∧ u≠d ∧ side u=false)))) : Nonempty (Step t) := by
  let leaves := ((List.finRange k).erase c).erase d
  let l := leaves.filter side
  let r := leaves.filter (fun x => !side x)
  have dm : d ∈ (List.finRange k).erase c := (List.mem_erase_of_ne (Ne.symm neq)).mpr (List.mem_finRange _)
  have len : l.length + r.length + 2 = k := by
    have h := List.length_eq_countP_add_countP side (l:=leaves)
    simp only [List.countP_eq_length_filter] at h
    have h' : leaves.length = k-2 := by simp [leaves,dm,List.mem_finRange]; omega
    have dk := List.length_pos_of_mem dm
    simp [List.mem_finRange] at dk
    have eq : (fun x => decide (¬side x = true)) = (fun x => !side x) := by funext x; cases side x <;> rfl
    rw [eq] at h
    change leaves.length = l.length+r.length at h
    omega
  have inL (x) : x∈leaves ↔ x≠c ∧ x≠d := by
    by_cases hc : x=c
    · subst x; simp [leaves,List.mem_erase_of_ne neq,(List.nodup_finRange k).not_mem_erase]
    by_cases hd : x=d
    · subst x; simp [leaves,((List.nodup_finRange k).erase c).not_mem_erase]
    simp [leaves,List.mem_erase_of_ne hd,List.mem_erase_of_ne hc,hc,hd,List.mem_finRange]
  have left (x) : x∈l ↔ x≠c ∧ x≠d ∧ side x=true := by simp [l,inL,and_assoc]
  have right (x) : x∈r ↔ x≠c ∧ x≠d ∧ side x=false := by simp [r,inL,and_assoc]
  have cover (x) : x=c ∨ x=d ∨ x∈l ∨ x∈r := by
    rw [left,right]; cases side x <;> grind
  have dis (v) (h : v∈l) : v∉r := by rw [left] at h; rw [right]; simp [h]
  have E u v (e : t.adj u v=true) := edges u v e
  by_cases le : r.length ≤ l.length
  · apply stepOfLists c d l r le len cover dis neq <;> simp_all [left,right]
  · apply stepOfLists d c r l (by omega) (by omega)
    · intro v; have := cover v; grind
    · intro v hr hl; exact dis v hl hr
    · exact Ne.symm neq
    · simp [right]
    · simp [left]
    · simp [right]
    · simp [left]
    · intro u v e; have h := E u v e
      rw [left,right,left,right]; grind

end TreePacking.DoubleStars
