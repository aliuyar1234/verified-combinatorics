import MMSConjecture.SignCertificate

namespace MMSConjecture.GroupFamily

private def weight (rows : List (Fin m × Int)) (i : Fin m) :=
  (rows.map (fun z => if z.1=i then z.2 else 0)).sum

private theorem add_map (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x+g x)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_groups (rows : List (Fin m × Int)) (group : List (Fin m)) (nd : group.Nodup) :
    (rows.map (fun z => if group.contains z.1 then z.2 else 0)).sum = subsetSum (weight rows) group := by
  unfold subsetSum
  induction group with
  | nil => simp [List.map_const']
  | cons a s ih =>
    have h := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,←ih h.2,weight,← add_map]
    congr 1; apply List.map_congr_left; intro z _
    by_cases e : z.1=a
    · simp [e,h.1]
    · by_cases hs : z.1∈s <;> simp [e,hs]

/-- A family of equally large unions of groups suffices when its local count
reaches the incidence threshold for arbitrary values of the group sums. -/
theorem of_family {m n k d : Nat} (labels : List (Fin m)) (family : List (List (Fin m)))
    (size : labels.length=n) (hk : 0<k) (hkn : k≤n) (hd : 0<d)
    (nd : ∀ g∈family, g.Nodup) (uniform : ∀ g∈family, labels.countP g.contains=k)
    (inc : family.length*k=n*d)
    (localCount : ∀ w : Fin m → Int, 0≤totalSum w →
      d≤family.countP (fun g => decide (0≤subsetSum w g))) : MMSHolds n k := by
  let edges := family.map (fun g => g.contains)
  apply mms_of_uniform_incidence labels edges n k d size hk hkn hd
  · intro e he; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he; exact uniform g hg
  · simpa [edges] using inc
  · intro rows _ hsum
    have eq := sum_groups rows (List.finRange m) (List.nodup_finRange _)
    have total : 0 ≤ totalSum (weight rows) := by
      change 0≤subsetSum (weight rows) (List.finRange m)
      rw [←eq]
      simpa using hsum
    have bound := localCount (weight rows) total
    rw [←List.countP_eq_length_filter,List.countP_map]
    apply Nat.le_trans bound
    apply List.countP_mono_left
    intro g hg h
    change decide (0≤(rows.map (fun z => if g.contains z.1 then z.2 else 0)).sum)=true
    rw [sum_groups rows g (nd g hg)]
    exact h

end MMSConjecture.GroupFamily
