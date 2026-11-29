import AharoniBerger.LeftDefs

namespace AharoniBerger.Left

private theorem lift_inj {m n : Nat} {f : Fin m → Fin n} (hf : Function.Injective f) :
    Function.Injective (Fin.cases 0 (fun i => (f i).succ)) := by
  intro a b
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · simp
  · exact fun h => False.elim ((f b).succ_ne_zero h.symm)
  · exact fun h => False.elim ((f a).succ_ne_zero h)
  · simp [hf.eq_iff]

/-- List permutations move occurrences, even when the same mask occurs several times. -/
private theorem permOccurrence {xs ys : List Nat} (h : xs.Perm ys) :
    ∃ f : Fin xs.length → Fin ys.length, Function.Injective f ∧
      ∀ i, xs[i.val]! = ys[(f i).val]! := by
  induction h with
  | nil => exact ⟨id, fun _ _ h => h, fun _ => rfl⟩
  | cons a _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨Fin.cases 0 (fun i => (f i).succ), lift_inj hf, ?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · simpa using he i
  | swap a b l =>
    let f : Fin (l.length + 2) → Fin (l.length + 2) :=
      Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
    have invol (i) : f (f i) = i := by
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    refine ⟨f, fun {a b} e => (invol a).symm.trans ((congrArg f e).trans (invol b)), ?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · simp [f]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨f,hf,he⟩ := ih₁
    obtain ⟨g,hg,hd⟩ := ih₂
    exact ⟨g ∘ f, hg.comp hf, fun i => (he i).trans (hd _)⟩

theorem fin_onto {p : Fin n → Fin n} (hp : Function.Injective p) (x : Fin n) :
    ∃ y, p y = x := by
  classical
  apply Classical.byContradiction
  intro h
  let xs := (List.finRange n).map p
  have hn : xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange n).imp
    (fun h he => h (hp he)))
  have hs : xs ⊆ (List.finRange n).erase x := by
    intro y hy
    apply (List.mem_erase_of_ne ?_).mpr (List.mem_finRange y)
    intro he
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hy
    exact h ⟨i,hi.trans he⟩
  have hl := hn.length_le_of_subset hs
  simp [xs, List.length_erase_of_mem (List.mem_finRange x)] at hl
  have := x.isLt
  omega

private theorem row_mem {s : List Nat} {c : Fin n} {v : Nat} :
    v ∈ shapeRow s c ↔ v < s.length ∧ s[v]!.testBit c.val = true := by
  simp [shapeRow]

private theorem row_nodup {s : List Nat} {c : Fin n} : (shapeRow s c).Nodup :=
  List.Pairwise.filter _ List.nodup_range

/-- Renaming the colours and permuting the left vertices preserves the universal
rainbow property. Repeated masks remain separate vertex occurrences. -/
theorem shapeGood_of_rename {s t : List Nat} (p : Fin n → Fin n) (hp : Function.Injective p)
    (f : Nat → Nat) (hbit : ∀ x ∈ s, ∀ c, x.testBit c.val = (f x).testBit (p c).val)
    (ht : t.Perm (s.map f))
    (hsz : ∀ c : Fin n, (shapeRow s c).length = m)
    (htz : ∀ d : Fin n, (shapeRow t d).length = m)
    (hg : ShapeGood n m t) : ShapeGood n m s := by
  classical
  let q (d : Fin n) := (fin_onto hp d).choose
  have hq d : p (q d) = d := (fin_onto hp d).choose_spec
  have hqp c : q (p c) = c := hp (hq _)
  obtain ⟨g,hg_inj,he⟩ := permOccurrence ht
  let vmap (i : Fin t.length) : Fin s.length :=
    ⟨(g i).val, by simpa using (g i).isLt⟩
  have vinj : Function.Injective vmap := by
    intro i j h
    exact hg_inj (Fin.ext (congrArg (fun z : Fin s.length => z.val) h))
  have vbits (i : Fin t.length) (c : Fin n) :
      t[i.val]!.testBit (p c).val = s[(vmap i).val]!.testBit c.val := by
    rw [he i]
    have hs := (vmap i).isLt
    have heq : (s.map f)[(g i).val]! = f s[(vmap i).val]! := by
      rw [getElem!_pos (s.map f) _ (g i).isLt, getElem!_pos s _ hs, List.getElem_map]
    rw [heq, getElem!_pos s _ hs]
    exact (hbit _ (List.getElem_mem _) c).symm
  let v (d : Fin n) (j : Fin m) : Fin t.length :=
    ⟨(shapeRow t d)[j.val]!, (row_mem.mp (by
      rw [getElem!_pos _ _ (by simp [htz])]
      exact List.getElem_mem _)).1⟩
  have vmem d j : (vmap (v d j)).val ∈ shapeRow s (q d) := by
    apply row_mem.mpr
    refine ⟨(vmap _).isLt, ?_⟩
    rw [← vbits, hq]
    apply ((row_mem (s := t) (c := d) (v := (v d j).val)).mp ?_).2
    change (shapeRow t d)[j.val]! ∈ shapeRow t d
    rw [getElem!_pos _ _ (by simp [htz])]
    exact List.getElem_mem _
  let slot (d : Fin n) (j : Fin m) : Fin m :=
    ⟨(shapeRow s (q d)).idxOf (vmap (v d j)).val, by
      simpa [hsz] using List.idxOf_lt_length_of_mem (vmem d j)⟩
  have hslot d j : (shapeRow s (q d))[(slot d j).val]! = (vmap (v d j)).val := by
    dsimp [slot]
    rw [getElem!_pos (shapeRow s (q d)) _ (List.idxOf_lt_length_of_mem (vmem d j))]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (vmem d j))
  have sinj d : Function.Injective (slot d) := by
    intro a b he
    have hv : v d a = v d b := vinj (Fin.ext (by rw [← hslot, ← hslot, he]))
    have hv' := congrArg Fin.val hv
    exact Fin.ext ((row_nodup.getElem!_inj (i := a.val) (j := b.val)
      (by simp [htz]) (by simp [htz])).mp hv')
  intro R r hr
  obtain ⟨pick, good⟩ := hg R (fun d j => r (q d) (slot d j))
    (fun d a b h => hr _ _ _ (fun he => h (sinj d he)))
  let pick' c := slot (p c) (pick (p c))
  refine ⟨pick', ?_⟩
  intro a b hab
  have h := good (p a) (p b) (fun e => hab (hp e))
  constructor
  · intro heq
    apply h.1
    have h₁ := hslot (p a) (pick (p a))
    have h₂ := hslot (p b) (pick (p b))
    rw [hqp] at h₁ h₂
    exact congrArg Fin.val (vinj (Fin.ext (h₁.symm.trans (heq.trans h₂))))
  · simpa only [pick',hqp] using h.2

end AharoniBerger.Left
