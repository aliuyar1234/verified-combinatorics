import AharoniBerger.LeftDefs
import AharoniBerger.SixKernel

namespace AharoniBerger.Left
open Solution.SupportKernel

private def bits : List Nat → Nat
  | [] => 0
  | i :: is => 2^i ||| bits is

private theorem bits_spec (is : List Nat) (j : Nat) :
    (bits is).testBit j = true ↔ j ∈ is := by
  induction is with
  | nil => simp [bits]
  | cons i is ih => simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]; grind

private theorem bits_lt (is : List Nat) (h : ∀ x ∈ is, x < n) : bits is < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases hb : (bits is).testBit i
  · rfl
  · have := h i ((bits_spec is i).mp hb)
    omega

private def mask (e : Fin n → Fin m → Fin v) (x : Fin v) : Nat :=
  bits (((List.finRange n).filter (fun c => (List.finRange m).any fun i => e c i == x)).map Fin.val)

private theorem mask_spec (e : Fin n → Fin m → Fin v) (x : Fin v) (c : Fin n) :
    (mask e x).testBit c.val = true ↔ ∃ i, e c i = x := by
  simp only [mask, bits_spec, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a,⟨i,hi⟩,he⟩
    have hac : a = c := Fin.ext he
    exact ⟨i,hac ▸ hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨c,⟨i,hi⟩,rfl⟩

private theorem mask_lt (e : Fin n → Fin m → Fin v) (x : Fin v) : mask e x < 2^n := by
  apply bits_lt
  intro a ha
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
  exact c.isLt

private theorem reconstruct (s : List Nat) : (List.range s.length).map (fun j => s[j]!) = s := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [hj]

theorem shapeRow_length (s : List Nat) (c : Fin n) :
    (shapeRow s c).length = s.countP (fun x => x.testBit c.val) := by
  conv => rhs; rw [← reconstruct s]
  rw [List.countP_map, List.countP_eq_length_filter]
  rfl

private theorem row_nodup (s : List Nat) (c : Fin n) : (shapeRow s c).Nodup :=
  (List.nodup_range).filter _

/-- Compact the vertex set of a single shore, order it by incidence mask, and retain
the map from every original vertex to its position. -/
theorem compressPositions (hn : 0 < n) (hm : 0 < m) (left : Fin n → Fin m → Fin L)
    (hinj : ∀ c i j, i ≠ j → left c i ≠ left c j) :
    ∃ (s : List Nat) (label : Fin L → Nat),
      s.Pairwise (· ≤ ·) ∧ (∀ x ∈ s, 0 < x ∧ x < 2^n) ∧
      s.Pairwise (fun x y => x &&& y ≠ 0) ∧
      (∀ c : Fin n, s.countP (fun x => x.testBit c.val) = m) ∧
      (∀ c : Fin n, Function.Injective (fun i => label (left c i))) ∧
      (∀ c j, j ∈ shapeRow s c ↔ ∃ i, label (left c i) = j) := by
  obtain ⟨v,f,hi,hc⟩ := compact left hinj
  let e c i := f (left c i)
  let cmp := fun x y : Fin v => decide (mask e x ≤ mask e y)
  let vs := (List.finRange v).mergeSort cmp
  let s := vs.map (mask e)
  have hp : vs.Perm (List.finRange v) := List.mergeSort_perm _ _
  have hnd : vs.Nodup := hp.nodup_iff.mpr (List.nodup_finRange _)
  have hmvs (x : Fin v) : x ∈ vs := hp.mem_iff.mpr (List.mem_finRange _)
  have hslen : s.length = vs.length := List.length_map _
  have hsorted : s.Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    have sorted := List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simp [cmp]; omega) (by intro a b; simp [cmp]; omega) (List.finRange v)
    simpa [cmp] using sorted
  let c₀ : Fin n := ⟨0,hn⟩
  let i₀ : Fin m := ⟨0,by omega⟩
  have inhabitedAt (x : Fin v) : ∃ c i, e c i = x := by
    by_cases hx : x = e c₀ i₀
    · exact ⟨c₀,i₀,hx.symm⟩
    · obtain ⟨c,i,_,h,_⟩ := hc x (e c₀ i₀) hx
      exact ⟨c,i,h⟩
  have intersect (x y : Fin v) : mask e x &&& mask e y ≠ 0 := by
    have both : ∃ c, (∃ i, e c i = x) ∧ (∃ j, e c j = y) := by
      by_cases hxy : x = y
      · obtain ⟨c,i,h⟩ := inhabitedAt x; exact ⟨c,⟨i,h⟩,i,h.trans hxy⟩
      · obtain ⟨c,i,j,a,b⟩ := hc x y hxy; exact ⟨c,⟨i,a⟩,j,b⟩
    obtain ⟨c,ha,hb⟩ := both
    intro eq
    have := congrArg (fun z : Nat => z.testBit c.val) eq
    simp [Nat.testBit_and,(mask_spec e x c).mpr ha,(mask_spec e y c).mpr hb] at this
  have hbounds : ∀ x ∈ s, 0 < x ∧ x < 2^n := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    have h := intersect x x
    simp at h
    exact ⟨by omega,mask_lt _ _⟩
  have hinter : s.Pairwise (fun x y => x &&& y ≠ 0) :=
    List.pairwise_map.mpr (List.pairwise_of_forall fun x y => intersect x y)
  let pos (c : Fin n) (i : Fin m) := vs.idxOf (e c i)
  have hpos (c : Fin n) (i : Fin m) : pos c i < vs.length :=
    List.idxOf_lt_length_of_mem (hmvs _)
  have hget (c : Fin n) (i : Fin m) : vs[pos c i]'(hpos c i) = e c i :=
    List.getElem_idxOf _
  have row_mem (c : Fin n) (j : Nat) : j ∈ shapeRow s c ↔ ∃ i, pos c i = j := by
    constructor
    · intro h
      obtain ⟨hr,hbit⟩ := List.mem_filter.mp h
      have hj : j < vs.length := hslen ▸ List.mem_range.mp hr
      have hv : s[j]! = mask e vs[j] := by simp [s,hj]
      rw [hv] at hbit
      obtain ⟨i,he⟩ := (mask_spec _ _ _).mp hbit
      exact ⟨i,by simp [pos,he,hnd.idxOf_getElem j hj]⟩
    · rintro ⟨i,rfl⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (hslen ▸ hpos c i), ?_⟩
      have hj := hpos c i
      have hv : s[pos c i]! = mask e (e c i) := by simp [s,hj,hget]
      exact hv ▸ (mask_spec e _ c).mpr ⟨i,rfl⟩
  have pos_inj (c : Fin n) {a b : Fin m} (eq : pos c a = pos c b) : a = b := by
    apply Classical.byContradiction
    intro h
    apply hi c a b h
    change e c a = e c b
    rw [← hget c a, ← hget c b]
    simp only [eq]
  have hrow (c : Fin n) : (shapeRow s c).length = m := by
    let row := (List.finRange m).map (pos c)
    have nd : row.Nodup := List.pairwise_map.mpr ((List.nodup_finRange m).imp
      fun hn eq => hn (pos_inj c eq))
    have same (j : Nat) : j ∈ shapeRow s c ↔ j ∈ row := by simp [row,row_mem]
    have h₁ := (row_nodup s c).length_le_of_subset (fun j hj => (same j).mp hj)
    have h₂ := nd.length_le_of_subset (fun j hj => (same j).mpr hj)
    have hrlen : row.length = m := by simp [row]
    omega
  exact ⟨s, fun x => vs.idxOf (f x), hsorted, hbounds, hinter,
    fun c => (shapeRow_length s c).symm.trans (hrow c), fun c _ _ h => pos_inj c h, row_mem⟩

/-- It suffices to solve sorted lists of pairwise-intersecting left colour masks with prescribed colour counts. -/
theorem of_shapeGood (hn : 0 < n) (hm : 0 < m)
    (solve : ∀ s : List Nat, s.Pairwise (· ≤ ·) →
      (∀ x ∈ s, 0 < x ∧ x < 2^n) → s.Pairwise (fun x y => x &&& y ≠ 0) →
      (∀ c : Fin n, s.countP (fun x => x.testBit c.val) = m) → ShapeGood n m s) :
    AharoniBergerAt n m := by
  intro L R F
  obtain ⟨s,label,hsorted,hbounds,hinter,hcount,_,row_mem⟩ :=
    compressPositions hn hm (fun c i => (F.edge c i).1) F.left_inj
  let pos c i := label (F.edge c i).1
  have hrow (c : Fin n) : (shapeRow s c).length = m := (shapeRow_length s c).trans (hcount c)
  have oldSlot (c : Fin n) (i : Fin m) : ∃ j, pos c j = (shapeRow s c)[i.val]! := by
    have hb : i.val < (shapeRow s c).length := (hrow c).symm ▸ i.isLt
    exact (row_mem c _).mp (by simp [hb])
  let slot (c : Fin n) (i : Fin m) := (oldSlot c i).choose
  have hslt (c : Fin n) (i : Fin m) := (oldSlot c i).choose_spec
  have slot_inj (c : Fin n) (a b : Fin m) (hab : a ≠ b) : slot c a ≠ slot c b := by
    intro eq
    have he : (shapeRow s c)[a.val]! = (shapeRow s c)[b.val]! :=
      (hslt c a).symm.trans ((congrArg (pos c) eq).trans (hslt c b))
    have ha : a.val < (shapeRow s c).length := by rw [hrow]; exact a.isLt
    have hb : b.val < (shapeRow s c).length := by rw [hrow]; exact b.isLt
    exact hab (Fin.ext ((row_nodup _ _).eq_of_getElem_eq ha hb (by simpa [ha,hb] using he)))
  have good := solve s hsorted hbounds hinter (fun c => (shapeRow_length s c).symm.trans (hrow c))
  obtain ⟨p,hp'⟩ := good R (fun c i => (F.edge c (slot c i)).2)
    (fun c a b ab => F.right_inj c _ _ (slot_inj c a b ab))
  refine ⟨fun c => slot c (p c), fun a b ab => ⟨?_,(hp' a b ab).2⟩⟩
  intro he
  apply (hp' a b ab).1
  exact (hslt a _).symm.trans ((congrArg label he).trans (hslt b _))

end AharoniBerger.Left
