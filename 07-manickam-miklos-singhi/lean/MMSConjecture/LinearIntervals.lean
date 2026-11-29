import MMSConjecture.Quadratic

namespace MMSConjecture.DoubleInterval

/-- On an integer lift of the circle, the first block starts at `start`. -/
structure Edge where
  start : Int
  first : Int
  gap : Int
  deriving DecidableEq, Repr

def Edge.valid (k : Int) (e : Edge) : Prop :=
  0 < e.first ∧ e.first < k ∧ 0 < e.gap ∧ e.gap < k

def Edge.weight (P : Int → Int) (k : Int) (e : Edge) : Int :=
  P (e.start+e.first) - P e.start + P (e.start+k+e.gap) - P (e.start+e.first+e.gap)

private def two (v k i j : Int) : List Edge :=
  [⟨v,i,j⟩, ⟨v+i,j,k-i⟩]

private def three (v k i j : Int) : List Edge :=
  [⟨v,i,j⟩, ⟨v+i,j,k+i/2-i⟩, ⟨v+k+j,i/2,k-j⟩]

/-- Slots for the five interval inequalities, for i ≥ 2 and i+j ≠ k. -/
def slots (v k i j : Int) : List Edge :=
  two v k i j ++ three v k i j ++ two (v+2*k) k i j ++ three (v+k+j) k i j ++
    (if i+j < k then
      [⟨v,i+j,i/2⟩, ⟨v+i,j+i/2,k-i-j⟩] ++ three (v+2*k-j) k i j
    else [⟨v+i,j,2*k-i-j⟩] ++ two (v+3*k-j) k i j)

theorem slots_valid {v k i j : Int} (hi : 2 ≤ i) (hik : i < k)
    (hj : 0 < j) (hjk : j < k) (hne : i+j ≠ k) :
    ∀ e ∈ slots v k i j, Edge.valid k e := by
  intro e he
  by_cases h : i+j < k <;>
    simp [slots,two,three,h] at he <;>
    (repeat' first | rcases he with he|he) <;>
    simp_all [Edge.valid] <;> omega

theorem slots_length (v k i j : Int) : (slots v k i j).length ≤ 15 := by
  by_cases h : i+j < k <;> simp [slots,two,three,h]

/-- A slot, the branch and the parity of i determine the parameters uniquely
    from the edge. This is the inverse count on the integer lift. -/
theorem slot_injective {v w k i j p q : Int} {t : Nat} {e : Edge}
    (hb : (i+j < k) ↔ (p+q < k)) (hp : i%2=p%2)
    (h₁ : (slots v k i j)[t]? = some e) (h₂ : (slots w k p q)[t]? = some e) :
    v=w ∧ i=p ∧ j=q := by
  have ht : t < 15 := by
    have h := slots_length v k i j
    apply Classical.byContradiction
    intro hn
    have : (slots v k i j)[t]? = none := List.getElem?_eq_none (by omega)
    rw [this] at h₁; contradiction
  have ht' : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 := by omega
  rcases ht' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    by_cases h : i+j<k
  all_goals
    first
    | have h' := hb.mp h
      simp [slots,two,three,h,h'] at h₁ h₂
    | have h' : ¬p+q<k := fun hx => h (hb.mpr hx)
      simp [slots,two,three,h,h'] at h₁ h₂
    all_goals subst e; simp_all <;> omega

/-- Distinguish inverse images of a slot using parity or the sum branch only
where the edge dimensions leave an ambiguity. -/
def dimensionTag (t i j k : Nat) : Nat :=
  match t with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3+i%2
  | 4 => 5+i%2
  | 5 => 7
  | 6 => 8
  | 7 => 9
  | 8 => 10+i%2
  | 9 => 12+i%2
  | 10 => if i+j<k then 14+i%2 else 16
  | 11 => if i+j<k then 17+i%2 else 19
  | 12 => if i+j<k then 20 else 21
  | 13 => 22+i%2
  | _ => 24+i%2
private def tagSlot (u : Nat) : Nat :=
  if u<1 then 0 else if u<2 then 1 else if u<3 then 2 else if u<5 then 3 else if u<7 then 4 else if u<8 then 5 else if u<9 then 6 else if u<10 then 7 else if u<12 then 8 else if u<14 then 9 else if u<17 then 10 else if u<20 then 11 else if u<22 then 12 else if u<24 then 13 else 14

theorem dimensionTag_spec {t i j k : Nat} (ht' : t<15) :
    dimensionTag t i j k < 26 ∧ tagSlot (dimensionTag t i j k)=t := by
  have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 := by omega
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> by_cases h : i+j<k <;> rcases (show i%2=0 ∨ i%2=1 by omega) with hpar|hpar <;> simp [dimensionTag,tagSlot,h,hpar]

theorem slot_dimensions_inverse {t u i j p q k : Nat} {e f : Edge} (ht : t<15) (hu : u<15)
    (hc : dimensionTag t i j k=dimensionTag u p q k)
    (he : (slots 0 k i j)[t]?=some e) (hf : (slots 0 k p q)[u]?=some f)
    (h₁ : e.first=f.first) (h₂ : e.gap=f.gap) : t=u ∧ i=p ∧ j=q := by
  have htu : t=u := (dimensionTag_spec ht).2.symm.trans ((congrArg tagSlot hc).trans (dimensionTag_spec hu).2)
  subst u; refine ⟨rfl,?_⟩
  have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 := by omega
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> by_cases h : i+j<k <;> by_cases h' : p+q<k
  all_goals
    have hi : ((i:Int)+j < k) ↔ i+j<k := by omega
    have hp : ((p:Int)+q < k) ↔ p+q<k := by omega
    simp [slots,two,three,hi,hp,h,h',dimensionTag] at he hf hc
    all_goals subst e; subst f; simp only at h₁ h₂; omega

private def neg (P : Int → Int) (k : Int) (es : List Edge) :=
  ∀ e ∈ es, e.weight P k < 0

private theorem neg_append (P : Int → Int) (k : Int) (x y : List Edge) :
    neg P k (x++y) ↔ neg P k x ∧ neg P k y := by
  simp [neg]; grind only

private theorem two_lt {v k i j : Int} {P : Int → Int} (h : neg P k (two v k i j)) :
    P (v+2*k) < P v := by
  simp [neg,two,Edge.weight] at h
  grind only

private theorem three_lt {v k i j : Int} {P : Int → Int} (h : neg P k (three v k i j)) :
    P (v+3*k) < P v := by
  simp [neg,three,Edge.weight] at h
  grind only

/-- Negative slots imply the length 2k, 3k and 4k inequalities and the two
    sign-dependent extensions, for any prefix-sum function on the integer lift. -/
theorem negative_intervals {v k i j : Int} {P : Int → Int}
    (h : ∀ e ∈ slots v k i j, e.weight P k < 0) :
    P (v+2*k) < P v ∧ P (v+3*k) < P v ∧ P (v+4*k) < P v ∧
    (P (v+i+j) < P (v+i) → P (v+4*k+j) < P v) ∧
    (P (v+i) ≤ P (v+i+j) → P (v+5*k-j) < P v) := by
  change neg P k (slots v k i j) at h
  simp only [slots,neg_append] at h
  obtain ⟨⟨⟨⟨h₂,h₃⟩,h₂'⟩,h₃'⟩,hp⟩ := h
  have ht := two_lt h₂
  have ht' := two_lt h₂'
  have hs := three_lt h₃
  have hs' := three_lt h₃'
  have he := h₂ ⟨v,i,j⟩ (by simp [two])
  simp only [Edge.weight] at he
  refine ⟨ht,hs,by grind only,by intro; grind only,?_⟩
  intro hgap
  split at hp
  · rw [neg_append] at hp
    have hh := three_lt hp.2
    have h := hp.1
    simp [neg,Edge.weight] at h
    grind only
  · rw [neg_append] at hp
    have hh := two_lt hp.2
    have h := hp.1
    simp [neg,Edge.weight] at h
    grind only

/-- A concrete failure of the displayed 3k gadget in the local
    Pokrovskiy source at k=2, i=j=1. Only the five distinct legal edges survive. -/
theorem source_boundary_witness :
    ∃ P : Int → Int,
      (∀ e ∈ ([⟨0,1,1⟩,⟨1,1,1⟩,⟨5,1,1⟩,⟨6,1,1⟩,
               ⟨4,1,1⟩] : List Edge), e.weight P 2 < 0) ∧ P 0 ≤ P 6 := by
  refine ⟨fun x => if x ≤ 4 then -x else if x ≤ 6 then 6-x else 6-x-6, ?_, by decide⟩
  intro e he
  simp at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> decide

private def shift (d : Int) (e : Edge) : Edge := ⟨e.start+d,e.first,e.gap⟩

private theorem shift_slots (v k i j d : Int) :
    slots (v+d) k i j = (slots v k i j).map (shift d) := by
  by_cases h : i+j < k <;> simp [slots,two,three,h,shift] <;> grind only

/-- Slot positions are equivariant under translation on the integer lift. -/
theorem slot_translate (v d k i j : Int) (t : Nat) :
    (slots (v+d) k i j)[t]? =
      ((slots v k i j)[t]?).map (fun e => ⟨e.start+d,e.first,e.gap⟩) := by
  rw [shift_slots,List.getElem?_map]; rfl

/-- Even across the cyclic seam, fixing the slot, branch and parity leaves
    at most one parameter triple with starting vertex in the standard range. -/
theorem cyclic_slot_injective {n v w k i j p q : Int} {t : Nat} {e f : Edge}
    (hv : 0 ≤ v ∧ v < n) (hw : 0 ≤ w ∧ w < n)
    (hb : (i+j < k) ↔ (p+q < k)) (hp : i%2=p%2)
    (h₁ : (slots v k i j)[t]? = some e) (h₂ : (slots w k p q)[t]? = some f)
    (he : e.start%n=f.start%n) (hi : e.first=f.first) (hj : e.gap=f.gap) :
    v=w ∧ i=p ∧ j=q := by
  let d := e.start-f.start
  have hf : shift d f=e := by cases e; cases f; simp_all [shift,d]; omega
  have h₂' : (slots (w+d) k p q)[t]? = some e := by
    rw [shift_slots,List.getElem?_map,h₂]; simp [hf]
  obtain ⟨heq,rfl,rfl⟩ := slot_injective hb hp h₁ h₂'
  have hemod : v%n=w%n := by
    have hh := congrArg (fun x => (x+f.start)%n) heq
    have hz : w+d+f.start=w+e.start := by dsimp [d]; omega
    rw [hz] at hh
    have hcong : (w+e.start)%n=(w+f.start)%n := by
      rw [Int.add_emod w e.start,he,← Int.add_emod]
    rw [hcong] at hh
    have := congrArg (fun z => (z+(-f.start))%n) hh
    simpa only [Int.emod_add_emod,Int.add_assoc,show f.start + -f.start=0 by omega,Int.add_zero] using this
  rw [Int.emod_eq_of_lt hv.1 hv.2,Int.emod_eq_of_lt hw.1 hw.2] at hemod
  exact ⟨hemod,rfl,rfl⟩

/-- A labeled occurrence in the clockwise replacement construction. -/
structure SlotOccurrence where
  vertex : Int
  first : Int
  gap : Int
  slot : Nat
  deriving DecidableEq

private def color (k : Int) (o : SlotOccurrence) : Nat :=
  4*o.slot + (if o.first+o.gap < k then 2 else 0) + (o.first%2).toNat

/-- A fixed cyclic edge can occupy at most sixty distinct labeled slots over
    all choices of the starting vertex and both parameters. -/
theorem cyclic_slot_multiplicity {n k : Int} (target : Edge) (occ : List SlotOccurrence)
    (hd : occ.Nodup)
    (hh : ∀ o ∈ occ, 0 ≤ o.vertex ∧ o.vertex < n ∧ ∃ e,
      (slots o.vertex k o.first o.gap)[o.slot]?=some e ∧
      e.start%n=target.start%n ∧ e.first=target.first ∧ e.gap=target.gap) :
    occ.length ≤ 60 := by
  have inj (x y : SlotOccurrence) (hx : x ∈ occ) (hy : y ∈ occ)
      (he : color k x=color k y) : x=y := by
    obtain ⟨h₁,h₂,e,h₃,h₄,h₅,h₆⟩ := hh x hx
    obtain ⟨h₇,h₈,f,h₉,h₁₀,h₁₁,h₁₂⟩ := hh y hy
    have hsplit : x.slot=y.slot ∧ ((x.first+x.gap < k) ↔ (y.first+y.gap < k)) ∧
        x.first%2=y.first%2 := by
      dsimp [color] at he; split at he <;> split at he <;> omega
    rw [← hsplit.1] at h₉
    obtain ⟨hv,hi,hj⟩ := cyclic_slot_injective ⟨h₁,h₂⟩ ⟨h₇,h₈⟩ hsplit.2.1 hsplit.2.2 h₃ h₉
      (by omega) (by omega) (by omega)
    cases x; cases y; simp_all
  have nd : (occ.map (color k)).Nodup := by
    clear hh
    induction occ with
    | nil => simp
    | cons x xs ih =>
      have hp := List.nodup_cons.mp hd
      apply List.nodup_cons.mpr
      constructor
      · intro h
        obtain ⟨y,hy,he⟩ := List.mem_map.mp h
        have hxy := inj y x (by simp [hy]) (by simp) he
        exact hp.1 (hxy ▸ hy)
      · exact ih hp.2 (fun y z hy hz => inj y z (by simp [hy]) (by simp [hz]))
  have sub : occ.map (color k) ⊆ List.range 60 := by
    intro c hc
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hc
    obtain ⟨_,_,e,he,_⟩ := hh o ho
    obtain ⟨hs,_⟩ := List.getElem?_eq_some_iff.mp he
    have := slots_length o.vertex k o.first o.gap
    apply List.mem_range.mpr
    dsimp [color]; split <;> omega
  simpa using nd.length_le_of_subset sub

end MMSConjecture.DoubleInterval
