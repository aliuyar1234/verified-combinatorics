import MMSConjecture.LinearIntervals

namespace MMSConjecture.DoubleInterval

private def law (u : Nat) (k i j a b : Int) : Prop :=
  match u with
  | 0 | 2 | 7 | 9 => a=i ∧ b=j
  | 1 | 8 => a=j ∧ b=k-i
  | 3 | 10 => a=j ∧ b=k+i/2-i ∧ i%2=0
  | 4 | 11 => a=j ∧ b=k+i/2-i ∧ i%2=1
  | 5 | 12 => a=i/2 ∧ b=k-j ∧ i%2=0
  | 6 | 13 => a=i/2 ∧ b=k-j ∧ i%2=1
  | 14 => a=i+j ∧ b=i/2 ∧ i+j<k ∧ i%2=0
  | 15 => a=i+j ∧ b=i/2 ∧ i+j<k ∧ i%2=1
  | 16 => a=j ∧ b=2*k-i-j ∧ k<i+j
  | 17 => a=j+i/2 ∧ b=k-i-j ∧ i+j<k ∧ i%2=0
  | 18 => a=j+i/2 ∧ b=k-i-j ∧ i+j<k ∧ i%2=1
  | 19 => a=i ∧ b=j ∧ k<i+j
  | 20 => a=i ∧ b=j ∧ i+j<k
  | 21 => a=j ∧ b=k-i ∧ k<i+j
  | 22 => a=j ∧ b=k+i/2-i ∧ i+j<k ∧ i%2=0
  | 23 => a=j ∧ b=k+i/2-i ∧ i+j<k ∧ i%2=1
  | 24 => a=i/2 ∧ b=k-j ∧ i+j<k ∧ i%2=0
  | 25 => a=i/2 ∧ b=k-j ∧ i+j<k ∧ i%2=1
  | _ => False

private def palette (t : Nat) : Nat :=
  match t with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 | 32 => 5
  | 6 | 39 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 | 40 => 10
  | 11 => 11
  | 12 | 38 => 12
  | 13 | 31 => 13
  | 14 | 29 => 14
  | 15 | 36 => 15
  | 16 | 18 => 16
  | 17 | 49 => 17
  | 19 | 20 => 18
  | 21 | 22 => 19
  | 23 | 46 => 20
  | 24 | 50 => 21
  | 25 | 51 => 22
  | 26 => 23
  | 27 => 24
  | 28 => 25
  | 30 | 41 => 26
  | 33 => 27
  | 34 => 28
  | 35 => 29
  | 37 => 30
  | 42 | 44 => 31
  | 43 | 45 => 32
  | 47 | 48 => 33
  | _ => 0

private def labels (c : Nat) : Nat × Nat :=
  match c with
  | 0 => (0,0)
  | 1 => (1,1)
  | 2 => (2,2)
  | 3 => (3,3)
  | 4 => (4,4)
  | 5 => (5,32)
  | 6 => (6,39)
  | 7 => (7,7)
  | 8 => (8,8)
  | 9 => (9,9)
  | 10 => (10,40)
  | 11 => (11,11)
  | 12 => (12,38)
  | 13 => (13,31)
  | 14 => (14,29)
  | 15 => (15,36)
  | 16 => (16,18)
  | 17 => (17,49)
  | 18 => (19,20)
  | 19 => (21,22)
  | 20 => (23,46)
  | 21 => (24,50)
  | 22 => (25,51)
  | 23 => (26,26)
  | 24 => (27,27)
  | 25 => (28,28)
  | 26 => (30,41)
  | 27 => (33,33)
  | 28 => (34,34)
  | 29 => (35,35)
  | 30 => (37,37)
  | 31 => (42,44)
  | 32 => (43,45)
  | 33 => (47,48)
  | _ => (0,0)

private theorem palette_view (u : Nat) (hu : u<52) :
    palette u<34 ∧ (u=(labels (palette u)).1 ∨ u=(labels (palette u)).2) := by
  have hcases : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 ∨ u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 ∨ u=21 ∨ u=22 ∨ u=23 ∨ u=24 ∨ u=25 ∨ u=26 ∨ u=27 ∨ u=28 ∨ u=29 ∨ u=30 ∨ u=31 ∨ u=32 ∨ u=33 ∨ u=34 ∨ u=35 ∨ u=36 ∨ u=37 ∨ u=38 ∨ u=39 ∨ u=40 ∨ u=41 ∨ u=42 ∨ u=43 ∨ u=44 ∨ u=45 ∨ u=46 ∨ u=47 ∨ u=48 ∨ u=49 ∨ u=50 ∨ u=51 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

def edgeColor (u : Fin 52) : Fin 34 := ⟨palette u.val,(palette_view _ u.isLt).1⟩

private def orientedLaw (u : Nat) (k i j a b : Int) :=
  law (u%26) k i j (if u<26 then a else k-a) b

private theorem recover {l m : Fin 52} {k i j p q a b : Int}
    (hi : 2≤i ∧ i<k ∧ 0<j ∧ j<k ∧ i+j≠k)
    (hp : 2≤p ∧ p<k ∧ 0<q ∧ q<k ∧ p+q≠k)
    (hl : orientedLaw l.val k i j a b) (hm : orientedLaw m.val k p q a b)
    (he : edgeColor l=edgeColor m) : l=m := by
  have eq := congrArg Fin.val he
  change palette l.val=palette m.val at eq
  have h₁ := (palette_view _ l.isLt).2
  have h₂ := (palette_view _ m.isLt).2
  rw [←eq] at h₂
  generalize hc : palette l.val=c at h₁ h₂
  have hlt : c<34 := hc ▸ (palette_view _ l.isLt).1
  apply Fin.ext
  have hcases : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 ∨ c=19 ∨ c=20 ∨ c=21 ∨ c=22 ∨ c=23 ∨ c=24 ∨ c=25 ∨ c=26 ∨ c=27 ∨ c=28 ∨ c=29 ∨ c=30 ∨ c=31 ∨ c=32 ∨ c=33 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [labels] at h₁ h₂
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂]
    all_goals first | rfl | (rw [h₁] at hl; rw [h₂] at hm; simp [orientedLaw,law] at hl hm; omega)

private theorem slot_law {k i j t : Nat} {e : Edge} (ht : t<15) (hb : i+j≠k)
    (h : (slots 0 k i j)[t]?=some e) : law (dimensionTag t i j k) k i j e.first e.gap := by
  let v : Int := 0
  let two := fun (w : Int) => [Edge.mk w i j,⟨w+i,j,(k:Int)-i⟩]
  let three := fun (w : Int) => [Edge.mk w i j,⟨w+i,j,(k:Int)+(i:Int)/2-i⟩,⟨w+k+j,(i:Int)/2,(k:Int)-j⟩]
  change ((two v ++ three v ++ two (v+2*k) ++ three (v+k+j)) ++
    (if (i:Int)+j<k then [⟨v,(i:Int)+j,(i:Int)/2⟩,⟨v+i,(j:Int)+(i:Int)/2,(k:Int)-i-j⟩] ++ three (v+2*k-j)
     else [⟨v+i,j,2*(k:Int)-i-j⟩] ++ two (v+3*k-j)))[t]? = some e at h
  have hcases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    by_cases sum : i+j<k <;> rcases (show i%2=0 ∨ i%2=1 by omega) with par|par
    all_goals
      have cast : ((i:Int)+j<k) ↔ i+j<k := by omega
      simp [two,three,v,cast,sum] at h
      all_goals subst e; simp [dimensionTag,law,sum,par] <;> omega

/-- Equal compressed labels and equal oriented dimensions recover the original
labels, including the orientation. Each of the 18 merged pairs is disjoint. -/
theorem compressed_label_inverse {k i j p q t u : Nat} {d d' : Bool} {e f : Edge}
    {l m : Fin 52} (ht : t<15) (hu : u<15)
    (hij : 2≤i ∧ i<k ∧ 0<j ∧ j<k ∧ i+j≠k)
    (hpq : 2≤p ∧ p<k ∧ 0<q ∧ q<k ∧ p+q≠k)
    (he : (slots 0 k i j)[t]?=some e) (hf : (slots 0 k p q)[u]?=some f)
    (hl : l.val=(if d then 26 else 0)+dimensionTag t i j k)
    (hm : m.val=(if d' then 26 else 0)+dimensionTag u p q k)
    (ha : (if d then (k:Int)-e.first else e.first)=(if d' then (k:Int)-f.first else f.first))
    (hb : e.gap=f.gap) (hc : edgeColor l=edgeColor m) : l=m := by
  have spec {i j t : Nat} {l : Fin 52} {d : Bool} {e : Edge} (ht : t<15) (hne : i+j≠k)
      (he : (slots 0 k i j)[t]?=some e) (hl : l.val=(if d then 26 else 0)+dimensionTag t i j k) :
      orientedLaw l.val k i j (if d then (k:Int)-e.first else e.first) e.gap := by
    have hs := slot_law ht hne he
    have hn := (dimensionTag_spec (i:=i) (j:=j) (k:=k) ht).1
    unfold orientedLaw; rw [hl]; cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add]
    · rwa [Nat.mod_eq_of_lt hn,ite_eq_left hn]
    · rw [show (26+dimensionTag t i j k)%26=dimensionTag t i j k by omega,ite_eq_right (by omega),show (k:Int)-(k-e.first)=e.first by omega]; exact hs
  have h₁ := spec ht hij.2.2.2.2 he hl
  have h₂ := spec hu hpq.2.2.2.2 hf hm
  rw [ha,hb] at h₁
  exact recover (by omega) (by omega) h₁ h₂ hc

private def clockwisePalette (u : Nat) : Fin 21 :=
  match u with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 | 14 => 3
  | 4 | 15 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 16 | 18 => 14
  | 17 => 15
  | 19 | 20 => 16
  | 21 | 24 => 17
  | 22 => 18
  | 23 => 19
  | 25 => 20
  | _ => 0

private def clockwiseLabels (c : Nat) : Nat × Nat :=
  match c with
  | 0 => (0,0)
  | 1 => (1,1)
  | 2 => (2,2)
  | 3 => (3,14)
  | 4 => (4,15)
  | 5 => (5,5)
  | 6 => (6,6)
  | 7 => (7,7)
  | 8 => (8,8)
  | 9 => (9,9)
  | 10 => (10,10)
  | 11 => (11,11)
  | 12 => (12,12)
  | 13 => (13,13)
  | 14 => (16,18)
  | 15 => (17,17)
  | 16 => (19,20)
  | 17 => (21,24)
  | 18 => (22,22)
  | 19 => (23,23)
  | 20 => (25,25)
  | _ => (0,0)

/-- A single orientation requires only 21 colors. The second orientation
uses the same table after reflecting the edge dimensions. -/
def clockwiseColor (i j k t : Nat) := clockwisePalette (dimensionTag t i j k)

theorem clockwise_color_inverse {k i j p q t u : Nat} {e f : Edge}
    (ht : t<15) (hu : u<15)
    (hi : 2≤i ∧ i<k ∧ 0<j ∧ j<k ∧ i+j≠k)
    (hp : 2≤p ∧ p<k ∧ 0<q ∧ q<k ∧ p+q≠k)
    (he : (slots 0 k i j)[t]?=some e) (hf : (slots 0 k p q)[u]?=some f)
    (ha : e.first=f.first) (hb : e.gap=f.gap) (hc : clockwiseColor i j k t=clockwiseColor p q k u) :
    t=u ∧ i=p ∧ j=q := by
  have view (z : Nat) (hz : z<26) : z=(clockwiseLabels (clockwisePalette z).val).1 ∨ z=(clockwiseLabels (clockwisePalette z).val).2 := by
    have : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 ∨ z=19 ∨ z=20 ∨ z=21 ∨ z=22 ∨ z=23 ∨ z=24 ∨ z=25 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let l := dimensionTag t i j k
  let r := dimensionTag u p q k
  have h₁ := view l (dimensionTag_spec ht).1
  have h₂ := view r (dimensionTag_spec hu).1
  change clockwisePalette l=clockwisePalette r at hc
  rw [←hc] at h₂
  have hl : law l k i j e.first e.gap := slot_law ht hi.2.2.2.2 he
  have hr : law r k p q f.first f.gap := slot_law hu hp.2.2.2.2 hf
  rw [ha,hb] at hl
  apply slot_dimensions_inverse ht hu _ he hf ha hb
  change l=r
  generalize hh : (clockwisePalette l).val=c at h₁ h₂
  have hlt := (clockwisePalette l).isLt; rw [hh] at hlt
  have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 ∨ c=19 ∨ c=20 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [clockwiseLabels] at h₁ h₂
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂]
    all_goals first | rfl | (rw [h₁] at hl; rw [h₂] at hr; simp [law] at hl hr; omega)

theorem slot_start_span {k i j t : Nat} {e : Edge} (ht : t<15)
    (hi : i<k) (hj : j<k) (h : (slots 0 k i j)[t]?=some e) : 0≤e.start ∧ e.start≤6*k := by
  let v : Int := 0
  let two := fun (w : Int) => [Edge.mk w i j,⟨w+i,j,(k:Int)-i⟩]
  let three := fun (w : Int) => [Edge.mk w i j,⟨w+i,j,(k:Int)+(i:Int)/2-i⟩,⟨w+k+j,(i:Int)/2,(k:Int)-j⟩]
  change ((two v ++ three v ++ two (v+2*k) ++ three (v+k+j)) ++
    (if (i:Int)+j<k then [⟨v,(i:Int)+j,(i:Int)/2⟩,⟨v+i,(j:Int)+(i:Int)/2,(k:Int)-i-j⟩] ++ three (v+2*k-j)
     else [⟨v+i,j,2*(k:Int)-i-j⟩] ++ two (v+3*k-j)))[t]? = some e at h
  have hcases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    by_cases hsum : (i:Int)+j<k <;> simp [two,three,v,hsum] at h
    all_goals subst e; simp; omega

end MMSConjecture.DoubleInterval
