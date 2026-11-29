import AharoniBerger.Classify
import AharoniBerger.FiveParallelClose

namespace AharoniBerger.FiveClassify

open FourMixed (Apart Matching)
open FiveParallel (FourRainbow)
private abbrev Row (m L R : Nat) := Fin m → Fin L × Fin R

/-- Equality of the edge sets of two rows. -/
def EqualRows {k m L R} (a : Row k L R) (b : Row m L R) : Prop :=
  (∀ i, ∃ j, a i = b j) ∧ (∀ j, ∃ i, a i = b j)

/-- Every vertex used by the first row occurs on the same shore of the second. -/
def SupportedBy {k m L R} (a : Row k L R) (b : Row m L R) : Prop :=
  (∀ i, ∃ j, (a i).1 = (b j).1) ∧ (∀ i, ∃ j, (a i).2 = (b j).2)

private abbrev Separate {k m L R} (a : Row k L R) (b : Row m L R) :=
  ∀ i j, a i ≠ b j

private abbrev Triple {L R} (a b c : Row 3 L R) :=
  ∃ i j k, Apart (a i) (b j) ∧ Apart (a i) (c k) ∧ Apart (b j) (c k)

private def tripleFamily {L R} (a b c : Row 3 L R) (ha : Matching a)
    (hb : Matching b) (hc : Matching c) : MatchingFamily 3 3 L R := {
    edge := fun x => match x with | 0 => a | 1 => b | 2 => c
    left_inj := fun x i j h => match x with
      | 0 => (ha i j h).1 | 1 => (hb i j h).1 | 2 => (hc i j h).1
    right_inj := fun x i j h => match x with
      | 0 => (ha i j h).2 | 1 => (hb i j h).2 | 2 => (hc i j h).2 }

private theorem three {L R} {a b c : Row 3 L R} (ha : Matching a)
    (hb : Matching b) (hc : Matching c) (no : ¬ Triple a b c) :
    SupportedBy a c ∧ SupportedBy b c ∧
    ((EqualRows a b ∧ Separate a c) ∨ (EqualRows a c ∧ Separate a b) ∨
      (EqualRows b c ∧ Separate a b)) := by
  let F := tripleFamily a b c ha hb hc
  have bad : ¬ F.HasRainbowMatching := by
    rintro ⟨p,h⟩
    exact no ⟨p 0,p 1,p 2,h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)⟩
  obtain ⟨ab,ac,patterns⟩ := (Solution.obstruction_three F).mp bad
  refine ⟨⟨ac.1,ac.2.1⟩, ⟨?_,?_⟩, patterns⟩
  · intro i
    obtain ⟨j,hj⟩ := ab.2.2.1 i
    obtain ⟨k,hk⟩ := ac.1 j
    exact ⟨k,hj.symm.trans hk⟩
  · intro i
    obtain ⟨j,hj⟩ := ab.2.2.2 i
    obtain ⟨k,hk⟩ := ac.2.1 j
    exact ⟨k,hj.symm.trans hk⟩

private def dropSlot (i : Fin 4) (j : Fin 3) : Fin 4 :=
  if j.val < i.val then j.castSucc else j.succ

private theorem dropSlot_spec : ∀ x : Fin 4,
    (∀ i j, i ≠ j → dropSlot x i ≠ dropSlot x j) ∧ (∀ i, x ≠ dropSlot x i) ∧
    (∀ j, j = x ∨ ∃ i, dropSlot x i = j) := by decide

private def spare {s : Fin 3 → Fin 5} (u : Fin 5) := ∀ i, s i ≠ u

private theorem others : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
    ∃ u v : Fin 5, u ≠ v ∧ a ≠ u ∧ b ≠ u ∧ c ≠ u ∧
    a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ ∀ i, i=a ∨ i=b ∨ i=c ∨ i=u ∨ i=v := by decide

private theorem spares (s : Fin 3 → Fin 5) (h : ∀ i j, i ≠ j → s i ≠ s j) :
    ∃ u v, u ≠ v ∧ spare (s := s) u ∧ spare (s := s) v ∧
      ∀ i, (∃ j, s j = i) ∨ i = u ∨ i = v := by
  obtain ⟨u,v,ne,au,bu,cu,av,bv,cv,all⟩ := others (s 0) (s 1) (s 2)
    (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide))
  refine ⟨u,v,ne,?_,?_,?_⟩
  · intro i; match i with | 0 => exact au | 1 => exact bu | 2 => exact cu
  · intro i; match i with | 0 => exact av | 1 => exact bv | 2 => exact cv
  · intro i; rcases all i with e|e|e|e|e
    · exact Or.inl ⟨0,e.symm⟩
    · exact Or.inl ⟨1,e.symm⟩
    · exact Or.inl ⟨2,e.symm⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

private theorem opposite {L R} {a b : Fin L × Fin R} (h : Apart a b) : Apart b a :=
  ⟨h.1.symm,h.2.symm⟩

private theorem spare_free {L R} {a : Row 3 L R} {q : Row 5 L R} {s : Fin 3 → Fin 5}
    {t : Fin 5} (hq : Matching q) (hs : SupportedBy a (q ∘ s)) (away : spare (s := s) t) :
    ∀ i, Apart (a i) (q t) := by
  intro i
  obtain ⟨j,hj⟩ := hs.1 i
  obtain ⟨k,hk⟩ := hs.2 i
  exact ⟨fun e => (hq (s j) t (away j)).1 (hj.symm.trans e),
         fun e => (hq (s k) t (away k)).2 (hk.symm.trans e)⟩

private theorem pick_two {L R} {a b : Row 3 L R} (ha : Matching a) (hb : Matching b) :
    ∃ i j, Apart (a i) (b j) := by
  let F : MatchingFamily 2 3 L R := {
    edge := fun c => match c with | 0 => a | 1 => b
    left_inj := fun c i j h => match c with | 0 => (ha i j h).1 | 1 => (hb i j h).1
    right_inj := fun c i j h => match c with | 0 => (ha i j h).2 | 1 => (hb i j h).2 }
  obtain ⟨p,h⟩ := Solution.ab_n2 L R F
  exact ⟨p 0,p 1,h 0 1 (by decide)⟩

/-- After the common edge is deleted, two short rows coincide. The last
short row is the three-edge core of the long row, and has no edge in
common with the repeated row. -/
def ResidualPattern {L R} (a b c q : Row 3 L R) : Prop :=
  (EqualRows a b ∧ EqualRows c q ∧ Separate a q) ∨
  (EqualRows a c ∧ EqualRows b q ∧ Separate a q) ∨
  (EqualRows b c ∧ EqualRows a q ∧ Separate b q)

/-- The crossing consists of a common edge of the three short rows and two
distinct edges of the long row meeting its opposite endpoints. -/
def CrossingCycle {L R} (f g h : Row 4 L R) (q : Row 5 L R) : Prop :=
  ∃ x y z : Fin 4, f x = g y ∧ f x = h z ∧
  ∃ (s : Fin 3 → Fin 5) (u v : Fin 5), (∀ i j, i ≠ j → s i ≠ s j) ∧
    u ≠ v ∧ spare (s := s) u ∧ spare (s := s) v ∧
    (∀ i, (∃ j, s j = i) ∨ i = u ∨ i = v) ∧
    (f x).1 = (q u).1 ∧ (f x).2 = (q v).2 ∧
    SupportedBy (f ∘ dropSlot x) (q ∘ s) ∧ SupportedBy (g ∘ dropSlot y) (q ∘ s) ∧
    SupportedBy (h ∘ dropSlot z) (q ∘ s) ∧
    ResidualPattern (f ∘ dropSlot x) (g ∘ dropSlot y) (h ∘ dropSlot z) (q ∘ s)

private abbrev PairShape {L R} (a b q : Row 3 L R) :=
  (EqualRows a b ∧ Separate a q) ∨ (EqualRows a q ∧ Separate a b) ∨
    (EqualRows b q ∧ Separate a b)

private theorem different {L R} {a b q : Row 3 L R} (p : PairShape a b q)
    (ha : EqualRows a q) (hb : EqualRows b q) : False := by
  obtain ⟨i, hi⟩ := ha.2 0
  obtain ⟨j, hj⟩ := hb.2 0
  rcases p with pp | pp | pp
  · exact pp.2 i 0 hi
  · exact pp.2 i j (hi.trans hj.symm)
  · exact pp.2 i j (hi.trans hj.symm)

private theorem classify_pairs {L R} {a b c q : Row 3 L R}
    (ab : PairShape a b q) (ac : PairShape a c q) (bc : PairShape b c q)
    (distinct : EqualRows a b → EqualRows a c → False) : ResidualPattern a b c q := by
  by_cases ha : EqualRows a q
  · have hb := different ab ha
    have hc := different ac ha
    rcases bc with p|p|p
    · exact Or.inr (Or.inr ⟨p.1,ha,p.2⟩)
    · exact False.elim (hb p.1)
    · exact False.elim (hc p.1)
  by_cases hb : EqualRows b q
  · have hc := different bc hb
    rcases ac with p|p|p
    · exact Or.inr (Or.inl ⟨p.1,hb,p.2⟩)
    · exact False.elim (ha p.1)
    · exact False.elim (hc p.1)
  have ab' : EqualRows a b ∧ Separate a q := by rcases ab with p|p|p <;> grind only
  by_cases hc : EqualRows c q
  · exact Or.inl ⟨ab'.1,hc,ab'.2⟩
  rcases ac with p|p|p
  · exact False.elim (distinct ab'.1 p.1)
  · exact False.elim (ha p.1)
  · exact False.elim (hc p.1)

private theorem away_slots {L R} (q : Row 5 L R) (hq : Matching q) (e : Fin L × Fin R) :
    ∃ s : Fin 3 → Fin 5, (∀ i j, i ≠ j → s i ≠ s j) ∧ ∀ i, Apart e (q (s i)) := by
  let F : MatchingFamily 1 5 L R := {
    edge := fun _ => q
    left_inj := fun _ i j hn => (hq i j hn).1
    right_inj := fun _ i j hn => (hq i j hn).2 }
  exact Solution.safeSlots_two F 0 e (by decide)

/-- A failed family of sizes 4,4,4,5 has a unique structure up to relabeling.
Its residual triples live on a six-cycle, and its two other long-row edges
meet opposite ends of the common short-row edge. -/
theorem crossing_of_no_rainbow {L R} (f g h : Row 4 L R) (q : Row 5 L R)
    (hf : Matching f) (hg : Matching g) (hh : Matching h) (hq : Matching q)
    (no : ¬ FourRainbow f g h q) : CrossingCycle f g h q := by
  have common := FiveParallel.obstruction_of_left_support FiveObst.left_contains
  obtain ⟨x,y,z,ex,ey⟩ := (common _ _ f g h q hf hg hh hq no).1
  obtain ⟨s,si,qs⟩ := away_slots q hq (f x)
  obtain ⟨u,v,uv,su,sv,all⟩ := spares s si
  let a := f ∘ dropSlot x
  let b := g ∘ dropSlot y
  let c := h ∘ dropSlot z
  let w := q ∘ s
  have ma : Matching a := fun i j hn => hf _ _ ((dropSlot_spec x).1 i j hn)
  have mb : Matching b := fun i j hn => hg _ _ ((dropSlot_spec y).1 i j hn)
  have mc : Matching c := fun i j hn => hh _ _ ((dropSlot_spec z).1 i j hn)
  have mw : Matching w := fun i j hn => hq _ _ (si i j hn)
  have xa i : Apart (f x) (a i) := hf _ _ ((dropSlot_spec x).2.1 i)
  have xb i : Apart (f x) (b i) := ex ▸ hg _ _ ((dropSlot_spec y).2.1 i)
  have xc i : Apart (f x) (c i) := ey ▸ hh _ _ ((dropSlot_spec z).2.1 i)
  have ab : ¬ Triple a b w := by
    rintro ⟨i,j,k,ab,aw,bw⟩
    exact no ⟨dropSlot x i,dropSlot y j,z,s k,ab,ey ▸ opposite (xa i),aw,
      ey ▸ opposite (xb j),bw,ey ▸ qs k⟩
  have ac : ¬ Triple a c w := by
    rintro ⟨i,j,k,ac,aw,cw⟩
    exact no ⟨dropSlot x i,y,dropSlot z j,s k,ex ▸ opposite (xa i),ac,aw,
      ex ▸ xc j,ex ▸ qs k,cw⟩
  have bc : ¬ Triple b c w := by
    rintro ⟨i,j,k,bc,bw,cw⟩
    exact no ⟨x,dropSlot y i,dropSlot z j,s k,xb i,xc j,qs k,bc,bw,cw⟩
  obtain ⟨sa,sb,pab⟩ := three ma mb mw ab
  obtain ⟨_,sc,pac⟩ := three ma mc mw ac
  have pbc := (three mb mc mw bc).2.2
  have multi : ResidualPattern a b c w := by
    apply classify_pairs pab pac pbc
    intro eqb eqc
    obtain ⟨j,ej⟩ := eqb.1 1
    obtain ⟨k,ek⟩ := eqc.1 2
    apply no
    refine ⟨dropSlot x 0,dropSlot y j,dropSlot z k,u,?_⟩
    change Apart (a 0) (b j) ∧ Apart (a 0) (c k) ∧ Apart (a 0) (q u) ∧
      Apart (b j) (c k) ∧ Apart (b j) (q u) ∧ Apart (c k) (q u)
    rw [← ej, ← ek]
    exact ⟨ma 0 1 (by decide), ma 0 2 (by decide), spare_free hq sa su 0,
      ma 1 2 (by decide), spare_free hq sa su 1, spare_free hq sa su 2⟩
  have hit (t : Fin 5) (ht : spare (s := s) t) :
      (f x).1 = (q t).1 ∨ (f x).2 = (q t).2 := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,j,ab⟩ := pick_two ma mb
    apply no
    exact ⟨dropSlot x i,dropSlot y j,z,t,ab,ey ▸ opposite (xa i), spare_free hq sa ht i,
      ey ▸ opposite (xb j), spare_free hq sb ht j, ey ▸ (not_or.mp hn)⟩
  refine ⟨x,y,z,ex,ey,s,?_⟩
  rcases hit u su with hu | hu <;> rcases hit v sv with hv | hv
  · exact False.elim ((hq u v uv).1 (hu.symm.trans hv))
  · exact ⟨u,v,si,uv,su,sv,all,hu,hv,sa,sb,sc,multi⟩
  · exact ⟨v,u,si,uv.symm,sv,su,fun i => (all i).imp id Or.symm,hv,hu,sa,sb,sc,multi⟩
  · exact False.elim ((hq u v uv).2 (hu.symm.trans hv))

private theorem reverse_cover {α} {m} (a b : Fin m → α) (hi : Function.Injective a)
    (h : ∀ i, ∃ j, a i = b j) : ∀ j, ∃ i, a i = b j := by
  let p i := (h i).choose
  have he i : a i = b (p i) := (h i).choose_spec
  have hp : Function.Injective p := fun {i j} e =>
    hi ((he i).trans ((congrArg b e).trans (he j).symm))
  intro j
  obtain ⟨i,rfl⟩ := Left.fin_onto hp j
  exact ⟨i, he i⟩

private theorem reverse_support {m L R} {a b : Row m L R} (ma : Matching a)
    (h : SupportedBy a b) : SupportedBy b a := by
  have lv := reverse_cover (fun i => (a i).1) (fun j => (b j).1)
    (fun {i j} e => Classical.byContradiction fun ne => (ma i j ne).1 e) h.1
  have rv := reverse_cover (fun i => (a i).2) (fun j => (b j).2)
    (fun {i j} e => Classical.byContradiction fun ne => (ma i j ne).2 e) h.2
  exact ⟨fun j => ⟨(lv j).choose,(lv j).choose_spec.symm⟩,
         fun j => ⟨(rv j).choose,(rv j).choose_spec.symm⟩⟩

private theorem support_trans {m L R} {a b c : Row m L R} (ab : SupportedBy a b)
    (bc : SupportedBy b c) : SupportedBy a c := by
  constructor
  · intro i
    obtain ⟨j, e⟩ := ab.1 i
    obtain ⟨k, g⟩ := bc.1 j
    exact ⟨k, e.trans g⟩
  · intro i
    obtain ⟨j, e⟩ := ab.2 i
    obtain ⟨k, g⟩ := bc.2 j
    exact ⟨k, e.trans g⟩

private theorem triples_fail {L R} {a b c w : Row 3 L R} (ma : Matching a) (mb : Matching b)
    (mc : Matching c) (sa : SupportedBy a w) (sb : SupportedBy b w) (sc : SupportedBy c w)
    (p : PairShape a b c) : ¬ Triple a b c := by
  let F := tripleFamily a b c ma mb mc
  have ab := support_trans sa (reverse_support mb sb)
  have ac := support_trans sa (reverse_support mc sc)
  have ba := reverse_support ma ab
  have ca := reverse_support ma ac
  have sas : Solution.SameSupports F 0 1 :=
    ⟨ab.1,ab.2,fun j => ⟨(ba.1 j).choose,(ba.1 j).choose_spec.symm⟩,
       fun j => ⟨(ba.2 j).choose,(ba.2 j).choose_spec.symm⟩⟩
  have scs : Solution.SameSupports F 0 2 :=
    ⟨ac.1,ac.2,fun j => ⟨(ca.1 j).choose,(ca.1 j).choose_spec.symm⟩,
       fun j => ⟨(ca.2 j).choose,(ca.2 j).choose_spec.symm⟩⟩
  have no := (Solution.obstruction_three F).mpr ⟨sas,scs,p⟩
  rintro ⟨i,j,k,ab,ac,bc⟩
  apply no
  let pick : Fin 3 → Fin 3 := fun t => match t with | 0 => i | 1 => j | 2 => k
  refine ⟨pick, ?_⟩
  intro t u hn
  match t,u with
  | 0,0 | 1,1 | 2,2 => exact False.elim (hn rfl)
  | 0,1 => exact ab | 0,2 => exact ac | 1,2 => exact bc
  | 1,0 => exact opposite ab | 2,0 => exact opposite ac | 2,1 => exact opposite bc

private theorem sep_of_eq {m L R} {a b c : Row m L R} (s : Separate a b)
    (e : EqualRows c b) : Separate a c := by
  intro i j eq
  obtain ⟨k,h⟩ := e.1 j
  exact s i k (eq.trans h)

private theorem flip_sep {m L R} {a b : Row m L R} (s : Separate a b) : Separate b a :=
  fun i j eq => s j i eq.symm

private theorem flip_eq {m L R} {a b : Row m L R} (h : EqualRows a b) : EqualRows b a :=
  ⟨fun j => ⟨(h.2 j).choose,(h.2 j).choose_spec.symm⟩,
   fun i => ⟨(h.1 i).choose,(h.1 i).choose_spec.symm⟩⟩

private theorem four_triples {L R} {a b c w : Row 3 L R} (p : ResidualPattern a b c w) :
    PairShape a b c ∧ PairShape a b w ∧ PairShape a c w ∧ PairShape b c w := by
  rcases p with ⟨ab,cw,aw⟩ | ⟨ac,bw,aw⟩ | ⟨bc,aw,bw⟩
  · have ac := sep_of_eq aw cw
    have bc := flip_sep (sep_of_eq (flip_sep ac) (flip_eq ab))
    exact ⟨.inl ⟨ab,ac⟩,.inl ⟨ab,aw⟩,.inr (.inr ⟨cw,ac⟩),.inr (.inr ⟨cw,bc⟩)⟩
  · have ab := sep_of_eq aw bw
    have bc := sep_of_eq (flip_sep ab) (flip_eq ac)
    exact ⟨.inr (.inl ⟨ac,ab⟩),.inr (.inr ⟨bw,ab⟩),.inl ⟨ac,aw⟩,.inr (.inl ⟨bw,bc⟩)⟩
  · have ab := flip_sep (sep_of_eq bw aw)
    have ac := sep_of_eq ab (flip_eq bc)
    exact ⟨.inr (.inr ⟨bc,ab⟩),.inr (.inl ⟨aw,ab⟩),.inr (.inl ⟨aw,ac⟩),.inl ⟨bc,bw⟩⟩

/-- The crossing-cycle form is sufficient as well as necessary. -/
theorem no_rainbow_iff_crossing {L R} (f g h : Row 4 L R) (q : Row 5 L R)
    (hf : Matching f) (hg : Matching g) (hh : Matching h) (hq : Matching q) :
    ¬ FourRainbow f g h q ↔ CrossingCycle f g h q := by
  refine ⟨crossing_of_no_rainbow f g h q hf hg hh hq,?_⟩
  rintro ⟨x,y,z,ex,ey,s,u,v,si,_,_,_,all,hu,hv,sa,sb,sc,pat⟩
  have ma : Matching (f ∘ dropSlot x) := fun i j hn => hf _ _ ((dropSlot_spec x).1 i j hn)
  have mb : Matching (g ∘ dropSlot y) := fun i j hn => hg _ _ ((dropSlot_spec y).1 i j hn)
  have mc : Matching (h ∘ dropSlot z) := fun i j hn => hh _ _ ((dropSlot_spec z).1 i j hn)
  have mw : Matching (q ∘ s) := fun i j hn => hq _ _ (si i j hn)
  have sw : SupportedBy (q ∘ s) (q ∘ s) := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩⟩
  obtain ⟨p₁,p₂,p₃,p₄⟩ := four_triples pat
  have n₁ := triples_fail ma mb mc sa sb sc p₁
  have n₂ := triples_fail ma mb mw sa sb sw p₂
  have n₃ := triples_fail ma mc mw sa sc sw p₃
  have n₄ := triples_fail mb mc mw sb sc sw p₄
  rintro ⟨i,j,k,t,fg,fh,fq,gh,gq,hq'⟩
  rcases all t with ⟨l,rfl⟩ | hit
  · rcases (dropSlot_spec x).2.2 i with rfl|⟨i,rfl⟩ <;>
      rcases (dropSlot_spec y).2.2 j with rfl|⟨j,rfl⟩ <;>
      rcases (dropSlot_spec z).2.2 k with rfl|⟨k,rfl⟩
    all_goals first
      | exact n₂ ⟨i,j,l,fg,fq,gq⟩
      | exact n₃ ⟨i,k,l,fh,fq,hq'⟩
      | exact n₄ ⟨j,k,l,gh,gq,hq'⟩
      | exact fg.1 (congrArg Prod.fst ex)
      | exact fh.1 (congrArg Prod.fst ey)
      | exact gh.1 (congrArg Prod.fst (ex.symm.trans ey))
  · have collide : ¬ Apart (f x) (q t) := by rcases hit with rfl | rfl <;> grind only
    have ni : i ≠ x := fun eq => collide (eq ▸ fq)
    have nj : j ≠ y := fun eq => collide (ex ▸ eq ▸ gq)
    have nk : k ≠ z := fun eq => collide (ey ▸ eq ▸ hq')
    obtain ⟨i,rfl⟩ := ((dropSlot_spec x).2.2 i).resolve_left ni
    obtain ⟨j,rfl⟩ := ((dropSlot_spec y).2.2 j).resolve_left nj
    obtain ⟨k,rfl⟩ := ((dropSlot_spec z).2.2 k).resolve_left nk
    exact n₁ ⟨i,j,k,fg,fh,gh⟩


/-- The two repeated colors of the canonical example. -/
def repeatedRow : Fin 4 → Fin 5 × Fin 5
  | 0 => (0,4) | 1 => (1,2) | 2 => (2,3) | 3 => (3,1)

/-- The singleton short color of the canonical example. -/
def singletonRow : Fin 4 → Fin 5 × Fin 5
  | 0 => (0,4) | 1 => (1,1) | 2 => (2,2) | 3 => (3,3)

/-- A representative on five vertices on each shore, with the identity as its long color. -/
theorem canonical_example :
    Matching repeatedRow ∧ Matching singletonRow ∧ Matching (fun i : Fin 5 => (i,i)) ∧
    ¬ FourRainbow repeatedRow repeatedRow singletonRow (fun i : Fin 5 => (i,i)) := by
  decide

end AharoniBerger.FiveClassify
