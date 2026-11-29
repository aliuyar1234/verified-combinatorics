import AharoniBerger.FourMixed
import AharoniBerger.Global
import AharoniBerger.Reindex

namespace AharoniBerger.FiveParallel

open FourMixed (Apart Matching)
open Solution (safeSlots_parallel safeSlots_two)

abbrev FourRainbow {a b c d L R : Nat}
    (f : Fin a → Fin L × Fin R) (g : Fin b → Fin L × Fin R)
    (h : Fin c → Fin L × Fin R) (q : Fin d → Fin L × Fin R) :=
  ∃ i j k t, Apart (f i) (g j) ∧ Apart (f i) (h k) ∧ Apart (f i) (q t) ∧
    Apart (g j) (h k) ∧ Apart (g j) (q t) ∧ Apart (h k) (q t)

/-- A common edge in the short rows and containment of two short left supports
are the only properties of the mixed obstruction used here. -/
def MixedObstruction : Prop :=
  ∀ (L R : Nat) (f g h : Fin 4 → Fin L × Fin R) (q : Fin 5 → Fin L × Fin R),
    Matching f → Matching g → Matching h → Matching q → ¬ FourRainbow f g h q →
    (∃ i j k, f i = g j ∧ f i = h k) ∧ (∀ i, ∃ j, (f i).1 = (g j).1)

private theorem four_of_five (i : Fin 5) :
    ∃ (s : Fin 4 → Fin 5) (j : Fin 4), Function.Injective s ∧ s j = i := by
  have h : i.val < 4 ∨ i.val=4 := by omega
  rcases h with h|h
  · exact ⟨Fin.castSucc, ⟨i.val,h⟩, fun {_ _} he => Fin.castSucc_inj.mp he, Fin.ext rfl⟩
  · exact ⟨Fin.succ, 3, fun {_ _} he => Fin.succ_inj.mp he, Fin.ext (by change 4 = i.val; omega)⟩

theorem rainbow_4455 (ob : MixedObstruction) {L R : Nat}
    (f : Fin 5 → Fin L × Fin R) (g h : Fin 4 → Fin L × Fin R) (q : Fin 5 → Fin L × Fin R)
    (hf : Matching f) (hg : Matching g) (hh : Matching h) (hq : Matching q) :
    FourRainbow f g h q := by
  classical
  apply Classical.byContradiction
  intro fail
  have contained (i : Fin 5) : ∃ j : Fin 4, (f i).1 = (g j).1 := by
    obtain ⟨s,t,hs,rfl⟩ := four_of_five i
    apply (ob _ _ (f ∘ s) g h q (fun _ _ hn => hf _ _ (fun e => hn (hs e))) hg hh hq ?_).2 t
    rintro ⟨i,j,k,t,h⟩
    exact fail ⟨s i,j,k,t,h⟩
  have hinj : Function.Injective (fun i => (contained i).choose) := by
    intro a b he
    apply Classical.byContradiction
    intro ne
    exact (hf a b ne).1 ((contained a).choose_spec.trans
      ((congrArg (fun j => (g j).1) he).trans (contained b).choose_spec.symm))
  have := Helpers.fin_le_of_injective _ hinj
  omega

private def five {α : Type} (a b c d e : α) : Fin 5 → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

private abbrev GoodOrder (p : Fin 5 → Fin 5) := ∀ a b, p a = p b → a=b

private theorem completePair : ∀ (a e : Fin 5), a ≠ e →
    ∃ b c d, GoodOrder (five a b c d e) := by decide

private theorem completeTriple : ∀ (a b e : Fin 5), a ≠ b → a ≠ e → b ≠ e →
    ∃ c d, GoodOrder (five a b c d e) := by decide

private theorem assemble (F : MatchingFamily 5 6 L R) (p : Fin 5 → Fin 5)
    (hp : GoodOrder p) (x y z u v : Fin 6)
    (h01 : Apart (F.edge (p 0) x) (F.edge (p 1) y))
    (h02 : Apart (F.edge (p 0) x) (F.edge (p 2) z))
    (h03 : Apart (F.edge (p 0) x) (F.edge (p 3) u))
    (h04 : Apart (F.edge (p 0) x) (F.edge (p 4) v))
    (h12 : Apart (F.edge (p 1) y) (F.edge (p 2) z))
    (h13 : Apart (F.edge (p 1) y) (F.edge (p 3) u))
    (h14 : Apart (F.edge (p 1) y) (F.edge (p 4) v))
    (h23 : Apart (F.edge (p 2) z) (F.edge (p 3) u))
    (h24 : Apart (F.edge (p 2) z) (F.edge (p 4) v))
    (h34 : Apart (F.edge (p 3) u) (F.edge (p 4) v)) : F.HasRainbowMatching := by
  classical
  have onto := Left.fin_onto (p := p) (fun {a b} => hp a b)
  let inv c := (onto c).choose
  have hi c : p (inv c) = c := (onto c).choose_spec
  refine ⟨fun c => five x y z u v (inv c), ?_⟩
  intro i j hne
  have h (a b : Fin 5) (hn : a ≠ b) :
      Apart (F.edge (p a) (five x y z u v a)) (F.edge (p b) (five x y z u v b)) := by
    match a, b with
    | 0,0 | 1,1 | 2,2 | 3,3 | 4,4 => exact False.elim (hn rfl)
    | 0,1 => exact h01 | 0,2 => exact h02 | 0,3 => exact h03 | 0,4 => exact h04
    | 1,2 => exact h12 | 1,3 => exact h13 | 1,4 => exact h14
    | 2,3 => exact h23 | 2,4 => exact h24 | 3,4 => exact h34
    | 1,0 => exact ⟨h01.1.symm, h01.2.symm⟩ | 2,0 => exact ⟨h02.1.symm,h02.2.symm⟩
    | 3,0 => exact ⟨h03.1.symm, h03.2.symm⟩ | 4,0 => exact ⟨h04.1.symm,h04.2.symm⟩
    | 2,1 => exact ⟨h12.1.symm, h12.2.symm⟩ | 3,1 => exact ⟨h13.1.symm,h13.2.symm⟩
    | 4,1 => exact ⟨h14.1.symm, h14.2.symm⟩ | 3,2 => exact ⟨h23.1.symm,h23.2.symm⟩
    | 4,2 => exact ⟨h24.1.symm, h24.2.symm⟩ | 4,3 => exact ⟨h34.1.symm,h34.2.symm⟩
  have hne' : inv i ≠ inv j := fun e => hne ((hi i).symm.trans ((congrArg p e).trans (hi j)))
  simpa only [hi] using h (inv i) (inv j) hne'

private theorem selected (F : MatchingFamily 5 6 L R) (c : Fin 5) (s : Fin k → Fin 6)
    (hs : ∀ a b, a ≠ b → s a ≠ s b) : Matching (fun i => F.edge c (s i)) :=
  fun a b h => ⟨F.left_inj _ _ _ (hs a b h), F.right_inj _ _ _ (hs a b h)⟩

private theorem tripleCompletes (ob : MixedObstruction) (F : MatchingFamily 5 6 L R)
    (a b e : Fin 5) (ha : a ≠ b) (hb : a ≠ e) (hc : b ≠ e) (x y v : Fin 6)
    (hxy : F.edge a x = F.edge b y) (hxv : F.edge a x = F.edge e v) : F.HasRainbowMatching := by
  obtain ⟨c,d,hp⟩ := completeTriple a b e ha hb hc
  obtain ⟨s,hs,ds⟩ := safeSlots_parallel F b y (k := 5) (by decide)
  obtain ⟨t,ht,dt⟩ := safeSlots_two F c (F.edge a x) (k := 4) (by decide)
  obtain ⟨u,hu,du⟩ := safeSlots_two F d (F.edge a x) (k := 4) (by decide)
  obtain ⟨w,hw,dw⟩ := safeSlots_parallel F e v (k := 5) (by decide)
  obtain ⟨i,j,k,l,E⟩ := rainbow_4455 ob _ _ _ _ (selected F b s hs) (selected F c t ht)
    (selected F d u hu) (selected F e w hw)
  exact assemble F (five a b c d e) hp x (s i) (t j) (u k) (w l)
    (hxy ▸ ds i) (dt j) (du k) (hxv ▸ dw l) E.1 E.2.1 E.2.2.1 E.2.2.2.1 E.2.2.2.2.1 E.2.2.2.2.2

/-- Fix a parallel edge. A bad residual forces an edge in three other colours.
That edge leaves two rows of size five, which cannot obstruct. -/
theorem nonsimple (ob : MixedObstruction) {L R : Nat} (F : MatchingFamily 5 6 L R)
    (hs : ¬ F.IsSimple) : F.HasRainbowMatching := by
  classical
  unfold MatchingFamily.IsSimple at hs
  simp only [Classical.not_forall, Decidable.not_not] at hs
  obtain ⟨a,e,x,v,ha,he⟩ := hs
  obtain ⟨b,c,d,hp⟩ := completePair a e ha
  obtain ⟨s,hs,ds⟩ := safeSlots_two F b (F.edge a x) (k := 4) (by decide)
  obtain ⟨t,ht,dt⟩ := safeSlots_two F c (F.edge a x) (k := 4) (by decide)
  obtain ⟨u,hu,du⟩ := safeSlots_two F d (F.edge a x) (k := 4) (by decide)
  obtain ⟨w,hw,dw⟩ := safeSlots_parallel F e v (k := 5) (by decide)
  apply Classical.byContradiction
  intro fail
  obtain ⟨i,j,k,hij,hik⟩ := (ob L R _ _ _ _ (selected F b s hs) (selected F c t ht)
    (selected F d u hu) (selected F e w hw) (by
      rintro ⟨i,j,k,l,E⟩
      exact fail (assemble F (five a b c d e) hp x (s i) (t j) (u k) (w l)
        (ds i) (dt j) (du k) (he ▸ dw l)
        E.1 E.2.1 E.2.2.1 E.2.2.2.1 E.2.2.2.2.1 E.2.2.2.2.2))).1
  exact fail (tripleCompletes ob F b c d
    (fun h => (by decide : (1:Fin 5) ≠ 2) (hp 1 2 h))
    (fun h => (by decide : (1:Fin 5) ≠ 3) (hp 1 3 h))
    (fun h => (by decide : (2:Fin 5) ≠ 3) (hp 2 3 h)) _ _ _ hij hik)

end AharoniBerger.FiveParallel
