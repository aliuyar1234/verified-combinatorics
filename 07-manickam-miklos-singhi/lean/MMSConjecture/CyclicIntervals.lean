import MMSConjecture.LinearIntervals
import MMSConjecture.RestrictedSumset

namespace MMSConjecture.DoubleInterval

/-- The two disjoint blocks, expressed as offsets from a cyclic starting point. -/
def pattern (n k i j : Nat) (t : Fin n) : Bool :=
  decide (t.val < i ∨ i+j ≤ t.val ∧ t.val < k+j)

/-- Parameters range independently over 1 through k-1. -/
def patterns (n k : Nat) : List (Fin n → Bool) :=
  (List.range (k-1)).flatMap (fun i => (List.range (k-1)).map (fun j => pattern n k (i+1) (j+1)))

private theorem count_lt (n h : Nat) :
    (List.finRange n).countP (fun t => decide (t.val < h)) = min n h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last,List.countP_append,List.countP_map]
    change (List.finRange n).countP (fun t => decide (t.val < h)) +
      ([Fin.last n].countP (fun t => decide (t.val < h))) = _
    rw [ih]
    by_cases hn : n < h <;> simp [hn,Fin.last] <;> omega

private theorem count_pattern (n k i j : Nat) (hi : i ≤ k) (hj : k+j ≤ n) :
    (List.finRange n).countP (pattern n k i j)=k := by
  have count (l : List (Fin n)) :
      l.countP (pattern n k i j)+l.countP (fun t => decide (t.val < i+j)) =
        l.countP (fun t => decide (t.val < i))+l.countP (fun t => decide (t.val < k+j)) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a.val < i <;> by_cases hb : a.val < i+j <;> by_cases hc : a.val < k+j <;>
        simp [pattern,ha,hb,hc,show (i+j ≤ a.val) ↔ ¬ a.val < i+j by omega] <;> omega
  have := count (List.finRange n)
  rw [count_lt,count_lt,count_lt] at this
  omega

private theorem family_length (n k : Nat) : (patterns n k).length=(k-1)*(k-1) := by
  let r := List.range (k-1)
  have hh (l : List Nat) : (l.flatMap (fun i => r.map (fun j => pattern n k (i+1) (j+1)))).length =
      l.length*(k-1) := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,r,Nat.add_mul]; omega
  simpa [patterns,r] using hh r

/-- For the cyclic double intervals, the global MMS target follows once every
    nonnegative weighting has at least k(k-1)² nonnegative translated edges. -/
theorem mms_of_double_intervals {n k : Nat} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (hl : ∀ w : Fin n → Int, 0 ≤ ((List.finRange n).map w).sum →
      k*(k-1)*(k-1) ≤ ((CyclicSumset.translates (patterns n k)).filter (fun e =>
        decide (0 ≤ ((List.finRange n).map (fun t => if e t then w t else 0)).sum))).length) :
    MMSHolds n k := by
  apply CyclicSumset.mms_of_cyclic_patterns (patterns n k) (by omega) (by omega)
  · rw [family_length]; exact Nat.mul_pos (by omega) (by omega)
  · intro pat hp
    rcases List.mem_flatMap.mp hp with ⟨i,hi,hp⟩
    rcases List.mem_map.mp hp with ⟨j,hj,rfl⟩
    simp only [List.mem_range] at hi hj
    apply count_pattern <;> omega
  · simpa [family_length,← Nat.mul_assoc] using hl


/-- To prove negativity between good cuts arbitrarily far apart, it suffices
    to prove it for gaps between L and 2L+k, provided each relevant window of
    k consecutive cuts contains a good cut. -/
theorem transverse_of_short_intervals (P : Int → Int) (good : Int → Prop)
    {lo hi L k : Int} (hL : 0 < L) (hk : 0 < k)
    (windows : ∀ t, lo ≤ t → t+k ≤ hi → ∃ v, t ≤ v ∧ v < t+k ∧ good v)
    (localGap : ∀ a b, lo ≤ a → b ≤ hi → good a → good b →
      L ≤ b-a → b-a ≤ 2*L+k → P b < P a) :
    ∀ a b, lo ≤ a → b ≤ hi → good a → good b → L ≤ b-a → P b < P a := by
  intro a b ha hb ga gb hlen
  induction hd : (b-a).toNat using Nat.strongRecOn generalizing a b with
  | ind d ih =>
    by_cases hs : b-a ≤ 2*L+k
    · exact localGap a b ha hb ga gb hlen hs
    obtain ⟨v,hv,hv',gv⟩ := windows (a+L) (by omega) (by omega)
    have h₁ := localGap a v ha (by omega) ga gv (by omega) (by omega)
    have h₂ := ih (b-v).toNat (by omega) v b (by omega) hb gv gb (by omega) rfl
    omega

private theorem count_loss (r : List α) (a b c d : α → Bool)
    (h : ∀ t ∈ r, a t → b t ∨ c t ∨ d t) :
    r.countP a ≤ r.countP b+r.countP c+r.countP d := by
  induction r with
  | nil => simp
  | cons t r ih =>
    have ht := h t (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    cases ha : a t <;> cases hb : b t <;> cases hc : c t <;> cases hd : d t <;> simp_all <;> omega

private def SeedGrowth (k scale num den : Nat) := ∀ (A B : Fin k → Bool)
    (keep : Fin k → Fin k → Bool), (∀ x, A x ∨ A (-x)) → (∀ x, B x ∨ B (-x)) →
    scale*((List.finRange k).map (fun a =>
      (List.finRange k).countP (fun b => A a && B b && !keep a b))).sum ≤ k*k →
    num*k ≤ den*(List.finRange k).countP (fun t =>
      (List.finRange k).any (fun a => A a && B (CyclicSumset.rightSummand t a) && keep a (CyclicSumset.rightSummand t a)))

private theorem lift_seed_total {k num den : Nat} (v : Int) (P : Int → Int) (good : Int → Bool)
    (A B : Fin k → Bool) (keep : Fin k → Fin k → Bool)
    (hseed : num*k ≤ den*(List.finRange k).countP (fun t =>
      (List.finRange k).any (fun a => A a && B (CyclicSumset.rightSummand t a) && keep a (CyclicSumset.rightSummand t a))))
    (pairs : ∀ a b, A a → B b → keep a b →
      P (v+13*k+a.val+b.val) < P v)
    (steps : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (β : Nat) (bad : (List.finRange k).countP (fun t => !(good (v+13*k+t.val))) +
      (List.finRange k).countP (fun t => !(good (v+14*k+t.val))) ≤ β) :
    num*k ≤ den*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val) < P v))+β) := by
  let badAt := fun (m : Int) (t : Fin k) => !(good (v+m*k+t.val))
  change (List.finRange k).countP (badAt 13)+(List.finRange k).countP (badAt 14)≤β at bad
  have hcount := count_loss (List.finRange k)
    (fun t => (List.finRange k).any (fun a => A a && B (CyclicSumset.rightSummand t a) &&
      keep a (CyclicSumset.rightSummand t a)))
    (fun t => decide (P (v+16*k+t.val) < P v)) (badAt 13) (badAt 14) (by
      intro t _ h
      obtain ⟨a,_,hab⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at hab
      let b := CyclicSumset.rightSummand t a
      have hh := pairs a b hab.1.1 hab.1.2 hab.2
      have hpos : (a.val:Int)+b.val=t.val ∨ (a.val:Int)+b.val=(k:Int)+t.val := by
        dsimp [b,CyclicSumset.rightSummand]; split <;> dsimp <;> omega
      by_cases h13 : good (v+13*k+t.val)
      · by_cases h14 : good (v+14*k+t.val)
        · left
          simp only [decide_eq_true_eq]
          rcases hpos with hh' | hh'
          · have := (steps _ h13).2
            rw [show v+13*k+a.val+b.val=v+13*k+t.val by omega] at hh
            rw [show v+13*k+t.val+3*k=v+16*k+t.val by omega] at this; omega
          · have := (steps _ h14).1
            rw [show v+13*k+a.val+b.val=v+14*k+t.val by omega] at hh
            rw [show v+14*k+t.val+2*k=v+16*k+t.val by omega] at this; omega
        · exact Or.inr (Or.inr (by simp [badAt,h14]))
      · exact Or.inr (Or.inl (by simp [badAt,h13])))
  apply Nat.le_trans hseed (Nat.mul_le_mul_left den _)
  omega

private theorem lift_seed {k num den : Nat} (v : Int) (P : Int → Int) (good : Int → Bool)
    (A B : Fin k → Bool) (keep : Fin k → Fin k → Bool)
    (hseed : num*k ≤ den*(List.finRange k).countP (fun t =>
      (List.finRange k).any (fun a => A a && B (CyclicSumset.rightSummand t a) && keep a (CyclicSumset.rightSummand t a))))
    (pairs : ∀ a b, A a → B b → keep a b →
      P (v+13*k+a.val+b.val) < P v)
    (steps : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (β : Nat) (bad : ∀ m ∈ [13,14], (List.finRange k).countP (fun t =>
      !(good (v+m*k+t.val))) ≤ β) :
    num*k ≤ den*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val) < P v))+2*β) := by
  apply lift_seed_total v P good A B keep hseed pairs steps (2*β)
  have h₁ := bad 13 (by simp)
  have h₂ := bad 14 (by simp)
  omega

/-- Fold lifted pair sums from the 13k and 14k blocks into the single 16k
    block by a 3k or 2k step. Each of the two intermediate blocks costs at
    most one local bad-vertex budget. -/
theorem lifted_seed_density {k : Nat} (v : Int) (P : Int → Int) (good : Int → Bool)
    (A B : Fin k → Bool) (keep : Fin k → Fin k → Bool)
    (ha : ∀ x, A x ∨ A (-x)) (hb : ∀ x, B x ∨ B (-x))
    (budget : 10000*((List.finRange k).map (fun a =>
      (List.finRange k).countP (fun b => A a && B b && !keep a b))).sum ≤ k*k)
    (pairs : ∀ a b, A a → B b → keep a b →
      P (v+13*k+a.val+b.val) < P v)
    (steps : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (β : Nat) (bad : ∀ m ∈ [13,14], (List.finRange k).countP (fun t =>
      !(good (v+m*k+t.val))) ≤ β) :
    3*k ≤ 5*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val) < P v))+2*β) := by
  exact lift_seed v P good A B keep (CyclicSumset.sign_cover_restricted_sumset A B keep ha hb budget) pairs steps β bad

private theorem count_bad_layers (r : List α) (layers : List Nat) (bad : Nat → α → Bool) (β : Nat)
    (h : ∀ i ∈ layers, r.countP (bad i) ≤ β) :
    r.countP (fun t => layers.any (fun i => bad i t)) ≤ layers.length*β := by
  induction layers with
  | nil => simp
  | cons i is ih =>
    have hh := ih (fun j hj => h j (by simp [hj]))
    have hi := h i (by simp)
    have hu (l : List α) : l.countP (fun t => bad i t || is.any (fun j => bad j t)) ≤
        l.countP (bad i)+l.countP (fun t => is.any (fun j => bad j t)) := by
      induction l with
      | nil => simp
      | cons t l ih => cases he : bad i t <;> cases ht : is.any (fun j => bad j t) <;> simp [he,ht] <;> omega
    have := hu r
    simp only [List.any_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

private theorem along_layers (P : Int → Int) (good : Int → Bool) (x k : Int)
    (step : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (m : Nat) (hm : 2 ≤ m) (hg : ∀ i : Nat, i < m → good (x+i*k)) :
    P (x+m*k) < P x := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hx : good x := by simpa using hg 0 (by omega)
    by_cases h₂ : m=2
    · subst m; exact (step x hx).1
    by_cases h₃ : m=3
    · subst m; exact (step x hx).2
    have hprev := ih (m-2) (by omega) (by omega) (fun i hi => hg i (by omega))
    have hs := (step _ (hg (m-2) (by omega))).1
    rw [show x+((m-2:Nat):Int)*k+2*k=x+(m:Int)*k by
      have he : ((m-2:Nat):Int)=(m:Int)-2 := by omega
      rw [he]; grind only] at hs
    omega

/-- Number of marked positions in a half-open window on the integer lift. -/
def markedIn (marked : Int → Bool) (start : Int) (len : Nat) :=
  (List.range len).countP (fun t : Nat => marked (start+t))

theorem marked_append (f : Int → Bool) (s : Int) (a b : Nat) :
    markedIn f s (a+b)=markedIn f s a+markedIn f (s+a) b := by
  induction b with
  | zero => simp [markedIn]
  | succ b ih =>
    have last (s : Int) (n : Nat) : markedIn f s (n+1)=markedIn f s n+(if f (s+n) then 1 else 0) := by
      simp [markedIn,List.range_succ,List.countP_append,List.countP_cons]
    change markedIn f s ((a+b)+1)=_
    rw [last,ih,last]
    simp [Int.add_assoc,Nat.add_assoc]

theorem count_window (f : Int → Bool) (s : Int) (k : Nat) :
    (List.finRange k).countP (fun t => f (s+t.val))=markedIn f s k := by
  have vals : (List.finRange k).map Fin.val=List.range k := by
    apply List.ext_getElem <;> simp
  dsimp [markedIn]; rw [←vals,List.countP_map]; rfl

private def LayerBudget (k limit : Nat) (good : Int → Bool) (lo hi : Int) :=
  ∀ (z : Int) (m : Nat), m ≤ 50 → lo ≤ z → z+(m:Int)*k ≤ hi+1 →
    (List.finRange k).countP (fun t => (List.range m).any (fun i => !(good (z+(i:Int)*k+t.val)))) ≤ limit

private theorem layers_of_local {k β : Nat} {lo hi : Int} {good : Int → Bool}
    (bad : ∀ z, lo ≤ z → z+(k:Int) ≤ hi+1 →
      (List.finRange k).countP (fun t => !(good (z+t.val))) ≤ β) : LayerBudget k (50*β) good lo hi := by
  intro z m hm hz he
  have hh := count_bad_layers (List.finRange k) (List.range m) (fun i t => !(good (z+(i:Int)*k+t.val))) β (by
    intro i h; have hi := List.mem_range.mp h
    have := Int.mul_le_mul_of_nonneg_right (show (i:Int)+1 ≤ m by omega) (show 0 ≤ (k:Int) by omega)
    have := Int.mul_nonneg (show 0 ≤ (i:Int) by omega) (show 0 ≤ (k:Int) by omega)
    apply bad <;> grind only)
  simpa using Nat.le_trans hh (Nat.mul_le_mul_right β (by simpa using hm))

theorem marked_layer_count {k : Nat} (good : Int → Bool) (z : Int) (m : Nat) : (List.finRange k).countP (fun t => (List.range m).any (fun i => !(good (z+(i:Int)*k+t.val))))
    ≤ markedIn (fun x => !good x) z (m*k) := by
  induction m with
  | zero => simp [markedIn]
  | succ m ih =>
    let f := fun t : Fin k => (List.range m).any (fun i => !(good (z+(i:Int)*k+t.val)))
    let g := fun t : Fin k => !(good (z+(m:Int)*k+t.val))
    have hu := count_loss (List.finRange k) (fun t => (List.range (m+1)).any (fun i => !(good (z+(i:Int)*k+t.val)))) f g (fun _ => false)
      (fun t _ h => by simpa [List.range_succ,f,g] using h)
    simp only [List.countP_false,Function.const_apply,Nat.add_zero] at hu
    have hg := count_window (fun x => !good x) (z+(m:Int)*k) k
    rw [Nat.succ_mul,marked_append]
    change (List.finRange k).countP f ≤ _ at ih
    change (List.finRange k).countP g = _ at hg
    simp only [Int.natCast_mul]
    omega

private theorem layers_of_total {k β : Nat} {lo hi : Int} {good : Int → Bool}
    (bad : ∀ z len, lo ≤ z → z+(len:Nat) ≤ hi+1 → markedIn (fun x => !good x) z len ≤ β) :
    LayerBudget k β good lo hi := by
  intro z m _ hz he
  exact Nat.le_trans (marked_layer_count good z m) (bad z (m*k) hz (by simpa using he))

private theorem meet_counts_middle {k limit : Nat} {a b : Int} (P : Int → Int) (good : Int → Bool)
    (hk : 0 < k) (hgap : 40*(k:Int) ≤ b-a ∧ b-a ≤ 81*(k:Int))
    (layers_ok : LayerBudget k limit good (a+16*k) (b-16*k))
    (step : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (enough : k+limit < (List.finRange k).countP (fun t => decide (P (a+16*k+t.val)<P a))+
      (List.finRange k).countP (fun t => decide (P b<P (b-17*k+1+t.val)))) : P b<P a := by
  let gap := (b-a-33*k+1).toNat
  let m := gap/k
  let off : Fin k := ⟨gap%k,Nat.mod_lt _ hk⟩
  have hgap' : (gap:Int)=b-a-33*k+1 := by dsimp [gap]; omega
  have hdiv : (gap:Int)=(m:Int)*k+off.val := by
    have := Nat.mod_add_div gap k
    dsimp [m,off]; exact_mod_cast (by simpa [Nat.mul_comm,Nat.add_comm] using this.symm : gap=gap/k*k+gap%k)
  have hm : 2 ≤ m ∧ m ≤ 49 := by
    constructor
    · apply Classical.byContradiction
      intro hn
      have := Int.mul_le_mul_of_nonneg_right (show (m:Int) ≤ 1 by omega) (show 0 ≤ (k:Int) by omega)
      have := off.isLt; grind only
    · apply Classical.byContradiction
      intro hn
      have := Int.mul_le_mul_of_nonneg_right (show 50 ≤ (m:Int) by omega) (show 0 ≤ (k:Int) by omega)
      grind only
  let r := List.finRange k
  let F := fun t : Fin k => decide (P (a+16*k+t.val) < P a)
  let B := fun t : Fin k => decide (P b < P (b-17*k+1+(CyclicSumset.rightSummand t off).val))
  let base := a+16*k
  let badLayer := fun (i : Nat) (t : Fin k) => !(good (base+(i:Int)*k+t.val))
  let layers := List.range (m+1)
  let lost := fun t => layers.any (fun i => badLayer i t)
  have hlost : r.countP lost ≤ limit := by
    apply layers_ok base (m+1) (by omega) (by dsimp [base]; omega)
    dsimp [base]; push_cast; grind only
  have he := CyclicSumset.translate_count (fun t : Fin k => decide (P b < P (b-17*k+1+t.val))) off
  change r.countP B = _ at he
  change k+limit<r.countP F+_ at enough
  have hnum : k+r.countP lost < r.countP F+r.countP B := by rw [he]; omega
  have hmeet : ∃ t, F t ∧ B t ∧ lost t=false := by
    apply Classical.byContradiction
    intro hn
    have cnt (l : List (Fin k)) : l.countP F+l.countP B ≤ l.length+l.countP lost := by
      induction l with
      | nil => simp
      | cons t l ih =>
        have h : F t → B t → lost t = true := fun f b => by
          cases hl : lost t
          · exact False.elim (hn ⟨t,f,b,hl⟩)
          · rfl
        cases h₁ : F t <;> cases h₂ : B t <;> cases h₃ : lost t <;> simp_all <;> omega
    have hh := cnt r
    rw [show r.length=k from List.length_finRange] at hh
    omega
  obtain ⟨t,ht,hb,hs⟩ := hmeet
  have hg (i : Nat) (hi : i ≤ m) : good (base+t.val+(i:Int)*k) := by
    have hh : badLayer i t=false := by
      have hn := (List.any_eq_false.mp hs) i (by simp [layers]; omega)
      simpa using hn
    simpa [badLayer,Int.add_right_comm] using hh
  have ht' : P (base+t.val) < P a := of_decide_eq_true ht
  have hb' : P b < P (b-17*k+1+(CyclicSumset.rightSummand t off).val) := of_decide_eq_true hb
  by_cases ho : off.val ≤ t.val
  · have he : b-17*k+1+(CyclicSumset.rightSummand t off).val=base+t.val+(m:Int)*k := by
      simp [CyclicSumset.rightSummand,ho,base]; omega
    have hh := along_layers P good (base+t.val) k step m hm.1 (fun i hi => hg i (by omega))
    rw [he] at hb'; omega
  · have he : b-17*k+1+(CyclicSumset.rightSummand t off).val=base+t.val+((m+1:Nat):Int)*k := by
      simp [CyclicSumset.rightSummand,ho,base,Int.add_mul]; omega
    have hh := along_layers P good (base+t.val) k step (m+1) (by omega) (fun i hi => hg i (by omega))
    rw [he] at hb'; omega

private theorem meet_counts {k limit : Nat} {a b : Int} (P : Int → Int) (good : Int → Bool)
    (hk : 0 < k) (hgap : 40*(k:Int) ≤ b-a ∧ b-a ≤ 81*(k:Int))
    (layers_ok : LayerBudget k limit good a (b-1))
    (step : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (enough : k+limit < (List.finRange k).countP (fun t => decide (P (a+16*k+t.val)<P a))+
      (List.finRange k).countP (fun t => decide (P b<P (b-17*k+1+t.val)))) : P b<P a := by
  apply meet_counts_middle P good hk hgap _ step enough
  intro z m hm hz he
  exact layers_ok z m hm (by omega) (by omega)

private theorem meet_seeds {k β num den limit : Nat} {a b : Int} (P : Int → Int) (good : Int → Bool)
    (hk : 0 < k) (hgap : 40*(k:Int) ≤ b-a ∧ b-a ≤ 81*(k:Int))
    (join : ∀ x y, num*k ≤ den*(x+2*β) → num*k ≤ den*(y+2*β) → k+limit < x+y)
    (layers_ok : LayerBudget k limit good a (b-1))
    (step : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (forward : num*k ≤ den*((List.finRange k).countP (fun t =>
      decide (P (a+16*k+t.val) < P a))+2*β))
    (reverse : num*k ≤ den*((List.finRange k).countP (fun t =>
      decide (P b < P (b-17*k+1+t.val)))+2*β)) : P b < P a := by
  exact meet_counts P good hk hgap layers_ok step (join _ _ forward reverse)

/-- Two dense seed windows force a negative interval. The forward window
    moves through at most fifty blocks before meeting the reverse window. -/
theorem transverse_from_seeds {k β : Nat} {a b : Int} (P : Int → Int) (good : Int → Bool)
    (hk : 0 < k) (hgap : 40*(k:Int) ≤ b-a ∧ b-a ≤ 81*(k:Int))
    (hβ : 300*β < k)
    (bad : ∀ z, a ≤ z → z+(k:Int) ≤ b →
      (List.finRange k).countP (fun t => !(good (z+t.val))) ≤ β)
    (step : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (forward : 3*k ≤ 5*((List.finRange k).countP (fun t =>
      decide (P (a+16*k+t.val) < P a))+2*β))
    (reverse : 3*k ≤ 5*((List.finRange k).countP (fun t =>
      decide (P b < P (b-17*k+1+t.val)))+2*β)) : P b < P a := by
  exact meet_seeds (num:=3) (den:=5) P good hk hgap (by intro; intros; omega) (layers_of_local (hi:=b-1) (fun z hz he => bad z hz (by omega))) step forward reverse

private def gapNegative {k : Nat} (P : Int → Int) (v : Int) (j i : Fin k) :=
  decide (P (v+i.val+j.val) < P (v+i.val))

/-- Select one residue from each signed pair using the majority sign of the
    length-j gaps in a window of k starting positions. -/
def direction {k : Nat} (P : Int → Int) (v : Int) (j : Fin k) : Fin k :=
  if k ≤ 2*(List.finRange k).countP (gapNegative P v j) then j else -j

/-- Invalid parameters and positive or zero slots each cost a failed pair. -/
def failedPair {k : Nat} (P : Int → Int) (v : Int) (j i : Fin k) : Bool :=
  decide (i.val < 2 ∨ j.val=0 ∨ i.val+j.val=k) ||
    (slots v k i.val j.val).any (fun e => decide (0 ≤ e.weight P k))

private theorem complement_count (r : List α) (f : α → Bool) :
    r.countP f+r.countP (fun a => !(f a))=r.length := by
  induction r with
  | nil => simp
  | cons a r ih => cases e : f a <;> simp [e] <;> omega

private theorem subset_count (r : List α) (f g : α → Bool)
    (h : ∀ a, f a → g a) : r.countP f ≤ r.countP g := by
  induction r with
  | nil => simp
  | cons a r ih => have := h a; cases hf : f a <;> cases hg : g a <;> simp_all <;> omega

private theorem local_step {k : Nat} (P : Int → Int) (v : Int) (j i : Fin k)
    (h : failedPair P v j i=false) :
    (gapNegative P v j i → P (v+4*k+j.val) < P v) ∧
    (!gapNegative P v j i → P (v+4*k+(-j).val) < P v) := by
  simp only [failedPair,Bool.or_eq_false_iff,decide_eq_false_iff_not,List.any_eq_false] at h
  have hneg : ∀ e ∈ slots v k i.val j.val, e.weight P k < 0 := by
    intro e he; have := h.2 e he; simp at this; omega
  have hh := negative_intervals hneg
  have hdir : (-j).val = k-j.val := by
    change (k-j.val)%k=_
    apply Nat.mod_eq_of_lt; omega
  constructor
  · intro hs; exact hh.2.2.2.1 (of_decide_eq_true hs)
  · intro hs
    have hg : P (v+i.val) ≤ P (v+i.val+j.val) := by simp [gapNegative] at hs; omega
    have := hh.2.2.2.2 hg
    rw [hdir,show ((k-j.val:Nat):Int)=(k:Int)-j.val by omega]
    rwa [show v+4*k+((k:Int)-j.val)=v+5*k-j.val by omega]

private theorem missed_column {k : Nat} (P : Int → Int) (v : Int) (j : Fin k)
    (h : P v ≤ P (v+4*k+(direction P v j).val)) :
    k ≤ 2*(List.finRange k).countP (failedPair P v j) := by
  unfold direction at h
  split at h
  · rename_i hm
    have := subset_count (List.finRange k) (gapNegative P v j) (failedPair P v j) (by
      intro i hg
      cases he : failedPair P v j i with
      | false => have := (local_step P v j i he).1 hg; omega
      | true => rfl)
    omega
  · rename_i hm
    have hh := complement_count (List.finRange k) (gapNegative P v j)
    rw [List.length_finRange] at hh
    have := subset_count (List.finRange k) (fun i => !gapNegative P v j i) (failedPair P v j) (by
      intro i hg
      cases he : failedPair P v j i with
      | false => have := (local_step P v j i he).2 hg; omega
      | true => rfl)
    omega

/-- A failed majority direction costs at least half a column of failed pairs,
    including all boundary cases. The sum counts the actual replacement slots. -/
theorem first_step_failures {k : Nat} (P : Int → Int) (v : Int) :
    k*(List.finRange k).countP (fun j => decide (P v ≤ P (v+4*k+(direction P v j).val))) ≤
      2*((List.finRange k).map (fun j => (List.finRange k).countP (failedPair P v j))).sum := by
  have bound (r : List (Fin k)) :
      k*r.countP (fun j => decide (P v ≤ P (v+4*k+(direction P v j).val))) ≤
        2*(r.map (fun j => (List.finRange k).countP (failedPair P v j))).sum := by
    induction r with
    | nil => simp
    | cons j r ih =>
      by_cases hm : P v ≤ P (v+4*k+(direction P v j).val)
      · have := missed_column P v j hm
        simp [hm,Nat.mul_add]; omega
      · simp [hm,Nat.mul_add]; omega
  exact bound _

private theorem union_count (r : List α) (g h f : α → Bool)
    (sub : ∀ x, f x → g x ∨ h x) : r.countP f ≤ r.countP g+r.countP h := by
  induction r with
  | nil => simp
  | cons x r ih =>
    have := sub x
    cases hg : g x <;> cases hh : h x <;> cases hf : f x <;> simp_all <;> omega

private theorem direction_neg_neg {k : Nat} (a : Fin k) : -(-a)=a := by
  apply Fin.ext
  change (k-(k-a.val)%k)%k=a.val
  by_cases h : a.val=0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (show k-a.val < k by omega),show k-(k-a.val)=a.val by omega,Nat.mod_eq_of_lt a.isLt]

private def selected {k} (d : Fin k → Fin k) (x : Fin k) := decide (d x=x ∨ d (-x)=x)

private theorem selected_cover {k} (P : Int → Int) (v : Int) (x : Fin k) :
    selected (direction P v) x ∨ selected (direction P v) (-x) := by
  dsimp only [selected]
  by_cases h : k ≤ 2*(List.finRange k).countP (gapNegative P v x)
  · left; simp [direction,h]
  · right; simp [direction_neg_neg,direction,h]

private theorem selected_loss {k} (d : Fin k → Fin k) (fail : Fin k → Bool) :
    (List.finRange k).countP (fun t => selected d t && fail t) ≤
      (List.finRange k).countP (fun j => fail (d j)) := by
  let f := fun j => decide (d j=j) && fail (d j)
  let g := fun j => decide (d j≠j) && fail (d j)
  have h := union_count (List.finRange k) f (fun j => g (-j)) (fun t => selected d t && fail t) (by
    intro t ht
    simp [selected] at ht
    by_cases he : d t=t
    · left; simp [f,he,ht.2]
    · have hneg := ht.1.resolve_left he
      have hn : d (-t) ≠ -t := by intro h; have eq : -t=t := h.symm.trans hneg; rw [eq] at hneg; contradiction
      right; dsimp only [g]; rw [decide_eq_true hn,hneg,ht.2]; rfl)
  rw [CyclicSumset.negate_count g] at h
  have eq (l : List (Fin k)) : l.countP f+l.countP g=l.countP (fun t => fail (d t)) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.countP_cons]
      by_cases he : d a=a
      · have h₁ : f a=fail (d a) := by simp [f,he]
        have h₂ : g a=false := by simp [g,he]
        rw [h₁,h₂]; cases fail (d a) <;> simp <;> omega
      · have h₁ : f a=false := by simp [f,he]
        have h₂ : g a=fail (d a) := by simp [g,he]
        rw [h₁,h₂]; cases fail (d a) <;> simp <;> omega
  have := eq (List.finRange k); omega

private def missedBoth {k : Nat} (P : Int → Int) (l r : Int) (x : Fin k) :=
  decide (P l ≤ P (l+4*k+x.val) ∧ P r ≤ P (r+4*k+x.val))

-- The k starting positions around the common center distribute into two
-- neighboring windows. Within each window the change of residue is injective.
private theorem aligned_column {k : Nat} (P : Int → Int) (v : Int) (s j : Fin k)
    (h : missedBoth P (v-k+s.val) (v+s.val) (direction P v j)) :
    k ≤ 2*((List.finRange k).countP (failedPair P (v-k+s.val) j)+
      (List.finRange k).countP (failedPair P (v+s.val) j)) := by
  let l := v-k+s.val
  let r := v+s.val
  let f := fun i : Fin k => gapNegative P v j i
  let m := k ≤ 2*(List.finRange k).countP f
  let major := fun i => if k ≤ 2*(List.finRange k).countP f then f i else !f i
  have hm : k ≤ 2*(List.finRange k).countP major := by
    have hh := complement_count (List.finRange k) f
    rw [List.length_finRange] at hh
    by_cases hm : m <;> dsimp [m] at hm <;> simp [major,hm] <;> omega
  have localFail (u : Int) (i t : Fin k) (he : u+t.val=v+i.val)
      (hmiss : P u ≤ P (u+4*k+(direction P v j).val)) (hmajor : major i) : failedPair P u j t := by
    cases hft : failedPair P u j t
    · have hh := local_step P u j t hft
      have heq : gapNegative P u j t=f i := by simp [gapNegative,f,he]
      by_cases hdir : m
      · have hneg : f i := by simpa [major,m,hdir] using hmajor
        have h₁ := hh.1 (heq ▸ hneg)
        dsimp [m,f] at hdir
        simp [direction,hdir] at hmiss; omega
      · have hneg : !(f i) := by simpa [major,m,hdir] using hmajor
        have h₁ := hh.2 (heq ▸ hneg)
        dsimp [m,f] at hdir
        simp [direction,hdir] at hmiss; omega
    · rfl
  have hf := union_count (List.finRange k)
    (fun i => failedPair P l j (CyclicSumset.rightSummand i s))
    (fun i => failedPair P r j (CyclicSumset.rightSummand i s)) major (by
      intro i hi
      have hh := of_decide_eq_true h
      by_cases h' : s.val ≤ i.val
      · right; apply localFail r i _ _ hh.2 hi
        simp [r,CyclicSumset.rightSummand,h']; omega
      · left; apply localFail l i _ _ hh.1 hi
        simp [l,CyclicSumset.rightSummand,h']; omega)
  rw [CyclicSumset.translate_count,CyclicSumset.translate_count] at hf
  dsimp only [l,r] at hf; omega

def pairFailureCount {k : Nat} (P : Int → Int) (v : Int) :=
  ((List.finRange k).map (fun j => (List.finRange k).countP (failedPair P v j))).sum

/-- Missing the same majority direction from both aligned starts costs at
    least half a column in their combined pair budget. -/
theorem aligned_step_failures {k : Nat} (P : Int → Int) (v : Int) (s : Fin k) :
    k*(List.finRange k).countP (fun j => missedBoth P (v-k+s.val) (v+s.val) (direction P v j)) ≤
      2*(pairFailureCount (k:=k) P (v-k+s.val)+pairFailureCount (k:=k) P (v+s.val)) := by
  let l := v-k+s.val
  let r := v+s.val
  have bound (js : List (Fin k)) :
      k*js.countP (fun j => missedBoth P l r (direction P v j)) ≤
        2*((js.map (fun j => (List.finRange k).countP (failedPair P l j))).sum+
          (js.map (fun j => (List.finRange k).countP (failedPair P r j))).sum) := by
    induction js with
    | nil => simp
    | cons j js ih =>
      cases h : missedBoth P l r (direction P v j)
      · simp [h,Nat.mul_add]; omega
      · have := aligned_column P v s j h
        change k ≤ 2*((List.finRange k).countP (failedPair P l j)+(List.finRange k).countP (failedPair P r j)) at this
        simp [h,Nat.mul_add]; omega
  exact bound _

private theorem map_bound (l : List α) (f : α → Nat) (bad : α → Bool) (u h : Nat)
    (hf : ∀ a, f a ≤ u) (hh : ∀ a, bad a=false → f a ≤ h) :
    (l.map f).sum ≤ l.countP bad*u+l.length*h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases he : bad a
    · have := hh a he; simp [he,Nat.add_mul]; omega
    · have := hf a; simp [he,Nat.add_mul]; omega

private def RowGrowth (k blockedCap rowCap num den : Nat) := ∀ (A B blocked : Fin k → Bool)
    (keep : Fin k → Fin k → Bool), (∀ x, A x ∨ A (-x)) → (∀ x, B x ∨ B (-x)) →
    (List.finRange k).countP blocked ≤ blockedCap →
    (∀ a, blocked a=false → (List.finRange k).countP (fun b => A a && B b && !keep a b) ≤ rowCap) →
    num*k ≤ den*(List.finRange k).countP (fun t =>
      (List.finRange k).any (fun a => A a && B (CyclicSumset.rightSummand t a) && keep a (CyclicSumset.rightSummand t a)))

private theorem rows_of_budget {k δ β scale num den : Nat} (growth : SeedGrowth k scale num den)
    (budget : scale*(12*δ+5*β) ≤ k) : RowGrowth k (2*δ+3*β) (4*δ+2*β) num den := by
  intro A B blocked keep ha hb hblocked row
  apply growth A B keep ha hb
  let R := List.finRange k
  have h := map_bound R (fun a => R.countP (fun b => A a && B b && !keep a b)) blocked k (4*δ+2*β)
    (fun _ => by simpa [R] using List.countP_le_length (l:=R) (p:=_)) row
  change R.countP blocked ≤ _ at hblocked
  rw [show R.length=k from List.length_finRange] at h
  have h₁ := Nat.mul_le_mul_right k hblocked
  have h₂ := Nat.mul_le_mul_right k budget
  have h₃ : (R.map (fun a => R.countP (fun b => A a && B b && !keep a b))).sum ≤ k*(12*δ+5*β) := by grind only
  have := Nat.mul_le_mul_left scale h₃
  change scale*(R.map _).sum ≤ k*k
  grind only

private theorem paired_seed_separate {k δ η preLoss rowLoss liftLoss wide num den : Nat} (growth : RowGrowth k (2*δ+preLoss+wide) (4*η+rowLoss) num den) (hk : 0 < k) (P : Int → Int) (v : Int) (paired : Fin k → Bool) (stepOK : Int → Bool)
    (hv : pairFailureCount (k:=k) P v ≤ k*δ)
    (hpairs : ∀ a : Fin k, paired a → pairFailureCount (k:=k) P (v+6*k+a.val) + pairFailureCount (k:=k) P (v+7*k+a.val) ≤ 2*(k*η))
    (step : ∀ z, stepOK z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (pairCount : (List.finRange k).countP (fun a => !paired a) ≤ wide)
    (preBad : (List.finRange k).countP (fun t => !(stepOK (v+4*k+t.val))) ≤ preLoss)
    (rowBad : ∀ a : Fin k, (List.finRange k).countP (fun t => !(stepOK (v+10*k+a.val+t.val)))+
      (List.finRange k).countP (fun t => !(stepOK (v+11*k+a.val+t.val))) ≤ rowLoss)
    (liftBad : (List.finRange k).countP (fun t => !(stepOK (v+13*k+t.val)))+
      (List.finRange k).countP (fun t => !(stepOK (v+14*k+t.val))) ≤ liftLoss) :
    num*k ≤ den*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val)<P v))+liftLoss) := by
  let R := List.finRange k
  let A : Fin k → Bool := selected (direction P v)
  let center := v+7*k
  let B : Fin k → Bool := selected (direction P center)
  let keep := fun a b : Fin k => decide (P (v+13*k+a.val+b.val) < P v)
  let left := fun a : Fin k => v+6*k+a.val
  let right := fun a : Fin k => v+7*k+a.val
  let pre := fun a : Fin k => v+4*k+a.val
  let fail := fun a : Fin k => decide (P v ≤ P (pre a))
  let blocked := fun a => A a && (fail a || !stepOK (pre a) || !paired a)
  have hf : R.countP (fun a => A a && fail a) ≤ 2*δ := by
    have hh := first_step_failures (k:=k) P v
    change k*R.countP (fun j => fail (direction P v j)) ≤ 2*pairFailureCount (k:=k) P v at hh
    have hw := hv
    have hmul := Nat.mul_le_mul_left 2 hw
    have h₁ : R.countP (fun j => fail (direction P v j)) ≤ 2*δ := by
      apply Nat.le_of_mul_le_mul_left _ hk
      grind only
    have := selected_loss (direction P v) fail
    change R.countP (fun j => A j && fail j) ≤ R.countP (fun j => fail (direction P v j)) at this
    omega
  have hblocked : R.countP blocked ≤ 2*δ+preLoss+wide := by
    have hb₁ := preBad
    let fg := fun a => !(stepOK (pre a)) || !(paired a)
    have hfg : R.countP fg ≤ preLoss+wide := by
      have hh := union_count R (fun a => !stepOK (pre a)) (fun a => !paired a) fg (by intro t h; simpa [fg] using h)
      dsimp only [R,pre] at hh ⊢; omega
    have hh := union_count R (fun a => A a && fail a) fg blocked (by
      intro a h; simp [blocked,fg] at h ⊢; grind only)
    omega
  have row (a : Fin k) (hu : blocked a=false) :
      R.countP (fun b => A a && B b && !keep a b) ≤ 4*η+rowLoss := by
    by_cases ha : A a
    case neg => simp [ha]
    have hpre : P (pre a) < P v := by
      apply Classical.byContradiction
      intro hn
      have hh : P v ≤ P (pre a) := by omega
      have h : fail a := by simp [fail,hh]
      simp [blocked,ha,h] at hu
    have hs : stepOK (pre a) ∧ paired a := by simpa [blocked,ha,fail,hpre,and_assoc] using hu
    have hleft : P (left a) < P v := by
      have := (step _ hs.1).1
      rw [show pre a+2*k=left a by dsimp [pre,left]; omega] at this; omega
    have hright : P (right a) < P v := by
      have := (step _ hs.1).2
      rw [show pre a+3*k=right a by dsimp [pre,right]; omega] at this; omega
    let both : Fin k → Bool := missedBoth P (left a) (right a)
    have hb : R.countP (fun t => B t && both t) ≤ 4*η := by
      have h₁ := aligned_step_failures P center a
      rw [show center-k+a.val=left a by dsimp [center,left]; omega] at h₁
      change k*R.countP (fun j => both (direction P center j)) ≤
          2*(pairFailureCount (k:=k) P (left a)+pairFailureCount (k:=k) P (right a)) at h₁
      have h₂ := hpairs a hs.2
      change pairFailureCount (k:=k) P (left a)+pairFailureCount (k:=k) P (right a) ≤ 2*(k*η) at h₂
      have hh : R.countP (fun j => both (direction P center j)) ≤ 4*η := by
        apply Nat.le_of_mul_le_mul_left _ hk
        grind only
      have := selected_loss (direction P center) both
      change R.countP (fun t => B t && both t) ≤ R.countP (fun j => both (direction P center j)) at this
      omega
    have available := rowBad a
    rw [show v+10*k+a.val=left a+4*k by dsimp [left]; omega,
        show v+11*k+a.val=right a+4*k by dsimp [right]; omega] at available
    have hh := count_loss R (fun b => A a && B b && !keep a b) (fun t => B t && both t)
        (fun t => !stepOK (left a+4*k+t.val)) (fun t => !stepOK (right a+4*k+t.val)) (by
      intro t _ ht
      simp [keep] at ht
      by_cases gl : stepOK (left a+4*k+t.val)
      case neg => exact Or.inr (Or.inl (by simp [gl]))
      by_cases gr : stepOK (right a+4*k+t.val)
      case neg => exact Or.inr (Or.inr (by simp [gr]))
      left
      have hl := (step _ gl).2
      have hr := (step _ gr).1
      rw [show left a+4*k+t.val+3*k=v+13*k+a.val+t.val by dsimp [left]; omega] at hl
      rw [show right a+4*k+t.val+2*k=v+13*k+a.val+t.val by dsimp [right]; omega] at hr
      simp [both,missedBoth,ht] <;> omega)
    dsimp only [R] at hh hb ⊢; omega
  exact lift_seed_total v P stepOK A B keep
    (growth A B blocked keep (selected_cover P v) (selected_cover P center) hblocked row)
    (fun _ _ _ _ h => of_decide_eq_true h) step liftLoss liftBad

private theorem paired_seed {k δ η β wide num den : Nat} (growth : RowGrowth k (2*δ+β+wide) (4*η+2*β) num den) (hk : 0 < k) (P : Int → Int) (v : Int) (paired : Fin k → Bool) (stepOK : Int → Bool)
    (hv : pairFailureCount (k:=k) P v ≤ k*δ)
    (hpairs : ∀ a : Fin k, paired a → pairFailureCount (k:=k) P (v+6*k+a.val) + pairFailureCount (k:=k) P (v+7*k+a.val) ≤ 2*(k*η))
    (step : ∀ z, stepOK z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (pairCount : (List.finRange k).countP (fun a => !paired a) ≤ wide)
    (bad : ∀ z, v ≤ z → z ≤ v+15*k →
      (List.finRange k).countP (fun t => !(stepOK (z+t.val))) ≤ β) :
    num*k ≤ den*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val) < P v))+2*β) := by
  apply paired_seed_separate (preLoss:=β) (rowLoss:=2*β) (liftLoss:=2*β)
    growth hk P v paired stepOK hv hpairs step pairCount
  · exact bad _ (by omega) (by omega)
  · intro a
    have h₁ := bad (v+10*k+a.val) (by omega) (by omega)
    have h₂ := bad (v+11*k+a.val) (by omega) (by omega)
    omega
  · have h₁ := bad (v+13*k) (by omega) (by omega)
    have h₂ := bad (v+14*k) (by omega) (by omega)
    omega

private theorem slot_seed {k δ β wide num den : Nat} (growth : RowGrowth k (2*δ+β+wide) (4*δ+2*β) num den) (hk : 0 < k) (P : Int → Int) (v : Int) (good stepOK : Int → Bool)
    (gv : good v)
    (hfault : ∀ u, good u → pairFailureCount (k:=k) P u ≤ k*δ)
    (step : ∀ z, stepOK z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (bothBlocks : markedIn (fun x => !good x) (v+6*k) k + markedIn (fun x => !good x) (v+7*k) k ≤ wide)
    (bad : ∀ z, v ≤ z → z ≤ v+15*k →
      (List.finRange k).countP (fun t => !(stepOK (z+t.val))) ≤ β) :
    num*k ≤ den*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val) < P v))+2*β) := by
  let paired := fun a : Fin k => good (v+6*k+a.val) && good (v+7*k+a.val)
  apply paired_seed (η:=δ) growth hk P v paired stepOK (hfault v gv) _ step _ bad
  · intro a ha
    have h : good (v+6*k+a.val) ∧ good (v+7*k+a.val) := by simpa [paired] using ha
    have := hfault _ h.1; have := hfault _ h.2; omega
  · rw [←count_window,←count_window] at bothBlocks
    exact Nat.le_trans (union_count _ _ _ _ (by intro t h; simpa [paired] using h)) bothBlocks

/-- At a good cut, the replacement slots produce a dense forward seed using
    only local failure counts and bad-cut budgets on windows within 16k. -/
theorem seed_from_slots {k δ β : Nat} (hk : 0 < k) (P : Int → Int) (v : Int) (good : Int → Bool)
    (gv : good v) (hbudget : 10000*(12*δ+5*β) ≤ k)
    (hfault : ∀ u, good u → pairFailureCount (k:=k) P u ≤ k*δ)
    (step : ∀ z, good z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (bad : ∀ z, v ≤ z → z ≤ v+15*k →
      (List.finRange k).countP (fun t => !(good (z+t.val))) ≤ β) :
    3*k ≤ 5*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val) < P v))+2*β) := by
  have grow : RowGrowth k (2*δ+β+2*β) (4*δ+2*β) 3 5 := by
    rw [show 2*δ+β+2*β=2*δ+3*β by omega]
    exact rows_of_budget CyclicSumset.sign_cover_restricted_sumset hbudget
  apply slot_seed grow hk P v good good gv hfault step _ bad
  have h₁ := bad (v+6*k) (by omega) (by omega)
  have h₂ := bad (v+7*k) (by omega) (by omega)
  rw [count_window (fun x => !good x)] at h₁ h₂
  omega

theorem steps_of_budget {k δ : Nat} (hk : 0 < k) (hδ : δ < k) (P : Int → Int) (u : Int)
    (h : pairFailureCount (k:=k) P u ≤ k*δ) :
    P (u+2*k)<P u ∧ P (u+3*k)<P u := by
  have hex : ∃ j i : Fin k, failedPair P u j i=false := by
    apply Classical.byContradiction
    intro hn
    have hall (j i : Fin k) : failedPair P u j i := by
      cases he : failedPair P u j i
      · exact False.elim (hn ⟨j,i,he⟩)
      · rfl
    have hm : (List.finRange k).map (fun j => (List.finRange k).countP (failedPair P u j)) =
        (List.finRange k).map (fun _ => k) := by
      apply List.map_congr_left
      intro j _
      exact (List.countP_eq_length.mpr (fun i _ => hall j i)).trans List.length_finRange
    simp only [pairFailureCount,hm,List.map_const',List.length_finRange,List.sum_replicate_nat] at h
    have := Nat.mul_lt_mul_of_pos_left hδ hk; omega
  obtain ⟨j,i,hi⟩ := hex
  simp only [failedPair,Bool.or_eq_false_iff,List.any_eq_false] at hi
  have hh := negative_intervals (P:=P) (v:=u) (k:=(k:Int)) (i:=i.val) (j:=j.val) (by
    intro e he; have := hi.2 e he; simp at this; omega)
  exact ⟨hh.1,hh.2.1⟩

private theorem rev_count {k : Nat} (f : Fin k → Bool) :
    (List.finRange k).countP (fun t => f t.rev) = (List.finRange k).countP f := by
  have hh := List.countP_reverse (l:=List.finRange k) (p:=f)
  rw [List.finRange_reverse,List.countP_map] at hh; exact hh

private theorem reflected_block {k : Nat} (good : Int → Bool) (z : Int) :
    (List.finRange k).countP (fun t => !(good (-(z+t.val)))) =
      (List.finRange k).countP (fun t => !(good (-z-k+1+t.val))) := by
  rw [←rev_count (fun t : Fin k => !(good (-z-k+1+t.val)))]
  apply List.countP_congr; intro t _
  have ht : ((t.rev.val:Nat):Int)=(k:Int)-1-t.val := by rw [Fin.val_rev]; omega
  rw [ht,show -z-k+1+((k:Int)-1-t.val)= -(z+t.val) by omega]

private theorem mixed_transverse {k δ β wide num den limit : Nat} (growth : RowGrowth k (2*δ+β+wide) (4*δ+2*β) num den) {lo hi : Int} (P : Int → Int) (good stepOK : Int → Bool)
    (goodWindow : ∀ z, lo ≤ z → z+(k:Int) ≤ hi+1 → (List.finRange k).countP (fun t => !(good (z+t.val))) < k)
    (bothBlocks : ∀ z, lo ≤ z → z+2*(k:Int) ≤ hi+1 → markedIn (fun t => !good t) z k + markedIn (fun t => !good t) (z+k) k ≤ wide)
    (join : ∀ x y, num*k ≤ den*(x+2*β) → num*k ≤ den*(y+2*β) → k+limit < x+y)
    (layer : LayerBudget k limit stepOK lo hi) (hk : 0 < k)
    (hf : ∀ z, good z → pairFailureCount (k:=k) P z ≤ k*δ)
    (hr : ∀ z, good (-z) → pairFailureCount (k:=k) (fun t => -P (-t)) z ≤ k*δ)
    (fstep : ∀ z, stepOK z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (rstep : ∀ z, stepOK (-z) → -P (-(z+2*k)) < -P (-z) ∧ -P (-(z+3*k)) < -P (-z))
    (bad : ∀ z, lo ≤ z → z+(k:Int) ≤ hi+1 →
      (List.finRange k).countP (fun t => !(stepOK (z+t.val))) ≤ β) :
    ∀ a b, lo ≤ a → b ≤ hi → good a → good b → 40*(k:Int) ≤ b-a → P b < P a := by
  let Pr := fun t : Int => -P (-t)
  let gr := fun t : Int => good (-t)
  apply transverse_of_short_intervals P (fun t => good t=true) (L:=40*(k:Int)) (k:=k)
      (by omega) (by omega)
  · intro t h₁ h₂
    have hw := goodWindow t h₁ (by omega)
    apply Classical.byContradiction
    intro hn
    have hn' (i : Fin k) : !(good (t+i.val)) := by
      cases he : good (t+i.val)
      · rfl
      · exact False.elim (hn ⟨t+i.val,by omega,by omega,he⟩)
    rw [List.countP_eq_length.mpr (fun i _ => hn' i),List.length_finRange] at hw; omega
  · intro a b ha hb ga gb hlen hlen'
    have hfw := slot_seed growth hk P a good stepOK ga hf fstep (by
      have hh := bothBlocks (a+6*k) (by omega) (by omega); rwa [show a+6*k+k=a+7*k by omega] at hh) (by
      intro z h₁ h₂; apply bad <;> omega)
    have grb : gr (-b) := by simpa [gr] using gb
    have hrw := slot_seed growth hk Pr (-b) gr (fun x => stepOK (-x)) grb hr rstep (by
      have hh := bothBlocks (b-8*k+1) (by omega) (by omega)
      have refl (z) : markedIn (fun x => !gr x) z k=markedIn (fun x => !good x) (-z-k+1) k := by
        rw [←count_window,←count_window]; exact reflected_block good z
      rw [refl,refl,show -(-b+6*k)-k+1=b-8*k+1+k by omega,
        show -(-b+7*k)-k+1=b-8*k+1 by omega]
      omega) (by
      intro z h₁ h₂
      rw [reflected_block]
      apply bad <;> omega)
    apply meet_seeds P stepOK hk ⟨hlen,by omega⟩ join
      (fun z m hm hz he => layer z m hm (by omega) (by omega)) fstep hfw
    have he : (List.finRange k).countP (fun t : Fin k => decide (Pr (-b+16*k+t.val) < Pr (-b))) =
        (List.finRange k).countP (fun t => decide (P b < P (b-17*k+1+t.val))) := by
      rw [← rev_count (fun t : Fin k => decide (P b < P (b-17*k+1+t.val)))]
      apply List.countP_congr; intro t _
      have ht : ((t.rev.val:Nat):Int)=(k:Int)-1-t.val := by rw [Fin.val_rev]; omega
      rw [ht,show b-17*k+1+((k:Int)-1-t.val)= -(-b+16*k+t.val) by omega]
      simp [Pr]
    rwa [he] at hrw

private theorem slot_transverse {k δ β num den limit : Nat} (growth : RowGrowth k (2*δ+3*β) (4*δ+2*β) num den) {lo hi : Int} (P : Int → Int) (good : Int → Bool)
    (hδ : δ < k) (hβ : β < k) (join : ∀ x y, num*k ≤ den*(x+2*β) → num*k ≤ den*(y+2*β) → k+limit < x+y)
    (layer : LayerBudget k limit good lo hi) (hk : 0 < k)
    (hf : ∀ z, good z → pairFailureCount (k:=k) P z ≤ k*δ)
    (hr : ∀ z, good (-z) → pairFailureCount (k:=k) (fun t => -P (-t)) z ≤ k*δ)
    (bad : ∀ z, lo ≤ z → z+(k:Int) ≤ hi+1 →
      (List.finRange k).countP (fun t => !(good (z+t.val))) ≤ β) :
    ∀ a b, lo ≤ a → b ≤ hi → good a → good b → 40*(k:Int) ≤ b-a → P b < P a := by
  have grow : RowGrowth k (2*δ+β+2*β) (4*δ+2*β) num den := by
    rwa [show 2*δ+β+2*β=2*δ+3*β by omega]
  apply mixed_transverse grow P good good (fun z hz he => Nat.lt_of_le_of_lt (bad z hz he) hβ) _ join layer hk hf hr
    (fun z hz => steps_of_budget hk hδ P z (hf z hz))
    (fun z hz => steps_of_budget hk hδ (fun t => -P (-t)) z (hr z hz)) bad
  intro z hz he
  have h₁ := bad z hz (by omega)
  have h₂ := bad (z+k) (by omega) (by omega)
  rw [count_window (fun t => !good t)] at h₁ h₂
  omega

/-- The transverse conclusion for the replacement slots. The admissible
    local error is independent of the length of the interval. Cuts at both
    ends use clockwise and reflected slot counts respectively. -/
theorem transverse_from_slots {k δ β : Nat} {lo hi : Int} (P : Int → Int) (good : Int → Bool)
    (hk : 0 < k) (hbudget : 10000*(12*δ+5*β) ≤ k)
    (hf : ∀ z, good z → pairFailureCount (k:=k) P z ≤ k*δ)
    (hr : ∀ z, good (-z) → pairFailureCount (k:=k) (fun t => -P (-t)) z ≤ k*δ)
    (bad : ∀ z, lo ≤ z → z+(k:Int) ≤ hi+1 →
      (List.finRange k).countP (fun t => !(good (z+t.val))) ≤ β) :
    ∀ a b, lo ≤ a → b ≤ hi → good a → good b → 40*(k:Int) ≤ b-a → P b < P a := by
  exact slot_transverse (rows_of_budget CyclicSumset.sign_cover_restricted_sumset hbudget) P good (by omega) (by omega) (by intro; intros; omega) (layers_of_local bad) hk hf hr bad

/-- The transverse conclusion for the replacement slots. The admissible
    local error is independent of the length of the interval. Cuts at both
    ends use clockwise and reflected slot counts respectively. -/
theorem transverse_from_slots_148 {k δ β : Nat} {lo hi : Int} (P : Int → Int) (good : Int → Bool)
    (hk : 0 < k) (hβ : 33966*β < 11*k) (hbudget : 148*(12*δ+5*β) ≤ k)
    (hf : ∀ z, good z → pairFailureCount (k:=k) P z ≤ k*δ)
    (hr : ∀ z, good (-z) → pairFailureCount (k:=k) (fun t => -P (-t)) z ≤ k*δ)
    (bad : ∀ z, lo ≤ z → z+(k:Int) ≤ hi+1 →
      (List.finRange k).countP (fun t => !(good (z+t.val))) ≤ β) :
    ∀ a b, lo ≤ a → b ≤ hi → good a → good b → 40*(k:Int) ≤ b-a → P b < P a := by
  exact slot_transverse (rows_of_budget CyclicSumset.sign_cover_restricted_sumset_148 hbudget) P good (by omega) (by omega) (by intro; intros; omega) (layers_of_local bad) hk hf hr bad

theorem marked_mono (f : Int → Bool) {s t : Int} {u v : Nat}
    (hs : s ≤ t) (he : t+u ≤ s+v) : markedIn f t u ≤ markedIn f s v := by
  let a := (t-s).toNat
  have h₁ : s+(a:Int)=t := by dsimp [a]; omega
  have hv : v=a+u+(v-(a+u)) := by omega
  conv => rhs; rw [hv,marked_append,marked_append,h₁]
  omega

private theorem seed_count_local {k δ α ε : Nat} (P : Int → Int) (good stepOK : Int → Bool)
    (v : Int) (hk : 0<k) (cap : 20*δ+2*α+10*ε<k) (gv : good v)
    (hf : ∀ z, good z → pairFailureCount (k:=k) P z ≤ k*δ)
    (steps : ∀ z, stepOK z → P (z+2*k)<P z ∧ P (z+3*k)<P z)
    (strong : markedIn (fun z => !good z) (v+6*k) (2*k) ≤ α)
    (weak : ∀ z, v≤z → z≤v+15*k →
      (List.finRange k).countP (fun t => !(stepOK (z+t.val))) ≤ ε) :
    3*k ≤ 4*(List.finRange k).countP (fun t => decide (P (v+16*k+t.val)<P v))+36*δ+2*α+26*ε := by
  let num := 3*k-(36*δ+2*α+18*ε)
  have growth : RowGrowth k (2*δ+ε+α) (4*δ+2*ε) num (4*k) := by
    intro A B blocked keep ha hb hg hh
    have h := CyclicSumset.sign_cover_row_bound A B blocked keep ha hb hg hh (by omega)
    have hu : num ≤ 4*(List.finRange k).countP (fun t => (List.finRange k).any (fun a => A a && B (CyclicSumset.rightSummand t a) && keep a (CyclicSumset.rightSummand t a))) := by dsimp [num]; omega
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right k hu
  have blocks := marked_append (fun z => !good z) (v+6*k) k k
  rw [show v+6*k+k=v+7*k by omega,show k+k=2*k by omega] at blocks
  have hh := slot_seed growth hk P v good stepOK gv hf steps (by omega) weak
  have hu : num≤4*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val)<P v))+2*ε) :=
    Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh) hk
  dsimp [num] at hu; omega

private theorem disjoint_marks {lo a b hi : Int} {n k : Nat} (f : Int → Bool)
    (hl : lo≤a) (separate : a+k≤b) (hr : b+k≤hi) (span : hi=lo+n) :
    markedIn f a k + markedIn f b k ≤ markedIn f lo n := by
  let gap := (b-a-k).toNat
  have eq : a+((k+gap:Nat):Int)=b := by dsimp [gap]; omega
  have h := marked_append f a (k+gap) k
  rw [marked_append f a k gap,eq] at h
  have := marked_mono f (s:=lo) (t:=a) (u:=k+gap+k) (v:=n) hl (by omega)
  omega

/-- At distances from 40k through 81k the forward and reverse seeds draw
errors from disjoint neighborhoods. -/
theorem transverse_disjoint_ends {k δ α ε len : Nat} {lo a b : Int}
    (P : Int → Int) (good stepOK : Int → Bool) (hk : 0<k)
    (rowCap : 20*δ+2*α+10*ε<k) (joinCap : 36*δ+α+15*ε<k)
    (hf : ∀ z, good z → pairFailureCount (k:=k) P z≤k*δ)
    (hr : ∀ z, good (-z) → pairFailureCount (k:=k) (fun t => -P (-t)) z≤k*δ)
    (fs : ∀ z, stepOK z → P (z+2*k)<P z ∧ P (z+3*k)<P z)
    (rs : ∀ z, stepOK (-z) → -P (-(z+2*k)) < -P (-z) ∧ -P (-(z+3*k)) < -P (-z))
    (strong : markedIn (fun z => !good z) lo len ≤ α)
    (weak : markedIn (fun z => !stepOK z) lo len ≤ ε)
    (ha : lo≤a) (hb : b<lo+len) (ga : good a) (gb : good b)
    (dist : 40*(k:Int)≤b-a ∧ b-a≤81*(k:Int)) : P b<P a := by
  let AF := markedIn (fun z => !good z) (a+6*k) (2*k)
  let AR := markedIn (fun z => !good z) (b-8*k+1) (2*k)
  let EF := markedIn (fun z => !stepOK z) a (17*k)
  let ER := markedIn (fun z => !stepOK z) (b-17*k+1) (17*k)
  have hA : AF+AR≤α := Nat.le_trans (disjoint_marks (hi:=lo+len) _ (by omega) (by omega) (by omega) rfl) strong
  have hE : EF+ER≤ε := Nat.le_trans (disjoint_marks (hi:=lo+len) _ (by omega) (by omega) (by omega) rfl) weak
  have fw := seed_count_local (δ:=δ) (α:=AF) (ε:=EF) P good stepOK a hk (by omega) ga hf fs (Nat.le_refl _) (by
    intro z hz he; rw [count_window (fun z => !stepOK z)]
    apply marked_mono _ hz; dsimp [EF]; omega)
  let Pr := fun z : Int => -P (-z)
  let gr := fun z : Int => good (-z)
  have rev := seed_count_local (δ:=δ) (α:=AR) (ε:=ER) Pr gr (fun z => stepOK (-z)) (-b) hk (by omega)
      (by simpa [gr] using gb) hr rs (by
        dsimp only [AR]
        rw [←count_window (fun x => !gr x),←count_window (fun x => !good x)]
        dsimp only [gr]; rw [reflected_block,show -(-b+6*k)-((2*k:Nat):Int)+1=b-8*k+1 by omega]
        exact Nat.le_refl _) (by
        intro z hz he; rw [reflected_block,count_window (fun x => !stepOK x)]
        apply marked_mono <;> omega)
  have he : (List.finRange k).countP (fun t : Fin k => decide (Pr (-b+16*k+t.val) < Pr (-b))) =
        (List.finRange k).countP (fun t => decide (P b < P (b-17*k+1+t.val))) := by
    rw [← rev_count (fun t : Fin k => decide (P b < P (b-17*k+1+t.val)))]
    apply List.countP_congr; intro t _
    have ht : ((t.rev.val:Nat):Int)=(k:Int)-1-t.val := by rw [Fin.val_rev]; omega
    rw [ht,show b-17*k+1+((k:Int)-1-t.val)= -(-b+16*k+t.val) by omega]
    simp [Pr]
  rw [he] at rev
  apply meet_counts P stepOK hk dist (layers_of_total (fun z m hz he => Nat.le_trans (marked_mono _ (by omega) (by omega)) weak)) fs
  omega

private theorem paired_seed_count {k δ η α ε : Nat} (P : Int → Int) (paired : Fin k → Bool) (stepOK : Int → Bool)
    (v : Int) (hk : 0<k) (cap : 4*δ+16*η+2*α+10*ε<k) (hv : pairFailureCount (k:=k) P v ≤ k*δ)
    (hp : ∀ t : Fin k, paired t → pairFailureCount (k:=k) P (v+6*k+t.val)+pairFailureCount (k:=k) P (v+7*k+t.val) ≤ 2*(k*η))
    (steps : ∀ z, stepOK z → P (z+2*k)<P z ∧ P (z+3*k)<P z)
    (strong : (List.finRange k).countP (fun t => !paired t) ≤ α)
    (weak : ∀ z, v≤z → z≤v+15*k →
      (List.finRange k).countP (fun t => !(stepOK (z+t.val))) ≤ ε) :
    3*k ≤ 4*(List.finRange k).countP (fun t => decide (P (v+16*k+t.val)<P v))+4*δ+32*η+2*α+26*ε := by
  let num := 3*k-(4*δ+32*η+2*α+18*ε)
  have growth : RowGrowth k (2*δ+ε+α) (4*η+2*ε) num (4*k) := by
    intro A B blocked keep ha hb hg hh
    have h := CyclicSumset.sign_cover_row_bound A B blocked keep ha hb hg hh (by omega)
    have hu : num ≤ 4*(List.finRange k).countP (fun t => (List.finRange k).any (fun a => A a && B (CyclicSumset.rightSummand t a) && keep a (CyclicSumset.rightSummand t a))) := by dsimp [num]; omega
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right k hu
  have hh := paired_seed growth hk P v paired stepOK hv hp steps strong weak
  have hu : num≤4*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val)<P v))+2*ε) :=
    Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh) hk
  dsimp [num] at hu; omega

/-- Charge a row only when its two aligned cuts exceed their combined allowance. -/
theorem transverse_paired_ends {k δ η α ε len : Nat} {lo a b : Int}
    (P : Int → Int) (stepOK : Int → Bool) (forward backward : Fin k → Bool) (hk : 0<k)
    (rowCap : 4*δ+16*η+2*α+10*ε<k) (joinCap : 4*δ+32*η+α+15*ε<k)
    (hf : pairFailureCount (k:=k) P a≤k*δ)
    (hr : pairFailureCount (k:=k) (fun t => -P (-t)) (-b)≤k*δ)
    (pf : ∀ t : Fin k, forward t → pairFailureCount (k:=k) P (a+6*k+t.val)+pairFailureCount (k:=k) P (a+7*k+t.val)≤2*(k*η))
    (pr : ∀ t : Fin k, backward t → pairFailureCount (k:=k) (fun u => -P (-u)) (-b+6*k+t.val)+pairFailureCount (k:=k) (fun u => -P (-u)) (-b+7*k+t.val)≤2*(k*η))
    (fs : ∀ z, stepOK z → P (z+2*k)<P z ∧ P (z+3*k)<P z)
    (rs : ∀ z, stepOK (-z) → -P (-(z+2*k)) < -P (-z) ∧ -P (-(z+3*k)) < -P (-z))
    (hA : (List.finRange k).countP (fun t => !forward t)+(List.finRange k).countP (fun t => !backward t) ≤ α)
    (weak : markedIn (fun z => !stepOK z) lo len ≤ ε)
    (ha : lo≤a) (hb : b<lo+len) (dist : 40*(k:Int)≤b-a ∧ b-a≤81*(k:Int)) : P b<P a := by
  let AF := (List.finRange k).countP (fun t => !forward t)
  let AR := (List.finRange k).countP (fun t => !backward t)
  change AF+AR≤α at hA
  let EF := markedIn (fun z => !stepOK z) a (17*k)
  let ER := markedIn (fun z => !stepOK z) (b-17*k+1) (17*k)
  have hE : EF+ER≤ε := Nat.le_trans (disjoint_marks (hi:=lo+len) _ (by omega) (by omega) (by omega) rfl) weak
  have fw := paired_seed_count (δ:=δ) (η:=η) (α:=AF) (ε:=EF) P forward stepOK a hk (by omega) hf pf fs (Nat.le_refl _) (by
    intro z hz he; rw [count_window (fun x => !stepOK x)]; apply marked_mono _ hz; dsimp [EF]; omega)
  let Pr := fun z : Int => -P (-z)
  have rev := paired_seed_count (δ:=δ) (η:=η) (α:=AR) (ε:=ER) Pr backward (fun z => stepOK (-z)) (-b) hk (by omega) hr pr rs (Nat.le_refl _) (by
    intro z hz he; rw [reflected_block,count_window (fun x => !stepOK x)]
    apply marked_mono <;> omega)
  have he : (List.finRange k).countP (fun t : Fin k => decide (Pr (-b+16*k+t.val) < Pr (-b))) =
        (List.finRange k).countP (fun t => decide (P b < P (b-17*k+1+t.val))) := by
    rw [← rev_count (fun t : Fin k => decide (P b < P (b-17*k+1+t.val)))]
    apply List.countP_congr; intro t _
    have ht : ((t.rev.val:Nat):Int)=(k:Int)-1-t.val := by rw [Fin.val_rev]; omega
    rw [ht,show b-17*k+1+((k:Int)-1-t.val)= -(-b+16*k+t.val) by omega]
    simp [Pr]
  rw [he] at rev
  apply meet_counts P stepOK hk dist (layers_of_total (fun z m hz he => Nat.le_trans (marked_mono _ (by omega) (by omega)) weak)) fs
  omega

private theorem precise_seed_count {k δ η α ε : Nat} (P : Int → Int) (paired : Fin k → Bool)
    (stepOK : Int → Bool) (v : Int) (hk : 0<k)
    (cap : 4*δ+16*η+2*α+4*ε<k) (hv : pairFailureCount (k:=k) P v ≤ k*δ)
    (hp : ∀ t : Fin k, paired t → pairFailureCount (k:=k) P (v+6*k+t.val)+pairFailureCount (k:=k) P (v+7*k+t.val) ≤ 2*(k*η))
    (steps : ∀ z, stepOK z → P (z+2*k)<P z ∧ P (z+3*k)<P z)
    (strong : (List.finRange k).countP (fun t => !paired t) ≤ α)
    (weak : markedIn (fun z => !stepOK z) v (16*k) ≤ ε) :
    3*k ≤ 4*(List.finRange k).countP (fun t => decide (P (v+16*k+t.val)<P v))+4*δ+32*η+2*α+8*ε := by
  let bad := fun z => !stepOK z
  let pre := markedIn bad (v+4*k) k
  let row := markedIn bad (v+10*k) (3*k)
  let lift := markedIn bad (v+13*k) (2*k)
  have combined : pre+row+lift≤ε := by
    have a := marked_append bad (v+10*k) (3*k) (2*k)
    have b := marked_append bad (v+4*k) k (10*k)
    have q := marked_mono bad (s:=v+4*k+k) (t:=v+10*k) (u:=3*k+2*k) (v:=10*k) (by omega) (by omega)
    have c := marked_mono bad (s:=v) (t:=v+4*k) (u:=k+10*k) (v:=16*k) (by omega) (by omega)
    rw [show v+10*k+((3*k:Nat):Int)=v+13*k by push_cast; omega] at a
    dsimp only [pre,row,lift]; change markedIn bad v (16*k)≤ε at weak; omega
  let num := 3*k-(4*δ+32*η+2*α+2*pre+8*row)
  have growth : RowGrowth k (2*δ+pre+α) (4*η+row) num (4*k) := by
    intro A B blocked keep ha hb hg hh
    have su := CyclicSumset.sign_cover_row_bound A B blocked keep ha hb hg hh (by omega)
    have bound : num ≤ 4*(List.finRange k).countP (fun t => (List.finRange k).any (fun a =>
      A a && B (CyclicSumset.rightSummand t a) && keep a (CyclicSumset.rightSummand t a))) := by
      dsimp [num]; omega
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right k bound
  have first : (List.finRange k).countP (fun t => !(stepOK (v+4*k+t.val)))≤pre := by
    rw [count_window (fun z => !stepOK z)]; exact Nat.le_refl _
  have rows (a : Fin k) : (List.finRange k).countP (fun t => !(stepOK (v+10*k+a.val+t.val)))+
      (List.finRange k).countP (fun t => !(stepOK (v+11*k+a.val+t.val))) ≤ row := by
    rw [count_window (fun z => !stepOK z),count_window (fun z => !stepOK z)]
    rw [show v+11*k+a.val=v+10*k+a.val+k by omega,←marked_append]
    apply marked_mono <;> omega
  have last : (List.finRange k).countP (fun t => !(stepOK (v+13*k+t.val)))+
      (List.finRange k).countP (fun t => !(stepOK (v+14*k+t.val))) ≤ lift := by
    rw [count_window (fun z => !stepOK z),count_window (fun z => !stepOK z)]
    rw [show v+14*k=v+13*k+k by omega,←marked_append,show k+k=2*k by omega]; exact Nat.le_refl _
  have hh := paired_seed_separate (liftLoss:=lift) growth hk P v paired stepOK hv hp steps strong first rows last
  have unscale : num ≤ 4*((List.finRange k).countP (fun t => decide (P (v+16*k+t.val)<P v))+lift) :=
    Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh) hk
  dsimp [num] at unscale; omega

/-- Separate the pre-step, paired row, and lift losses inside each seed from
the intervening joining layers. All three parts of the transverse interval
can use one total short-step budget. -/
theorem transverse_disjoint_steps {k δ η α ε len : Nat} {lo a b : Int}
    (P : Int → Int) (stepOK : Int → Bool) (forward backward : Fin k → Bool) (hk : 0<k)
    (rowCap : 4*δ+16*η+2*α+4*ε<k) (joinCap : 4*δ+32*η+α+4*ε<k)
    (hf : pairFailureCount (k:=k) P a≤k*δ)
    (hr : pairFailureCount (k:=k) (fun t => -P (-t)) (-b)≤k*δ)
    (pf : ∀ t : Fin k, forward t → pairFailureCount (k:=k) P (a+6*k+t.val)+pairFailureCount (k:=k) P (a+7*k+t.val)≤2*(k*η))
    (pr : ∀ t : Fin k, backward t → pairFailureCount (k:=k) (fun u => -P (-u)) (-b+6*k+t.val)+pairFailureCount (k:=k) (fun u => -P (-u)) (-b+7*k+t.val)≤2*(k*η))
    (fs : ∀ z, stepOK z → P (z+2*k)<P z ∧ P (z+3*k)<P z)
    (rs : ∀ z, stepOK (-z) → -P (-(z+2*k)) < -P (-z) ∧ -P (-(z+3*k)) < -P (-z))
    (hA : (List.finRange k).countP (fun t => !forward t)+(List.finRange k).countP (fun t => !backward t)≤α)
    (weak : markedIn (fun z => !stepOK z) lo len≤ε)
    (ha : lo≤a) (hb : b<lo+len) (dist : 40*(k:Int)≤b-a ∧ b-a≤81*(k:Int)) : P b<P a := by
  let AF := (List.finRange k).countP (fun t => !forward t)
  let AR := (List.finRange k).countP (fun t => !backward t)
  change AF+AR≤α at hA
  let bad := fun z => !stepOK z
  let EF := markedIn bad a (16*k)
  let ER := markedIn bad (b-16*k+1) (16*k)
  let length := (b-a-32*k+1).toNat
  let middle := markedIn bad (a+16*k) length
  have lengthEq : (length:Int)=b-a-32*k+1 := by dsimp [length]; omega
  have allLoss : EF+middle+ER≤ε := by
    have h := marked_append bad a (16*k+length) (16*k)
    rw [marked_append bad a (16*k) length] at h
    rw [show a+((16*k+length:Nat):Int)=b-16*k+1 by push_cast; omega] at h
    have le := marked_mono bad (s:=lo) (t:=a) (u:=(16*k+length)+16*k) (v:=len) ha (by push_cast; omega)
    dsimp only [EF,ER,middle]; change markedIn bad lo len≤ε at weak
    simp only [Int.natCast_mul,Int.cast_ofNat_Int] at h; omega
  have fw := precise_seed_count (δ:=δ) (η:=η) (α:=AF) (ε:=EF) P forward stepOK a hk
    (by omega) hf pf fs (Nat.le_refl _) (Nat.le_refl _)
  let Pr := fun z : Int => -P (-z)
  have reverseMarks : markedIn (fun z => !stepOK (-z)) (-b) (16*k)=ER := by
    dsimp only [ER,bad]; rw [←count_window,←count_window,reflected_block]
    simp
  have rev := precise_seed_count (δ:=δ) (η:=η) (α:=AR) (ε:=ER) Pr backward (fun z => stepOK (-z)) (-b) hk
    (by omega) hr pr rs (Nat.le_refl _) (Nat.le_of_eq reverseMarks)
  have he : (List.finRange k).countP (fun t : Fin k => decide (Pr (-b+16*k+t.val) < Pr (-b))) =
      (List.finRange k).countP (fun t => decide (P b < P (b-17*k+1+t.val))) := by
    rw [←rev_count (fun t : Fin k => decide (P b < P (b-17*k+1+t.val)))]
    apply List.countP_congr; intro t _
    have ht : ((t.rev.val:Nat):Int)=(k:Int)-1-t.val := by rw [Fin.val_rev]; omega
    rw [ht,show b-17*k+1+((k:Int)-1-t.val)= -(-b+16*k+t.val) by omega]; simp [Pr]
  rw [he] at rev
  apply meet_counts_middle (limit:=middle) P stepOK hk dist _ fs (by omega)
  apply layers_of_total; intro z l hz hz'
  exact marked_mono (s:=a+16*k) (v:=length) bad hz (by omega)

/-- Only the two aligned blocks need the stronger endpoint condition. The other
steps can charge cuts that lack a short negative interval. -/
theorem transverse_from_two_budgets {k δ β α : Nat} {lo hi : Int} (P : Int → Int) (good stepOK : Int → Bool)
    (hk : 0 < k) (budget : 36*δ+2*α+28*β < k)
    (hf : ∀ z, good z → pairFailureCount (k:=k) P z ≤ k*δ)
    (hr : ∀ z, good (-z) → pairFailureCount (k:=k) (fun t => -P (-t)) z ≤ k*δ)
    (fstep : ∀ z, stepOK z → P (z+2*k) < P z ∧ P (z+3*k) < P z)
    (rstep : ∀ z, stepOK (-z) → -P (-(z+2*k)) < -P (-z) ∧ -P (-(z+3*k)) < -P (-z))
    (strong : ∀ z len, lo ≤ z → z+(len:Nat) ≤ hi+1 → markedIn (fun x => !good x) z len ≤ α)
    (bad : ∀ z len, lo ≤ z → z+(len:Nat) ≤ hi+1 → markedIn (fun x => !stepOK x) z len ≤ β) :
    ∀ a b, lo ≤ a → b ≤ hi → good a → good b → 40*(k:Int) ≤ b-a → P b < P a := by
  let num := 3*k-(36*δ+2*α+18*β)
  have growth : RowGrowth k (2*δ+β+α) (4*δ+2*β) num (4*k) := by
    intro A B blocked keep ha hb hg hh
    have h := CyclicSumset.sign_cover_row_bound A B blocked keep ha hb hg hh (by omega)
    have hu : num ≤ 4*(List.finRange k).countP (fun t => (List.finRange k).any (fun a => A a && B (CyclicSumset.rightSummand t a) && keep a (CyclicSumset.rightSummand t a))) := by dsimp [num]; omega
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right k hu
  apply mixed_transverse growth P good stepOK _ _ _ (layers_of_total bad) hk hf hr fstep rstep
  · intro z hz he; rw [count_window (fun x => !stepOK x)]; exact bad _ _ hz he
  · intro z hz he
    rw [count_window (fun x => !good x)]
    have := strong z k hz he; omega
  · intro z hz he; rw [←marked_append]
    exact strong z (k+k) hz (by push_cast; omega)
  · intro x y hx hy
    have h₁ : num ≤ 4*(x+2*β) := Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hx) hk
    have h₂ : num ≤ 4*(y+2*β) := Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hy) hk
    dsimp [num] at *; omega

/-- Transverse negativity using the total bad-cut budget in the packed window. -/
theorem transverse_from_row_bounds {k δ β : Nat} {lo hi : Int} (P : Int → Int) (good : Int → Bool)
    (hk : 0 < k) (budget : 36*δ+32*β < k)
    (hf : ∀ z, good z → pairFailureCount (k:=k) P z ≤ k*δ)
    (hr : ∀ z, good (-z) → pairFailureCount (k:=k) (fun t => -P (-t)) z ≤ k*δ)
    (bad : ∀ z len, lo ≤ z → z+(len:Nat) ≤ hi+1 → markedIn (fun x => !good x) z len ≤ β) :
    ∀ a b, lo ≤ a → b ≤ hi → good a → good b → 40*(k:Int) ≤ b-a → P b < P a := by
  exact transverse_from_two_budgets P good good hk (by omega) hf hr
    (fun z h => steps_of_budget hk (by omega) P z (hf z h))
    (fun z h => steps_of_budget hk (by omega) (fun t => -P (-t)) z (hr z h)) bad bad

end MMSConjecture.DoubleInterval
