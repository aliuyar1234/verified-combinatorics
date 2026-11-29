import MMSConjecture.Quadratic

namespace MMSConjecture.CyclicSumset

/-- The unique right summand completing a left summand to a given target. -/
def rightSummand {k : Nat} (target left : Fin k) : Fin k :=
  if h : left.val ≤ target.val then ⟨target.val-left.val, by omega⟩
  else ⟨k-(left.val-target.val), by omega⟩

private def cyclicAdd {k : Nat} (a b : Fin k) : Fin k :=
  if h : a.val+b.val < k then ⟨a.val+b.val, by omega⟩
  else ⟨a.val+b.val-k, by omega⟩

private theorem mirror_twice {k} (t a : Fin k) : rightSummand t (rightSummand t a) = a := by
  apply Fin.ext; by_cases h : a.val ≤ t.val <;> simp only [rightSummand,h,dite_eq_left,dite_eq_right,not_false_eq_true] <;> split <;> rename_i hx <;> dsimp at hx ⊢ <;> omega

private theorem back {k} (a b : Fin k) : rightSummand (cyclicAdd a b) a = b := by
  apply Fin.ext; by_cases h : a.val+b.val < k <;> simp only [rightSummand,cyclicAdd,h,dite_eq_left,dite_eq_right,not_false_eq_true] <;> split <;> rename_i hx <;> dsimp at hx ⊢ <;> omega

private theorem forth {k} (a t : Fin k) : cyclicAdd a (rightSummand t a) = t := by
  apply Fin.ext; by_cases h : a.val ≤ t.val <;> simp only [rightSummand,cyclicAdd,h,dite_eq_left,dite_eq_right,not_false_eq_true] <;> split <;> rename_i hx <;> dsimp at hx ⊢ <;> omega

private theorem range_perm {k} (f g : Fin k → Fin k)
    (h : ∀ a, g (f a)=a) (h' : ∀ a, f (g a)=a) :
    ((List.finRange k).map f).Perm (List.finRange k) := by
  have hinj {i j} (he : f i=f j) : i=j := by rw [← h i,← h j,he]
  have hn : ((List.finRange k).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_finRange k).imp (fun hij he => hij (hinj he))
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange k)).mpr
  intro a
  exact ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr ⟨g a,List.mem_finRange _,h' a⟩⟩

private theorem intersect (l : List α) (A B : α → Bool) :
    l.countP A + l.countP B ≤ l.length + l.countP (fun a => A a && B a) := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : A a <;> cases h' : B a <;> simp [h,h'] <;> omega

private def mass (l : List α) (w : α → Nat) := (l.map w).sum

private theorem mass_add (l : List α) (f g : α → Nat) :
    mass l (fun a => f a+g a) = mass l f + mass l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mass] at ih ⊢; omega

private theorem count_swap (l : List α) (r : List β) (p : α → β → Bool) :
    mass l (fun a => r.countP (p a)) = mass r (fun b => l.countP (fun a => p a b)) := by
  induction l with
  | nil =>
    have hz : (r.map (fun _ => 0 : β → Nat)).sum = 0 := by induction r <;> simp_all
    simpa [mass] using hz.symm
  | cons a l ih =>
    have he : r.countP (p a) = mass r (fun b => if p a b then 1 else 0) := by
      clear ih
      induction r with
      | nil => simp [mass]
      | cons b r ih => cases hb : p a b <;> simp [mass,hb] at ih ⊢ <;> omega
    simp only [List.countP_cons]
    change r.countP (p a) + mass l _ = _
    rw [ih,he,← mass_add]
    congr 1; funext b; omega

private theorem missing_mass (l : List α) (missing : α → Bool) (loss : α → Nat) (d : Nat)
    (h : ∀ x ∈ l, missing x = true → d ≤ loss x) :
    l.countP missing * d ≤ mass l loss := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    cases hx : missing x
    · simp [mass,hx] at ht ⊢; omega
    · have hh := h x (by simp) hx; simp [mass,hx,Nat.add_mul] at ht ⊢; omega

/-- When two sets have density sum exceeding one by d/k, erasing one output of
    their modular sumset costs at least d allowed pairs. The budget on the right
    counts rejected pairs in the original Cartesian product. -/
theorem dense_restricted_sumset {k d : Nat} (A B : Fin k → Bool)
    (keep : Fin k → Fin k → Bool)
    (hd : k+d ≤ (List.finRange k).countP A + (List.finRange k).countP B) :
    (List.finRange k).countP (fun t =>
      !((List.finRange k).any (fun a => A a && B (rightSummand t a) && keep a (rightSummand t a)))) * d ≤
    ((List.finRange k).map (fun a =>
      (List.finRange k).countP (fun b => A a && B b && !keep a b))).sum := by
  let r := List.finRange k
  let rejected := fun a b => A a && B b && !keep a b
  have hs : mass r (fun t => r.countP (fun a => rejected a (rightSummand t a))) =
      mass r (fun a => r.countP (rejected a)) := by
    rw [count_swap]
    congr 1; funext a
    have h := range_perm (fun t => rightSummand t a) (cyclicAdd a) (forth a) (back a)
    have hh := h.countP_congr (p:=rejected a) (p':=rejected a) (fun _ _ => rfl)
    simpa [r,List.countP_map,Function.comp_def] using hh
  change _ ≤ mass r _
  rw [← hs]
  apply missing_mass
  intro t _ hm
  have hp := range_perm (rightSummand t) (rightSummand t) (mirror_twice t) (mirror_twice t)
  have hcnt := hp.countP_congr (p:=B) (p':=B) (fun _ _ => rfl)
  simp only [List.countP_map,Function.comp_def] at hcnt
  have hi := intersect r A (fun a => B (rightSummand t a))
  have hmiss : ∀ a : Fin k, (A a && B (rightSummand t a) && keep a (rightSummand t a)) = false := by
    simpa [List.any_eq_false] using hm
  have he (a : Fin k) : (A a && B (rightSummand t a)) = rejected a (rightSummand t a) := by
    have := hmiss a
    dsimp [rejected]; cases ha : A a <;> cases hb : B (rightSummand t a) <;> cases hk : keep a (rightSummand t a) <;> simp_all
  simp only [r,List.length_finRange,hcnt,he] at hi ⊢
  omega


private theorem mass_const (l : List α) (b : Nat) : mass l (fun _ => b)=l.length*b := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => simp [mass,Nat.add_mul] at ih ⊢; omega

private theorem mass_le (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    mass l f ≤ mass l g := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    simp [mass] at *; omega

private theorem count_cover (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x ∨ g x) :
    l.length ≤ l.countP f + l.countP g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    cases hf : f a <;> cases hg : g a <;> simp_all <;> omega

private theorem dense_row {l : List α} {edge : α → α → Bool} (hl : l ≠ [])
    (hc : ∀ a b, edge a b ∨ edge b a) :
    ∃ a ∈ l, l.length ≤ 2*l.countP (edge a) := by
  have h := mass_le l (fun _ => l.length)
    (fun a => l.countP (edge a)+l.countP (fun b => edge b a))
    (fun a _ => count_cover l _ _ (fun b _ => hc a b))
  rw [mass_const,mass_add,← count_swap l l edge] at h
  apply Classical.byContradiction
  intro hno
  have hpoint (a) (ha : a ∈ l) : l.countP (edge a)+l.countP (edge a)+1 ≤ l.length := by
    have hn : ¬ l.length ≤ 2*l.countP (edge a) := fun hd => hno ⟨a,ha,hd⟩
    omega
  have hh := mass_le l _ _ hpoint
  rw [mass_add,mass_add,mass_const,mass_const] at hh
  have := List.length_pos_iff.mpr hl
  omega

private theorem mass_filter_upper (l : List α) (f : α → Bool) (g : α → Nat) :
    mass (l.filter f) g ≤ mass l g := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => cases h : f a <;> simp [h,mass] at ih ⊢ <;> omega

private theorem count_mono (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x → g x) : l.countP f ≤ l.countP g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    cases hf : f a <;> cases hg : g a <;> simp_all <;> omega

private theorem count_filter_le (l : List α) (f g : α → Bool) :
    (l.filter f).countP g ≤ l.countP g := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> cases h' : g a <;> simp [h,h'] <;> omega

private theorem count_complement (l : List α) (f : α → Bool) :
    l.countP f+l.countP (fun a => !(f a))=l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp [h] <;> omega

private theorem count_union (l : List α) (f g : α → Bool) :
    l.countP (fun a => f a || g a) + l.countP (fun a => f a && g a) =
      l.countP f + l.countP g := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> cases h' : g a <;> simp [h,h'] <;> omega

private theorem miss_union (l : List α) (f g y : α → Bool) :
    l.countP (fun a => f a && !g a) + l.countP g ≤ l.countP y +
      l.countP (fun a => f a && !y a) + l.countP (fun a => g a && !y a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : f a <;> cases h' : g a <;> cases hy : y a <;> simp [h,h',hy] <;> omega

-- On any induced subgraph, count both directions of each edge. A pair can
-- contribute twice only when it is a mutual edge of the original graph.
private theorem induced_bound (p : List α) (edge : α → α → Bool) (m h : Nat)
    (hp : 0 < p.length)
    (hm : ∀ a ∈ p, p.countP (fun b => edge a b && edge b a) ≤ m)
    (hh : ∀ a ∈ p, p.countP (fun b => !edge a b) ≤ h) : p.length ≤ 2*h+m := by
  have hl := mass_le p (fun _ => p.length) (fun a => p.countP (edge a)+h)
    (fun a ha => by have := count_complement p (edge a); have := hh a ha; omega)
  have hu := mass_le p (fun a => p.countP (edge a)+p.countP (fun b => edge b a))
    (fun _ => p.length+m) (fun a ha => by
      have := count_union p (edge a) (fun b => edge b a)
      have := List.countP_le_length (l:=p) (p:=fun b => edge a b || edge b a)
      have := hm a ha
      omega)
  rw [mass_const,mass_add,mass_const] at hl
  rw [mass_add,← count_swap p p edge,mass_const] at hu
  apply Nat.le_of_mul_le_mul_left (a:=p.length) _ hp
  rw [Nat.mul_add,Nat.mul_comm 2 h,← Nat.mul_assoc]
  rw [Nat.mul_add] at hu
  omega

private theorem neg_value {k} (a : Fin k) : (-a).val = if a.val=0 then 0 else k-a.val := by
  change (k-a.val)%k = _
  split
  · rename_i h; simp [h]
  · apply Nat.mod_eq_of_lt; omega

private theorem neg_twice {k} (a : Fin k) : -(-a)=a := by
  apply Fin.ext
  simp only [neg_value]
  split <;> split <;> omega

private theorem diff_neg {k : Nat} (a b : Fin k) :
    rightSummand a b = -rightSummand b a := by
  apply Fin.ext
  rw [neg_value]
  simp only [rightSummand]
  split <;> split <;> dsimp <;> split <;> omega

/-- Translating a predicate by a fixed group element preserves its cardinality. -/
theorem translate_count {k : Nat} (b : Fin k → Bool) (a : Fin k) :
    (List.finRange k).countP (fun x => b (rightSummand x a)) = (List.finRange k).countP b := by
  have h := range_perm (fun t => rightSummand t a) (cyclicAdd a) (forth a) (back a)
  simpa [List.countP_map,Function.comp_def] using h.countP_congr (p:=b) (p':=b) (fun _ _ => rfl)

private theorem indegree {k : Nat} (b : Fin k → Bool) (a : Fin k) :
    (List.finRange k).countP (fun x => b (rightSummand a x)) = (List.finRange k).countP b := by
  have h := range_perm (rightSummand a) (rightSummand a) (mirror_twice a) (mirror_twice a)
  simpa [List.countP_map,Function.comp_def] using h.countP_congr (p:=b) (p':=b) (fun _ _ => rfl)

/-- Negation permutes the cyclic residue classes, including self-inverse elements. -/
theorem negate_count {k : Nat} (a : Fin k → Bool) :
    (List.finRange k).countP (fun x => a (-x))=(List.finRange k).countP a := by
  have hp := range_perm (fun x : Fin k => -x) (fun x => -x) neg_twice neg_twice
  simpa only [List.countP_map,Function.comp_def] using hp.countP_congr (p:=a) (p':=a) (fun _ _ => rfl)

private theorem half_size {k : Nat} (a : Fin k → Bool) (h : ∀ x, a x ∨ a (-x)) :
    k ≤ 2*(List.finRange k).countP a := by
  have hh := negate_count a
  have := count_cover (List.finRange k) a (fun x => a (-x)) (fun x _ => h x)
  simp only [List.length_finRange,hh] at this
  omega

private theorem bad_rows (l : List α) (loss : α → Nat) (k L : Nat) :
    (l.countP (fun a => decide (k < L*loss a)))*k ≤ L*mass l loss := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    by_cases h : k < L*loss a <;> simp [h,mass,Nat.add_mul,Nat.mul_add] at ih ⊢ <;> omega

private theorem sign_growth {k L D num den : Nat} (hL : 0 < L)
    (nonempty : ∀ l g, 0 < k → k ≤ 2*l → D*(l-g) ≤ L*k → 0 < g)
    (result : ∀ l g p y, k ≤ 2*l → D*(l-g) ≤ L*k → g ≤ 2*p → p+k ≤ 2*y+4*(k/L) → num*k ≤ den*y) (A B : Fin k → Bool)
    (keep : Fin k → Fin k → Bool) (ha : ∀ x, A x ∨ A (-x)) (hb : ∀ x, B x ∨ B (-x))
    (budget : D*((List.finRange k).map (fun a =>
      (List.finRange k).countP (fun b => A a && B b && !keep a b))).sum ≤ k*k) :
    num*k ≤ den*(List.finRange k).countP (fun t =>
      (List.finRange k).any (fun a => A a && B (rightSummand t a) && keep a (rightSummand t a))) := by
  by_cases hk : k=0
  · subst k; simp
  let r := List.finRange k
  let edge := fun a b : Fin k => B (rightSummand b a)
  let Y := fun t => r.any (fun a => A a && edge a t && keep a (rightSummand t a))
  let b := r.countP B
  let y := r.countP Y
  change num*k ≤ den*y
  have cover (a t : Fin k) : edge a t ∨ edge t a := by
    have := hb (rightSummand t a); rwa [← diff_neg a t] at this
  have out (a : Fin k) : r.countP (edge a) = b := translate_count B a
  have inc (a : Fin k) : r.countP (fun t => edge t a) = b := indegree B a
  have htie (a : Fin k) : r.countP (fun t => edge a t && edge t a)+k=2*b := by
    have hh := count_union r (edge a) (fun t => edge t a)
    have hu : r.countP (fun t => edge a t || edge t a)=k :=
      (List.countP_eq_length.mpr (fun t _ => by simpa using cover a t)).trans List.length_finRange
    rw [hu,out,inc] at hh; omega
  let loss := fun a : Fin k => r.countP (fun t => edge a t && !Y t)
  let left := r.filter A
  have hloss : D*mass left loss ≤ k*k := by
    let rejected := fun a b => A a && B b && !keep a b
    have hrow (a) (hA : A a) : loss a ≤ r.countP (rejected a) := by
      have hp := range_perm (fun t => rightSummand t a) (cyclicAdd a) (forth a) (back a)
      have hh := hp.countP_congr (p:=rejected a) (p':=rejected a) (fun _ _ => rfl)
      simp only [List.countP_map,Function.comp_def] at hh
      rw [←hh]
      apply count_mono
      intro t _ ht
      have he : edge a t := by cases hv : edge a t <;> simp_all
      have hy : Y t = false := by cases hv : Y t <;> simp_all
      have hkeep : keep a (rightSummand t a)=false := by
        cases h : keep a (rightSummand t a)
        · rfl
        · have hY : Y t := List.any_eq_true.mpr ⟨a,List.mem_finRange _,by simp [hA,he,h]⟩
          rw [hY] at hy; contradiction
      simp [rejected,hA,show B (rightSummand t a)=true from he,hkeep]
    have hh := mass_le left loss (fun a => r.countP (rejected a))
      (fun a ha => hrow a (List.mem_filter.mp ha).2)
    have hu := mass_filter_upper r A (fun a => r.countP (rejected a))
    exact Nat.le_trans (Nat.mul_le_mul_left D (Nat.le_trans hh hu)) budget
  let good := left.filter (fun a => decide (L*loss a ≤ k))
  have hleft : k ≤ 2*left.length := by simpa [left,List.countP_eq_length_filter] using half_size A ha
  have hbad : D*(left.length-good.length) ≤ L*k := by
    have h := bad_rows left loss k L
    have he := count_complement left (fun a => decide (L*loss a ≤ k))
    have hbad' : left.countP (fun a => !(decide (L*loss a ≤ k))) =
        left.countP (fun a => decide (k < L*loss a)) := by
      apply List.countP_congr; intro a _; simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]; omega
    rw [hbad',List.countP_eq_length_filter] at he
    change good.length + _ = left.length at he
    rw [show left.length-good.length=left.countP (fun a => decide (k<L*loss a)) by omega]
    have h₁ := Nat.mul_le_mul_left D h
    have h₂ := Nat.mul_le_mul_left L hloss
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    grind only
  have hgood := nonempty _ _ (by omega) hleft hbad
  obtain ⟨a₀,ha₀,hd⟩ := dense_row (l:=good) (edge:=edge) (by intro h; simp [h] at hgood) cover
  let p := good.filter (edge a₀)
  rw [List.countP_eq_length_filter] at hd
  change good.length ≤ 2*p.length at hd
  have hgoodrow (a) (h : a ∈ good) : loss a ≤ k/L := by
    have := (List.mem_filter.mp h).2
    change decide (L*loss a ≤ k)=true at this
    simp only [decide_eq_true_eq] at this
    exact (Nat.le_div_iff_mul_le hL).mpr (by simpa [Nat.mul_comm] using this)
  have hmiss (a) (h : a ∈ p) : p.countP (fun t => !edge a t)+b ≤ y+2*(k/L) := by
    have hh := miss_union r (edge a₀) (edge a) Y
    rw [out] at hh
    change r.countP (fun t => edge a₀ t && !edge a t) + b ≤ y+loss a₀+loss a at hh
    have h₁ := hgoodrow a₀ ha₀
    have h₂ := hgoodrow a (List.mem_filter.mp h).1
    have he : p.countP (fun t => !edge a t) = good.countP (fun t => edge a₀ t && !edge a t) := by
      simp [p,List.countP_filter,Bool.and_comm]
    rw [he]
    have hgoodle (f : Fin k → Bool) : good.countP f ≤ r.countP f :=
      Nat.le_trans (count_filter_le left _ f) (count_filter_le r A f)
    have := hgoodle (fun t => edge a₀ t && !edge a t)
    omega
  have hplen : 0 < p.length := by omega
  have hbcap : b ≤ y+2*(k/L) := by
    cases h : p with
    | nil => simp [h] at hplen
    | cons a t => have := hmiss a (by rw [h]; simp); omega
  have hbound := induced_bound p edge (2*b-k) (y+2*(k/L)-b) hplen
    (fun a _ => by
      let f := fun t => edge a t && edge t a
      have hh : p.countP f ≤ r.countP f := Nat.le_trans (count_filter_le good _ f)
        (Nat.le_trans (count_filter_le left _ f) (count_filter_le r A f))
      have := htie a; dsimp [f] at hh; omega)
    (fun a ha => by have := hmiss a ha; omega)
  have hbsize := half_size B hb
  change k ≤ 2*b at hbsize
  exact result _ _ _ _ hleft hbad hd (by omega)

/-- A restricted sumset of two sign-covering subsets of the cyclic group has
    density at least three fifths if at most one in 10000 of all pairs is erased. -/
theorem sign_cover_restricted_sumset {k : Nat} (A B : Fin k → Bool)
    (keep : Fin k → Fin k → Bool) (ha : ∀ x, A x ∨ A (-x)) (hb : ∀ x, B x ∨ B (-x))
    (budget : 10000*((List.finRange k).map (fun a =>
      (List.finRange k).countP (fun b => A a && B b && !keep a b))).sum ≤ k*k) :
    3*k ≤ 5*(List.finRange k).countP (fun t =>
      (List.finRange k).any (fun a => A a && B (rightSummand t a) && keep a (rightSummand t a))) := by
  exact sign_growth (L:=100) (by decide) (by intro; intros; omega) (by intro; intros; omega) A B keep ha hb budget

/-- A restricted sumset of two sign-covering subsets of the cyclic group has
    density at least 320/629 if at most one in 148 of all pairs is erased. -/
theorem sign_cover_restricted_sumset_148 {k : Nat} (A B : Fin k → Bool)
    (keep : Fin k → Fin k → Bool) (ha : ∀ x, A x ∨ A (-x)) (hb : ∀ x, B x ∨ B (-x))
    (budget : 148*((List.finRange k).map (fun a =>
      (List.finRange k).countP (fun b => A a && B b && !keep a b))).sum ≤ k*k) :
    320*k ≤ 629*(List.finRange k).countP (fun t =>
      (List.finRange k).any (fun a => A a && B (rightSummand t a) && keep a (rightSummand t a))) := by
  exact sign_growth (L:=34) (by decide) (by intro; intros; omega) (by intro; intros; omega) A B keep ha hb budget

/-- A row-wise deletion estimate obtained by counting edges within the surviving
and missing parts of the unblocked left set. -/
theorem sign_cover_row_bound {k g h : Nat} (A B blocked : Fin k → Bool)
    (keep : Fin k → Fin k → Bool) (ha : ∀ x, A x ∨ A (-x)) (hb : ∀ x, B x ∨ B (-x))
    (hg : (List.finRange k).countP blocked ≤ g)
    (hh : ∀ a, blocked a=false → (List.finRange k).countP (fun b => A a && B b && !keep a b) ≤ h)
    (hn : 2*g+4*h < k) :
    3*k ≤ 4*(List.finRange k).countP (fun t =>
      (List.finRange k).any (fun a => A a && B (rightSummand t a) && keep a (rightSummand t a)))+2*g+8*h := by
  let r := List.finRange k
  let edge := fun a b : Fin k => B (rightSummand b a)
  let Y := fun t => r.any (fun a => A a && edge a t && keep a (rightSummand t a))
  let b := r.countP B
  let y := r.countP Y
  change 3*k ≤ 4*y+2*g+8*h
  have cover (a t : Fin k) : edge a t ∨ edge t a := by
    have := hb (rightSummand t a); rwa [← diff_neg a t] at this
  have out (a : Fin k) : r.countP (edge a) = b := translate_count B a
  have inc (a : Fin k) : r.countP (fun t => edge t a) = b := indegree B a
  have htie (a : Fin k) : r.countP (fun t => edge a t && edge t a)+k=2*b := by
    have hh := count_union r (edge a) (fun t => edge t a)
    have hu : r.countP (fun t => edge a t || edge t a)=k :=
      (List.countP_eq_length.mpr (fun t _ => by simpa using cover a t)).trans List.length_finRange
    rw [hu,out,inc] at hh; omega
  let loss := fun a : Fin k => r.countP (fun t => edge a t && !Y t)
  let left := r.filter A
  let rejected := fun a b => A a && B b && !keep a b
  have hrow (a) (hA : A a) : loss a ≤ r.countP (rejected a) := by
    have hp := range_perm (fun t => rightSummand t a) (cyclicAdd a) (forth a) (back a)
    have hh := hp.countP_congr (p:=rejected a) (p':=rejected a) (fun _ _ => rfl)
    simp only [List.countP_map,Function.comp_def] at hh
    rw [←hh]
    apply count_mono
    intro t _ ht
    have he : edge a t := by cases hv : edge a t <;> simp_all
    have hy : Y t = false := by cases hv : Y t <;> simp_all
    have hkeep : keep a (rightSummand t a)=false := by
      cases h : keep a (rightSummand t a)
      · rfl
      · have hY : Y t := List.any_eq_true.mpr ⟨a,List.mem_finRange _,by simp [hA,he,h]⟩
        rw [hY] at hy; contradiction
    simp [rejected,hA,show B (rightSummand t a)=true from he,hkeep]
  let G := left.filter (fun a => !blocked a)
  let C := G.filter Y
  let Z := G.filter (fun a => !Y a)
  have hnG : k ≤ 2*G.length+2*g := by
    have hl : k ≤ 2*left.length := by simpa [left,List.countP_eq_length_filter] using half_size A ha
    have hc := count_complement left blocked
    have hle : left.countP blocked ≤ r.countP blocked := count_filter_le r A blocked
    change r.countP blocked ≤ g at hg
    rw [List.countP_eq_length_filter (p:=fun a => !blocked a)] at hc
    change _ + G.length = _ at hc
    omega
  have hl (a) (hmem : a ∈ G) : loss a ≤ h := by
    obtain ⟨hleft,hb'⟩ := List.mem_filter.mp hmem
    exact Nat.le_trans (hrow a (List.mem_filter.mp hleft).2) (hh a (by simpa using hb'))
  have hZ : Z.length ≤ 2*h := by
    by_cases hz : Z=[]
    · simp [hz]
    obtain ⟨a,ham,hd⟩ := dense_row (l:=Z) hz cover
    have hu : Z.countP (edge a) ≤ loss a := by
      simp only [Z,List.countP_filter]
      exact Nat.le_trans (count_filter_le left _ _) (by
        simpa [loss,Bool.and_comm] using count_filter_le r A (fun t => !Y t && edge a t))
    have := hl a (List.mem_filter.mp ham).1
    omega
  have hsplit : C.length+Z.length=G.length := by
    simpa [C,Z,List.countP_eq_length_filter] using count_complement G Y
  have hp : 0 < C.length := by omega
  have hm (a) (hmem : a ∈ C) : C.countP (fun t => !edge a t)+b ≤ y+h := by
    have he : C.countP (fun t => !edge a t) ≤ r.countP (fun t => Y t && !edge a t) := by
      simp only [C,List.countP_filter]
      exact Nat.le_trans (count_filter_le left _ _) (by simpa only [Bool.and_comm] using count_filter_le r A (fun t => Y t && !edge a t))
    have hl' := hl a (List.mem_filter.mp hmem).1
    have eq (l : List (Fin k)) : l.countP (fun t => Y t && !edge a t)+l.countP (edge a) =
        l.countP Y+l.countP (fun t => edge a t && !Y t) := by
      induction l with
      | nil => simp
      | cons t ts ih => cases h₁ : Y t <;> cases h₂ : edge a t <;> simp [h₁,h₂] <;> omega
    have := eq r
    rw [out] at this
    change _ + b = y + loss a at this
    omega
  have hcap : b ≤ y+h := by
    cases he : C with
    | nil => simp [he] at hp
    | cons a t => have := hm a (by simp [he]); omega
  have hC := induced_bound C edge (2*b-k) (y+h-b) hp
    (fun a _ => by
      let f := fun t => edge a t && edge t a
      have hu : C.countP f ≤ r.countP f := Nat.le_trans (count_filter_le G _ f)
        (Nat.le_trans (count_filter_le left _ f) (count_filter_le r A f))
      have := htie a; dsimp [f] at hu; omega)
    (fun a ham => by have := hm a ham; omega)
  have hbk := half_size B hb
  change k ≤ 2*b at hbk
  omega

/-- List each pattern at every possible cyclic starting position. -/
def translates {n : Nat} (patterns : List (Fin n → Bool)) : List (Fin n → Bool) :=
  patterns.flatMap (fun pat => (List.finRange n).map (fun start t => pat (rightSummand t start)))

/-- A local lower bound for the cyclic translates of uniform patterns implies MMS. -/
theorem mms_of_cyclic_patterns {n k : Nat} (patterns : List (Fin n → Bool))
    (hk : 0 < k) (hkn : k ≤ n) (hp : 0 < patterns.length)
    (hu : ∀ pat ∈ patterns, (List.finRange n).countP pat=k)
    (hl : ∀ w : Fin n → Int, 0 ≤ ((List.finRange n).map w).sum →
      k*patterns.length ≤ ((translates patterns).filter (fun e =>
        decide (0 ≤ ((List.finRange n).map (fun t => if e t then w t else 0)).sum))).length) :
    MMSHolds n k := by
  have hreg (a : Fin n) : (translates patterns).countP (fun e => e a)=k*patterns.length := by
    clear hl hp
    induction patterns with
    | nil => simp [translates]
    | cons pat pats ih =>
      have hw := hu pat (by simp)
      have h' := ih (fun f hf => hu f (by simp [hf]))
      simp only [translates,List.flatMap_cons,List.countP_append,List.countP_map,Function.comp_def,
        indegree,hw,List.length_cons,Nat.mul_add,Nat.mul_one] at *
      omega
  rw [← List.length_finRange (n:=n)]
  apply mms_of_regular_hypergraph (List.finRange n) (translates patterns) k (k*patterns.length)
    (List.nodup_finRange _) hk (by simpa using hkn) (Nat.mul_pos hk hp) _ (fun a _ => hreg a) hl
  intro e he
  obtain ⟨pat,hp,start,_,rfl⟩ := (by simpa [translates] using he :
    ∃ pat ∈ patterns, ∃ start ∈ List.finRange n, (fun t => pat (rightSummand t start))=e)
  exact (translate_count pat start).trans (hu pat hp)

/-- Reindex the mass of one translated pattern by offsets from its start. -/
theorem translate_weight {n : Nat} (pat : Fin n → Bool) (start : Fin n) (w : Fin n → Int) :
    ((List.finRange n).map (fun t => if pat (rightSummand t start) then w t else 0)).sum =
    ((List.finRange n).map (fun t => if pat t then w (start+t) else 0)).sum := by
  have hp := range_perm (cyclicAdd start) (fun t => rightSummand t start) (back start) (forth start)
  have he (t : Fin n) : cyclicAdd start t=start+t := by
    apply Fin.ext
    rw [Fin.val_add]
    dsimp [cyclicAdd]; split
    · exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have hh := int_sum_perm (hp.map (fun t => if pat (rightSummand t start) then w t else 0))
  have hb (t : Fin n) : rightSummand (start+t) start=t := he t ▸ back start t
  simpa only [List.map_map,Function.comp_def,he,hb] using hh.symm

end MMSConjecture.CyclicSumset
