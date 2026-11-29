import RamseyMult.Four

namespace RamseyMult.Cayley
open ErdosC89b (finSum finSum_congr finSum_const finSum_involution)
open Four (prod6 homK4)

def row (m : Nat) (w : Nat → Nat → Nat) (a b : Nat) :=
  finSum m fun c => finSum m fun d => prod6 w a b c d

def rooted (m : Nat) (w : Nat → Nat → Nat) (a : Nat) :=
  finSum m fun b => row m w a b

/-- Relabel the three free vertices by an involution that takes the root to zero. -/
theorem hom_pinned (m : Nat) (w : Nat → Nat → Nat) (t : Nat → Nat → Nat)
    (bound : ∀ a < m, ∀ x < m, t a x < m)
    (inv : ∀ a < m, ∀ x < m, t a (t a x) = x)
    (zero : ∀ a < m, t a a = 0)
    (pres : ∀ a < m, ∀ x < m, ∀ y < m, w (t a x) (t a y) = w x y) :
    homK4 m w = m * rooted m w 0 := by
  unfold homK4
  rw [← finSum_const]
  apply finSum_congr; intro a ha
  unfold rooted row
  have reindex := finSum_involution m (t a) (bound a ha) (inv a ha)
  rw [← reindex (fun b => finSum m fun c => finSum m fun d => prod6 w 0 b c d)]
  apply finSum_congr; intro b hb
  rw [← reindex (fun c => finSum m fun d => prod6 w 0 (t a b) c d)]
  apply finSum_congr; intro c hc
  rw [← reindex (fun d => prod6 w 0 (t a b) (t a c) d)]
  apply finSum_congr; intro d hd
  unfold prod6
  rw [← zero a ha, pres a ha a ha b hb, pres a ha a ha c hc, pres a ha a ha d hd,
    pres a ha b hb c hc, pres a ha b hb d hd, pres a ha c hc d hd]

-- The compact two-parameter Clebsch construction of Van Seters and Jothimani.
def entry (same : Bool) (z : Nat) : Nat :=
  let x := z % 16
  let inside := x == 0 || x == 1 || x == 2 || x == 4 || x == 8 || x == 15
  let outside := if inside then 0 else 41
  if z / 16 % 2 != 0 then
    if same then (if inside then 32 else 0) else outside
  else if same then
    if z / 32 == 0 then outside else if x == 0 then 22 else if inside then 41 else 0
  else if z / 32 == 0 then (if inside then 41 else 0) else outside

def weight (x y : Nat) := entry (x / 64 == y / 64) ((x % 64) ^^^ (y % 64))
def blue (x y : Nat) := 41 - weight x y

private def swap (a x : Nat) := if x = 0 then a else if x = a then 0 else x
private theorem swap_twice (a x : Nat) : swap a (swap a x) = x := by
  unfold swap; split <;> split <;> simp_all
private theorem swap_eq (a x y : Nat) : (swap a x == swap a y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => by simpa only [swap_twice] using congrArg (swap a) h, congrArg _⟩
private def tr (a x : Nat) := swap (a / 64) (x / 64) * 64 + (a % 64 ^^^ x % 64)
private theorem low (a x : Nat) : (a % 64 ^^^ x % 64) < 64 :=
  Nat.xor_lt_two_pow (n := 6) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
private theorem high_tr (a x : Nat) : tr a x / 64 = swap (a / 64) (x / 64) := by
  unfold tr; have := low a x; omega
private theorem low_tr (a x : Nat) : tr a x % 64 = (a % 64 ^^^ x % 64) := by
  unfold tr; have := low a x; omega
private theorem tr_inv (a x : Nat) : tr a (tr a x) = x := by
  change swap (a / 64) (tr a x / 64) * 64 + (a % 64 ^^^ (tr a x % 64)) = x
  rw [high_tr, low_tr, swap_twice, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]; omega
private theorem tr_zero (a : Nat) : tr a a = 0 := by simp [tr,swap]; split <;> omega
private theorem tr_lt (a x : Nat) (ha : a < 192) (hx : x < 192) : tr a x < 192 := by
  unfold tr swap; have := low a x; split <;> first | omega | split <;> omega
private theorem pres (a x y : Nat) : weight (tr a x) (tr a y) = weight x y := by
  unfold weight
  rw [high_tr, high_tr, low_tr, low_tr, swap_eq]
  congr 1
  rw [Nat.xor_comm (a % 64) (x % 64), Nat.xor_assoc, ← Nat.xor_assoc (a % 64) (a % 64), Nat.xor_self, Nat.zero_xor]

theorem clebsch_pinned (w : Nat → Nat → Nat)
    (hw : ∀ a x y, w (tr a x) (tr a y) = w x y) :
    homK4 192 w = 192 * rooted 192 w 0 :=
  hom_pinned _ _ tr (fun a ha x hx => tr_lt a x ha hx) (fun a _ x _ => tr_inv a x)
    (fun a _ => tr_zero a) (fun a _ x _ y _ => hw a x y)

theorem red_pinned : homK4 192 weight = 192 * rooted 192 weight 0 := clebsch_pinned weight pres
theorem blue_pinned : homK4 192 blue = 192 * rooted 192 blue 0 := clebsch_pinned blue (fun a x y => by simp [blue, pres])
def common (w : Nat → Nat → Nat) (b c : Nat) :=
  finSum 192 fun d => w 0 d * w b d * w c d

def fastRow (w : Nat → Nat → Nat) (b : Nat) :=
  if w 0 b = 0 then 0 else w 0 b * finSum 192 fun c =>
    if w 0 c = 0 || w b c = 0 then 0 else w 0 c * w b c * common w b c

theorem fastRow_eq (w : Nat → Nat → Nat) (b : Nat) : row 192 w 0 b = fastRow w b := by
  unfold row fastRow
  split
  · rename_i h
    simp [prod6, h, ErdosC89b.finSum_zero]
  · rw [← ErdosC89b.finSum_mul_left]
    apply finSum_congr; intro c _
    split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h|h <;> simp [prod6,h,ErdosC89b.finSum_zero]
    · unfold common
      rw [← ErdosC89b.finSum_mul_left, ← ErdosC89b.finSum_mul_left]
      apply finSum_congr; intro d _; unfold prod6; ac_rfl


/-- Permutations of the five closed-neighborhood generators preserve the Clebsch graph. -/
private def permTable : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15], [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15], [0, 4, 2, 6, 1, 5, 3, 7, 8, 12, 10, 14, 9, 13, 11, 15], [0, 8, 15, 7, 4, 12, 11, 3, 1, 9, 14, 6, 5, 13, 10, 2], [0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15], [0, 1, 8, 9, 4, 5, 12, 13, 2, 3, 10, 11, 6, 7, 14, 15], [0, 8, 2, 10, 4, 12, 6, 14, 1, 9, 3, 11, 5, 13, 7, 15], [0, 4, 15, 11, 1, 5, 14, 10, 8, 12, 7, 3, 9, 13, 6, 2], [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15], [0, 15, 2, 13, 4, 11, 6, 9, 8, 7, 10, 5, 12, 3, 14, 1], [0, 1, 15, 14, 4, 5, 11, 10, 8, 9, 7, 6, 12, 13, 3, 2], [0, 15, 2, 13, 4, 11, 6, 9, 8, 7, 10, 5, 12, 3, 14, 1]]
private def perm (key x : Nat) := (permTable[key % 16]?.getD [])[x % 16]?.getD 0
private def sh (k h : Nat) := if k = 2 then (if h = 1 then 2 else if h = 2 then 1 else h) else h
private def relabel (b x : Nat) := sh (b/64) (x/64) * 64 + x % 64 / 16 * 16 + perm b x
private theorem perm_lt' : ∀ b x : Fin 16, perm b x < 16 := by decide
private theorem perm_lt (b x : Nat) : perm b x < 16 := by
  simpa [perm,Nat.mod_mod] using perm_lt' ⟨b%16,by omega⟩ ⟨x%16,by omega⟩
private theorem perm_inv' : ∀ b x : Fin 16, perm b (perm b x) = x.val := by decide
private theorem perm_inv (b x : Nat) : perm b (perm b x) = x % 16 := by
  simpa [perm,Nat.mod_mod] using perm_inv' ⟨b%16,by omega⟩ ⟨x%16,by omega⟩
private theorem sh_inv (k h : Nat) : sh k (sh k h) = h := by
  by_cases hk : k=2 <;> by_cases h1 : h=1 <;> by_cases h2 : h=2 <;> simp_all [sh]
private theorem high_relabel (b x : Nat) : relabel b x /64 = sh (b/64) (x/64) := by
  unfold relabel; have := perm_lt b x; omega
private theorem middle_relabel (b x : Nat) : relabel b x %64 /16 = x%64/16 := by
  unfold relabel; have := perm_lt b x; omega
private theorem low_relabel (b x : Nat) : relabel b x %16 = perm b x := by
  unfold relabel; have := perm_lt b x; omega
private theorem relabel_inv (b x : Nat) : relabel b (relabel b x) = x := by
  change sh _ (relabel b x /64) * 64 + relabel b x %64 /16 *16 + perm b (relabel b x) = _
  have h : perm b (relabel b x) = perm b (perm b x) := by
    change (permTable[b%16]?.getD [])[relabel b x % 16]?.getD 0 = (permTable[b%16]?.getD [])[(perm b x)%16]?.getD 0
    rw [low_relabel, Nat.mod_eq_of_lt (perm_lt b x)]
  rw [h,perm_inv,high_relabel,middle_relabel,sh_inv]; omega
private theorem relabel_lt (b x : Nat) (hx : x<192) : relabel b x <192 := by
  have hh := high_relabel b x
  unfold sh at hh; split at hh <;> repeat' first | split at hh | omega
private theorem zero_relabel (b : Nat) : relabel b 0 = 0 := by
  have h : ∀ a : Fin 16, perm a 0 = 0 := by decide
  have h0 := h ⟨b%16,by omega⟩
  simp only [perm, Nat.mod_mod] at h0
  simp [relabel, sh, perm, h0]
private theorem table_pres : ∀ k : Fin 16, ∀ x y : Fin 64, ∀ same : Bool,
    entry same ((x.val/16*16 + perm k x) ^^^ (y.val/16*16 + perm k y)) =
    entry same (x.val ^^^ y.val) := by decide +kernel
private theorem weight_pres (b x y : Nat) : weight (relabel b x) (relabel b y) = weight x y := by
  have hs : (sh (b/64) (x/64) == sh (b/64) (y/64)) = (x/64 == y/64) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by simpa only [sh_inv] using congrArg (sh (b/64)) h, congrArg _⟩
  have hm (z : Nat) : relabel b z %64 = z%64/16*16 + perm b z := by
    have := middle_relabel b z; have := low_relabel b z; omega
  unfold weight; rw [high_relabel, high_relabel,hs,hm,hm]
  have h := table_pres ⟨b%16,by omega⟩ ⟨x%64,by omega⟩ ⟨y%64,by omega⟩ (x/64 == y/64)
  simpa only [perm, Nat.mod_mod, show x%64%16 = x%16 by omega,
    show y%64%16 = y%16 by omega] using h

def canonical (b : Nat) := relabel b b

theorem row_canonical (w : Nat → Nat → Nat)
    (hw : ∀ b x y, w (relabel b x) (relabel b y) = w x y) (b : Nat) :
    row 192 w 0 b = fastRow w (canonical b) := by
  rw [← fastRow_eq]; unfold row canonical
  have reindex := finSum_involution 192 (relabel b) (fun x hx => relabel_lt b x hx)
    (fun x _ => relabel_inv b x)
  rw [← reindex (fun c => finSum 192 fun d => prod6 w 0 (relabel b b) c d)]
  apply finSum_congr; intro c hc
  rw [← reindex (fun d => prod6 w 0 (relabel b b) (relabel b c) d)]
  apply finSum_congr; intro d hd
  unfold prod6
  have h (u : Nat) : w 0 (relabel b u) = w 0 u := by simpa only [zero_relabel] using hw b 0 u
  rw [h,h,h,hw,hw,hw]

theorem row_red (b : Nat) : row 192 weight 0 b = fastRow weight (canonical b) :=
  row_canonical weight weight_pres b
theorem row_blue (b : Nat) : row 192 blue 0 b = fastRow blue (canonical b) :=
  row_canonical blue (fun b x y => by simp [blue,weight_pres]) b

end RamseyMult.Cayley
