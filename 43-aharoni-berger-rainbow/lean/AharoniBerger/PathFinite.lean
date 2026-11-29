import AharoniBerger.Global

namespace AharoniBerger.LatinSix

/-- The `i`th of the five positions when position `c` is omitted. -/
def skip (c i : Fin 4) : Fin 5 :=
  ⟨if i.val < c.val then i.val else i.val + 1, by split <;> omega⟩

private def fourDifferent {α : Type} [DecidableEq α] (a b c d : α) : Bool :=
  decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)

private abbrev Tuple := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def pick (t : Tuple) : Fin 4 → Fin 4 :=
  Fin.cases t.1 (Fin.cases t.2.1 (Fin.cases t.2.2.1 (fun _ => t.2.2.2)))

private def candidates : List Tuple := [
  (0,0,2,2), (0,0,2,3), (0,0,3,2), (0,1,0,3), (0,1,2,0), (0,1,2,3),
  (0,1,3,0), (0,2,0,2), (0,2,0,3), (0,2,3,0), (0,2,3,2), (0,3,0,2),
  (0,3,2,0), (0,3,2,2), (1,0,1,3), (1,0,2,1), (1,0,2,3), (1,0,3,1),
  (1,2,0,1), (1,2,0,3), (1,2,1,0), (1,2,1,3), (1,2,3,0), (1,2,3,1),
  (1,3,0,1), (1,3,1,0), (1,3,2,0), (1,3,2,1), (2,0,1,2), (2,0,1,3),
  (2,0,3,1), (2,0,3,2), (2,1,0,1), (2,1,0,3), (2,1,1,0), (2,1,1,3),
  (2,1,3,0), (2,1,3,1), (2,3,0,1), (2,3,0,2), (2,3,1,0), (2,3,1,2),
  (3,0,1,2), (3,0,2,1), (3,0,2,2), (3,1,0,1), (3,1,1,0), (3,1,2,0),
  (3,1,2,1), (3,2,0,1), (3,2,0,2), (3,2,1,0), (3,2,1,2)]

private theorem candidates_left : ∀ t ∈ candidates, Function.Injective (fun c => skip c (pick t c)) := by
  have h : candidates.all (fun t => decide (∀ i j : Fin 4,
      skip i (pick t i) = skip j (pick t j) → i = j)) := by decide
  intro t ht i j
  exact (of_decide_eq_true ((List.all_eq_true.mp h) t ht)) i j

private abbrev Row := Fin 5 × Fin 5 × Fin 5 × Fin 5

private def atCol (r : Row) : Fin 4 → Fin 5 :=
  Fin.cases r.1 (Fin.cases r.2.1 (Fin.cases r.2.2.1 (fun _ => r.2.2.2)))

private def rows (c : Fin 4) : List Row :=
  if c = 0 then [
    (1,2,3,4), (1,2,4,3), (1,3,2,4), (1,3,4,2), (1,4,2,3), (1,4,3,2),
    (2,1,3,4), (2,1,4,3), (2,3,1,4), (2,3,4,1), (2,4,1,3), (2,4,3,1),
    (3,1,2,4), (3,1,4,2), (3,2,1,4), (3,2,4,1), (3,4,1,2), (3,4,2,1),
    (4,1,2,3), (4,1,3,2), (4,2,1,3), (4,2,3,1), (4,3,1,2), (4,3,2,1)]
  else if c = 1 then [
    (0,2,3,4), (0,2,4,3), (0,3,2,4), (0,3,4,2), (0,4,2,3), (0,4,3,2),
    (2,0,3,4), (2,0,4,3), (2,3,0,4), (2,3,4,0), (2,4,0,3), (2,4,3,0),
    (3,0,2,4), (3,0,4,2), (3,2,0,4), (3,2,4,0), (3,4,0,2), (3,4,2,0),
    (4,0,2,3), (4,0,3,2), (4,2,0,3), (4,2,3,0), (4,3,0,2), (4,3,2,0)]
  else if c = 2 then [
    (0,1,3,4), (0,1,4,3), (0,3,1,4), (0,3,4,1), (0,4,1,3), (0,4,3,1),
    (1,0,3,4), (1,0,4,3), (1,3,0,4), (1,3,4,0), (1,4,0,3), (1,4,3,0),
    (3,0,1,4), (3,0,4,1), (3,1,0,4), (3,1,4,0), (3,4,0,1), (3,4,1,0),
    (4,0,1,3), (4,0,3,1), (4,1,0,3), (4,1,3,0), (4,3,0,1), (4,3,1,0)]
  else [
    (0,1,2,4), (0,1,4,2), (0,2,1,4), (0,2,4,1), (0,4,1,2), (0,4,2,1),
    (1,0,2,4), (1,0,4,2), (1,2,0,4), (1,2,4,0), (1,4,0,2), (1,4,2,0),
    (2,0,1,4), (2,0,4,1), (2,1,0,4), (2,1,4,0), (2,4,0,1), (2,4,1,0),
    (4,0,1,2), (4,0,2,1), (4,1,0,2), (4,1,2,0), (4,2,0,1), (4,2,1,0)]

private theorem rows_cover : ∀ (c : Fin 4) (a b e d : Fin 5),
    a ≠ c.castSucc → b ≠ c.castSucc → e ≠ c.castSucc → d ≠ c.castSucc →
    fourDifferent a b e d → (a,b,e,d) ∈ rows c := by decide

private def wins (a b e d : Row) (t : Tuple) : Bool :=
  fourDifferent (atCol a t.1) (atCol b t.2.1) (atCol e t.2.2.1) (atCol d t.2.2.2)


-- A bit records one of the 576 choices for the final two permutations.
private def fullMask : Nat := 2 ^ 576 - 1
private def bit (i j : Fin 24) : Nat := i.val * 24 + j.val
private def perm (c : Fin 4) (i : Fin 24) := (rows c)[i.val]!

-- Each entry marks the pairs of permutations in which row C takes the given value.
private def maskCTable : Array (Array Nat) := #[
  #[
    0xffffffffffffffffffffffffffffffffffff,
    0xffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000,
    0x0,
    0xffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000,
    0xffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
  #[
    0xffffffffffff000000000000000000000000ffffffffffff000000000000000000000000ffffffffffff000000000000000000000000000000000000,
    0xffffffffffff000000000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff,
    0x0,
    0xffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000000000000000000000000ffffffffffff000000000000,
    0xffffffffffff000000000000000000000000ffffffffffff000000000000000000000000ffffffffffff000000000000000000000000],
  #[
    0xffffff000000ffffff000000000000000000ffffff000000ffffff000000000000000000ffffff000000ffffff000000000000000000000000000000000000000000000000,
    0xffffff000000000000000000000000ffffffffffff000000000000000000000000ffffff000000000000000000000000000000000000000000ffffff000000ffffff000000000000,
    0x0,
    0xffffff000000ffffff000000000000000000000000000000000000000000ffffff000000000000000000000000ffffffffffff000000000000000000000000ffffff,
    0xffffff000000ffffff000000000000000000ffffff000000ffffff000000000000000000ffffff000000ffffff000000],
  #[
    0xffffff000000ffffff000000000000000000ffffff000000ffffff000000000000000000ffffff000000ffffff000000000000000000000000000000000000000000000000000000,
    0xffffff000000000000ffffff000000000000ffffff000000000000ffffff000000000000000000000000000000000000000000ffffff000000ffffff000000000000000000,
    0x0,
    0xffffff000000ffffff000000000000000000000000000000000000000000ffffff000000000000ffffff000000000000ffffff000000000000ffffff000000,
    0xffffff000000ffffff000000000000000000ffffff000000ffffff000000000000000000ffffff000000ffffff]]
private def maskC (k : Fin 4) (v : Fin 5) := maskCTable[k.val]![v.val]!

-- The corresponding value masks for row D.
private def maskDTable : Array (Array Nat) := #[
  #[
    0x3f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f,
    0xfc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0,
    0x3f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f00003f000,
    0x0,
    0xfc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000fc0000],
  #[
    0xc30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c00c30c0,
    0x30c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c00330c003,
    0xc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030cc0030c,
    0x0,
    0x30c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30030c30],
  #[
    0x514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500514500,
    0x861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014861014,
    0x280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861280861,
    0x0,
    0xa28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a],
  #[
    0xa28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00a28a00,
    0x492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028492028,
    0x140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492140492,
    0x0,
    0x5145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145005145]]
private def maskD (k : Fin 4) (v : Fin 5) := maskDTable[k.val]![v.val]!

-- Pairs in which the two selected columns of rows C and D have equal values.
private def equalMaskTable : Array (Array Nat) := #[
  #[
    0xfc0000fc0000fc0000fc0000fc0000fc0000000000000000000000000000000000000000000fc0000fc0000fc0000fc0000fc0000fc000003f00003f00003f00003f00003f00003f,
    0x30c30030c30030c30030c30030c30030c3000000000000000000000000000000000000030c00330c00330c00330c00330c00330c0030c30c00c30c00c30c00c30c00c30c00c30c0,
    0xa28a00a28a00a28a00a28a00a28a00a28a000000000000000000000000000000000000861014861014861014861014861014861014514500514500514500514500514500514500,
    0x5145005145005145005145005145005145000000000000000000000000000000000000492028492028492028492028492028492028a28a00a28a00a28a00a28a00a28a00a28a00],
  #[
    0xfc0000fc000003f00003ffc0000fc0000000fc0000fc000003f00003ffc0000fc000000000000000000003f00003ffc0000fc0000000000000000000fc0000fc0,
    0x30c00330c0030c30c00c30c0030c30030c3030c00330c0030c30c00c30c0030c30030c300000000000000c30c00c30c0030c30030c3000000000000030c00330c003,
    0x86101486101451450051450000a28a00a28a86101486101451450051450000a28a00a28a00000000000051450051450000a28a00a28a000000000000861014861014,
    0x492028492028a28a00a28a00005145005145492028492028a28a00a28a00005145005145000000000000a28a00a28a00005145005145000000000000492028492028],
  #[
    0xfc000003f00000000003f000000000fc0000fc000003ffc000000003ffc0000000fc000000000003ffc000000003ffc0000000000000000000fc0fc0000000fc0fc0000000000,
    0x30c0030c30c00000000c30c000000030c00330c0030c30c0030c300c30c0030c3030c0030000000c30c0030c300c30c0030c3000000000000030c003030c3030c003030c30000000,
    0x86101451450000000051450000000086101486101451450000a28a51450000a28a86101400000051450000a28a51450000a28a00000000000086101400a28a86101400a28a000000,
    0x492028a28a00000000a28a00000000492028492028a28a00005145a28a00005145492028000000a28a00005145a28a00005145000000000000492028005145492028005145000000],
  #[
    0x3f000fc000003f000000000fc000000000003f000fc000003ffc0000000fc0fc000000003f00000000003ffc0000000000fc0000000fc0000000000fc0fc0000000000fc0000,
    0xc30c030c0030c30c000000030c0030000000c30c030c0030c30c0030c3030c003030c300c30c00000000c30c0030c30000000030c3030c00300000030c003030c30000000030c30,
    0x51450086101451450000000086101400000051450086101451450000a28a86101400a28a51450000000051450000a28a00000000a28a86101400000086101400a28a00000000a28a,
    0xa28a00492028a28a00000000492028000000a28a00492028a28a00005145492028005145a28a00000000a28a00005145000000005145492028000000492028005145000000005145]]
private def equalMask (k : Fin 4) (v : Fin 4) := equalMaskTable[k.val]![v.val]!

private theorem maskC_hit : ∀ (i j : Fin 24) (k : Fin 4),
    (maskC k (atCol (perm 2 i) k)).testBit (bit i j) := by decide +kernel

private theorem maskD_hit : ∀ (i j : Fin 24) (k : Fin 4),
    (maskD k (atCol (perm 3 j) k)).testBit (bit i j) := by decide +kernel

private theorem equal_hit : ∀ (i j : Fin 24) (k l : Fin 4),
    atCol (perm 2 i) k = atCol (perm 3 j) l → (equalMask k l).testBit (bit i j) := by
  decide +kernel

private def cover (a b : Row) (t : Tuple) : Nat :=
  let u := atCol a t.1
  let v := atCol b t.2.1
  let k := t.2.2.1
  let l := t.2.2.2
  if u = v then 0 else fullMask ^^^
    (maskC k u ||| maskC k v ||| maskD l u ||| maskD l v ||| equalMask k l)

private theorem full_bit (i j : Fin 24) : fullMask.testBit (bit i j) = true := by
  simp only [fullMask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, bit]
  omega

private theorem cover_sound {a b : Row} {i j : Fin 24} {t : Tuple}
    (h : (cover a b t).testBit (bit i j)) : wins a b (perm 2 i) (perm 3 j) t := by
  simp only [cover] at h
  split at h
  · simp at h
  next hn =>
    simp only [Nat.testBit_xor, Nat.testBit_or, full_bit] at h
    have hc := maskC_hit i j t.2.2.1
    have hd := maskD_hit i j t.2.2.2
    have he := equal_hit i j t.2.2.1 t.2.2.2
    simp only [wins, fourDifferent, decide_eq_true_eq]
    simp at h
    grind only

private def covers (a b : Row) (ts : List Tuple) : Nat :=
  ts.foldr (fun t z => cover a b t ||| z) 0

private theorem covers_sound {a b : Row} {i j : Fin 24} {ts : List Tuple}
    (h : (covers a b ts).testBit (bit i j)) : ∃ t ∈ ts, wins a b (perm 2 i) (perm 3 j) t := by
  induction ts with
  | nil => simp [covers] at h
  | cons t ts ih =>
    change (cover a b t ||| covers a b ts).testBit _ = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ht | ht
    · exact ⟨t, List.mem_cons_self, cover_sound ht⟩
    · obtain ⟨w,hw,good⟩ := ih ht
      exact ⟨w,List.mem_cons_of_mem _ hw,good⟩

set_option maxHeartbeats 0 in
private theorem find_win : (rows 0).all (fun a => (rows 1).all (fun b =>
    covers a b candidates == fullMask)) := by decide +kernel

private theorem as_perm {c : Fin 4} {r : Row} (hr : r ∈ rows c) : ∃ i, perm c i = r := by
  have len : ∀ c, (rows c).length = 24 := by decide
  obtain ⟨i,hi,h⟩ := List.getElem_of_mem hr
  refine ⟨⟨i, by simpa [len] using hi⟩, ?_⟩
  change (rows c)[i]! = r
  rw [getElem!_pos (rows c) i hi]
  exact h

private theorem same_at {f : Fin 4 → Fin 5}
    (h : fourDifferent (f 0) (f 1) (f 2) (f 3)) : Function.Injective f := by
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  simp only [fourDifferent, decide_eq_true_eq] at h
  intro a b eq
  rcases cases4 a with rfl | rfl | rfl | rfl <;>
    rcases cases4 b with rfl | rfl | rfl | rfl <;> grind only

/-- Four matchings on a five-by-five board, each missing the left and right
position of its own color, have a rainbow even when edges of different colors coincide. -/
theorem four_holes (p : Fin 4 → Fin 4 → Fin 5)
    (hi : ∀ c, Function.Injective (p c)) (hole : ∀ c i, p c i ≠ c.castSucc) :
    ∃ s : Fin 4 → Fin 4, Function.Injective (fun c => skip c (s c)) ∧
      Function.Injective (fun c => p c (s c)) := by
  let row (c : Fin 4) : Row := (p c 0, p c 1, p c 2, p c 3)
  have mem c : row c ∈ rows c := rows_cover c _ _ _ _ (hole c 0) (hole c 1)
    (hole c 2) (hole c 3) (by simp [fourDifferent, (hi c).eq_iff])
  have h := eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp find_win _ (mem 0)) _ (mem 1))
  obtain ⟨i, hi⟩ := as_perm (mem 2)
  obtain ⟨j, hj⟩ := as_perm (mem 3)
  obtain ⟨t, ht, hw⟩ := covers_sound (a := row 0) (b := row 1) (i := i) (j := j)
    (ts := candidates) (by rw [h]; exact full_bit i j)
  rw [hi,hj] at hw
  have read_row c i : atCol (row c) i = p c i := by
    have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases4 i with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨pick t, candidates_left t ht, same_at ?_⟩
  change fourDifferent (p 0 t.1) (p 1 t.2.1) (p 2 t.2.2.1) (p 3 t.2.2.2) = true
  simpa only [wins, read_row] using hw

private theorem append_inj {n : Nat} {α : Type} (f : Fin n → α) (x : α)
    (hf : Function.Injective f) (hx : ∀ i, x ≠ f i) : Function.Injective (Fin.lastCases x f) := by
  intro a b
  refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
  · simp
  · simp [hx]
  · simp [fun i => Ne.symm (hx i)]
  · exact fun he => congrArg Fin.castSucc (hf (by simpa only [Fin.lastCases_castSucc] using he))

private theorem onto {n : Nat} (f : Fin n → Fin n)
    (hf : Function.Injective f) (x : Fin n) : ∃ i, f i = x := by
  apply Classical.byContradiction
  intro h
  have hinj := append_inj f x hf (fun i he => h ⟨i,he.symm⟩)
  have := Helpers.fin_le_of_injective _ hinj
  omega

/-- The four entries in row `c` are obtained by skipping its hole. -/
private theorem skip_inj : ∀ c, Function.Injective (skip c) := by
  unfold Function.Injective
  decide

private theorem skip_ne : ∀ c i, skip c i ≠ c.castSucc := by decide

/-- Label the five vertices outside `x`, with four specified labels. -/
private theorem indexOutside (f : Fin 4 → Fin 6) (x : Fin 6)
    (hf : Function.Injective f) (hx : ∀ c, x ≠ f c) :
    ∃ g : Fin 5 → Fin 6, Function.Injective g ∧ (∀ c, g c.castSucc = f c) ∧
      (∀ i, x ≠ g i) ∧ ∀ y, x ≠ y → ∃ i, g i = y := by
  let v : Fin 5 → Fin 6 := Fin.lastCases x f
  obtain ⟨z, hz⟩ := Helpers.exists_outside (by decide : 5 < 6) v
  have zf c : z ≠ f c := by simpa [v] using hz c.castSucc
  have zx : z ≠ x := hz (Fin.last 4)
  let g : Fin 5 → Fin 6 := Fin.lastCases z f
  have hg : Function.Injective g := append_inj f z hf zf
  have miss (i) : x ≠ g i := Fin.lastCases (Ne.symm zx) (fun c => by simpa [g] using hx c) i
  refine ⟨g, hg, fun _ => Fin.lastCases_castSucc _, miss, ?_⟩
  intro y hy
  obtain ⟨j, hj⟩ := onto _ (append_inj g x hg miss) y
  induction j using Fin.lastCases with
  | last => exact False.elim (hy hj)
  | cast i => exact ⟨i, by simpa using hj⟩

/-- Every simple five-by-six Latin rectangle has a transversal across all five rows. -/
theorem simple_board (F : MatchingFamily 5 6 6 6) (hs : F.IsSimple) : F.HasRainbowMatching := by
  classical
  let u c i := (F.edge c i).1
  let v c i := (F.edge c i).2
  have hu c : Function.Injective (u c) := fun {i j} e =>
    Classical.byContradiction (fun h => F.left_inj c i j h e)
  have hv c : Function.Injective (v c) := fun {i j} e =>
    Classical.byContradiction (fun h => F.right_inj c i j h e)
  let b := Fin.last 4
  let x := u b 0
  let y := v b 0
  let r (c : Fin 4) := (onto (u c.castSucc) (hu _) x).choose
  let l (c : Fin 4) := (onto (v c.castSucc) (hv _) y).choose
  have hr c : u c.castSucc (r c) = x := (onto _ (hu _) x).choose_spec
  have hl c : v c.castSucc (l c) = y := (onto _ (hv _) y).choose_spec
  let lh (c : Fin 4) := u c.castSucc (l c)
  let rh (c : Fin 4) := v c.castSucc (r c)
  have lih : Function.Injective lh := by
    intro i j eq
    apply Classical.byContradiction
    intro ne
    exact hs _ _ _ _ (fun h => ne (Fin.ext (congrArg (fun j : Fin 5 => j.val) h))) (Prod.ext eq ((hl i).trans (hl j).symm))
  have rih : Function.Injective rh := by
    intro i j eq
    apply Classical.byContradiction
    intro ne
    exact hs _ _ _ _ (fun h => ne (Fin.ext (congrArg (fun j : Fin 5 => j.val) h))) (Prod.ext ((hr i).trans (hr j).symm) eq)
  have lout (i) : x ≠ lh i := fun eq =>
    hs b i.castSucc 0 (l i) (by intro h; have := congrArg Fin.val h; simp [b] at this; omega)
      (Prod.ext eq (hl i).symm)
  have rout (i) : y ≠ rh i := fun eq =>
    hs b i.castSucc 0 (r i) (by intro h; have := congrArg Fin.val h; simp [b] at this; omega)
      (Prod.ext (hr i).symm eq)
  obtain ⟨g, hg, gh, gx, _⟩ := indexOutside lh x lih lout
  obtain ⟨d, hd, dh, dy, dout⟩ := indexOutside rh y rih rout
  let idx (c i : Fin 4) := (onto (u c.castSucc) (hu _) (g (skip c i))).choose
  have left c i : u c.castSucc (idx c i) = g (skip c i) := (onto _ (hu _) _).choose_spec
  have ny c i : y ≠ v c.castSucc (idx c i) := by
    intro e
    have hij := hv c.castSucc ((hl c).trans e)
    apply skip_ne c i
    apply hg
    exact (left c i).symm.trans ((congrArg (u c.castSucc) hij.symm).trans (gh c).symm)
  let p c i := (dout _ (ny c i)).choose
  have right c i : d (p c i) = v c.castSucc (idx c i) := (dout _ (ny c i)).choose_spec
  have pinj c : Function.Injective (p c) := by
    intro i j eq
    have h := hv _ ((right c i).symm.trans ((congrArg d eq).trans (right c j)))
    exact skip_inj c (hg ((left c i).symm.trans ((congrArg (u c.castSucc) h).trans (left c j))))
  have phole c i : p c i ≠ c.castSucc := by
    intro e
    have h := hv c.castSucc ((right c i).symm.trans ((congrArg d e).trans (dh c)))
    exact gx _ ((hr c).symm.trans ((congrArg (u c.castSucc) h.symm).trans (left c i)))
  obtain ⟨s, sl, sr⟩ := four_holes p pinj phole
  let choice : Fin 5 → Fin 6 := Fin.lastCases 0 (fun c => idx c (s c))
  have total {α : Type} (f : Fin 5 → α) {a : α} {q : Fin 4 → α} (hq : Function.Injective q)
      (ha : ∀ i, a ≠ q i) (hb : f b = a) (he : ∀ i, f i.castSucc = q i) : Function.Injective f := by
    have hf : f = Fin.lastCases a q := funext (fun j => Fin.lastCases hb (fun i => by simpa using he i) j)
    rw [hf]
    exact append_inj q a hq ha
  have ls : Function.Injective (fun c => u c (choice c)) := total _
    (hg.comp sl) (fun i => gx (skip i (s i))) rfl (fun i => by simpa [choice] using left i (s i))
  have rs : Function.Injective (fun c => v c (choice c)) := total _
    (hd.comp sr) (fun i => dy (p i (s i))) rfl (fun i => by simpa [choice] using (right i (s i)).symm)
  exact ⟨choice, fun _ _ h => ⟨fun e => h (ls e), fun e => h (rs e)⟩⟩

end AharoniBerger.LatinSix
