import Std

namespace AharoniBerger.CoverCert

abbrev Edge := Nat × Nat
abbrev Rows := Nat → List Edge

def insert (s : Rows) (c : Nat) (e : Edge) : Rows :=
  fun d => if d = c then e :: s d else s d

def labels (bound mask : Nat) := (List.range bound).filter (mask.testBit ·)

structure Model (n w : Nat) (simple : Bool) where
  has : Nat → Edge → Prop
  away : ∀ c, c < n → ∀ (u v : Nat → Nat), Function.Injective u → Function.Injective v →
    ∀ l r : List Nat, l.length + r.length < w →
    ∃ e, has c e ∧ u e.1 ∉ l ∧ v e.2 ∉ r
  left : ∀ c e f, has c e → has c f → e.1 = f.1 → e.2 = f.2
  right : ∀ c e f, has c e → has c f → e.2 = f.2 → e.1 = f.1
  disjoint : simple = true → ∀ c d e, c ≠ d → has c e → ¬ has d e

def Win (M : Model n w b) := ∃ p : Nat → Edge, (∀ c, c < n → M.has c (p c)) ∧
  ∀ i j, i < n → j < n → i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2

structure Real (M : Model n w b) (s : Rows) (nx ny : Nat) where
  l : Nat → Nat
  r : Nat → Nat
  li : Function.Injective l
  ri : Function.Injective r
  known : ∀ c e, e ∈ s c → e.1 < nx ∧ e.2 < ny ∧
    ∃ a, M.has c a ∧ l a.1 = e.1 ∧ r a.2 = e.2

private def bump (k z i : Nat) := if i = z then min k z else
  if k < z ∧ i = k then z else i

private theorem bump_inj (k z : Nat) : Function.Injective (bump k z) := by
  intro i j h
  grind [bump]

private theorem bump_old (h : i < k) : bump k z i = i := by
  grind [bump]

private def extend (D : Real M s nx ny) (ha : M.has c a) :
    Real M (insert s c (min nx (D.l a.1), min ny (D.r a.2)))
      (max nx (min nx (D.l a.1) + 1)) (max ny (min ny (D.r a.2) + 1)) := by
  refine ⟨bump nx (D.l a.1) ∘ D.l,bump ny (D.r a.2) ∘ D.r,
    (bump_inj ..).comp D.li,(bump_inj ..).comp D.ri,?_⟩
  intro d e he
  have old (h : e ∈ s d) := D.known d e h
  by_cases h : d = c
  · subst d
    simp [insert] at he
    rcases he with rfl | he
    · exact ⟨by omega,by omega,a,ha,by simp [bump],by simp [bump]⟩
    · obtain ⟨hx,hy,u,hu,hl,hr⟩ := old he
      exact ⟨by omega,by omega,u,hu,by simp [Function.comp_apply,hl,bump_old hx],
        by simp [Function.comp_apply,hr,bump_old hy]⟩
  · obtain ⟨hx,hy,u,hu,hl,hr⟩ := old (by simpa [insert,h] using he)
    exact ⟨by omega,by omega,u,hu,by simp [Function.comp_apply,hl,bump_old hx],
      by simp [Function.comp_apply,hr,bump_old hy]⟩

-- Three bits per row identify a slot. The proposed cell is already in its row.
def witness (s : Rows) (code : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, l, r =>
    match (s k)[(code >>> (3*k)) % 8]? with
    | none => false
    | some e => !l.testBit e.1 && !r.testBit e.2 &&
        witness s code k (l ||| 2^e.1) (r ||| 2^e.2)

private theorem selections {s : Rows} {code k l r : Nat} (ok : witness s code k l r = true) :
    ∃ p : Nat → Edge, (∀ c, c < k → p c ∈ s c ∧ l.testBit (p c).1 = false ∧
      r.testBit (p c).2 = false) ∧ ∀ i j, i < k → j < k → i ≠ j →
        (p i).1 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2 := by
  induction k generalizing l r with
  | zero => exact ⟨fun _ => (0,0),by simp,by simp⟩
  | succ k ih =>
    simp only [witness] at ok
    split at ok
    · contradiction
    next e he =>
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
      obtain ⟨p,hp,hd⟩ := ih ok.2
      have prev (i : Nat) (hi : i < k) := hp i hi
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at prev
      have mem := List.mem_of_getElem? he
      refine ⟨fun i => if i = k then e else p i,?_,?_⟩
      · intro i hi
        dsimp only
        split
        · next h => subst i; exact ⟨mem,ok.1⟩
        · next h =>
            obtain ⟨hm,⟨hl,_⟩,hr,_⟩ := prev i (by omega)
            exact ⟨hm,hl,hr⟩
      · intro i j hi hj ne
        by_cases a : i = k <;> by_cases b : j = k <;> simp_all only [↓reduceIte]
        · contradiction
        · obtain ⟨_,⟨_,hl⟩,_,hr⟩ := prev j (by omega)
          grind
        · obtain ⟨_,⟨_,hl⟩,_,hr⟩ := prev i (by omega)
          grind
        · exact hd i j (by omega) (by omega) ne

private theorem witness_sound {M : Model N w b} (D : Real M s nx ny)
    (ok : witness s code N 0 0 = true) : Win M := by
  obtain ⟨p,hp,hd⟩ := selections ok
  let q c (h : c < N) := (D.known c _ (hp c h).1).2.2.choose
  have qs c (h : c < N) := (D.known c _ (hp c h).1).2.2.choose_spec
  refine ⟨fun c => if h : c < N then q c h else (0,0),?_,?_⟩
  · intro c hc
    simpa [hc,q] using (qs c hc).1
  · intro i j hi hj ne
    simp only [↓reduceDIte,hi,hj]
    obtain ⟨hl,hr⟩ := hd i j hi hj ne
    exact ⟨fun eq => hl ((qs i hi).2.1.symm.trans ((congrArg D.l eq).trans (qs j hj).2.1)),
      fun eq => hr ((qs i hi).2.2.symm.trans ((congrArg D.r eq).trans (qs j hj).2.2))⟩

def collision (simple : Bool) (n : Nat) (s : Rows) (c : Nat) (e : Edge) : Bool :=
  ((s c).any fun f => (e.1 == f.1 && e.2 != f.2) || (e.2 == f.2 && e.1 != f.1)) ||
  (simple && (List.range n).any fun d => d != c && (s d).contains e)

private theorem no_collision {M : Model n w b} (D : Real M s nx ny)
    (ha : M.has c a) (e : Edge) (hl : D.l a.1 = e.1) (hr : D.r a.2 = e.2) :
    collision b n s c e = false := by
  apply Bool.eq_false_iff.mpr
  intro contra
  change collision b n s c e = true at contra
  simp only [collision,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,List.contains_iff_mem] at contra
  rcases contra with ⟨f,hf,cl⟩ | ⟨hb,d,_,ne,hf⟩
  · obtain ⟨_,_,u,hu,hx,hy⟩ := D.known c f hf
    rcases cl with ⟨eq,ne⟩ | ⟨eq,ne⟩
    · exact ne (hr.symm.trans ((congrArg D.r (M.left _ _ _ ha hu
        (D.li (hl.trans (eq.trans hx.symm))))).trans hy))
    · exact ne (hl.symm.trans ((congrArg D.l (M.right _ _ _ ha hu
        (D.ri (hr.trans (eq.trans hy.symm))))).trans hx))
  · obtain ⟨_,_,u,hu,hx,hy⟩ := D.known d e hf
    have eq : a = u := Prod.ext (D.li (hl.trans hx.symm)) (D.ri (hr.trans hy.symm))
    exact M.disjoint hb d c u ne hu (eq ▸ ha)

def fromRows (rows : List (List Edge)) (c : Nat) := rows[c]?.getD []

def Handles (n w : Nat) (b : Bool) (rows : List (List Edge)) (nx ny : Nat) :=
  ∀ M : Model n w b, Real M (fromRows rows) nx ny → Win M

structure Claim (n w : Nat) (b : Bool) where
  rows : List (List Edge)
  nx : Nat
  ny : Nat
  proof : Handles n w b rows nx ny

def Claim.accept (claim : Claim n w b) (s : Rows) (nx ny : Nat) :=
  nx == claim.nx && ny == claim.ny &&
    (List.range claim.rows.length).all fun c => fromRows claim.rows c == s c

private theorem Claim.sound {nx ny : Nat} {M : Model n w b} (D : Real M s nx ny) (claim : Claim n w b)
    (ok : claim.accept s nx ny = true) : Win M := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  apply claim.proof M
  refine ⟨D.l,D.r,D.li,D.ri,?_⟩
  intro c e he
  by_cases h : c < claim.rows.length
  · rw [ok.2 c h] at he
    simpa only [← ok.1.1,← ok.1.2] using D.known c e he
  · simp [fromRows,List.getElem?_eq_none (Nat.le_of_not_gt h)] at he

/-- The high bits of the header store the two cover masks. Cells are
32-bit tokens, packed consecutively with the right label varying fastest.
An odd token indexes a child, a positive even token supplies the witness,
and zero requests a row or simplicity collision check. -/
inductive Tree where
  | cut (index : Nat)
  | node (header cells palette : Nat) (children : List Tree)
  deriving Inhabited

def verifyCoverTree (n w : Nat) (b : Bool) (cuts : List (Claim n w b)) :
    Nat → Tree → Rows → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | _+1, .cut j, s, nx, ny => (cuts[j]?).any fun claim => claim.accept s nx ny
  | fuel+1, .node header cells palette children, s, nx, ny =>
    let c := header % 8
    let l := (header >>> 3) % 2^32
    let r := (header >>> 35) % 2^32
    let bits := header >>> 67
    decide (c < n ∧ (labels nx l).length + (labels ny r).length < w) &&
      ((s c).all fun e => l.testBit e.1 || r.testBit e.2) &&
      (List.range (nx+1)).all fun x => (x < nx && l.testBit x) ||
        (List.range (ny+1)).all fun y => (y < ny && r.testBit y) ||
          let slot := (cells >>> (bits*(x*(ny+1)+y))) % 2^bits
          let word := (palette >>> (20*slot)) % 2^20
          let e := (x,y)
          if word == 0 then collision b n s c e else
          if word % 2 == 1 then verifyCoverTree n w b cuts fuel (children[word/2]?.getD default) (insert s c e)
              (max nx (x+1)) (max ny (y+1))
          else witness (insert s c e) (word/2-1) n 0 0

private theorem uncovered {k mask z : Nat} (h : z ∉ labels k mask) :
    (decide (min k z < k) && mask.testBit (min k z)) = false := by
  simp [labels] at h
  by_cases hz : z < k
  · simp [Nat.min_eq_right (Nat.le_of_lt hz),hz,h hz]
  · simp [Nat.min_eq_left (Nat.le_of_not_gt hz)]

theorem verifyCoverTree_sound {M : Model n w b} (D : Real M s nx ny)
    (ok : verifyCoverTree n w b cuts fuel i s nx ny = true) : Win M := by
  induction fuel generalizing i s nx ny with
  | zero => contradiction
  | succ fuel ih =>
    cases i with
    | cut j =>
      simp only [verifyCoverTree,Option.any_eq_true_iff_get] at ok
      obtain ⟨_,hc⟩ := ok
      exact Claim.sound D _ hc
    | node header cells palette children =>
      simp only [verifyCoverTree,Bool.and_eq_true,decide_eq_true_eq] at ok
      let c := header % 8
      obtain ⟨a,ha,hl,hr⟩ := M.away c ok.1.1.1 D.l D.r D.li D.ri _ _ ok.1.1.2
      let x := min nx (D.l a.1)
      let y := min ny (D.r a.2)
      have hx : x ∈ List.range (nx+1) := List.mem_range.mpr (by dsimp [x]; omega)
      have hy : y ∈ List.range (ny+1) := List.mem_range.mpr (by dsimp [y]; omega)
      have step := List.all_eq_true.mp ok.2 x hx
      simp only [x,uncovered hl,Bool.false_or] at step
      have test := List.all_eq_true.mp step y hy
      simp only [y,uncovered hr,Bool.false_or] at test
      let D' := extend D ha
      split at test
      · have Nold : collision b n s c (x,y) = false := by
          let Dold : Real M s (max nx (x+1)) (max ny (y+1)) := { D' with
            known d e he := D'.known d e (by by_cases h : d = c <;> simp_all [insert]) }
          exact no_collision Dold ha _ (by simp [Dold,D',extend,x,bump])
            (by simp [Dold,D',extend,y,bump])
        exact False.elim (Bool.noConfusion (test.symm.trans Nold))
      · split at test
        · exact ih D' test
        · exact witness_sound D' test

end AharoniBerger.CoverCert
