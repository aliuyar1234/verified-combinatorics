import Folkman.Construction

namespace Folkman.Solution.Punctured.Orbit

abbrev Residue := Fin 785
abbrev Rotation := Fin 13

def plus (r s : Rotation) : Rotation := ⟨(r.val + s.val) % 13, Nat.mod_lt _ (by decide)⟩
def inv (r : Rotation) : Rotation := ⟨(13 - r.val) % 13, Nat.mod_lt _ (by decide)⟩
def multiplier (r : Rotation) : Nat := (#[1, 546, 601, 16, 101, 196, 256, 46, 781, 171, 736, 721, 381] : Array Nat)[r.val]!
def rotate (r : Rotation) (x : Residue) : Residue :=
  ⟨multiplier r * x.val % 785, Nat.mod_lt _ (by decide)⟩

private theorem coefficients : ∀ r s, multiplier r * multiplier s % 785 =
    multiplier (plus r s) := by decide +kernel

theorem rotate_plus (r s : Rotation) (x : Residue) :
    rotate r (rotate s x) = rotate (plus r s) x := by
  apply Fin.ext
  change multiplier r * (multiplier s * x.val % 785) % 785 =
    multiplier (plus r s) * x.val % 785
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, coefficients]

theorem rotate_zero (x : Residue) : rotate 0 x = x := by
  apply Fin.ext
  change 1 * x.val % 785 = x.val
  simp [Nat.mod_eq_of_lt x.isLt]

private theorem inverse_add : ∀ r, plus r (inv r) = 0 ∧ plus (inv r) r = 0 := by decide

def phase (d : Nat) : Rotation :=
  ⟨((569540989564685086395979246509645260660778713616629989307030388355127517693811038764145340871462917052782692187681632843721541352070988841596384778218704784152794010229121027638157896236571096172488715044911433694021259372571299907548896987064049277282341690596629603494768105389447893960217145986363182573880526795903641121001349797821703763511446695967038557550401260793832614424320161863679274924806538884511047884872439043009647978770433531348887374128332476645623532647883285120744454758484882431303770745588111570481546487441234590471451858056213729203188167814471716419226019468549103556491329161023991855602216367207296237235726525502012404214587139829963238733069378920728404192329936407665442612211111587457612433637396913548152201832177668564918201272638433455713633360055327271646113964731409888285304136051565753058566086234093175032660844389813179682892274895201494270618932615028232139421976645728077615043547882588539772139995136 >>> (4*d)) % 16) % 13,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem phase_law : ∀ d : Residue, steps.testBit d.val = true →
    ∀ r : Rotation, phase (rotate r d).val = plus r (phase d.val) ∧
      steps.testBit (rotate r d).val = true := by decide +kernel

def delta (x y : Residue) : Residue := ⟨diff x.val y.val,Nat.mod_lt _ (by decide)⟩

theorem translate (x y : Residue) : (x.val + (delta x y).val) % 785 = y.val := by
  dsimp [delta,diff]; omega

theorem rotate_delta (r : Rotation) (x y : Residue) :
    delta (rotate r x) (rotate r y) = rotate r (delta x y) := by
  have hd := translate (rotate r x) (rotate r y)
  have hd' := congrArg (fun n => multiplier r * n % 785) (translate x y)
  rw [Nat.mul_mod_mod, Nat.mul_add] at hd'
  apply Fin.ext
  change ((rotate r x).val + (delta (rotate r x) (rotate r y)).val) % 785 = _ at hd
  change (multiplier r * x.val + multiplier r * (delta x y).val) % 785 = _ at hd'
  rw [Nat.add_mod] at hd'
  change ((rotate r x).val + (rotate r (delta x y)).val) % 785 = (rotate r y).val at hd'
  omega

/-- The first two positions anchor a physical edge. A triangle carries its
third vertex in the last position. For an edge the last position repeats the first. -/
structure Cell where
  a : Residue
  b : Residue
  c : Residue
deriving DecidableEq

def move (r : Rotation) (t : Cell) : Cell := ⟨rotate r t.a,rotate r t.b,rotate r t.c⟩
def offset (t : Cell) := phase (delta t.a t.b).val
def representative (t : Cell) := move (inv (offset t)) t
def Joined (t : Cell) := near t.a.val t.b.val = true

private theorem move_plus (r s : Rotation) (t : Cell) : move r (move s t) = move (plus r s) t := by
  simp [move,rotate_plus]
private theorem move_zero (t : Cell) : move 0 t = t := by simp [move,rotate_zero]
private theorem offset_move {t : Cell} (h : Joined t) (r : Rotation) :
    offset (move r t) = plus r (offset t) := by
  change phase (delta (rotate r t.a) (rotate r t.b)).val = _
  rw [rotate_delta]
  exact (phase_law (delta t.a t.b) h r).1

theorem reconstruct (t : Cell) : move (offset t) (representative t) = t := by
  simp [representative,move_plus,(inverse_add _).1,move_zero]

theorem normalized {t : Cell} (h : Joined t) : offset (representative t) = 0 := by
  rw [representative,offset_move h,(inverse_add _).2]

theorem unique_expansion {s t : Cell} {r : Rotation} (joined : Joined s)
    (canonical : offset s = 0) (eq : move r s = t) :
    offset t = r ∧ representative t = s := by
  subst t
  have hz : ∀ l : Rotation, plus l 0 = l := by decide
  have off := (offset_move joined r).trans (by rw [canonical,hz])
  exact ⟨off,by simp [representative,off,move_plus,(inverse_add _).2,move_zero]⟩

end Folkman.Solution.Punctured.Orbit
