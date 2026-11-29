import TuranK4Minus.RouteEval
import TuranK4Minus.Gate5
import TuranK4Minus.Routes.ActiveData

set_option exponentiation.threshold 4096
namespace TuranK4Minus.Active5
open Components DotScore RouteEval RouteFacts Group7 Layout7 FlagBound

def eligible (ex : Nat) (e : Nat × Nat) := Gate5.live (((ex*Orbit.kernels e.1) >>> 1394) &&& 1023)
def lightPairs := (refs .five).map Prod.snd

def activityOK (m : Nat) :=
  ActiveData.active m == lightPairs.filter (eligible (ImageGraph.expandedMask m))

private theorem preserves : (refs .five).all (fun e => Orbit.image e.2.1 1023 == 1023) = true := by
  decide +kernel

private theorem matrix_off (x y : Nat) (off : Gate5.live (x &&& 1023) = false) :
    matrix packedLookup .five (Factors.flag5 x,Factors.flag5 y) = 0 := by
  rw [Gate5.inactive x off]
  have z (t) (ht : t ∈ types .five) : packedLookup.dot t 0 (Factors.flag5 y) = 0 := by
    have hh : ∀ t ∈ types .five, 0 < Factors.starts[t]! ∧ t<14 := by decide +kernel
    have ht' := hh t ht
    rw [packedLookup.eq_sum _ ht'.2]
    have all (j : Nat) : DegreeRecord.value t j 0 = 0 := by
      simp only [DegreeRecord.value,show ¬Factors.starts[t]! ≤ 0 by omega,false_and,ite_false]
    simp only [all,Int.zero_mul,s_const,Int.mul_zero]
  unfold matrix
  have eq : s (types .five) (fun t => packedLookup.dot t 0 (Factors.flag5 y)) = s (types .five) (fun _ => 0) :=
    congrArg List.sum (List.map_congr_left z)
  rw [eq,s_const]; simp

private theorem piece (m p : Nat) (hp : p<5040) :
    (((ImageGraph.expandedMask m*Orbit.kernels p) >>> 1394) &&& 1023) =
      Orbit.image p m &&& 1023 := by
  have h := ImageGraph.packed_image ⟨p,hp⟩ m
  change _ = Orbit.image p m at h
  rw [← h]
  unfold PackedPermutation.middle PackedPermutation.radix PackedPermutation.place
  rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc,Nat.shiftRight_eq_div_pow]
  rfl

private theorem inactive_term (m : Nat) (e : Entry) (he : e ∈ refs .five)
    (off : eligible (ImageGraph.expandedMask (m &&& 1023)) e.2 = false) :
    primitive .five (ImageGraph.expandedMask m) e = 0 := by
  have h := List.all_eq_true.mp (refs_ok .five) e he
  simp only [refTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hp := h.1.1.1.2
  unfold eligible at off
  rw [piece _ _ hp] at off
  have pres := beq_iff_eq.mp (List.all_eq_true.mp preserves e he)
  have eq := ImageGraph.image_and ⟨e.2.1,hp⟩ m 1023
  change Orbit.image e.2.1 (m &&& 1023) = Orbit.image e.2.1 m &&& Orbit.image e.2.1 1023 at eq
  rw [eq,pres,Nat.and_assoc] at off
  change Gate5.live (Orbit.image e.2.1 m &&& 1023) = false at off
  unfold primitive numeric
  apply matrix_off
  rw [Nat.and_assoc]
  change Gate5.live (((ImageGraph.expandedMask m*Orbit.kernels e.2.1) >>> 1394) &&& 1023) = false
  rw [piece _ _ hp]; exact off

private theorem filter_sum (l : List α) (f : α → Int) (p : α → Bool)
    (zero : ∀ x ∈ l, p x = false → f x = 0) :
    s (l.filter p) f = s l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun x hx => zero x (by simp [hx]))
    cases h : p a
    · simp [h,s,zero a (by simp) h] at *; exact ht
    · simp [h,s] at *; exact ht

def fastPiece (ex : Nat) (e : Nat × Nat) := numeric packedLookup .five
  (((ex*Orbit.kernels e.1) >>> 1394) &&& 1048575)
  (((ex*Orbit.kernels e.2) >>> 1394) &&& 1048575)

def eval (m ex : Nat) := s (ActiveData.active (m &&& 1023)) (fastPiece ex)

theorem correct (m : Nat) (ok : activityOK (m &&& 1023) = true) :
    eval m (ImageGraph.expandedMask m) = evaluate .five (ImageGraph.expandedMask m) := by
  rw [eval,beq_iff_eq.mp ok]
  unfold lightPairs evaluate
  rw [List.filter_map]
  have mapSum (l : List Entry) : s (l.map Prod.snd) (fastPiece (ImageGraph.expandedMask m)) =
      s l (primitive .five (ImageGraph.expandedMask m)) := by
    simp only [s,List.map_map,Function.comp_def]; rfl
  rw [mapSum]; apply filter_sum; exact inactive_term m

end TuranK4Minus.Active5
