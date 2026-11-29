import TuranK4Minus.JointRules
import TuranK4Minus.ShapeKernel

set_option exponentiation.threshold 4096
namespace TuranK4Minus.JointShapeProof
open FlagBound Layout7 Components DotScore RouteFacts Group7 ImageGraph Canon7 JointRules JointEval

private theorem root_bits (m p : Nat) (hp : p<5040) :
    ((expandedMask m*Orbit.kernels p) >>> 1394) &&& 1023 = Orbit.image p m &&& 1023 := by
  have hh := packed_image ⟨p,hp⟩ m
  change PackedPermutation.middle _ = Orbit.image p m at hh
  rw [← hh]
  unfold PackedPermutation.middle PackedPermutation.radix PackedPermutation.place
  rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc,Nat.shiftRight_eq_div_pow]; rfl

private theorem preserves : (refs .five).all (fun e => Orbit.image e.2.1 1023 == 1023) = true := by decide +kernel

private theorem inactive (m : Nat) (x : Nat × Nat) (he : x∈Active5.lightPairs)
    (off : Active5.eligible (expandedMask (m &&& 1023)) x=false) : item .five (expandedMask m) x = 0 := by
  obtain ⟨e,source,rfl⟩ := List.mem_map.mp he
  have ho := List.all_eq_true.mp (refs_ok .five) e source
  simp only [refTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ho
  have hp := ho.1.1.1.2
  unfold Active5.eligible at off
  rw [root_bits _ _ hp] at off
  have same := image_and ⟨e.2.1,hp⟩ m 1023
  change Orbit.image e.2.1 (m &&& 1023)=Orbit.image e.2.1 m &&& Orbit.image e.2.1 1023 at same
  rw [same,beq_iff_eq.mp (List.all_eq_true.mp preserves e source),Nat.and_assoc] at off
  change Gate5.live (Orbit.image e.2.1 m &&& 1023)=false at off
  unfold item number
  rw [Gate5.inactive _ ?_,JointBlocks.zero_left]
  rw [Nat.and_assoc]
  change Gate5.live (((expandedMask m*Orbit.kernels e.2.1) >>> 1394) &&& 1023)=false
  rw [root_bits _ _ hp]; exact off

private theorem filtered (l : List α) (f : α → Int) (p : α → Bool)
    (zero : ∀ a ∈ l, p a=false → f a=0) : s (l.filter p) f = s l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have tail := ih (fun x hx => zero x (by simp [hx]))
    cases h : p a
    · simp [h,s,zero a (by simp) h] at *; exact tail
    · simp [h,s] at *; exact tail

private theorem doubles : ∀ m : Fin 1024, ActiveData.active m =
    (FastFive.half m).flatMap (fun e => [e,(e.2,e.1)]) := by decide +kernel

private theorem times_two (l : List (Nat × Nat)) (ex : Nat) :
    s (l.flatMap (fun e => [e,(e.2,e.1)])) (item .five ex) = 2*s l (item .five ex) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have swap : item .five ex a = item .five ex (a.2,a.1) := JointBlocks.symmetric _ _ _
    change item .five ex a + (item .five ex (a.2,a.1) + s (l.flatMap (fun e => [e,(e.2,e.1)])) (item .five ex)) =
      2*(item .five ex a+s l (item .five ex))
    rw [ih,← swap]; omega

theorem semantic (k : Part) (m : Nat) (activity : ∀ n, n<1024 → Active5.activityOK n=true) :
    (rule k).sum (expandedMask m) = evaluate k m (expandedMask m) := by
  simp only [OrbitRule.Rule.sum,number_eq]
  cases k with
  | one | three | degree => rfl
  | five =>
    change s (refs .five) (fun e => item .five (expandedMask m) e.2) = _
    have mapSum : s (refs .five) (fun e => item .five (expandedMask m) e.2) =
        s Active5.lightPairs (item .five (expandedMask m)) := by
      simp only [Active5.lightPairs,s,List.map_map,Function.comp_def]
    have low : m &&& 1023 < 1024 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have eq := beq_iff_eq.mp (activity _ low)
    change ActiveData.active _ = _ at eq
    rw [mapSum,← filtered _ _ _ (inactive m),← eq,doubles ⟨_,low⟩,times_two]; rfl

theorem entry_eq (k : Part) (j : Nat) (orig : Check7.fastShapeOK k j=true)
    (ok : JointEval.check k j=true) (activity : ∀ n, n<1024 → Active5.activityOK n=true) :
    (rule k).sum (expandedMask ((Check7.table k).mask j)) = StrongHost.score k j := by
  simp only [Check7.fastShapeOK,Bool.and_eq_true,beq_iff_eq] at orig
  rw [semantic _ _ activity,← orig.1]
  exact beq_iff_eq.mp ok

end TuranK4Minus.JointShapeProof
