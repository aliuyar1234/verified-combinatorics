import TuranK4Minus.OrbitBasis
import TuranK4Minus.OrbitClosure
import TuranK4Minus.EdgeBits

set_option exponentiation.threshold 4096

namespace TuranK4Minus.Canon7
open Orbit OrbitClosure

abbrev rep (i : Fin 8157) := edgeIndices (host i)
abbrev bad (i : Fin 140) := edgeIndices (forbidden i)
abbrev move (p : Fin 5040) := targetEdge p

private theorem permutation (p : Fin 5040) :
    ((List.range 35).map (move p)).Perm (List.range 35) := by
  have h := checkVertices_ok p p.isLt
  simp only [checkVertices, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem onto (p : Fin 5040) (y : Nat) (hy : y < 35) :
    ∃ x, x < 35 ∧ move p x = y := by
  have h := (permutation p).mem_iff.mpr (List.mem_range.mpr hy)
  simpa only [List.mem_map,List.mem_range] using h

private theorem bit_mem {m k : Nat} (hk : k < 35) :
    k ∈ edgeIndices m ↔ m.testBit k = true := by simp [edgeIndices,hk]

private theorem subset_map {f : Nat → Nat} {l : List Nat} :
    ((l.filter P).map f).Sublist (l.map f) := (List.filter_sublist ..).map f

private theorem image_mem (p : Fin 5040) (i : Fin 8157) (k : Nat) :
    (image p (host i)).testBit k = decide (k ∈ (rep i).map (move p)) := by
  have h := (permutation p).nodup_iff.mpr List.nodup_range
  have sub : ((rep i).map (move p)).Sublist ((List.range 35).map (move p)) := subset_map
  have eq : image p (host i) = EdgeBits.code ((rep i).map (move p)) := by
    simp only [image,EdgeBits.code,List.map_map,Function.comp_def,rep,move]
  rw [eq,EdgeBits.member_bit _ (h.sublist sub)]

private theorem mem_updated (i : Fin 8157) (j k : Nat) (hk : k < 35) :
    (host i ||| (1 <<< j)).testBit k = true ↔ k ∈ j :: rep i := by
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,List.mem_cons,rep,bit_mem hk]
  grind

private theorem extension (i : Fin 8157) (j : Nat) (hj : j < 35) :
    Covered rep move (j :: rep i) ∨ Forbidden bad move (j :: rep i) := by
  have h := all_steps i j i.isLt hj
  unfold step at h
  dsimp only at h
  split at h
  · rename_i small
    let u : Fin 140 := ⟨_,small⟩
    apply Or.inr; apply Forbidden.contains u
    intro k hk
    have hlt := List.mem_range.mp (List.mem_filter.mp hk).1
    have hb := (bit_mem hlt).mp hk
    have eq := congrArg (fun m : Nat => m.testBit k) (beq_iff_eq.mp h)
    simp only [Nat.testBit_and] at eq
    change (forbidden u).testBit k = true at hb
    change ((host i ||| 1 <<< j).testBit k && (forbidden u).testBit k) = (forbidden u).testBit k at eq
    exact (mem_updated i j k hlt).mp (by simpa [hb] using eq)
  · split at h
    · apply Or.inl
      apply Covered.congr _ (.seed i)
      intro k
      by_cases hk : k < 35
      · rw [← mem_updated i j k hk,beq_iff_eq.mp h,bit_mem hk]
      · simp [rep,edgeIndices,hk,show k ≠ j by omega]
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      let x : Fin 8157 := ⟨_,h.1⟩
      let u := ((tokens i >>> (26*j)) &&& 67108863) - 141
      let p : Fin 5040 := ⟨u % 5040,Nat.mod_lt _ (by decide)⟩
      have eq : image p (host x) = host i ||| 1 <<< j := by
        rw [← kernel_image p.isLt x.isLt]
        change ((expanded x*kernels p) / 2^1394) % 2^41 = _
        rw [← Nat.and_two_pow_sub_one_eq_mod]
        have ht := h.2
        rw [Nat.shiftRight_eq_div_pow] at ht
        exact ht
      apply Or.inl
      apply Covered.congr _ (.rename p (.seed x))
      intro k
      by_cases hk : k < 35
      · rw [← mem_updated i j k hk,← eq,image_mem,decide_eq_true_eq]
      · have out : k ∉ (rep x).map (move p) := by
          intro hm
          have hsub : ((rep x).map (move p)).Sublist ((List.range 35).map (move p)) := subset_map
          exact hk (List.mem_range.mp ((permutation p).mem_iff.mp (hsub.subset hm)))
        rw [iff_false_intro out]
        simp [rep,edgeIndices,hk,show k ≠ j by omega]

/-- Any list of triple indices on seven positions is a relabeling of a listed
representative or contains a relabeled forbidden configuration. -/
theorem classify (es : List Nat) (valid : ∀ j ∈ es, j < 35) :
    Covered rep move es ∨ Forbidden bad move es := by
  apply exhaustive rep bad move (· < 35) onto _ extension es valid
  have h0 : rep 0 = [] := by decide +kernel
  rw [← h0]
  exact .seed 0

end TuranK4Minus.Canon7
