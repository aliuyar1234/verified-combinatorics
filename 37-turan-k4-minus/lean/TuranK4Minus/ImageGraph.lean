import TuranK4Minus.RecordGate

namespace TuranK4Minus.ImageGraph
open Canon7 Orbit

private theorem endpoints : ∀ j : Fin 35,
    let x := slot (a j); let y := slot (b j); let z := slot (c j);
    ¬(x=y ∨ y=z ∨ x=z) ∧ index x y z = j.val := by decide +kernel

theorem literal_graph (m j : Nat) (hj : j<35) : literal (graph m) j = m.testBit j := by
  have h := endpoints ⟨j,hj⟩
  change _ ∧ index (slot (a j)) (slot (b j)) (slot (c j)) = j at h
  change (if _ then false else _) = _
  rw [ite_eq_right h.1,h.2]

theorem bit_image (p : Fin 5040) (m j : Nat) (hj : j<35) :
    (image p m).testBit (move p j) = m.testBit j := by
  have hp := checkVertices_ok p p.isLt
  simp only [checkVertices,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hn := hp.2.nodup_iff.mpr List.nodup_range
  have sub : ((edgeIndices m).map (move p)).Sublist ((List.range 35).map (move p)) :=
    (List.filter_sublist ..).map _
  have im : image p m = EdgeBits.code ((edgeIndices m).map (move p)) := by
    simp only [image,EdgeBits.code,List.map_map,Function.comp_def,move]
  rw [im]
  change (EdgeBits.code ((edgeIndices m).map (move p))).testBit (move p j) = _
  rw [EdgeBits.member_bit _ (hn.sublist sub)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨i,hi,ee⟩
    obtain ⟨small,bit⟩ := List.mem_filter.mp hi
    have same := inject_on (List.range 35) (move p) hn i j small (List.mem_range.mpr hj) ee
    simpa [same] using bit
  · intro bit; exact ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,bit⟩,rfl⟩

theorem graph_ext (G H : Hypergraph3 n) (h : G.edge=H.edge) : G=H := by
  cases G; cases H; congr

private theorem inRange : ∀ x y z : Fin 7, ¬(x=y ∨ y=z ∨ x=z) → index x y z<35 := by decide +kernel

theorem pull_image (p : Fin 5040) (m : Nat) :
    (graph (image p m)).pullback (vertex p) = graph m := by
  apply graph_ext; funext x y z
  by_cases dup : x=y ∨ y=z ∨ x=z
  · rw [Hypergraph3.irrefl _ _ _ _ dup,Hypergraph3.irrefl _ _ _ _ dup]
  · have j := inRange x y z dup
    rw [← literal_at _ _ _ _ j,← literal_move _ _ _ j]
    have h := List.all_eq_true.mp (checkBasis_ok p p.isLt) _ (List.mem_range.mpr j)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [literal_graph _ _ h.1.1,bit_image _ _ _ j]
    change _ = (if _ then false else _)
    rw [ite_eq_right dup]

def expandedMask (m : Nat) := ((edgeIndices m).map unit).sum

theorem packed_image (p : Fin 5040) (m : Nat) :
    PackedPermutation.middle (expandedMask m * kernels p) = image p m := by
  rw [Nat.mul_comm]; unfold expandedMask image
  have coeff (j) (hj : j ∈ edgeIndices m) :=
    List.all_eq_true.mp (checkBasis_ok p p.isLt) j (List.mem_filter.mp hj).1
  apply PackedPermutation.apply_kernel
  · exact Nat.le_trans (List.length_filter_le ..) (by simp)
  · intro j hj; have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact h.1.2
  · intro j hj; have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact h.2
  · intro j hj; have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    have hj' : targetEdge p j < 35 := h.1.1
    have hn : 1 <<< targetEdge p j ≤ 2^35 := by
      rw [Nat.shiftLeft_eq,Nat.one_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hn (by decide)

private theorem out (p : Fin 5040) (m j : Nat) (hj : 35 ≤ j) : (image p m).testBit j = false := by
  have hp := checkVertices_ok p p.isLt
  simp only [checkVertices,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hn := hp.2.nodup_iff.mpr List.nodup_range
  have sub : ((edgeIndices m).map (move p)).Sublist ((List.range 35).map (move p)) :=
    (List.filter_sublist ..).map _
  have im : image p m = EdgeBits.code ((edgeIndices m).map (move p)) := by
    simp only [image,EdgeBits.code,List.map_map,Function.comp_def,move]
  rw [im,EdgeBits.member_bit _ (hn.sublist sub)]
  apply decide_eq_false
  intro h
  have lt := List.mem_range.mp (hp.2.mem_iff.mp (sub.subset h))
  omega

theorem image_and (p : Fin 5040) (m b : Nat) :
    image p (m &&& b) = image p m &&& image p b := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and]
  by_cases hj : j<35
  · have hp := checkVertices_ok p p.isLt
    simp only [checkVertices,Bool.and_eq_true,decide_eq_true_eq] at hp
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (hp.2.mem_iff.mpr (List.mem_range.mpr hj))
    change move p k = j at eq
    rw [← eq,bit_image p _ k (List.mem_range.mp hk),bit_image p _ k (List.mem_range.mp hk),
      bit_image p _ k (List.mem_range.mp hk),Nat.testBit_and]
  · rw [out p _ j (by omega),out p _ j (by omega)]; rfl

end TuranK4Minus.ImageGraph
