import CaccettaHaggkvist.LinearCacheDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Flag6Data
/-- The only 32-index words that contain a canonical five-vertex type. -/
private def activeChunks : List Nat := [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 21, 22, 34, 35, 36, 37, 44, 45, 68, 78, 79, 80, 92, 93, 94, 95, 96, 99, 100, 101, 102, 103, 105, 106, 107, 108, 112, 113, 123, 124, 126, 128, 129, 136, 305, 306, 307, 308, 312, 313, 318, 336, 341, 383, 384, 397, 410, 612, 922]
private theorem activeChecked : activeChunks.all (fun j =>
    everyNat 32 (fun i => tagOK (32*j+i))) = true := by decide +kernel

private theorem emptyPacked {f : Nat → Nat}
    (hf : everyNat 1846 (fun j => decide (f j = 0) || decide (j ∈ activeChunks)) = true)
    (e : Nat) (he : e < 59049) (hm : e/32 ∉ activeChunks) :
    (f (e/32) >>> (9*(e%32))) % 512 = 0 := by
  have hh := everyNat_spec hf (e/32) (by omega)
  have h0 : f (e/32)=0 := by simpa [hm] using hh
  simp [h0]

theorem tagChecked : everyNat 59049 tagOK = true := by
  apply List.all_eq_true.mpr
  intro e he
  have he := List.mem_range.mp he
  by_cases hm : e/32 ∈ activeChunks
  · have hv := everyNat_spec (List.all_eq_true.mp activeChecked _ hm) (e%32) (Nat.mod_lt _ (by decide))
    simpa only [Nat.div_add_mod] using hv
  · have hz : fiveIndex e=0 := by
      unfold fiveIndex
      apply emptyPacked (e:=e) (he:=he) (hm:=hm)
      decide +kernel
    simp [tagOK,hz]

end CaccettaHaggkvist.Canon6
