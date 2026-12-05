import Folkman.Record.Data.Group0000
import Folkman.Record.Data.Group0064
import Folkman.Record.Data.Group0128
import Folkman.Record.Data.Group0192
import Folkman.Record.Data.Group0256
import Folkman.Record.Data.Group0320
import Folkman.Record.Data.Group0384
import Folkman.Record.Data.Group0448
import Folkman.Record.Data.Group0512
import Folkman.Record.Data.Group0576
import Folkman.Record.Data.Group0640
import Folkman.Record.Data.Group0704
import Folkman.Record.Data.Group0768
import Folkman.Record.Data.Group0832
import Folkman.Record.Data.Group0896
import Folkman.Record.Data.Group0960
import Folkman.Record.Data.Group1024
import Folkman.Record.Data.Group1088
import Folkman.Record.Data.Group1152
import Folkman.Record.Data.Group1216
import Folkman.Record.Data.Group1280
import Folkman.Record.Data.Group1344
import Folkman.Record.Data.Group1408
import Folkman.Record.Data.Group1472
import Folkman.Record.Data.Group1536
import Folkman.Record.Data.Group1600
import Folkman.Record.Data.Group1664
import Folkman.Record.Data.Group1728
import Folkman.Record.Data.Group1792
import Folkman.Record.Data.Group1856
import Folkman.Record.Data.Group1920
import Folkman.Record.Data.Group1984
import Folkman.Record.Data.Group2048
import Folkman.Record.Data.Group2112
import Folkman.Record.Data.Group2176
import Folkman.Record.Data.Group2240
import Folkman.Record.Data.Group2304
import Folkman.Record.Data.Group2368
import Folkman.Record.Data.Group2432
import Folkman.Record.Data.Group2496
import Folkman.Record.Data.Group2560
import Folkman.Record.Data.Group2624
import Folkman.Record.Data.Group2688
import Folkman.Record.Data.Group2752
import Folkman.Record.Data.Group2816
import Folkman.Record.Data.Group2880
import Folkman.Record.Data.Group2944
import Folkman.Record.Data.Group3008
import Folkman.Record.Data.Group3072
import Folkman.Record.Data.Group3136
import Folkman.Record.Data.Group3200
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private noncomputable def accumulated (g : Fin 10) : Int := (((((subtotal0 g.val + (subtotal64 g.val + subtotal128 g.val)) + (subtotal192 g.val + (subtotal256 g.val + subtotal320 g.val))) + ((subtotal384 g.val + (subtotal448 g.val + subtotal512 g.val)) + (subtotal576 g.val + (subtotal640 g.val + subtotal704 g.val)))) + (((subtotal768 g.val + (subtotal832 g.val + subtotal896 g.val)) + (subtotal960 g.val + (subtotal1024 g.val + subtotal1088 g.val))) + ((subtotal1152 g.val + (subtotal1216 g.val + subtotal1280 g.val)) + ((subtotal1344 g.val + subtotal1408 g.val) + (subtotal1472 g.val + subtotal1536 g.val))))) + ((((subtotal1600 g.val + (subtotal1664 g.val + subtotal1728 g.val)) + (subtotal1792 g.val + (subtotal1856 g.val + subtotal1920 g.val))) + ((subtotal1984 g.val + (subtotal2048 g.val + subtotal2112 g.val)) + ((subtotal2176 g.val + subtotal2240 g.val) + (subtotal2304 g.val + subtotal2368 g.val)))) + (((subtotal2432 g.val + (subtotal2496 g.val + subtotal2560 g.val)) + (subtotal2624 g.val + (subtotal2688 g.val + subtotal2752 g.val))) + ((subtotal2816 g.val + (subtotal2880 g.val + subtotal2944 g.val)) + ((subtotal3008 g.val + subtotal3072 g.val) + (subtotal3136 g.val + subtotal3200 g.val))))))
private theorem accumulated_eq (g : Fin 10) : piece g.val 0 n=accumulated g := (joinPieces ((joinPieces ((joinPieces ((joinPieces ((joinPieces (piece0 g) ((joinPieces (piece64 g) (piece128 g))))) ((joinPieces (piece192 g) ((joinPieces (piece256 g) (piece320 g))))))) ((joinPieces ((joinPieces (piece384 g) ((joinPieces (piece448 g) (piece512 g))))) ((joinPieces (piece576 g) ((joinPieces (piece640 g) (piece704 g))))))))) ((joinPieces ((joinPieces ((joinPieces (piece768 g) ((joinPieces (piece832 g) (piece896 g))))) ((joinPieces (piece960 g) ((joinPieces (piece1024 g) (piece1088 g))))))) ((joinPieces ((joinPieces (piece1152 g) ((joinPieces (piece1216 g) (piece1280 g))))) ((joinPieces ((joinPieces (piece1344 g) (piece1408 g))) ((joinPieces (piece1472 g) (piece1536 g))))))))))) ((joinPieces ((joinPieces ((joinPieces ((joinPieces (piece1600 g) ((joinPieces (piece1664 g) (piece1728 g))))) ((joinPieces (piece1792 g) ((joinPieces (piece1856 g) (piece1920 g))))))) ((joinPieces ((joinPieces (piece1984 g) ((joinPieces (piece2048 g) (piece2112 g))))) ((joinPieces ((joinPieces (piece2176 g) (piece2240 g))) ((joinPieces (piece2304 g) (piece2368 g))))))))) ((joinPieces ((joinPieces ((joinPieces (piece2432 g) ((joinPieces (piece2496 g) (piece2560 g))))) ((joinPieces (piece2624 g) ((joinPieces (piece2688 g) (piece2752 g))))))) ((joinPieces ((joinPieces (piece2816 g) ((joinPieces (piece2880 g) (piece2944 g))))) ((joinPieces ((joinPieces (piece3008 g) (piece3072 g))) ((joinPieces (piece3136 g) (piece3200 g))))))))))))
private theorem sum_test : ∀ g : Fin 10, sums g.val=accumulated g := by decide +kernel
private theorem class_range : ∀ i : Fin n, cls i < 10 := by decide +kernel

theorem groupSums (i : Nat) (hi : i<n) : sums (cls i) = packedGroup n cls raw (cls i) := by
  let g : Fin 10 := ⟨cls i,class_range ⟨i,hi⟩⟩
  have eq := (sum_test g).trans (accumulated_eq g).symm
  simpa only [piece,Nat.zero_add,packedGroup,g] using eq
end Folkman.Solution.RoundTwo.Record
