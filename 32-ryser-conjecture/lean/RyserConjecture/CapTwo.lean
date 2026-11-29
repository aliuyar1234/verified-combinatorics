import RyserConjecture.CapTwo.Batch0
import RyserConjecture.CapTwo.Batch1
import RyserConjecture.CapTwo.Batch2
import RyserConjecture.CapTwo.Batch3
import RyserConjecture.CapTwo.Batch4
import RyserConjecture.CapTwo.Batch5
import RyserConjecture.CapTwo.Batch6
import RyserConjecture.CapTwo.Batch7
import RyserConjecture.CapTwo.Batch8
import RyserConjecture.CapTwo.Batch9
import RyserConjecture.CapTwo.Batch10
import RyserConjecture.CapTwo.Batch11

namespace RyserConjecture.Replay

def roundTwoCapTwo : List Board := (roundTwoBatch0 ++ (roundTwoBatch1 ++ (roundTwoBatch2 ++ (roundTwoBatch3 ++ (roundTwoBatch4 ++ (roundTwoBatch5 ++ (roundTwoBatch6 ++ (roundTwoBatch7 ++ (roundTwoBatch8 ++ (roundTwoBatch9 ++ (roundTwoBatch10 ++ roundTwoBatch11)))))))))))

theorem roundTwoCapTwo_sound (b : Board) (h : b ∈ roundTwoCapTwo) (M : Model 6 2 b) : False := by
  simp only [roundTwoCapTwo,List.mem_append] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h
  · exact roundTwoBatch0_sound b h M
  · exact roundTwoBatch1_sound b h M
  · exact roundTwoBatch2_sound b h M
  · exact roundTwoBatch3_sound b h M
  · exact roundTwoBatch4_sound b h M
  · exact roundTwoBatch5_sound b h M
  · exact roundTwoBatch6_sound b h M
  · exact roundTwoBatch7_sound b h M
  · exact roundTwoBatch8_sound b h M
  · exact roundTwoBatch9_sound b h M
  · exact roundTwoBatch10_sound b h M
  · exact roundTwoBatch11_sound b h M

end RyserConjecture.Replay
