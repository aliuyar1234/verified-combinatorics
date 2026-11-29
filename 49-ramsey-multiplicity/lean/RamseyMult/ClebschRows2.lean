import RamseyMult.Cayley
namespace RamseyMult.Cayley
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check_weight_3 : fastRow weight 3 = 5765165618616 := rfl
theorem check_weight_32 : fastRow weight 32 = 2799934574448 := rfl
theorem check_weight_49 : fastRow weight 49 = 4245245595648 := rfl
theorem check_weight_67 : fastRow weight 67 = 0 := rfl
theorem check_weight_96 : fastRow weight 96 = 0 := rfl
theorem check_weight_113 : fastRow weight 113 = 0 := rfl
theorem check_blue_3 : fastRow blue 3 = 0 := rfl
theorem check_blue_32 : fastRow blue 32 = 2413551770336 := rfl
theorem check_blue_49 : fastRow blue 49 = 1191653782056 := rfl
theorem check_blue_67 : fastRow blue 67 = 4887482264828 := rfl
theorem check_blue_96 : fastRow blue 96 = 5555991153268 := rfl
theorem check_blue_113 : fastRow blue 113 = 5195141473568 := rfl
end RamseyMult.Cayley
