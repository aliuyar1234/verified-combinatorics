import RamseyMult.Cayley
namespace RamseyMult.Cayley
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem check_weight_1 : fastRow weight 1 = 0 := rfl
theorem check_weight_19 : fastRow weight 19 = 0 := rfl
theorem check_weight_48 : fastRow weight 48 = 4245245595648 := rfl
theorem check_weight_65 : fastRow weight 65 = 5167897002268 := rfl
theorem check_weight_83 : fastRow weight 83 = 5162521577794 := rfl
theorem check_weight_112 : fastRow weight 112 = 0 := rfl
theorem check_blue_1 : fastRow blue 1 = 5370645548768 := rfl
theorem check_blue_19 : fastRow blue 19 = 5333340208664 := rfl
theorem check_blue_48 : fastRow blue 48 = 1191653782056 := rfl
theorem check_blue_65 : fastRow blue 65 = 0 := rfl
theorem check_blue_83 : fastRow blue 83 = 0 := rfl
theorem check_blue_112 : fastRow blue 112 = 5195141473568 := rfl
end RamseyMult.Cayley
