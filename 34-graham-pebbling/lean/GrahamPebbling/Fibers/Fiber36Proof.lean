import GrahamPebbling.Fibers.Fiber36Leaves0
import GrahamPebbling.Fibers.Fiber36Leaves1
import GrahamPebbling.Fibers.Fiber36Leaves2
namespace GrahamPebbling.Fiber36
open FiberBox
set_option maxRecDepth 32000
set_option maxHeartbeats 0
theorem bound : SquareBoundAt 36 78 := by
  apply finish model 78
  apply FiberBox.split (6 : Fin 114) 8
  · apply FiberBox.split (10 : Fin 114) 8
    · apply FiberBox.split (30 : Fin 114) 8
      · apply FiberBox.split (32 : Fin 114) 8
        · exact part0
        · exact part1
      · exact part2
    · apply FiberBox.split (32 : Fin 114) 8
      · apply FiberBox.split (5 : Fin 114) 8
        · apply FiberBox.split (12 : Fin 114) 16
          · apply FiberBox.split (2 : Fin 114) 8
            · exact part3
            · exact part4
          · apply FiberBox.split (3 : Fin 114) 8
            · apply FiberBox.split (7 : Fin 114) 8
              · apply FiberBox.split (2 : Fin 114) 8
                · apply FiberBox.split (26 : Fin 114) 16
                  · exact part5
                  · apply FiberBox.split (27 : Fin 114) 8
                    · exact part6
                    · apply FiberBox.split (1 : Fin 114) 32
                      · exact part7
                      · exact part8
                · apply FiberBox.split (27 : Fin 114) 8
                  · apply FiberBox.split (26 : Fin 114) 16
                    · exact part9
                    · apply FiberBox.split (30 : Fin 114) 8
                      · apply FiberBox.split (34 : Fin 114) 16
                        · exact part10
                        · exact part11
                      · exact part12
                  · exact part13
              · exact part14
            · exact part15
        · exact part16
      · exact part17
  · exact part18
end GrahamPebbling.Fiber36
