import GrahamPebbling.Fibers.Fiber9Leaves0
import GrahamPebbling.Fibers.Fiber9Leaves1
import GrahamPebbling.Fibers.Fiber9Leaves2
import GrahamPebbling.Fibers.Fiber9Leaves3
import GrahamPebbling.Fibers.Fiber9Leaves4
import GrahamPebbling.Fibers.Fiber9Leaves5
import GrahamPebbling.Fibers.Fiber9Leaves6
import GrahamPebbling.Fibers.Fiber9Leaves7
import GrahamPebbling.Fibers.Fiber9Leaves8
import GrahamPebbling.Fibers.Fiber9Leaves9
import GrahamPebbling.Fibers.Fiber9Leaves10
import GrahamPebbling.Fibers.Fiber9Leaves11
namespace GrahamPebbling.Fiber9
open FiberBox
set_option maxRecDepth 32000
set_option maxHeartbeats 0
theorem bound : SquareBoundAt 9 78 := by
  apply finish model 78
  apply FiberBox.split (6 : Fin 138) 8
  · apply FiberBox.split (5 : Fin 138) 8
    · apply FiberBox.split (7 : Fin 138) 8
      · apply FiberBox.split (3 : Fin 138) 16
        · apply FiberBox.split (18 : Fin 138) 16
          · exact part0
          · apply FiberBox.split (43 : Fin 138) 16
            · exact part1
            · exact part2
        · exact part3
      · apply FiberBox.split (8 : Fin 138) 8
        · apply FiberBox.split (3 : Fin 138) 8
          · apply FiberBox.split (18 : Fin 138) 16
            · exact part4
            · exact part5
          · apply FiberBox.split (42 : Fin 138) 8
            · exact part6
            · exact part7
        · exact part8
    · apply FiberBox.split (43 : Fin 138) 8
      · apply FiberBox.split (37 : Fin 138) 8
        · apply FiberBox.split (40 : Fin 138) 8
          · exact part9
          · exact part10
        · exact part11
      · apply FiberBox.split (8 : Fin 138) 8
        · apply FiberBox.split (7 : Fin 138) 8
          · apply FiberBox.split (3 : Fin 138) 16
            · apply FiberBox.split (18 : Fin 138) 16
              · exact part12
              · apply FiberBox.split (42 : Fin 138) 8
                · exact part13
                · exact part14
            · exact part15
          · apply FiberBox.split (44 : Fin 138) 8
            · exact part16
            · exact part17
        · exact part18
  · apply FiberBox.split (43 : Fin 138) 8
    · apply FiberBox.split (37 : Fin 138) 8
      · apply FiberBox.split (42 : Fin 138) 8
        · apply FiberBox.split (40 : Fin 138) 8
          · apply FiberBox.split (44 : Fin 138) 16
            · exact part19
            · exact part20
          · apply FiberBox.split (44 : Fin 138) 16
            · apply FiberBox.split (55 : Fin 138) 16
              · exact part21
              · apply FiberBox.split (3 : Fin 138) 8
                · exact part22
                · exact part23
            · exact part24
        · apply FiberBox.split (7 : Fin 138) 8
          · apply FiberBox.split (40 : Fin 138) 8
            · exact part25
            · exact part26
          · apply FiberBox.split (40 : Fin 138) 8
            · apply FiberBox.split (44 : Fin 138) 16
              · apply FiberBox.split (55 : Fin 138) 16
                · exact part27
                · apply FiberBox.split (5 : Fin 138) 8
                  · exact part28
                  · exact part29
              · exact part30
            · exact part31
      · exact part32
    · apply FiberBox.split (5 : Fin 138) 8
      · apply FiberBox.split (2 : Fin 138) 8
        · apply FiberBox.split (7 : Fin 138) 8
          · apply FiberBox.split (3 : Fin 138) 16
            · apply FiberBox.split (18 : Fin 138) 16
              · exact part33
              · apply FiberBox.split (40 : Fin 138) 8
                · exact part34
                · apply FiberBox.split (42 : Fin 138) 8
                  · exact part35
                  · exact part36
            · exact part37
          · apply FiberBox.split (3 : Fin 138) 16
            · apply FiberBox.split (18 : Fin 138) 16
              · exact part38
              · apply FiberBox.split (42 : Fin 138) 8
                · apply FiberBox.split (55 : Fin 138) 16
                  · exact part39
                  · apply FiberBox.split (4 : Fin 138) 32
                    · apply FiberBox.split (3 : Fin 138) 8
                      · exact part40
                      · exact part41
                    · exact part42
                · apply FiberBox.split (40 : Fin 138) 8
                  · apply FiberBox.split (55 : Fin 138) 16
                    · exact part43
                    · exact part44
                  · apply FiberBox.split (55 : Fin 138) 16
                    · exact part45
                    · apply FiberBox.split (47 : Fin 138) 32
                      · apply FiberBox.split (4 : Fin 138) 32
                        · exact part46
                        · exact part47
                      · exact part48
            · exact part49
        · exact part50
      · apply FiberBox.split (37 : Fin 138) 8
        · apply FiberBox.split (40 : Fin 138) 8
          · apply FiberBox.split (44 : Fin 138) 8
            · apply FiberBox.split (55 : Fin 138) 16
              · exact part51
              · apply FiberBox.split (7 : Fin 138) 16
                · apply FiberBox.split (18 : Fin 138) 16
                  · exact part52
                  · exact part53
                · exact part54
            · apply FiberBox.split (18 : Fin 138) 16
              · apply FiberBox.split (42 : Fin 138) 8
                · exact part55
                · exact part56
              · apply FiberBox.split (3 : Fin 138) 8
                · apply FiberBox.split (42 : Fin 138) 8
                  · exact part57
                  · apply FiberBox.split (55 : Fin 138) 16
                    · exact part58
                    · apply FiberBox.split (7 : Fin 138) 8
                      · exact part59
                      · exact part60
                · apply FiberBox.split (55 : Fin 138) 16
                  · exact part61
                  · apply FiberBox.split (42 : Fin 138) 8
                    · exact part62
                    · apply FiberBox.split (47 : Fin 138) 32
                      · apply FiberBox.split (43 : Fin 138) 16
                        · apply FiberBox.split (4 : Fin 138) 32
                          · apply FiberBox.split (6 : Fin 138) 16
                            · apply FiberBox.split (44 : Fin 138) 16
                              · apply FiberBox.split (42 : Fin 138) 16
                                · apply FiberBox.split (112 : Fin 138) 5
                                  · apply FiberBox.split (108 : Fin 138) 0
                                    · exact part63
                                    · exact part64
                                  · exact part65
                                · exact part66
                              · exact part67
                            · exact part68
                          · exact part69
                        · exact part70
                      · exact part71
          · apply FiberBox.split (7 : Fin 138) 8
            · apply FiberBox.split (3 : Fin 138) 8
              · apply FiberBox.split (18 : Fin 138) 16
                · exact part72
                · apply FiberBox.split (55 : Fin 138) 16
                  · apply FiberBox.split (42 : Fin 138) 8
                    · exact part73
                    · exact part74
                  · exact part75
              · apply FiberBox.split (18 : Fin 138) 16
                · exact part76
                · apply FiberBox.split (55 : Fin 138) 16
                  · exact part77
                  · apply FiberBox.split (42 : Fin 138) 8
                    · exact part78
                    · apply FiberBox.split (47 : Fin 138) 32
                      · apply FiberBox.split (43 : Fin 138) 16
                        · apply FiberBox.split (4 : Fin 138) 32
                          · apply FiberBox.split (3 : Fin 138) 16
                            · apply FiberBox.split (5 : Fin 138) 16
                              · apply FiberBox.split (6 : Fin 138) 16
                                · apply FiberBox.split (40 : Fin 138) 16
                                  · apply FiberBox.split (42 : Fin 138) 16
                                    · apply FiberBox.split (111 : Fin 138) 4
                                      · apply FiberBox.split (113 : Fin 138) 3
                                        · exact part79
                                        · apply FiberBox.split (44 : Fin 138) 16
                                          · apply FiberBox.split (111 : Fin 138) 3
                                            · exact part80
                                            · exact part81
                                          · exact part82
                                      · apply FiberBox.split (108 : Fin 138) 0
                                        · exact part83
                                        · exact part84
                                    · exact part85
                                  · exact part86
                                · exact part87
                              · exact part88
                            · exact part89
                          · exact part90
                        · exact part91
                      · exact part92
            · apply FiberBox.split (42 : Fin 138) 8
              · apply FiberBox.split (55 : Fin 138) 16
                · exact part93
                · apply FiberBox.split (3 : Fin 138) 8
                  · apply FiberBox.split (18 : Fin 138) 16
                    · exact part94
                    · exact part95
                  · apply FiberBox.split (18 : Fin 138) 16
                    · exact part96
                    · apply FiberBox.split (44 : Fin 138) 8
                      · exact part97
                      · apply FiberBox.split (6 : Fin 138) 16
                        · apply FiberBox.split (47 : Fin 138) 32
                          · apply FiberBox.split (43 : Fin 138) 16
                            · apply FiberBox.split (40 : Fin 138) 16
                              · apply FiberBox.split (44 : Fin 138) 16
                                · apply FiberBox.split (108 : Fin 138) 0
                                  · exact part98
                                  · apply FiberBox.split (5 : Fin 138) 16
                                    · apply FiberBox.split (102 : Fin 138) 4
                                      · exact part99
                                      · apply FiberBox.split (3 : Fin 138) 16
                                        · apply FiberBox.split (118 : Fin 138) 4
                                          · apply FiberBox.split (134 : Fin 138) 4
                                            · apply FiberBox.split (134 : Fin 138) 3
                                              · exact part100
                                              · exact part101
                                            · exact part102
                                          · exact part103
                                        · exact part104
                                    · exact part105
                                · exact part106
                              · exact part107
                            · exact part108
                          · exact part109
                        · exact part110
              · apply FiberBox.split (18 : Fin 138) 16
                · exact part111
                · apply FiberBox.split (55 : Fin 138) 16
                  · exact part112
                  · apply FiberBox.split (3 : Fin 138) 8
                    · apply FiberBox.split (6 : Fin 138) 16
                      · apply FiberBox.split (43 : Fin 138) 16
                        · apply FiberBox.split (47 : Fin 138) 32
                          · apply FiberBox.split (40 : Fin 138) 16
                            · apply FiberBox.split (7 : Fin 138) 16
                              · apply FiberBox.split (5 : Fin 138) 16
                                · apply FiberBox.split (4 : Fin 138) 32
                                  · apply FiberBox.split (42 : Fin 138) 16
                                    · apply FiberBox.split (113 : Fin 138) 4
                                      · apply FiberBox.split (108 : Fin 138) 0
                                        · exact part113
                                        · apply FiberBox.split (8 : Fin 138) 8
                                          · apply FiberBox.split (44 : Fin 138) 8
                                            · exact part114
                                            · exact part115
                                          · exact part116
                                      · exact part117
                                    · exact part118
                                  · exact part119
                                · exact part120
                              · exact part121
                            · exact part122
                          · exact part123
                        · exact part124
                      · exact part125
                    · apply FiberBox.split (6 : Fin 138) 16
                      · apply FiberBox.split (43 : Fin 138) 16
                        · apply FiberBox.split (47 : Fin 138) 32
                          · apply FiberBox.split (5 : Fin 138) 16
                            · apply FiberBox.split (40 : Fin 138) 16
                              · apply FiberBox.split (44 : Fin 138) 16
                                · apply FiberBox.split (4 : Fin 138) 32
                                  · apply FiberBox.split (42 : Fin 138) 16
                                    · apply FiberBox.split (44 : Fin 138) 8
                                      · apply FiberBox.split (118 : Fin 138) 4
                                        · exact part126
                                        · exact part127
                                      · apply FiberBox.split (102 : Fin 138) 4
                                        · apply FiberBox.split (118 : Fin 138) 4
                                          · apply FiberBox.split (126 : Fin 138) 4
                                            · apply FiberBox.split (7 : Fin 138) 16
                                              · apply FiberBox.split (3 : Fin 138) 16
                                                · apply FiberBox.split (113 : Fin 138) 4
                                                  · exact part128
                                                  · exact part129
                                                · exact part130
                                              · exact part131
                                            · apply FiberBox.split (124 : Fin 138) 0
                                              · exact part132
                                              · apply FiberBox.split (112 : Fin 138) 5
                                                · exact part133
                                                · exact part134
                                          · apply FiberBox.split (93 : Fin 138) 0
                                            · apply FiberBox.split (113 : Fin 138) 4
                                              · apply FiberBox.split (7 : Fin 138) 16
                                                · apply FiberBox.split (134 : Fin 138) 4
                                                  · apply FiberBox.split (113 : Fin 138) 3
                                                    · exact part135
                                                    · exact part136
                                                  · exact part137
                                                · exact part138
                                              · exact part139
                                            · apply FiberBox.split (108 : Fin 138) 0
                                              · apply FiberBox.split (7 : Fin 138) 16
                                                · apply FiberBox.split (96 : Fin 138) 0
                                                  · exact part140
                                                  · exact part141
                                                · exact part142
                                              · exact part143
                                        · apply FiberBox.split (3 : Fin 138) 16
                                          · apply FiberBox.split (93 : Fin 138) 0
                                            · apply FiberBox.split (100 : Fin 138) 0
                                              · exact part144
                                              · exact part145
                                            · apply FiberBox.split (8 : Fin 138) 8
                                              · apply FiberBox.split (96 : Fin 138) 0
                                                · apply FiberBox.split (113 : Fin 138) 3
                                                  · exact part146
                                                  · apply FiberBox.split (118 : Fin 138) 4
                                                    · exact part147
                                                    · exact part148
                                                · exact part149
                                              · exact part150
                                          · exact part151
                                    · exact part152
                                  · exact part153
                                · exact part154
                              · exact part155
                            · exact part156
                          · exact part157
                        · exact part158
                      · exact part159
        · exact part160
end GrahamPebbling.Fiber9
