import CaccettaHaggkvist.Neighborhood
import CaccettaHaggkvist.FlagBlock0
import CaccettaHaggkvist.FlagBlock1
import CaccettaHaggkvist.FlagBlock2
import CaccettaHaggkvist.FlagBlock3
import CaccettaHaggkvist.FlagBlock6
import CaccettaHaggkvist.FlagBlock7
import CaccettaHaggkvist.FlagBlock9
import CaccettaHaggkvist.FlagBlock10
import CaccettaHaggkvist.FlagBlock11
import CaccettaHaggkvist.FlagBlock14

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
def weight_0 : E → Nat
  | .z => (77948649377978)
  | .f => (276005478)
  | .b => (276005478)
def weight_1 : E → Nat
  | .z => (276005478)
  | .f => (73340401454155)
  | .b => (13727222687437)
def weight_2 : E → Nat
  | .z => (276005478)
  | .f => (13727222687437)
  | .b => (19170447149429)
def weight_3 : E → E → Nat
  | .z => weight_0
  | .f => weight_1
  | .b => weight_2
def weight_4 : E → Nat
  | .z => (276005478)
  | .f => (13727222687437)
  | .b => (73340401454155)
def weight_5 : E → Nat
  | .z => (19170447149429)
  | .f => (28422928780690)
  | .b => (28422928780690)
def weight_6 : E → Nat
  | .z => (13727222687437)
  | .f => (0)
  | .b => (28422928780690)
def weight_7 : E → E → Nat
  | .z => weight_4
  | .f => weight_5
  | .b => weight_6
def weight_8 : E → Nat
  | .z => (276005478)
  | .f => (19170447149429)
  | .b => (13727222687437)
def weight_9 : E → Nat
  | .z => (13727222687437)
  | .f => (28422928780690)
  | .b => (0)
def weight_10 : E → Nat
  | .z => (73340401454155)
  | .f => (28422928780690)
  | .b => (28422928780690)
def weight_11 : E → E → Nat
  | .z => weight_8
  | .f => weight_9
  | .b => weight_10
def weight_12 : E → E → E → Nat
  | .z => weight_3
  | .f => weight_7
  | .b => weight_11
def weight_13 : E → Nat
  | .z => (119832781)
  | .f => (48071764375745)
  | .b => (316696882)
def weight_14 : E → Nat
  | .z => (48071764375745)
  | .f => (1326094521)
  | .b => (96534128)
def weight_15 : E → Nat
  | .z => (316696882)
  | .f => (96534128)
  | .b => (1084916638104)
def weight_16 : E → E → Nat
  | .z => weight_13
  | .f => weight_14
  | .b => weight_15
def weight_17 : E → Nat
  | .z => (161723635)
  | .f => (180627265)
  | .b => (6623212963219)
def weight_18 : E → Nat
  | .z => (67384733785672)
  | .f => (109254066)
  | .b => (183603264)
def weight_19 : E → Nat
  | .z => (35667663371384)
  | .f => (0)
  | .b => (38025068)
def weight_20 : E → E → Nat
  | .z => weight_17
  | .f => weight_18
  | .b => weight_19
def weight_21 : E → Nat
  | .z => (161723635)
  | .f => (67384733785672)
  | .b => (35667663371384)
def weight_22 : E → Nat
  | .z => (180627265)
  | .f => (109254066)
  | .b => (0)
def weight_23 : E → Nat
  | .z => (6623212963219)
  | .f => (183603264)
  | .b => (38025068)
def weight_24 : E → E → Nat
  | .z => weight_21
  | .f => weight_22
  | .b => weight_23
def weight_25 : E → E → E → Nat
  | .z => weight_16
  | .f => weight_20
  | .b => weight_24
def weight_26 : E → Nat
  | .z => (157196181321551)
  | .f => (137084881849953)
  | .b => (18779521290601)
def weight_27 : E → Nat
  | .z => (137084881849953)
  | .f => (50969767680435)
  | .b => (22433769826319)
def weight_28 : E → Nat
  | .z => (18779521290601)
  | .f => (22433769826319)
  | .b => (120923168442485)
def weight_29 : E → E → Nat
  | .z => weight_26
  | .f => weight_27
  | .b => weight_28
def weight_30 : E → Nat
  | .z => (64767474414060)
  | .f => (32752781332672)
  | .b => (143891131633518)
def weight_31 : E → Nat
  | .z => (127217878044377)
  | .f => (2839744499)
  | .b => (34295228829411)
def weight_32 : E → Nat
  | .z => (18868190484188)
  | .f => (0)
  | .b => (143781292663077)
def weight_33 : E → E → Nat
  | .z => weight_30
  | .f => weight_31
  | .b => weight_32
def weight_34 : E → Nat
  | .z => (64767474414060)
  | .f => (127217878044377)
  | .b => (18868190484188)
def weight_35 : E → Nat
  | .z => (32752781332672)
  | .f => (2839744499)
  | .b => (0)
def weight_36 : E → Nat
  | .z => (143891131633518)
  | .f => (34295228829411)
  | .b => (143781292663077)
def weight_37 : E → E → Nat
  | .z => weight_34
  | .f => weight_35
  | .b => weight_36
def weight_38 : E → E → E → Nat
  | .z => weight_29
  | .f => weight_33
  | .b => weight_37
def weight_39 : E → E → E → E → Nat
  | .z => weight_12
  | .f => weight_25
  | .b => weight_38
def weight_40 : E → Nat
  | .z => (119832781)
  | .f => (316696882)
  | .b => (48071764375745)
def weight_41 : E → Nat
  | .z => (161723635)
  | .f => (6623212963219)
  | .b => (180627265)
def weight_42 : E → Nat
  | .z => (161723635)
  | .f => (35667663371384)
  | .b => (67384733785672)
def weight_43 : E → E → Nat
  | .z => weight_40
  | .f => weight_41
  | .b => weight_42
def weight_44 : E → Nat
  | .z => (48071764375745)
  | .f => (96534128)
  | .b => (1326094521)
def weight_45 : E → Nat
  | .z => (67384733785672)
  | .f => (183603264)
  | .b => (109254066)
def weight_46 : E → Nat
  | .z => (180627265)
  | .f => (0)
  | .b => (109254066)
def weight_47 : E → E → Nat
  | .z => weight_44
  | .f => weight_45
  | .b => weight_46
def weight_48 : E → Nat
  | .z => (316696882)
  | .f => (1084916638104)
  | .b => (96534128)
def weight_49 : E → Nat
  | .z => (35667663371384)
  | .f => (38025068)
  | .b => (0)
def weight_50 : E → Nat
  | .z => (6623212963219)
  | .f => (38025068)
  | .b => (183603264)
def weight_51 : E → E → Nat
  | .z => weight_48
  | .f => weight_49
  | .b => weight_50
def weight_52 : E → E → E → Nat
  | .z => weight_43
  | .f => weight_47
  | .b => weight_51
def weight_53 : E → Nat
  | .z => (301993818)
  | .f => (7982137327009)
  | .b => (7982137327009)
def weight_54 : E → Nat
  | .z => (1034965307)
  | .f => (241528185)
  | .b => (82761376)
def weight_55 : E → Nat
  | .z => (181416339)
  | .f => (17556736)
  | .b => (2316399249)
def weight_56 : E → E → Nat
  | .z => weight_53
  | .f => weight_54
  | .b => weight_55
def weight_57 : E → Nat
  | .z => (1034965307)
  | .f => (82761376)
  | .b => (241528185)
def weight_58 : E → Nat
  | .z => (606210141)
  | .f => (81328346)
  | .b => (81328346)
def weight_59 : E → Nat
  | .z => (103073804)
  | .f => (0)
  | .b => (104717993)
def weight_60 : E → E → Nat
  | .z => weight_57
  | .f => weight_58
  | .b => weight_59
def weight_61 : E → Nat
  | .z => (181416339)
  | .f => (2316399249)
  | .b => (17556736)
def weight_62 : E → Nat
  | .z => (103073804)
  | .f => (104717993)
  | .b => (0)
def weight_63 : E → Nat
  | .z => (820022429)
  | .f => (32614177)
  | .b => (32614177)
def weight_64 : E → E → Nat
  | .z => weight_61
  | .f => weight_62
  | .b => weight_63
def weight_65 : E → E → E → Nat
  | .z => weight_56
  | .f => weight_60
  | .b => weight_64
def weight_66 : E → Nat
  | .z => (78174872598920)
  | .f => (0)
  | .b => (67989955)
def weight_67 : E → Nat
  | .z => (59089998086139)
  | .f => (0)
  | .b => (50226465)
def weight_68 : E → Nat
  | .z => (30725444674267)
  | .f => (0)
  | .b => (1537443138)
def weight_69 : E → E → Nat
  | .z => weight_66
  | .f => weight_67
  | .b => weight_68
def weight_70 : E → Nat
  | .z => (67837436578281)
  | .f => (0)
  | .b => (14283394256666)
def weight_71 : E → Nat
  | .z => (89725997122217)
  | .f => (0)
  | .b => (52062541194478)
def weight_72 : E → Nat
  | .z => (593995093)
  | .f => (0)
  | .b => (7096881878)
def weight_73 : E → E → Nat
  | .z => weight_70
  | .f => weight_71
  | .b => weight_72
def weight_74 : E → Nat
  | .z => (37289919503351)
  | .f => (0)
  | .b => (19103296625851)
def weight_75 : E → Nat
  | .z => (31542087)
  | .f => (0)
  | .b => (0)
def weight_76 : E → Nat
  | .z => (117945213605683)
  | .f => (0)
  | .b => (2437181661391)
def weight_77 : E → E → Nat
  | .z => weight_74
  | .f => weight_75
  | .b => weight_76
def weight_78 : E → E → E → Nat
  | .z => weight_69
  | .f => weight_73
  | .b => weight_77
def weight_79 : E → E → E → E → Nat
  | .z => weight_52
  | .f => weight_65
  | .b => weight_78
def weight_80 : E → Nat
  | .z => (157196181321551)
  | .f => (18779521290601)
  | .b => (137084881849953)
def weight_81 : E → Nat
  | .z => (64767474414060)
  | .f => (143891131633518)
  | .b => (32752781332672)
def weight_82 : E → Nat
  | .z => (64767474414060)
  | .f => (18868190484188)
  | .b => (127217878044377)
def weight_83 : E → E → Nat
  | .z => weight_80
  | .f => weight_81
  | .b => weight_82
def weight_84 : E → Nat
  | .z => (137084881849953)
  | .f => (22433769826319)
  | .b => (50969767680435)
def weight_85 : E → Nat
  | .z => (127217878044377)
  | .f => (34295228829411)
  | .b => (2839744499)
def weight_86 : E → Nat
  | .z => (32752781332672)
  | .f => (0)
  | .b => (2839744499)
def weight_87 : E → E → Nat
  | .z => weight_84
  | .f => weight_85
  | .b => weight_86
def weight_88 : E → Nat
  | .z => (18779521290601)
  | .f => (120923168442485)
  | .b => (22433769826319)
def weight_89 : E → Nat
  | .z => (18868190484188)
  | .f => (143781292663077)
  | .b => (0)
def weight_90 : E → Nat
  | .z => (143891131633518)
  | .f => (143781292663077)
  | .b => (34295228829411)
def weight_91 : E → E → Nat
  | .z => weight_88
  | .f => weight_89
  | .b => weight_90
def weight_92 : E → E → E → Nat
  | .z => weight_83
  | .f => weight_87
  | .b => weight_91
def weight_93 : E → Nat
  | .z => (78174872598920)
  | .f => (67989955)
  | .b => (0)
def weight_94 : E → Nat
  | .z => (67837436578281)
  | .f => (14283394256666)
  | .b => (0)
def weight_95 : E → Nat
  | .z => (37289919503351)
  | .f => (19103296625851)
  | .b => (0)
def weight_96 : E → E → Nat
  | .z => weight_93
  | .f => weight_94
  | .b => weight_95
def weight_97 : E → Nat
  | .z => (59089998086139)
  | .f => (50226465)
  | .b => (0)
def weight_98 : E → Nat
  | .z => (89725997122217)
  | .f => (52062541194478)
  | .b => (0)
def weight_99 : E → E → Nat
  | .z => weight_97
  | .f => weight_98
  | .b => weight_75
def weight_100 : E → Nat
  | .z => (30725444674267)
  | .f => (1537443138)
  | .b => (0)
def weight_101 : E → Nat
  | .z => (593995093)
  | .f => (7096881878)
  | .b => (0)
def weight_102 : E → Nat
  | .z => (117945213605683)
  | .f => (2437181661391)
  | .b => (0)
def weight_103 : E → E → Nat
  | .z => weight_100
  | .f => weight_101
  | .b => weight_102
def weight_104 : E → E → E → Nat
  | .z => weight_96
  | .f => weight_99
  | .b => weight_103
def weight_105 : E → Nat
  | .z => (1125808231)
  | .f => (38096283543729)
  | .b => (38096283543729)
def weight_106 : E → Nat
  | .z => (9051225779630)
  | .f => (377702150)
  | .b => (75997443976029)
def weight_107 : E → Nat
  | .z => (9658347723)
  | .f => (5470405942)
  | .b => (138276542119482)
def weight_108 : E → E → Nat
  | .z => weight_105
  | .f => weight_106
  | .b => weight_107
def weight_109 : E → Nat
  | .z => (9051225779630)
  | .f => (75997443976029)
  | .b => (377702150)
def weight_110 : E → Nat
  | .z => (107596873372427)
  | .f => (83014465)
  | .b => (83014465)
def weight_111 : E → Nat
  | .z => (2181916819)
  | .f => (0)
  | .b => (24380358296699)
def weight_112 : E → E → Nat
  | .z => weight_109
  | .f => weight_110
  | .b => weight_111
def weight_113 : E → Nat
  | .z => (9658347723)
  | .f => (138276542119482)
  | .b => (5470405942)
def weight_114 : E → Nat
  | .z => (2181916819)
  | .f => (24380358296699)
  | .b => (0)
def weight_115 : E → Nat
  | .z => (157570629769436)
  | .f => (113886456305479)
  | .b => (113886456305479)
def weight_116 : E → E → Nat
  | .z => weight_113
  | .f => weight_114
  | .b => weight_115
def weight_117 : E → E → E → Nat
  | .z => weight_108
  | .f => weight_112
  | .b => weight_116
def weight_118 : E → E → E → E → Nat
  | .z => weight_92
  | .f => weight_104
  | .b => weight_117
def weight_119 : E → E → E → E → E → Nat
  | .z => weight_39
  | .f => weight_79
  | .b => weight_118
def weight_120 : E → Nat
  | .z => (119832781)
  | .f => (161723635)
  | .b => (161723635)
def weight_121 : E → Nat
  | .z => (316696882)
  | .f => (6623212963219)
  | .b => (35667663371384)
def weight_122 : E → Nat
  | .z => (48071764375745)
  | .f => (180627265)
  | .b => (67384733785672)
def weight_123 : E → E → Nat
  | .z => weight_120
  | .f => weight_121
  | .b => weight_122
def weight_124 : E → Nat
  | .z => (316696882)
  | .f => (35667663371384)
  | .b => (6623212963219)
def weight_125 : E → Nat
  | .z => (1084916638104)
  | .f => (38025068)
  | .b => (38025068)
def weight_126 : E → Nat
  | .z => (96534128)
  | .f => (0)
  | .b => (183603264)
def weight_127 : E → E → Nat
  | .z => weight_124
  | .f => weight_125
  | .b => weight_126
def weight_128 : E → Nat
  | .z => (48071764375745)
  | .f => (67384733785672)
  | .b => (180627265)
def weight_129 : E → Nat
  | .z => (96534128)
  | .f => (183603264)
  | .b => (0)
def weight_130 : E → Nat
  | .z => (1326094521)
  | .f => (109254066)
  | .b => (109254066)
def weight_131 : E → E → Nat
  | .z => weight_128
  | .f => weight_129
  | .b => weight_130
def weight_132 : E → E → E → Nat
  | .z => weight_123
  | .f => weight_127
  | .b => weight_131
def weight_133 : E → Nat
  | .z => (301993818)
  | .f => (1034965307)
  | .b => (181416339)
def weight_134 : E → Nat
  | .z => (7982137327009)
  | .f => (241528185)
  | .b => (17556736)
def weight_135 : E → Nat
  | .z => (7982137327009)
  | .f => (82761376)
  | .b => (2316399249)
def weight_136 : E → E → Nat
  | .z => weight_133
  | .f => weight_134
  | .b => weight_135
def weight_137 : E → Nat
  | .z => (181416339)
  | .f => (103073804)
  | .b => (820022429)
def weight_138 : E → Nat
  | .z => (2316399249)
  | .f => (104717993)
  | .b => (32614177)
def weight_139 : E → Nat
  | .z => (17556736)
  | .f => (0)
  | .b => (32614177)
def weight_140 : E → E → Nat
  | .z => weight_137
  | .f => weight_138
  | .b => weight_139
def weight_141 : E → Nat
  | .z => (1034965307)
  | .f => (606210141)
  | .b => (103073804)
def weight_142 : E → Nat
  | .z => (82761376)
  | .f => (81328346)
  | .b => (0)
def weight_143 : E → Nat
  | .z => (241528185)
  | .f => (81328346)
  | .b => (104717993)
def weight_144 : E → E → Nat
  | .z => weight_141
  | .f => weight_142
  | .b => weight_143
def weight_145 : E → E → E → Nat
  | .z => weight_136
  | .f => weight_140
  | .b => weight_144
def weight_146 : E → Nat
  | .z => (78174872598920)
  | .f => (59089998086139)
  | .b => (30725444674267)
def weight_147 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (0)
def weight_148 : E → Nat
  | .z => (67989955)
  | .f => (50226465)
  | .b => (1537443138)
def weight_149 : E → E → Nat
  | .z => weight_146
  | .f => weight_147
  | .b => weight_148
def weight_150 : E → Nat
  | .z => (37289919503351)
  | .f => (31542087)
  | .b => (117945213605683)
def weight_151 : E → Nat
  | .z => (19103296625851)
  | .f => (0)
  | .b => (2437181661391)
def weight_152 : E → E → Nat
  | .z => weight_150
  | .f => weight_147
  | .b => weight_151
def weight_153 : E → Nat
  | .z => (67837436578281)
  | .f => (89725997122217)
  | .b => (593995093)
def weight_154 : E → Nat
  | .z => (14283394256666)
  | .f => (52062541194478)
  | .b => (7096881878)
def weight_155 : E → E → Nat
  | .z => weight_153
  | .f => weight_147
  | .b => weight_154
def weight_156 : E → E → E → Nat
  | .z => weight_149
  | .f => weight_152
  | .b => weight_155
def weight_157 : E → E → E → E → Nat
  | .z => weight_132
  | .f => weight_145
  | .b => weight_156
def weight_158 : E → Nat
  | .z => (301993818)
  | .f => (181416339)
  | .b => (1034965307)
def weight_159 : E → Nat
  | .z => (181416339)
  | .f => (820022429)
  | .b => (103073804)
def weight_160 : E → Nat
  | .z => (1034965307)
  | .f => (103073804)
  | .b => (606210141)
def weight_161 : E → E → Nat
  | .z => weight_158
  | .f => weight_159
  | .b => weight_160
def weight_162 : E → Nat
  | .z => (7982137327009)
  | .f => (17556736)
  | .b => (241528185)
def weight_163 : E → Nat
  | .z => (2316399249)
  | .f => (32614177)
  | .b => (104717993)
def weight_164 : E → Nat
  | .z => (82761376)
  | .f => (0)
  | .b => (81328346)
def weight_165 : E → E → Nat
  | .z => weight_162
  | .f => weight_163
  | .b => weight_164
def weight_166 : E → Nat
  | .z => (7982137327009)
  | .f => (2316399249)
  | .b => (82761376)
def weight_167 : E → Nat
  | .z => (17556736)
  | .f => (32614177)
  | .b => (0)
def weight_168 : E → Nat
  | .z => (241528185)
  | .f => (104717993)
  | .b => (81328346)
def weight_169 : E → E → Nat
  | .z => weight_166
  | .f => weight_167
  | .b => weight_168
def weight_170 : E → E → E → Nat
  | .z => weight_161
  | .f => weight_165
  | .b => weight_169
def weight_171 : E → Nat
  | .z => (247559454)
  | .f => (165897125)
  | .b => (165897125)
def weight_172 : E → Nat
  | .z => (165897125)
  | .f => (393001911)
  | .b => (43745976)
def weight_173 : E → Nat
  | .z => (165897125)
  | .f => (43745976)
  | .b => (150251725)
def weight_174 : E → E → Nat
  | .z => weight_171
  | .f => weight_172
  | .b => weight_173
def weight_175 : E → Nat
  | .z => (165897125)
  | .f => (43745976)
  | .b => (393001911)
def weight_176 : E → Nat
  | .z => (150251725)
  | .f => (14647199)
  | .b => (14647199)
def weight_177 : E → Nat
  | .z => (43745976)
  | .f => (0)
  | .b => (14647199)
def weight_178 : E → E → Nat
  | .z => weight_175
  | .f => weight_176
  | .b => weight_177
def weight_179 : E → Nat
  | .z => (165897125)
  | .f => (150251725)
  | .b => (43745976)
def weight_180 : E → Nat
  | .z => (43745976)
  | .f => (14647199)
  | .b => (0)
def weight_181 : E → Nat
  | .z => (393001911)
  | .f => (14647199)
  | .b => (14647199)
def weight_182 : E → E → Nat
  | .z => weight_179
  | .f => weight_180
  | .b => weight_181
def weight_183 : E → E → E → Nat
  | .z => weight_174
  | .f => weight_178
  | .b => weight_182
def weight_184 : E → Nat
  | .z => (191727974371661)
  | .f => (0)
  | .b => (198252992868477)
def weight_185 : E → Nat
  | .z => (198252992868477)
  | .f => (0)
  | .b => (110066525171822)
def weight_186 : E → E → Nat
  | .z => weight_184
  | .f => weight_147
  | .b => weight_185
def weight_187 : E → Nat
  | .z => (76545006)
  | .f => (0)
  | .b => (48961906016152)
def weight_188 : E → Nat
  | .z => (21695534)
  | .f => (0)
  | .b => (28531263)
def weight_189 : E → E → Nat
  | .z => weight_187
  | .f => weight_147
  | .b => weight_188
def weight_190 : E → Nat
  | .z => (76545006)
  | .f => (0)
  | .b => (21695534)
def weight_191 : E → Nat
  | .z => (48961906016152)
  | .f => (0)
  | .b => (28531263)
def weight_192 : E → E → Nat
  | .z => weight_190
  | .f => weight_147
  | .b => weight_191
def weight_193 : E → E → E → Nat
  | .z => weight_186
  | .f => weight_189
  | .b => weight_192
def weight_194 : E → E → E → E → Nat
  | .z => weight_170
  | .f => weight_183
  | .b => weight_193
def weight_195 : E → Nat
  | .z => (78174872598920)
  | .f => (30725444674267)
  | .b => (59089998086139)
def weight_196 : E → Nat
  | .z => (37289919503351)
  | .f => (117945213605683)
  | .b => (31542087)
def weight_197 : E → Nat
  | .z => (67837436578281)
  | .f => (593995093)
  | .b => (89725997122217)
def weight_198 : E → E → Nat
  | .z => weight_195
  | .f => weight_196
  | .b => weight_197
def weight_199 : E → E → Nat
  | .z => weight_147
  | .f => weight_147
  | .b => weight_147
def weight_200 : E → Nat
  | .z => (67989955)
  | .f => (1537443138)
  | .b => (50226465)
def weight_201 : E → Nat
  | .z => (19103296625851)
  | .f => (2437181661391)
  | .b => (0)
def weight_202 : E → Nat
  | .z => (14283394256666)
  | .f => (7096881878)
  | .b => (52062541194478)
def weight_203 : E → E → Nat
  | .z => weight_200
  | .f => weight_201
  | .b => weight_202
def weight_204 : E → E → E → Nat
  | .z => weight_198
  | .f => weight_199
  | .b => weight_203
def weight_205 : E → Nat
  | .z => (191727974371661)
  | .f => (198252992868477)
  | .b => (0)
def weight_206 : E → Nat
  | .z => (76545006)
  | .f => (48961906016152)
  | .b => (0)
def weight_207 : E → Nat
  | .z => (76545006)
  | .f => (21695534)
  | .b => (0)
def weight_208 : E → E → Nat
  | .z => weight_205
  | .f => weight_206
  | .b => weight_207
def weight_209 : E → Nat
  | .z => (198252992868477)
  | .f => (110066525171822)
  | .b => (0)
def weight_210 : E → Nat
  | .z => (21695534)
  | .f => (28531263)
  | .b => (0)
def weight_211 : E → Nat
  | .z => (48961906016152)
  | .f => (28531263)
  | .b => (0)
def weight_212 : E → E → Nat
  | .z => weight_209
  | .f => weight_210
  | .b => weight_211
def weight_213 : E → E → E → Nat
  | .z => weight_208
  | .f => weight_199
  | .b => weight_212
def weight_214 : E → Nat
  | .z => (178922498)
  | .f => (948807330)
  | .b => (948807330)
def weight_215 : E → Nat
  | .z => (195064464)
  | .f => (24437320696112)
  | .b => (14223797909990)
def weight_216 : E → E → Nat
  | .z => weight_214
  | .f => weight_147
  | .b => weight_215
def weight_217 : E → Nat
  | .z => (195064464)
  | .f => (14223797909990)
  | .b => (24437320696112)
def weight_218 : E → Nat
  | .z => (186257027)
  | .f => (43542800)
  | .b => (43542800)
def weight_219 : E → E → Nat
  | .z => weight_217
  | .f => weight_147
  | .b => weight_218
def weight_220 : E → E → E → Nat
  | .z => weight_216
  | .f => weight_199
  | .b => weight_219
def weight_221 : E → E → E → E → Nat
  | .z => weight_204
  | .f => weight_213
  | .b => weight_220
def weight_222 : E → E → E → E → E → Nat
  | .z => weight_157
  | .f => weight_194
  | .b => weight_221
def weight_223 : E → Nat
  | .z => (157196181321551)
  | .f => (64767474414060)
  | .b => (64767474414060)
def weight_224 : E → Nat
  | .z => (18779521290601)
  | .f => (143891131633518)
  | .b => (18868190484188)
def weight_225 : E → Nat
  | .z => (137084881849953)
  | .f => (32752781332672)
  | .b => (127217878044377)
def weight_226 : E → E → Nat
  | .z => weight_223
  | .f => weight_224
  | .b => weight_225
def weight_227 : E → Nat
  | .z => (18779521290601)
  | .f => (18868190484188)
  | .b => (143891131633518)
def weight_228 : E → Nat
  | .z => (120923168442485)
  | .f => (143781292663077)
  | .b => (143781292663077)
def weight_229 : E → Nat
  | .z => (22433769826319)
  | .f => (0)
  | .b => (34295228829411)
def weight_230 : E → E → Nat
  | .z => weight_227
  | .f => weight_228
  | .b => weight_229
def weight_231 : E → Nat
  | .z => (137084881849953)
  | .f => (127217878044377)
  | .b => (32752781332672)
def weight_232 : E → Nat
  | .z => (22433769826319)
  | .f => (34295228829411)
  | .b => (0)
def weight_233 : E → Nat
  | .z => (50969767680435)
  | .f => (2839744499)
  | .b => (2839744499)
def weight_234 : E → E → Nat
  | .z => weight_231
  | .f => weight_232
  | .b => weight_233
def weight_235 : E → E → E → Nat
  | .z => weight_226
  | .f => weight_230
  | .b => weight_234
def weight_236 : E → Nat
  | .z => (78174872598920)
  | .f => (67837436578281)
  | .b => (37289919503351)
def weight_237 : E → Nat
  | .z => (67989955)
  | .f => (14283394256666)
  | .b => (19103296625851)
def weight_238 : E → E → Nat
  | .z => weight_236
  | .f => weight_237
  | .b => weight_147
def weight_239 : E → Nat
  | .z => (30725444674267)
  | .f => (593995093)
  | .b => (117945213605683)
def weight_240 : E → Nat
  | .z => (1537443138)
  | .f => (7096881878)
  | .b => (2437181661391)
def weight_241 : E → E → Nat
  | .z => weight_239
  | .f => weight_240
  | .b => weight_147
def weight_242 : E → Nat
  | .z => (59089998086139)
  | .f => (89725997122217)
  | .b => (31542087)
def weight_243 : E → Nat
  | .z => (50226465)
  | .f => (52062541194478)
  | .b => (0)
def weight_244 : E → E → Nat
  | .z => weight_242
  | .f => weight_243
  | .b => weight_147
def weight_245 : E → E → E → Nat
  | .z => weight_238
  | .f => weight_241
  | .b => weight_244
def weight_246 : E → Nat
  | .z => (1125808231)
  | .f => (9051225779630)
  | .b => (9658347723)
def weight_247 : E → Nat
  | .z => (38096283543729)
  | .f => (377702150)
  | .b => (5470405942)
def weight_248 : E → Nat
  | .z => (38096283543729)
  | .f => (75997443976029)
  | .b => (138276542119482)
def weight_249 : E → E → Nat
  | .z => weight_246
  | .f => weight_247
  | .b => weight_248
def weight_250 : E → Nat
  | .z => (9658347723)
  | .f => (2181916819)
  | .b => (157570629769436)
def weight_251 : E → Nat
  | .z => (138276542119482)
  | .f => (24380358296699)
  | .b => (113886456305479)
def weight_252 : E → Nat
  | .z => (5470405942)
  | .f => (0)
  | .b => (113886456305479)
def weight_253 : E → E → Nat
  | .z => weight_250
  | .f => weight_251
  | .b => weight_252
def weight_254 : E → Nat
  | .z => (9051225779630)
  | .f => (107596873372427)
  | .b => (2181916819)
def weight_255 : E → Nat
  | .z => (75997443976029)
  | .f => (83014465)
  | .b => (0)
def weight_256 : E → Nat
  | .z => (377702150)
  | .f => (83014465)
  | .b => (24380358296699)
def weight_257 : E → E → Nat
  | .z => weight_254
  | .f => weight_255
  | .b => weight_256
def weight_258 : E → E → E → Nat
  | .z => weight_249
  | .f => weight_253
  | .b => weight_257
def weight_259 : E → E → E → E → Nat
  | .z => weight_235
  | .f => weight_245
  | .b => weight_258
def weight_260 : E → Nat
  | .z => (78174872598920)
  | .f => (37289919503351)
  | .b => (67837436578281)
def weight_261 : E → Nat
  | .z => (30725444674267)
  | .f => (117945213605683)
  | .b => (593995093)
def weight_262 : E → Nat
  | .z => (59089998086139)
  | .f => (31542087)
  | .b => (89725997122217)
def weight_263 : E → E → Nat
  | .z => weight_260
  | .f => weight_261
  | .b => weight_262
def weight_264 : E → Nat
  | .z => (67989955)
  | .f => (19103296625851)
  | .b => (14283394256666)
def weight_265 : E → Nat
  | .z => (1537443138)
  | .f => (2437181661391)
  | .b => (7096881878)
def weight_266 : E → Nat
  | .z => (50226465)
  | .f => (0)
  | .b => (52062541194478)
def weight_267 : E → E → Nat
  | .z => weight_264
  | .f => weight_265
  | .b => weight_266
def weight_268 : E → E → E → Nat
  | .z => weight_263
  | .f => weight_267
  | .b => weight_199
def weight_269 : E → Nat
  | .z => (191727974371661)
  | .f => (76545006)
  | .b => (76545006)
def weight_270 : E → Nat
  | .z => (198252992868477)
  | .f => (48961906016152)
  | .b => (21695534)
def weight_271 : E → E → Nat
  | .z => weight_269
  | .f => weight_270
  | .b => weight_147
def weight_272 : E → Nat
  | .z => (198252992868477)
  | .f => (21695534)
  | .b => (48961906016152)
def weight_273 : E → Nat
  | .z => (110066525171822)
  | .f => (28531263)
  | .b => (28531263)
def weight_274 : E → E → Nat
  | .z => weight_272
  | .f => weight_273
  | .b => weight_147
def weight_275 : E → E → E → Nat
  | .z => weight_271
  | .f => weight_274
  | .b => weight_199
def weight_276 : E → Nat
  | .z => (178922498)
  | .f => (0)
  | .b => (195064464)
def weight_277 : E → Nat
  | .z => (948807330)
  | .f => (0)
  | .b => (24437320696112)
def weight_278 : E → Nat
  | .z => (948807330)
  | .f => (0)
  | .b => (14223797909990)
def weight_279 : E → E → Nat
  | .z => weight_276
  | .f => weight_277
  | .b => weight_278
def weight_280 : E → Nat
  | .z => (195064464)
  | .f => (0)
  | .b => (186257027)
def weight_281 : E → Nat
  | .z => (14223797909990)
  | .f => (0)
  | .b => (43542800)
def weight_282 : E → Nat
  | .z => (24437320696112)
  | .f => (0)
  | .b => (43542800)
def weight_283 : E → E → Nat
  | .z => weight_280
  | .f => weight_281
  | .b => weight_282
def weight_284 : E → E → E → Nat
  | .z => weight_279
  | .f => weight_283
  | .b => weight_199
def weight_285 : E → E → E → E → Nat
  | .z => weight_268
  | .f => weight_275
  | .b => weight_284
def weight_286 : E → Nat
  | .z => (1125808231)
  | .f => (9658347723)
  | .b => (9051225779630)
def weight_287 : E → Nat
  | .z => (9658347723)
  | .f => (157570629769436)
  | .b => (2181916819)
def weight_288 : E → Nat
  | .z => (9051225779630)
  | .f => (2181916819)
  | .b => (107596873372427)
def weight_289 : E → E → Nat
  | .z => weight_286
  | .f => weight_287
  | .b => weight_288
def weight_290 : E → Nat
  | .z => (38096283543729)
  | .f => (5470405942)
  | .b => (377702150)
def weight_291 : E → Nat
  | .z => (138276542119482)
  | .f => (113886456305479)
  | .b => (24380358296699)
def weight_292 : E → Nat
  | .z => (75997443976029)
  | .f => (0)
  | .b => (83014465)
def weight_293 : E → E → Nat
  | .z => weight_290
  | .f => weight_291
  | .b => weight_292
def weight_294 : E → Nat
  | .z => (38096283543729)
  | .f => (138276542119482)
  | .b => (75997443976029)
def weight_295 : E → Nat
  | .z => (5470405942)
  | .f => (113886456305479)
  | .b => (0)
def weight_296 : E → Nat
  | .z => (377702150)
  | .f => (24380358296699)
  | .b => (83014465)
def weight_297 : E → E → Nat
  | .z => weight_294
  | .f => weight_295
  | .b => weight_296
def weight_298 : E → E → E → Nat
  | .z => weight_289
  | .f => weight_293
  | .b => weight_297
def weight_299 : E → Nat
  | .z => (178922498)
  | .f => (195064464)
  | .b => (0)
def weight_300 : E → Nat
  | .z => (195064464)
  | .f => (186257027)
  | .b => (0)
def weight_301 : E → E → Nat
  | .z => weight_299
  | .f => weight_300
  | .b => weight_147
def weight_302 : E → Nat
  | .z => (948807330)
  | .f => (24437320696112)
  | .b => (0)
def weight_303 : E → Nat
  | .z => (14223797909990)
  | .f => (43542800)
  | .b => (0)
def weight_304 : E → E → Nat
  | .z => weight_302
  | .f => weight_303
  | .b => weight_147
def weight_305 : E → Nat
  | .z => (948807330)
  | .f => (14223797909990)
  | .b => (0)
def weight_306 : E → Nat
  | .z => (24437320696112)
  | .f => (43542800)
  | .b => (0)
def weight_307 : E → E → Nat
  | .z => weight_305
  | .f => weight_306
  | .b => weight_147
def weight_308 : E → E → E → Nat
  | .z => weight_301
  | .f => weight_304
  | .b => weight_307
def weight_309 : E → Nat
  | .z => (214964530536326)
  | .f => (148498754821787)
  | .b => (148498754821787)
def weight_310 : E → Nat
  | .z => (148498754821787)
  | .f => (174472706324986)
  | .b => (32694918570766)
def weight_311 : E → Nat
  | .z => (148498754821787)
  | .f => (32694918570766)
  | .b => (88740556862989)
def weight_312 : E → E → Nat
  | .z => weight_309
  | .f => weight_310
  | .b => weight_311
def weight_313 : E → Nat
  | .z => (148498754821787)
  | .f => (32694918570766)
  | .b => (174472706324986)
def weight_314 : E → Nat
  | .z => (88740556862989)
  | .f => (98994780153458)
  | .b => (98994780153458)
def weight_315 : E → Nat
  | .z => (32694918570766)
  | .f => (0)
  | .b => (98994780153458)
def weight_316 : E → E → Nat
  | .z => weight_313
  | .f => weight_314
  | .b => weight_315
def weight_317 : E → Nat
  | .z => (148498754821787)
  | .f => (88740556862989)
  | .b => (32694918570766)
def weight_318 : E → Nat
  | .z => (32694918570766)
  | .f => (98994780153458)
  | .b => (0)
def weight_319 : E → Nat
  | .z => (174472706324986)
  | .f => (98994780153458)
  | .b => (98994780153458)
def weight_320 : E → E → Nat
  | .z => weight_317
  | .f => weight_318
  | .b => weight_319
def weight_321 : E → E → E → Nat
  | .z => weight_312
  | .f => weight_316
  | .b => weight_320
def weight_322 : E → E → E → E → Nat
  | .z => weight_298
  | .f => weight_308
  | .b => weight_321
def weight_323 : E → E → E → E → E → Nat
  | .z => weight_259
  | .f => weight_285
  | .b => weight_322
def weight_324 : E → E → E → E → E → E → Nat
  | .z => weight_119
  | .f => weight_222
  | .b => weight_323
abbrev weight := weight_324
def outBit : E → Bool | .f => true | _ => false
def inBit : E → Bool | .b => true | _ => false

theorem out_rel {n} (G : OrientedGraph n) (a b : Fin n) :
    outBit (rel G a b) = G.arc a b := by
  cases h : G.arc a b <;> cases k : G.arc b a <;> simp [rel, h, k, outBit]

theorem in_rel {n} (G : OrientedGraph n) (a b : Fin n) :
    inBit (rel G a b) = G.arc b a := by
  cases h : G.arc a b <;> cases k : G.arc b a <;> simp_all [rel, inBit, G.asymm]

def w1_0 : E → Nat
  | .z => (12134114)
  | .f => (8521165)
  | .b => (8521165)
def w1_1 : E → Nat
  | .z => (8521165)
  | .f => (35443233)
  | .b => (8809708)
def w1_2 : E → Nat
  | .z => (8521165)
  | .f => (8809708)
  | .b => (77475564)
def w1_3 : E → E → Nat
  | .z => w1_0
  | .f => w1_1
  | .b => w1_2
def w1_4 : E → Nat
  | .z => (8521165)
  | .f => (8809708)
  | .b => (35443233)
def w1_5 : E → Nat
  | .z => (77475564)
  | .f => (669794)
  | .b => (669794)
def w1_6 : E → Nat
  | .z => (8809708)
  | .f => (0)
  | .b => (669794)
def w1_7 : E → E → Nat
  | .z => w1_4
  | .f => w1_5
  | .b => w1_6
def w1_8 : E → Nat
  | .z => (8521165)
  | .f => (77475564)
  | .b => (8809708)
def w1_9 : E → Nat
  | .z => (8809708)
  | .f => (669794)
  | .b => (0)
def w1_10 : E → Nat
  | .z => (35443233)
  | .f => (669794)
  | .b => (669794)
def w1_11 : E → E → Nat
  | .z => w1_8
  | .f => w1_9
  | .b => w1_10
def w1_12 : E → E → E → Nat
  | .z => w1_3
  | .f => w1_7
  | .b => w1_11
def w1_13 : E → Nat
  | .z => (10831691)
  | .f => (24908756)
  | .b => (9125337)
def w1_14 : E → Nat
  | .z => (24908756)
  | .f => (105466215)
  | .b => (6946330)
def w1_15 : E → Nat
  | .z => (9125337)
  | .f => (6946330)
  | .b => (8158982)
def w1_16 : E → E → Nat
  | .z => w1_13
  | .f => w1_14
  | .b => w1_15
def w1_17 : E → Nat
  | .z => (640385)
  | .f => (41234762)
  | .b => (73276633)
def w1_18 : E → Nat
  | .z => (716104012)
  | .f => (45333410)
  | .b => (38393676)
def w1_19 : E → Nat
  | .z => (700088)
  | .f => (0)
  | .b => (469616)
def w1_20 : E → E → Nat
  | .z => w1_17
  | .f => w1_18
  | .b => w1_19
def w1_21 : E → Nat
  | .z => (640385)
  | .f => (716104012)
  | .b => (700088)
def w1_22 : E → Nat
  | .z => (41234762)
  | .f => (45333410)
  | .b => (0)
def w1_23 : E → Nat
  | .z => (73276633)
  | .f => (38393676)
  | .b => (469616)
def w1_24 : E → E → Nat
  | .z => w1_21
  | .f => w1_22
  | .b => w1_23
def w1_25 : E → E → E → Nat
  | .z => w1_16
  | .f => w1_20
  | .b => w1_24
def w1_26 : E → Nat
  | .z => (11293113)
  | .f => (9797792)
  | .b => (47975480)
def w1_27 : E → Nat
  | .z => (9797792)
  | .f => (8623886)
  | .b => (7072634)
def w1_28 : E → Nat
  | .z => (47975480)
  | .f => (7072634)
  | .b => (160882849)
def w1_29 : E → E → Nat
  | .z => w1_26
  | .f => w1_27
  | .b => w1_28
def w1_30 : E → Nat
  | .z => (652185)
  | .f => (704752)
  | .b => (659908337)
def w1_31 : E → Nat
  | .z => (71933589)
  | .f => (468512)
  | .b => (97254666)
def w1_32 : E → Nat
  | .z => (50434310)
  | .f => (0)
  | .b => (48435607)
def w1_33 : E → E → Nat
  | .z => w1_30
  | .f => w1_31
  | .b => w1_32
def w1_34 : E → Nat
  | .z => (652185)
  | .f => (71933589)
  | .b => (50434310)
def w1_35 : E → Nat
  | .z => (704752)
  | .f => (468512)
  | .b => (0)
def w1_36 : E → Nat
  | .z => (659908337)
  | .f => (97254666)
  | .b => (48435607)
def w1_37 : E → E → Nat
  | .z => w1_34
  | .f => w1_35
  | .b => w1_36
def w1_38 : E → E → E → Nat
  | .z => w1_29
  | .f => w1_33
  | .b => w1_37
def w1_39 : E → E → E → E → Nat
  | .z => w1_12
  | .f => w1_25
  | .b => w1_38
def w1_40 : E → Nat
  | .z => (10831691)
  | .f => (9125337)
  | .b => (24908756)
def w1_41 : E → Nat
  | .z => (640385)
  | .f => (73276633)
  | .b => (41234762)
def w1_42 : E → Nat
  | .z => (640385)
  | .f => (700088)
  | .b => (716104012)
def w1_43 : E → E → Nat
  | .z => w1_40
  | .f => w1_41
  | .b => w1_42
def w1_44 : E → Nat
  | .z => (24908756)
  | .f => (6946330)
  | .b => (105466215)
def w1_45 : E → Nat
  | .z => (716104012)
  | .f => (38393676)
  | .b => (45333410)
def w1_46 : E → Nat
  | .z => (41234762)
  | .f => (0)
  | .b => (45333410)
def w1_47 : E → E → Nat
  | .z => w1_44
  | .f => w1_45
  | .b => w1_46
def w1_48 : E → Nat
  | .z => (9125337)
  | .f => (8158982)
  | .b => (6946330)
def w1_49 : E → Nat
  | .z => (700088)
  | .f => (469616)
  | .b => (0)
def w1_50 : E → Nat
  | .z => (73276633)
  | .f => (469616)
  | .b => (38393676)
def w1_51 : E → E → Nat
  | .z => w1_48
  | .f => w1_49
  | .b => w1_50
def w1_52 : E → E → E → Nat
  | .z => w1_43
  | .f => w1_47
  | .b => w1_51
def w1_53 : E → Nat
  | .z => (51214784)
  | .f => (674156)
  | .b => (674156)
def w1_54 : E → Nat
  | .z => (318176657)
  | .f => (70166521)
  | .b => (41199041)
def w1_55 : E → Nat
  | .z => (62140148)
  | .f => (467234)
  | .b => (106982720)
def w1_56 : E → E → Nat
  | .z => w1_53
  | .f => w1_54
  | .b => w1_55
def w1_57 : E → Nat
  | .z => (318176657)
  | .f => (41199041)
  | .b => (70166521)
def w1_58 : E → Nat
  | .z => (51445542)
  | .f => (12728403)
  | .b => (12728403)
def w1_59 : E → Nat
  | .z => (183616382)
  | .f => (0)
  | .b => (18795833)
def w1_60 : E → E → Nat
  | .z => w1_57
  | .f => w1_58
  | .b => w1_59
def w1_61 : E → Nat
  | .z => (62140148)
  | .f => (106982720)
  | .b => (467234)
def w1_62 : E → Nat
  | .z => (183616382)
  | .f => (18795833)
  | .b => (0)
def w1_63 : E → Nat
  | .z => (8781797)
  | .f => (474064)
  | .b => (474064)
def w1_64 : E → E → Nat
  | .z => w1_61
  | .f => w1_62
  | .b => w1_63
def w1_65 : E → E → E → Nat
  | .z => w1_56
  | .f => w1_60
  | .b => w1_64
def w1_66 : E → Nat
  | .z => (10047727)
  | .f => (0)
  | .b => (678929)
def w1_67 : E → Nat
  | .z => (704023)
  | .f => (0)
  | .b => (469476)
def w1_68 : E → Nat
  | .z => (60627364)
  | .f => (0)
  | .b => (72503593)
def w1_69 : E → E → Nat
  | .z => w1_66
  | .f => w1_67
  | .b => w1_68
def w1_70 : E → Nat
  | .z => (50112055)
  | .f => (0)
  | .b => (82008646)
def w1_71 : E → Nat
  | .z => (568352338)
  | .f => (0)
  | .b => (21868283)
def w1_72 : E → Nat
  | .z => (7438205)
  | .f => (0)
  | .b => (59752663)
def w1_73 : E → E → Nat
  | .z => w1_70
  | .f => w1_71
  | .b => w1_72
def w1_74 : E → Nat
  | .z => (706101)
  | .f => (0)
  | .b => (477217)
def w1_75 : E → Nat
  | .z => (340769)
  | .f => (0)
  | .b => (0)
def w1_76 : E → Nat
  | .z => (523831044)
  | .f => (0)
  | .b => (20723361)
def w1_77 : E → E → Nat
  | .z => w1_74
  | .f => w1_75
  | .b => w1_76
def w1_78 : E → E → E → Nat
  | .z => w1_69
  | .f => w1_73
  | .b => w1_77
def w1_79 : E → E → E → E → Nat
  | .z => w1_52
  | .f => w1_65
  | .b => w1_78
def w1_80 : E → Nat
  | .z => (11293113)
  | .f => (47975480)
  | .b => (9797792)
def w1_81 : E → Nat
  | .z => (652185)
  | .f => (659908337)
  | .b => (704752)
def w1_82 : E → Nat
  | .z => (652185)
  | .f => (50434310)
  | .b => (71933589)
def w1_83 : E → E → Nat
  | .z => w1_80
  | .f => w1_81
  | .b => w1_82
def w1_84 : E → Nat
  | .z => (9797792)
  | .f => (7072634)
  | .b => (8623886)
def w1_85 : E → Nat
  | .z => (71933589)
  | .f => (97254666)
  | .b => (468512)
def w1_86 : E → Nat
  | .z => (704752)
  | .f => (0)
  | .b => (468512)
def w1_87 : E → E → Nat
  | .z => w1_84
  | .f => w1_85
  | .b => w1_86
def w1_88 : E → Nat
  | .z => (47975480)
  | .f => (160882849)
  | .b => (7072634)
def w1_89 : E → Nat
  | .z => (50434310)
  | .f => (48435607)
  | .b => (0)
def w1_90 : E → Nat
  | .z => (659908337)
  | .f => (48435607)
  | .b => (97254666)
def w1_91 : E → E → Nat
  | .z => w1_88
  | .f => w1_89
  | .b => w1_90
def w1_92 : E → E → E → Nat
  | .z => w1_83
  | .f => w1_87
  | .b => w1_91
def w1_93 : E → Nat
  | .z => (10047727)
  | .f => (678929)
  | .b => (0)
def w1_94 : E → Nat
  | .z => (50112055)
  | .f => (82008646)
  | .b => (0)
def w1_95 : E → Nat
  | .z => (706101)
  | .f => (477217)
  | .b => (0)
def w1_96 : E → E → Nat
  | .z => w1_93
  | .f => w1_94
  | .b => w1_95
def w1_97 : E → Nat
  | .z => (704023)
  | .f => (469476)
  | .b => (0)
def w1_98 : E → Nat
  | .z => (568352338)
  | .f => (21868283)
  | .b => (0)
def w1_99 : E → E → Nat
  | .z => w1_97
  | .f => w1_98
  | .b => w1_75
def w1_100 : E → Nat
  | .z => (60627364)
  | .f => (72503593)
  | .b => (0)
def w1_101 : E → Nat
  | .z => (7438205)
  | .f => (59752663)
  | .b => (0)
def w1_102 : E → Nat
  | .z => (523831044)
  | .f => (20723361)
  | .b => (0)
def w1_103 : E → E → Nat
  | .z => w1_100
  | .f => w1_101
  | .b => w1_102
def w1_104 : E → E → E → Nat
  | .z => w1_96
  | .f => w1_99
  | .b => w1_103
def w1_105 : E → Nat
  | .z => (32025411)
  | .f => (683056)
  | .b => (683056)
def w1_106 : E → Nat
  | .z => (53322362)
  | .f => (48910909)
  | .b => (477786)
def w1_107 : E → Nat
  | .z => (567924618)
  | .f => (76656671)
  | .b => (81683173)
def w1_108 : E → E → Nat
  | .z => w1_105
  | .f => w1_106
  | .b => w1_107
def w1_109 : E → Nat
  | .z => (53322362)
  | .f => (477786)
  | .b => (48910909)
def w1_110 : E → Nat
  | .z => (9252880)
  | .f => (473578)
  | .b => (473578)
def w1_111 : E → Nat
  | .z => (226046366)
  | .f => (0)
  | .b => (27941292)
def w1_112 : E → E → Nat
  | .z => w1_109
  | .f => w1_110
  | .b => w1_111
def w1_113 : E → Nat
  | .z => (567924618)
  | .f => (81683173)
  | .b => (76656671)
def w1_114 : E → Nat
  | .z => (226046366)
  | .f => (27941292)
  | .b => (0)
def w1_115 : E → Nat
  | .z => (55158743)
  | .f => (16465010)
  | .b => (16465010)
def w1_116 : E → E → Nat
  | .z => w1_113
  | .f => w1_114
  | .b => w1_115
def w1_117 : E → E → E → Nat
  | .z => w1_108
  | .f => w1_112
  | .b => w1_116
def w1_118 : E → E → E → E → Nat
  | .z => w1_92
  | .f => w1_104
  | .b => w1_117
def w1_119 : E → E → E → E → E → Nat
  | .z => w1_39
  | .f => w1_79
  | .b => w1_118
def w1_120 : E → Nat
  | .z => (10831691)
  | .f => (640385)
  | .b => (640385)
def w1_121 : E → Nat
  | .z => (9125337)
  | .f => (73276633)
  | .b => (700088)
def w1_122 : E → Nat
  | .z => (24908756)
  | .f => (41234762)
  | .b => (716104012)
def w1_123 : E → E → Nat
  | .z => w1_120
  | .f => w1_121
  | .b => w1_122
def w1_124 : E → Nat
  | .z => (9125337)
  | .f => (700088)
  | .b => (73276633)
def w1_125 : E → Nat
  | .z => (8158982)
  | .f => (469616)
  | .b => (469616)
def w1_126 : E → Nat
  | .z => (6946330)
  | .f => (0)
  | .b => (38393676)
def w1_127 : E → E → Nat
  | .z => w1_124
  | .f => w1_125
  | .b => w1_126
def w1_128 : E → Nat
  | .z => (24908756)
  | .f => (716104012)
  | .b => (41234762)
def w1_129 : E → Nat
  | .z => (6946330)
  | .f => (38393676)
  | .b => (0)
def w1_130 : E → Nat
  | .z => (105466215)
  | .f => (45333410)
  | .b => (45333410)
def w1_131 : E → E → Nat
  | .z => w1_128
  | .f => w1_129
  | .b => w1_130
def w1_132 : E → E → E → Nat
  | .z => w1_123
  | .f => w1_127
  | .b => w1_131
def w1_133 : E → Nat
  | .z => (51214784)
  | .f => (318176657)
  | .b => (62140148)
def w1_134 : E → Nat
  | .z => (674156)
  | .f => (70166521)
  | .b => (467234)
def w1_135 : E → Nat
  | .z => (674156)
  | .f => (41199041)
  | .b => (106982720)
def w1_136 : E → E → Nat
  | .z => w1_133
  | .f => w1_134
  | .b => w1_135
def w1_137 : E → Nat
  | .z => (62140148)
  | .f => (183616382)
  | .b => (8781797)
def w1_138 : E → Nat
  | .z => (106982720)
  | .f => (18795833)
  | .b => (474064)
def w1_139 : E → Nat
  | .z => (467234)
  | .f => (0)
  | .b => (474064)
def w1_140 : E → E → Nat
  | .z => w1_137
  | .f => w1_138
  | .b => w1_139
def w1_141 : E → Nat
  | .z => (318176657)
  | .f => (51445542)
  | .b => (183616382)
def w1_142 : E → Nat
  | .z => (41199041)
  | .f => (12728403)
  | .b => (0)
def w1_143 : E → Nat
  | .z => (70166521)
  | .f => (12728403)
  | .b => (18795833)
def w1_144 : E → E → Nat
  | .z => w1_141
  | .f => w1_142
  | .b => w1_143
def w1_145 : E → E → E → Nat
  | .z => w1_136
  | .f => w1_140
  | .b => w1_144
def w1_146 : E → Nat
  | .z => (10047727)
  | .f => (704023)
  | .b => (60627364)
def w1_147 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (0)
def w1_148 : E → Nat
  | .z => (678929)
  | .f => (469476)
  | .b => (72503593)
def w1_149 : E → E → Nat
  | .z => w1_146
  | .f => w1_147
  | .b => w1_148
def w1_150 : E → Nat
  | .z => (706101)
  | .f => (340769)
  | .b => (523831044)
def w1_151 : E → Nat
  | .z => (477217)
  | .f => (0)
  | .b => (20723361)
def w1_152 : E → E → Nat
  | .z => w1_150
  | .f => w1_147
  | .b => w1_151
def w1_153 : E → Nat
  | .z => (50112055)
  | .f => (568352338)
  | .b => (7438205)
def w1_154 : E → Nat
  | .z => (82008646)
  | .f => (21868283)
  | .b => (59752663)
def w1_155 : E → E → Nat
  | .z => w1_153
  | .f => w1_147
  | .b => w1_154
def w1_156 : E → E → E → Nat
  | .z => w1_149
  | .f => w1_152
  | .b => w1_155
def w1_157 : E → E → E → E → Nat
  | .z => w1_132
  | .f => w1_145
  | .b => w1_156
def w1_158 : E → Nat
  | .z => (51214784)
  | .f => (62140148)
  | .b => (318176657)
def w1_159 : E → Nat
  | .z => (62140148)
  | .f => (8781797)
  | .b => (183616382)
def w1_160 : E → Nat
  | .z => (318176657)
  | .f => (183616382)
  | .b => (51445542)
def w1_161 : E → E → Nat
  | .z => w1_158
  | .f => w1_159
  | .b => w1_160
def w1_162 : E → Nat
  | .z => (674156)
  | .f => (467234)
  | .b => (70166521)
def w1_163 : E → Nat
  | .z => (106982720)
  | .f => (474064)
  | .b => (18795833)
def w1_164 : E → Nat
  | .z => (41199041)
  | .f => (0)
  | .b => (12728403)
def w1_165 : E → E → Nat
  | .z => w1_162
  | .f => w1_163
  | .b => w1_164
def w1_166 : E → Nat
  | .z => (674156)
  | .f => (106982720)
  | .b => (41199041)
def w1_167 : E → Nat
  | .z => (467234)
  | .f => (474064)
  | .b => (0)
def w1_168 : E → Nat
  | .z => (70166521)
  | .f => (18795833)
  | .b => (12728403)
def w1_169 : E → E → Nat
  | .z => w1_166
  | .f => w1_167
  | .b => w1_168
def w1_170 : E → E → E → Nat
  | .z => w1_161
  | .f => w1_165
  | .b => w1_169
def w1_171 : E → Nat
  | .z => (227445563)
  | .f => (66375445)
  | .b => (66375445)
def w1_172 : E → Nat
  | .z => (66375445)
  | .f => (79509078)
  | .b => (26122950)
def w1_173 : E → Nat
  | .z => (66375445)
  | .f => (26122950)
  | .b => (18713446)
def w1_174 : E → E → Nat
  | .z => w1_171
  | .f => w1_172
  | .b => w1_173
def w1_175 : E → Nat
  | .z => (66375445)
  | .f => (26122950)
  | .b => (79509078)
def w1_176 : E → Nat
  | .z => (18713446)
  | .f => (483534)
  | .b => (483534)
def w1_177 : E → Nat
  | .z => (26122950)
  | .f => (0)
  | .b => (483534)
def w1_178 : E → E → Nat
  | .z => w1_175
  | .f => w1_176
  | .b => w1_177
def w1_179 : E → Nat
  | .z => (66375445)
  | .f => (18713446)
  | .b => (26122950)
def w1_180 : E → Nat
  | .z => (26122950)
  | .f => (483534)
  | .b => (0)
def w1_181 : E → Nat
  | .z => (79509078)
  | .f => (483534)
  | .b => (483534)
def w1_182 : E → E → Nat
  | .z => w1_179
  | .f => w1_180
  | .b => w1_181
def w1_183 : E → E → E → Nat
  | .z => w1_174
  | .f => w1_178
  | .b => w1_182
def w1_184 : E → Nat
  | .z => (8439516)
  | .f => (0)
  | .b => (125131428)
def w1_185 : E → Nat
  | .z => (125131428)
  | .f => (0)
  | .b => (21386554)
def w1_186 : E → E → Nat
  | .z => w1_184
  | .f => w1_147
  | .b => w1_185
def w1_187 : E → Nat
  | .z => (473001)
  | .f => (0)
  | .b => (22548647)
def w1_188 : E → Nat
  | .z => (473417)
  | .f => (0)
  | .b => (489266)
def w1_189 : E → E → Nat
  | .z => w1_187
  | .f => w1_147
  | .b => w1_188
def w1_190 : E → Nat
  | .z => (473001)
  | .f => (0)
  | .b => (473417)
def w1_191 : E → Nat
  | .z => (22548647)
  | .f => (0)
  | .b => (489266)
def w1_192 : E → E → Nat
  | .z => w1_190
  | .f => w1_147
  | .b => w1_191
def w1_193 : E → E → E → Nat
  | .z => w1_186
  | .f => w1_189
  | .b => w1_192
def w1_194 : E → E → E → E → Nat
  | .z => w1_170
  | .f => w1_183
  | .b => w1_193
def w1_195 : E → Nat
  | .z => (10047727)
  | .f => (60627364)
  | .b => (704023)
def w1_196 : E → Nat
  | .z => (706101)
  | .f => (523831044)
  | .b => (340769)
def w1_197 : E → Nat
  | .z => (50112055)
  | .f => (7438205)
  | .b => (568352338)
def w1_198 : E → E → Nat
  | .z => w1_195
  | .f => w1_196
  | .b => w1_197
def w1_199 : E → E → Nat
  | .z => w1_147
  | .f => w1_147
  | .b => w1_147
def w1_200 : E → Nat
  | .z => (678929)
  | .f => (72503593)
  | .b => (469476)
def w1_201 : E → Nat
  | .z => (477217)
  | .f => (20723361)
  | .b => (0)
def w1_202 : E → Nat
  | .z => (82008646)
  | .f => (59752663)
  | .b => (21868283)
def w1_203 : E → E → Nat
  | .z => w1_200
  | .f => w1_201
  | .b => w1_202
def w1_204 : E → E → E → Nat
  | .z => w1_198
  | .f => w1_199
  | .b => w1_203
def w1_205 : E → Nat
  | .z => (8439516)
  | .f => (125131428)
  | .b => (0)
def w1_206 : E → Nat
  | .z => (473001)
  | .f => (22548647)
  | .b => (0)
def w1_207 : E → Nat
  | .z => (473001)
  | .f => (473417)
  | .b => (0)
def w1_208 : E → E → Nat
  | .z => w1_205
  | .f => w1_206
  | .b => w1_207
def w1_209 : E → Nat
  | .z => (125131428)
  | .f => (21386554)
  | .b => (0)
def w1_210 : E → Nat
  | .z => (473417)
  | .f => (489266)
  | .b => (0)
def w1_211 : E → Nat
  | .z => (22548647)
  | .f => (489266)
  | .b => (0)
def w1_212 : E → E → Nat
  | .z => w1_209
  | .f => w1_210
  | .b => w1_211
def w1_213 : E → E → E → Nat
  | .z => w1_208
  | .f => w1_199
  | .b => w1_212
def w1_214 : E → Nat
  | .z => (9014354)
  | .f => (472817)
  | .b => (472817)
def w1_215 : E → Nat
  | .z => (52086148)
  | .f => (481455)
  | .b => (25779392)
def w1_216 : E → E → Nat
  | .z => w1_214
  | .f => w1_147
  | .b => w1_215
def w1_217 : E → Nat
  | .z => (52086148)
  | .f => (25779392)
  | .b => (481455)
def w1_218 : E → Nat
  | .z => (15952975)
  | .f => (488696)
  | .b => (488696)
def w1_219 : E → E → Nat
  | .z => w1_217
  | .f => w1_147
  | .b => w1_218
def w1_220 : E → E → E → Nat
  | .z => w1_216
  | .f => w1_199
  | .b => w1_219
def w1_221 : E → E → E → E → Nat
  | .z => w1_204
  | .f => w1_213
  | .b => w1_220
def w1_222 : E → E → E → E → E → Nat
  | .z => w1_157
  | .f => w1_194
  | .b => w1_221
def w1_223 : E → Nat
  | .z => (11293113)
  | .f => (652185)
  | .b => (652185)
def w1_224 : E → Nat
  | .z => (47975480)
  | .f => (659908337)
  | .b => (50434310)
def w1_225 : E → Nat
  | .z => (9797792)
  | .f => (704752)
  | .b => (71933589)
def w1_226 : E → E → Nat
  | .z => w1_223
  | .f => w1_224
  | .b => w1_225
def w1_227 : E → Nat
  | .z => (47975480)
  | .f => (50434310)
  | .b => (659908337)
def w1_228 : E → Nat
  | .z => (160882849)
  | .f => (48435607)
  | .b => (48435607)
def w1_229 : E → Nat
  | .z => (7072634)
  | .f => (0)
  | .b => (97254666)
def w1_230 : E → E → Nat
  | .z => w1_227
  | .f => w1_228
  | .b => w1_229
def w1_231 : E → Nat
  | .z => (9797792)
  | .f => (71933589)
  | .b => (704752)
def w1_232 : E → Nat
  | .z => (7072634)
  | .f => (97254666)
  | .b => (0)
def w1_233 : E → Nat
  | .z => (8623886)
  | .f => (468512)
  | .b => (468512)
def w1_234 : E → E → Nat
  | .z => w1_231
  | .f => w1_232
  | .b => w1_233
def w1_235 : E → E → E → Nat
  | .z => w1_226
  | .f => w1_230
  | .b => w1_234
def w1_236 : E → Nat
  | .z => (10047727)
  | .f => (50112055)
  | .b => (706101)
def w1_237 : E → Nat
  | .z => (678929)
  | .f => (82008646)
  | .b => (477217)
def w1_238 : E → E → Nat
  | .z => w1_236
  | .f => w1_237
  | .b => w1_147
def w1_239 : E → Nat
  | .z => (60627364)
  | .f => (7438205)
  | .b => (523831044)
def w1_240 : E → Nat
  | .z => (72503593)
  | .f => (59752663)
  | .b => (20723361)
def w1_241 : E → E → Nat
  | .z => w1_239
  | .f => w1_240
  | .b => w1_147
def w1_242 : E → Nat
  | .z => (704023)
  | .f => (568352338)
  | .b => (340769)
def w1_243 : E → Nat
  | .z => (469476)
  | .f => (21868283)
  | .b => (0)
def w1_244 : E → E → Nat
  | .z => w1_242
  | .f => w1_243
  | .b => w1_147
def w1_245 : E → E → E → Nat
  | .z => w1_238
  | .f => w1_241
  | .b => w1_244
def w1_246 : E → Nat
  | .z => (32025411)
  | .f => (53322362)
  | .b => (567924618)
def w1_247 : E → Nat
  | .z => (683056)
  | .f => (48910909)
  | .b => (76656671)
def w1_248 : E → Nat
  | .z => (683056)
  | .f => (477786)
  | .b => (81683173)
def w1_249 : E → E → Nat
  | .z => w1_246
  | .f => w1_247
  | .b => w1_248
def w1_250 : E → Nat
  | .z => (567924618)
  | .f => (226046366)
  | .b => (55158743)
def w1_251 : E → Nat
  | .z => (81683173)
  | .f => (27941292)
  | .b => (16465010)
def w1_252 : E → Nat
  | .z => (76656671)
  | .f => (0)
  | .b => (16465010)
def w1_253 : E → E → Nat
  | .z => w1_250
  | .f => w1_251
  | .b => w1_252
def w1_254 : E → Nat
  | .z => (53322362)
  | .f => (9252880)
  | .b => (226046366)
def w1_255 : E → Nat
  | .z => (477786)
  | .f => (473578)
  | .b => (0)
def w1_256 : E → Nat
  | .z => (48910909)
  | .f => (473578)
  | .b => (27941292)
def w1_257 : E → E → Nat
  | .z => w1_254
  | .f => w1_255
  | .b => w1_256
def w1_258 : E → E → E → Nat
  | .z => w1_249
  | .f => w1_253
  | .b => w1_257
def w1_259 : E → E → E → E → Nat
  | .z => w1_235
  | .f => w1_245
  | .b => w1_258
def w1_260 : E → Nat
  | .z => (10047727)
  | .f => (706101)
  | .b => (50112055)
def w1_261 : E → Nat
  | .z => (60627364)
  | .f => (523831044)
  | .b => (7438205)
def w1_262 : E → Nat
  | .z => (704023)
  | .f => (340769)
  | .b => (568352338)
def w1_263 : E → E → Nat
  | .z => w1_260
  | .f => w1_261
  | .b => w1_262
def w1_264 : E → Nat
  | .z => (678929)
  | .f => (477217)
  | .b => (82008646)
def w1_265 : E → Nat
  | .z => (72503593)
  | .f => (20723361)
  | .b => (59752663)
def w1_266 : E → Nat
  | .z => (469476)
  | .f => (0)
  | .b => (21868283)
def w1_267 : E → E → Nat
  | .z => w1_264
  | .f => w1_265
  | .b => w1_266
def w1_268 : E → E → E → Nat
  | .z => w1_263
  | .f => w1_267
  | .b => w1_199
def w1_269 : E → Nat
  | .z => (8439516)
  | .f => (473001)
  | .b => (473001)
def w1_270 : E → Nat
  | .z => (125131428)
  | .f => (22548647)
  | .b => (473417)
def w1_271 : E → E → Nat
  | .z => w1_269
  | .f => w1_270
  | .b => w1_147
def w1_272 : E → Nat
  | .z => (125131428)
  | .f => (473417)
  | .b => (22548647)
def w1_273 : E → Nat
  | .z => (21386554)
  | .f => (489266)
  | .b => (489266)
def w1_274 : E → E → Nat
  | .z => w1_272
  | .f => w1_273
  | .b => w1_147
def w1_275 : E → E → E → Nat
  | .z => w1_271
  | .f => w1_274
  | .b => w1_199
def w1_276 : E → Nat
  | .z => (9014354)
  | .f => (0)
  | .b => (52086148)
def w1_277 : E → Nat
  | .z => (472817)
  | .f => (0)
  | .b => (481455)
def w1_278 : E → Nat
  | .z => (472817)
  | .f => (0)
  | .b => (25779392)
def w1_279 : E → E → Nat
  | .z => w1_276
  | .f => w1_277
  | .b => w1_278
def w1_280 : E → Nat
  | .z => (52086148)
  | .f => (0)
  | .b => (15952975)
def w1_281 : E → Nat
  | .z => (25779392)
  | .f => (0)
  | .b => (488696)
def w1_282 : E → Nat
  | .z => (481455)
  | .f => (0)
  | .b => (488696)
def w1_283 : E → E → Nat
  | .z => w1_280
  | .f => w1_281
  | .b => w1_282
def w1_284 : E → E → E → Nat
  | .z => w1_279
  | .f => w1_283
  | .b => w1_199
def w1_285 : E → E → E → E → Nat
  | .z => w1_268
  | .f => w1_275
  | .b => w1_284
def w1_286 : E → Nat
  | .z => (32025411)
  | .f => (567924618)
  | .b => (53322362)
def w1_287 : E → Nat
  | .z => (567924618)
  | .f => (55158743)
  | .b => (226046366)
def w1_288 : E → Nat
  | .z => (53322362)
  | .f => (226046366)
  | .b => (9252880)
def w1_289 : E → E → Nat
  | .z => w1_286
  | .f => w1_287
  | .b => w1_288
def w1_290 : E → Nat
  | .z => (683056)
  | .f => (76656671)
  | .b => (48910909)
def w1_291 : E → Nat
  | .z => (81683173)
  | .f => (16465010)
  | .b => (27941292)
def w1_292 : E → Nat
  | .z => (477786)
  | .f => (0)
  | .b => (473578)
def w1_293 : E → E → Nat
  | .z => w1_290
  | .f => w1_291
  | .b => w1_292
def w1_294 : E → Nat
  | .z => (683056)
  | .f => (81683173)
  | .b => (477786)
def w1_295 : E → Nat
  | .z => (76656671)
  | .f => (16465010)
  | .b => (0)
def w1_296 : E → Nat
  | .z => (48910909)
  | .f => (27941292)
  | .b => (473578)
def w1_297 : E → E → Nat
  | .z => w1_294
  | .f => w1_295
  | .b => w1_296
def w1_298 : E → E → E → Nat
  | .z => w1_289
  | .f => w1_293
  | .b => w1_297
def w1_299 : E → Nat
  | .z => (9014354)
  | .f => (52086148)
  | .b => (0)
def w1_300 : E → Nat
  | .z => (52086148)
  | .f => (15952975)
  | .b => (0)
def w1_301 : E → E → Nat
  | .z => w1_299
  | .f => w1_300
  | .b => w1_147
def w1_302 : E → Nat
  | .z => (472817)
  | .f => (481455)
  | .b => (0)
def w1_303 : E → Nat
  | .z => (25779392)
  | .f => (488696)
  | .b => (0)
def w1_304 : E → E → Nat
  | .z => w1_302
  | .f => w1_303
  | .b => w1_147
def w1_305 : E → Nat
  | .z => (472817)
  | .f => (25779392)
  | .b => (0)
def w1_306 : E → Nat
  | .z => (481455)
  | .f => (488696)
  | .b => (0)
def w1_307 : E → E → Nat
  | .z => w1_305
  | .f => w1_306
  | .b => w1_147
def w1_308 : E → E → E → Nat
  | .z => w1_301
  | .f => w1_304
  | .b => w1_307
def w1_309 : E → Nat
  | .z => (2133180862)
  | .f => (69041597)
  | .b => (69041597)
def w1_310 : E → Nat
  | .z => (69041597)
  | .f => (19854075)
  | .b => (23876822)
def w1_311 : E → Nat
  | .z => (69041597)
  | .f => (23876822)
  | .b => (88154433)
def w1_312 : E → E → Nat
  | .z => w1_309
  | .f => w1_310
  | .b => w1_311
def w1_313 : E → Nat
  | .z => (69041597)
  | .f => (23876822)
  | .b => (19854075)
def w1_314 : E → Nat
  | .z => (88154433)
  | .f => (491504)
  | .b => (491504)
def w1_315 : E → Nat
  | .z => (23876822)
  | .f => (0)
  | .b => (491504)
def w1_316 : E → E → Nat
  | .z => w1_313
  | .f => w1_314
  | .b => w1_315
def w1_317 : E → Nat
  | .z => (69041597)
  | .f => (88154433)
  | .b => (23876822)
def w1_318 : E → Nat
  | .z => (23876822)
  | .f => (491504)
  | .b => (0)
def w1_319 : E → Nat
  | .z => (19854075)
  | .f => (491504)
  | .b => (491504)
def w1_320 : E → E → Nat
  | .z => w1_317
  | .f => w1_318
  | .b => w1_319
def w1_321 : E → E → E → Nat
  | .z => w1_312
  | .f => w1_316
  | .b => w1_320
def w1_322 : E → E → E → E → Nat
  | .z => w1_298
  | .f => w1_308
  | .b => w1_321
def w1_323 : E → E → E → E → E → Nat
  | .z => w1_259
  | .f => w1_285
  | .b => w1_322
def w1_324 : E → E → E → E → E → E → Nat
  | .z => w1_119
  | .f => w1_222
  | .b => w1_323
abbrev w1 := w1_324
def wit1 (_ab _ac _ad _bc _bd _cd : E) : Bool := true
def loc1 (g : G5) : Int := (w1 g.ab g.ac g.ad g.bc g.bd g.cd : Int) *
  (if wit1 g.ab g.ac g.ad g.bc g.bd g.cd then (if outBit g.ae then 0 else (10000 : Int)*indicator (!inBit g.ae) - 3419) else 0)
def w2_0 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (0)
def w2_1 : E → E → Nat
  | .z => w2_0
  | .f => w2_0
  | .b => w2_0
def w2_2 : E → E → E → Nat
  | .z => w2_1
  | .f => w2_1
  | .b => w2_1
def w2_3 : E → Nat
  | .z => (27455883)
  | .f => (104273041)
  | .b => (10219834)
def w2_4 : E → E → Nat
  | .z => w2_0
  | .f => w2_3
  | .b => w2_0
def w2_5 : E → Nat
  | .z => (677522417)
  | .f => (75903349)
  | .b => (60928954)
def w2_6 : E → E → Nat
  | .z => w2_0
  | .f => w2_5
  | .b => w2_0
def w2_7 : E → Nat
  | .z => (95124101)
  | .f => (106422350)
  | .b => (0)
def w2_8 : E → E → Nat
  | .z => w2_0
  | .f => w2_7
  | .b => w2_0
def w2_9 : E → E → E → Nat
  | .z => w2_4
  | .f => w2_6
  | .b => w2_8
def w2_10 : E → E → E → E → Nat
  | .z => w2_2
  | .f => w2_9
  | .b => w2_2
def w2_11 : E → Nat
  | .z => (27455883)
  | .f => (10219834)
  | .b => (104273041)
def w2_12 : E → Nat
  | .z => (677522417)
  | .f => (60928954)
  | .b => (75903349)
def w2_13 : E → Nat
  | .z => (95124101)
  | .f => (0)
  | .b => (106422350)
def w2_14 : E → E → Nat
  | .z => w2_11
  | .f => w2_12
  | .b => w2_13
def w2_15 : E → E → E → Nat
  | .z => w2_1
  | .f => w2_14
  | .b => w2_1
def w2_16 : E → Nat
  | .z => (89809636)
  | .f => (17557226)
  | .b => (17557226)
def w2_17 : E → Nat
  | .z => (401478454)
  | .f => (0)
  | .b => (32576422)
def w2_18 : E → E → Nat
  | .z => w2_12
  | .f => w2_16
  | .b => w2_17
def w2_19 : E → Nat
  | .z => (401478454)
  | .f => (32576422)
  | .b => (0)
def w2_20 : E → E → Nat
  | .z => w2_0
  | .f => w2_19
  | .b => w2_0
def w2_21 : E → E → E → Nat
  | .z => w2_6
  | .f => w2_18
  | .b => w2_20
def w2_22 : E → Nat
  | .z => (10954935)
  | .f => (0)
  | .b => (57674146)
def w2_23 : E → E → Nat
  | .z => w2_13
  | .f => w2_17
  | .b => w2_22
def w2_24 : E → E → E → Nat
  | .z => w2_1
  | .f => w2_23
  | .b => w2_1
def w2_25 : E → E → E → E → Nat
  | .z => w2_15
  | .f => w2_21
  | .b => w2_24
def w2_26 : E → Nat
  | .z => (10954935)
  | .f => (57674146)
  | .b => (0)
def w2_27 : E → E → Nat
  | .z => w2_0
  | .f => w2_26
  | .b => w2_0
def w2_28 : E → E → E → Nat
  | .z => w2_8
  | .f => w2_20
  | .b => w2_27
def w2_29 : E → E → E → E → Nat
  | .z => w2_2
  | .f => w2_28
  | .b => w2_2
def w2_30 : E → E → E → E → E → Nat
  | .z => w2_10
  | .f => w2_25
  | .b => w2_29
def w2_31 : E → Nat
  | .z => (14917217)
  | .f => (914693)
  | .b => (914693)
def w2_32 : E → Nat
  | .z => (19558841)
  | .f => (37269791486051)
  | .b => (1636659)
def w2_33 : E → Nat
  | .z => (71813345)
  | .f => (66671369)
  | .b => (1494471991)
def w2_34 : E → E → Nat
  | .z => w2_31
  | .f => w2_32
  | .b => w2_33
def w2_35 : E → Nat
  | .z => (19558841)
  | .f => (1636659)
  | .b => (37269791486051)
def w2_36 : E → Nat
  | .z => (121514569)
  | .f => (12295680)
  | .b => (12295680)
def w2_37 : E → Nat
  | .z => (58112641)
  | .f => (0)
  | .b => (172764814)
def w2_38 : E → E → Nat
  | .z => w2_35
  | .f => w2_36
  | .b => w2_37
def w2_39 : E → Nat
  | .z => (71813345)
  | .f => (1494471991)
  | .b => (66671369)
def w2_40 : E → Nat
  | .z => (58112641)
  | .f => (172764814)
  | .b => (0)
def w2_41 : E → Nat
  | .z => (8266846245)
  | .f => (240615746)
  | .b => (240615746)
def w2_42 : E → E → Nat
  | .z => w2_39
  | .f => w2_40
  | .b => w2_41
def w2_43 : E → E → E → Nat
  | .z => w2_34
  | .f => w2_38
  | .b => w2_42
def w2_44 : E → Nat
  | .z => (88211013)
  | .f => (524804395)
  | .b => (79315320)
def w2_45 : E → Nat
  | .z => (947666)
  | .f => (82406447)
  | .b => (696099)
def w2_46 : E → Nat
  | .z => (1579695)
  | .f => (225920137)
  | .b => (337865196)
def w2_47 : E → E → Nat
  | .z => w2_44
  | .f => w2_45
  | .b => w2_46
def w2_48 : E → Nat
  | .z => (114237028)
  | .f => (522808257)
  | .b => (33928505)
def w2_49 : E → Nat
  | .z => (189727549)
  | .f => (24557658)
  | .b => (1471010)
def w2_50 : E → Nat
  | .z => (15520755)
  | .f => (0)
  | .b => (14834690)
def w2_51 : E → E → Nat
  | .z => w2_48
  | .f => w2_49
  | .b => w2_50
def w2_52 : E → Nat
  | .z => (458832718)
  | .f => (327948649)
  | .b => (237223930)
def w2_53 : E → Nat
  | .z => (71186740)
  | .f => (62867001)
  | .b => (0)
def w2_54 : E → Nat
  | .z => (618851921)
  | .f => (133550727)
  | .b => (206723107)
def w2_55 : E → E → Nat
  | .z => w2_52
  | .f => w2_53
  | .b => w2_54
def w2_56 : E → E → E → Nat
  | .z => w2_47
  | .f => w2_51
  | .b => w2_55
def w2_57 : E → Nat
  | .z => (21272153)
  | .f => (1675007)
  | .b => (390219814)
def w2_58 : E → Nat
  | .z => (956551)
  | .f => (692432)
  | .b => (88551118)
def w2_59 : E → E → Nat
  | .z => w2_57
  | .f => w2_0
  | .b => w2_58
def w2_60 : E → Nat
  | .z => (299260936786909)
  | .f => (6233597)
  | .b => (117138282484143)
def w2_61 : E → Nat
  | .z => (1475877)
  | .f => (0)
  | .b => (30337463)
def w2_62 : E → E → Nat
  | .z => w2_60
  | .f => w2_0
  | .b => w2_61
def w2_63 : E → Nat
  | .z => (376572665)
  | .f => (586743619)
  | .b => (81303749)
def w2_64 : E → Nat
  | .z => (1451399208)
  | .f => (78538914)
  | .b => (134096673)
def w2_65 : E → E → Nat
  | .z => w2_63
  | .f => w2_0
  | .b => w2_64
def w2_66 : E → E → E → Nat
  | .z => w2_59
  | .f => w2_62
  | .b => w2_65
def w2_67 : E → E → E → E → Nat
  | .z => w2_43
  | .f => w2_56
  | .b => w2_66
def w2_68 : E → Nat
  | .z => (88211013)
  | .f => (79315320)
  | .b => (524804395)
def w2_69 : E → Nat
  | .z => (114237028)
  | .f => (33928505)
  | .b => (522808257)
def w2_70 : E → Nat
  | .z => (458832718)
  | .f => (237223930)
  | .b => (327948649)
def w2_71 : E → E → Nat
  | .z => w2_68
  | .f => w2_69
  | .b => w2_70
def w2_72 : E → Nat
  | .z => (947666)
  | .f => (696099)
  | .b => (82406447)
def w2_73 : E → Nat
  | .z => (189727549)
  | .f => (1471010)
  | .b => (24557658)
def w2_74 : E → Nat
  | .z => (71186740)
  | .f => (0)
  | .b => (62867001)
def w2_75 : E → E → Nat
  | .z => w2_72
  | .f => w2_73
  | .b => w2_74
def w2_76 : E → Nat
  | .z => (1579695)
  | .f => (337865196)
  | .b => (225920137)
def w2_77 : E → Nat
  | .z => (15520755)
  | .f => (14834690)
  | .b => (0)
def w2_78 : E → Nat
  | .z => (618851921)
  | .f => (206723107)
  | .b => (133550727)
def w2_79 : E → E → Nat
  | .z => w2_76
  | .f => w2_77
  | .b => w2_78
def w2_80 : E → E → E → Nat
  | .z => w2_71
  | .f => w2_75
  | .b => w2_79
def w2_81 : E → Nat
  | .z => (191529074)
  | .f => (107837665)
  | .b => (107837665)
def w2_82 : E → Nat
  | .z => (341659727)
  | .f => (102979759)
  | .b => (55432370)
def w2_83 : E → Nat
  | .z => (731557728)
  | .f => (171903315)
  | .b => (70161367)
def w2_84 : E → E → Nat
  | .z => w2_81
  | .f => w2_82
  | .b => w2_83
def w2_85 : E → Nat
  | .z => (341659727)
  | .f => (55432370)
  | .b => (102979759)
def w2_86 : E → Nat
  | .z => (24627563)
  | .f => (730126)
  | .b => (730126)
def w2_87 : E → Nat
  | .z => (91105889)
  | .f => (0)
  | .b => (1457507)
def w2_88 : E → E → Nat
  | .z => w2_85
  | .f => w2_86
  | .b => w2_87
def w2_89 : E → Nat
  | .z => (731557728)
  | .f => (70161367)
  | .b => (171903315)
def w2_90 : E → Nat
  | .z => (91105889)
  | .f => (1457507)
  | .b => (0)
def w2_91 : E → Nat
  | .z => (780086775)
  | .f => (17967701)
  | .b => (17967701)
def w2_92 : E → E → Nat
  | .z => w2_89
  | .f => w2_90
  | .b => w2_91
def w2_93 : E → E → E → Nat
  | .z => w2_84
  | .f => w2_88
  | .b => w2_92
def w2_94 : E → Nat
  | .z => (33282894)
  | .f => (0)
  | .b => (215143290)
def w2_95 : E → Nat
  | .z => (127899319)
  | .f => (0)
  | .b => (66173580)
def w2_96 : E → E → Nat
  | .z => w2_94
  | .f => w2_0
  | .b => w2_95
def w2_97 : E → Nat
  | .z => (1477594)
  | .f => (0)
  | .b => (29421113)
def w2_98 : E → Nat
  | .z => (698582)
  | .f => (0)
  | .b => (745684)
def w2_99 : E → E → Nat
  | .z => w2_97
  | .f => w2_0
  | .b => w2_98
def w2_100 : E → Nat
  | .z => (18693267)
  | .f => (0)
  | .b => (14361335)
def w2_101 : E → Nat
  | .z => (207001687)
  | .f => (0)
  | .b => (1463982)
def w2_102 : E → E → Nat
  | .z => w2_100
  | .f => w2_0
  | .b => w2_101
def w2_103 : E → E → E → Nat
  | .z => w2_96
  | .f => w2_99
  | .b => w2_102
def w2_104 : E → E → E → E → Nat
  | .z => w2_80
  | .f => w2_93
  | .b => w2_103
def w2_105 : E → Nat
  | .z => (21272153)
  | .f => (390219814)
  | .b => (1675007)
def w2_106 : E → Nat
  | .z => (299260936786909)
  | .f => (117138282484143)
  | .b => (6233597)
def w2_107 : E → Nat
  | .z => (376572665)
  | .f => (81303749)
  | .b => (586743619)
def w2_108 : E → E → Nat
  | .z => w2_105
  | .f => w2_106
  | .b => w2_107
def w2_109 : E → Nat
  | .z => (956551)
  | .f => (88551118)
  | .b => (692432)
def w2_110 : E → Nat
  | .z => (1475877)
  | .f => (30337463)
  | .b => (0)
def w2_111 : E → Nat
  | .z => (1451399208)
  | .f => (134096673)
  | .b => (78538914)
def w2_112 : E → E → Nat
  | .z => w2_109
  | .f => w2_110
  | .b => w2_111
def w2_113 : E → E → E → Nat
  | .z => w2_108
  | .f => w2_1
  | .b => w2_112
def w2_114 : E → Nat
  | .z => (33282894)
  | .f => (215143290)
  | .b => (0)
def w2_115 : E → Nat
  | .z => (1477594)
  | .f => (29421113)
  | .b => (0)
def w2_116 : E → Nat
  | .z => (18693267)
  | .f => (14361335)
  | .b => (0)
def w2_117 : E → E → Nat
  | .z => w2_114
  | .f => w2_115
  | .b => w2_116
def w2_118 : E → Nat
  | .z => (127899319)
  | .f => (66173580)
  | .b => (0)
def w2_119 : E → Nat
  | .z => (698582)
  | .f => (745684)
  | .b => (0)
def w2_120 : E → Nat
  | .z => (207001687)
  | .f => (1463982)
  | .b => (0)
def w2_121 : E → E → Nat
  | .z => w2_118
  | .f => w2_119
  | .b => w2_120
def w2_122 : E → E → E → Nat
  | .z => w2_117
  | .f => w2_1
  | .b => w2_121
def w2_123 : E → Nat
  | .z => (147963935355956)
  | .f => (13468529)
  | .b => (13468529)
def w2_124 : E → Nat
  | .z => (139090632)
  | .f => (1494042)
  | .b => (38070766)
def w2_125 : E → E → Nat
  | .z => w2_123
  | .f => w2_0
  | .b => w2_124
def w2_126 : E → Nat
  | .z => (139090632)
  | .f => (38070766)
  | .b => (1494042)
def w2_127 : E → Nat
  | .z => (21042963)
  | .f => (733892)
  | .b => (733892)
def w2_128 : E → E → Nat
  | .z => w2_126
  | .f => w2_0
  | .b => w2_127
def w2_129 : E → E → E → Nat
  | .z => w2_125
  | .f => w2_1
  | .b => w2_128
def w2_130 : E → E → E → E → Nat
  | .z => w2_113
  | .f => w2_122
  | .b => w2_129
def w2_131 : E → E → E → E → E → Nat
  | .z => w2_67
  | .f => w2_104
  | .b => w2_130
def w2_132 : E → E → Nat
  | .z => w2_31
  | .f => w2_44
  | .b => w2_57
def w2_133 : E → E → Nat
  | .z => w2_68
  | .f => w2_81
  | .b => w2_94
def w2_134 : E → E → Nat
  | .z => w2_105
  | .f => w2_114
  | .b => w2_123
def w2_135 : E → E → E → Nat
  | .z => w2_132
  | .f => w2_133
  | .b => w2_134
def w2_136 : E → E → Nat
  | .z => w2_32
  | .f => w2_45
  | .b => w2_0
def w2_137 : E → E → Nat
  | .z => w2_69
  | .f => w2_82
  | .b => w2_0
def w2_138 : E → E → Nat
  | .z => w2_106
  | .f => w2_115
  | .b => w2_0
def w2_139 : E → E → E → Nat
  | .z => w2_136
  | .f => w2_137
  | .b => w2_138
def w2_140 : E → E → Nat
  | .z => w2_33
  | .f => w2_46
  | .b => w2_58
def w2_141 : E → E → Nat
  | .z => w2_70
  | .f => w2_83
  | .b => w2_95
def w2_142 : E → E → Nat
  | .z => w2_107
  | .f => w2_116
  | .b => w2_124
def w2_143 : E → E → E → Nat
  | .z => w2_140
  | .f => w2_141
  | .b => w2_142
def w2_144 : E → E → E → E → Nat
  | .z => w2_135
  | .f => w2_139
  | .b => w2_143
def w2_145 : E → E → Nat
  | .z => w2_35
  | .f => w2_48
  | .b => w2_60
def w2_146 : E → E → Nat
  | .z => w2_72
  | .f => w2_85
  | .b => w2_97
def w2_147 : E → E → E → Nat
  | .z => w2_145
  | .f => w2_146
  | .b => w2_1
def w2_148 : E → E → Nat
  | .z => w2_36
  | .f => w2_49
  | .b => w2_0
def w2_149 : E → E → Nat
  | .z => w2_73
  | .f => w2_86
  | .b => w2_0
def w2_150 : E → E → E → Nat
  | .z => w2_148
  | .f => w2_149
  | .b => w2_1
def w2_151 : E → E → Nat
  | .z => w2_37
  | .f => w2_50
  | .b => w2_61
def w2_152 : E → E → Nat
  | .z => w2_74
  | .f => w2_87
  | .b => w2_98
def w2_153 : E → E → E → Nat
  | .z => w2_151
  | .f => w2_152
  | .b => w2_1
def w2_154 : E → E → E → E → Nat
  | .z => w2_147
  | .f => w2_150
  | .b => w2_153
def w2_155 : E → E → Nat
  | .z => w2_39
  | .f => w2_52
  | .b => w2_63
def w2_156 : E → E → Nat
  | .z => w2_76
  | .f => w2_89
  | .b => w2_100
def w2_157 : E → E → Nat
  | .z => w2_109
  | .f => w2_118
  | .b => w2_126
def w2_158 : E → E → E → Nat
  | .z => w2_155
  | .f => w2_156
  | .b => w2_157
def w2_159 : E → E → Nat
  | .z => w2_40
  | .f => w2_53
  | .b => w2_0
def w2_160 : E → E → Nat
  | .z => w2_77
  | .f => w2_90
  | .b => w2_0
def w2_161 : E → E → Nat
  | .z => w2_110
  | .f => w2_119
  | .b => w2_0
def w2_162 : E → E → E → Nat
  | .z => w2_159
  | .f => w2_160
  | .b => w2_161
def w2_163 : E → E → Nat
  | .z => w2_41
  | .f => w2_54
  | .b => w2_64
def w2_164 : E → E → Nat
  | .z => w2_78
  | .f => w2_91
  | .b => w2_101
def w2_165 : E → E → Nat
  | .z => w2_111
  | .f => w2_120
  | .b => w2_127
def w2_166 : E → E → E → Nat
  | .z => w2_163
  | .f => w2_164
  | .b => w2_165
def w2_167 : E → E → E → E → Nat
  | .z => w2_158
  | .f => w2_162
  | .b => w2_166
def w2_168 : E → E → E → E → E → Nat
  | .z => w2_144
  | .f => w2_154
  | .b => w2_167
def w2_169 : E → E → E → E → E → E → Nat
  | .z => w2_30
  | .f => w2_131
  | .b => w2_168
abbrev w2 := w2_169
def wit2 (ab ac ad bc bd _cd : E) : Bool := (inBit ab) || (outBit ab) || (outBit ac && outBit bc) || (outBit ad && outBit bd)
def loc2 (g : G5) : Int := (w2 g.ab g.ac g.ad g.bc g.bd g.cd : Int) *
  (if wit2 g.ab g.ac g.ad g.bc g.bd g.cd then (if outBit g.ae && outBit g.be then 0 else (10000 : Int)*indicator (!inBit g.ae && !inBit g.be) - 3419) else 0)
def w3_0 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (0)
def w3_1 : E → E → Nat
  | .z => w3_0
  | .f => w3_0
  | .b => w3_0
def w3_2 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_1
  | .b => w3_1
def w3_3 : E → Nat
  | .z => (0)
  | .f => (102230566)
  | .b => (0)
def w3_4 : E → E → Nat
  | .z => w3_0
  | .f => w3_3
  | .b => w3_0
def w3_5 : E → Nat
  | .z => (0)
  | .f => (115906008)
  | .b => (0)
def w3_6 : E → E → Nat
  | .z => w3_0
  | .f => w3_5
  | .b => w3_0
def w3_7 : E → E → E → Nat
  | .z => w3_4
  | .f => w3_6
  | .b => w3_6
def w3_8 : E → E → E → E → Nat
  | .z => w3_2
  | .f => w3_7
  | .b => w3_2
def w3_9 : E → Nat
  | .z => (54311346)
  | .f => (111863380)
  | .b => (18762732883)
def w3_10 : E → Nat
  | .z => (1764002193)
  | .f => (260837849)
  | .b => (1669119467)
def w3_11 : E → Nat
  | .z => (73734838011771)
  | .f => (0)
  | .b => (1113764584)
def w3_12 : E → E → Nat
  | .z => w3_9
  | .f => w3_10
  | .b => w3_11
def w3_13 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_12
  | .b => w3_1
def w3_14 : E → Nat
  | .z => (801675403)
  | .f => (68027537)
  | .b => (196601419)
def w3_15 : E → Nat
  | .z => (2471916241)
  | .f => (0)
  | .b => (298309967)
def w3_16 : E → E → Nat
  | .z => w3_10
  | .f => w3_14
  | .b => w3_15
def w3_17 : E → Nat
  | .z => (0)
  | .f => (52608372)
  | .b => (0)
def w3_18 : E → E → Nat
  | .z => w3_0
  | .f => w3_17
  | .b => w3_0
def w3_19 : E → E → E → Nat
  | .z => w3_6
  | .f => w3_16
  | .b => w3_18
def w3_20 : E → Nat
  | .z => (112611294)
  | .f => (0)
  | .b => (101895028)
def w3_21 : E → E → Nat
  | .z => w3_11
  | .f => w3_15
  | .b => w3_20
def w3_22 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_21
  | .b => w3_1
def w3_23 : E → E → E → E → Nat
  | .z => w3_13
  | .f => w3_19
  | .b => w3_22
def w3_24 : E → Nat
  | .z => (0)
  | .f => (134650553)
  | .b => (0)
def w3_25 : E → E → Nat
  | .z => w3_0
  | .f => w3_24
  | .b => w3_0
def w3_26 : E → E → E → Nat
  | .z => w3_6
  | .f => w3_18
  | .b => w3_25
def w3_27 : E → E → E → E → Nat
  | .z => w3_2
  | .f => w3_26
  | .b => w3_2
def w3_28 : E → E → E → E → E → Nat
  | .z => w3_8
  | .f => w3_23
  | .b => w3_27
def w3_29 : E → Nat
  | .z => (54311346)
  | .f => (1764002193)
  | .b => (73734838011771)
def w3_30 : E → Nat
  | .z => (111863380)
  | .f => (260837849)
  | .b => (0)
def w3_31 : E → Nat
  | .z => (18762732883)
  | .f => (1669119467)
  | .b => (1113764584)
def w3_32 : E → E → Nat
  | .z => w3_29
  | .f => w3_30
  | .b => w3_31
def w3_33 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_1
  | .b => w3_32
def w3_34 : E → Nat
  | .z => (1764002193)
  | .f => (801675403)
  | .b => (2471916241)
def w3_35 : E → Nat
  | .z => (260837849)
  | .f => (68027537)
  | .b => (0)
def w3_36 : E → Nat
  | .z => (1669119467)
  | .f => (196601419)
  | .b => (298309967)
def w3_37 : E → E → Nat
  | .z => w3_34
  | .f => w3_35
  | .b => w3_36
def w3_38 : E → E → E → Nat
  | .z => w3_6
  | .f => w3_18
  | .b => w3_37
def w3_39 : E → Nat
  | .z => (73734838011771)
  | .f => (2471916241)
  | .b => (112611294)
def w3_40 : E → Nat
  | .z => (1113764584)
  | .f => (298309967)
  | .b => (101895028)
def w3_41 : E → E → Nat
  | .z => w3_39
  | .f => w3_0
  | .b => w3_40
def w3_42 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_1
  | .b => w3_41
def w3_43 : E → E → E → E → Nat
  | .z => w3_33
  | .f => w3_38
  | .b => w3_42
def w3_44 : E → Nat
  | .z => (1578407)
  | .f => (39324657)
  | .b => (1390514021)
def w3_45 : E → Nat
  | .z => (448525226)
  | .f => (72628142)
  | .b => (457792658)
def w3_46 : E → Nat
  | .z => (183094479521847)
  | .f => (0)
  | .b => (1352513504)
def w3_47 : E → E → Nat
  | .z => w3_44
  | .f => w3_45
  | .b => w3_46
def w3_48 : E → Nat
  | .z => (1578407)
  | .f => (448525226)
  | .b => (183094479521847)
def w3_49 : E → Nat
  | .z => (39324657)
  | .f => (72628142)
  | .b => (0)
def w3_50 : E → Nat
  | .z => (1390514021)
  | .f => (457792658)
  | .b => (1352513504)
def w3_51 : E → E → Nat
  | .z => w3_48
  | .f => w3_49
  | .b => w3_50
def w3_52 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_47
  | .b => w3_51
def w3_53 : E → Nat
  | .z => (787341768)
  | .f => (189929759)
  | .b => (4558172394577)
def w3_54 : E → Nat
  | .z => (85384056)
  | .f => (1481080)
  | .b => (61115822)
def w3_55 : E → Nat
  | .z => (104545272869082)
  | .f => (0)
  | .b => (103019719)
def w3_56 : E → E → Nat
  | .z => w3_53
  | .f => w3_54
  | .b => w3_55
def w3_57 : E → Nat
  | .z => (787341768)
  | .f => (85384056)
  | .b => (104545272869082)
def w3_58 : E → Nat
  | .z => (189929759)
  | .f => (1481080)
  | .b => (0)
def w3_59 : E → Nat
  | .z => (4558172394577)
  | .f => (61115822)
  | .b => (103019719)
def w3_60 : E → E → Nat
  | .z => w3_57
  | .f => w3_58
  | .b => w3_59
def w3_61 : E → E → E → Nat
  | .z => w3_25
  | .f => w3_56
  | .b => w3_60
def w3_62 : E → Nat
  | .z => (307984320)
  | .f => (0)
  | .b => (212337805)
def w3_63 : E → Nat
  | .z => (31488411)
  | .f => (0)
  | .b => (1486952)
def w3_64 : E → E → Nat
  | .z => w3_62
  | .f => w3_0
  | .b => w3_63
def w3_65 : E → Nat
  | .z => (307984320)
  | .f => (0)
  | .b => (31488411)
def w3_66 : E → Nat
  | .z => (212337805)
  | .f => (0)
  | .b => (1486952)
def w3_67 : E → E → Nat
  | .z => w3_65
  | .f => w3_0
  | .b => w3_66
def w3_68 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_64
  | .b => w3_67
def w3_69 : E → E → E → E → Nat
  | .z => w3_52
  | .f => w3_61
  | .b => w3_68
def w3_70 : E → Nat
  | .z => (1578407)
  | .f => (787341768)
  | .b => (307984320)
def w3_71 : E → Nat
  | .z => (39324657)
  | .f => (189929759)
  | .b => (0)
def w3_72 : E → Nat
  | .z => (1390514021)
  | .f => (4558172394577)
  | .b => (212337805)
def w3_73 : E → E → Nat
  | .z => w3_70
  | .f => w3_71
  | .b => w3_72
def w3_74 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_1
  | .b => w3_73
def w3_75 : E → Nat
  | .z => (448525226)
  | .f => (85384056)
  | .b => (0)
def w3_76 : E → Nat
  | .z => (72628142)
  | .f => (1481080)
  | .b => (0)
def w3_77 : E → Nat
  | .z => (457792658)
  | .f => (61115822)
  | .b => (0)
def w3_78 : E → E → Nat
  | .z => w3_75
  | .f => w3_76
  | .b => w3_77
def w3_79 : E → E → E → Nat
  | .z => w3_18
  | .f => w3_1
  | .b => w3_78
def w3_80 : E → Nat
  | .z => (183094479521847)
  | .f => (104545272869082)
  | .b => (31488411)
def w3_81 : E → Nat
  | .z => (1352513504)
  | .f => (103019719)
  | .b => (1486952)
def w3_82 : E → E → Nat
  | .z => w3_80
  | .f => w3_0
  | .b => w3_81
def w3_83 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_1
  | .b => w3_82
def w3_84 : E → E → E → E → Nat
  | .z => w3_74
  | .f => w3_79
  | .b => w3_83
def w3_85 : E → E → E → E → E → Nat
  | .z => w3_43
  | .f => w3_69
  | .b => w3_84
def w3_86 : E → E → E → Nat
  | .z => w3_6
  | .f => w3_25
  | .b => w3_18
def w3_87 : E → E → E → E → Nat
  | .z => w3_2
  | .f => w3_86
  | .b => w3_2
def w3_88 : E → E → Nat
  | .z => w3_44
  | .f => w3_53
  | .b => w3_62
def w3_89 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_88
  | .b => w3_1
def w3_90 : E → E → Nat
  | .z => w3_45
  | .f => w3_54
  | .b => w3_0
def w3_91 : E → E → E → Nat
  | .z => w3_18
  | .f => w3_90
  | .b => w3_1
def w3_92 : E → E → Nat
  | .z => w3_46
  | .f => w3_55
  | .b => w3_63
def w3_93 : E → E → E → Nat
  | .z => w3_1
  | .f => w3_92
  | .b => w3_1
def w3_94 : E → E → E → E → Nat
  | .z => w3_89
  | .f => w3_91
  | .b => w3_93
def w3_95 : E → E → Nat
  | .z => w3_29
  | .f => w3_34
  | .b => w3_39
def w3_96 : E → E → Nat
  | .z => w3_48
  | .f => w3_57
  | .b => w3_65
def w3_97 : E → E → Nat
  | .z => w3_70
  | .f => w3_75
  | .b => w3_80
def w3_98 : E → E → E → Nat
  | .z => w3_95
  | .f => w3_96
  | .b => w3_97
def w3_99 : E → E → Nat
  | .z => w3_30
  | .f => w3_35
  | .b => w3_0
def w3_100 : E → E → Nat
  | .z => w3_49
  | .f => w3_58
  | .b => w3_0
def w3_101 : E → E → Nat
  | .z => w3_71
  | .f => w3_76
  | .b => w3_0
def w3_102 : E → E → E → Nat
  | .z => w3_99
  | .f => w3_100
  | .b => w3_101
def w3_103 : E → E → Nat
  | .z => w3_31
  | .f => w3_36
  | .b => w3_40
def w3_104 : E → E → Nat
  | .z => w3_50
  | .f => w3_59
  | .b => w3_66
def w3_105 : E → E → Nat
  | .z => w3_72
  | .f => w3_77
  | .b => w3_81
def w3_106 : E → E → E → Nat
  | .z => w3_103
  | .f => w3_104
  | .b => w3_105
def w3_107 : E → E → E → E → Nat
  | .z => w3_98
  | .f => w3_102
  | .b => w3_106
def w3_108 : E → E → E → E → E → Nat
  | .z => w3_87
  | .f => w3_94
  | .b => w3_107
def w3_109 : E → E → E → E → E → E → Nat
  | .z => w3_28
  | .f => w3_85
  | .b => w3_108
abbrev w3 := w3_109
def wit3 (ab ac ad bc bd cd : E) : Bool := (inBit ab && inBit ac) || (outBit ab && inBit bc) || (outBit ac && outBit bc) || (outBit ad && outBit bd && outBit cd)
def loc3 (g : G5) : Int := (w3 g.ab g.ac g.ad g.bc g.bd g.cd : Int) *
  (if wit3 g.ab g.ac g.ad g.bc g.bd g.cd then (if outBit g.ae && outBit g.be && outBit g.ce then 0 else (10000 : Int)*indicator (!inBit g.ae && !inBit g.be && !inBit g.ce) - 3419) else 0)
def w4_0 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (0)
def w4_1 : E → E → Nat
  | .z => w4_0
  | .f => w4_0
  | .b => w4_0
def w4_2 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_1
  | .b => w4_1
def w4_3 : E → Nat
  | .z => (0)
  | .f => (899665684129)
  | .b => (0)
def w4_4 : E → E → Nat
  | .z => w4_0
  | .f => w4_3
  | .b => w4_0
def w4_5 : E → Nat
  | .z => (0)
  | .f => (11072026594687)
  | .b => (0)
def w4_6 : E → E → Nat
  | .z => w4_0
  | .f => w4_5
  | .b => w4_0
def w4_7 : E → E → E → Nat
  | .z => w4_4
  | .f => w4_6
  | .b => w4_6
def w4_8 : E → E → E → E → Nat
  | .z => w4_2
  | .f => w4_7
  | .b => w4_2
def w4_9 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (899665684129)
def w4_10 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (11072026594687)
def w4_11 : E → E → Nat
  | .z => w4_9
  | .f => w4_10
  | .b => w4_10
def w4_12 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_11
  | .b => w4_1
def w4_13 : E → Nat
  | .z => (0)
  | .f => (67838540403430)
  | .b => (67838540403430)
def w4_14 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (17636367779167)
def w4_15 : E → E → Nat
  | .z => w4_10
  | .f => w4_13
  | .b => w4_14
def w4_16 : E → Nat
  | .z => (0)
  | .f => (17636367779167)
  | .b => (0)
def w4_17 : E → E → Nat
  | .z => w4_0
  | .f => w4_16
  | .b => w4_0
def w4_18 : E → E → E → Nat
  | .z => w4_6
  | .f => w4_15
  | .b => w4_17
def w4_19 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (4574930584668)
def w4_20 : E → E → Nat
  | .z => w4_10
  | .f => w4_14
  | .b => w4_19
def w4_21 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_20
  | .b => w4_1
def w4_22 : E → E → E → E → Nat
  | .z => w4_12
  | .f => w4_18
  | .b => w4_21
def w4_23 : E → Nat
  | .z => (0)
  | .f => (4574930584668)
  | .b => (0)
def w4_24 : E → E → Nat
  | .z => w4_0
  | .f => w4_23
  | .b => w4_0
def w4_25 : E → E → E → Nat
  | .z => w4_6
  | .f => w4_17
  | .b => w4_24
def w4_26 : E → E → E → E → Nat
  | .z => w4_2
  | .f => w4_25
  | .b => w4_2
def w4_27 : E → E → E → E → E → Nat
  | .z => w4_8
  | .f => w4_22
  | .b => w4_26
def w4_28 : E → Nat
  | .z => (899665684129)
  | .f => (11072026594687)
  | .b => (11072026594687)
def w4_29 : E → E → Nat
  | .z => w4_0
  | .f => w4_0
  | .b => w4_28
def w4_30 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_1
  | .b => w4_29
def w4_31 : E → Nat
  | .z => (0)
  | .f => (67838540403430)
  | .b => (0)
def w4_32 : E → Nat
  | .z => (11072026594687)
  | .f => (67838540403430)
  | .b => (17636367779167)
def w4_33 : E → E → Nat
  | .z => w4_0
  | .f => w4_31
  | .b => w4_32
def w4_34 : E → E → E → Nat
  | .z => w4_6
  | .f => w4_17
  | .b => w4_33
def w4_35 : E → Nat
  | .z => (11072026594687)
  | .f => (17636367779167)
  | .b => (4574930584668)
def w4_36 : E → E → Nat
  | .z => w4_0
  | .f => w4_0
  | .b => w4_35
def w4_37 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_1
  | .b => w4_36
def w4_38 : E → E → E → E → Nat
  | .z => w4_30
  | .f => w4_34
  | .b => w4_37
def w4_39 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (67838540403430)
def w4_40 : E → E → Nat
  | .z => w4_10
  | .f => w4_14
  | .b => w4_39
def w4_41 : E → Nat
  | .z => (11072026594687)
  | .f => (17636367779167)
  | .b => (67838540403430)
def w4_42 : E → E → Nat
  | .z => w4_0
  | .f => w4_0
  | .b => w4_41
def w4_43 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_40
  | .b => w4_42
def w4_44 : E → Nat
  | .z => (0)
  | .f => (4166116136824)
  | .b => (4166116136824)
def w4_45 : E → Nat
  | .z => (0)
  | .f => (0)
  | .b => (4166116136824)
def w4_46 : E → E → Nat
  | .z => w4_19
  | .f => w4_44
  | .b => w4_45
def w4_47 : E → Nat
  | .z => (0)
  | .f => (4166116136824)
  | .b => (0)
def w4_48 : E → Nat
  | .z => (4574930584668)
  | .f => (4166116136824)
  | .b => (4166116136824)
def w4_49 : E → E → Nat
  | .z => w4_0
  | .f => w4_47
  | .b => w4_48
def w4_50 : E → E → E → Nat
  | .z => w4_24
  | .f => w4_46
  | .b => w4_49
def w4_51 : E → E → Nat
  | .z => w4_14
  | .f => w4_0
  | .b => w4_45
def w4_52 : E → Nat
  | .z => (17636367779167)
  | .f => (0)
  | .b => (4166116136824)
def w4_53 : E → E → Nat
  | .z => w4_0
  | .f => w4_0
  | .b => w4_52
def w4_54 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_51
  | .b => w4_53
def w4_55 : E → E → E → E → Nat
  | .z => w4_43
  | .f => w4_50
  | .b => w4_54
def w4_56 : E → Nat
  | .z => (11072026594687)
  | .f => (4574930584668)
  | .b => (17636367779167)
def w4_57 : E → E → Nat
  | .z => w4_0
  | .f => w4_0
  | .b => w4_56
def w4_58 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_1
  | .b => w4_57
def w4_59 : E → Nat
  | .z => (17636367779167)
  | .f => (4166116136824)
  | .b => (0)
def w4_60 : E → E → Nat
  | .z => w4_0
  | .f => w4_47
  | .b => w4_59
def w4_61 : E → E → E → Nat
  | .z => w4_17
  | .f => w4_1
  | .b => w4_60
def w4_62 : E → Nat
  | .z => (67838540403430)
  | .f => (4166116136824)
  | .b => (4166116136824)
def w4_63 : E → E → Nat
  | .z => w4_0
  | .f => w4_0
  | .b => w4_62
def w4_64 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_1
  | .b => w4_63
def w4_65 : E → E → E → E → Nat
  | .z => w4_58
  | .f => w4_61
  | .b => w4_64
def w4_66 : E → E → E → E → E → Nat
  | .z => w4_38
  | .f => w4_55
  | .b => w4_65
def w4_67 : E → E → E → Nat
  | .z => w4_6
  | .f => w4_24
  | .b => w4_17
def w4_68 : E → E → E → E → Nat
  | .z => w4_2
  | .f => w4_67
  | .b => w4_2
def w4_69 : E → E → Nat
  | .z => w4_10
  | .f => w4_19
  | .b => w4_14
def w4_70 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_69
  | .b => w4_1
def w4_71 : E → E → Nat
  | .z => w4_14
  | .f => w4_44
  | .b => w4_0
def w4_72 : E → E → E → Nat
  | .z => w4_17
  | .f => w4_71
  | .b => w4_1
def w4_73 : E → E → Nat
  | .z => w4_39
  | .f => w4_45
  | .b => w4_45
def w4_74 : E → E → E → Nat
  | .z => w4_1
  | .f => w4_73
  | .b => w4_1
def w4_75 : E → E → E → E → Nat
  | .z => w4_70
  | .f => w4_72
  | .b => w4_74
def w4_76 : E → E → Nat
  | .z => w4_0
  | .f => w4_31
  | .b => w4_0
def w4_77 : E → E → Nat
  | .z => w4_0
  | .f => w4_47
  | .b => w4_0
def w4_78 : E → E → E → Nat
  | .z => w4_76
  | .f => w4_77
  | .b => w4_77
def w4_79 : E → E → Nat
  | .z => w4_28
  | .f => w4_32
  | .b => w4_35
def w4_80 : E → E → Nat
  | .z => w4_41
  | .f => w4_48
  | .b => w4_52
def w4_81 : E → E → Nat
  | .z => w4_56
  | .f => w4_59
  | .b => w4_62
def w4_82 : E → E → E → Nat
  | .z => w4_79
  | .f => w4_80
  | .b => w4_81
def w4_83 : E → E → E → E → Nat
  | .z => w4_2
  | .f => w4_78
  | .b => w4_82
def w4_84 : E → E → E → E → E → Nat
  | .z => w4_68
  | .f => w4_75
  | .b => w4_83
def w4_85 : E → E → E → E → E → E → Nat
  | .z => w4_27
  | .f => w4_66
  | .b => w4_84
abbrev w4 := w4_85
def wit4 (ab ac ad bc bd cd : E) : Bool := (inBit ab && inBit ac && inBit ad) || (outBit ab && inBit bc && inBit bd) || (outBit ac && outBit bc && inBit cd) || (outBit ad && outBit bd && outBit cd)
def loc4 (g : G5) : Int := (w4 g.ab g.ac g.ad g.bc g.bd g.cd : Int) *
  (if wit4 g.ab g.ac g.ad g.bc g.bd g.cd then (if outBit g.ae && outBit g.be && outBit g.ce && outBit g.de then 0 else (10000 : Int)*indicator (!inBit g.ae && !inBit g.be && !inBit g.ce && !inBit g.de) - 3419) else 0)
def degree (g : G5) : Int := (weight g.ab g.ac g.ad g.bc g.bd g.cd : Int) * (10000 * (if g.ae = .f then 1 else 0) + (-3419))
def raw (g : G5) : Int := 10000 * (block0 g + block1 g + block2 g + block3 g + block6 g + block7 g + block9 g + block10 g + block11 g + block14 g) + degree g + loc1 g + loc2 g + loc3 g + loc4 g
theorem raw_nonneg {n} (G : OrientedGraph n) (h : G.MinOutDegRatio 3419 10000) (hfree : ¬G.HasDirectedTriangle)
    (ih : ∀ k, k < n → 0 < k → ∀ H : OrientedGraph k, H.MinOutDegRatio 3419 10000 → H.HasDirectedTriangle) :
    0 ≤ total (List.finRange n) (fun a b c d e => raw (sample G a b c d e)) := by
  let l := List.finRange n
  have h0 : 0 ≤ total l (fun a b c d e => gram0 (sample G a b c d e)) := by
    apply total_rows l rows0; intro row
    exact total_sq0 l (fun a b => row[(idx0 (rel G a b)).val]?.getD 0)
  have h1 : 0 ≤ total l (fun a b c d e => gram1 (sample G a b c d e)) := by
    apply total_rows l rows1; intro row
    exact total_sq1 l (fun a b c => row[(idx1 (rel G a b) (rel G a c) (rel G b c)).val]?.getD 0)
  have h2 : 0 ≤ total l (fun a b c d e => gram2 (sample G a b c d e)) := by
    apply total_rows l rows2; intro row
    exact total_sq2 l (fun a b c => row[(idx2 (rel G a b) (rel G a c) (rel G b c)).val]?.getD 0)
  have h3 : 0 ≤ total l (fun a b c d e => gram3 (sample G a b c d e)) := by
    apply total_rows l rows3; intro row
    exact total_sq3 l (fun a b c d => row[(idx3 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)).val]?.getD 0)
  have h6 : 0 ≤ total l (fun a b c d e => gram6 (sample G a b c d e)) := by
    apply total_rows l rows6; intro row
    exact total_sq2 l (fun a b c => row[(idx6 (rel G a b) (rel G a c) (rel G b c)).val]?.getD 0)
  have h7 : 0 ≤ total l (fun a b c d e => gram7 (sample G a b c d e)) := by
    apply total_rows l rows7; intro row
    exact total_sq3 l (fun a b c d => row[(idx7 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)).val]?.getD 0)
  have h9 : 0 ≤ total l (fun a b c d e => gram9 (sample G a b c d e)) := by
    apply total_rows l rows9; intro row
    exact total_sq3 l (fun a b c d => row[(idx9 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)).val]?.getD 0)
  have h10 : 0 ≤ total l (fun a b c d e => gram10 (sample G a b c d e)) := by
    apply total_rows l rows10; intro row
    exact total_sq3 l (fun a b c d => row[(idx10 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)).val]?.getD 0)
  have h11 : 0 ≤ total l (fun a b c d e => gram11 (sample G a b c d e)) := by
    apply total_rows l rows11; intro row
    exact total_sq3 l (fun a b c d => row[(idx11 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)).val]?.getD 0)
  have h14 : 0 ≤ total l (fun a b c d e => gram14 (sample G a b c d e)) := by
    apply total_rows l rows14; intro row
    exact total_sq3 l (fun a b c d => row[(idx14 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)).val]?.getD 0)
  have hd : 0 ≤ total l (fun a b c d e => degree (sample G a b c d e)) := by
    have hh := total_degree G 3419 10000 h (fun a b c d => weight (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d))
    apply Int.le_trans hh; apply Int.le_of_eq; congr 1; funext a b c d e
    cases he : G.arc a e <;> simp [degree, sample, rel_f, he]
  have hloc1 : 0 ≤ total l (fun a b c d e => loc1 (sample G a b c d e)) := by
    apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro c; apply s_nonneg; intro d
    cases hw : wit1 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)
    · simp [loc1, sample, hw, s_const]
    · have witness : ∃ u, ∀ t ∈ ([a] : List (Fin n)), t = u ∨ G.arc t u = true := by
        refine ⟨a, ?_⟩; intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl <;> simp_all
      obtain ⟨u,hu⟩ := witness
      have hh := local_sum G hfree h ih [a] (by simp) u hu
      have ht := Int.mul_nonneg (Int.natCast_nonneg (w1 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d))) hh
      rw [←s_mul] at ht
      apply Int.le_trans ht; apply Int.le_of_eq; congr 1; funext e
      simp [loc1, sample, hw, locTerm, inside, allowed, out_rel, in_rel]
  have hloc2 : 0 ≤ total l (fun a b c d e => loc2 (sample G a b c d e)) := by
    apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro c; apply s_nonneg; intro d
    cases hw : wit2 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)
    · simp [loc2, sample, hw, s_const]
    · have witness : ∃ u, ∀ t ∈ ([a, b] : List (Fin n)), t = u ∨ G.arc t u = true := by
        simp only [wit2, out_rel, in_rel, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at hw
        rcases hw with hs | hs | hs | hs
        · refine ⟨a, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> simp_all
        · refine ⟨b, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> simp_all
        · refine ⟨c, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> simp_all
        · refine ⟨d, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> simp_all
      obtain ⟨u,hu⟩ := witness
      have hh := local_sum G hfree h ih [a, b] (by simp) u hu
      have ht := Int.mul_nonneg (Int.natCast_nonneg (w2 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d))) hh
      rw [←s_mul] at ht
      apply Int.le_trans ht; apply Int.le_of_eq; congr 1; funext e
      simp [loc2, sample, hw, locTerm, inside, allowed, out_rel, in_rel]
  have hloc3 : 0 ≤ total l (fun a b c d e => loc3 (sample G a b c d e)) := by
    apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro c; apply s_nonneg; intro d
    cases hw : wit3 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)
    · simp [loc3, sample, hw, s_const]
    · have witness : ∃ u, ∀ t ∈ ([a, b, c] : List (Fin n)), t = u ∨ G.arc t u = true := by
        simp only [wit3, out_rel, in_rel, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at hw
        rcases hw with hs | hs | hs | hs
        · refine ⟨a, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all
        · refine ⟨b, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all
        · refine ⟨c, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all
        · refine ⟨d, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> simp_all
      obtain ⟨u,hu⟩ := witness
      have hh := local_sum G hfree h ih [a, b, c] (by simp) u hu
      have ht := Int.mul_nonneg (Int.natCast_nonneg (w3 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d))) hh
      rw [←s_mul] at ht
      apply Int.le_trans ht; apply Int.le_of_eq; congr 1; funext e
      simp [loc3, sample, hw, locTerm, inside, allowed, out_rel, in_rel, Bool.and_assoc]
  have hloc4 : 0 ≤ total l (fun a b c d e => loc4 (sample G a b c d e)) := by
    apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro c; apply s_nonneg; intro d
    cases hw : wit4 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d)
    · simp [loc4, sample, hw, s_const]
    · have witness : ∃ u, ∀ t ∈ ([a, b, c, d] : List (Fin n)), t = u ∨ G.arc t u = true := by
        simp only [wit4, out_rel, in_rel, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at hw
        rcases hw with hs | hs | hs | hs
        · refine ⟨a, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp_all
        · refine ⟨b, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp_all
        · refine ⟨c, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp_all
        · refine ⟨d, ?_⟩; intro t ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp_all
      obtain ⟨u,hu⟩ := witness
      have hh := local_sum G hfree h ih [a, b, c, d] (by simp) u hu
      have ht := Int.mul_nonneg (Int.natCast_nonneg (w4 (rel G a b) (rel G a c) (rel G a d) (rel G b c) (rel G b d) (rel G c d))) hh
      rw [←s_mul] at ht
      apply Int.le_trans ht; apply Int.le_of_eq; congr 1; funext e
      simp [loc4, sample, hw, locTerm, inside, allowed, out_rel, in_rel, Bool.and_assoc]
  change 0 ≤ total l _
  simp only [raw, blockGram0, blockGram1, blockGram2, blockGram3, blockGram6, blockGram7, blockGram9, blockGram10, blockGram11, blockGram14, total_add, total_mul]
  omega
end CaccettaHaggkvist.FlagCertificate
