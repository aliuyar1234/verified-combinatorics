import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,3,6,13,17,20,28]
private noncomputable def box1 : List (Fin 29) := [1,4,9,14,17,20,24]
private noncomputable def box2 : List (Fin 29) := [0,3,9,11,19,25,28]
private noncomputable def box3 : List (Fin 29) := [1,4,8,11,19,22,26]
private noncomputable def box4 : List (Fin 29) := [3,4,8,12,15,17,23]
private noncomputable def box5 : List (Fin 29) := [1,4,5,9,15,24,28]
private noncomputable def box6 : List (Fin 29) := [2,5,9,12,14,20,24]
private noncomputable def box7 : List (Fin 29) := [1,4,6,13,17,23,26]
private noncomputable def box8 : List (Fin 29) := [0,9,11,14,17,20,25]
private noncomputable def box9 : List (Fin 29) := [1,6,9,11,14,19,23]
private noncomputable def box10 : List (Fin 29) := [0,5,9,14,20,24,27]
private noncomputable def box11 : List (Fin 29) := [1,4,8,12,15,20,27]
private noncomputable def box12 : List (Fin 29) := [1,3,6,9,13,20,28]
private noncomputable def box13 : List (Fin 29) := [0,4,12,14,19,24,26]
private noncomputable def box14 : List (Fin 29) := [1,5,8,12,15,22,24]
private noncomputable def box15 : List (Fin 29) := [1,4,11,12,15,20,23]
private noncomputable def box16 : List (Fin 29) := [2,4,6,12,15,20,26]
private noncomputable def box17 : List (Fin 29) := [2,4,5,12,14,23,27]
private noncomputable def box18 : List (Fin 29) := [3,5,6,12,13,15,24]
private noncomputable def box19 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box20 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box21 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box22 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18,box19,box20,box21,box22]
private noncomputable def box23 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def seedNeg : List (List (Fin 29)) := [box23]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [3,5,6,12,13,15,24] [2,4,5,12,14,23,27] [2,4,6,12,15,20,26] [1,4,11,12,15,20,23] [1,5,8,12,15,22,24] [0,4,12,14,19,24,26] [1,3,6,9,13,20,28] [1,4,8,12,15,20,27] [0,5,9,14,20,24,27] [1,6,9,11,14,19,23] [0,9,11,14,17,20,25] [1,4,6,13,17,23,26] [2,5,9,12,14,20,24] [1,4,5,9,15,24,28] [3,4,8,12,15,17,23] [1,4,8,11,19,22,26] [0,3,9,11,19,25,28] [1,4,9,14,17,20,24] [1,3,6,13,17,20,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box24 : List (Fin 29) := [0,4,11,16,18,21,28]
private noncomputable def pos0 := box24 :: seedPos
private noncomputable def neg0 := box24 :: seedNeg
private noncomputable def mask0 := fullMask 1 box24 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box24 ||| a) seedEq
private noncomputable def box25 : List (Fin 29) := [0,6,11,12,16,22,28]
private noncomputable def pos1 := box25 :: seedPos
private noncomputable def neg1 := box25 :: neg0
private noncomputable def mask1 := fullMask 1 box25 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box25 ||| a) seedEq
private noncomputable def box26 : List (Fin 29) := [0,4,14,15,21,22,26]
private noncomputable def pos2 := box26 :: seedPos
private noncomputable def neg2 := box26 :: neg1
private noncomputable def mask2 := fullMask 1 box26 ||| seedMask
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box26 ||| a) seedEq
private noncomputable def box27 : List (Fin 29) := [1,2,5,15,21,24,27]
private noncomputable def pos3 := box27 :: seedPos
private noncomputable def neg3 := box27 :: neg2
private noncomputable def mask3 := fullMask 1 box27 ||| seedMask
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box27 ||| a) seedEq
private noncomputable def box28 : List (Fin 29) := [4,7,11,14,17,20,26]
private noncomputable def box29 : List (Fin 29) := [4,9,12,15,17,19,25]
private noncomputable def box30 : List (Fin 29) := [3,9,12,14,17,20,26]
private noncomputable def box31 : List (Fin 29) := [3,8,9,13,19,23,26]
private noncomputable def box32 : List (Fin 29) := [3,7,8,13,17,23,28]
private noncomputable def box33 : List (Fin 29) := [4,8,12,13,19,20,25]
private noncomputable def box34 : List (Fin 29) := [3,8,10,13,19,23,25]
private noncomputable def box35 : List (Fin 29) := [4,7,9,14,16,20,28]
private noncomputable def box36 : List (Fin 29) := [4,8,13,17,19,20,23]
private noncomputable def box37 : List (Fin 29) := [4,9,13,17,18,19,24]
private noncomputable def box38 : List (Fin 29) := [3,6,10,14,18,23,26]
private noncomputable def box39 : List (Fin 29) := [5,8,12,14,17,19,25]
private noncomputable def box40 : List (Fin 29) := [4,8,11,14,18,19,26]
private noncomputable def box41 : List (Fin 29) := [4,8,9,14,17,20,27]
private noncomputable def box42 : List (Fin 29) := [4,8,9,13,18,20,27]
private noncomputable def box43 : List (Fin 29) := [4,6,9,14,18,20,28]
private noncomputable def box44 : List (Fin 29) := [4,6,9,13,19,20,28]
private noncomputable def box45 : List (Fin 29) := [4,7,12,13,19,23,24]
private noncomputable def box46 : List (Fin 29) := [5,9,12,14,17,20,24]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(2610,box27),(899,box28),(29,box29),(435,box30),(899,box31),(29,box32),(116,box33),(957,box34),(290,box35),(1363,box23),(1653,box25),(29,box36),(116,box37),(319,box38),(174,box39),(87,box40),(87,box41),(261,box42),(493,box43),(174,box44),(58,box45),(174,box46)] [(319,box10)] 2639
private theorem checked4 : leaf4.checkCount tally 6 376740 seedMask seedPos neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 seedPos neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK seedEq checked4
private noncomputable def box47 : List (Fin 29) := [3,5,8,10,19,20,24]
private noncomputable def pos5 := box47 :: pos3
private noncomputable def neg5 := box47 :: neg2
private noncomputable def mask5 := fullMask 1 box47 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box47 ||| a) eq3
private noncomputable def box48 : List (Fin 29) := [2,6,11,14,17,25,27]
private noncomputable def box49 : List (Fin 29) := [2,8,9,13,18,26,27]
private noncomputable def box50 : List (Fin 29) := [4,6,9,13,17,25,26]
private noncomputable def box51 : List (Fin 29) := [2,7,9,15,18,24,27]
private noncomputable def box52 : List (Fin 29) := [2,8,12,13,17,23,27]
private noncomputable def box53 : List (Fin 29) := [2,7,9,16,18,23,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(29,box24),(58,box23),(145,box26),(174,box25),(203,box47),(58,box48),(29,box49),(29,box50),(58,box51),(29,box52),(29,box53)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box54 : List (Fin 29) := [1,4,8,15,19,21,25]
private noncomputable def pos7 := box54 :: pos5
private noncomputable def neg7 := box54 :: neg2
private noncomputable def mask7 := fullMask 1 box54 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box54 ||| a) eq5
private noncomputable def box55 : List (Fin 29) := [2,6,12,13,17,22,28]
private noncomputable def box56 : List (Fin 29) := [3,7,10,11,18,24,27]
private noncomputable def box57 : List (Fin 29) := [3,5,11,14,17,24,27]
private noncomputable def box58 : List (Fin 29) := [3,7,10,13,14,24,28]
private noncomputable def box59 : List (Fin 29) := [2,6,9,14,20,24,27]
private noncomputable def box60 : List (Fin 29) := [3,6,9,13,20,22,27]
private noncomputable def box61 : List (Fin 29) := [3,7,12,14,18,20,26]
private noncomputable def box62 : List (Fin 29) := [2,7,12,13,18,22,27]
private noncomputable def box63 : List (Fin 29) := [2,9,10,13,17,23,27]
private noncomputable def box64 : List (Fin 29) := [5,9,12,13,18,20,24]
private noncomputable def box65 : List (Fin 29) := [5,7,10,14,17,23,24]
private noncomputable def box66 : List (Fin 29) := [3,5,10,14,18,24,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(203,box55),(609,box23),(2668,box54),(145,box56),(464,box57),(406,box58),(290,box59),(174,box60),(1218,box25),(290,box61),(203,box62),(290,box63),(232,box64),(29,box65),(261,box66),(87,box38)] [] 1827
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box67 : List (Fin 29) := [2,4,5,14,19,24,26]
private noncomputable def pos9 := box67 :: pos7
private noncomputable def neg9 := box67 :: neg2
private noncomputable def mask9 := fullMask 1 box67 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box67 ||| a) eq7
private noncomputable def box68 : List (Fin 29) := [3,7,9,13,18,20,28]
private noncomputable def box69 : List (Fin 29) := [4,8,9,15,17,19,27]
private noncomputable def box70 : List (Fin 29) := [3,6,8,15,20,22,27]
private noncomputable def box71 : List (Fin 29) := [3,8,10,13,15,23,27]
private noncomputable def box72 : List (Fin 29) := [8,9,10,15,18,20,23]
private noncomputable def box73 : List (Fin 29) := [1,9,12,14,20,23,27]
private noncomputable def box74 : List (Fin 29) := [1,8,13,15,20,22,27]
private noncomputable def box75 : List (Fin 29) := [6,9,12,15,17,19,23]
private noncomputable def box76 : List (Fin 29) := [5,8,13,15,17,20,23]
private noncomputable def box77 : List (Fin 29) := [2,7,9,15,17,22,28]
private noncomputable def box78 : List (Fin 29) := [3,8,9,15,17,22,26]
private noncomputable def box79 : List (Fin 29) := [3,8,9,13,16,23,27]
private noncomputable def box80 : List (Fin 29) := [3,9,13,15,17,21,24]
private noncomputable def box81 : List (Fin 29) := [7,9,12,13,18,20,23]
private noncomputable def box82 : List (Fin 29) := [3,6,9,13,18,23,27]
private noncomputable def box83 : List (Fin 29) := [3,9,12,14,18,20,25]
private noncomputable def box84 : List (Fin 29) := [3,7,9,13,15,23,28]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(290,box68),(29,box69),(116,box70),(2204,box67),(2204,box23),(609,box71),(1595,box25),(58,box72),(406,box73),(261,box74),(116,box75),(29,box76),(29,box77),(232,box78),(203,box79),(29,box80),(87,box81),(406,box82),(29,box83),(319,box84)] [] 2233
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box85 : List (Fin 29) := [3,7,9,11,13,18,23]
private noncomputable def pos11 := box85 :: pos9
private noncomputable def neg11 := box85 :: neg2
private noncomputable def mask11 := fullMask 1 box85 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box85 ||| a) eq9
private noncomputable def box86 : List (Fin 29) := [4,5,8,14,16,25,28]
private noncomputable def box87 : List (Fin 29) := [2,5,8,17,19,24,28]
private noncomputable def box88 : List (Fin 29) := [2,5,8,13,20,26,28]
private noncomputable def box89 : List (Fin 29) := [4,6,10,14,19,20,26]
private noncomputable def box90 : List (Fin 29) := [2,5,10,15,20,24,27]
private noncomputable def box91 : List (Fin 29) := [2,5,10,17,19,23,27]
private noncomputable def box92 : List (Fin 29) := [1,5,10,17,19,25,28]
private noncomputable def box93 : List (Fin 29) := [1,6,10,19,20,24,27]
private noncomputable def box94 : List (Fin 29) := [1,5,11,17,20,26,27]
private noncomputable def box95 : List (Fin 29) := [1,5,14,17,19,25,27]
private noncomputable def box96 : List (Fin 29) := [4,5,8,16,17,26,27]
private noncomputable def box97 : List (Fin 29) := [1,6,10,16,17,26,28]
private noncomputable def box98 : List (Fin 29) := [2,6,8,17,20,24,27]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(3248,box85),(2552,box26),(1363,box25),(232,box24),(928,box23),(203,box86),(754,box87),(58,box88),(232,box89),(1102,box90),(58,box91),(551,box92),(290,box93),(290,box94),(203,box95),(29,box96),(87,box97),(1276,box98)] [] 3248
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box99 : List (Fin 29) := [2,4,9,12,15,23,26]
private noncomputable def pos13 := box99 :: pos11
private noncomputable def neg13 := box99 :: neg2
private noncomputable def mask13 := fullMask 1 box99 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box99 ||| a) eq11
private noncomputable def box100 : List (Fin 29) := [3,6,11,14,18,20,27]
private noncomputable def box101 : List (Fin 29) := [5,8,11,13,18,20,24]
private noncomputable def box102 : List (Fin 29) := [1,8,12,14,18,24,27]
private noncomputable def box103 : List (Fin 29) := [1,6,13,17,20,24,26]
private noncomputable def box104 : List (Fin 29) := [3,6,8,14,19,23,27]
private noncomputable def box105 : List (Fin 29) := [3,5,8,14,20,22,28]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(232,box99),(58,box25),(203,box23),(58,box24),(29,box100),(29,box101),(29,box102),(58,box103),(58,box104),(87,box105)] [] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box106 : List (Fin 29) := [2,5,8,12,13,20,28]
private noncomputable def pos15 := box106 :: pos13
private noncomputable def neg15 := box106 :: neg2
private noncomputable def mask15 := fullMask 1 box106 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box106 ||| a) eq13
private noncomputable def box107 : List (Fin 29) := [1,9,11,16,18,24,26]
private noncomputable def box108 : List (Fin 29) := [1,6,11,17,19,23,27]
private noncomputable def box109 : List (Fin 29) := [3,6,9,13,17,23,27]
private noncomputable def box110 : List (Fin 29) := [3,4,10,16,19,24,27]
private noncomputable def box111 : List (Fin 29) := [3,6,9,11,21,24,27]
private noncomputable def box112 : List (Fin 29) := [3,6,9,14,18,24,26]
private noncomputable def box113 : List (Fin 29) := [4,6,11,15,17,23,24]
private noncomputable def box114 : List (Fin 29) := [1,8,11,15,19,22,27]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(203,box106),(29,box107),(203,box23),(116,box26),(29,box108),(58,box109),(58,box110),(29,box111),(58,box112),(29,box113),(29,box114)] [] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box115 : List (Fin 29) := [2,5,11,13,17,20,23]
private noncomputable def pos17 := box115 :: pos15
private noncomputable def neg17 := box115 :: neg2
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [1,2,5,15,21,24,27] [3,5,8,10,19,20,24] [1,4,8,15,19,21,25] [2,4,5,14,19,24,26] [3,7,9,11,13,18,23] [2,4,9,12,15,23,26] [2,5,8,12,13,20,28] [2,5,11,13,17,20,23]
private theorem cached17 : fullMask 1 box115 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box115 ||| a) eq15).trans cached17
private noncomputable def box116 : List (Fin 29) := [2,5,7,14,19,27,28]
private noncomputable def box117 : List (Fin 29) := [2,5,8,15,18,25,28]
private noncomputable def box118 : List (Fin 29) := [1,6,9,12,20,26,28]
private noncomputable def box119 : List (Fin 29) := [1,6,9,14,23,25,27]
private noncomputable def box120 : List (Fin 29) := [1,3,9,15,24,27,28]
private noncomputable def box121 : List (Fin 29) := [2,3,9,15,23,25,28]
private noncomputable def box122 : List (Fin 29) := [4,8,9,10,15,24,28]
private noncomputable def box123 : List (Fin 29) := [3,4,9,12,19,26,28]
private noncomputable def box124 : List (Fin 29) := [3,6,8,12,19,24,27]
private noncomputable def box125 : List (Fin 29) := [4,6,8,12,17,23,27]
private noncomputable def box126 : List (Fin 29) := [4,8,9,14,16,19,27]
private noncomputable def box127 : List (Fin 29) := [1,7,9,13,18,26,28]
private noncomputable def box128 : List (Fin 29) := [1,8,9,14,19,23,28]
private noncomputable def box129 : List (Fin 29) := [1,7,8,15,18,26,28]
private noncomputable def box130 : List (Fin 29) := [4,8,9,13,15,19,28]
private noncomputable def box131 : List (Fin 29) := [3,6,10,14,16,24,26]
private noncomputable def box132 : List (Fin 29) := [3,6,8,10,18,26,28]
private noncomputable def box133 : List (Fin 29) := [3,6,9,14,15,26,27]
private noncomputable def box134 : List (Fin 29) := [3,5,8,13,16,26,28]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(1073,box116),(406,box117),(1566,box118),(2842,box119),(23200,box115),(12760,box26),(2581,box25),(21431,box23),(3422,box120),(87,box121),(2494,box122),(4959,box123),(13079,box124),(1566,box125),(493,box126),(1450,box127),(2668,box128),(812,box129),(2494,box130),(174,box131),(667,box132),(2291,box133),(87,box134)] [] 24766
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box135 : List (Fin 29) := [4,6,7,9,14,20,25]
private noncomputable def pos19 := box135 :: pos17
private noncomputable def neg19 := box135 :: neg2
private noncomputable def mask19 := fullMask 1 box135 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box135 ||| a) eq17
private noncomputable def box136 : List (Fin 29) := [2,3,11,15,20,24,28]
private noncomputable def box137 : List (Fin 29) := [3,5,10,13,19,22,27]
private noncomputable def box138 : List (Fin 29) := [2,8,13,15,17,23,24]
private noncomputable def box139 : List (Fin 29) := [1,3,12,19,23,24,27]
private noncomputable def box140 : List (Fin 29) := [1,8,12,14,19,23,26]
private noncomputable def box141 : List (Fin 29) := [2,5,12,15,18,22,27]
private noncomputable def box142 : List (Fin 29) := [2,5,11,13,17,24,28]
private noncomputable def box143 : List (Fin 29) := [2,5,11,15,19,22,27]
private noncomputable def box144 : List (Fin 29) := [1,3,13,17,21,23,28]
private noncomputable def box145 : List (Fin 29) := [1,9,12,15,17,23,26]
private noncomputable def box146 : List (Fin 29) := [1,8,12,15,17,24,26]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(174,box135),(29,box24),(145,box23),(29,box25),(29,box136),(58,box137),(29,box138),(58,box139),(29,box140),(29,box141),(58,box142),(58,box143),(58,box144),(29,box145),(29,box146)] [] 203
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box147 : List (Fin 29) := [1,2,5,12,23,27,28]
private noncomputable def pos21 := box147 :: pos19
private noncomputable def neg21 := box147 :: neg2
private noncomputable def mask21 := fullMask 1 box147 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box147 ||| a) eq19
private noncomputable def box148 : List (Fin 29) := [4,9,11,13,16,20,24]
private noncomputable def box149 : List (Fin 29) := [3,6,10,15,19,22,24]
private noncomputable def box150 : List (Fin 29) := [5,6,9,15,18,20,25]
private noncomputable def box151 : List (Fin 29) := [3,8,13,15,16,20,24]
private noncomputable def box152 : List (Fin 29) := [5,6,9,13,17,22,25]
private noncomputable def box153 : List (Fin 29) := [3,8,9,14,17,22,25]
private noncomputable def box154 : List (Fin 29) := [3,6,9,14,17,23,26]
private noncomputable def box155 : List (Fin 29) := [4,7,9,14,17,19,26]
private noncomputable def box156 : List (Fin 29) := [4,6,9,13,18,22,25]
private noncomputable def box157 : List (Fin 29) := [3,8,9,13,16,22,26]
private noncomputable def box158 : List (Fin 29) := [5,6,8,13,19,21,26]
private noncomputable def box159 : List (Fin 29) := [1,8,12,14,19,22,26]
private noncomputable def box160 : List (Fin 29) := [2,6,11,14,19,22,26]
private noncomputable def box161 : List (Fin 29) := [3,6,11,14,20,22,24]
private noncomputable def box162 : List (Fin 29) := [2,6,9,14,19,22,27]
private noncomputable def box163 : List (Fin 29) := [4,8,12,15,17,20,22]
private noncomputable def box164 : List (Fin 29) := [2,8,13,15,19,22,23]
private noncomputable def box165 : List (Fin 29) := [4,8,11,13,15,19,26]
private noncomputable def box166 : List (Fin 29) := [3,6,9,15,18,21,26]
private noncomputable def box167 : List (Fin 29) := [1,6,9,17,20,23,27]
private noncomputable def box168 : List (Fin 29) := [1,6,9,15,20,22,28]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(1334,box26),(1711,box25),(18067,box23),(18937,box147),(4176,box148),(3045,box149),(1247,box150),(5974,box151),(609,box152),(493,box153),(1044,box154),(7569,box155),(696,box156),(1247,box157),(319,box158),(899,box159),(493,box160),(7917,box161),(1363,box162),(522,box163),(319,box164),(6815,box165),(1392,box166),(812,box167),(464,box168)] [] 21112
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box169 : List (Fin 29) := [3,8,10,13,17,19,22]
private noncomputable def pos23 := box169 :: pos21
private noncomputable def neg23 := box169 :: neg2
private noncomputable def mask23 := fullMask 1 box169 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box169 ||| a) eq21
private noncomputable def box170 : List (Fin 29) := [1,5,12,14,19,24,27]
private noncomputable def box171 : List (Fin 29) := [3,5,8,13,20,24,26]
private noncomputable def box172 : List (Fin 29) := [2,4,8,15,20,23,28]
private noncomputable def box173 : List (Fin 29) := [2,6,9,13,17,23,27]
private noncomputable def box174 : List (Fin 29) := [1,4,12,14,20,23,28]
private noncomputable def box175 : List (Fin 29) := [2,4,7,15,19,25,28]
private noncomputable def box176 : List (Fin 29) := [1,7,9,14,18,24,27]
private noncomputable def box177 : List (Fin 29) := [4,6,8,11,15,24,27]
private noncomputable def box178 : List (Fin 29) := [1,4,11,15,18,24,28]
private noncomputable def box179 : List (Fin 29) := [1,5,9,15,18,24,28]
private noncomputable def box180 : List (Fin 29) := [3,5,11,14,16,23,26]
private noncomputable def box181 : List (Fin 29) := [3,5,9,11,20,23,27]
private noncomputable def box182 : List (Fin 29) := [3,5,9,14,17,24,26]
private noncomputable def box183 : List (Fin 29) := [1,4,8,15,20,26,28]
private noncomputable def box184 : List (Fin 29) := [2,5,9,14,21,24,26]
private noncomputable def box185 : List (Fin 29) := [2,6,9,14,19,23,26]
private noncomputable def box186 : List (Fin 29) := [2,4,8,14,18,25,28]
private noncomputable def box187 : List (Fin 29) := [1,6,9,14,20,24,27]
private noncomputable def box188 : List (Fin 29) := [2,4,12,15,20,23,26]
private noncomputable def box189 : List (Fin 29) := [3,6,8,12,19,23,26]
private noncomputable def box190 : List (Fin 29) := [2,5,7,12,20,25,28]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(15428,box23),(5133,box170),(5829,box26),(2523,box171),(174,box172),(7134,box173),(12876,box169),(957,box174),(5974,box25),(1073,box175),(667,box176),(3219,box177),(2813,box178),(2291,box179),(464,box180),(3625,box181),(2523,box182),(2552,box183),(609,box184),(2929,box185),(667,box186),(2755,box187),(4582,box188),(667,box24),(522,box189),(5365,box190)] [] 22533
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box191 : List (Fin 29) := [1,7,11,15,18,23,24]
private noncomputable def box192 : List (Fin 29) := [1,7,11,13,15,23,27]
private noncomputable def box193 : List (Fin 29) := [3,5,10,14,18,20,26]
private noncomputable def box194 : List (Fin 29) := [3,6,8,12,16,20,28]
private noncomputable def box195 : List (Fin 29) := [3,6,9,10,17,20,28]
private noncomputable def box196 : List (Fin 29) := [0,6,12,15,20,24,27]
private noncomputable def box197 : List (Fin 29) := [0,6,12,17,20,24,26]
private noncomputable def box198 : List (Fin 29) := [2,4,8,13,19,25,27]
private noncomputable def box199 : List (Fin 29) := [3,5,9,13,16,21,27]
private noncomputable def box200 : List (Fin 29) := [3,4,9,17,19,22,25]
private noncomputable def box201 : List (Fin 29) := [3,5,9,13,19,23,25]
private noncomputable def box202 : List (Fin 29) := [5,6,10,12,14,21,25]
private noncomputable def box203 : List (Fin 29) := [2,6,11,12,16,21,27]
private noncomputable def box204 : List (Fin 29) := [2,6,9,12,19,22,26]
private noncomputable def box205 : List (Fin 29) := [2,6,10,14,17,22,25]
private noncomputable def box206 : List (Fin 29) := [2,6,12,15,19,21,23]
private noncomputable def box207 : List (Fin 29) := [1,8,9,14,15,24,27]
private noncomputable def box208 : List (Fin 29) := [0,5,8,17,22,24,28]
private noncomputable def box209 : List (Fin 29) := [1,4,8,14,20,24,28]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(3161,box191),(4292,box192),(3335,box193),(406,box194),(1972,box195),(1943,box196),(58,box197),(3045,box24),(1595,box198),(1711,box199),(1624,box200),(4379,box201),(261,box202),(2175,box203),(2030,box204),(6032,box205),(145,box206),(261,box207),(2291,box208),(4263,box209),(4640,box23)] [] 11977
private theorem checked25 : leaf25.checkCount tally 6 376740 mask23 pos23 neg2 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq23 checked25
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg2 := SignCertificate.splitExcludes box169 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg2 := SignCertificate.splitExcludes box147 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg2 := SignCertificate.splitExcludes box135 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg2 := SignCertificate.splitExcludes box115 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg2 := SignCertificate.splitExcludes box106 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg2 := SignCertificate.splitExcludes box99 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg2 := SignCertificate.splitExcludes box85 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg2 := SignCertificate.splitExcludes box67 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg2 := SignCertificate.splitExcludes box54 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg2 := SignCertificate.splitExcludes box47 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 seedPos neg2 := SignCertificate.splitExcludes box27 (by decide) ok5 ok4
private noncomputable def box210 : List (Fin 29) := [1,7,8,13,17,20,23]
private noncomputable def pos26 := box210 :: pos2
private noncomputable def neg26 := box210 :: neg1
private noncomputable def mask26 := fullMask 1 box210 ||| mask2
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box210 ||| a) eq2
private noncomputable def box211 : List (Fin 29) := [3,4,11,15,19,25,27]
private noncomputable def box212 : List (Fin 29) := [3,5,10,15,19,22,27]
private noncomputable def box213 : List (Fin 29) := [3,5,10,14,21,24,26]
private noncomputable def box214 : List (Fin 29) := [2,5,12,15,22,24,26]
private noncomputable def box215 : List (Fin 29) := [4,6,10,12,18,23,26]
private noncomputable def box216 : List (Fin 29) := [3,5,9,15,18,24,27]
private noncomputable def box217 : List (Fin 29) := [2,6,9,14,19,25,27]
private noncomputable def box218 : List (Fin 29) := [2,4,10,15,19,25,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(87,box24),(232,box210),(58,box211),(29,box212),(87,box25),(87,box213),(58,box214),(29,box215),(29,box216),(87,box217),(29,box23),(29,box218)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask2 pos2 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos2 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq2 checked27
private noncomputable def box219 : List (Fin 29) := [1,4,8,15,18,22,26]
private noncomputable def pos28 := box219 :: pos26
private noncomputable def neg28 := box219 :: neg1
private noncomputable def mask28 := fullMask 1 box219 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box219 ||| a) eq26
private noncomputable def box220 : List (Fin 29) := [3,5,9,13,19,25,27]
private noncomputable def box221 : List (Fin 29) := [3,5,10,13,19,24,27]
private noncomputable def box222 : List (Fin 29) := [3,8,13,14,20,21,24]
private noncomputable def box223 : List (Fin 29) := [3,7,10,13,17,21,27]
private noncomputable def box224 : List (Fin 29) := [3,7,13,14,17,22,25]
private noncomputable def box225 : List (Fin 29) := [2,5,9,14,21,23,28]
private noncomputable def box226 : List (Fin 29) := [5,6,12,14,17,21,25]
private noncomputable def box227 : List (Fin 29) := [2,5,11,14,20,24,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(29,box220),(29,box221),(116,box23),(290,box219),(174,box25),(58,box222),(58,box223),(29,box224),(29,box225),(29,box226),(87,box227)] [(87,box26)] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box228 : List (Fin 29) := [2,5,9,12,13,22,26]
private noncomputable def pos30 := box228 :: pos28
private noncomputable def neg30 := box228 :: neg1
private noncomputable def mask30 := fullMask 1 box228 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box228 ||| a) eq28
private noncomputable def box229 : List (Fin 29) := [3,8,13,15,17,20,25]
private noncomputable def box230 : List (Fin 29) := [3,6,8,14,18,24,27]
private noncomputable def box231 : List (Fin 29) := [1,7,12,15,20,24,27]
private noncomputable def box232 : List (Fin 29) := [4,8,13,15,19,20,23]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(174,box24),(29,box229),(232,box228),(174,box23),(29,box25),(145,box230),(29,box231),(29,box232)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box233 : List (Fin 29) := [3,5,7,9,13,23,26]
private noncomputable def pos32 := box233 :: pos30
private noncomputable def neg32 := box233 :: neg1
private noncomputable def mask32 := fullMask 1 box233 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box233 ||| a) eq30
private noncomputable def box234 : List (Fin 29) := [2,6,14,15,18,21,27]
private noncomputable def box235 : List (Fin 29) := [1,6,12,15,22,24,27]
private noncomputable def box236 : List (Fin 29) := [1,6,12,16,20,24,27]
private noncomputable def box237 : List (Fin 29) := [2,8,12,15,18,20,27]
private noncomputable def box238 : List (Fin 29) := [2,9,11,14,19,24,25]
private noncomputable def box239 : List (Fin 29) := [2,11,12,15,19,23,24]
private noncomputable def box240 : List (Fin 29) := [1,10,15,17,19,24,25]
private noncomputable def box241 : List (Fin 29) := [4,6,12,14,19,20,25]
private noncomputable def box242 : List (Fin 29) := [2,6,13,15,20,24,25]
private noncomputable def box243 : List (Fin 29) := [2,9,13,15,20,22,24]
private noncomputable def box244 : List (Fin 29) := [2,12,13,14,17,20,27]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(609,box234),(812,box235),(957,box236),(4698,box24),(6235,box233),(1479,box237),(203,box238),(174,box239),(783,box25),(261,box240),(3451,box23),(29,box241),(1537,box242),(609,box243),(870,box244)] [] 5481
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box245 : List (Fin 29) := [2,4,5,11,17,20,28]
private noncomputable def pos34 := box245 :: pos32
private noncomputable def neg34 := box245 :: neg1
private noncomputable def mask34 := fullMask 1 box245 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box245 ||| a) eq32
private noncomputable def box246 : List (Fin 29) := [1,8,11,13,23,24,27]
private noncomputable def box247 : List (Fin 29) := [3,6,9,14,19,23,26]
private noncomputable def box248 : List (Fin 29) := [6,9,12,13,15,21,24]
private noncomputable def box249 : List (Fin 29) := [1,9,13,14,19,23,27]
private noncomputable def box250 : List (Fin 29) := [1,8,13,15,22,23,26]
private noncomputable def box251 : List (Fin 29) := [3,9,12,14,15,22,26]
private noncomputable def box252 : List (Fin 29) := [3,8,11,13,15,22,27]
private noncomputable def box253 : List (Fin 29) := [1,6,14,15,22,23,27]
private noncomputable def box254 : List (Fin 29) := [1,7,12,15,19,24,27]
private noncomputable def box255 : List (Fin 29) := [1,7,12,14,21,24,27]
private noncomputable def box256 : List (Fin 29) := [3,6,9,13,19,24,26]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(406,box245),(406,box23),(29,box246),(174,box247),(58,box248),(29,box249),(87,box250),(29,box251),(87,box252),(58,box253),(87,box254),(116,box255),(116,box256)] [] 406
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box257 : List (Fin 29) := [4,6,8,11,13,17,23]
private noncomputable def pos36 := box257 :: pos34
private noncomputable def neg36 := box257 :: neg1
private noncomputable def mask36 := fullMask 1 box257 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box257 ||| a) eq34
private noncomputable def box258 : List (Fin 29) := [2,6,9,15,19,23,27]
private noncomputable def box259 : List (Fin 29) := [1,6,12,15,17,25,28]
private noncomputable def box260 : List (Fin 29) := [2,3,12,15,22,24,28]
private noncomputable def box261 : List (Fin 29) := [1,5,9,14,21,27,28]
private noncomputable def box262 : List (Fin 29) := [1,5,8,15,22,26,28]
private noncomputable def box263 : List (Fin 29) := [1,4,9,15,23,26,28]
private noncomputable def box264 : List (Fin 29) := [1,3,9,18,24,26,28]
private noncomputable def box265 : List (Fin 29) := [2,3,13,15,20,25,28]
private noncomputable def box266 : List (Fin 29) := [2,5,10,15,19,24,27]
private noncomputable def box267 : List (Fin 29) := [1,3,11,15,23,27,28]
private noncomputable def box268 : List (Fin 29) := [1,9,12,15,19,22,27]
private noncomputable def box269 : List (Fin 29) := [3,5,9,15,20,22,27]
private noncomputable def box270 : List (Fin 29) := [3,9,12,14,15,20,27]
private noncomputable def box271 : List (Fin 29) := [1,3,12,19,20,26,28]
private noncomputable def box272 : List (Fin 29) := [1,3,14,18,22,24,28]
private noncomputable def box273 : List (Fin 29) := [2,5,12,15,20,24,26]
private noncomputable def box274 : List (Fin 29) := [2,5,9,15,19,26,27]
private noncomputable def box275 : List (Fin 29) := [2,5,9,14,20,26,27]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(145,box258),(232,box259),(145,box24),(1479,box25),(22330,box23),(3480,box260),(23722,box257),(1479,box261),(232,box262),(87,box263),(1682,box264),(232,box265),(1624,box266),(145,box267),(5336,box268),(2146,box269),(1508,box270),(3480,box271),(11281,box272),(6902,box273),(1885,box274),(9686,box275)] [] 23954
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box276 : List (Fin 29) := [1,6,11,13,17,20,23]
private noncomputable def pos38 := box276 :: pos36
private noncomputable def neg38 := box276 :: neg1
private noncomputable def mask38 : Nat := unionDigits% 29 1 1 seedMask [0,4,14,15,21,22,26] [1,7,8,13,17,20,23] [1,4,8,15,18,22,26] [2,5,9,12,13,22,26] [3,5,7,9,13,23,26] [2,4,5,11,17,20,28] [4,6,8,11,13,17,23] [1,6,11,13,17,20,23]
private theorem cached38 : fullMask 1 box276 ||| mask36 = mask38 := by decide +kernel
private theorem eq38 : fullUnion 1 pos38 = mask38 := (congrArg (fun a => fullMask 1 box276 ||| a) eq36).trans cached38
private noncomputable def box277 : List (Fin 29) := [3,5,8,15,23,24,26]
private noncomputable def box278 : List (Fin 29) := [4,8,9,14,15,24,26]
private noncomputable def box279 : List (Fin 29) := [2,4,8,15,20,25,28]
private noncomputable def box280 : List (Fin 29) := [2,5,8,14,21,26,27]
private noncomputable def box281 : List (Fin 29) := [3,5,9,12,19,26,27]
private noncomputable def box282 : List (Fin 29) := [3,5,9,15,19,22,27]
private noncomputable def box283 : List (Fin 29) := [3,8,9,13,15,24,27]
private noncomputable def box284 : List (Fin 29) := [2,4,10,14,19,24,28]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(232,box276),(145,box23),(29,box24),(29,box277),(29,box278),(29,box123),(58,box279),(29,box25),(58,box280),(58,box281),(58,box282),(29,box283),(58,box284)] [] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box285 : List (Fin 29) := [2,3,6,13,17,23,27]
private noncomputable def pos40 := box285 :: pos38
private noncomputable def neg40 := box285 :: neg1
private noncomputable def mask40 := fullMask 1 box285 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box285 ||| a) eq38
private noncomputable def box286 : List (Fin 29) := [2,5,13,17,19,22,26]
private noncomputable def box287 : List (Fin 29) := [1,8,12,14,21,24,26]
private noncomputable def box288 : List (Fin 29) := [5,8,10,12,15,21,26]
private noncomputable def box289 : List (Fin 29) := [5,9,11,12,15,20,26]
private noncomputable def box290 : List (Fin 29) := [5,8,9,12,15,21,27]
private noncomputable def box291 : List (Fin 29) := [5,8,12,14,19,21,22]
private noncomputable def box292 : List (Fin 29) := [4,7,9,14,19,22,24]
private noncomputable def box293 : List (Fin 29) := [1,5,10,14,19,26,28]
private noncomputable def box294 : List (Fin 29) := [1,6,8,15,19,26,28]
private noncomputable def box295 : List (Fin 29) := [1,5,10,15,20,24,28]
private noncomputable def box296 : List (Fin 29) := [3,5,9,15,19,24,26]
private noncomputable def box297 : List (Fin 29) := [4,5,9,15,19,23,26]
private noncomputable def box298 : List (Fin 29) := [4,8,9,14,19,20,25]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(29,box286),(348,box24),(986,box285),(377,box287),(638,box23),(116,box288),(290,box289),(29,box290),(29,box291),(261,box292),(174,box25),(116,box293),(29,box294),(348,box295),(29,box296),(29,box297),(377,box298)] [] 1015
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box299 : List (Fin 29) := [3,8,9,12,14,15,24]
private noncomputable def pos42 := box299 :: pos40
private noncomputable def neg42 := box299 :: neg1
private noncomputable def mask42 := fullMask 1 box299 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box299 ||| a) eq40
private noncomputable def box300 : List (Fin 29) := [1,6,8,15,23,26,27]
private noncomputable def box301 : List (Fin 29) := [2,5,10,17,20,23,26]
private noncomputable def box302 : List (Fin 29) := [4,6,7,13,20,23,27]
private noncomputable def box303 : List (Fin 29) := [1,3,11,20,22,26,27]
private noncomputable def box304 : List (Fin 29) := [2,5,6,14,22,26,28]
private noncomputable def box305 : List (Fin 29) := [2,4,7,18,22,26,27]
private noncomputable def box306 : List (Fin 29) := [2,6,12,13,19,24,26]
private noncomputable def box307 : List (Fin 29) := [1,4,6,19,24,27,28]
private noncomputable def box308 : List (Fin 29) := [1,4,12,19,20,25,27]
private noncomputable def box309 : List (Fin 29) := [2,4,6,19,22,25,28]
private noncomputable def box310 : List (Fin 29) := [2,5,11,17,19,23,26]
private noncomputable def box311 : List (Fin 29) := [1,5,13,17,20,23,27]
private noncomputable def box312 : List (Fin 29) := [1,5,11,19,21,23,27]
private noncomputable def box313 : List (Fin 29) := [2,5,11,18,20,22,26]
private noncomputable def box314 : List (Fin 29) := [4,6,9,12,19,22,26]
private noncomputable def box315 : List (Fin 29) := [4,5,6,18,20,26,27]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(116,box300),(2523,box299),(725,box24),(870,box301),(1073,box25),(319,box302),(1769,box23),(116,box303),(116,box304),(551,box305),(116,box306),(319,box307),(145,box308),(406,box309),(319,box310),(870,box311),(145,box312),(261,box313),(116,box314),(58,box315)] [] 2639
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box316 : List (Fin 29) := [1,3,5,18,20,24,27]
private noncomputable def pos44 := box316 :: pos42
private noncomputable def neg44 := box316 :: neg1
private noncomputable def mask44 := fullMask 1 box316 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box316 ||| a) eq42
private noncomputable def box317 : List (Fin 29) := [3,8,10,13,17,22,25]
private noncomputable def box318 : List (Fin 29) := [5,7,10,13,16,19,26]
private noncomputable def box319 : List (Fin 29) := [4,8,10,12,15,22,26]
private noncomputable def box320 : List (Fin 29) := [4,9,12,13,15,19,26]
private noncomputable def box321 : List (Fin 29) := [2,8,9,14,19,23,26]
private noncomputable def box322 : List (Fin 29) := [4,7,9,13,15,20,28]
private noncomputable def box323 : List (Fin 29) := [4,7,9,14,17,21,25]
private noncomputable def box324 : List (Fin 29) := [2,10,13,14,17,20,26]
private noncomputable def box325 : List (Fin 29) := [5,10,13,14,15,21,23]
private noncomputable def box326 : List (Fin 29) := [4,9,10,13,17,21,24]
private noncomputable def box327 : List (Fin 29) := [4,6,10,14,17,21,25]
private noncomputable def box328 : List (Fin 29) := [2,8,11,13,19,23,25]
private noncomputable def box329 : List (Fin 29) := [2,7,12,15,17,23,25]
private noncomputable def box330 : List (Fin 29) := [4,7,11,13,15,21,26]
private noncomputable def box331 : List (Fin 29) := [2,7,10,15,17,21,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(1711,box316),(116,box317),(29,box318),(348,box319),(58,box320),(493,box23),(1479,box25),(1015,box321),(58,box322),(290,box130),(290,box323),(87,box324),(116,box325),(145,box326),(348,box327),(58,box328),(522,box329),(290,box330),(145,box331)] [(29,box10)] 1827
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box332 : List (Fin 29) := [1,6,9,13,17,23,26]
private noncomputable def pos46 := box332 :: pos44
private noncomputable def neg46 := box332 :: neg1
private noncomputable def mask46 := fullMask 1 box332 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box332 ||| a) eq44
private noncomputable def box333 : List (Fin 29) := [2,4,11,15,19,24,27]
private noncomputable def box334 : List (Fin 29) := [3,5,8,13,18,22,28]
private noncomputable def box335 : List (Fin 29) := [3,5,8,14,18,21,28]
private noncomputable def box336 : List (Fin 29) := [3,5,10,12,19,22,27]
private noncomputable def box337 : List (Fin 29) := [2,7,10,14,18,20,27]
private noncomputable def box338 : List (Fin 29) := [2,5,8,15,20,22,28]
private noncomputable def box339 : List (Fin 29) := [4,8,12,13,15,20,25]
private noncomputable def box340 : List (Fin 29) := [2,5,8,14,20,25,27]
private noncomputable def box341 : List (Fin 29) := [3,5,11,14,20,22,25]
private noncomputable def box342 : List (Fin 29) := [3,4,8,14,18,24,28]
private noncomputable def box343 : List (Fin 29) := [3,8,12,14,17,20,24]
private noncomputable def box344 : List (Fin 29) := [4,8,12,14,15,21,24]
private noncomputable def box345 : List (Fin 29) := [2,4,10,15,20,24,27]
private noncomputable def box346 : List (Fin 29) := [4,7,8,12,15,21,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(406,box333),(87,box24),(232,box25),(493,box23),(812,box332),(29,box334),(145,box335),(174,box336),(29,box337),(174,box338),(29,box339),(87,box340),(203,box341),(87,box342),(174,box343),(29,box344),(116,box345),(58,box346)] [] 812
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box347 : List (Fin 29) := [1,4,6,14,15,27,28]
private noncomputable def pos48 := box347 :: pos46
private noncomputable def neg48 := box347 :: neg1
private noncomputable def mask48 := fullMask 1 box347 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box347 ||| a) eq46
private noncomputable def box348 : List (Fin 29) := [3,4,9,14,20,23,27]
private noncomputable def box349 : List (Fin 29) := [2,4,12,14,19,23,27]
private noncomputable def box350 : List (Fin 29) := [3,5,9,12,20,24,26]
private noncomputable def box351 : List (Fin 29) := [2,5,11,13,20,24,26]
private noncomputable def box352 : List (Fin 29) := [2,5,10,13,19,23,27]
private noncomputable def box353 : List (Fin 29) := [3,8,12,13,17,20,24]
private noncomputable def box354 : List (Fin 29) := [4,8,9,13,19,22,23]
private noncomputable def box355 : List (Fin 29) := [3,7,9,13,19,23,24]
private noncomputable def box356 : List (Fin 29) := [2,5,9,15,22,23,26]
private noncomputable def box357 : List (Fin 29) := [2,6,8,17,20,23,26]
private noncomputable def box358 : List (Fin 29) := [2,8,11,16,19,20,24]
private noncomputable def box359 : List (Fin 29) := [2,5,11,15,19,22,26]
private noncomputable def box360 : List (Fin 29) := [3,5,11,14,17,22,26]
private noncomputable def box361 : List (Fin 29) := [2,8,9,14,19,22,26]
private noncomputable def box362 : List (Fin 29) := [2,8,11,13,19,20,26]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(609,box23),(174,box25),(29,box24),(406,box347),(29,box348),(58,box349),(174,box350),(29,box351),(116,box352),(203,box353),(87,box354),(116,box355),(174,box356),(29,box357),(87,box358),(29,box359),(87,box360),(29,box361),(58,box362)] [] 609
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box363 : List (Fin 29) := [1,3,8,15,22,26,28]
private noncomputable def box364 : List (Fin 29) := [3,8,9,14,16,19,26]
private noncomputable def box365 : List (Fin 29) := [1,7,12,15,20,21,26]
private noncomputable def box366 : List (Fin 29) := [3,5,8,15,19,21,26]
private noncomputable def box367 : List (Fin 29) := [2,5,10,14,18,24,26]
private noncomputable def box368 : List (Fin 29) := [3,5,10,14,17,22,25]
private noncomputable def box369 : List (Fin 29) := [2,5,10,15,20,22,25]
private noncomputable def box370 : List (Fin 29) := [2,4,9,14,21,23,27]
private noncomputable def box371 : List (Fin 29) := [1,4,12,13,20,24,28]
private noncomputable def box372 : List (Fin 29) := [3,4,8,13,19,24,27]
private noncomputable def box373 : List (Fin 29) := [1,4,9,17,23,24,27]
private noncomputable def box374 : List (Fin 29) := [2,7,12,14,19,20,24]
private noncomputable def box375 : List (Fin 29) := [1,8,11,15,19,20,27]
private noncomputable def box376 : List (Fin 29) := [1,5,11,15,20,23,27]
private noncomputable def box377 : List (Fin 29) := [1,7,9,14,20,24,27]
private noncomputable def box378 : List (Fin 29) := [1,5,8,15,20,24,28]
private noncomputable def box379 : List (Fin 29) := [4,5,9,14,17,20,26]
private noncomputable def box380 : List (Fin 29) := [2,6,8,13,22,23,26]
private noncomputable def box381 : List (Fin 29) := [4,6,9,13,18,20,24]
private noncomputable def box382 : List (Fin 29) := [2,6,13,14,17,20,26]
private noncomputable def box383 : List (Fin 29) := [3,7,11,13,15,19,26]
private noncomputable def box384 : List (Fin 29) := [2,5,8,12,18,23,28]
private noncomputable def box385 : List (Fin 29) := [3,8,9,13,15,19,27]
private noncomputable def box386 : List (Fin 29) := [3,8,12,13,15,19,25]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(1769,box363),(8642,box25),(435,box364),(145,box365),(2842,box366),(1682,box367),(4002,box368),(1305,box369),(9657,box23),(4002,box370),(1044,box371),(1160,box372),(6293,box373),(667,box374),(2465,box375),(957,box376),(1595,box377),(725,box378),(667,box379),(928,box380),(3480,box381),(3596,box382),(4582,box383),(4466,box384),(174,box385),(1682,box386)] [] 16646
private theorem checked50 : leaf50.checkCount tally 6 376740 mask48 pos48 neg1 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq48 checked50
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg1 := SignCertificate.splitExcludes box347 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg1 := SignCertificate.splitExcludes box332 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg1 := SignCertificate.splitExcludes box316 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg1 := SignCertificate.splitExcludes box299 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg1 := SignCertificate.splitExcludes box285 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg1 := SignCertificate.splitExcludes box276 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg1 := SignCertificate.splitExcludes box257 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg1 := SignCertificate.splitExcludes box245 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg1 := SignCertificate.splitExcludes box233 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg1 := SignCertificate.splitExcludes box228 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg1 := SignCertificate.splitExcludes box219 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos2 neg1 := SignCertificate.splitExcludes box210 (by decide) ok28 ok27
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.splitExcludes box26 (by decide) ok26 ok3
private noncomputable def box387 : List (Fin 29) := [2,7,9,12,14,17,22]
private noncomputable def pos51 := box387 :: pos1
private noncomputable def neg51 := box387 :: neg0
private noncomputable def mask51 := fullMask 1 box387 ||| mask1
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box387 ||| a) eq1
private noncomputable def box388 : List (Fin 29) := [1,5,13,15,23,25,27]
private noncomputable def box389 : List (Fin 29) := [3,6,8,13,20,24,27]
private noncomputable def box390 : List (Fin 29) := [3,6,10,13,18,24,26]
private noncomputable def box391 : List (Fin 29) := [1,5,10,17,23,26,27]
private noncomputable def box392 : List (Fin 29) := [3,6,8,15,20,24,26]
private noncomputable def box393 : List (Fin 29) := [3,5,10,15,18,25,26]
private noncomputable def box394 : List (Fin 29) := [5,6,8,15,20,24,25]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(203,box24),(203,box387),(58,box23),(87,box388),(58,box389),(58,box390),(58,box391),(58,box392),(29,box393),(29,box394)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask1 pos1 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos1 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq1 checked52
private noncomputable def box395 : List (Fin 29) := [4,5,8,12,13,17,22]
private noncomputable def pos53 := box395 :: pos51
private noncomputable def neg53 := box395 :: neg0
private noncomputable def mask53 := fullMask 1 box395 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box395 ||| a) eq51
private noncomputable def box396 : List (Fin 29) := [2,3,12,15,22,25,28]
private noncomputable def box397 : List (Fin 29) := [1,9,11,15,19,24,27]
private noncomputable def box398 : List (Fin 29) := [1,3,11,18,22,26,28]
private noncomputable def box399 : List (Fin 29) := [1,3,15,18,20,27,28]
private noncomputable def box400 : List (Fin 29) := [2,6,10,15,20,24,26]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(232,box395),(58,box396),(58,box397),(203,box23),(116,box398),(29,box399),(29,box400),(116,box59)] [] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box401 : List (Fin 29) := [3,5,7,9,12,20,27]
private noncomputable def pos55 := box401 :: pos53
private noncomputable def neg55 := box401 :: neg0
private noncomputable def mask55 := fullMask 1 box401 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box401 ||| a) eq53
private noncomputable def box402 : List (Fin 29) := [1,6,13,14,21,23,28]
private noncomputable def box403 : List (Fin 29) := [1,6,13,17,21,24,26]
private noncomputable def box404 : List (Fin 29) := [2,8,11,14,17,24,26]
private noncomputable def box405 : List (Fin 29) := [1,10,14,15,19,23,26]
private noncomputable def box406 : List (Fin 29) := [2,10,12,15,21,22,24]
private noncomputable def box407 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def box408 : List (Fin 29) := [2,6,14,15,19,24,25]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(29,box402),(58,box403),(174,box24),(232,box401),(58,box404),(116,box23),(58,box405),(29,box406),(29,box407),(87,box408)] [(29,box10)] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box409 : List (Fin 29) := [1,5,9,13,17,20,25]
private noncomputable def pos57 := box409 :: pos55
private noncomputable def neg57 := box409 :: neg0
private noncomputable def mask57 := fullMask 1 box409 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box409 ||| a) eq55
private noncomputable def box410 : List (Fin 29) := [2,6,9,15,17,23,28]
private noncomputable def box411 : List (Fin 29) := [4,8,11,13,15,22,26]
private noncomputable def box412 : List (Fin 29) := [3,7,11,14,15,23,27]
private noncomputable def box413 : List (Fin 29) := [3,8,10,15,18,23,24]
private noncomputable def box414 : List (Fin 29) := [3,7,10,12,19,23,26]
private noncomputable def box415 : List (Fin 29) := [3,7,11,12,18,23,26]
private noncomputable def box416 : List (Fin 29) := [2,6,8,14,22,24,27]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(174,box24),(29,box410),(29,box411),(58,box412),(29,box413),(232,box409),(87,box414),(29,box415),(29,box23),(145,box416)] [] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box417 : List (Fin 29) := [2,7,8,12,14,20,24]
private noncomputable def pos59 := box417 :: pos57
private noncomputable def neg59 := box417 :: neg0
private noncomputable def mask59 := fullMask 1 box417 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box417 ||| a) eq57
private noncomputable def box418 : List (Fin 29) := [3,6,9,13,16,26,27]
private noncomputable def box419 : List (Fin 29) := [5,6,9,13,17,23,26]
private noncomputable def box420 : List (Fin 29) := [3,6,10,14,17,23,26]
private noncomputable def box421 : List (Fin 29) := [1,6,9,17,22,25,27]
private noncomputable def box422 : List (Fin 29) := [3,6,9,13,19,22,27]
private noncomputable def box423 : List (Fin 29) := [3,5,10,15,19,23,26]
private noncomputable def box424 : List (Fin 29) := [1,5,13,15,21,25,27]
private noncomputable def box425 : List (Fin 29) := [3,6,10,13,18,23,26]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(203,box24),(203,box417),(29,box418),(29,box419),(58,box23),(29,box420),(58,box421),(29,box422),(87,box423),(87,box424),(29,box425)] [] 203
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def pos61 := box257 :: pos59
private noncomputable def neg61 := box257 :: neg0
private noncomputable def mask61 := fullMask 1 box257 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box257 ||| a) eq59
private noncomputable def box426 : List (Fin 29) := [2,3,9,14,24,26,28]
private noncomputable def box427 : List (Fin 29) := [2,5,12,15,19,24,26]
private noncomputable def box428 : List (Fin 29) := [2,5,10,14,20,24,27]
private noncomputable def box429 : List (Fin 29) := [1,3,13,18,22,24,28]
private noncomputable def box430 : List (Fin 29) := [1,5,9,15,20,27,28]
private noncomputable def box431 : List (Fin 29) := [1,3,14,15,21,27,28]
private noncomputable def box432 : List (Fin 29) := [2,8,9,14,20,22,27]
private noncomputable def box433 : List (Fin 29) := [2,5,9,14,21,25,27]
private noncomputable def box434 : List (Fin 29) := [1,3,12,16,21,26,28]
private noncomputable def box435 : List (Fin 29) := [1,3,12,20,23,26,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(638,box257),(580,box23),(29,box24),(29,box426),(319,box427),(29,box428),(145,box429),(58,box282),(87,box430),(145,box431),(145,box271),(174,box432),(58,box433),(29,box434),(58,box435)] [] 609
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box436 : List (Fin 29) := [3,4,8,10,13,23,25]
private noncomputable def pos63 := box436 :: pos61
private noncomputable def neg63 := box436 :: neg0
private noncomputable def mask63 : Nat := unionDigits% 29 1 1 seedMask [0,6,11,12,16,22,28] [2,7,9,12,14,17,22] [4,5,8,12,13,17,22] [3,5,7,9,12,20,27] [1,5,9,13,17,20,25] [2,7,8,12,14,20,24] [4,6,8,11,13,17,23] [3,4,8,10,13,23,25]
private theorem cached63 : fullMask 1 box436 ||| mask61 = mask63 := by decide +kernel
private theorem eq63 : fullUnion 1 pos63 = mask63 := (congrArg (fun a => fullMask 1 box436 ||| a) eq61).trans cached63
private noncomputable def box437 : List (Fin 29) := [2,6,9,14,17,24,28]
private noncomputable def box438 : List (Fin 29) := [1,6,14,15,20,23,27]
private noncomputable def box439 : List (Fin 29) := [2,8,12,15,17,20,27]
private noncomputable def box440 : List (Fin 29) := [2,6,13,16,19,20,27]
private noncomputable def box441 : List (Fin 29) := [2,5,9,15,20,22,28]
private noncomputable def box442 : List (Fin 29) := [2,7,9,15,19,22,27]
private noncomputable def box443 : List (Fin 29) := [2,6,9,14,20,23,27]
private noncomputable def box444 : List (Fin 29) := [2,9,12,15,19,22,24]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(29,box437),(232,box436),(145,box24),(174,box23),(87,box438),(29,box439),(29,box440),(29,box441),(29,box442),(29,box443),(29,box444)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box445 : List (Fin 29) := [1,4,11,12,15,19,28]
private noncomputable def pos65 := box445 :: pos63
private noncomputable def neg65 := box445 :: neg0
private noncomputable def mask65 := fullMask 1 box445 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box445 ||| a) eq63
private noncomputable def box446 : List (Fin 29) := [3,6,8,14,17,25,27]
private noncomputable def box447 : List (Fin 29) := [2,5,8,17,22,23,27]
private noncomputable def box448 : List (Fin 29) := [2,5,9,14,21,24,27]
private noncomputable def box449 : List (Fin 29) := [3,5,9,14,19,23,27]
private noncomputable def box450 : List (Fin 29) := [2,6,11,14,19,23,26]
private noncomputable def box451 : List (Fin 29) := [3,6,8,14,20,24,26]
private noncomputable def box452 : List (Fin 29) := [3,6,9,13,20,23,26]
private noncomputable def box453 : List (Fin 29) := [3,9,11,16,17,21,24]
private noncomputable def box454 : List (Fin 29) := [3,8,13,14,17,22,24]
private noncomputable def box455 : List (Fin 29) := [6,8,9,13,17,20,26]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(58,box446),(812,box445),(812,box23),(435,box447),(203,box448),(116,box449),(174,box450),(116,box451),(348,box452),(29,box453),(145,box454),(58,box419),(58,box455)] [] 812
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box456 : List (Fin 29) := [3,6,9,12,15,19,23]
private noncomputable def pos67 := box456 :: pos65
private noncomputable def neg67 := box456 :: neg0
private noncomputable def mask67 := fullMask 1 box456 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box456 ||| a) eq65
private noncomputable def box457 : List (Fin 29) := [1,5,11,14,20,25,28]
private noncomputable def box458 : List (Fin 29) := [1,8,13,14,17,26,27]
private noncomputable def box459 : List (Fin 29) := [2,5,8,13,22,26,27]
private noncomputable def box460 : List (Fin 29) := [2,5,12,14,20,24,26]
private noncomputable def box461 : List (Fin 29) := [1,4,13,17,21,24,27]
private noncomputable def box462 : List (Fin 29) := [2,7,8,14,17,24,28]
private noncomputable def box463 : List (Fin 29) := [2,4,11,14,22,24,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(174,box23),(116,box24),(232,box456),(58,box457),(29,box458),(116,box459),(29,box460),(29,box461),(29,box462),(29,box463)] [] 203
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box464 : List (Fin 29) := [2,5,8,12,17,22,24]
private noncomputable def pos69 := box464 :: pos67
private noncomputable def neg69 := box464 :: neg0
private noncomputable def mask69 := fullMask 1 box464 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box464 ||| a) eq67
private noncomputable def box465 : List (Fin 29) := [1,6,9,13,20,26,28]
private noncomputable def box466 : List (Fin 29) := [3,4,9,15,19,22,28]
private noncomputable def box467 : List (Fin 29) := [3,10,12,14,15,20,27]
private noncomputable def box468 : List (Fin 29) := [4,9,11,14,15,20,26]
private noncomputable def box469 : List (Fin 29) := [1,4,14,15,21,25,27]
private noncomputable def box470 : List (Fin 29) := [3,5,7,15,19,25,27]
private noncomputable def box471 : List (Fin 29) := [1,4,11,15,19,26,28]
private noncomputable def box472 : List (Fin 29) := [1,3,13,15,20,27,28]
private noncomputable def box473 : List (Fin 29) := [1,7,11,15,20,25,26]
private noncomputable def box474 : List (Fin 29) := [1,7,10,14,20,25,27]
private noncomputable def box475 : List (Fin 29) := [3,6,10,11,15,27,28]
private noncomputable def box476 : List (Fin 29) := [3,7,11,14,15,22,27]
private noncomputable def box477 : List (Fin 29) := [1,6,13,15,19,23,27]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(319,box465),(203,box466),(1102,box24),(725,box23),(2842,box464),(319,box467),(290,box468),(87,box469),(87,box470),(145,box471),(29,box472),(116,box473),(754,box474),(29,box475),(145,box476),(377,box477)] [] 1827
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box478 : List (Fin 29) := [1,3,7,17,20,22,23]
private noncomputable def pos71 := box478 :: pos69
private noncomputable def neg71 := box478 :: neg0
private noncomputable def mask71 := fullMask 1 box478 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box478 ||| a) eq69
private noncomputable def box479 : List (Fin 29) := [2,5,9,13,22,24,27]
private noncomputable def box480 : List (Fin 29) := [2,6,10,13,15,26,28]
private noncomputable def box481 : List (Fin 29) := [5,6,11,13,15,23,26]
private noncomputable def box482 : List (Fin 29) := [4,9,10,12,14,23,27]
private noncomputable def box483 : List (Fin 29) := [4,8,10,12,14,24,27]
private noncomputable def box484 : List (Fin 29) := [4,9,11,12,14,25,26]
private noncomputable def box485 : List (Fin 29) := [2,6,8,13,19,26,27]
private noncomputable def box486 : List (Fin 29) := [2,6,9,12,21,24,27]
private noncomputable def box487 : List (Fin 29) := [2,6,11,14,15,24,28]
private noncomputable def box488 : List (Fin 29) := [5,8,11,12,14,23,26]
private noncomputable def box489 : List (Fin 29) := [5,6,9,11,19,24,26]
private noncomputable def box490 : List (Fin 29) := [2,5,9,15,18,25,27]
private noncomputable def box491 : List (Fin 29) := [2,6,10,12,19,25,27]
private noncomputable def box492 : List (Fin 29) := [5,6,10,13,14,25,27]
private noncomputable def box493 : List (Fin 29) := [5,8,9,12,15,22,27]
private noncomputable def box494 : List (Fin 29) := [5,9,12,14,15,19,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(232,box479),(928,box24),(1421,box478),(493,box23),(435,box480),(145,box481),(174,box482),(232,box483),(87,box484),(551,box485),(58,box486),(58,box487),(116,box488),(87,box489),(58,box490),(29,box491),(58,box492),(29,box493),(696,box494)] [] 1421
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box495 : List (Fin 29) := [1,5,6,11,13,26,28]
private noncomputable def pos73 := box495 :: pos71
private noncomputable def neg73 := box495 :: neg0
private noncomputable def mask73 := fullMask 1 box495 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box495 ||| a) eq71
private noncomputable def box496 : List (Fin 29) := [2,9,12,17,19,22,23]
private noncomputable def box497 : List (Fin 29) := [4,8,13,14,17,19,24]
private noncomputable def box498 : List (Fin 29) := [2,4,8,17,21,24,27]
private noncomputable def box499 : List (Fin 29) := [3,4,9,15,20,23,27]
private noncomputable def box500 : List (Fin 29) := [3,8,13,15,17,20,24]
private noncomputable def box501 : List (Fin 29) := [2,8,12,15,17,19,27]
private noncomputable def box502 : List (Fin 29) := [2,10,14,15,19,20,24]
private noncomputable def box503 : List (Fin 29) := [2,9,12,14,20,22,24]
private noncomputable def box504 : List (Fin 29) := [3,8,12,14,19,22,23]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(203,box495),(58,box496),(203,box23),(29,box497),(58,box498),(116,box499),(29,box500),(29,box501),(29,box502),(29,box503),(58,box504)] [] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box505 : List (Fin 29) := [2,4,11,15,17,20,23]
private noncomputable def pos75 := box505 :: pos73
private noncomputable def neg75 := box505 :: neg0
private noncomputable def mask75 := fullMask 1 box505 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box505 ||| a) eq73
private noncomputable def box506 : List (Fin 29) := [1,5,9,12,22,26,28]
private noncomputable def box507 : List (Fin 29) := [3,6,8,13,19,22,27]
private noncomputable def box508 : List (Fin 29) := [3,6,12,13,14,23,28]
private noncomputable def box509 : List (Fin 29) := [1,6,12,14,19,24,27]
private noncomputable def box510 : List (Fin 29) := [1,8,9,14,19,26,27]
private noncomputable def box511 : List (Fin 29) := [5,8,9,12,14,23,27]
private noncomputable def box512 : List (Fin 29) := [3,5,9,14,19,24,26]
private noncomputable def box513 : List (Fin 29) := [1,5,7,14,23,26,28]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(203,box23),(203,box505),(116,box506),(116,box507),(58,box508),(29,box509),(29,box510),(29,box511),(29,box512),(29,box513)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box514 : List (Fin 29) := [1,6,12,14,17,22,24]
private noncomputable def pos77 := box514 :: pos75
private noncomputable def neg77 := box514 :: neg0
private noncomputable def mask77 := fullMask 1 box514 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box514 ||| a) eq75
private noncomputable def box515 : List (Fin 29) := [2,4,7,13,20,26,28]
private noncomputable def box516 : List (Fin 29) := [3,5,9,11,19,25,27]
private noncomputable def box517 : List (Fin 29) := [3,7,8,11,19,23,27]
private noncomputable def box518 : List (Fin 29) := [3,5,9,13,20,23,26]
private noncomputable def box519 : List (Fin 29) := [2,8,10,13,15,24,27]
private noncomputable def box520 : List (Fin 29) := [4,8,10,13,15,19,27]
private noncomputable def box521 : List (Fin 29) := [2,8,9,12,19,22,27]
private noncomputable def box522 : List (Fin 29) := [3,7,8,11,15,25,28]
private noncomputable def box523 : List (Fin 29) := [2,4,9,15,18,23,28]
private noncomputable def box524 : List (Fin 29) := [2,4,9,14,19,23,28]
private noncomputable def box525 : List (Fin 29) := [2,5,8,15,20,23,27]
private noncomputable def box526 : List (Fin 29) := [2,3,9,14,20,25,28]
private noncomputable def box527 : List (Fin 29) := [2,6,9,13,19,25,26]
private noncomputable def box528 : List (Fin 29) := [2,7,9,15,18,22,26]
private noncomputable def box529 : List (Fin 29) := [4,8,10,11,15,23,26]
private noncomputable def box530 : List (Fin 29) := [1,8,10,15,19,23,26]
private noncomputable def box531 : List (Fin 29) := [1,3,12,15,19,26,28]
private noncomputable def box532 : List (Fin 29) := [2,5,9,11,19,25,28]
private noncomputable def box533 : List (Fin 29) := [3,8,10,13,17,20,26]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(290,box515),(1479,box514),(725,box24),(899,box23),(406,box516),(174,box517),(580,box518),(145,box519),(319,box520),(29,box521),(145,box522),(116,box523),(87,box524),(551,box525),(58,box526),(145,box527),(116,box528),(87,box529),(29,box530),(116,box531),(87,box532),(145,box533)] [] 1624
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box534 : List (Fin 29) := [4,8,10,12,13,20,24]
private noncomputable def pos79 := box534 :: pos77
private noncomputable def neg79 := box534 :: neg0
private noncomputable def mask79 : Nat := unionDigits% 29 1 1 mask63 [1,4,11,12,15,19,28] [3,6,9,12,15,19,23] [2,5,8,12,17,22,24] [1,3,7,17,20,22,23] [1,5,6,11,13,26,28] [2,4,11,15,17,20,23] [1,6,12,14,17,22,24] [4,8,10,12,13,20,24]
private theorem cached79 : fullMask 1 box534 ||| mask77 = mask79 := by decide +kernel
private theorem eq79 : fullUnion 1 pos79 = mask79 := (congrArg (fun a => fullMask 1 box534 ||| a) eq77).trans cached79
private noncomputable def box535 : List (Fin 29) := [1,6,12,15,17,24,27]
private noncomputable def box536 : List (Fin 29) := [1,6,9,15,19,22,28]
private noncomputable def box537 : List (Fin 29) := [1,5,13,17,20,22,26]
private noncomputable def box538 : List (Fin 29) := [1,3,6,15,23,27,28]
private noncomputable def box539 : List (Fin 29) := [2,5,8,14,17,23,28]
private noncomputable def box540 : List (Fin 29) := [3,5,9,15,19,23,25]
private noncomputable def box541 : List (Fin 29) := [3,5,9,14,15,22,28]
private noncomputable def box542 : List (Fin 29) := [3,5,8,15,17,22,27]
private noncomputable def box543 : List (Fin 29) := [1,3,12,14,19,26,28]
private noncomputable def box544 : List (Fin 29) := [1,3,9,17,22,25,27]
private noncomputable def box545 : List (Fin 29) := [3,6,7,13,17,24,27]
private noncomputable def box546 : List (Fin 29) := [2,5,7,14,20,24,27]
private noncomputable def box547 : List (Fin 29) := [3,6,7,14,19,23,26]
private noncomputable def box548 : List (Fin 29) := [3,6,9,12,17,22,27]
private noncomputable def box549 : List (Fin 29) := [1,5,13,15,20,22,27]
private noncomputable def box550 : List (Fin 29) := [1,7,12,15,19,22,26]
private noncomputable def box551 : List (Fin 29) := [3,5,11,13,17,23,26]
private noncomputable def box552 : List (Fin 29) := [3,7,11,13,17,19,26]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(841,box23),(841,box534),(174,box535),(116,box536),(232,box359),(116,box537),(261,box538),(377,box24),(261,box539),(58,box540),(116,box541),(116,box542),(87,box543),(319,box544),(29,box545),(174,box546),(29,box547),(58,box548),(551,box185),(87,box549),(58,box550),(58,box551),(87,box552)] [] 1218
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box553 : List (Fin 29) := [1,8,10,15,17,23,26]
private noncomputable def box554 : List (Fin 29) := [1,8,10,13,17,23,27]
private noncomputable def box555 : List (Fin 29) := [2,3,9,14,20,22,28]
private noncomputable def box556 : List (Fin 29) := [2,7,12,13,20,22,24]
private noncomputable def box557 : List (Fin 29) := [3,4,7,16,19,20,28]
private noncomputable def box558 : List (Fin 29) := [3,4,6,13,17,25,28]
private noncomputable def box559 : List (Fin 29) := [0,6,13,16,19,24,27]
private noncomputable def box560 : List (Fin 29) := [2,5,9,12,15,24,28]
private noncomputable def box561 : List (Fin 29) := [4,9,11,12,17,18,25]
private noncomputable def box562 : List (Fin 29) := [4,5,8,14,16,22,26]
private noncomputable def box563 : List (Fin 29) := [3,5,8,14,16,24,26]
private noncomputable def box564 : List (Fin 29) := [3,8,11,13,14,21,26]
private noncomputable def box565 : List (Fin 29) := [2,6,11,15,19,23,24]
private noncomputable def box566 : List (Fin 29) := [1,5,11,14,19,23,27]
private noncomputable def box567 : List (Fin 29) := [2,6,11,14,18,20,26]
private noncomputable def box568 : List (Fin 29) := [3,4,6,15,20,23,27]
private noncomputable def box569 : List (Fin 29) := [1,6,13,15,19,20,27]
private noncomputable def box570 : List (Fin 29) := [1,6,9,12,20,24,27]
private noncomputable def box571 : List (Fin 29) := [3,6,8,12,17,23,26]
private noncomputable def box572 : List (Fin 29) := [1,8,9,13,19,24,26]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(145,box553),(4582,box554),(6931,box555),(3306,box556),(1421,box557),(5017,box558),(725,box559),(5771,box560),(2175,box561),(8062,box562),(58,box563),(5568,box564),(4002,box24),(18415,box23),(5017,box565),(9251,box566),(2117,box567),(2465,box568),(899,box569),(5220,box570),(1682,box571),(3045,box572)] [] 23142
private theorem checked81 : leaf81.checkCount tally 6 376740 mask79 pos79 neg0 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq79 checked81
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box534 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box514 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box505 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box495 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box478 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box464 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box456 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box445 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box436 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box257 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box417 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box409 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box401 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box395 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box387 (by decide) ok53 ok52
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box25 (by decide) ok51 ok2
private noncomputable def box573 : List (Fin 29) := [3,5,8,9,12,15,27]
private noncomputable def pos82 := box573 :: pos0
private noncomputable def neg82 := box573 :: seedNeg
private noncomputable def mask82 := fullMask 1 box573 ||| mask0
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box573 ||| a) eq0
private noncomputable def box574 : List (Fin 29) := [1,6,13,18,21,24,26]
private noncomputable def box575 : List (Fin 29) := [1,6,14,17,19,22,28]
private noncomputable def box576 : List (Fin 29) := [1,6,14,18,22,23,26]
private noncomputable def box577 : List (Fin 29) := [2,4,12,17,19,23,28]
private noncomputable def box578 : List (Fin 29) := [2,4,10,14,23,24,28]
private noncomputable def box579 : List (Fin 29) := [2,4,13,14,20,24,28]
private noncomputable def box580 : List (Fin 29) := [2,6,10,17,19,23,26]
private noncomputable def box581 : List (Fin 29) := [4,6,11,14,20,23,24]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(87,box574),(29,box575),(29,box576),(203,box573),(261,box23),(87,box577),(29,box578),(58,box579),(29,box580),(29,box581)] [] 203
private theorem checked83 : leaf83.checkCount tally 6 376740 mask0 pos0 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos0 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq0 checked83
private noncomputable def box582 : List (Fin 29) := [3,5,8,11,15,19,23]
private noncomputable def pos84 := box582 :: pos82
private noncomputable def neg84 := box582 :: seedNeg
private noncomputable def mask84 := fullMask 1 box582 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box582 ||| a) eq82
private noncomputable def box583 : List (Fin 29) := [2,4,9,13,22,26,28]
private noncomputable def box584 : List (Fin 29) := [2,4,12,14,23,25,27]
private noncomputable def box585 : List (Fin 29) := [2,6,9,13,22,24,27]
private noncomputable def box586 : List (Fin 29) := [1,9,13,14,20,23,27]
private noncomputable def box587 : List (Fin 29) := [1,8,12,14,20,24,27]
private noncomputable def box588 : List (Fin 29) := [1,6,12,14,20,24,28]
private noncomputable def box589 : List (Fin 29) := [1,4,13,17,20,25,28]
private noncomputable def box590 : List (Fin 29) := [2,6,11,14,17,22,28]
private noncomputable def box591 : List (Fin 29) := [2,4,9,17,22,25,27]
private noncomputable def box592 : List (Fin 29) := [1,6,11,14,22,26,27]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(232,box582),(203,box23),(29,box583),(29,box584),(58,box585),(29,box586),(29,box587),(29,box588),(87,box589),(58,box590),(29,box591),(29,box592)] [] 203
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box593 : List (Fin 29) := [0,8,11,14,17,22,27]
private noncomputable def pos86 := box593 :: pos84
private noncomputable def neg86 := box593 :: seedNeg
private noncomputable def mask86 := fullMask 1 box593 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box593 ||| a) eq84
private noncomputable def box594 : List (Fin 29) := [2,4,8,11,14,19,28]
private noncomputable def pos87 := box594 :: pos84
private noncomputable def neg87 := box594 :: neg86
private noncomputable def mask87 := fullMask 1 box594 ||| mask84
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box594 ||| a) eq84
private noncomputable def box595 : List (Fin 29) := [1,6,13,16,22,24,26]
private noncomputable def box596 : List (Fin 29) := [1,6,13,19,21,23,26]
private noncomputable def box597 : List (Fin 29) := [1,6,15,17,21,23,26]
private noncomputable def box598 : List (Fin 29) := [3,5,12,16,19,23,25]
private noncomputable def box599 : List (Fin 29) := [3,5,9,15,21,24,26]
private noncomputable def box600 : List (Fin 29) := [3,5,9,15,19,23,27]
private noncomputable def box601 : List (Fin 29) := [1,5,13,16,22,24,27]
private noncomputable def box602 : List (Fin 29) := [5,6,12,13,20,23,24]
private noncomputable def box603 : List (Fin 29) := [1,6,12,17,20,23,27]
private noncomputable def box604 : List (Fin 29) := [3,6,12,13,18,22,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(87,box595),(29,box596),(29,box597),(29,box598),(522,box594),(87,box593),(435,box23),(116,box599),(58,box600),(145,box601),(58,box602),(116,box603),(87,box604)] [(116,box24)] 406
private theorem checked88 : leaf88.checkCount tally 6 376740 mask84 pos84 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos84 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq84 checked88
private noncomputable def box605 : List (Fin 29) := [1,4,11,13,16,20,26]
private noncomputable def pos89 := box605 :: pos87
private noncomputable def neg89 := box605 :: neg86
private noncomputable def mask89 := fullMask 1 box605 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box605 ||| a) eq87
private noncomputable def box606 : List (Fin 29) := [3,5,8,13,21,23,28]
private noncomputable def box607 : List (Fin 29) := [3,7,9,14,19,23,25]
private noncomputable def box608 : List (Fin 29) := [2,6,9,13,19,23,28]
private noncomputable def box609 : List (Fin 29) := [2,6,9,15,18,22,28]
private noncomputable def box610 : List (Fin 29) := [3,6,9,12,19,23,27]
private noncomputable def box611 : List (Fin 29) := [5,7,9,14,19,22,24]
private noncomputable def box612 : List (Fin 29) := [5,8,13,14,15,23,24]
private noncomputable def box613 : List (Fin 29) := [2,6,12,15,19,24,25]
private noncomputable def box614 : List (Fin 29) := [2,5,8,15,22,23,28]
private noncomputable def box615 : List (Fin 29) := [3,5,9,14,17,24,28]
private noncomputable def box616 : List (Fin 29) := [3,6,10,13,15,24,28]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(29,box606),(464,box605),(348,box23),(87,box593),(29,box607),(29,box608),(29,box609),(261,box610),(29,box611),(29,box612),(29,box613),(261,box614),(29,box615),(58,box616)] [(29,box24)] 406
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box617 : List (Fin 29) := [1,2,6,12,17,26,28]
private noncomputable def pos91 := box617 :: pos89
private noncomputable def neg91 := box617 :: neg86
private noncomputable def mask91 := fullMask 1 box617 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box617 ||| a) eq89
private noncomputable def box618 : List (Fin 29) := [3,5,12,14,21,24,25]
private noncomputable def box619 : List (Fin 29) := [6,7,8,13,18,24,25]
private noncomputable def box620 : List (Fin 29) := [4,8,11,14,16,20,25]
private noncomputable def box621 : List (Fin 29) := [4,7,9,15,18,23,24]
private noncomputable def box622 : List (Fin 29) := [3,4,9,15,22,24,27]
private noncomputable def box623 : List (Fin 29) := [4,5,9,13,21,22,27]
private noncomputable def box624 : List (Fin 29) := [4,7,9,14,15,22,27]
private noncomputable def box625 : List (Fin 29) := [4,8,10,15,18,22,23]
private noncomputable def box626 : List (Fin 29) := [3,9,10,15,19,20,25]
private noncomputable def box627 : List (Fin 29) := [3,9,11,12,15,23,27]
private noncomputable def box628 : List (Fin 29) := [3,9,11,13,19,22,24]
private noncomputable def box629 : List (Fin 29) := [5,9,12,13,15,23,24]
private noncomputable def box630 : List (Fin 29) := [3,5,11,13,20,22,27]
private noncomputable def box631 : List (Fin 29) := [3,5,9,14,20,23,27]
private noncomputable def box632 : List (Fin 29) := [4,8,11,14,18,20,24]
private noncomputable def box633 : List (Fin 29) := [4,8,11,15,16,21,24]
private noncomputable def box634 : List (Fin 29) := [4,5,13,15,18,22,25]
private noncomputable def box635 : List (Fin 29) := [4,5,8,15,19,23,27]
private noncomputable def box636 : List (Fin 29) := [3,8,13,15,18,22,23]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(87,box618),(493,box619),(22736,box617),(174,box620),(3596,box593),(19140,box23),(1160,box621),(1914,box622),(87,box623),(1450,box624),(2987,box625),(609,box626),(29,box627),(3190,box628),(4669,box629),(4524,box630),(9628,box631),(7801,box632),(3422,box633),(2233,box634),(1508,box635),(2755,box636)] [] 22736
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box637 : List (Fin 29) := [1,3,11,12,15,23,27]
private noncomputable def pos93 := box637 :: pos91
private noncomputable def neg93 := box637 :: neg86
private noncomputable def mask93 := fullMask 1 box637 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box637 ||| a) eq91
private noncomputable def box638 : List (Fin 29) := [2,6,8,14,19,23,28]
private noncomputable def box639 : List (Fin 29) := [4,5,9,12,19,22,28]
private noncomputable def box640 : List (Fin 29) := [4,6,8,13,18,24,26]
private noncomputable def box641 : List (Fin 29) := [5,6,9,13,18,21,26]
private noncomputable def box642 : List (Fin 29) := [4,6,9,14,17,24,25]
private noncomputable def box643 : List (Fin 29) := [4,5,12,16,19,20,26]
private noncomputable def box644 : List (Fin 29) := [2,5,9,13,20,24,28]
private noncomputable def box645 : List (Fin 29) := [2,5,9,16,20,22,28]
private noncomputable def box646 : List (Fin 29) := [4,8,11,14,17,20,24]
private noncomputable def box647 : List (Fin 29) := [4,7,8,14,17,22,26]
private noncomputable def box648 : List (Fin 29) := [2,6,12,14,20,22,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(58,box638),(29,box639),(203,box637),(203,box23),(58,box640),(29,box641),(29,box642),(29,box643),(29,box644),(87,box645),(29,box646),(29,box647),(29,box648)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box649 : List (Fin 29) := [1,6,9,12,14,22,25]
private noncomputable def pos95 := box649 :: pos93
private noncomputable def neg95 := box649 :: neg86
private noncomputable def mask95 : Nat := unionDigits% 29 1 1 seedMask [0,4,11,16,18,21,28] [3,5,8,9,12,15,27] [3,5,8,11,15,19,23] [2,4,8,11,14,19,28] [1,4,11,13,16,20,26] [1,2,6,12,17,26,28] [1,3,11,12,15,23,27] [1,6,9,12,14,22,25]
private theorem cached95 : fullMask 1 box649 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box649 ||| a) eq93).trans cached95
private noncomputable def box650 : List (Fin 29) := [3,8,11,15,19,20,24]
private noncomputable def box651 : List (Fin 29) := [3,4,8,17,20,23,28]
private noncomputable def box652 : List (Fin 29) := [2,5,11,13,18,24,28]
private noncomputable def box653 : List (Fin 29) := [2,4,12,17,20,23,27]
private noncomputable def box654 : List (Fin 29) := [2,5,11,14,19,24,27]
private noncomputable def box655 : List (Fin 29) := [4,5,11,13,19,20,28]
private noncomputable def box656 : List (Fin 29) := [3,5,13,15,17,21,27]
private noncomputable def box657 : List (Fin 29) := [3,4,8,16,19,24,28]
private noncomputable def box658 : List (Fin 29) := [3,5,8,15,20,23,27]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(29,box650),(232,box649),(29,box593),(174,box23),(58,box651),(58,box652),(58,box653),(58,box654),(29,box655),(29,box656),(58,box657),(29,box658)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box659 : List (Fin 29) := [1,2,5,9,23,27,28]
private noncomputable def pos97 := box659 :: pos95
private noncomputable def neg97 := box659 :: neg86
private noncomputable def mask97 := fullMask 1 box659 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box659 ||| a) eq95
private noncomputable def box660 : List (Fin 29) := [4,8,11,13,16,22,24]
private noncomputable def box661 : List (Fin 29) := [4,8,11,13,15,20,26]
private noncomputable def box662 : List (Fin 29) := [3,9,13,15,19,20,23]
private noncomputable def box663 : List (Fin 29) := [4,10,11,14,15,19,26]
private noncomputable def box664 : List (Fin 29) := [3,6,13,15,17,20,26]
private noncomputable def box665 : List (Fin 29) := [3,6,11,14,17,21,26]
private noncomputable def box666 : List (Fin 29) := [4,6,12,14,18,21,24]
private noncomputable def box667 : List (Fin 29) := [3,7,12,15,19,20,24]
private noncomputable def box668 : List (Fin 29) := [2,8,12,15,19,22,24]
private noncomputable def box669 : List (Fin 29) := [3,6,12,13,19,22,25]
private noncomputable def box670 : List (Fin 29) := [5,8,12,13,17,19,24]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(377,box23),(58,box593),(377,box659),(58,box660),(87,box661),(29,box662),(58,box663),(116,box664),(87,box665),(116,box666),(87,box667),(87,box646),(29,box668),(87,box669),(29,box670)] [] 406
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box671 : List (Fin 29) := [3,4,6,12,19,23,24]
private noncomputable def pos99 := box671 :: pos97
private noncomputable def neg99 := box671 :: neg86
private noncomputable def mask99 := fullMask 1 box671 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box671 ||| a) eq97
private noncomputable def box672 : List (Fin 29) := [2,5,11,15,20,23,26]
private noncomputable def box673 : List (Fin 29) := [2,5,11,14,17,26,27]
private noncomputable def box674 : List (Fin 29) := [1,6,11,15,18,24,28]
private noncomputable def box675 : List (Fin 29) := [3,8,9,13,16,20,28]
private noncomputable def box676 : List (Fin 29) := [2,9,12,13,16,20,28]
private noncomputable def box677 : List (Fin 29) := [1,4,12,15,20,26,28]
private noncomputable def box678 : List (Fin 29) := [2,5,10,15,20,21,28]
private noncomputable def box679 : List (Fin 29) := [1,5,9,15,21,25,28]
private noncomputable def box680 : List (Fin 29) := [1,5,10,15,19,26,28]
private noncomputable def box681 : List (Fin 29) := [5,7,10,13,15,20,26]
private noncomputable def box682 : List (Fin 29) := [2,7,9,14,18,24,26]
private noncomputable def box683 : List (Fin 29) := [2,8,9,15,17,24,26]
private noncomputable def box684 : List (Fin 29) := [2,5,9,14,18,24,28]
private noncomputable def box685 : List (Fin 29) := [2,7,12,15,18,20,26]
private noncomputable def box686 : List (Fin 29) := [2,5,12,15,18,24,26]
private noncomputable def box687 : List (Fin 29) := [2,5,9,15,19,22,28]
private noncomputable def box688 : List (Fin 29) := [2,4,9,13,20,26,28]
private noncomputable def box689 : List (Fin 29) := [2,5,9,13,20,26,27]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(58,box672),(58,box673),(58,box674),(1363,box671),(1247,box593),(1015,box23),(58,box675),(348,box676),(29,box677),(58,box678),(348,box679),(145,box680),(203,box681),(58,box682),(116,box683),(58,box684),(145,box685),(87,box686),(174,box687),(145,box688),(116,box689)] [] 1421
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box690 : List (Fin 29) := [1,3,5,19,20,24,26]
private noncomputable def pos101 := box690 :: pos99
private noncomputable def neg101 := box690 :: neg86
private noncomputable def mask101 := fullMask 1 box690 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box690 ||| a) eq99
private noncomputable def box691 : List (Fin 29) := [2,5,9,15,18,23,28]
private noncomputable def box692 : List (Fin 29) := [1,6,10,15,18,24,28]
private noncomputable def box693 : List (Fin 29) := [4,8,9,11,14,22,28]
private noncomputable def box694 : List (Fin 29) := [2,6,11,13,17,23,27]
private noncomputable def box695 : List (Fin 29) := [4,10,13,14,16,19,23]
private noncomputable def box696 : List (Fin 29) := [4,9,12,14,15,20,24]
private noncomputable def box697 : List (Fin 29) := [4,8,11,13,15,20,25]
private noncomputable def box698 : List (Fin 29) := [4,8,12,14,15,19,25]
private noncomputable def box699 : List (Fin 29) := [6,9,12,13,15,20,23]
private noncomputable def box700 : List (Fin 29) := [3,8,12,15,17,21,23]
private noncomputable def box701 : List (Fin 29) := [2,7,9,14,16,22,28]
private noncomputable def box702 : List (Fin 29) := [3,6,10,12,15,23,28]
private noncomputable def box703 : List (Fin 29) := [3,7,9,12,15,22,28]
private noncomputable def box704 : List (Fin 29) := [4,8,9,13,15,20,27]
private noncomputable def box705 : List (Fin 29) := [4,9,11,14,15,18,26]
private noncomputable def box706 : List (Fin 29) := [4,6,8,13,15,22,28]
private noncomputable def box707 : List (Fin 29) := [4,6,10,12,15,22,27]
private noncomputable def box708 : List (Fin 29) := [4,7,9,13,15,22,26]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(261,box691),(58,box692),(2378,box690),(667,box693),(2088,box23),(754,box593),(1856,box694),(29,box695),(203,box696),(319,box697),(232,box698),(116,box699),(29,box700),(522,box701),(348,box702),(406,box703),(145,box704),(232,box705),(145,box706),(116,box707),(29,box708)] [] 2639
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box709 : List (Fin 29) := [2,4,6,12,17,24,27]
private noncomputable def pos103 := box709 :: pos101
private noncomputable def neg103 := box709 :: neg86
private noncomputable def mask103 := fullMask 1 box709 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box709 ||| a) eq101
private noncomputable def box710 : List (Fin 29) := [1,5,12,14,21,23,28]
private noncomputable def box711 : List (Fin 29) := [3,8,11,15,18,20,23]
private noncomputable def box712 : List (Fin 29) := [1,8,11,13,20,23,27]
private noncomputable def box713 : List (Fin 29) := [3,5,9,15,18,23,26]
private noncomputable def box714 : List (Fin 29) := [3,5,11,14,18,22,26]
private noncomputable def box715 : List (Fin 29) := [3,8,11,13,15,21,26]
private noncomputable def box716 : List (Fin 29) := [1,8,12,15,19,22,26]
private noncomputable def box717 : List (Fin 29) := [1,9,11,15,20,22,26]
private noncomputable def box718 : List (Fin 29) := [5,8,11,13,15,22,23]
private noncomputable def box719 : List (Fin 29) := [3,5,9,15,16,22,28]
private noncomputable def box720 : List (Fin 29) := [5,9,10,13,16,20,23]
private noncomputable def box721 : List (Fin 29) := [3,5,9,13,17,22,28]
private noncomputable def box722 : List (Fin 29) := [3,5,11,14,15,23,28]
private noncomputable def box723 : List (Fin 29) := [3,7,9,13,19,20,26]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(667,box23),(116,box710),(812,box709),(58,box711),(174,box128),(87,box712),(145,box593),(116,box713),(58,box293),(29,box714),(145,box341),(29,box715),(232,box716),(145,box717),(29,box718),(58,box719),(87,box720),(29,box721),(145,box722),(203,box723)] [] 812
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box724 : List (Fin 29) := [2,6,11,13,15,19,24]
private noncomputable def pos105 := box724 :: pos103
private noncomputable def neg105 := box724 :: neg86
private noncomputable def mask105 := fullMask 1 box724 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box724 ||| a) eq103
private noncomputable def box725 : List (Fin 29) := [4,7,10,12,14,22,26]
private noncomputable def box726 : List (Fin 29) := [3,5,9,14,16,22,28]
private noncomputable def box727 : List (Fin 29) := [3,5,9,13,16,23,28]
private noncomputable def box728 : List (Fin 29) := [4,7,9,12,15,20,27]
private noncomputable def box729 : List (Fin 29) := [3,4,9,14,19,25,27]
private noncomputable def box730 : List (Fin 29) := [4,5,9,12,20,23,26]
private noncomputable def box731 : List (Fin 29) := [1,5,8,14,21,26,28]
private noncomputable def box732 : List (Fin 29) := [1,4,7,17,23,26,28]
private noncomputable def box733 : List (Fin 29) := [1,3,8,19,23,26,28]
private noncomputable def box734 : List (Fin 29) := [3,5,8,14,20,22,27]
private noncomputable def box735 : List (Fin 29) := [1,3,9,18,21,27,28]
private noncomputable def box736 : List (Fin 29) := [1,3,12,18,20,25,28]
private noncomputable def box737 : List (Fin 29) := [1,3,10,17,22,25,28]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(29,box725),(1015,box724),(406,box593),(812,box23),(116,box726),(87,box727),(58,box728),(58,box729),(493,box730),(29,box499),(29,box731),(348,box732),(58,box733),(290,box734),(174,box735),(29,box736),(174,box737)] [] 1015
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box738 : List (Fin 29) := [5,6,9,12,14,19,23]
private noncomputable def pos107 := box738 :: pos105
private noncomputable def neg107 := box738 :: neg86
private noncomputable def mask107 := fullMask 1 box738 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box738 ||| a) eq105
private noncomputable def box739 : List (Fin 29) := [2,3,9,17,20,24,28]
private noncomputable def box740 : List (Fin 29) := [1,4,13,17,21,24,26]
private noncomputable def box741 : List (Fin 29) := [1,3,8,15,23,27,28]
private noncomputable def box742 : List (Fin 29) := [1,3,11,15,20,26,28]
private noncomputable def box743 : List (Fin 29) := [2,4,8,15,20,26,27]
private noncomputable def box744 : List (Fin 29) := [2,5,11,13,20,22,27]
private noncomputable def box745 : List (Fin 29) := [2,4,8,13,20,25,28]
private noncomputable def box746 : List (Fin 29) := [3,7,8,13,17,22,26]
private noncomputable def box747 : List (Fin 29) := [1,4,11,16,22,24,27]
private noncomputable def box748 : List (Fin 29) := [2,4,10,13,19,24,28]
private noncomputable def box749 : List (Fin 29) := [2,4,13,16,17,24,27]
private noncomputable def box750 : List (Fin 29) := [2,3,11,15,22,24,27]
private noncomputable def box751 : List (Fin 29) := [1,3,13,15,21,24,28]
private noncomputable def box752 : List (Fin 29) := [2,8,12,15,18,20,24]
private noncomputable def box753 : List (Fin 29) := [2,6,8,15,18,22,27]
private noncomputable def box754 : List (Fin 29) := [3,5,10,13,17,23,26]
private noncomputable def box755 : List (Fin 29) := [1,3,10,17,22,26,27]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(58,box739),(551,box738),(87,box740),(493,box23),(29,box741),(232,box742),(58,box743),(29,box744),(174,box745),(116,box746),(116,box593),(174,box747),(58,box748),(58,box749),(58,box750),(58,box751),(58,box752),(58,box753),(29,box754),(29,box755)] [] 609
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box756 : List (Fin 29) := [1,8,12,14,16,22,26]
private noncomputable def box757 : List (Fin 29) := [1,8,11,15,18,20,26]
private noncomputable def box758 : List (Fin 29) := [1,5,6,17,19,27,28]
private noncomputable def box759 : List (Fin 29) := [1,5,6,20,22,25,27]
private noncomputable def box760 : List (Fin 29) := [1,5,7,14,20,25,28]
private noncomputable def box761 : List (Fin 29) := [2,5,7,15,19,23,27]
private noncomputable def box762 : List (Fin 29) := [3,5,12,14,18,21,24]
private noncomputable def box763 : List (Fin 29) := [4,6,9,13,18,21,24]
private noncomputable def box764 : List (Fin 29) := [3,6,11,13,17,19,26]
private noncomputable def box765 : List (Fin 29) := [1,6,11,15,17,24,26]
private noncomputable def box766 : List (Fin 29) := [3,5,9,12,17,23,26]
private noncomputable def box767 : List (Fin 29) := [3,4,9,12,20,23,27]
private noncomputable def box768 : List (Fin 29) := [2,4,10,13,20,23,27]
private noncomputable def box769 : List (Fin 29) := [2,4,9,13,19,23,28]
private noncomputable def box770 : List (Fin 29) := [2,4,9,12,20,23,28]
private noncomputable def box771 : List (Fin 29) := [3,6,8,12,15,21,28]
private noncomputable def box772 : List (Fin 29) := [3,5,8,12,16,22,28]
private noncomputable def box773 : List (Fin 29) := [3,6,8,13,15,22,27]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(290,box756),(290,box757),(29,box758),(87,box759),(377,box760),(406,box761),(493,box762),(261,box763),(1363,box23),(522,box593),(319,box764),(696,box765),(232,box766),(145,box767),(464,box768),(493,box769),(464,box770),(261,box771),(203,box772),(174,box773)] [] 1827
private theorem checked109 : leaf109.checkCount tally 6 376740 mask107 pos107 neg86 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq107 checked109
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg86 := SignCertificate.splitExcludes box738 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg86 := SignCertificate.splitExcludes box724 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg86 := SignCertificate.splitExcludes box709 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg86 := SignCertificate.splitExcludes box690 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg86 := SignCertificate.splitExcludes box671 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg86 := SignCertificate.splitExcludes box659 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg86 := SignCertificate.splitExcludes box649 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg86 := SignCertificate.splitExcludes box637 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg86 := SignCertificate.splitExcludes box617 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg86 := SignCertificate.splitExcludes box605 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.splitExcludes box594 (by decide) ok89 ok88
private noncomputable def box774 : List (Fin 29) := [0,1,3,14,23,26,28]
private noncomputable def pos110 := box774 :: pos86
private noncomputable def neg110 := box774 :: seedNeg
private noncomputable def mask110 := fullMask 1 box774 ||| mask86
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box774 ||| a) eq86
private noncomputable def box775 : List (Fin 29) := [4,7,11,13,19,21,24]
private noncomputable def box776 : List (Fin 29) := [4,8,10,13,18,20,25]
private noncomputable def box777 : List (Fin 29) := [5,6,10,12,16,22,27]
private noncomputable def box778 : List (Fin 29) := [2,6,12,15,18,20,28]
private noncomputable def box779 : List (Fin 29) := [2,5,12,15,19,22,27]
private noncomputable def box780 : List (Fin 29) := [4,6,9,15,17,20,27]
private noncomputable def box781 : List (Fin 29) := [2,8,9,14,19,22,27]
private noncomputable def box782 : List (Fin 29) := [4,7,9,13,17,20,27]
private noncomputable def box783 : List (Fin 29) := [5,8,9,12,18,22,25]
private noncomputable def box784 : List (Fin 29) := [5,8,11,14,18,19,24]
private noncomputable def box785 : List (Fin 29) := [4,8,12,15,18,19,24]
private noncomputable def box786 : List (Fin 29) := [4,6,9,13,17,20,28]
private noncomputable def box787 : List (Fin 29) := [4,6,9,12,19,21,27]
private noncomputable def box788 : List (Fin 29) := [4,6,11,14,19,22,24]
private noncomputable def box789 : List (Fin 29) := [2,8,11,15,16,22,27]
private noncomputable def box790 : List (Fin 29) := [4,8,11,15,17,20,24]
private noncomputable def box791 : List (Fin 29) := [5,8,11,13,17,20,24]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(1015,box774),(203,box775),(58,box776),(783,box23),(174,box777),(58,box778),(203,box779),(261,box780),(87,box781),(29,box782),(174,box783),(29,box784),(116,box785),(87,box786),(232,box787),(58,box55),(145,box788),(261,box789),(87,box790),(580,box791)] [(203,box24),(87,box593),(145,box10)] 1015
private theorem checked111 : leaf111.checkCount tally 6 376740 mask86 pos86 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos86 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq86 checked111
private noncomputable def box792 : List (Fin 29) := [1,6,8,11,13,20,28]
private noncomputable def pos112 := box792 :: pos110
private noncomputable def neg112 := box792 :: seedNeg
private noncomputable def mask112 := fullMask 1 box792 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box792 ||| a) eq110
private noncomputable def box793 : List (Fin 29) := [3,4,11,15,19,23,27]
private noncomputable def box794 : List (Fin 29) := [2,5,13,15,17,24,27]
private noncomputable def box795 : List (Fin 29) := [2,4,12,16,22,24,26]
private noncomputable def box796 : List (Fin 29) := [2,5,9,17,21,24,26]
private noncomputable def box797 : List (Fin 29) := [3,8,9,14,17,22,26]
private noncomputable def box798 : List (Fin 29) := [3,5,13,14,17,24,26]
private noncomputable def box799 : List (Fin 29) := [2,4,13,15,21,23,27]
private noncomputable def box800 : List (Fin 29) := [3,5,12,14,19,22,26]
private noncomputable def box801 : List (Fin 29) := [2,5,10,15,19,23,27]
private noncomputable def box802 : List (Fin 29) := [4,8,9,14,18,23,24]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box792),(116,box793),(203,box23),(29,box794),(29,box795),(87,box796),(29,box797),(29,box798),(29,box799),(29,box800),(29,box801),(29,box802)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box803 : List (Fin 29) := [1,2,8,11,15,27,28]
private noncomputable def pos114 := box803 :: pos112
private noncomputable def neg114 := box803 :: seedNeg
private noncomputable def mask114 := fullMask 1 box803 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box803 ||| a) eq112
private noncomputable def box804 : List (Fin 29) := [3,5,14,17,19,23,24]
private noncomputable def box805 : List (Fin 29) := [5,6,9,14,20,23,24]
private noncomputable def box806 : List (Fin 29) := [4,5,12,13,20,23,25]
private noncomputable def box807 : List (Fin 29) := [4,8,12,13,17,20,24]
private noncomputable def box808 : List (Fin 29) := [3,6,13,17,20,22,23]
private noncomputable def box809 : List (Fin 29) := [3,6,12,14,19,23,24]
private noncomputable def box810 : List (Fin 29) := [3,5,13,14,20,21,26]
private noncomputable def box811 : List (Fin 29) := [4,6,9,13,17,22,26]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(87,box804),(203,box803),(203,box23),(29,box805),(29,box806),(58,box807),(87,box314),(29,box808),(29,box809),(58,box810),(29,box811)] [] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box812 : List (Fin 29) := [1,4,11,13,15,24,26]
private noncomputable def pos116 := box812 :: pos114
private noncomputable def neg116 := box812 :: seedNeg
private noncomputable def mask116 : Nat := unionDigits% 29 1 1 seedMask [0,4,11,16,18,21,28] [3,5,8,9,12,15,27] [3,5,8,11,15,19,23] [0,8,11,14,17,22,27] [0,1,3,14,23,26,28] [1,6,8,11,13,20,28] [1,2,8,11,15,27,28] [1,4,11,13,15,24,26]
private theorem cached116 : fullMask 1 box812 ||| mask114 = mask116 := by decide +kernel
private theorem eq116 : fullUnion 1 pos116 = mask116 := (congrArg (fun a => fullMask 1 box812 ||| a) eq114).trans cached116
private noncomputable def box813 : List (Fin 29) := [2,5,12,16,17,23,27]
private noncomputable def box814 : List (Fin 29) := [2,6,8,17,20,21,28]
private noncomputable def box815 : List (Fin 29) := [2,6,8,13,20,23,28]
private noncomputable def box816 : List (Fin 29) := [3,9,11,17,19,20,23]
private noncomputable def box817 : List (Fin 29) := [3,5,9,14,19,22,27]
private noncomputable def box818 : List (Fin 29) := [2,6,9,12,19,23,28]
private noncomputable def box819 : List (Fin 29) := [3,8,11,12,17,20,27]
private noncomputable def box820 : List (Fin 29) := [5,6,8,12,17,21,28]
private noncomputable def box821 : List (Fin 29) := [3,5,8,14,20,23,27]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(29,box813),(203,box812),(203,box23),(58,box814),(58,box815),(29,box816),(116,box817),(58,box818),(29,box819),(29,box820),(29,box821)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box822 : List (Fin 29) := [4,6,9,12,14,17,20]
private noncomputable def pos118 := box822 :: pos116
private noncomputable def neg118 := box822 :: seedNeg
private noncomputable def mask118 := fullMask 1 box822 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box822 ||| a) eq116
private noncomputable def box823 : List (Fin 29) := [2,5,11,13,21,23,27]
private noncomputable def box824 : List (Fin 29) := [2,5,12,15,19,23,26]
private noncomputable def box825 : List (Fin 29) := [1,3,12,19,24,25,27]
private noncomputable def box826 : List (Fin 29) := [1,3,13,15,24,25,28]
private noncomputable def box827 : List (Fin 29) := [3,7,8,13,18,24,26]
private noncomputable def box828 : List (Fin 29) := [2,6,8,13,19,23,28]
private noncomputable def box829 : List (Fin 29) := [3,5,8,13,19,24,27]
private noncomputable def box830 : List (Fin 29) := [1,8,11,14,18,23,28]
private noncomputable def box831 : List (Fin 29) := [2,5,8,14,22,24,27]
private noncomputable def box832 : List (Fin 29) := [1,3,11,19,21,25,28]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(145,box823),(29,box824),(406,box822),(406,box23),(29,box825),(116,box826),(29,box827),(29,box828),(29,box829),(58,box830),(203,box831),(203,box832)] [] 406
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box833 : List (Fin 29) := [2,4,8,14,17,20,26]
private noncomputable def pos120 := box833 :: pos118
private noncomputable def neg120 := box833 :: seedNeg
private noncomputable def mask120 := fullMask 1 box833 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box833 ||| a) eq118
private noncomputable def box834 : List (Fin 29) := [1,6,10,15,19,23,28]
private noncomputable def box835 : List (Fin 29) := [3,6,10,13,15,24,27]
private noncomputable def box836 : List (Fin 29) := [3,9,11,12,15,23,26]
private noncomputable def box837 : List (Fin 29) := [3,9,12,14,15,19,27]
private noncomputable def box838 : List (Fin 29) := [5,6,11,12,19,23,24]
private noncomputable def box839 : List (Fin 29) := [1,5,12,13,22,24,28]
private noncomputable def box840 : List (Fin 29) := [6,8,9,13,18,22,23]
private noncomputable def box841 : List (Fin 29) := [3,6,9,11,19,23,27]
private noncomputable def box842 : List (Fin 29) := [1,6,9,15,21,23,28]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(87,box834),(493,box833),(406,box23),(87,box835),(58,box836),(29,box837),(29,box838),(290,box839),(29,box840),(145,box841),(29,box842)] [] 406
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box843 : List (Fin 29) := [1,3,9,14,17,24,28]
private noncomputable def pos122 := box843 :: pos120
private noncomputable def neg122 := box843 :: seedNeg
private noncomputable def mask122 := fullMask 1 box843 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box843 ||| a) eq120
private noncomputable def box844 : List (Fin 29) := [2,6,10,13,20,23,26]
private noncomputable def box845 : List (Fin 29) := [2,6,12,13,19,22,26]
private noncomputable def box846 : List (Fin 29) := [2,5,12,13,20,22,27]
private noncomputable def box847 : List (Fin 29) := [4,6,10,15,19,22,23]
private noncomputable def box848 : List (Fin 29) := [4,5,8,12,19,23,27]
private noncomputable def box849 : List (Fin 29) := [2,6,11,15,19,20,27]
private noncomputable def box850 : List (Fin 29) := [4,8,11,12,15,20,26]
private noncomputable def box851 : List (Fin 29) := [4,5,8,15,17,22,27]
private noncomputable def box852 : List (Fin 29) := [5,6,10,13,15,21,26]
private noncomputable def box853 : List (Fin 29) := [2,6,8,15,21,23,26]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(203,box23),(203,box843),(58,box844),(29,box845),(58,box846),(29,box847),(87,box848),(29,box849),(58,box850),(29,box851),(29,box852),(29,box853)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box854 : List (Fin 29) := [2,3,6,17,20,23,24]
private noncomputable def pos124 := box854 :: pos122
private noncomputable def neg124 := box854 :: seedNeg
private noncomputable def mask124 := fullMask 1 box854 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box854 ||| a) eq122
private noncomputable def box855 : List (Fin 29) := [1,5,13,15,21,22,27]
private noncomputable def box856 : List (Fin 29) := [3,8,11,13,14,20,27]
private noncomputable def box857 : List (Fin 29) := [4,5,11,12,15,21,28]
private noncomputable def box858 : List (Fin 29) := [1,4,11,12,22,27,28]
private noncomputable def box859 : List (Fin 29) := [4,8,10,12,15,18,27]
private noncomputable def box860 : List (Fin 29) := [1,9,12,13,15,26,28]
private noncomputable def box861 : List (Fin 29) := [1,9,12,13,19,24,26]
private noncomputable def box862 : List (Fin 29) := [2,5,12,14,19,22,26]
private noncomputable def box863 : List (Fin 29) := [1,7,11,15,19,22,27]
private noncomputable def box864 : List (Fin 29) := [5,7,9,13,15,19,26]
private noncomputable def box865 : List (Fin 29) := [4,7,10,13,15,19,26]
private noncomputable def box866 : List (Fin 29) := [2,5,11,13,19,22,27]
private noncomputable def box867 : List (Fin 29) := [4,6,9,13,14,23,27]
private noncomputable def box868 : List (Fin 29) := [4,7,8,12,14,22,28]
private noncomputable def box869 : List (Fin 29) := [1,8,12,14,17,22,28]
private noncomputable def box870 : List (Fin 29) := [1,5,9,14,19,27,28]
private noncomputable def box871 : List (Fin 29) := [4,5,9,13,15,24,27]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(203,box855),(2233,box23),(2059,box854),(174,box856),(290,box857),(377,box858),(87,box859),(464,box860),(29,box861),(696,box725),(87,box862),(87,box863),(522,box864),(435,box865),(87,box866),(174,box867),(29,box868),(174,box869),(899,box870),(145,box871)] [] 2233
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box872 : List (Fin 29) := [2,6,9,14,17,22,24]
private noncomputable def pos126 := box872 :: pos124
private noncomputable def neg126 := box872 :: seedNeg
private noncomputable def mask126 := fullMask 1 box872 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box872 ||| a) eq124
private noncomputable def box873 : List (Fin 29) := [1,4,8,14,22,26,28]
private noncomputable def box874 : List (Fin 29) := [3,8,11,13,15,19,26]
private noncomputable def box875 : List (Fin 29) := [1,5,12,18,19,23,26]
private noncomputable def box876 : List (Fin 29) := [3,6,11,13,15,20,27]
private noncomputable def box877 : List (Fin 29) := [1,5,11,13,20,24,28]
private noncomputable def box878 : List (Fin 29) := [1,4,13,17,19,24,27]
private noncomputable def box879 : List (Fin 29) := [3,5,9,12,17,23,27]
private noncomputable def box880 : List (Fin 29) := [4,8,11,13,15,19,24]
private noncomputable def box881 : List (Fin 29) := [1,4,11,15,19,25,28]
private noncomputable def box882 : List (Fin 29) := [2,5,8,12,20,23,28]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(203,box23),(87,box873),(116,box872),(29,box188),(29,box874),(29,box875),(87,box876),(29,box877),(29,box878),(87,box879),(29,box880),(29,box881),(58,box882)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box883 : List (Fin 29) := [1,7,11,16,19,22,24]
private noncomputable def box884 : List (Fin 29) := [1,7,11,15,20,22,24]
private noncomputable def box885 : List (Fin 29) := [2,6,12,14,19,20,25]
private noncomputable def box886 : List (Fin 29) := [2,3,9,10,24,25,28]
private noncomputable def box887 : List (Fin 29) := [0,6,13,18,20,24,26]
private noncomputable def box888 : List (Fin 29) := [4,5,9,13,16,19,27]
private noncomputable def box889 : List (Fin 29) := [4,5,9,12,16,18,28]
private noncomputable def box890 : List (Fin 29) := [4,5,8,12,16,19,28]
private noncomputable def box891 : List (Fin 29) := [3,4,11,13,18,19,28]
private noncomputable def box892 : List (Fin 29) := [6,9,10,13,14,17,23]
private noncomputable def box893 : List (Fin 29) := [3,5,10,11,17,23,26]
private noncomputable def box894 : List (Fin 29) := [3,7,9,11,14,23,26]
private noncomputable def box895 : List (Fin 29) := [0,2,13,17,21,26,28]
private noncomputable def box896 : List (Fin 29) := [0,2,10,19,22,26,28]
private noncomputable def box897 : List (Fin 29) := [1,4,6,14,23,25,28]
private noncomputable def box898 : List (Fin 29) := [1,3,14,16,21,23,26]
private noncomputable def box899 : List (Fin 29) := [1,4,6,20,23,24,27]
private noncomputable def box900 : List (Fin 29) := [2,4,6,14,21,23,28]
private noncomputable def box901 : List (Fin 29) := [2,6,8,12,18,23,27]
private noncomputable def box902 : List (Fin 29) := [1,2,8,15,23,26,28]
private noncomputable def box903 : List (Fin 29) := [2,5,8,15,17,24,27]
private noncomputable def box904 : List (Fin 29) := [1,2,12,15,22,26,27]
private noncomputable def box905 : List (Fin 29) := [3,5,8,13,15,23,27]
private noncomputable def box906 : List (Fin 29) := [3,6,8,12,15,22,27]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(435,box883),(3451,box884),(2320,box885),(174,box886),(29,box887),(2030,box888),(1885,box889),(609,box890),(522,box891),(1015,box892),(696,box893),(1798,box894),(1856,box895),(986,box896),(4031,box23),(377,box897),(1015,box898),(1102,box899),(377,box900),(435,box901),(116,box902),(232,box903),(406,box904),(1450,box905),(1247,box906)] [] 6902
private theorem checked128 : leaf128.checkCount tally 6 376740 mask126 pos126 seedNeg := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box872 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box854 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box843 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box833 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box822 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box812 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box803 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box792 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos86 seedNeg := SignCertificate.splitExcludes box774 (by decide) ok112 ok111
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 seedNeg := SignCertificate.splitExcludes box593 (by decide) ok110 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 seedNeg := SignCertificate.splitExcludes box582 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box573 (by decide) ok84 ok83
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box24 (by decide) ok82 ok1

theorem region13 : SignCertificate.Excludes 28 6 [[1,3,6,13,17,20,28],[1,4,9,14,17,20,24],[0,3,9,11,19,25,28],[1,4,8,11,19,22,26],[3,4,8,12,15,17,23],[1,4,5,9,15,24,28],[2,5,9,12,14,20,24],[1,4,6,13,17,23,26],[0,9,11,14,17,20,25],[1,6,9,11,14,19,23],[0,5,9,14,20,24,27],[1,4,8,12,15,20,27],[1,3,6,9,13,20,28],[0,4,12,14,19,24,26],[1,5,8,12,15,22,24],[1,4,11,12,15,20,23],[2,4,6,12,15,20,26],[2,4,5,12,14,23,27],[3,5,6,12,13,15,24],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,7,10,16,18,21,25]] := ok0

end MMSConjecture.N29K7
