import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,5,6,9,18,22,25]
private noncomputable def box1 : List (Fin 29) := [1,5,6,10,13,19,27]
private noncomputable def box2 : List (Fin 29) := [3,5,7,10,13,17,21]
private noncomputable def box3 : List (Fin 29) := [3,5,6,10,14,17,19]
private noncomputable def box4 : List (Fin 29) := [1,5,8,13,17,21,23]
private noncomputable def box5 : List (Fin 29) := [0,6,12,16,20,24,27]
private noncomputable def box6 : List (Fin 29) := [0,5,8,10,20,24,28]
private noncomputable def box7 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def box8 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box9 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box10 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box11 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box12 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box13 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box14 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 29) := [0,4,11,16,20,24,28]
private noncomputable def seedNeg : List (List (Fin 29)) := [box15]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,5,13,17,21,23,26] [0,5,8,10,20,24,28] [0,6,12,16,20,24,27] [1,5,8,13,17,21,23] [3,5,6,10,14,17,19] [3,5,7,10,13,17,21] [1,5,6,10,13,19,27] [1,5,6,9,18,22,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box16 : List (Fin 29) := [0,10,11,14,17,23,26]
private noncomputable def pos0 := box16 :: seedPos
private noncomputable def neg0 := box16 :: seedNeg
private noncomputable def mask0 := fullMask 1 box16 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 29) := [2,5,6,9,18,21,25]
private noncomputable def pos1 := box17 :: seedPos
private noncomputable def neg1 := box17 :: neg0
private noncomputable def mask1 := fullMask 1 box17 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 29) := [1,7,13,16,20,22,28]
private noncomputable def box19 : List (Fin 29) := [4,8,11,15,17,22,24]
private noncomputable def box20 : List (Fin 29) := [1,8,13,16,21,23,27]
private noncomputable def box21 : List (Fin 29) := [1,8,14,15,20,24,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(406,box17),(29,box18),(174,box15),(261,box16),(29,box19),(29,box20),(29,box21)] [(87,box7),(29,box5)] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box22 : List (Fin 29) := [2,6,8,10,14,19,23]
private noncomputable def pos3 := box22 :: pos1
private noncomputable def neg3 := box22 :: neg0
private noncomputable def mask3 := fullMask 1 box22 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box22 ||| a) eq1
private noncomputable def box23 : List (Fin 29) := [3,7,9,16,18,20,27]
private noncomputable def box24 : List (Fin 29) := [1,7,12,16,20,22,28]
private noncomputable def box25 : List (Fin 29) := [3,5,10,15,18,22,27]
private noncomputable def box26 : List (Fin 29) := [4,5,9,15,18,22,27]
private noncomputable def box27 : List (Fin 29) := [4,5,11,15,18,22,26]
private noncomputable def box28 : List (Fin 29) := [1,3,14,18,22,26,28]
private noncomputable def box29 : List (Fin 29) := [1,5,14,17,22,25,27]
private noncomputable def box30 : List (Fin 29) := [1,5,15,18,20,26,27]
private noncomputable def box31 : List (Fin 29) := [1,5,12,17,22,26,27]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(29,box23),(145,box24),(841,box15),(1856,box22),(116,box25),(145,box26),(29,box27),(29,box28),(290,box16),(58,box29),(174,box30),(493,box31)] [] 1015
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box32 : List (Fin 29) := [1,3,7,12,15,22,27]
private noncomputable def pos5 := box32 :: pos3
private noncomputable def neg5 := box32 :: neg0
private noncomputable def mask5 := fullMask 1 box32 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box32 ||| a) eq3
private noncomputable def box33 : List (Fin 29) := [5,6,10,16,18,21,25]
private noncomputable def box34 : List (Fin 29) := [5,8,9,12,18,21,26]
private noncomputable def box35 : List (Fin 29) := [2,8,9,17,19,23,26]
private noncomputable def box36 : List (Fin 29) := [2,6,9,18,20,24,26]
private noncomputable def box37 : List (Fin 29) := [2,8,9,14,18,21,28]
private noncomputable def box38 : List (Fin 29) := [4,9,12,14,18,19,25]
private noncomputable def box39 : List (Fin 29) := [6,9,12,14,18,19,24]
private noncomputable def box40 : List (Fin 29) := [4,7,14,16,18,20,24]
private noncomputable def box41 : List (Fin 29) := [5,8,11,13,17,20,25]
private noncomputable def box42 : List (Fin 29) := [2,9,13,16,19,21,25]
private noncomputable def box43 : List (Fin 29) := [5,6,9,19,20,21,25]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(203,box15),(261,box33),(957,box32),(406,box16),(29,box34),(87,box35),(87,box36),(58,box37),(58,box38),(29,box39),(58,box40),(29,box41),(29,box42),(232,box43)] [] 609
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box44 : List (Fin 29) := [2,4,7,12,18,21,23]
private noncomputable def pos7 := box44 :: pos5
private noncomputable def neg7 := box44 :: neg0
private noncomputable def mask7 := fullMask 1 box44 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box44 ||| a) eq5
private noncomputable def box45 : List (Fin 29) := [3,6,9,15,16,21,28]
private noncomputable def box46 : List (Fin 29) := [1,6,14,16,20,25,27]
private noncomputable def box47 : List (Fin 29) := [1,6,13,15,17,26,28]
private noncomputable def box48 : List (Fin 29) := [1,6,9,14,20,26,28]
private noncomputable def box49 : List (Fin 29) := [5,8,9,15,16,19,27]
private noncomputable def box50 : List (Fin 29) := [1,9,15,16,19,22,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(29,box15),(377,box44),(203,box16),(29,box45),(29,box46),(29,box47),(116,box48),(29,box49),(29,box50)] [(29,box7)] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box51 : List (Fin 29) := [0,5,6,20,21,24,27]
private noncomputable def pos9 := box51 :: pos7
private noncomputable def neg9 := box51 :: neg0
private noncomputable def mask9 := fullMask 1 box51 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box51 ||| a) eq7
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(29,box51),(29,box16)] [(29,box5),(29,box7)] 0
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box52 : List (Fin 29) := [1,7,10,12,14,17,23]
private noncomputable def pos11 := box52 :: pos9
private noncomputable def neg11 := box52 :: neg0
private noncomputable def mask11 := fullMask 1 box52 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box52 ||| a) eq9
private noncomputable def box53 : List (Fin 29) := [3,5,9,14,19,25,26]
private noncomputable def box54 : List (Fin 29) := [2,5,9,16,18,26,27]
private noncomputable def box55 : List (Fin 29) := [2,5,8,15,22,25,27]
private noncomputable def box56 : List (Fin 29) := [3,6,9,16,18,22,26]
private noncomputable def box57 : List (Fin 29) := [3,6,9,15,19,22,26]
private noncomputable def box58 : List (Fin 29) := [2,6,9,16,21,22,27]
private noncomputable def box59 : List (Fin 29) := [3,5,8,13,20,25,27]
private noncomputable def box60 : List (Fin 29) := [2,6,14,17,20,21,26]
private noncomputable def box61 : List (Fin 29) := [5,6,8,14,19,22,26]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(261,box52),(203,box15),(29,box53),(29,box54),(29,box55),(58,box56),(29,box57),(58,box58),(87,box59),(29,box60),(29,box61)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box62 : List (Fin 29) := [1,5,8,12,17,19,26]
private noncomputable def pos13 := box62 :: pos11
private noncomputable def neg13 := box62 :: neg0
private noncomputable def mask13 := fullMask 1 box62 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box62 ||| a) eq11
private noncomputable def box63 : List (Fin 29) := [3,6,10,15,20,22,25]
private noncomputable def box64 : List (Fin 29) := [3,7,10,15,18,22,25]
private noncomputable def box65 : List (Fin 29) := [3,9,10,14,21,22,24]
private noncomputable def box66 : List (Fin 29) := [2,7,13,14,21,23,25]
private noncomputable def box67 : List (Fin 29) := [3,6,9,14,16,23,27]
private noncomputable def box68 : List (Fin 29) := [2,8,10,15,16,23,27]
private noncomputable def box69 : List (Fin 29) := [3,7,9,14,15,24,27]
private noncomputable def box70 : List (Fin 29) := [4,7,10,14,16,23,25]
private noncomputable def box71 : List (Fin 29) := [3,4,7,15,22,24,28]
private noncomputable def box72 : List (Fin 29) := [3,7,9,12,15,23,28]
private noncomputable def box73 : List (Fin 29) := [4,7,13,15,19,22,23]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(319,box15),(638,box62),(145,box63),(87,box64),(29,box65),(87,box16),(145,box66),(29,box67),(29,box68),(29,box69),(29,box70),(29,box71),(58,box72),(29,box73)] [] 406
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box74 : List (Fin 29) := [1,2,5,9,16,25,28]
private noncomputable def pos15 := box74 :: pos13
private noncomputable def neg15 := box74 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [2,5,6,9,18,21,25] [2,6,8,10,14,19,23] [1,3,7,12,15,22,27] [2,4,7,12,18,21,23] [0,5,6,20,21,24,27] [1,7,10,12,14,17,23] [1,5,8,12,17,19,26] [1,2,5,9,16,25,28]
private theorem cached15 : fullMask 1 box74 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box74 ||| a) eq13).trans cached15
private noncomputable def box75 : List (Fin 29) := [3,7,11,13,15,22,27]
private noncomputable def box76 : List (Fin 29) := [3,6,8,17,20,21,27]
private noncomputable def box77 : List (Fin 29) := [3,8,11,16,18,21,24]
private noncomputable def box78 : List (Fin 29) := [4,7,13,14,19,20,24]
private noncomputable def box79 : List (Fin 29) := [3,6,9,13,18,22,27]
private noncomputable def box80 : List (Fin 29) := [4,7,11,13,19,22,24]
private noncomputable def box81 : List (Fin 29) := [5,8,14,15,20,21,22]
private noncomputable def box82 : List (Fin 29) := [4,6,8,14,19,21,27]
private noncomputable def box83 : List (Fin 29) := [4,6,12,15,19,21,24]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(203,box74),(29,box75),(203,box16),(116,box76),(29,box77),(58,box78),(29,box79),(87,box80),(29,box81),(29,box82),(29,box83)] [] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box84 : List (Fin 29) := [0,1,6,12,18,27,28]
private noncomputable def pos17 := box84 :: pos15
private noncomputable def neg17 := box84 :: neg0
private noncomputable def mask17 := fullMask 1 box84 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box84 ||| a) eq15
private noncomputable def box85 : List (Fin 29) := [4,9,10,15,17,20,24]
private noncomputable def box86 : List (Fin 29) := [3,7,10,16,19,22,24]
private noncomputable def box87 : List (Fin 29) := [2,5,11,16,20,23,26]
private noncomputable def box88 : List (Fin 29) := [5,7,10,14,17,21,24]
private noncomputable def box89 : List (Fin 29) := [3,7,13,14,20,21,24]
private noncomputable def box90 : List (Fin 29) := [3,5,9,13,19,23,27]
private noncomputable def box91 : List (Fin 29) := [5,8,10,13,17,21,24]
private noncomputable def box92 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def box93 : List (Fin 29) := [4,5,9,16,20,23,25]
private noncomputable def box94 : List (Fin 29) := [4,8,9,14,19,22,24]
private noncomputable def box95 : List (Fin 29) := [3,8,12,14,17,22,24]
private noncomputable def box96 : List (Fin 29) := [4,8,9,15,19,21,24]
private noncomputable def box97 : List (Fin 29) := [4,8,12,15,16,20,24]
private noncomputable def box98 : List (Fin 29) := [3,7,13,16,17,20,25]
private noncomputable def box99 : List (Fin 29) := [2,7,11,16,20,22,25]
private noncomputable def box100 : List (Fin 29) := [3,5,8,13,20,24,27]
private noncomputable def box101 : List (Fin 29) := [3,5,8,16,20,22,27]
private noncomputable def box102 : List (Fin 29) := [2,6,9,15,20,24,26]
private noncomputable def box103 : List (Fin 29) := [3,6,13,15,19,22,24]
private noncomputable def box104 : List (Fin 29) := [5,7,9,13,17,22,25]
private noncomputable def box105 : List (Fin 29) := [3,5,12,16,19,22,25]
private noncomputable def box106 : List (Fin 29) := [2,7,13,15,19,22,25]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(11078,box84),(145,box85),(1479,box86),(5249,box16),(1160,box87),(1392,box88),(2117,box89),(522,box90),(1189,box91),(1624,box92),(2204,box93),(58,box94),(319,box95),(2813,box96),(2291,box97),(174,box98),(2726,box99),(1218,box100),(1566,box101),(2726,box102),(580,box103),(667,box104),(1160,box105),(580,box106)] [(5249,box5),(1943,box6)] 9135
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box107 : List (Fin 29) := [3,5,6,8,17,19,25]
private noncomputable def pos19 := box107 :: pos17
private noncomputable def neg19 := box107 :: neg0
private noncomputable def mask19 := fullMask 1 box107 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box107 ||| a) eq17
private noncomputable def box108 : List (Fin 29) := [2,9,11,15,21,23,24]
private noncomputable def box109 : List (Fin 29) := [1,9,12,15,20,22,27]
private noncomputable def box110 : List (Fin 29) := [1,7,12,14,20,22,28]
private noncomputable def box111 : List (Fin 29) := [2,7,11,14,18,21,27]
private noncomputable def box112 : List (Fin 29) := [2,7,10,13,19,22,27]
private noncomputable def box113 : List (Fin 29) := [2,7,9,13,18,24,27]
private noncomputable def box114 : List (Fin 29) := [2,6,13,15,16,23,27]
private noncomputable def box115 : List (Fin 29) := [1,7,13,16,21,24,26]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(174,box15),(232,box107),(145,box16),(29,box108),(116,box109),(29,box110),(29,box111),(58,box112),(29,box113),(58,box114),(58,box115)] [(29,box7),(87,box5)] 203
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box116 : List (Fin 29) := [2,6,8,13,16,18,22]
private noncomputable def pos21 := box116 :: pos19
private noncomputable def neg21 := box116 :: neg0
private noncomputable def mask21 := fullMask 1 box116 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box116 ||| a) eq19
private noncomputable def box117 : List (Fin 29) := [1,5,9,15,21,25,28]
private noncomputable def box118 : List (Fin 29) := [1,5,10,15,24,26,27]
private noncomputable def box119 : List (Fin 29) := [3,5,11,12,21,24,26]
private noncomputable def box120 : List (Fin 29) := [3,5,9,11,20,25,27]
private noncomputable def box121 : List (Fin 29) := [1,7,10,15,20,25,27]
private noncomputable def box122 : List (Fin 29) := [1,7,12,15,19,24,27]
private noncomputable def box123 : List (Fin 29) := [3,5,7,13,21,26,27]
private noncomputable def box124 : List (Fin 29) := [4,7,9,12,18,21,26]
private noncomputable def box125 : List (Fin 29) := [1,5,12,15,22,25,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(174,box15),(290,box116),(87,box16),(29,box117),(29,box118),(29,box119),(58,box120),(87,box121),(29,box122),(29,box123),(29,box124),(29,box125)] [(58,box5)] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box126 : List (Fin 29) := [1,3,6,12,19,20,28]
private noncomputable def pos23 := box126 :: pos21
private noncomputable def neg23 := box126 :: neg0
private noncomputable def mask23 := fullMask 1 box126 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box126 ||| a) eq21
private noncomputable def box127 : List (Fin 29) := [2,5,8,15,22,24,27]
private noncomputable def box128 : List (Fin 29) := [2,5,9,16,18,24,27]
private noncomputable def box129 : List (Fin 29) := [4,7,9,13,16,20,27]
private noncomputable def box130 : List (Fin 29) := [4,8,11,13,16,22,24]
private noncomputable def box131 : List (Fin 29) := [4,7,9,15,17,21,25]
private noncomputable def box132 : List (Fin 29) := [2,7,12,16,18,22,25]
private noncomputable def box133 : List (Fin 29) := [5,7,9,13,18,21,25]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(203,box126),(203,box16),(145,box127),(29,box128),(29,box129),(29,box130),(116,box131),(29,box132),(29,box133),(29,box92)] [] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box134 : List (Fin 29) := [3,6,9,12,13,17,21]
private noncomputable def pos25 := box134 :: pos23
private noncomputable def neg25 := box134 :: neg0
private noncomputable def mask25 := fullMask 1 box134 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box134 ||| a) eq23
private noncomputable def box135 : List (Fin 29) := [1,7,8,19,22,25,27]
private noncomputable def box136 : List (Fin 29) := [2,5,11,15,19,23,26]
private noncomputable def box137 : List (Fin 29) := [2,5,10,15,18,23,27]
private noncomputable def box138 : List (Fin 29) := [2,6,8,15,19,24,27]
private noncomputable def box139 : List (Fin 29) := [1,7,10,15,19,25,27]
private noncomputable def box140 : List (Fin 29) := [1,7,14,16,20,23,26]
private noncomputable def box141 : List (Fin 29) := [2,5,8,18,22,25,26]
private noncomputable def box142 : List (Fin 29) := [2,5,8,15,21,24,27]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(203,box15),(232,box134),(87,box135),(29,box136),(58,box137),(58,box16),(29,box138),(58,box139),(58,box140),(58,box141),(29,box142)] [(58,box5)] 203
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box143 : List (Fin 29) := [2,5,6,12,15,19,27]
private noncomputable def pos27 := box143 :: pos25
private noncomputable def neg27 := box143 :: neg0
private noncomputable def mask27 := fullMask 1 box143 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box143 ||| a) eq25
private noncomputable def box144 : List (Fin 29) := [1,6,9,18,22,24,27]
private noncomputable def box145 : List (Fin 29) := [6,7,9,13,18,22,24]
private noncomputable def box146 : List (Fin 29) := [1,8,14,18,21,22,25]
private noncomputable def box147 : List (Fin 29) := [1,9,12,17,20,23,25]
private noncomputable def box148 : List (Fin 29) := [3,7,9,13,19,23,25]
private noncomputable def box149 : List (Fin 29) := [1,7,10,18,21,24,26]
private noncomputable def box150 : List (Fin 29) := [1,8,10,18,21,23,26]
private noncomputable def box151 : List (Fin 29) := [1,8,9,17,22,25,26]
private noncomputable def box152 : List (Fin 29) := [1,8,9,20,22,24,26]
private noncomputable def box153 : List (Fin 29) := [1,8,9,15,21,22,28]
private noncomputable def box154 : List (Fin 29) := [3,8,10,13,18,21,25]
private noncomputable def box155 : List (Fin 29) := [3,8,9,17,18,23,24]
private noncomputable def box156 : List (Fin 29) := [1,8,9,16,21,24,27]
private noncomputable def box157 : List (Fin 29) := [4,8,9,15,17,22,24]
private noncomputable def box158 : List (Fin 29) := [3,8,9,15,18,21,25]
private noncomputable def box159 : List (Fin 29) := [3,7,9,17,20,22,24]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(145,box144),(1566,box15),(2320,box143),(1044,box16),(174,box145),(580,box146),(116,box147),(348,box148),(232,box149),(58,box150),(203,box151),(87,box152),(58,box153),(290,box154),(58,box155),(145,box156),(58,box157),(87,box158),(145,box159)] [(986,box5)] 1624
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box160 : List (Fin 29) := [0,1,5,16,22,26,28]
private noncomputable def pos29 := box160 :: pos27
private noncomputable def neg29 := box160 :: neg0
private noncomputable def mask29 := fullMask 1 box160 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box160 ||| a) eq27
private noncomputable def box161 : List (Fin 29) := [4,8,11,13,17,20,24]
private noncomputable def box162 : List (Fin 29) := [4,8,12,14,17,20,23]
private noncomputable def box163 : List (Fin 29) := [3,7,10,15,19,21,24]
private noncomputable def box164 : List (Fin 29) := [5,7,10,12,18,20,25]
private noncomputable def box165 : List (Fin 29) := [3,7,11,12,17,20,27]
private noncomputable def box166 : List (Fin 29) := [5,7,10,12,15,20,27]
private noncomputable def box167 : List (Fin 29) := [3,6,9,13,18,21,27]
private noncomputable def box168 : List (Fin 29) := [2,7,9,13,18,23,27]
private noncomputable def box169 : List (Fin 29) := [2,6,9,13,19,23,27]
private noncomputable def box170 : List (Fin 29) := [2,7,9,15,19,21,27]
private noncomputable def box171 : List (Fin 29) := [2,8,12,16,17,21,25]
private noncomputable def box172 : List (Fin 29) := [4,6,11,14,17,20,25]
private noncomputable def box173 : List (Fin 29) := [4,6,11,15,18,20,24]
private noncomputable def box174 : List (Fin 29) := [2,6,12,15,18,23,25]
private noncomputable def box175 : List (Fin 29) := [4,7,11,12,17,21,25]
private noncomputable def box176 : List (Fin 29) := [4,7,12,15,16,20,24]
private noncomputable def box177 : List (Fin 29) := [4,8,10,14,15,21,25]
private noncomputable def box178 : List (Fin 29) := [4,7,9,15,17,20,25]
private noncomputable def box179 : List (Fin 29) := [2,5,8,15,20,24,27]
private noncomputable def box180 : List (Fin 29) := [3,8,12,14,18,20,24]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(1421,box160),(406,box161),(29,box162),(522,box163),(435,box16),(145,box164),(29,box165),(58,box166),(319,box167),(87,box168),(841,box169),(58,box170),(145,box171),(145,box172),(58,box173),(261,box174),(348,box175),(58,box176),(261,box177),(116,box178),(29,box179),(551,box180)] [(203,box5),(232,box7)] 1421
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box181 : List (Fin 29) := [1,4,10,14,19,20,22]
private noncomputable def pos31 := box181 :: pos29
private noncomputable def neg31 := box181 :: neg0
private noncomputable def mask31 : Nat := unionDigits% 29 1 1 mask15 [0,1,6,12,18,27,28] [3,5,6,8,17,19,25] [2,6,8,13,16,18,22] [1,3,6,12,19,20,28] [3,6,9,12,13,17,21] [2,5,6,12,15,19,27] [0,1,5,16,22,26,28] [1,4,10,14,19,20,22]
private theorem cached31 : fullMask 1 box181 ||| mask29 = mask31 := by decide +kernel
private theorem eq31 : fullUnion 1 pos31 = mask31 := (congrArg (fun a => fullMask 1 box181 ||| a) eq29).trans cached31
private noncomputable def box182 : List (Fin 29) := [2,5,10,16,21,24,25]
private noncomputable def box183 : List (Fin 29) := [3,6,9,13,16,25,26]
private noncomputable def box184 : List (Fin 29) := [3,5,8,13,17,25,27]
private noncomputable def box185 : List (Fin 29) := [3,7,8,13,17,25,26]
private noncomputable def box186 : List (Fin 29) := [2,7,8,13,18,25,27]
private noncomputable def box187 : List (Fin 29) := [2,6,9,15,17,23,27]
private noncomputable def box188 : List (Fin 29) := [2,6,8,15,18,24,27]
private noncomputable def box189 : List (Fin 29) := [5,7,9,11,18,23,25]
private noncomputable def box190 : List (Fin 29) := [3,5,7,12,21,26,27]
private noncomputable def box191 : List (Fin 29) := [4,6,7,12,21,25,26]
private noncomputable def box192 : List (Fin 29) := [3,6,7,12,22,24,27]
private noncomputable def box193 : List (Fin 29) := [2,6,8,13,18,23,28]
private noncomputable def box194 : List (Fin 29) := [2,6,9,12,16,25,28]
private noncomputable def box195 : List (Fin 29) := [3,7,9,13,18,21,26]
private noncomputable def box196 : List (Fin 29) := [3,6,7,12,18,24,28]
private noncomputable def box197 : List (Fin 29) := [3,7,8,12,15,23,28]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(29,box182),(2436,box15),(4147,box181),(406,box183),(870,box184),(609,box185),(1624,box16),(696,box186),(957,box187),(1247,box188),(522,box189),(58,box190),(58,box191),(232,box192),(174,box193),(870,box194),(1305,box195),(116,box196),(464,box197)] [] 4060
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box198 : List (Fin 29) := [0,9,11,13,16,20,23]
private noncomputable def pos33 := box198 :: pos31
private noncomputable def neg33 := box198 :: neg0
private noncomputable def mask33 := fullMask 1 box198 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box198 ||| a) eq31
private noncomputable def box199 : List (Fin 29) := [1,6,10,16,18,26,27]
private noncomputable def box200 : List (Fin 29) := [1,6,10,18,22,24,26]
private noncomputable def box201 : List (Fin 29) := [3,6,7,14,18,24,27]
private noncomputable def box202 : List (Fin 29) := [2,5,7,15,17,26,28]
private noncomputable def box203 : List (Fin 29) := [2,4,8,15,21,25,27]
private noncomputable def box204 : List (Fin 29) := [1,4,8,14,22,26,28]
private noncomputable def box205 : List (Fin 29) := [1,4,8,17,21,25,28]
private noncomputable def box206 : List (Fin 29) := [2,5,8,12,18,25,28]
private noncomputable def box207 : List (Fin 29) := [3,5,6,18,22,24,27]
private noncomputable def box208 : List (Fin 29) := [2,5,6,15,21,25,28]
private noncomputable def box209 : List (Fin 29) := [3,6,7,16,19,22,27]
private noncomputable def box210 : List (Fin 29) := [2,6,8,12,19,26,27]
private noncomputable def box211 : List (Fin 29) := [3,5,7,17,19,25,26]
private noncomputable def box212 : List (Fin 29) := [2,4,6,18,21,25,28]
private noncomputable def box213 : List (Fin 29) := [4,6,7,12,18,24,27]
private noncomputable def box214 : List (Fin 29) := [2,4,7,15,21,24,28]
private noncomputable def box215 : List (Fin 29) := [1,4,7,18,21,27,28]
private noncomputable def box216 : List (Fin 29) := [1,5,12,17,21,25,26]
private noncomputable def box217 : List (Fin 29) := [1,5,12,15,19,25,27]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(29,box199),(232,box200),(9483,box198),(1073,box201),(522,box202),(464,box203),(1102,box204),(1218,box205),(29,box206),(1885,box207),(609,box208),(1653,box209),(2059,box210),(261,box211),(725,box212),(696,box213),(464,box214),(203,box215),(667,box216),(899,box217)] [(4089,box5)] 4872
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box218 : List (Fin 29) := [3,5,7,9,13,21,27]
private noncomputable def pos35 := box218 :: pos33
private noncomputable def neg35 := box218 :: neg0
private noncomputable def mask35 := fullMask 1 box218 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box218 ||| a) eq33
private noncomputable def box219 : List (Fin 29) := [1,6,10,15,19,22,28]
private noncomputable def box220 : List (Fin 29) := [1,8,12,16,20,23,25]
private noncomputable def box221 : List (Fin 29) := [2,4,16,17,19,22,26]
private noncomputable def box222 : List (Fin 29) := [1,6,8,16,18,25,28]
private noncomputable def box223 : List (Fin 29) := [2,6,10,14,19,22,26]
private noncomputable def box224 : List (Fin 29) := [2,6,12,15,18,22,25]
private noncomputable def box225 : List (Fin 29) := [1,4,10,18,19,24,28]
private noncomputable def box226 : List (Fin 29) := [1,6,13,17,20,23,26]
private noncomputable def box227 : List (Fin 29) := [4,8,10,15,17,19,24]
private noncomputable def box228 : List (Fin 29) := [4,6,8,15,19,20,26]
private noncomputable def box229 : List (Fin 29) := [2,4,8,14,19,24,28]
private noncomputable def box230 : List (Fin 29) := [2,8,14,15,18,19,26]
private noncomputable def box231 : List (Fin 29) := [1,8,11,17,19,22,26]
private noncomputable def box232 : List (Fin 29) := [1,8,14,15,19,24,25]
private noncomputable def box233 : List (Fin 29) := [1,8,13,15,19,22,26]
private noncomputable def box234 : List (Fin 29) := [2,8,10,17,19,22,24]
private noncomputable def box235 : List (Fin 29) := [1,6,14,16,19,22,27]
private noncomputable def box236 : List (Fin 29) := [1,6,11,16,19,23,27]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(87,box219),(609,box16),(1218,box218),(725,box15),(348,box220),(29,box221),(116,box222),(29,box223),(725,box224),(203,box225),(203,box226),(116,box227),(58,box228),(87,box229),(174,box230),(87,box231),(29,box232),(29,box233),(174,box234),(58,box235),(58,box236)] [(116,box5)] 1218
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box237 : List (Fin 29) := [1,4,8,16,19,22,25]
private noncomputable def pos37 := box237 :: pos35
private noncomputable def neg37 := box237 :: neg0
private noncomputable def mask37 := fullMask 1 box237 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box237 ||| a) eq35
private noncomputable def box238 : List (Fin 29) := [3,6,7,12,20,24,27]
private noncomputable def box239 : List (Fin 29) := [2,5,9,15,18,21,28]
private noncomputable def box240 : List (Fin 29) := [2,5,9,13,18,24,27]
private noncomputable def box241 : List (Fin 29) := [3,6,9,13,15,21,28]
private noncomputable def box242 : List (Fin 29) := [5,7,10,12,18,20,24]
private noncomputable def box243 : List (Fin 29) := [3,5,7,14,20,23,27]
private noncomputable def box244 : List (Fin 29) := [2,7,9,12,18,21,28]
private noncomputable def box245 : List (Fin 29) := [2,5,12,13,17,21,28]
private noncomputable def box246 : List (Fin 29) := [3,7,11,13,15,21,26]
private noncomputable def box247 : List (Fin 29) := [2,6,12,14,18,20,27]
private noncomputable def box248 : List (Fin 29) := [2,6,7,15,20,24,27]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(29,box15),(174,box16),(58,box238),(203,box237),(29,box239),(58,box240),(87,box241),(29,box242),(29,box243),(29,box244),(29,box245),(29,box246),(29,box247),(29,box248)] [] 203
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box249 : List (Fin 29) := [1,3,8,14,18,25,27]
private noncomputable def pos39 := box249 :: pos37
private noncomputable def neg39 := box249 :: neg0
private noncomputable def mask39 := fullMask 1 box249 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box249 ||| a) eq37
private noncomputable def box250 : List (Fin 29) := [2,6,7,13,19,23,28]
private noncomputable def box251 : List (Fin 29) := [2,6,11,13,15,21,28]
private noncomputable def box252 : List (Fin 29) := [2,5,9,12,19,22,28]
private noncomputable def box253 : List (Fin 29) := [2,5,7,13,20,23,28]
private noncomputable def box254 : List (Fin 29) := [5,7,12,13,17,20,22]
private noncomputable def box255 : List (Fin 29) := [4,7,9,15,17,21,23]
private noncomputable def box256 : List (Fin 29) := [2,5,12,15,19,21,26]
private noncomputable def box257 : List (Fin 29) := [5,7,9,15,20,21,22]
private noncomputable def box258 : List (Fin 29) := [5,7,9,12,16,21,24]
private noncomputable def box259 : List (Fin 29) := [5,6,10,12,17,21,24]
private noncomputable def box260 : List (Fin 29) := [6,7,9,13,18,20,23]
private noncomputable def box261 : List (Fin 29) := [2,6,10,13,19,22,26]
private noncomputable def box262 : List (Fin 29) := [4,6,12,15,16,21,23]
private noncomputable def box263 : List (Fin 29) := [4,6,12,13,18,21,23]
private noncomputable def box264 : List (Fin 29) := [5,6,9,14,17,20,24]
private noncomputable def box265 : List (Fin 29) := [2,6,9,14,16,21,28]
private noncomputable def box266 : List (Fin 29) := [5,6,11,13,17,21,23]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(812,box249),(493,box15),(319,box16),(58,box250),(29,box251),(174,box252),(29,box253),(145,box254),(232,box255),(58,box256),(58,box257),(232,box258),(58,box259),(58,box260),(435,box261),(58,box262),(29,box263),(29,box264),(29,box265),(29,box266)] [] 812
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box267 : List (Fin 29) := [1,2,7,17,22,25,28]
private noncomputable def pos41 := box267 :: pos39
private noncomputable def neg41 := box267 :: neg0
private noncomputable def mask41 := fullMask 1 box267 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box267 ||| a) eq39
private noncomputable def box268 : List (Fin 29) := [3,6,8,13,16,21,27]
private noncomputable def box269 : List (Fin 29) := [4,7,8,13,16,19,26]
private noncomputable def box270 : List (Fin 29) := [3,5,8,13,19,21,27]
private noncomputable def box271 : List (Fin 29) := [3,5,9,13,16,22,26]
private noncomputable def box272 : List (Fin 29) := [5,6,9,12,16,19,25]
private noncomputable def box273 : List (Fin 29) := [4,6,9,12,15,19,27]
private noncomputable def box274 : List (Fin 29) := [4,6,9,13,15,20,25]
private noncomputable def box275 : List (Fin 29) := [4,8,9,13,15,18,25]
private noncomputable def box276 : List (Fin 29) := [4,7,9,12,16,20,24]
private noncomputable def box277 : List (Fin 29) := [4,6,8,15,18,20,24]
private noncomputable def box278 : List (Fin 29) := [3,6,10,13,19,20,24]
private noncomputable def box279 : List (Fin 29) := [4,8,10,12,15,20,23]
private noncomputable def box280 : List (Fin 29) := [1,6,10,15,19,23,27]
private noncomputable def box281 : List (Fin 29) := [1,8,10,14,19,21,27]
private noncomputable def box282 : List (Fin 29) := [1,7,12,14,18,21,27]
private noncomputable def box283 : List (Fin 29) := [1,5,9,14,19,23,28]
private noncomputable def box284 : List (Fin 29) := [3,6,9,13,18,22,24]
private noncomputable def box285 : List (Fin 29) := [2,6,9,15,16,21,27]
private noncomputable def box286 : List (Fin 29) := [2,8,12,14,18,19,24]
private noncomputable def box287 : List (Fin 29) := [2,5,10,13,19,21,27]
private noncomputable def box288 : List (Fin 29) := [2,5,12,15,18,21,25]
private noncomputable def box289 : List (Fin 29) := [3,6,9,12,15,22,26]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(2842,box267),(1508,box15),(3161,box16),(464,box268),(29,box269),(2233,box270),(783,box271),(348,box272),(58,box273),(522,box274),(58,box275),(1218,box276),(928,box277),(145,box278),(348,box279),(841,box280),(87,box281),(580,box282),(319,box283),(348,box284),(319,box285),(522,box286),(87,box287),(899,box288),(696,box289)] [] 4669
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box290 : List (Fin 29) := [1,7,11,12,16,24,26]
private noncomputable def box291 : List (Fin 29) := [1,7,10,15,19,21,25]
private noncomputable def box292 : List (Fin 29) := [1,7,10,14,16,21,27]
private noncomputable def box293 : List (Fin 29) := [1,7,10,13,18,24,25]
private noncomputable def box294 : List (Fin 29) := [1,7,11,15,19,20,25]
private noncomputable def box295 : List (Fin 29) := [2,4,5,14,20,25,28]
private noncomputable def box296 : List (Fin 29) := [0,7,13,14,19,24,28]
private noncomputable def box297 : List (Fin 29) := [0,7,14,16,21,25,27]
private noncomputable def box298 : List (Fin 29) := [0,1,18,23,26,27,28]
private noncomputable def box299 : List (Fin 29) := [5,6,10,12,14,19,23]
private noncomputable def box300 : List (Fin 29) := [4,6,11,13,15,19,22]
private noncomputable def box301 : List (Fin 29) := [4,6,11,12,15,20,22]
private noncomputable def box302 : List (Fin 29) := [5,6,9,13,15,18,23]
private noncomputable def box303 : List (Fin 29) := [4,6,10,13,15,18,23]
private noncomputable def box304 : List (Fin 29) := [3,4,8,16,20,23,24]
private noncomputable def box305 : List (Fin 29) := [2,3,11,19,22,23,24]
private noncomputable def box306 : List (Fin 29) := [0,3,12,18,21,26,28]
private noncomputable def box307 : List (Fin 29) := [0,3,11,17,22,26,28]
private noncomputable def box308 : List (Fin 29) := [0,3,9,18,23,26,28]
private noncomputable def box309 : List (Fin 29) := [0,3,10,18,22,26,28]
private noncomputable def box310 : List (Fin 29) := [2,5,8,13,19,21,27]
private noncomputable def box311 : List (Fin 29) := [2,5,9,12,20,21,26]
private noncomputable def box312 : List (Fin 29) := [2,5,9,10,17,24,27]
private noncomputable def box313 : List (Fin 29) := [2,8,9,13,17,19,25]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(24621,box290),(27927,box291),(43152,box292),(36975,box293),(9396,box294),(17951,box295),(14761,box296),(17951,box297),(21141,box298),(4292,box299),(2668,box300),(77111,box301),(58116,box302),(14819,box303),(50663,box304),(3190,box305),(18125,box306),(77198,box307),(10991,box308),(3045,box309),(47966,box310),(8091,box311),(33002,box312),(53012,box313)] [] 163212
private theorem checked43 : leaf43.checkCount tally 6 376740 mask41 pos41 neg0 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq41 checked43
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg0 := SignCertificate.splitExcludes box267 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg0 := SignCertificate.splitExcludes box249 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg0 := SignCertificate.splitExcludes box237 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg0 := SignCertificate.splitExcludes box218 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg0 := SignCertificate.splitExcludes box198 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg0 := SignCertificate.splitExcludes box181 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg0 := SignCertificate.splitExcludes box160 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg0 := SignCertificate.splitExcludes box143 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg0 := SignCertificate.splitExcludes box134 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg0 := SignCertificate.splitExcludes box126 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg0 := SignCertificate.splitExcludes box116 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg0 := SignCertificate.splitExcludes box107 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg0 := SignCertificate.splitExcludes box84 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box74 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box62 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box52 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box51 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box44 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box32 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box22 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box17 (by decide) ok3 ok2
private noncomputable def box314 : List (Fin 29) := [0,4,7,12,20,26,28]
private noncomputable def pos44 := box314 :: pos0
private noncomputable def neg44 := box314 :: seedNeg
private noncomputable def mask44 := fullMask 1 box314 ||| mask0
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box314 ||| a) eq0
private noncomputable def box315 : List (Fin 29) := [1,3,8,14,15,21,26]
private noncomputable def pos45 := box315 :: pos0
private noncomputable def neg45 := box315 :: neg44
private noncomputable def mask45 := fullMask 1 box315 ||| mask0
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box315 ||| a) eq0
private noncomputable def box316 : List (Fin 29) := [6,7,10,13,18,23,24]
private noncomputable def box317 : List (Fin 29) := [5,6,10,13,18,22,25]
private noncomputable def box318 : List (Fin 29) := [2,9,11,12,19,22,27]
private noncomputable def box319 : List (Fin 29) := [2,8,10,13,17,23,27]
private noncomputable def box320 : List (Fin 29) := [7,9,12,13,18,22,23]
private noncomputable def box321 : List (Fin 29) := [2,7,9,13,19,23,27]
private noncomputable def box322 : List (Fin 29) := [2,7,11,17,19,23,25]
private noncomputable def box323 : List (Fin 29) := [7,10,12,17,18,19,23]
private noncomputable def box324 : List (Fin 29) := [8,10,12,16,18,19,23]
private noncomputable def box325 : List (Fin 29) := [2,6,12,13,18,23,27]
private noncomputable def box326 : List (Fin 29) := [6,8,10,12,19,23,24]
private noncomputable def box327 : List (Fin 29) := [5,9,12,16,17,19,24]
private noncomputable def box328 : List (Fin 29) := [2,8,10,18,19,23,25]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(551,box314),(1827,box315),(116,box316),(870,box317),(870,box15),(87,box318),(29,box319),(58,box320),(203,box321),(464,box322),(29,box323),(116,box324),(145,box325),(174,box326),(261,box327),(87,box328)] [] 1421
private theorem checked46 : leaf46.checkCount tally 6 376740 mask0 pos0 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos0 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq0 checked46
private noncomputable def box329 : List (Fin 29) := [2,6,7,8,13,17,25]
private noncomputable def pos47 := box329 :: pos45
private noncomputable def neg47 := box329 :: neg44
private noncomputable def mask47 := fullMask 1 box329 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box329 ||| a) eq45
private noncomputable def box330 : List (Fin 29) := [1,10,13,17,20,22,27]
private noncomputable def box331 : List (Fin 29) := [3,5,9,14,19,22,27]
private noncomputable def box332 : List (Fin 29) := [3,5,12,15,18,22,26]
private noncomputable def box333 : List (Fin 29) := [1,9,14,15,20,23,27]
private noncomputable def box334 : List (Fin 29) := [4,9,12,14,19,21,23]
private noncomputable def box335 : List (Fin 29) := [1,10,12,17,19,23,27]
private noncomputable def box336 : List (Fin 29) := [1,9,14,19,20,23,26]
private noncomputable def box337 : List (Fin 29) := [3,5,10,15,20,22,26]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(232,box329),(29,box330),(203,box15),(29,box331),(87,box332),(58,box333),(29,box334),(87,box335),(29,box336),(58,box337)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box338 : List (Fin 29) := [1,8,10,13,15,18,24]
private noncomputable def pos49 := box338 :: pos47
private noncomputable def neg49 := box338 :: neg44
private noncomputable def mask49 := fullMask 1 box338 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box338 ||| a) eq47
private noncomputable def box339 : List (Fin 29) := [5,6,9,15,19,21,25]
private noncomputable def box340 : List (Fin 29) := [3,5,10,14,19,23,26]
private noncomputable def box341 : List (Fin 29) := [3,5,15,16,19,22,25]
private noncomputable def box342 : List (Fin 29) := [2,5,9,16,21,23,27]
private noncomputable def box343 : List (Fin 29) := [3,10,11,17,21,22,23]
private noncomputable def box344 : List (Fin 29) := [3,9,12,19,20,21,23]
private noncomputable def box345 : List (Fin 29) := [2,6,14,15,21,23,25]
private noncomputable def box346 : List (Fin 29) := [3,6,9,17,21,22,25]
private noncomputable def box347 : List (Fin 29) := [3,6,11,14,18,23,25]
private noncomputable def box348 : List (Fin 29) := [2,5,14,17,20,21,27]
private noncomputable def box349 : List (Fin 29) := [2,6,11,14,17,23,27]
private noncomputable def box350 : List (Fin 29) := [2,5,12,16,19,22,27]
private noncomputable def box351 : List (Fin 29) := [2,6,10,14,19,22,27]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(5452,box314),(812,box339),(232,box340),(1537,box341),(6264,box338),(1682,box342),(754,box343),(58,box344),(493,box345),(1479,box346),(551,box347),(232,box15),(1073,box331),(174,box348),(1914,box349),(174,box350),(667,box351)] [] 5684
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box352 : List (Fin 29) := [3,6,8,11,13,15,21]
private noncomputable def pos51 := box352 :: pos49
private noncomputable def neg51 := box352 :: neg44
private noncomputable def mask51 := fullMask 1 box352 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box352 ||| a) eq49
private noncomputable def box353 : List (Fin 29) := [2,5,13,17,22,24,25]
private noncomputable def box354 : List (Fin 29) := [1,9,14,16,18,24,27]
private noncomputable def box355 : List (Fin 29) := [1,9,15,18,19,24,26]
private noncomputable def box356 : List (Fin 29) := [2,9,13,15,18,22,25]
private noncomputable def box357 : List (Fin 29) := [2,9,15,16,19,22,24]
private noncomputable def box358 : List (Fin 29) := [1,10,17,19,22,23,25]
private noncomputable def box359 : List (Fin 29) := [2,5,9,15,18,25,27]
private noncomputable def box360 : List (Fin 29) := [2,5,10,14,19,24,27]
private noncomputable def box361 : List (Fin 29) := [1,9,10,16,22,24,27]
private noncomputable def box362 : List (Fin 29) := [2,5,10,17,21,23,26]
private noncomputable def box363 : List (Fin 29) := [1,7,16,18,19,23,27]
private noncomputable def box364 : List (Fin 29) := [1,10,14,18,23,24,25]
private noncomputable def box365 : List (Fin 29) := [1,9,13,16,19,23,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(290,box314),(464,box352),(29,box353),(29,box354),(29,box355),(29,box356),(29,box357),(116,box15),(145,box358),(145,box359),(87,box360),(29,box361),(87,box362),(58,box363),(58,box364),(58,box365)] [] 406
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box366 : List (Fin 29) := [0,1,5,12,19,26,28]
private noncomputable def pos53 := box366 :: pos51
private noncomputable def neg53 := box366 :: neg44
private noncomputable def mask53 := fullMask 1 box366 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box366 ||| a) eq51
private noncomputable def box367 : List (Fin 29) := [3,7,9,17,18,22,25]
private noncomputable def box368 : List (Fin 29) := [5,8,9,14,16,22,25]
private noncomputable def box369 : List (Fin 29) := [4,9,10,16,18,20,24]
private noncomputable def box370 : List (Fin 29) := [4,7,11,14,18,21,24]
private noncomputable def box371 : List (Fin 29) := [4,8,11,14,17,21,24]
private noncomputable def box372 : List (Fin 29) := [3,8,13,15,17,20,25]
private noncomputable def box373 : List (Fin 29) := [3,9,11,13,15,21,27]
private noncomputable def box374 : List (Fin 29) := [2,6,9,13,20,23,27]
private noncomputable def box375 : List (Fin 29) := [2,9,10,16,21,22,25]
private noncomputable def box376 : List (Fin 29) := [6,8,13,15,16,22,23]
private noncomputable def box377 : List (Fin 29) := [2,7,10,14,18,22,27]
private noncomputable def box378 : List (Fin 29) := [2,8,11,15,16,22,27]
private noncomputable def box379 : List (Fin 29) := [7,8,10,15,16,21,24]
private noncomputable def box380 : List (Fin 29) := [3,7,10,16,20,22,24]
private noncomputable def box381 : List (Fin 29) := [4,7,11,14,16,21,25]
private noncomputable def box382 : List (Fin 29) := [3,7,10,16,17,22,25]
private noncomputable def box383 : List (Fin 29) := [4,8,11,15,18,22,23]
private noncomputable def box384 : List (Fin 29) := [4,7,10,14,16,22,25]
private noncomputable def box385 : List (Fin 29) := [3,6,10,15,18,23,25]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(696,box366),(87,box367),(29,box368),(87,box369),(116,box370),(319,box371),(116,box372),(29,box373),(319,box374),(29,box375),(58,box376),(87,box377),(87,box378),(87,box379),(87,box380),(29,box381),(87,box382),(29,box383),(29,box384),(203,box385)] [(87,box6)] 609
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box386 : List (Fin 29) := [1,5,11,14,16,19,25]
private noncomputable def pos55 := box386 :: pos53
private noncomputable def neg55 := box386 :: neg44
private noncomputable def mask55 := fullMask 1 box386 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box386 ||| a) eq53
private noncomputable def box387 : List (Fin 29) := [3,8,10,15,18,23,24]
private noncomputable def box388 : List (Fin 29) := [2,8,13,15,22,23,24]
private noncomputable def box389 : List (Fin 29) := [2,9,10,15,20,21,26]
private noncomputable def box390 : List (Fin 29) := [2,6,10,13,20,22,27]
private noncomputable def box391 : List (Fin 29) := [2,7,9,13,21,22,27]
private noncomputable def box392 : List (Fin 29) := [2,8,9,15,19,21,27]
private noncomputable def box393 : List (Fin 29) := [2,7,10,14,17,22,27]
private noncomputable def box394 : List (Fin 29) := [2,6,9,17,18,22,27]
private noncomputable def box395 : List (Fin 29) := [3,9,13,15,19,22,23]
private noncomputable def box396 : List (Fin 29) := [3,6,9,13,17,22,27]
private noncomputable def box397 : List (Fin 29) := [3,8,12,15,18,21,24]
private noncomputable def box398 : List (Fin 29) := [2,8,13,17,20,22,24]
private noncomputable def box399 : List (Fin 29) := [2,9,12,15,21,23,24]
private noncomputable def box400 : List (Fin 29) := [6,8,10,13,17,21,24]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(1740,box314),(1827,box386),(1044,box387),(58,box388),(87,box389),(377,box390),(29,box391),(174,box392),(58,box393),(725,box394),(261,box395),(464,box396),(58,box397),(232,box398),(87,box399),(87,box15),(261,box400)] [] 1827
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box401 : List (Fin 29) := [3,5,9,11,15,17,22]
private noncomputable def pos57 := box401 :: pos55
private noncomputable def neg57 := box401 :: neg44
private noncomputable def mask57 : Nat := unionDigits% 29 1 1 seedMask [0,10,11,14,17,23,26] [1,3,8,14,15,21,26] [2,6,7,8,13,17,25] [1,8,10,13,15,18,24] [3,6,8,11,13,15,21] [0,1,5,12,19,26,28] [1,5,11,14,16,19,25] [3,5,9,11,15,17,22]
private theorem cached57 : fullMask 1 box401 ||| mask55 = mask57 := by decide +kernel
private theorem eq57 : fullUnion 1 pos57 = mask57 := (congrArg (fun a => fullMask 1 box401 ||| a) eq55).trans cached57
private noncomputable def box402 : List (Fin 29) := [1,6,14,18,21,23,27]
private noncomputable def box403 : List (Fin 29) := [1,10,12,14,20,24,27]
private noncomputable def box404 : List (Fin 29) := [2,8,12,14,18,24,25]
private noncomputable def box405 : List (Fin 29) := [1,10,13,15,19,23,27]
private noncomputable def box406 : List (Fin 29) := [2,8,13,16,19,21,25]
private noncomputable def box407 : List (Fin 29) := [1,6,10,18,23,24,27]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(29,box402),(203,box314),(232,box401),(29,box403),(58,box404),(29,box405),(145,box406),(116,box407)] [] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box408 : List (Fin 29) := [0,2,7,16,23,26,27]
private noncomputable def pos59 := box408 :: pos57
private noncomputable def neg59 := box408 :: neg44
private noncomputable def mask59 := fullMask 1 box408 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box408 ||| a) eq57
private noncomputable def box409 : List (Fin 29) := [5,6,10,12,14,18,21]
private noncomputable def pos60 := box409 :: pos57
private noncomputable def neg60 := box409 :: neg59
private noncomputable def mask60 := fullMask 1 box409 ||| mask57
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box409 ||| a) eq57
private noncomputable def box410 : List (Fin 29) := [1,11,15,17,20,24,25]
private noncomputable def box411 : List (Fin 29) := [4,7,9,14,17,22,25]
private noncomputable def box412 : List (Fin 29) := [3,8,13,15,19,20,24]
private noncomputable def box413 : List (Fin 29) := [3,8,12,15,17,22,24]
private noncomputable def box414 : List (Fin 29) := [1,8,12,13,21,25,27]
private noncomputable def box415 : List (Fin 29) := [1,7,9,13,20,25,28]
private noncomputable def box416 : List (Fin 29) := [3,8,9,12,20,24,25]
private noncomputable def box417 : List (Fin 29) := [1,9,13,17,19,22,27]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(899,box408),(957,box409),(290,box410),(580,box15),(29,box411),(58,box412),(58,box413),(58,box414),(29,box415),(203,box416),(232,box417)] [(116,box7),(174,box16),(580,box5)] 609
private theorem checked61 : leaf61.checkCount tally 6 376740 mask57 pos57 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos57 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq57 checked61
private noncomputable def box418 : List (Fin 29) := [4,5,9,11,13,20,24]
private noncomputable def pos62 := box418 :: pos60
private noncomputable def neg62 := box418 :: neg59
private noncomputable def mask62 := fullMask 1 box418 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box418 ||| a) eq60
private noncomputable def box419 : List (Fin 29) := [1,7,11,14,19,22,28]
private noncomputable def box420 : List (Fin 29) := [3,6,10,15,19,21,25]
private noncomputable def box421 : List (Fin 29) := [3,6,10,14,18,22,25]
private noncomputable def box422 : List (Fin 29) := [1,8,12,16,18,21,28]
private noncomputable def box423 : List (Fin 29) := [8,11,14,15,18,19,22]
private noncomputable def box424 : List (Fin 29) := [3,10,13,15,17,19,25]
private noncomputable def box425 : List (Fin 29) := [1,8,12,15,17,22,28]
private noncomputable def box426 : List (Fin 29) := [1,6,14,17,19,21,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(203,box408),(29,box419),(87,box420),(87,box421),(203,box418),(87,box422),(29,box423),(29,box424),(58,box425),(29,box426)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box427 : List (Fin 29) := [3,5,9,13,17,19,24]
private noncomputable def pos64 := box427 :: pos62
private noncomputable def neg64 := box427 :: neg59
private noncomputable def mask64 := fullMask 1 box427 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box427 ||| a) eq62
private noncomputable def box428 : List (Fin 29) := [1,8,10,14,18,22,28]
private noncomputable def box429 : List (Fin 29) := [1,6,11,15,18,22,28]
private noncomputable def box430 : List (Fin 29) := [7,9,11,12,15,21,25]
private noncomputable def box431 : List (Fin 29) := [1,8,11,15,20,22,27]
private noncomputable def box432 : List (Fin 29) := [1,11,14,15,21,23,25]
private noncomputable def box433 : List (Fin 29) := [6,11,12,13,16,21,23]
private noncomputable def box434 : List (Fin 29) := [2,6,11,15,20,22,25]
private noncomputable def box435 : List (Fin 29) := [2,6,12,14,21,22,25]
private noncomputable def box436 : List (Fin 29) := [2,8,12,15,18,21,25]
private noncomputable def box437 : List (Fin 29) := [1,7,10,12,20,23,28]
private noncomputable def box438 : List (Fin 29) := [4,9,10,13,16,21,25]
private noncomputable def box439 : List (Fin 29) := [4,8,11,15,18,21,23]
private noncomputable def box440 : List (Fin 29) := [4,8,10,14,16,21,25]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(406,box408),(841,box427),(87,box428),(203,box429),(29,box430),(203,box431),(232,box314),(29,box432),(87,box433),(29,box434),(87,box435),(87,box436),(87,box437),(58,box438),(29,box439),(58,box440)] [(29,box7)] 609
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box441 : List (Fin 29) := [1,3,6,12,19,22,28]
private noncomputable def pos66 := box441 :: pos64
private noncomputable def neg66 := box441 :: neg59
private noncomputable def mask66 := fullMask 1 box441 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box441 ||| a) eq64
private noncomputable def box442 : List (Fin 29) := [5,9,11,13,15,23,24]
private noncomputable def box443 : List (Fin 29) := [5,8,10,14,17,19,25]
private noncomputable def box444 : List (Fin 29) := [5,8,12,15,17,18,25]
private noncomputable def box445 : List (Fin 29) := [3,10,12,14,18,20,24]
private noncomputable def box446 : List (Fin 29) := [4,9,12,13,18,20,24]
private noncomputable def box447 : List (Fin 29) := [4,6,11,14,17,21,25]
private noncomputable def box448 : List (Fin 29) := [4,10,11,13,18,20,24]
private noncomputable def box449 : List (Fin 29) := [4,8,11,14,18,20,24]
private noncomputable def box450 : List (Fin 29) := [1,9,13,15,18,21,27]
private noncomputable def box451 : List (Fin 29) := [5,9,11,15,18,21,22]
private noncomputable def box452 : List (Fin 29) := [5,8,11,15,17,20,23]
private noncomputable def box453 : List (Fin 29) := [5,9,10,12,18,21,24]
private noncomputable def box454 : List (Fin 29) := [5,8,11,14,15,20,25]
private noncomputable def box455 : List (Fin 29) := [4,8,11,14,15,21,25]
private noncomputable def box456 : List (Fin 29) := [6,9,12,15,17,18,24]
private noncomputable def box457 : List (Fin 29) := [4,9,10,13,17,20,25]
private noncomputable def box458 : List (Fin 29) := [3,9,13,15,16,21,24]
private noncomputable def box459 : List (Fin 29) := [2,9,10,15,18,20,26]
private noncomputable def box460 : List (Fin 29) := [2,9,10,13,18,21,26]
private noncomputable def box461 : List (Fin 29) := [3,8,11,15,17,20,25]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(7453,box408),(7453,box441),(551,box442),(870,box443),(1189,box444),(290,box445),(522,box446),(551,box447),(348,box448),(1595,box449),(870,box15),(870,box450),(870,box451),(319,box452),(1450,box453),(1073,box454),(2001,box88),(1943,box455),(319,box456),(2494,box457),(377,box458),(609,box459),(261,box460),(203,box461)] [] 8323
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box462 : List (Fin 29) := [3,8,12,13,15,21,22]
private noncomputable def pos68 := box462 :: pos66
private noncomputable def neg68 := box462 :: neg59
private noncomputable def mask68 := fullMask 1 box462 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box462 ||| a) eq66
private noncomputable def box463 : List (Fin 29) := [1,5,10,15,19,24,27]
private noncomputable def box464 : List (Fin 29) := [1,5,10,14,20,24,27]
private noncomputable def box465 : List (Fin 29) := [1,5,10,13,18,24,28]
private noncomputable def box466 : List (Fin 29) := [3,6,10,16,18,20,25]
private noncomputable def box467 : List (Fin 29) := [2,6,9,11,17,21,28]
private noncomputable def box468 : List (Fin 29) := [2,5,9,17,19,23,25]
private noncomputable def box469 : List (Fin 29) := [2,6,9,15,19,22,25]
private noncomputable def box470 : List (Fin 29) := [1,9,11,18,19,22,25]
private noncomputable def box471 : List (Fin 29) := [5,8,9,14,17,19,25]
private noncomputable def box472 : List (Fin 29) := [5,9,11,14,17,18,24]
private noncomputable def box473 : List (Fin 29) := [1,4,10,14,17,25,28]
private noncomputable def box474 : List (Fin 29) := [1,6,10,14,19,23,27]
private noncomputable def box475 : List (Fin 29) := [4,6,9,13,18,21,25]
private noncomputable def box476 : List (Fin 29) := [1,6,9,14,18,25,27]
private noncomputable def box477 : List (Fin 29) := [5,8,10,12,18,20,24]
private noncomputable def box478 : List (Fin 29) := [1,6,8,17,19,24,27]
private noncomputable def box479 : List (Fin 29) := [2,6,11,15,18,21,25]
private noncomputable def box480 : List (Fin 29) := [1,8,10,16,20,24,25]
private noncomputable def box481 : List (Fin 29) := [1,6,10,13,17,23,28]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(348,box463),(232,box464),(116,box465),(928,box408),(1421,box462),(551,box15),(406,box466),(899,box314),(87,box467),(290,box468),(348,box469),(58,box470),(29,box471),(754,box472),(29,box473),(203,box172),(464,box474),(145,box475),(116,box476),(58,box477),(290,box478),(174,box479),(29,box480),(145,box481)] [(551,box5)] 1827
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box482 : List (Fin 29) := [1,8,10,18,20,22,24]
private noncomputable def box483 : List (Fin 29) := [1,8,10,15,19,22,25]
private noncomputable def box484 : List (Fin 29) := [1,8,13,14,17,24,25]
private noncomputable def box485 : List (Fin 29) := [2,5,6,13,15,24,28]
private noncomputable def box486 : List (Fin 29) := [2,5,6,13,21,24,26]
private noncomputable def box487 : List (Fin 29) := [2,5,6,14,20,22,27]
private noncomputable def box488 : List (Fin 29) := [8,9,10,12,16,20,23]
private noncomputable def box489 : List (Fin 29) := [7,10,12,14,16,17,23]
private noncomputable def box490 : List (Fin 29) := [6,10,11,12,17,19,23]
private noncomputable def box491 : List (Fin 29) := [7,9,12,15,16,17,23]
private noncomputable def box492 : List (Fin 29) := [3,4,9,14,17,22,26]
private noncomputable def box493 : List (Fin 29) := [3,4,10,16,17,22,25]
private noncomputable def box494 : List (Fin 29) := [2,4,9,14,18,22,26]
private noncomputable def box495 : List (Fin 29) := [1,5,11,13,18,21,28]
private noncomputable def box496 : List (Fin 29) := [3,9,10,14,15,21,25]
private noncomputable def box497 : List (Fin 29) := [3,6,11,15,17,21,24]
private noncomputable def box498 : List (Fin 29) := [3,6,8,11,15,21,27]
private noncomputable def box499 : List (Fin 29) := [2,6,9,13,15,21,27]
private noncomputable def box500 : List (Fin 29) := [3,6,9,13,18,21,25]
private noncomputable def box501 : List (Fin 29) := [3,5,9,14,17,19,27]
private noncomputable def box502 : List (Fin 29) := [4,9,11,14,17,19,23]
private noncomputable def box503 : List (Fin 29) := [5,11,12,14,15,19,23]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(22736,box482),(45124,box483),(18560,box484),(15486,box485),(11948,box486),(17864,box487),(45994,box408),(5394,box488),(5539,box489),(24128,box490),(8613,box491),(1914,box492),(13079,box493),(24447,box494),(38309,box15),(30508,box495),(32625,box314),(928,box496),(9889,box497),(23229,box498),(1189,box499),(39237,box500),(28652,box501),(6554,box502),(12470,box503)] [] 116928
private theorem checked70 : leaf70.checkCount tally 6 376740 mask68 pos68 neg59 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq68 checked70
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg59 := SignCertificate.splitExcludes box462 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg59 := SignCertificate.splitExcludes box441 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg59 := SignCertificate.splitExcludes box427 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg59 := SignCertificate.splitExcludes box418 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.splitExcludes box409 (by decide) ok62 ok61
private noncomputable def box504 : List (Fin 29) := [1,3,6,10,17,24,27]
private noncomputable def pos71 := box504 :: pos59
private noncomputable def neg71 := box504 :: neg44
private noncomputable def mask71 := fullMask 1 box504 ||| mask59
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box504 ||| a) eq59
private noncomputable def box505 : List (Fin 29) := [5,13,14,16,18,19,22]
private noncomputable def box506 : List (Fin 29) := [2,8,12,15,19,21,25]
private noncomputable def box507 : List (Fin 29) := [2,8,12,16,18,21,25]
private noncomputable def box508 : List (Fin 29) := [5,8,11,15,16,22,23]
private noncomputable def box509 : List (Fin 29) := [6,9,10,13,18,21,23]
private noncomputable def box510 : List (Fin 29) := [5,8,13,15,18,21,22]
private noncomputable def box511 : List (Fin 29) := [2,9,11,14,19,22,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(203,box314),(203,box504),(58,box505),(58,box506),(58,box507),(87,box508),(29,box509),(58,box510),(87,box511)] [] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask59 pos59 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos59 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq59 checked72
private noncomputable def box512 : List (Fin 29) := [1,3,9,14,18,22,27]
private noncomputable def pos73 := box512 :: pos71
private noncomputable def neg73 := box512 :: neg44
private noncomputable def mask73 := fullMask 1 box512 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box512 ||| a) eq71
private noncomputable def box513 : List (Fin 29) := [2,8,13,16,19,21,24]
private noncomputable def box514 : List (Fin 29) := [2,10,13,15,16,23,25]
private noncomputable def box515 : List (Fin 29) := [5,6,11,13,16,21,25]
private noncomputable def box516 : List (Fin 29) := [5,6,10,13,17,23,24]
private noncomputable def box517 : List (Fin 29) := [5,8,10,16,17,20,23]
private noncomputable def box518 : List (Fin 29) := [5,8,10,14,17,21,23]
private noncomputable def box519 : List (Fin 29) := [6,8,11,15,16,20,23]
private noncomputable def box520 : List (Fin 29) := [2,6,11,15,19,23,25]
private noncomputable def box521 : List (Fin 29) := [5,8,11,14,17,19,24]
private noncomputable def box522 : List (Fin 29) := [4,6,11,15,17,21,24]
private noncomputable def box523 : List (Fin 29) := [5,8,10,13,17,19,25]
private noncomputable def box524 : List (Fin 29) := [2,9,10,16,17,24,25]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(609,box314),(609,box512),(203,box513),(58,box514),(116,box515),(116,box516),(29,box517),(87,box518),(87,box519),(232,box520),(87,box521),(58,box522),(29,box161),(87,box523),(116,box524)] [] 609
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box525 : List (Fin 29) := [3,5,6,10,14,21,25]
private noncomputable def pos75 := box525 :: pos73
private noncomputable def neg75 := box525 :: neg44
private noncomputable def mask75 := fullMask 1 box525 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box525 ||| a) eq73
private noncomputable def box526 : List (Fin 29) := [2,8,13,16,18,19,26]
private noncomputable def box527 : List (Fin 29) := [2,11,13,15,17,19,26]
private noncomputable def box528 : List (Fin 29) := [1,9,11,16,19,23,27]
private noncomputable def box529 : List (Fin 29) := [2,7,13,15,18,23,24]
private noncomputable def box530 : List (Fin 29) := [2,8,14,16,17,22,24]
private noncomputable def box531 : List (Fin 29) := [2,8,12,15,18,22,24]
private noncomputable def box532 : List (Fin 29) := [3,8,12,15,17,22,23]
private noncomputable def box533 : List (Fin 29) := [1,8,12,16,18,24,27]
private noncomputable def box534 : List (Fin 29) := [1,9,14,16,18,22,27]
private noncomputable def box535 : List (Fin 29) := [5,9,12,13,17,19,23]
private noncomputable def box536 : List (Fin 29) := [6,8,12,13,17,19,23]
private noncomputable def box537 : List (Fin 29) := [1,10,13,16,18,22,27]
private noncomputable def box538 : List (Fin 29) := [7,8,12,16,17,18,23]
private noncomputable def box539 : List (Fin 29) := [2,9,13,16,17,20,25]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(870,box314),(986,box525),(58,box526),(87,box527),(783,box528),(58,box529),(174,box530),(609,box531),(29,box532),(29,box533),(174,box534),(29,box535),(145,box15),(58,box536),(29,box537),(58,box538),(29,box539)] [] 1015
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box540 : List (Fin 29) := [3,8,9,13,15,18,21]
private noncomputable def pos77 := box540 :: pos75
private noncomputable def neg77 := box540 :: neg44
private noncomputable def mask77 := fullMask 1 box540 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box540 ||| a) eq75
private noncomputable def box541 : List (Fin 29) := [2,5,11,16,19,23,25]
private noncomputable def box542 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box543 : List (Fin 29) := [2,6,11,15,19,22,25]
private noncomputable def box544 : List (Fin 29) := [1,6,11,16,22,23,27]
private noncomputable def box545 : List (Fin 29) := [2,5,9,14,17,24,27]
private noncomputable def box546 : List (Fin 29) := [1,9,13,17,19,24,25]
private noncomputable def box547 : List (Fin 29) := [1,6,10,15,22,24,27]
private noncomputable def box548 : List (Fin 29) := [4,6,10,14,17,21,24]
private noncomputable def box549 : List (Fin 29) := [1,5,13,17,22,23,27]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(203,box314),(203,box540),(87,box541),(29,box542),(29,box543),(58,box544),(58,box545),(58,box546),(58,box547),(29,box548),(29,box549)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box550 : List (Fin 29) := [1,2,10,16,21,23,27]
private noncomputable def pos79 := box550 :: pos77
private noncomputable def neg79 := box550 :: neg44
private noncomputable def mask79 := fullMask 1 box550 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box550 ||| a) eq77
private noncomputable def box551 : List (Fin 29) := [5,8,10,13,15,19,25]
private noncomputable def box552 : List (Fin 29) := [5,8,9,14,18,19,24]
private noncomputable def box553 : List (Fin 29) := [5,8,12,14,15,18,25]
private noncomputable def box554 : List (Fin 29) := [3,6,9,15,18,21,25]
private noncomputable def box555 : List (Fin 29) := [3,9,12,14,18,19,24]
private noncomputable def box556 : List (Fin 29) := [6,9,11,14,17,19,22]
private noncomputable def box557 : List (Fin 29) := [3,6,11,14,18,21,24]
private noncomputable def box558 : List (Fin 29) := [5,6,9,13,17,22,24]
private noncomputable def box559 : List (Fin 29) := [3,8,11,15,17,19,25]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(203,box314),(203,box550),(29,box551),(29,box552),(58,box553),(29,box554),(29,box555),(29,box556),(58,box557),(87,box558),(87,box559)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box560 : List (Fin 29) := [3,6,8,13,14,21,25]
private noncomputable def pos81 := box560 :: pos79
private noncomputable def neg81 := box560 :: neg44
private noncomputable def mask81 := fullMask 1 box560 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box560 ||| a) eq79
private noncomputable def box561 : List (Fin 29) := [3,6,9,16,17,22,24]
private noncomputable def box562 : List (Fin 29) := [3,5,10,14,19,22,24]
private noncomputable def box563 : List (Fin 29) := [2,5,10,15,18,21,26]
private noncomputable def box564 : List (Fin 29) := [3,10,11,15,18,19,23]
private noncomputable def box565 : List (Fin 29) := [5,7,10,13,18,19,23]
private noncomputable def box566 : List (Fin 29) := [5,7,9,15,18,19,23]
private noncomputable def box567 : List (Fin 29) := [2,5,9,12,17,23,27]
private noncomputable def box568 : List (Fin 29) := [1,9,10,15,19,22,27]
private noncomputable def box569 : List (Fin 29) := [2,8,10,15,17,23,24]
private noncomputable def box570 : List (Fin 29) := [1,6,13,16,18,23,27]
private noncomputable def box571 : List (Fin 29) := [1,7,11,14,19,23,27]
private noncomputable def box572 : List (Fin 29) := [1,9,15,16,18,22,25]
private noncomputable def box573 : List (Fin 29) := [1,7,11,15,19,22,27]
private noncomputable def box574 : List (Fin 29) := [2,6,11,16,18,22,24]
private noncomputable def box575 : List (Fin 29) := [2,10,13,15,18,19,24]
private noncomputable def box576 : List (Fin 29) := [1,6,13,17,19,23,26]
private noncomputable def box577 : List (Fin 29) := [1,8,11,17,18,23,26]
private noncomputable def box578 : List (Fin 29) := [5,7,9,13,17,19,24]
private noncomputable def box579 : List (Fin 29) := [1,7,10,17,19,24,26]
private noncomputable def box580 : List (Fin 29) := [1,8,15,18,19,23,24]
private noncomputable def box581 : List (Fin 29) := [3,8,13,16,17,19,23]
private noncomputable def box582 : List (Fin 29) := [2,5,10,14,17,21,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(1595,box15),(2059,box314),(2668,box560),(29,box561),(493,box562),(551,box563),(232,box564),(377,box565),(116,box566),(1653,box567),(841,box568),(232,box569),(87,box570),(58,box571),(986,box572),(580,box573),(725,box574),(58,box575),(145,box576),(464,box577),(29,box578),(435,box579),(58,box580),(232,box581),(435,box582)] [] 3654
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box583 : List (Fin 29) := [1,9,14,15,18,22,24]
private noncomputable def box584 : List (Fin 29) := [1,9,13,16,19,21,24]
private noncomputable def box585 : List (Fin 29) := [1,9,13,15,18,23,24]
private noncomputable def box586 : List (Fin 29) := [1,9,12,17,18,22,24]
private noncomputable def box587 : List (Fin 29) := [1,9,12,15,19,21,25]
private noncomputable def box588 : List (Fin 29) := [2,6,7,16,17,21,27]
private noncomputable def box589 : List (Fin 29) := [0,7,9,18,20,25,28]
private noncomputable def box590 : List (Fin 29) := [0,7,10,19,22,23,28]
private noncomputable def box591 : List (Fin 29) := [5,8,10,12,15,20,23]
private noncomputable def box592 : List (Fin 29) := [4,7,9,11,13,20,27]
private noncomputable def box593 : List (Fin 29) := [4,5,9,10,17,20,27]
private noncomputable def box594 : List (Fin 29) := [3,5,10,13,16,19,27]
private noncomputable def box595 : List (Fin 29) := [2,5,13,15,16,19,27]
private noncomputable def box596 : List (Fin 29) := [3,6,8,11,17,23,26]
private noncomputable def box597 : List (Fin 29) := [3,5,8,11,15,24,27]
private noncomputable def box598 : List (Fin 29) := [2,6,10,13,18,22,25]
private noncomputable def box599 : List (Fin 29) := [2,6,9,14,18,22,25]
private noncomputable def box600 : List (Fin 29) := [2,10,11,14,17,21,23]
private noncomputable def box601 : List (Fin 29) := [1,8,13,16,17,23,25]
private noncomputable def box602 : List (Fin 29) := [3,5,11,15,19,21,23]
private noncomputable def box603 : List (Fin 29) := [3,5,7,16,19,22,25]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(4263,box583),(5742,box584),(145,box585),(464,box586),(522,box587),(957,box588),(986,box589),(261,box590),(261,box591),(145,box592),(1682,box593),(1798,box594),(2378,box595),(4901,box596),(4002,box597),(13369,box314),(928,box598),(7830,box599),(2523,box600),(3480,box601),(3045,box602),(870,box603)] [] 14616
private theorem checked83 : leaf83.checkCount tally 6 376740 mask81 pos81 neg44 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq81 checked83
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg44 := SignCertificate.splitExcludes box560 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg44 := SignCertificate.splitExcludes box550 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg44 := SignCertificate.splitExcludes box540 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg44 := SignCertificate.splitExcludes box525 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg44 := SignCertificate.splitExcludes box512 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos59 neg44 := SignCertificate.splitExcludes box504 (by decide) ok73 ok72
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg44 := SignCertificate.splitExcludes box408 (by decide) ok71 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg44 := SignCertificate.splitExcludes box401 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg44 := SignCertificate.splitExcludes box386 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg44 := SignCertificate.splitExcludes box366 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg44 := SignCertificate.splitExcludes box352 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg44 := SignCertificate.splitExcludes box338 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg44 := SignCertificate.splitExcludes box329 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos0 neg44 := SignCertificate.splitExcludes box315 (by decide) ok47 ok46
private noncomputable def box604 : List (Fin 29) := [1,6,10,14,17,18,22]
private noncomputable def pos84 := box604 :: pos44
private noncomputable def neg84 := box604 :: seedNeg
private noncomputable def mask84 := fullMask 1 box604 ||| mask44
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box604 ||| a) eq44
private noncomputable def box605 : List (Fin 29) := [2,7,8,15,19,23,27]
private noncomputable def box606 : List (Fin 29) := [3,5,8,12,19,26,27]
private noncomputable def box607 : List (Fin 29) := [2,7,9,13,20,24,26]
private noncomputable def box608 : List (Fin 29) := [3,7,9,12,15,25,27]
private noncomputable def box609 : List (Fin 29) := [3,5,8,13,21,23,27]
private noncomputable def box610 : List (Fin 29) := [3,5,9,14,19,23,26]
private noncomputable def box611 : List (Fin 29) := [5,7,9,12,15,23,26]
private noncomputable def box612 : List (Fin 29) := [2,5,12,14,19,25,26]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(29,box605),(522,box604),(406,box15),(58,box606),(203,box607),(116,box608),(203,box609),(29,box610),(58,box611),(58,box612)] [] 406
private theorem checked85 : leaf85.checkCount tally 6 376740 mask44 pos44 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos44 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq44 checked85
private noncomputable def box613 : List (Fin 29) := [0,12,14,16,20,21,24]
private noncomputable def pos86 := box613 :: pos84
private noncomputable def neg86 := box613 :: seedNeg
private noncomputable def mask86 := fullMask 1 box613 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box613 ||| a) eq84
private noncomputable def box614 : List (Fin 29) := [1,5,8,12,17,18,27]
private noncomputable def pos87 := box614 :: pos84
private noncomputable def neg87 := box614 :: neg86
private noncomputable def mask87 := fullMask 1 box614 ||| mask84
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box614 ||| a) eq84
private noncomputable def box615 : List (Fin 29) := [3,7,9,14,19,22,25]
private noncomputable def box616 : List (Fin 29) := [3,9,13,14,15,23,25]
private noncomputable def box617 : List (Fin 29) := [3,7,10,13,15,24,26]
private noncomputable def box618 : List (Fin 29) := [4,6,10,13,15,23,26]
private noncomputable def box619 : List (Fin 29) := [3,6,9,14,20,23,25]
private noncomputable def box620 : List (Fin 29) := [3,6,10,15,20,21,25]
private noncomputable def box621 : List (Fin 29) := [2,7,11,15,20,22,25]
private noncomputable def box622 : List (Fin 29) := [2,6,9,14,22,23,26]
private noncomputable def box623 : List (Fin 29) := [2,6,10,14,19,23,26]
private noncomputable def box624 : List (Fin 29) := [2,7,9,13,22,23,26]
private noncomputable def box625 : List (Fin 29) := [3,7,9,13,15,21,28]
private noncomputable def box626 : List (Fin 29) := [3,6,10,12,15,22,28]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(696,box15),(899,box614),(319,box615),(29,box616),(87,box617),(203,box613),(116,box618),(58,box619),(203,box620),(116,box621),(29,box622),(319,box623),(261,box624),(29,box625),(87,box626)] [(87,box5)] 812
private theorem checked88 : leaf88.checkCount tally 6 376740 mask84 pos84 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos84 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq84 checked88
private noncomputable def box627 : List (Fin 29) := [1,3,8,14,15,21,27]
private noncomputable def pos89 := box627 :: pos87
private noncomputable def neg89 := box627 :: neg86
private noncomputable def mask89 := fullMask 1 box627 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box627 ||| a) eq87
private noncomputable def box628 : List (Fin 29) := [2,6,10,15,19,22,26]
private noncomputable def box629 : List (Fin 29) := [5,6,9,12,18,23,25]
private noncomputable def box630 : List (Fin 29) := [2,7,10,13,19,23,26]
private noncomputable def box631 : List (Fin 29) := [2,6,10,13,17,22,28]
private noncomputable def box632 : List (Fin 29) := [5,7,12,13,17,19,25]
private noncomputable def box633 : List (Fin 29) := [4,7,9,13,18,21,25]
private noncomputable def box634 : List (Fin 29) := [5,7,9,11,18,21,26]
private noncomputable def box635 : List (Fin 29) := [2,9,10,15,18,21,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(58,box628),(174,box15),(116,box629),(203,box627),(29,box613),(87,box630),(29,box631),(58,box632),(29,box633),(29,box634),(29,box635)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box636 : List (Fin 29) := [1,4,6,9,11,25,28]
private noncomputable def pos91 := box636 :: pos89
private noncomputable def neg91 := box636 :: neg86
private noncomputable def mask91 := fullMask 1 box636 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box636 ||| a) eq89
private noncomputable def box637 : List (Fin 29) := [2,6,10,13,18,23,27]
private noncomputable def box638 : List (Fin 29) := [3,5,8,14,18,23,27]
private noncomputable def box639 : List (Fin 29) := [2,5,12,16,19,22,26]
private noncomputable def box640 : List (Fin 29) := [3,7,8,14,18,22,26]
private noncomputable def box641 : List (Fin 29) := [3,7,10,13,17,21,26]
private noncomputable def box642 : List (Fin 29) := [3,8,10,13,17,19,27]
private noncomputable def box643 : List (Fin 29) := [5,8,13,16,17,19,23]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(58,box637),(203,box636),(203,box613),(87,box137),(29,box638),(58,box639),(116,box640),(29,box641),(29,box642),(29,box643)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box644 : List (Fin 29) := [2,6,10,12,13,17,19]
private noncomputable def pos93 := box644 :: pos91
private noncomputable def neg93 := box644 :: neg86
private noncomputable def mask93 := fullMask 1 box644 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box644 ||| a) eq91
private noncomputable def box645 : List (Fin 29) := [1,7,9,18,23,24,27]
private noncomputable def box646 : List (Fin 29) := [1,8,14,15,21,24,26]
private noncomputable def box647 : List (Fin 29) := [3,5,9,13,21,22,26]
private noncomputable def box648 : List (Fin 29) := [3,7,8,15,18,23,25]
private noncomputable def box649 : List (Fin 29) := [3,5,8,14,19,22,27]
private noncomputable def box650 : List (Fin 29) := [1,7,14,15,21,23,27]
private noncomputable def box651 : List (Fin 29) := [4,5,8,14,18,23,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(116,box645),(203,box15),(203,box644),(58,box646),(87,box647),(29,box640),(29,box648),(58,box649),(29,box650),(29,box651)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box652 : List (Fin 29) := [3,5,6,8,13,18,27]
private noncomputable def pos95 := box652 :: pos93
private noncomputable def neg95 := box652 :: neg86
private noncomputable def mask95 : Nat := unionDigits% 29 1 1 seedMask [0,10,11,14,17,23,26] [0,4,7,12,20,26,28] [1,6,10,14,17,18,22] [1,5,8,12,17,18,27] [1,3,8,14,15,21,27] [1,4,6,9,11,25,28] [2,6,10,12,13,17,19] [3,5,6,8,13,18,27]
private theorem cached95 : fullMask 1 box652 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box652 ||| a) eq93).trans cached95
private noncomputable def box653 : List (Fin 29) := [1,7,14,17,21,23,26]
private noncomputable def box654 : List (Fin 29) := [2,7,10,14,17,23,26]
private noncomputable def box655 : List (Fin 29) := [1,9,11,17,22,23,26]
private noncomputable def box656 : List (Fin 29) := [1,4,12,14,23,25,28]
private noncomputable def box657 : List (Fin 29) := [2,9,10,15,18,22,25]
private noncomputable def box658 : List (Fin 29) := [1,8,12,15,21,25,26]
private noncomputable def box659 : List (Fin 29) := [2,7,10,12,19,22,27]
private noncomputable def box660 : List (Fin 29) := [1,7,12,15,19,22,28]
private noncomputable def box661 : List (Fin 29) := [2,7,10,16,19,22,25]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(145,box15),(232,box652),(29,box653),(58,box654),(116,box613),(58,box655),(29,box656),(58,box657),(58,box658),(29,box659),(29,box660),(58,box661)] [(58,box5)] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box662 : List (Fin 29) := [1,6,9,12,15,19,27]
private noncomputable def pos97 := box662 :: pos95
private noncomputable def neg97 := box662 :: neg86
private noncomputable def mask97 := fullMask 1 box662 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box662 ||| a) eq95
private noncomputable def box663 : List (Fin 29) := [3,7,8,13,18,22,26]
private noncomputable def box664 : List (Fin 29) := [3,5,8,16,18,23,26]
private noncomputable def box665 : List (Fin 29) := [3,5,13,14,20,21,25]
private noncomputable def box666 : List (Fin 29) := [3,5,10,14,19,23,25]
private noncomputable def box667 : List (Fin 29) := [2,5,10,17,22,23,25]
private noncomputable def box668 : List (Fin 29) := [2,8,12,14,18,21,25]
private noncomputable def box669 : List (Fin 29) := [4,7,8,14,18,21,25]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(203,box15),(232,box662),(116,box663),(29,box664),(58,box654),(29,box665),(29,box666),(87,box667),(29,box668),(29,box613),(29,box669)] [(29,box5)] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box670 : List (Fin 29) := [0,1,9,15,19,26,28]
private noncomputable def pos99 := box670 :: pos97
private noncomputable def neg99 := box670 :: neg86
private noncomputable def mask99 := fullMask 1 box670 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box670 ||| a) eq97
private noncomputable def box671 : List (Fin 29) := [2,5,11,17,19,23,25]
private noncomputable def box672 : List (Fin 29) := [2,5,11,16,18,21,27]
private noncomputable def box673 : List (Fin 29) := [4,8,11,13,17,21,23]
private noncomputable def box674 : List (Fin 29) := [3,5,8,14,18,22,27]
private noncomputable def box675 : List (Fin 29) := [3,6,10,14,19,22,24]
private noncomputable def box676 : List (Fin 29) := [5,7,10,12,16,20,25]
private noncomputable def box677 : List (Fin 29) := [3,6,11,14,16,22,25]
private noncomputable def box678 : List (Fin 29) := [2,8,12,14,17,22,25]
private noncomputable def box679 : List (Fin 29) := [2,7,12,14,19,21,25]
private noncomputable def box680 : List (Fin 29) := [4,6,8,12,20,23,25]
private noncomputable def box681 : List (Fin 29) := [4,7,11,12,18,21,24]
private noncomputable def box682 : List (Fin 29) := [2,7,12,17,20,21,24]
private noncomputable def box683 : List (Fin 29) := [2,5,10,16,20,24,25]
private noncomputable def box684 : List (Fin 29) := [4,7,10,13,16,22,24]
private noncomputable def box685 : List (Fin 29) := [2,5,10,14,18,23,27]
private noncomputable def box686 : List (Fin 29) := [3,7,12,13,17,20,25]
private noncomputable def box687 : List (Fin 29) := [4,6,10,13,17,21,25]
private noncomputable def box688 : List (Fin 29) := [5,6,11,14,17,20,24]
private noncomputable def box689 : List (Fin 29) := [3,6,8,12,17,23,27]
private noncomputable def box690 : List (Fin 29) := [2,7,11,16,18,21,25]
private noncomputable def box691 : List (Fin 29) := [3,6,11,13,20,22,24]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(116,box671),(1189,box672),(5075,box670),(783,box673),(1218,box674),(377,box675),(87,box676),(261,box677),(261,box678),(551,box679),(1102,box680),(406,box681),(232,box682),(406,box613),(464,box683),(2175,box684),(1363,box685),(725,box686),(609,box687),(638,box688),(1711,box689),(899,box690),(783,box691)] [(406,box5)] 5075
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box692 : List (Fin 29) := [3,6,8,10,12,17,25]
private noncomputable def pos101 := box692 :: pos99
private noncomputable def neg101 := box692 :: neg86
private noncomputable def mask101 := fullMask 1 box692 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box692 ||| a) eq99
private noncomputable def box693 : List (Fin 29) := [2,5,11,15,19,22,26]
private noncomputable def box694 : List (Fin 29) := [2,5,9,14,18,23,27]
private noncomputable def box695 : List (Fin 29) := [1,9,14,15,21,22,26]
private noncomputable def box696 : List (Fin 29) := [1,7,14,15,19,21,28]
private noncomputable def box697 : List (Fin 29) := [2,7,9,13,18,23,26]
private noncomputable def box698 : List (Fin 29) := [1,7,13,18,19,22,27]
private noncomputable def box699 : List (Fin 29) := [4,5,7,14,20,23,26]
private noncomputable def box700 : List (Fin 29) := [2,5,9,14,21,23,26]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(29,box693),(174,box15),(203,box692),(87,box694),(58,box695),(29,box696),(29,box613),(29,box697),(116,box698),(29,box699),(58,box700)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box701 : List (Fin 29) := [0,2,6,12,24,26,27]
private noncomputable def pos103 := box701 :: pos101
private noncomputable def neg103 := box701 :: neg86
private noncomputable def mask103 := fullMask 1 box701 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box701 ||| a) eq101
private noncomputable def box702 : List (Fin 29) := [1,6,11,17,21,23,27]
private noncomputable def box703 : List (Fin 29) := [1,6,12,15,19,22,28]
private noncomputable def box704 : List (Fin 29) := [5,8,10,15,17,19,23]
private noncomputable def box705 : List (Fin 29) := [4,8,11,15,17,19,23]
private noncomputable def box706 : List (Fin 29) := [1,10,11,15,18,21,28]
private noncomputable def box707 : List (Fin 29) := [1,9,10,16,20,21,28]
private noncomputable def box708 : List (Fin 29) := [3,8,10,13,17,20,25]
private noncomputable def box709 : List (Fin 29) := [5,8,13,15,16,20,22]
private noncomputable def box710 : List (Fin 29) := [4,7,9,14,16,20,25]
private noncomputable def box711 : List (Fin 29) := [1,6,13,16,18,22,28]
private noncomputable def box712 : List (Fin 29) := [5,7,9,16,18,20,23]
private noncomputable def box713 : List (Fin 29) := [5,9,11,13,18,20,22]
private noncomputable def box714 : List (Fin 29) := [5,7,8,13,17,21,25]
private noncomputable def box715 : List (Fin 29) := [1,7,13,16,19,22,27]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(29,box544),(29,box702),(116,box703),(638,box701),(116,box704),(116,box705),(29,box706),(87,box466),(58,box707),(87,box708),(29,box709),(174,box710),(116,box15),(232,box613),(87,box711),(116,box712),(87,box713),(58,box714),(58,box715)] [(580,box5)] 406
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box716 : List (Fin 29) := [1,2,10,14,19,23,27]
private noncomputable def pos105 := box716 :: pos103
private noncomputable def neg105 := box716 :: neg86
private noncomputable def mask105 := fullMask 1 box716 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box716 ||| a) eq103
private noncomputable def box717 : List (Fin 29) := [3,5,9,16,18,22,25]
private noncomputable def box718 : List (Fin 29) := [5,7,9,12,15,21,26]
private noncomputable def box719 : List (Fin 29) := [4,7,8,12,17,21,26]
private noncomputable def box720 : List (Fin 29) := [6,8,11,13,17,18,24]
private noncomputable def box721 : List (Fin 29) := [5,6,11,13,15,18,28]
private noncomputable def box722 : List (Fin 29) := [3,6,9,13,18,22,25]
private noncomputable def box723 : List (Fin 29) := [5,6,8,15,17,21,25]
private noncomputable def box724 : List (Fin 29) := [3,7,8,12,18,22,26]
private noncomputable def box725 : List (Fin 29) := [3,7,8,13,17,22,26]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(174,box15),(29,box717),(203,box716),(87,box718),(29,box719),(29,box720),(29,box721),(87,box722),(29,box613),(58,box723),(29,box724),(58,box725)] [] 203
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box726 : List (Fin 29) := [0,1,12,19,23,25,27]
private noncomputable def pos107 := box726 :: pos105
private noncomputable def neg107 := box726 :: neg86
private noncomputable def mask107 := fullMask 1 box726 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box726 ||| a) eq105
private noncomputable def box727 : List (Fin 29) := [4,6,11,14,17,18,26]
private noncomputable def box728 : List (Fin 29) := [5,6,8,14,17,22,24]
private noncomputable def box729 : List (Fin 29) := [4,6,9,14,18,20,24]
private noncomputable def box730 : List (Fin 29) := [2,7,8,13,16,22,28]
private noncomputable def box731 : List (Fin 29) := [2,7,9,12,16,21,28]
private noncomputable def box732 : List (Fin 29) := [3,6,8,13,16,20,28]
private noncomputable def box733 : List (Fin 29) := [5,8,13,15,17,18,22]
private noncomputable def box734 : List (Fin 29) := [2,5,10,15,18,22,26]
private noncomputable def box735 : List (Fin 29) := [4,7,11,15,17,20,22]
private noncomputable def box736 : List (Fin 29) := [4,8,10,16,17,20,22]
private noncomputable def box737 : List (Fin 29) := [2,6,11,14,16,21,27]
private noncomputable def box738 : List (Fin 29) := [3,6,10,13,15,22,26]
private noncomputable def box739 : List (Fin 29) := [2,6,9,15,17,21,27]
private noncomputable def box740 : List (Fin 29) := [2,7,10,13,16,21,27]
private noncomputable def box741 : List (Fin 29) := [4,7,10,12,16,21,24]
private noncomputable def box742 : List (Fin 29) := [6,8,11,14,16,18,23]
private noncomputable def box743 : List (Fin 29) := [5,8,10,12,15,18,26]
private noncomputable def box744 : List (Fin 29) := [3,6,8,13,18,21,26]
private noncomputable def box745 : List (Fin 29) := [3,5,8,14,18,22,26]
private noncomputable def box746 : List (Fin 29) := [3,7,11,13,17,20,24]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(12586,box726),(348,box727),(348,box728),(5742,box264),(1015,box729),(1827,box730),(2088,box731),(1131,box732),(29,box733),(1972,box734),(319,box613),(1421,box735),(29,box736),(7540,box15),(29,box737),(3364,box738),(3741,box739),(2929,box740),(2233,box741),(1160,box742),(2059,box743),(2407,box744),(3596,box745),(2088,box746)] [(1160,box7),(6699,box5)] 12586
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box747 : List (Fin 29) := [1,7,9,14,18,21,26]
private noncomputable def pos109 := box747 :: pos107
private noncomputable def neg109 := box747 :: neg86
private noncomputable def mask109 := fullMask 1 box747 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box747 ||| a) eq107
private noncomputable def box748 : List (Fin 29) := [3,6,10,14,19,22,23]
private noncomputable def box749 : List (Fin 29) := [3,6,10,13,15,23,25]
private noncomputable def box750 : List (Fin 29) := [3,4,8,15,17,23,27]
private noncomputable def box751 : List (Fin 29) := [2,5,11,14,17,22,26]
private noncomputable def box752 : List (Fin 29) := [2,6,11,13,18,22,25]
private noncomputable def box753 : List (Fin 29) := [3,6,10,12,17,22,25]
private noncomputable def box754 : List (Fin 29) := [3,8,10,14,15,19,26]
private noncomputable def box755 : List (Fin 29) := [5,7,10,12,15,19,25]
private noncomputable def box756 : List (Fin 29) := [3,8,13,14,17,19,23]
private noncomputable def box757 : List (Fin 29) := [2,6,8,15,17,22,27]
private noncomputable def box758 : List (Fin 29) := [2,5,8,13,19,23,27]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(609,box15),(609,box747),(29,box748),(145,box749),(29,box750),(145,box751),(58,box752),(319,box753),(29,box754),(87,box755),(58,box756),(58,box757),(348,box758)] [] 609
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box759 : List (Fin 29) := [1,4,7,13,17,25,28]
private noncomputable def pos111 := box759 :: pos109
private noncomputable def neg111 := box759 :: neg86
private noncomputable def mask111 : Nat := unionDigits% 29 1 1 mask95 [1,6,9,12,15,19,27] [0,1,9,15,19,26,28] [3,6,8,10,12,17,25] [0,2,6,12,24,26,27] [1,2,10,14,19,23,27] [0,1,12,19,23,25,27] [1,7,9,14,18,21,26] [1,4,7,13,17,25,28]
private theorem cached111 : fullMask 1 box759 ||| mask109 = mask111 := by decide +kernel
private theorem eq111 : fullUnion 1 pos111 = mask111 := (congrArg (fun a => fullMask 1 box759 ||| a) eq109).trans cached111
private noncomputable def box760 : List (Fin 29) := [2,6,10,12,15,22,27]
private noncomputable def box761 : List (Fin 29) := [3,8,9,13,15,19,26]
private noncomputable def box762 : List (Fin 29) := [3,7,10,14,15,19,25]
private noncomputable def box763 : List (Fin 29) := [3,5,8,11,16,22,27]
private noncomputable def box764 : List (Fin 29) := [5,6,9,13,17,19,23]
private noncomputable def box765 : List (Fin 29) := [3,6,7,10,18,23,27]
private noncomputable def box766 : List (Fin 29) := [2,6,8,14,18,22,26]
private noncomputable def box767 : List (Fin 29) := [3,6,8,11,18,21,26]
private noncomputable def box768 : List (Fin 29) := [3,5,8,10,20,23,26]
private noncomputable def box769 : List (Fin 29) := [1,5,12,17,19,23,27]
private noncomputable def box770 : List (Fin 29) := [2,5,8,15,19,23,25]
private noncomputable def box771 : List (Fin 29) := [1,9,11,15,19,23,26]
private noncomputable def box772 : List (Fin 29) := [3,5,9,10,18,22,27]
private noncomputable def box773 : List (Fin 29) := [2,5,10,13,19,21,26]
private noncomputable def box774 : List (Fin 29) := [2,7,9,10,18,23,27]
private noncomputable def box775 : List (Fin 29) := [2,7,9,11,18,23,26]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(551,box759),(261,box15),(551,box613),(232,box760),(87,box761),(58,box762),(116,box763),(116,box764),(87,box765),(203,box766),(174,box767),(29,box768),(29,box769),(203,box770),(232,box771),(261,box772),(58,box773),(87,box774),(29,box775)] [] 812
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box776 : List (Fin 29) := [1,7,14,17,21,22,23]
private noncomputable def box777 : List (Fin 29) := [1,7,14,15,18,20,27]
private noncomputable def box778 : List (Fin 29) := [1,7,13,17,19,20,26]
private noncomputable def box779 : List (Fin 29) := [1,7,13,15,17,23,26]
private noncomputable def box780 : List (Fin 29) := [2,5,6,11,19,24,27]
private noncomputable def box781 : List (Fin 29) := [0,7,12,18,21,26,27]
private noncomputable def box782 : List (Fin 29) := [4,8,10,12,16,17,22]
private noncomputable def box783 : List (Fin 29) := [5,8,9,12,15,17,22]
private noncomputable def box784 : List (Fin 29) := [2,3,10,15,18,23,26]
private noncomputable def box785 : List (Fin 29) := [3,6,8,10,14,23,26]
private noncomputable def box786 : List (Fin 29) := [1,3,10,14,21,25,28]
private noncomputable def box787 : List (Fin 29) := [3,4,12,14,17,19,24]
private noncomputable def box788 : List (Fin 29) := [2,5,9,13,18,20,25]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(29,box776),(29,box777),(29,box778),(58,box779),(58,box780),(58,box781),(29,box782),(87,box783),(29,box784),(87,box785),(58,box786),(29,box787),(145,box15),(116,box788)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask111 pos111 neg86 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq111 checked113
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg86 := SignCertificate.splitExcludes box759 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg86 := SignCertificate.splitExcludes box747 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg86 := SignCertificate.splitExcludes box726 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg86 := SignCertificate.splitExcludes box716 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg86 := SignCertificate.splitExcludes box701 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg86 := SignCertificate.splitExcludes box692 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg86 := SignCertificate.splitExcludes box670 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg86 := SignCertificate.splitExcludes box662 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg86 := SignCertificate.splitExcludes box652 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg86 := SignCertificate.splitExcludes box644 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg86 := SignCertificate.splitExcludes box636 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg86 := SignCertificate.splitExcludes box627 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.splitExcludes box614 (by decide) ok89 ok88
private noncomputable def box789 : List (Fin 29) := [1,2,7,14,19,22,27]
private noncomputable def pos114 := box789 :: pos86
private noncomputable def neg114 := box789 :: seedNeg
private noncomputable def mask114 := fullMask 1 box789 ||| mask86
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box789 ||| a) eq86
private noncomputable def box790 : List (Fin 29) := [4,5,10,13,17,22,26]
private noncomputable def box791 : List (Fin 29) := [5,8,10,14,15,20,25]
private noncomputable def box792 : List (Fin 29) := [3,9,10,12,15,23,26]
private noncomputable def box793 : List (Fin 29) := [3,6,10,15,17,22,25]
private noncomputable def box794 : List (Fin 29) := [6,8,10,13,17,18,26]
private noncomputable def box795 : List (Fin 29) := [5,9,11,13,18,21,23]
private noncomputable def box796 : List (Fin 29) := [3,7,11,13,18,21,25]
private noncomputable def box797 : List (Fin 29) := [3,8,11,13,17,21,25]
private noncomputable def box798 : List (Fin 29) := [5,7,9,13,15,21,26]
private noncomputable def box799 : List (Fin 29) := [3,8,9,12,18,21,26]
private noncomputable def box800 : List (Fin 29) := [3,6,9,15,17,21,26]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(203,box15),(29,box790),(29,box791),(203,box789),(29,box792),(58,box793),(58,box629),(58,box794),(29,box795),(29,box796),(29,box797),(29,box798),(29,box799),(29,box800)] [] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask86 pos86 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos86 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq86 checked115
private noncomputable def box801 : List (Fin 29) := [1,3,9,14,18,21,26]
private noncomputable def pos116 := box801 :: pos114
private noncomputable def neg116 := box801 :: seedNeg
private noncomputable def mask116 := fullMask 1 box801 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box801 ||| a) eq114
private noncomputable def box802 : List (Fin 29) := [5,8,10,13,19,21,23]
private noncomputable def box803 : List (Fin 29) := [5,7,10,13,17,19,25]
private noncomputable def box804 : List (Fin 29) := [4,6,8,14,15,22,27]
private noncomputable def box805 : List (Fin 29) := [5,6,8,13,15,22,27]
private noncomputable def box806 : List (Fin 29) := [6,7,8,12,15,21,27]
private noncomputable def box807 : List (Fin 29) := [2,8,12,15,17,22,25]
private noncomputable def box808 : List (Fin 29) := [2,7,10,12,17,23,27]
private noncomputable def box809 : List (Fin 29) := [2,6,10,13,17,23,27]
private noncomputable def box810 : List (Fin 29) := [5,7,8,12,19,22,25]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(203,box15),(29,box802),(203,box801),(58,box803),(29,box804),(29,box805),(29,box806),(58,box520),(29,box807),(29,box808),(87,box809),(58,box810)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box811 : List (Fin 29) := [3,7,9,12,13,15,19]
private noncomputable def pos118 := box811 :: pos116
private noncomputable def neg118 := box811 :: seedNeg
private noncomputable def mask118 := fullMask 1 box811 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box811 ||| a) eq116
private noncomputable def box812 : List (Fin 29) := [2,5,10,14,21,23,26]
private noncomputable def box813 : List (Fin 29) := [2,5,8,17,20,25,26]
private noncomputable def box814 : List (Fin 29) := [1,8,12,17,22,23,26]
private noncomputable def box815 : List (Fin 29) := [1,8,14,16,18,23,27]
private noncomputable def box816 : List (Fin 29) := [1,6,14,17,23,24,26]
private noncomputable def box817 : List (Fin 29) := [1,8,14,18,22,24,25]
private noncomputable def box818 : List (Fin 29) := [1,6,10,18,20,25,27]
private noncomputable def box819 : List (Fin 29) := [1,6,8,18,24,26,27]
private noncomputable def box820 : List (Fin 29) := [2,6,8,15,22,23,26]
private noncomputable def box821 : List (Fin 29) := [1,5,15,18,22,25,26]
private noncomputable def box822 : List (Fin 29) := [2,5,13,16,18,22,26]
private noncomputable def box823 : List (Fin 29) := [2,5,10,15,18,22,27]
private noncomputable def box824 : List (Fin 29) := [1,5,15,16,22,24,27]
private noncomputable def box825 : List (Fin 29) := [2,5,8,14,22,23,27]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(1624,box15),(1856,box811),(435,box812),(58,box813),(29,box814),(116,box815),(29,box816),(87,box817),(899,box818),(87,box819),(609,box820),(319,box821),(58,box822),(58,box823),(58,box824),(406,box825)] [] 1624
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box826 : List (Fin 29) := [2,6,9,12,14,18,23]
private noncomputable def pos120 := box826 :: pos118
private noncomputable def neg120 := box826 :: seedNeg
private noncomputable def mask120 : Nat := unionDigits% 29 1 1 seedMask [0,10,11,14,17,23,26] [0,4,7,12,20,26,28] [1,6,10,14,17,18,22] [0,12,14,16,20,21,24] [1,2,7,14,19,22,27] [1,3,9,14,18,21,26] [3,7,9,12,13,15,19] [2,6,9,12,14,18,23]
private theorem cached120 : fullMask 1 box826 ||| mask118 = mask120 := by decide +kernel
private theorem eq120 : fullUnion 1 pos120 = mask120 := (congrArg (fun a => fullMask 1 box826 ||| a) eq118).trans cached120
private noncomputable def box827 : List (Fin 29) := [1,6,13,17,22,24,26]
private noncomputable def box828 : List (Fin 29) := [1,7,10,14,22,25,27]
private noncomputable def box829 : List (Fin 29) := [3,5,8,15,20,22,26]
private noncomputable def box830 : List (Fin 29) := [3,5,8,15,17,22,27]
private noncomputable def box831 : List (Fin 29) := [1,5,14,18,19,25,27]
private noncomputable def box832 : List (Fin 29) := [1,5,10,18,21,26,27]
private noncomputable def box833 : List (Fin 29) := [3,6,8,13,17,21,27]
private noncomputable def box834 : List (Fin 29) := [4,6,8,13,17,21,26]
private noncomputable def box835 : List (Fin 29) := [1,8,10,16,22,25,26]
private noncomputable def box836 : List (Fin 29) := [1,8,13,16,20,22,27]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box827),(203,box15),(29,box828),(290,box826),(58,box829),(29,box830),(29,box831),(58,box832),(29,box833),(29,box834),(29,box835),(29,box836)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box837 : List (Fin 29) := [1,7,9,13,17,22,23]
private noncomputable def pos122 := box837 :: pos120
private noncomputable def neg122 := box837 :: seedNeg
private noncomputable def mask122 := fullMask 1 box837 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box837 ||| a) eq120
private noncomputable def box838 : List (Fin 29) := [2,5,10,12,18,24,27]
private noncomputable def box839 : List (Fin 29) := [3,6,12,14,18,19,26]
private noncomputable def box840 : List (Fin 29) := [3,6,8,12,19,21,27]
private noncomputable def box841 : List (Fin 29) := [2,7,11,14,18,21,26]
private noncomputable def box842 : List (Fin 29) := [5,6,8,12,15,24,26]
private noncomputable def box843 : List (Fin 29) := [3,6,10,12,15,25,26]
private noncomputable def box844 : List (Fin 29) := [3,6,10,15,17,21,25]
private noncomputable def box845 : List (Fin 29) := [3,8,10,13,15,21,26]
private noncomputable def box846 : List (Fin 29) := [2,5,10,15,19,21,27]
private noncomputable def box847 : List (Fin 29) := [2,5,8,13,18,26,27]
private noncomputable def box848 : List (Fin 29) := [2,5,8,14,19,24,27]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(29,box838),(203,box15),(203,box837),(58,box839),(29,box840),(29,box841),(29,box842),(29,box843),(58,box844),(29,box845),(58,box846),(29,box847),(58,box848)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box849 : List (Fin 29) := [1,6,9,12,14,21,27]
private noncomputable def pos124 := box849 :: pos122
private noncomputable def neg124 := box849 :: seedNeg
private noncomputable def mask124 := fullMask 1 box849 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box849 ||| a) eq122
private noncomputable def box850 : List (Fin 29) := [3,8,10,16,17,19,25]
private noncomputable def box851 : List (Fin 29) := [2,7,10,15,18,23,25]
private noncomputable def box852 : List (Fin 29) := [3,5,10,15,18,22,25]
private noncomputable def box853 : List (Fin 29) := [5,8,12,16,18,19,22]
private noncomputable def box854 : List (Fin 29) := [2,7,10,13,17,23,26]
private noncomputable def box855 : List (Fin 29) := [3,5,8,14,19,22,26]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(203,box15),(203,box849),(29,box850),(87,box851),(29,box852),(29,box853),(58,box854),(87,box855),(58,box724),(58,box541)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box856 : List (Fin 29) := [0,1,10,17,22,25,28]
private noncomputable def pos126 := box856 :: pos124
private noncomputable def neg126 := box856 :: seedNeg
private noncomputable def mask126 := fullMask 1 box856 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box856 ||| a) eq124
private noncomputable def box857 : List (Fin 29) := [3,6,8,13,18,20,27]
private noncomputable def box858 : List (Fin 29) := [3,6,9,12,16,23,26]
private noncomputable def box859 : List (Fin 29) := [4,6,12,14,16,20,24]
private noncomputable def box860 : List (Fin 29) := [4,8,11,13,16,19,24]
private noncomputable def box861 : List (Fin 29) := [4,8,11,14,18,19,23]
private noncomputable def box862 : List (Fin 29) := [3,7,11,13,15,20,26]
private noncomputable def box863 : List (Fin 29) := [3,5,8,13,16,23,27]
private noncomputable def box864 : List (Fin 29) := [2,5,9,15,19,23,26]
private noncomputable def box865 : List (Fin 29) := [3,5,8,13,18,23,26]
private noncomputable def box866 : List (Fin 29) := [2,5,8,13,20,23,27]
private noncomputable def box867 : List (Fin 29) := [2,7,9,15,19,21,26]
private noncomputable def box868 : List (Fin 29) := [4,6,9,12,15,20,27]
private noncomputable def box869 : List (Fin 29) := [2,7,9,14,18,21,27]
private noncomputable def box870 : List (Fin 29) := [2,5,11,15,19,21,26]
private noncomputable def box871 : List (Fin 29) := [4,7,11,12,16,21,24]
private noncomputable def box872 : List (Fin 29) := [5,7,12,14,15,19,24]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(203,box856),(58,box857),(29,box858),(58,box859),(29,box860),(29,box861),(29,box862),(29,box863),(58,box864),(29,box865),(29,box866),(29,box867),(29,box868),(58,box869),(29,box870),(58,box871),(29,box872),(29,box557)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box873 : List (Fin 29) := [2,7,8,10,14,19,26]
private noncomputable def pos128 := box873 :: pos126
private noncomputable def neg128 := box873 :: seedNeg
private noncomputable def mask128 := fullMask 1 box873 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box873 ||| a) eq126
private noncomputable def box874 : List (Fin 29) := [3,6,8,14,17,22,25]
private noncomputable def box875 : List (Fin 29) := [3,6,8,13,17,23,25]
private noncomputable def box876 : List (Fin 29) := [1,5,13,15,22,23,27]
private noncomputable def box877 : List (Fin 29) := [1,5,14,17,19,23,27]
private noncomputable def box878 : List (Fin 29) := [1,8,12,16,18,22,27]
private noncomputable def box879 : List (Fin 29) := [3,5,11,13,18,21,25]
private noncomputable def box880 : List (Fin 29) := [3,6,12,15,18,21,23]
private noncomputable def box881 : List (Fin 29) := [3,6,10,12,18,21,25]
private noncomputable def box882 : List (Fin 29) := [4,6,9,11,17,22,25]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(203,box15),(29,box874),(29,box875),(203,box873),(87,box876),(58,box877),(58,box878),(29,box879),(29,box880),(29,box881),(29,box882),(58,box500)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box883 : List (Fin 29) := [2,5,6,10,19,21,26]
private noncomputable def pos130 := box883 :: pos128
private noncomputable def neg130 := box883 :: seedNeg
private noncomputable def mask130 := fullMask 1 box883 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box883 ||| a) eq128
private noncomputable def box884 : List (Fin 29) := [7,8,12,13,16,18,22]
private noncomputable def box885 : List (Fin 29) := [3,6,10,12,17,21,25]
private noncomputable def box886 : List (Fin 29) := [3,5,8,13,17,22,26]
private noncomputable def box887 : List (Fin 29) := [1,8,11,15,17,23,27]
private noncomputable def box888 : List (Fin 29) := [3,7,9,14,15,22,25]
private noncomputable def box889 : List (Fin 29) := [1,7,12,14,18,23,27]
private noncomputable def box890 : List (Fin 29) := [3,7,9,12,17,21,25]
private noncomputable def box891 : List (Fin 29) := [2,8,13,15,18,19,25]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(29,box884),(203,box15),(29,box885),(29,box886),(174,box883),(87,box887),(87,box888),(116,box889),(58,box890),(29,box891)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box892 : List (Fin 29) := [1,5,8,12,17,25,27]
private noncomputable def pos132 := box892 :: pos130
private noncomputable def neg132 := box892 :: seedNeg
private noncomputable def mask132 := fullMask 1 box892 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box892 ||| a) eq130
private noncomputable def box893 : List (Fin 29) := [2,8,13,14,19,21,23]
private noncomputable def box894 : List (Fin 29) := [2,6,9,15,18,23,25]
private noncomputable def box895 : List (Fin 29) := [3,7,9,14,19,21,23]
private noncomputable def box896 : List (Fin 29) := [3,7,10,13,17,22,23]
private noncomputable def box897 : List (Fin 29) := [3,6,9,13,18,19,26]
private noncomputable def box898 : List (Fin 29) := [2,5,10,14,18,22,26]
private noncomputable def box899 : List (Fin 29) := [3,7,9,13,15,20,26]
private noncomputable def box900 : List (Fin 29) := [1,8,13,15,19,21,26]
private noncomputable def box901 : List (Fin 29) := [6,7,9,12,15,22,23]
private noncomputable def box902 : List (Fin 29) := [2,6,8,15,18,21,27]
private noncomputable def box903 : List (Fin 29) := [2,5,9,13,18,22,27]
private noncomputable def box904 : List (Fin 29) := [1,7,12,15,18,23,26]
private noncomputable def box905 : List (Fin 29) := [4,6,12,13,15,21,23]
private noncomputable def box906 : List (Fin 29) := [2,6,10,14,18,22,25]
private noncomputable def box907 : List (Fin 29) := [2,9,12,15,18,20,23]
private noncomputable def box908 : List (Fin 29) := [2,6,11,13,17,22,26]
private noncomputable def box909 : List (Fin 29) := [6,7,9,15,17,19,22]
private noncomputable def box910 : List (Fin 29) := [3,7,10,13,15,19,26]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(174,box893),(2030,box15),(29,box894),(696,box895),(348,box896),(1392,box892),(319,box897),(551,box898),(493,box899),(232,box900),(174,box901),(232,box902),(58,box903),(58,box904),(348,box280),(29,box905),(609,box906),(174,box907),(203,box908),(87,box909),(174,box910)] [] 2030
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box911 : List (Fin 29) := [1,7,12,14,19,22,25]
private noncomputable def box912 : List (Fin 29) := [1,7,11,16,18,21,26]
private noncomputable def box913 : List (Fin 29) := [1,7,14,17,18,20,25]
private noncomputable def box914 : List (Fin 29) := [0,7,10,15,21,25,28]
private noncomputable def box915 : List (Fin 29) := [5,8,10,11,15,17,23]
private noncomputable def box916 : List (Fin 29) := [2,4,13,16,18,19,26]
private noncomputable def box917 : List (Fin 29) := [2,4,12,16,18,21,24]
private noncomputable def box918 : List (Fin 29) := [2,4,12,13,18,22,25]
private noncomputable def box919 : List (Fin 29) := [1,9,10,14,15,20,28]
private noncomputable def box920 : List (Fin 29) := [1,6,10,14,18,20,28]
private noncomputable def box921 : List (Fin 29) := [3,5,8,10,14,20,28]
private noncomputable def box922 : List (Fin 29) := [1,6,12,14,18,23,26]
private noncomputable def box923 : List (Fin 29) := [0,3,15,19,23,26,27]
private noncomputable def box924 : List (Fin 29) := [0,5,9,21,24,26,27]
private noncomputable def box925 : List (Fin 29) := [3,6,9,10,14,22,27]
private noncomputable def box926 : List (Fin 29) := [3,6,9,13,16,19,24]
private noncomputable def box927 : List (Fin 29) := [3,6,9,11,16,18,27]
private noncomputable def box928 : List (Fin 29) := [3,6,9,14,18,21,22]
private noncomputable def box929 : List (Fin 29) := [3,5,8,9,17,23,27]
private noncomputable def box930 : List (Fin 29) := [2,5,8,11,18,24,27]
private noncomputable def box931 : List (Fin 29) := [2,4,8,15,20,23,25]
private noncomputable def box932 : List (Fin 29) := [1,5,8,15,21,24,27]
private noncomputable def box933 : List (Fin 29) := [2,6,8,13,17,21,27]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(8613,box911),(2755,box912),(464,box913),(4814,box914),(4147,box915),(1276,box916),(609,box917),(8236,box15),(5742,box918),(609,box919),(1566,box920),(1421,box921),(1682,box922),(1769,box923),(1827,box924),(1247,box925),(4988,box926),(1479,box927),(1044,box928),(4698,box929),(29,box930),(4350,box931),(957,box932),(4640,box933)] [] 16646
private theorem checked134 : leaf134.checkCount tally 6 376740 mask132 pos132 seedNeg := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq132 checked134
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box892 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box883 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box873 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box856 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box849 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box837 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box826 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box811 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box801 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos86 seedNeg := SignCertificate.splitExcludes box789 (by decide) ok116 ok115
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 seedNeg := SignCertificate.splitExcludes box613 (by decide) ok114 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos44 seedNeg := SignCertificate.splitExcludes box604 (by decide) ok86 ok85
private theorem ok44 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box314 (by decide) ok84 ok45
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box16 (by decide) ok44 ok1

theorem region50 : SignCertificate.Excludes 28 6 [[1,5,6,9,18,22,25],[1,5,6,10,13,19,27],[3,5,7,10,13,17,21],[3,5,6,10,14,17,19],[1,5,8,13,17,21,23],[0,6,12,16,20,24,27],[0,5,8,10,20,24,28],[0,5,13,17,21,23,26],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,11,16,20,24,28]] := ok0

end MMSConjecture.N29K7
