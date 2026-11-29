import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,8,13,16,20,21,24]
private noncomputable def box1 : List (Fin 29) := [1,7,10,12,14,19,24]
private noncomputable def box2 : List (Fin 29) := [2,6,11,12,15,17,19]
private noncomputable def box3 : List (Fin 29) := [2,6,8,10,14,19,24]
private noncomputable def box4 : List (Fin 29) := [1,3,7,11,16,22,25]
private noncomputable def box5 : List (Fin 29) := [2,6,8,11,15,18,20]
private noncomputable def box6 : List (Fin 29) := [3,7,8,10,12,15,19]
private noncomputable def box7 : List (Fin 29) := [3,4,7,10,14,16,22]
private noncomputable def box8 : List (Fin 29) := [0,9,10,14,15,23,27]
private noncomputable def box9 : List (Fin 29) := [1,4,8,11,14,19,27]
private noncomputable def box10 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def box11 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box12 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box13 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box14 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box15 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box16 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box17 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box18 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18]
private noncomputable def box19 : List (Fin 29) := [0,4,7,16,23,24,27]
private noncomputable def box20 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box19,box20]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [0,3,8,11,20,26,28] [1,4,8,11,14,19,27] [0,9,10,14,15,23,27] [3,4,7,10,14,16,22] [3,7,8,10,12,15,19] [2,6,8,11,15,18,20] [1,3,7,11,16,22,25] [2,6,8,10,14,19,24] [2,6,11,12,15,17,19] [1,7,10,12,14,19,24] [0,8,13,16,20,21,24]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box21 : List (Fin 29) := [2,5,8,13,17,19,21]
private noncomputable def pos0 := box21 :: seedPos
private noncomputable def neg0 := box21 :: seedNeg
private noncomputable def mask0 := fullMask 1 box21 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box21 ||| a) seedEq
private noncomputable def box22 : List (Fin 29) := [1,10,12,15,21,25,26]
private noncomputable def box23 : List (Fin 29) := [3,10,11,12,14,26,28]
private noncomputable def box24 : List (Fin 29) := [3,6,11,12,15,25,28]
private noncomputable def box25 : List (Fin 29) := [1,9,11,14,18,24,28]
private noncomputable def box26 : List (Fin 29) := [1,7,10,15,18,26,28]
private noncomputable def box27 : List (Fin 29) := [6,9,11,12,17,20,26]
private noncomputable def leaf1 : SignCertificate.Tree 29 := .leaf [(203,box19),(319,box21),(87,box22),(29,box23),(58,box24),(58,box25),(58,box26),(29,box27)] [] 203
private theorem checked1 : leaf1.checkCount tally 6 376740 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box28 : List (Fin 29) := [0,5,9,14,17,24,28]
private noncomputable def pos2 := box28 :: pos0
private noncomputable def neg2 := box28 :: seedNeg
private noncomputable def mask2 := fullMask 1 box28 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box28 ||| a) eq0
private noncomputable def box29 : List (Fin 29) := [1,4,8,15,19,21,23]
private noncomputable def pos3 := box29 :: pos0
private noncomputable def neg3 := box29 :: neg2
private noncomputable def mask3 := fullMask 1 box29 ||| mask0
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box29 ||| a) eq0
private noncomputable def box30 : List (Fin 29) := [2,7,11,12,18,26,27]
private noncomputable def box31 : List (Fin 29) := [3,6,12,13,16,23,27]
private noncomputable def box32 : List (Fin 29) := [6,9,10,12,18,20,26]
private noncomputable def box33 : List (Fin 29) := [3,7,11,13,18,22,26]
private noncomputable def box34 : List (Fin 29) := [3,8,11,13,18,20,27]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(87,box30),(319,box29),(203,box28),(87,box31),(29,box32),(87,box33),(29,box34)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask0 pos0 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos0 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq0 checked4
private noncomputable def box35 : List (Fin 29) := [1,3,8,12,19,22,26]
private noncomputable def pos5 := box35 :: pos3
private noncomputable def neg5 := box35 :: neg2
private noncomputable def mask5 := fullMask 1 box35 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box35 ||| a) eq3
private noncomputable def box36 : List (Fin 29) := [5,6,9,13,21,23,25]
private noncomputable def box37 : List (Fin 29) := [6,10,11,12,15,20,27]
private noncomputable def box38 : List (Fin 29) := [2,7,11,16,18,21,27]
private noncomputable def box39 : List (Fin 29) := [4,10,11,14,16,21,25]
private noncomputable def box40 : List (Fin 29) := [4,7,11,15,17,21,25]
private noncomputable def box41 : List (Fin 29) := [4,6,7,16,20,21,28]
private noncomputable def box42 : List (Fin 29) := [4,7,11,16,18,20,25]
private noncomputable def box43 : List (Fin 29) := [6,9,11,15,19,21,23]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(58,box19),(29,box36),(116,box37),(667,box35),(145,box38),(522,box28),(58,box39),(58,box40),(58,box41),(87,box42),(58,box43)] [(174,box10)] 406
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box44 : List (Fin 29) := [2,4,7,11,13,20,26]
private noncomputable def pos7 := box44 :: pos5
private noncomputable def neg7 := box44 :: neg2
private noncomputable def mask7 := fullMask 1 box44 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box44 ||| a) eq5
private noncomputable def box45 : List (Fin 29) := [1,7,11,16,19,25,27]
private noncomputable def box46 : List (Fin 29) := [1,6,12,17,21,22,28]
private noncomputable def box47 : List (Fin 29) := [3,10,15,16,19,22,23]
private noncomputable def box48 : List (Fin 29) := [1,10,15,18,22,23,25]
private noncomputable def box49 : List (Fin 29) := [3,8,10,16,19,21,25]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(58,box45),(348,box44),(29,box46),(29,box20),(203,box28),(58,box47),(116,box48),(29,box49)] [(29,box10)] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box50 : List (Fin 29) := [1,4,8,10,12,20,28]
private noncomputable def pos9 := box50 :: pos7
private noncomputable def neg9 := box50 :: neg2
private noncomputable def mask9 := fullMask 1 box50 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box50 ||| a) eq7
private noncomputable def box51 : List (Fin 29) := [3,9,13,14,19,20,25]
private noncomputable def box52 : List (Fin 29) := [3,7,11,18,19,22,24]
private noncomputable def box53 : List (Fin 29) := [2,6,13,17,19,24,25]
private noncomputable def box54 : List (Fin 29) := [3,7,13,16,17,19,27]
private noncomputable def box55 : List (Fin 29) := [2,6,14,16,18,21,27]
private noncomputable def box56 : List (Fin 29) := [3,9,11,15,17,21,25]
private noncomputable def box57 : List (Fin 29) := [3,6,12,15,18,22,25]
private noncomputable def box58 : List (Fin 29) := [6,9,11,13,18,19,25]
private noncomputable def box59 : List (Fin 29) := [3,9,13,15,18,19,26]
private noncomputable def box60 : List (Fin 29) := [2,9,11,14,19,22,26]
private noncomputable def box61 : List (Fin 29) := [2,7,11,16,19,22,26]
private noncomputable def box62 : List (Fin 29) := [2,7,11,14,18,22,27]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(1885,box19),(116,box51),(2900,box50),(1015,box20),(116,box52),(377,box53),(29,box54),(551,box55),(957,box56),(1073,box57),(116,box58),(609,box59),(841,box60),(435,box61),(174,box62)] [(261,box10)] 2639
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box63 : List (Fin 29) := [3,4,8,11,13,18,25]
private noncomputable def pos11 := box63 :: pos9
private noncomputable def neg11 := box63 :: neg2
private noncomputable def mask11 := fullMask 1 box63 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box63 ||| a) eq9
private noncomputable def box64 : List (Fin 29) := [1,6,14,16,20,23,27]
private noncomputable def box65 : List (Fin 29) := [1,7,12,15,20,22,28]
private noncomputable def box66 : List (Fin 29) := [1,10,12,17,19,22,27]
private noncomputable def box67 : List (Fin 29) := [2,9,12,15,18,21,26]
private noncomputable def box68 : List (Fin 29) := [2,9,10,14,20,21,27]
private noncomputable def box69 : List (Fin 29) := [2,7,10,18,19,22,26]
private noncomputable def box70 : List (Fin 29) := [2,6,10,16,20,23,26]
private noncomputable def box71 : List (Fin 29) := [2,6,12,16,19,22,26]
private noncomputable def box72 : List (Fin 29) := [2,9,15,16,21,22,24]
private noncomputable def box73 : List (Fin 29) := [1,7,10,17,20,24,27]
private noncomputable def box74 : List (Fin 29) := [1,7,10,19,21,23,27]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(406,box64),(348,box19),(2784,box63),(928,box65),(29,box66),(58,box67),(638,box20),(638,box68),(1537,box28),(58,box69),(261,box70),(1102,box71),(319,box72),(232,box73),(783,box74)] [(29,box10)] 2436
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box75 : List (Fin 29) := [3,6,10,11,15,19,22]
private noncomputable def pos13 := box75 :: pos11
private noncomputable def neg13 := box75 :: neg2
private noncomputable def mask13 := fullMask 1 box75 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box75 ||| a) eq11
private noncomputable def box76 : List (Fin 29) := [2,4,13,17,21,24,26]
private noncomputable def box77 : List (Fin 29) := [2,8,13,14,20,21,26]
private noncomputable def box78 : List (Fin 29) := [2,8,12,16,18,21,26]
private noncomputable def box79 : List (Fin 29) := [2,8,12,13,20,21,27]
private noncomputable def box80 : List (Fin 29) := [1,7,12,13,18,25,28]
private noncomputable def box81 : List (Fin 29) := [1,8,12,18,20,23,26]
private noncomputable def box82 : List (Fin 29) := [2,9,12,18,19,20,26]
private noncomputable def box83 : List (Fin 29) := [1,9,13,17,18,25,26]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(319,box19),(464,box75),(29,box76),(87,box77),(29,box20),(377,box28),(116,box78),(145,box79),(29,box80),(58,box81),(29,box82),(58,box83)] [(58,box8)] 406
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box84 : List (Fin 29) := [1,4,6,10,19,23,26]
private noncomputable def pos15 := box84 :: pos13
private noncomputable def neg15 := box84 :: neg2
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [2,5,8,13,17,19,21] [1,4,8,15,19,21,23] [1,3,8,12,19,22,26] [2,4,7,11,13,20,26] [1,4,8,10,12,20,28] [3,4,8,11,13,18,25] [3,6,10,11,15,19,22] [1,4,6,10,19,23,26]
private theorem cached15 : fullMask 1 box84 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box84 ||| a) eq13).trans cached15
private noncomputable def box85 : List (Fin 29) := [3,8,11,13,18,22,25]
private noncomputable def box86 : List (Fin 29) := [2,8,12,14,17,21,27]
private noncomputable def box87 : List (Fin 29) := [2,9,12,14,19,22,25]
private noncomputable def box88 : List (Fin 29) := [3,7,11,14,16,22,26]
private noncomputable def box89 : List (Fin 29) := [3,7,11,13,18,20,27]
private noncomputable def box90 : List (Fin 29) := [7,11,12,16,18,20,22]
private noncomputable def box91 : List (Fin 29) := [2,8,13,16,20,21,25]
private noncomputable def box92 : List (Fin 29) := [2,6,12,15,18,21,27]
private noncomputable def box93 : List (Fin 29) := [3,8,12,13,20,21,25]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(58,box85),(203,box84),(29,box86),(203,box28),(29,box87),(87,box88),(29,box89),(29,box90),(87,box91),(58,box92),(29,box93)] [] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box94 : List (Fin 29) := [0,6,12,19,20,22,25]
private noncomputable def pos17 := box94 :: pos15
private noncomputable def neg17 := box94 :: neg2
private noncomputable def mask17 := fullMask 1 box94 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box94 ||| a) eq15
private noncomputable def box95 : List (Fin 29) := [1,6,9,12,15,20,26]
private noncomputable def pos18 := box95 :: pos15
private noncomputable def neg18 := box95 :: neg17
private noncomputable def mask18 := fullMask 1 box95 ||| mask15
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box95 ||| a) eq15
private noncomputable def box96 : List (Fin 29) := [4,7,11,13,18,23,24]
private noncomputable def box97 : List (Fin 29) := [2,5,11,14,19,21,28]
private noncomputable def box98 : List (Fin 29) := [2,5,11,16,18,22,27]
private noncomputable def box99 : List (Fin 29) := [3,4,10,16,18,22,28]
private noncomputable def box100 : List (Fin 29) := [3,4,8,17,19,23,28]
private noncomputable def box101 : List (Fin 29) := [2,8,11,18,20,21,25]
private noncomputable def box102 : List (Fin 29) := [2,8,14,17,18,21,25]
private noncomputable def box103 : List (Fin 29) := [3,7,12,14,18,21,25]
private noncomputable def box104 : List (Fin 29) := [3,5,11,14,17,22,27]
private noncomputable def box105 : List (Fin 29) := [3,8,11,13,17,23,25]
private noncomputable def box106 : List (Fin 29) := [3,8,10,13,19,22,25]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(203,box19),(464,box95),(58,box96),(116,box97),(116,box98),(145,box28),(58,box99),(87,box100),(29,box101),(58,box94),(87,box102),(29,box103),(29,box104),(58,box105),(145,box106)] [] 406
private theorem checked19 : leaf19.checkCount tally 6 376740 mask15 pos15 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos15 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq15 checked19
private noncomputable def box107 : List (Fin 29) := [1,3,5,11,15,24,28]
private noncomputable def pos20 := box107 :: pos18
private noncomputable def neg20 := box107 :: neg17
private noncomputable def mask20 := fullMask 1 box107 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box107 ||| a) eq18
private noncomputable def box108 : List (Fin 29) := [2,6,8,17,19,23,27]
private noncomputable def box109 : List (Fin 29) := [7,9,13,14,18,19,23]
private noncomputable def box110 : List (Fin 29) := [2,9,12,15,17,21,26]
private noncomputable def box111 : List (Fin 29) := [4,8,10,13,17,21,25]
private noncomputable def box112 : List (Fin 29) := [4,7,10,13,18,20,26]
private noncomputable def box113 : List (Fin 29) := [2,8,10,14,18,21,27]
private noncomputable def box114 : List (Fin 29) := [6,9,10,16,17,21,23]
private noncomputable def box115 : List (Fin 29) := [4,8,9,13,16,22,26]
private noncomputable def box116 : List (Fin 29) := [3,6,9,14,17,22,27]
private noncomputable def box117 : List (Fin 29) := [2,7,9,14,19,22,27]
private noncomputable def box118 : List (Fin 29) := [2,7,10,14,17,23,27]
private noncomputable def box119 : List (Fin 29) := [7,8,12,14,17,20,23]
private noncomputable def box120 : List (Fin 29) := [2,7,12,14,17,23,26]
private noncomputable def box121 : List (Fin 29) := [6,9,13,15,17,19,23]
private noncomputable def box122 : List (Fin 29) := [4,8,10,15,17,19,26]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(348,box108),(1392,box19),(4466,box107),(957,box109),(2813,box94),(1392,box110),(261,box111),(1247,box112),(2262,box113),(493,box114),(1044,box115),(377,box116),(29,box117),(58,box118),(406,box119),(377,box120),(261,box20),(174,box121),(145,box122)] [] 4466
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box123 : List (Fin 29) := [1,4,7,10,19,22,27]
private noncomputable def pos22 := box123 :: pos20
private noncomputable def neg22 := box123 :: neg17
private noncomputable def mask22 := fullMask 1 box123 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box123 ||| a) eq20
private noncomputable def box124 : List (Fin 29) := [2,5,13,16,20,23,25]
private noncomputable def box125 : List (Fin 29) := [7,10,11,14,16,18,25]
private noncomputable def box126 : List (Fin 29) := [2,8,10,13,17,21,28]
private noncomputable def box127 : List (Fin 29) := [3,7,12,15,17,21,25]
private noncomputable def box128 : List (Fin 29) := [3,12,13,15,18,21,23]
private noncomputable def box129 : List (Fin 29) := [3,9,11,13,16,23,25]
private noncomputable def box130 : List (Fin 29) := [2,10,13,16,17,20,26]
private noncomputable def box131 : List (Fin 29) := [3,8,12,15,16,20,26]
private noncomputable def box132 : List (Fin 29) := [2,6,11,15,18,23,26]
private noncomputable def box133 : List (Fin 29) := [2,8,11,13,18,23,26]
private noncomputable def box134 : List (Fin 29) := [6,8,11,12,16,21,25]
private noncomputable def box135 : List (Fin 29) := [6,9,10,13,16,21,24]
private noncomputable def box136 : List (Fin 29) := [2,7,11,15,19,21,26]
private noncomputable def box137 : List (Fin 29) := [3,8,11,13,19,21,25]
private noncomputable def box138 : List (Fin 29) := [2,6,13,16,19,21,26]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(377,box124),(29,box125),(29,box126),(1624,box123),(377,box127),(29,box20),(1595,box28),(203,box128),(116,box129),(87,box130),(377,box131),(870,box132),(29,box133),(174,box134),(29,box135),(58,box136),(551,box137),(174,box138)] [] 1624
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box139 : List (Fin 29) := [1,8,11,13,16,20,23]
private noncomputable def pos24 := box139 :: pos22
private noncomputable def neg24 := box139 :: neg17
private noncomputable def mask24 := fullMask 1 box139 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box139 ||| a) eq22
private noncomputable def box140 : List (Fin 29) := [3,7,9,14,17,22,26]
private noncomputable def box141 : List (Fin 29) := [3,5,10,15,18,21,27]
private noncomputable def box142 : List (Fin 29) := [4,6,9,12,19,22,26]
private noncomputable def box143 : List (Fin 29) := [3,6,10,15,18,21,26]
private noncomputable def box144 : List (Fin 29) := [2,6,10,13,19,21,28]
private noncomputable def box145 : List (Fin 29) := [2,5,6,15,21,26,28]
private noncomputable def box146 : List (Fin 29) := [3,6,10,14,19,21,26]
private noncomputable def box147 : List (Fin 29) := [2,4,12,18,19,21,28]
private noncomputable def box148 : List (Fin 29) := [2,4,14,19,21,22,26]
private noncomputable def box149 : List (Fin 29) := [2,4,8,14,20,25,28]
private noncomputable def box150 : List (Fin 29) := [2,4,8,15,22,26,27]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(870,box19),(406,box140),(2262,box139),(609,box141),(232,box142),(551,box143),(406,box144),(58,box145),(58,box146),(667,box94),(957,box28),(87,box147),(174,box148),(116,box149),(145,box150)] [(870,box0)] 1624
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box151 : List (Fin 29) := [3,5,6,8,12,17,27]
private noncomputable def pos26 := box151 :: pos24
private noncomputable def neg26 := box151 :: neg17
private noncomputable def mask26 := fullMask 1 box151 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box151 ||| a) eq24
private noncomputable def box152 : List (Fin 29) := [2,10,13,14,16,22,26]
private noncomputable def box153 : List (Fin 29) := [1,8,11,15,21,24,26]
private noncomputable def box154 : List (Fin 29) := [1,4,11,18,21,23,28]
private noncomputable def box155 : List (Fin 29) := [2,10,11,14,16,23,26]
private noncomputable def box156 : List (Fin 29) := [1,10,14,16,20,23,25]
private noncomputable def box157 : List (Fin 29) := [2,4,10,15,18,23,28]
private noncomputable def box158 : List (Fin 29) := [1,4,13,15,19,25,28]
private noncomputable def box159 : List (Fin 29) := [4,9,11,15,18,19,24]
private noncomputable def box160 : List (Fin 29) := [2,9,10,16,18,21,26]
private noncomputable def box161 : List (Fin 29) := [2,9,13,16,20,21,24]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(29,box28),(29,box19),(145,box94),(203,box151),(58,box152),(87,box153),(58,box154),(29,box155),(29,box156),(58,box157),(29,box158),(29,box159),(29,box160),(29,box161)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box162 : List (Fin 29) := [3,8,11,13,15,18,21]
private noncomputable def pos28 := box162 :: pos26
private noncomputable def neg28 := box162 :: neg17
private noncomputable def mask28 := fullMask 1 box162 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box162 ||| a) eq26
private noncomputable def box163 : List (Fin 29) := [2,5,10,15,20,23,26]
private noncomputable def box164 : List (Fin 29) := [2,5,10,14,20,22,27]
private noncomputable def box165 : List (Fin 29) := [2,4,9,12,20,25,28]
private noncomputable def box166 : List (Fin 29) := [2,7,10,13,18,24,26]
private noncomputable def box167 : List (Fin 29) := [1,7,10,17,20,25,26]
private noncomputable def box168 : List (Fin 29) := [2,8,10,12,19,22,27]
private noncomputable def box169 : List (Fin 29) := [2,6,9,16,21,22,26]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(58,box163),(29,box164),(232,box162),(29,box165),(174,box28),(116,box94),(145,box19),(29,box166),(29,box167),(29,box168),(29,box169)] [(58,box0)] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box170 : List (Fin 29) := [1,2,7,19,21,23,25]
private noncomputable def pos30 := box170 :: pos28
private noncomputable def neg30 := box170 :: neg17
private noncomputable def mask30 := fullMask 1 box170 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box170 ||| a) eq28
private noncomputable def box171 : List (Fin 29) := [3,8,11,15,16,20,26]
private noncomputable def box172 : List (Fin 29) := [3,8,10,13,15,20,28]
private noncomputable def box173 : List (Fin 29) := [4,8,9,12,15,21,27]
private noncomputable def box174 : List (Fin 29) := [2,9,11,13,16,22,27]
private noncomputable def box175 : List (Fin 29) := [3,6,10,13,16,22,27]
private noncomputable def box176 : List (Fin 29) := [4,6,9,13,15,22,27]
private noncomputable def box177 : List (Fin 29) := [4,6,9,12,18,20,27]
private noncomputable def box178 : List (Fin 29) := [3,6,11,12,18,22,26]
private noncomputable def box179 : List (Fin 29) := [4,7,10,13,15,22,26]
private noncomputable def box180 : List (Fin 29) := [4,8,12,13,16,18,27]
private noncomputable def box181 : List (Fin 29) := [4,8,12,13,18,20,24]
private noncomputable def box182 : List (Fin 29) := [5,10,13,14,18,20,22]
private noncomputable def box183 : List (Fin 29) := [1,10,12,15,20,22,26]
private noncomputable def box184 : List (Fin 29) := [6,10,11,14,16,20,23]
private noncomputable def box185 : List (Fin 29) := [8,10,11,15,17,20,22]
private noncomputable def box186 : List (Fin 29) := [3,9,10,13,18,20,26]
private noncomputable def box187 : List (Fin 29) := [4,9,11,13,16,20,25]
private noncomputable def box188 : List (Fin 29) := [5,8,11,15,17,20,23]
private noncomputable def box189 : List (Fin 29) := [1,10,11,16,18,22,27]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(667,box171),(58,box172),(1363,box170),(1363,box28),(58,box173),(58,box174),(145,box175),(406,box176),(290,box177),(493,box178),(116,box179),(58,box94),(435,box180),(58,box181),(29,box182),(29,box183),(29,box184),(58,box185),(58,box186),(58,box187),(29,box188),(29,box189)] [] 1421
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box190 : List (Fin 29) := [2,4,6,13,20,21,25]
private noncomputable def pos32 := box190 :: pos30
private noncomputable def neg32 := box190 :: neg17
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask15 [1,6,9,12,15,20,26] [1,3,5,11,15,24,28] [1,4,7,10,19,22,27] [1,8,11,13,16,20,23] [3,5,6,8,12,17,27] [3,8,11,13,15,18,21] [1,2,7,19,21,23,25] [2,4,6,13,20,21,25]
private theorem cached32 : fullMask 1 box190 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box190 ||| a) eq30).trans cached32
private noncomputable def box191 : List (Fin 29) := [1,7,11,16,19,22,27]
private noncomputable def box192 : List (Fin 29) := [3,7,12,15,17,19,26]
private noncomputable def box193 : List (Fin 29) := [3,7,11,15,16,19,27]
private noncomputable def box194 : List (Fin 29) := [3,7,10,12,16,23,26]
private noncomputable def box195 : List (Fin 29) := [7,10,11,14,15,21,23]
private noncomputable def box196 : List (Fin 29) := [1,8,12,14,18,23,27]
private noncomputable def box197 : List (Fin 29) := [1,10,14,15,18,22,26]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(203,box28),(203,box190),(145,box191),(29,box192),(29,box193),(145,box194),(29,box195),(29,box196),(29,box197)] [] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box198 : List (Fin 29) := [1,7,10,13,16,21,26]
private noncomputable def pos34 := box198 :: pos32
private noncomputable def neg34 := box198 :: neg17
private noncomputable def mask34 := fullMask 1 box198 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box198 ||| a) eq32
private noncomputable def box199 : List (Fin 29) := [3,7,9,12,19,23,25]
private noncomputable def box200 : List (Fin 29) := [4,6,8,11,17,20,28]
private noncomputable def box201 : List (Fin 29) := [4,6,8,12,15,21,28]
private noncomputable def box202 : List (Fin 29) := [3,5,11,14,18,22,25]
private noncomputable def box203 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box204 : List (Fin 29) := [2,3,11,15,19,23,28]
private noncomputable def box205 : List (Fin 29) := [2,9,12,15,18,20,25]
private noncomputable def box206 : List (Fin 29) := [2,4,9,14,19,25,27]
private noncomputable def box207 : List (Fin 29) := [4,7,8,12,15,22,27]
private noncomputable def box208 : List (Fin 29) := [2,6,8,13,19,23,27]
private noncomputable def box209 : List (Fin 29) := [3,5,9,12,18,22,27]
private noncomputable def box210 : List (Fin 29) := [3,6,8,15,19,20,27]
private noncomputable def box211 : List (Fin 29) := [4,6,11,15,18,20,24]
private noncomputable def box212 : List (Fin 29) := [2,8,12,14,19,21,25]
private noncomputable def box213 : List (Fin 29) := [2,4,8,17,20,22,28]
private noncomputable def box214 : List (Fin 29) := [2,4,10,14,20,23,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(551,box19),(319,box94),(638,box28),(29,box199),(116,box200),(58,box201),(1421,box198),(377,box202),(319,box203),(406,box204),(319,box205),(29,box206),(116,box207),(87,box208),(406,box209),(203,box210),(319,box211),(29,box212),(203,box213),(29,box214)] [(87,box0)] 1421
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box215 : List (Fin 29) := [1,3,11,15,19,23,27]
private noncomputable def pos36 := box215 :: pos34
private noncomputable def neg36 := box215 :: neg17
private noncomputable def mask36 := fullMask 1 box215 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box215 ||| a) eq34
private noncomputable def box216 : List (Fin 29) := [3,7,10,13,17,22,25]
private noncomputable def box217 : List (Fin 29) := [2,8,11,16,18,22,24]
private noncomputable def box218 : List (Fin 29) := [2,8,10,13,17,21,27]
private noncomputable def box219 : List (Fin 29) := [2,8,13,14,18,22,24]
private noncomputable def box220 : List (Fin 29) := [4,6,10,13,15,21,26]
private noncomputable def box221 : List (Fin 29) := [2,7,11,14,18,21,26]
private noncomputable def box222 : List (Fin 29) := [4,7,10,12,17,20,25]
private noncomputable def box223 : List (Fin 29) := [2,8,10,12,20,22,26]
private noncomputable def box224 : List (Fin 29) := [2,6,8,12,18,22,28]
private noncomputable def box225 : List (Fin 29) := [4,7,8,13,16,21,26]
private noncomputable def box226 : List (Fin 29) := [2,6,10,15,20,22,25]
private noncomputable def box227 : List (Fin 29) := [2,6,10,13,18,23,26]
private noncomputable def box228 : List (Fin 29) := [2,5,10,13,18,25,26]
private noncomputable def box229 : List (Fin 29) := [2,5,10,18,20,22,25]
private noncomputable def box230 : List (Fin 29) := [2,5,10,14,21,22,26]
private noncomputable def box231 : List (Fin 29) := [5,7,10,12,16,21,24]
private noncomputable def box232 : List (Fin 29) := [2,7,10,14,17,22,26]
private noncomputable def box233 : List (Fin 29) := [4,6,9,13,17,21,25]
private noncomputable def box234 : List (Fin 29) := [1,10,12,15,18,22,26]
private noncomputable def box235 : List (Fin 29) := [2,8,12,16,18,20,25]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(812,box94),(2639,box28),(58,box216),(87,box217),(58,box218),(87,box219),(348,box220),(29,box221),(3393,box215),(580,box222),(232,box223),(812,box224),(1711,box225),(406,box226),(261,box227),(116,box228),(203,box229),(58,box230),(435,box231),(638,box232),(812,box233),(58,box234),(464,box235)] [] 3451
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box236 : List (Fin 29) := [1,8,13,17,20,22,24]
private noncomputable def box237 : List (Fin 29) := [1,8,13,16,18,21,26]
private noncomputable def box238 : List (Fin 29) := [1,8,13,15,20,21,26]
private noncomputable def box239 : List (Fin 29) := [2,7,11,12,18,21,26]
private noncomputable def box240 : List (Fin 29) := [4,7,8,11,17,21,25]
private noncomputable def box241 : List (Fin 29) := [3,4,10,13,19,22,26]
private noncomputable def box242 : List (Fin 29) := [2,6,11,13,15,22,27]
private noncomputable def box243 : List (Fin 29) := [1,7,11,15,21,23,25]
private noncomputable def box244 : List (Fin 29) := [1,6,9,12,19,23,28]
private noncomputable def box245 : List (Fin 29) := [1,6,10,12,18,23,28]
private noncomputable def box246 : List (Fin 29) := [2,7,10,15,19,20,25]
private noncomputable def box247 : List (Fin 29) := [2,6,9,14,17,20,27]
private noncomputable def box248 : List (Fin 29) := [3,6,10,11,16,20,27]
private noncomputable def box249 : List (Fin 29) := [3,6,10,12,16,19,27]
private noncomputable def box250 : List (Fin 29) := [3,5,8,12,16,22,27]
private noncomputable def box251 : List (Fin 29) := [4,7,8,12,15,20,26]
private noncomputable def box252 : List (Fin 29) := [3,4,8,12,18,23,27]
private noncomputable def box253 : List (Fin 29) := [2,4,8,14,16,23,28]
private noncomputable def box254 : List (Fin 29) := [2,6,10,15,19,22,24]
private noncomputable def box255 : List (Fin 29) := [4,6,10,12,15,20,25]
private noncomputable def box256 : List (Fin 29) := [3,5,12,15,18,20,24]
private noncomputable def box257 : List (Fin 29) := [2,6,11,13,18,22,25]
private noncomputable def box258 : List (Fin 29) := [2,4,11,18,20,22,25]
private noncomputable def box259 : List (Fin 29) := [2,5,11,16,18,20,26]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(145,box236),(12702,box237),(1885,box238),(4147,box239),(24012,box28),(2813,box240),(13427,box241),(3625,box242),(4843,box94),(12354,box243),(2958,box244),(3857,box245),(9193,box246),(6931,box247),(4408,box248),(957,box249),(6322,box250),(348,box251),(6612,box252),(3074,box253),(5046,box19),(2523,box254),(1682,box255),(2175,box256),(2117,box257),(899,box258),(1392,box259)] [] 33901
private theorem checked38 : leaf38.checkCount tally 6 376740 mask36 pos36 neg17 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq36 checked38
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg17 := SignCertificate.splitExcludes box215 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg17 := SignCertificate.splitExcludes box198 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg17 := SignCertificate.splitExcludes box190 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg17 := SignCertificate.splitExcludes box170 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg17 := SignCertificate.splitExcludes box162 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg17 := SignCertificate.splitExcludes box151 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg17 := SignCertificate.splitExcludes box139 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg17 := SignCertificate.splitExcludes box123 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg17 := SignCertificate.splitExcludes box107 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.splitExcludes box95 (by decide) ok20 ok19
private noncomputable def box260 : List (Fin 29) := [1,3,6,12,19,20,28]
private noncomputable def pos39 := box260 :: pos17
private noncomputable def neg39 := box260 :: neg2
private noncomputable def mask39 := fullMask 1 box260 ||| mask17
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box260 ||| a) eq17
private noncomputable def box261 : List (Fin 29) := [5,9,11,12,17,20,25]
private noncomputable def box262 : List (Fin 29) := [4,8,11,14,15,22,25]
private noncomputable def box263 : List (Fin 29) := [2,8,10,14,18,22,26]
private noncomputable def box264 : List (Fin 29) := [2,8,11,16,18,22,25]
private noncomputable def box265 : List (Fin 29) := [3,9,11,15,18,21,24]
private noncomputable def box266 : List (Fin 29) := [2,8,10,15,17,21,27]
private noncomputable def box267 : List (Fin 29) := [3,8,11,13,15,21,27]
private noncomputable def box268 : List (Fin 29) := [2,7,11,13,17,25,26]
private noncomputable def box269 : List (Fin 29) := [7,10,11,14,15,18,26]
private noncomputable def box270 : List (Fin 29) := [5,7,10,13,15,21,26]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(319,box19),(145,box261),(87,box262),(406,box260),(87,box20),(87,box28),(232,box263),(87,box264),(58,box265),(58,box266),(29,box267),(29,box268),(29,box269),(116,box270)] [(87,box10)] 406
private theorem checked40 : leaf40.checkCount tally 6 376740 mask17 pos17 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos17 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq17 checked40
private noncomputable def box271 : List (Fin 29) := [1,7,11,15,18,20,22]
private noncomputable def pos41 := box271 :: pos39
private noncomputable def neg41 := box271 :: neg2
private noncomputable def mask41 := fullMask 1 box271 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box271 ||| a) eq39
private noncomputable def box272 : List (Fin 29) := [4,6,10,12,19,21,26]
private noncomputable def box273 : List (Fin 29) := [3,4,10,13,19,25,27]
private noncomputable def box274 : List (Fin 29) := [2,4,9,13,19,25,28]
private noncomputable def box275 : List (Fin 29) := [3,6,10,13,16,25,26]
private noncomputable def box276 : List (Fin 29) := [2,6,12,14,21,23,25]
private noncomputable def box277 : List (Fin 29) := [2,8,10,13,19,21,27]
private noncomputable def box278 : List (Fin 29) := [2,6,9,13,19,23,27]
private noncomputable def box279 : List (Fin 29) := [3,5,10,13,20,21,27]
private noncomputable def box280 : List (Fin 29) := [3,6,10,12,19,23,26]
private noncomputable def box281 : List (Fin 29) := [2,6,11,12,21,25,26]
private noncomputable def box282 : List (Fin 29) := [3,6,11,14,17,21,26]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(116,box19),(261,box271),(29,box272),(174,box28),(29,box273),(29,box274),(58,box275),(29,box276),(29,box277),(29,box278),(29,box279),(58,box280),(29,box281),(29,box282)] [(58,box94),(29,box8)] 203
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box283 : List (Fin 29) := [2,6,8,10,15,21,25]
private noncomputable def pos43 := box283 :: pos41
private noncomputable def neg43 := box283 :: neg2
private noncomputable def mask43 := fullMask 1 box283 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box283 ||| a) eq41
private noncomputable def box284 : List (Fin 29) := [1,7,12,14,19,22,28]
private noncomputable def box285 : List (Fin 29) := [3,5,12,14,18,20,27]
private noncomputable def box286 : List (Fin 29) := [1,9,13,17,19,22,26]
private noncomputable def box287 : List (Fin 29) := [1,5,12,15,19,23,28]
private noncomputable def box288 : List (Fin 29) := [3,4,12,16,18,23,26]
private noncomputable def box289 : List (Fin 29) := [3,4,11,14,19,22,27]
private noncomputable def box290 : List (Fin 29) := [3,7,11,13,18,20,26]
private noncomputable def box291 : List (Fin 29) := [1,9,11,16,19,22,27]
private noncomputable def box292 : List (Fin 29) := [1,10,12,17,19,20,28]
private noncomputable def box293 : List (Fin 29) := [1,4,11,16,20,24,28]
private noncomputable def box294 : List (Fin 29) := [4,9,12,13,18,22,23]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(87,box28),(87,box19),(29,box20),(203,box283),(29,box284),(58,box285),(58,box286),(29,box287),(29,box288),(29,box289),(87,box290),(29,box291),(29,box292),(29,box293),(29,box294)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box295 : List (Fin 29) := [1,3,6,9,15,25,28]
private noncomputable def pos45 := box295 :: pos43
private noncomputable def neg45 := box295 :: neg2
private noncomputable def mask45 := fullMask 1 box295 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box295 ||| a) eq43
private noncomputable def box296 : List (Fin 29) := [2,7,12,14,19,21,26]
private noncomputable def box297 : List (Fin 29) := [2,8,10,12,18,22,27]
private noncomputable def box298 : List (Fin 29) := [5,8,11,13,16,18,26]
private noncomputable def box299 : List (Fin 29) := [4,9,11,13,17,19,25]
private noncomputable def box300 : List (Fin 29) := [3,8,10,15,19,21,24]
private noncomputable def box301 : List (Fin 29) := [4,7,12,14,17,20,24]
private noncomputable def box302 : List (Fin 29) := [4,8,13,14,18,20,23]
private noncomputable def box303 : List (Fin 29) := [4,11,12,16,19,20,22]
private noncomputable def box304 : List (Fin 29) := [1,10,14,18,19,20,27]
private noncomputable def box305 : List (Fin 29) := [8,10,11,16,18,19,22]
private noncomputable def box306 : List (Fin 29) := [6,8,11,16,19,20,22]
private noncomputable def box307 : List (Fin 29) := [2,7,11,14,19,20,27]
private noncomputable def box308 : List (Fin 29) := [2,8,11,17,18,20,26]
private noncomputable def box309 : List (Fin 29) := [4,8,10,13,17,22,24]
private noncomputable def box310 : List (Fin 29) := [2,6,11,14,19,22,26]
private noncomputable def box311 : List (Fin 29) := [4,8,11,13,16,22,24]
private noncomputable def box312 : List (Fin 29) := [4,9,11,12,18,21,24]
private noncomputable def box313 : List (Fin 29) := [2,10,12,16,19,21,24]
private noncomputable def box314 : List (Fin 29) := [2,8,10,15,18,21,26]
private noncomputable def box315 : List (Fin 29) := [5,10,12,14,18,20,22]
private noncomputable def box316 : List (Fin 29) := [5,8,11,16,19,21,22]
private noncomputable def box317 : List (Fin 29) := [4,8,11,15,16,20,24]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(1363,box296),(3886,box19),(9889,box295),(2697,box297),(1073,box298),(464,box299),(6003,box20),(464,box300),(1798,box301),(464,box302),(1073,box303),(464,box304),(957,box305),(58,box306),(3306,box307),(1044,box308),(1421,box309),(406,box310),(928,box311),(464,box28),(261,box312),(1073,box313),(464,box314),(2088,box315),(725,box316),(58,box317)] [] 10353
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box318 : List (Fin 29) := [1,7,9,12,16,18,27]
private noncomputable def pos47 := box318 :: pos45
private noncomputable def neg47 := box318 :: neg2
private noncomputable def mask47 := fullMask 1 box318 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box318 ||| a) eq45
private noncomputable def box319 : List (Fin 29) := [2,4,11,15,22,23,26]
private noncomputable def box320 : List (Fin 29) := [3,6,11,13,19,22,25]
private noncomputable def box321 : List (Fin 29) := [3,6,10,15,19,21,25]
private noncomputable def box322 : List (Fin 29) := [2,4,8,15,20,23,28]
private noncomputable def box323 : List (Fin 29) := [2,6,11,15,19,21,26]
private noncomputable def box324 : List (Fin 29) := [3,7,8,13,19,22,26]
private noncomputable def box325 : List (Fin 29) := [2,7,11,14,20,22,25]
private noncomputable def box326 : List (Fin 29) := [2,4,13,14,20,24,26]
private noncomputable def box327 : List (Fin 29) := [4,8,10,14,19,21,23]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(203,box318),(145,box28),(58,box20),(58,box319),(87,box320),(87,box321),(29,box19),(58,box322),(29,box323),(29,box324),(29,box325),(29,box326),(29,box327)] [(29,box8)] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box328 : List (Fin 29) := [1,4,6,15,20,22,27]
private noncomputable def pos49 := box328 :: pos47
private noncomputable def neg49 := box328 :: neg2
private noncomputable def mask49 := fullMask 1 box328 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box328 ||| a) eq47
private noncomputable def box329 : List (Fin 29) := [3,8,12,13,17,19,26]
private noncomputable def box330 : List (Fin 29) := [2,9,10,11,19,21,28]
private noncomputable def box331 : List (Fin 29) := [3,7,10,12,18,23,25]
private noncomputable def box332 : List (Fin 29) := [2,9,10,13,19,23,25]
private noncomputable def box333 : List (Fin 29) := [2,7,10,13,19,22,26]
private noncomputable def box334 : List (Fin 29) := [7,9,11,13,16,19,23]
private noncomputable def box335 : List (Fin 29) := [7,8,10,13,16,19,24]
private noncomputable def box336 : List (Fin 29) := [3,8,11,13,19,21,24]
private noncomputable def box337 : List (Fin 29) := [3,7,11,15,16,21,25]
private noncomputable def box338 : List (Fin 29) := [3,8,10,13,16,21,26]
private noncomputable def box339 : List (Fin 29) := [3,8,10,13,17,21,25]
private noncomputable def box340 : List (Fin 29) := [2,8,11,12,16,21,28]
private noncomputable def box341 : List (Fin 29) := [2,8,11,12,18,23,26]
private noncomputable def box342 : List (Fin 29) := [1,7,11,16,19,24,26]
private noncomputable def box343 : List (Fin 29) := [2,10,11,16,19,20,25]
private noncomputable def box344 : List (Fin 29) := [5,8,11,12,16,19,25]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(87,box19),(1044,box329),(3973,box328),(261,box330),(493,box212),(3509,box28),(1015,box331),(609,box332),(725,box333),(464,box20),(551,box221),(203,box334),(203,box335),(174,box336),(1189,box337),(145,box338),(493,box339),(290,box340),(1044,box341),(87,box342),(87,box343),(174,box344)] [] 4060
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box345 : List (Fin 29) := [1,3,10,13,18,22,28]
private noncomputable def pos51 := box345 :: pos49
private noncomputable def neg51 := box345 :: neg2
private noncomputable def mask51 : Nat := unionDigits% 29 1 1 mask15 [0,6,12,19,20,22,25] [1,3,6,12,19,20,28] [1,7,11,15,18,20,22] [2,6,8,10,15,21,25] [1,3,6,9,15,25,28] [1,7,9,12,16,18,27] [1,4,6,15,20,22,27] [1,3,10,13,18,22,28]
private theorem cached51 : fullMask 1 box345 ||| mask49 = mask51 := by decide +kernel
private theorem eq51 : fullUnion 1 pos51 = mask51 := (congrArg (fun a => fullMask 1 box345 ||| a) eq49).trans cached51
private noncomputable def box346 : List (Fin 29) := [6,9,12,14,17,20,21]
private noncomputable def box347 : List (Fin 29) := [5,7,9,12,15,20,26]
private noncomputable def box348 : List (Fin 29) := [4,8,11,12,15,19,26]
private noncomputable def box349 : List (Fin 29) := [5,6,9,13,17,20,25]
private noncomputable def box350 : List (Fin 29) := [2,8,12,15,17,21,25]
private noncomputable def box351 : List (Fin 29) := [2,6,11,14,19,21,26]
private noncomputable def box352 : List (Fin 29) := [2,7,11,15,19,21,25]
private noncomputable def box353 : List (Fin 29) := [2,9,12,16,17,20,25]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(29,box346),(203,box19),(203,box345),(58,box347),(58,box348),(87,box349),(29,box350),(87,box351),(58,box352),(29,box353)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box354 : List (Fin 29) := [2,5,9,14,18,20,25]
private noncomputable def pos53 := box354 :: pos51
private noncomputable def neg53 := box354 :: neg2
private noncomputable def mask53 := fullMask 1 box354 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box354 ||| a) eq51
private noncomputable def box355 : List (Fin 29) := [1,5,11,12,19,25,28]
private noncomputable def box356 : List (Fin 29) := [3,10,11,13,17,21,23]
private noncomputable def box357 : List (Fin 29) := [3,7,10,12,15,22,26]
private noncomputable def box358 : List (Fin 29) := [3,6,9,12,17,22,26]
private noncomputable def box359 : List (Fin 29) := [3,7,10,12,17,20,26]
private noncomputable def box360 : List (Fin 29) := [3,7,11,13,16,19,26]
private noncomputable def box361 : List (Fin 29) := [3,7,8,12,17,22,26]
private noncomputable def box362 : List (Fin 29) := [2,8,10,13,17,21,26]
private noncomputable def box363 : List (Fin 29) := [1,4,11,16,20,23,28]
private noncomputable def box364 : List (Fin 29) := [1,8,12,13,18,22,28]
private noncomputable def box365 : List (Fin 29) := [1,6,12,15,19,21,28]
private noncomputable def box366 : List (Fin 29) := [1,10,11,17,18,22,26]
private noncomputable def box367 : List (Fin 29) := [3,8,10,11,17,21,26]
private noncomputable def box368 : List (Fin 29) := [1,8,11,15,19,22,27]
private noncomputable def box369 : List (Fin 29) := [3,6,10,13,16,21,26]
private noncomputable def box370 : List (Fin 29) := [3,6,12,13,18,20,25]
private noncomputable def box371 : List (Fin 29) := [3,6,10,13,18,21,25]
private noncomputable def box372 : List (Fin 29) := [3,6,11,13,15,22,26]
private noncomputable def box373 : List (Fin 29) := [4,8,10,12,17,21,23]
private noncomputable def box374 : List (Fin 29) := [2,4,10,13,19,22,28]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(29,box355),(174,box28),(435,box19),(493,box354),(29,box356),(29,box357),(29,box358),(29,box359),(58,box360),(58,box361),(87,box362),(58,box363),(116,box364),(203,box365),(29,box366),(87,box367),(174,box368),(58,box369),(29,box370),(58,box371),(145,box372),(87,box373),(29,box374)] [] 609
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box375 : List (Fin 29) := [1,8,12,15,17,22,26]
private noncomputable def box376 : List (Fin 29) := [1,8,12,14,18,22,26]
private noncomputable def box377 : List (Fin 29) := [1,8,11,16,20,22,25]
private noncomputable def box378 : List (Fin 29) := [2,7,10,13,17,20,27]
private noncomputable def box379 : List (Fin 29) := [2,4,6,11,20,25,28]
private noncomputable def box380 : List (Fin 29) := [4,8,11,12,15,18,24]
private noncomputable def box381 : List (Fin 29) := [2,3,11,16,21,23,26]
private noncomputable def box382 : List (Fin 29) := [2,3,9,15,19,23,28]
private noncomputable def box383 : List (Fin 29) := [2,3,9,16,18,23,28]
private noncomputable def box384 : List (Fin 29) := [4,10,12,14,15,20,21]
private noncomputable def box385 : List (Fin 29) := [3,9,13,15,18,20,21]
private noncomputable def box386 : List (Fin 29) := [4,7,9,10,18,21,25]
private noncomputable def box387 : List (Fin 29) := [4,8,10,14,18,20,21]
private noncomputable def box388 : List (Fin 29) := [3,5,7,13,15,23,27]
private noncomputable def box389 : List (Fin 29) := [3,6,10,13,15,19,27]
private noncomputable def box390 : List (Fin 29) := [1,6,10,15,18,23,27]
private noncomputable def box391 : List (Fin 29) := [1,3,11,18,19,25,27]
private noncomputable def box392 : List (Fin 29) := [1,6,11,15,19,23,26]
private noncomputable def box393 : List (Fin 29) := [2,7,12,13,19,21,25]
private noncomputable def box394 : List (Fin 29) := [2,6,7,12,17,22,28]
private noncomputable def box395 : List (Fin 29) := [2,6,10,12,19,22,26]
private noncomputable def box396 : List (Fin 29) := [1,7,13,16,18,21,26]
private noncomputable def box397 : List (Fin 29) := [3,5,9,13,18,21,26]
private noncomputable def box398 : List (Fin 29) := [4,8,10,13,16,18,23]
private noncomputable def box399 : List (Fin 29) := [4,6,8,13,16,21,25]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(580,box375),(87,box376),(1131,box377),(87,box378),(377,box379),(203,box380),(319,box381),(116,box382),(174,box383),(203,box384),(87,box385),(87,box386),(841,box387),(464,box388),(1914,box28),(1131,box19),(725,box389),(145,box390),(493,box391),(522,box392),(725,box393),(464,box394),(783,box395),(87,box396),(667,box397),(174,box398),(29,box399)] [] 3045
private theorem checked55 : leaf55.checkCount tally 6 376740 mask53 pos53 neg2 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq53 checked55
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg2 := SignCertificate.splitExcludes box354 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg2 := SignCertificate.splitExcludes box345 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg2 := SignCertificate.splitExcludes box328 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg2 := SignCertificate.splitExcludes box318 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg2 := SignCertificate.splitExcludes box295 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg2 := SignCertificate.splitExcludes box283 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg2 := SignCertificate.splitExcludes box271 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos17 neg2 := SignCertificate.splitExcludes box260 (by decide) ok41 ok40
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg2 := SignCertificate.splitExcludes box94 (by decide) ok39 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg2 := SignCertificate.splitExcludes box84 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg2 := SignCertificate.splitExcludes box75 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg2 := SignCertificate.splitExcludes box63 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg2 := SignCertificate.splitExcludes box50 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg2 := SignCertificate.splitExcludes box44 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg2 := SignCertificate.splitExcludes box35 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos0 neg2 := SignCertificate.splitExcludes box29 (by decide) ok5 ok4
private noncomputable def box400 : List (Fin 29) := [1,5,8,11,14,19,28]
private noncomputable def pos56 := box400 :: pos2
private noncomputable def neg56 := box400 :: seedNeg
private noncomputable def mask56 := fullMask 1 box400 ||| mask2
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box400 ||| a) eq2
private noncomputable def box401 : List (Fin 29) := [3,6,10,16,17,22,26]
private noncomputable def box402 : List (Fin 29) := [3,10,13,16,17,20,25]
private noncomputable def box403 : List (Fin 29) := [3,7,12,15,17,22,25]
private noncomputable def box404 : List (Fin 29) := [3,8,12,17,18,20,25]
private noncomputable def box405 : List (Fin 29) := [2,8,14,17,18,22,25]
private noncomputable def box406 : List (Fin 29) := [4,8,10,15,18,20,25]
private noncomputable def box407 : List (Fin 29) := [3,8,10,14,18,22,25]
private noncomputable def box408 : List (Fin 29) := [2,6,10,17,18,22,27]
private noncomputable def box409 : List (Fin 29) := [3,9,10,16,20,22,24]
private noncomputable def box410 : List (Fin 29) := [4,9,12,14,17,21,24]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(348,box19),(667,box400),(58,box67),(319,box20),(29,box401),(58,box402),(58,box403),(29,box404),(29,box405),(29,box406),(203,box407),(58,box408),(29,box409),(29,box410)] [(261,box28)] 406
private theorem checked57 : leaf57.checkCount tally 6 376740 mask2 pos2 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos2 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq2 checked57
private noncomputable def box411 : List (Fin 29) := [1,3,6,15,18,20,25]
private noncomputable def pos58 := box411 :: pos56
private noncomputable def neg58 := box411 :: seedNeg
private noncomputable def mask58 := fullMask 1 box411 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box411 ||| a) eq56
private noncomputable def box412 : List (Fin 29) := [5,7,11,12,14,22,28]
private noncomputable def box413 : List (Fin 29) := [2,9,11,14,17,23,26]
private noncomputable def box414 : List (Fin 29) := [2,7,10,12,19,22,28]
private noncomputable def box415 : List (Fin 29) := [2,8,10,13,19,21,28]
private noncomputable def box416 : List (Fin 29) := [2,7,9,13,19,22,28]
private noncomputable def box417 : List (Fin 29) := [5,9,12,13,17,21,24]
private noncomputable def box418 : List (Fin 29) := [7,10,11,13,14,22,26]
private noncomputable def box419 : List (Fin 29) := [2,9,10,14,16,22,28]
private noncomputable def box420 : List (Fin 29) := [4,8,10,12,17,21,26]
private noncomputable def box421 : List (Fin 29) := [5,9,11,12,17,19,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(145,box19),(232,box411),(58,box412),(29,box413),(29,box414),(58,box415),(29,box416),(58,box20),(29,box417),(58,box418),(29,box419),(29,box420),(58,box421)] [] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box422 : List (Fin 29) := [1,5,9,12,15,20,26]
private noncomputable def pos60 := box422 :: pos58
private noncomputable def neg60 := box422 :: seedNeg
private noncomputable def mask60 := fullMask 1 box422 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box422 ||| a) eq58
private noncomputable def box423 : List (Fin 29) := [2,8,14,16,18,22,25]
private noncomputable def box424 : List (Fin 29) := [4,7,15,17,18,19,25]
private noncomputable def box425 : List (Fin 29) := [3,9,10,14,17,19,28]
private noncomputable def box426 : List (Fin 29) := [3,8,11,15,19,22,24]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(174,box19),(377,box422),(29,box423),(145,box407),(29,box424),(29,box425),(29,box20),(29,box426)] [] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box427 : List (Fin 29) := [3,6,8,12,14,18,21]
private noncomputable def pos62 := box427 :: pos60
private noncomputable def neg62 := box427 :: seedNeg
private noncomputable def mask62 := fullMask 1 box427 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box427 ||| a) eq60
private noncomputable def box428 : List (Fin 29) := [1,11,13,17,20,22,26]
private noncomputable def box429 : List (Fin 29) := [2,9,11,15,19,20,27]
private noncomputable def box430 : List (Fin 29) := [2,5,10,13,17,25,28]
private noncomputable def box431 : List (Fin 29) := [1,5,11,16,20,24,28]
private noncomputable def box432 : List (Fin 29) := [2,8,10,15,19,22,26]
private noncomputable def box433 : List (Fin 29) := [1,9,11,13,19,24,28]
private noncomputable def box434 : List (Fin 29) := [1,8,13,15,20,25,26]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(174,box19),(232,box427),(29,box428),(29,box429),(58,box430),(116,box431),(29,box20),(116,box432),(29,box433),(29,box434)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box435 : List (Fin 29) := [3,5,7,10,11,19,25]
private noncomputable def pos64 := box435 :: pos62
private noncomputable def neg64 := box435 :: seedNeg
private noncomputable def mask64 := fullMask 1 box435 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box435 ||| a) eq62
private noncomputable def box436 : List (Fin 29) := [1,6,13,17,19,22,28]
private noncomputable def box437 : List (Fin 29) := [1,9,12,15,18,22,28]
private noncomputable def box438 : List (Fin 29) := [1,8,14,15,18,22,28]
private noncomputable def box439 : List (Fin 29) := [2,8,14,17,20,22,24]
private noncomputable def box440 : List (Fin 29) := [2,9,13,15,17,21,26]
private noncomputable def box441 : List (Fin 29) := [2,9,13,14,18,20,27]
private noncomputable def box442 : List (Fin 29) := [2,4,13,16,18,22,28]
private noncomputable def box443 : List (Fin 29) := [1,6,12,15,20,24,27]
private noncomputable def box444 : List (Fin 29) := [1,9,13,16,19,21,28]
private noncomputable def box445 : List (Fin 29) := [2,9,12,14,18,21,26]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(29,box436),(116,box19),(232,box435),(58,box437),(29,box438),(29,box439),(58,box440),(87,box20),(29,box441),(58,box442),(58,box443),(29,box444),(29,box445)] [] 203
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box446 : List (Fin 29) := [0,1,10,16,22,25,28]
private noncomputable def pos66 := box446 :: pos64
private noncomputable def neg66 := box446 :: seedNeg
private noncomputable def mask66 : Nat := unionDigits% 29 1 1 seedMask [2,5,8,13,17,19,21] [0,5,9,14,17,24,28] [1,5,8,11,14,19,28] [1,3,6,15,18,20,25] [1,5,9,12,15,20,26] [3,6,8,12,14,18,21] [3,5,7,10,11,19,25] [0,1,10,16,22,25,28]
private theorem cached66 : fullMask 1 box446 ||| mask64 = mask66 := by decide +kernel
private theorem eq66 : fullUnion 1 pos66 = mask66 := (congrArg (fun a => fullMask 1 box446 ||| a) eq64).trans cached66
private noncomputable def box447 : List (Fin 29) := [5,8,11,12,14,17,20]
private noncomputable def pos67 := box447 :: pos64
private noncomputable def neg67 := box447 :: neg66
private noncomputable def mask67 : Nat := unionDigits% 29 1 1 seedMask [2,5,8,13,17,19,21] [0,5,9,14,17,24,28] [1,5,8,11,14,19,28] [1,3,6,15,18,20,25] [1,5,9,12,15,20,26] [3,6,8,12,14,18,21] [3,5,7,10,11,19,25] [5,8,11,12,14,17,20]
private theorem cached67 : fullMask 1 box447 ||| mask64 = mask67 := by decide +kernel
private theorem eq67 : fullUnion 1 pos67 = mask67 := (congrArg (fun a => fullMask 1 box447 ||| a) eq64).trans cached67
private noncomputable def box448 : List (Fin 29) := [2,3,13,18,21,24,27]
private noncomputable def box449 : List (Fin 29) := [2,6,9,14,21,22,27]
private noncomputable def box450 : List (Fin 29) := [2,6,9,15,19,21,28]
private noncomputable def box451 : List (Fin 29) := [3,6,9,14,17,24,26]
private noncomputable def box452 : List (Fin 29) := [3,6,9,13,19,23,26]
private noncomputable def box453 : List (Fin 29) := [3,7,9,14,19,21,26]
private noncomputable def box454 : List (Fin 29) := [2,4,9,15,19,24,28]
private noncomputable def box455 : List (Fin 29) := [2,4,10,15,20,24,27]
private noncomputable def box456 : List (Fin 29) := [2,5,13,15,18,24,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(203,box446),(261,box447),(145,box19),(29,box448),(29,box449),(58,box450),(58,box451),(58,box452),(58,box453),(29,box454),(29,box455),(29,box456)] [(87,box28),(29,box0),(29,box8)] 203
private theorem checked68 : leaf68.checkCount tally 6 376740 mask64 pos64 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos64 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq64 checked68
private noncomputable def box457 : List (Fin 29) := [3,5,8,11,15,20,26]
private noncomputable def pos69 := box457 :: pos67
private noncomputable def neg69 := box457 :: neg66
private noncomputable def mask69 := fullMask 1 box457 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box457 ||| a) eq67
private noncomputable def box458 : List (Fin 29) := [4,9,13,16,18,19,24]
private noncomputable def box459 : List (Fin 29) := [2,6,9,13,18,22,28]
private noncomputable def box460 : List (Fin 29) := [5,7,13,14,19,21,23]
private noncomputable def box461 : List (Fin 29) := [2,7,13,14,18,23,25]
private noncomputable def box462 : List (Fin 29) := [2,6,10,14,17,21,28]
private noncomputable def box463 : List (Fin 29) := [1,7,12,14,19,24,27]
private noncomputable def box464 : List (Fin 29) := [2,7,10,14,18,21,27]
private noncomputable def box465 : List (Fin 29) := [2,7,10,12,19,21,28]
private noncomputable def box466 : List (Fin 29) := [4,11,13,14,17,21,23]
private noncomputable def box467 : List (Fin 29) := [4,8,11,13,19,21,24]
private noncomputable def box468 : List (Fin 29) := [4,6,12,13,19,23,24]
private noncomputable def box469 : List (Fin 29) := [2,6,9,14,18,23,27]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(580,box446),(783,box457),(174,box458),(87,box459),(87,box460),(29,box461),(203,box19),(58,box462),(29,box463),(203,box464),(58,box465),(29,box466),(174,box467),(29,box468),(174,box469)] [(174,box10)] 609
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box470 : List (Fin 29) := [3,6,9,14,17,18,23]
private noncomputable def pos71 := box470 :: pos69
private noncomputable def neg71 := box470 :: neg66
private noncomputable def mask71 := fullMask 1 box470 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box470 ||| a) eq69
private noncomputable def box471 : List (Fin 29) := [2,8,11,15,19,21,25]
private noncomputable def box472 : List (Fin 29) := [4,8,11,12,16,21,26]
private noncomputable def box473 : List (Fin 29) := [2,5,8,13,20,24,27]
private noncomputable def box474 : List (Fin 29) := [4,7,12,14,15,21,26]
private noncomputable def box475 : List (Fin 29) := [4,7,11,12,15,24,26]
private noncomputable def box476 : List (Fin 29) := [2,6,12,13,18,21,27]
private noncomputable def box477 : List (Fin 29) := [5,7,9,12,18,21,26]
private noncomputable def box478 : List (Fin 29) := [4,5,11,12,19,21,27]
private noncomputable def box479 : List (Fin 29) := [4,7,11,13,17,20,26]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(203,box446),(29,box471),(232,box470),(29,box472),(145,box473),(58,box474),(29,box475),(29,box476),(29,box477),(29,box478),(29,box479)] [] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box480 : List (Fin 29) := [6,7,9,12,14,18,23]
private noncomputable def pos73 := box480 :: pos71
private noncomputable def neg73 := box480 :: neg66
private noncomputable def mask73 := fullMask 1 box480 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box480 ||| a) eq71
private noncomputable def box481 : List (Fin 29) := [3,5,8,13,20,24,26]
private noncomputable def box482 : List (Fin 29) := [3,7,11,15,17,20,26]
private noncomputable def box483 : List (Fin 29) := [3,8,12,15,17,20,25]
private noncomputable def box484 : List (Fin 29) := [1,4,13,17,20,24,26]
private noncomputable def box485 : List (Fin 29) := [3,5,10,15,19,21,26]
private noncomputable def box486 : List (Fin 29) := [2,4,8,15,19,24,27]
private noncomputable def box487 : List (Fin 29) := [2,4,13,16,17,22,27]
private noncomputable def box488 : List (Fin 29) := [2,5,10,13,19,24,26]
private noncomputable def box489 : List (Fin 29) := [2,5,9,13,20,22,27]
private noncomputable def box490 : List (Fin 29) := [4,8,12,13,19,20,24]
private noncomputable def box491 : List (Fin 29) := [2,4,11,16,20,21,27]
private noncomputable def box492 : List (Fin 29) := [3,5,8,13,17,24,27]
private noncomputable def box493 : List (Fin 29) := [5,8,12,13,17,20,24]
private noncomputable def box494 : List (Fin 29) := [2,4,8,13,18,24,28]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(1102,box446),(1131,box480),(116,box481),(116,box20),(174,box482),(116,box483),(116,box484),(551,box485),(87,box351),(377,box486),(29,box487),(58,box488),(87,box489),(116,box490),(464,box491),(261,box492),(29,box493),(116,box494)] [] 1218
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box495 : List (Fin 29) := [4,6,7,12,15,19,27]
private noncomputable def pos75 := box495 :: pos73
private noncomputable def neg75 := box495 :: neg66
private noncomputable def mask75 := fullMask 1 box495 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box495 ||| a) eq73
private noncomputable def box496 : List (Fin 29) := [2,7,11,17,19,21,24]
private noncomputable def box497 : List (Fin 29) := [2,9,11,14,18,22,24]
private noncomputable def box498 : List (Fin 29) := [2,8,13,14,19,21,24]
private noncomputable def box499 : List (Fin 29) := [4,9,11,14,17,21,23]
private noncomputable def box500 : List (Fin 29) := [2,5,11,13,17,21,28]
private noncomputable def box501 : List (Fin 29) := [2,4,11,14,18,24,26]
private noncomputable def box502 : List (Fin 29) := [2,5,11,16,17,22,26]
private noncomputable def box503 : List (Fin 29) := [2,5,10,16,17,23,26]
private noncomputable def box504 : List (Fin 29) := [3,5,9,13,18,23,26]
private noncomputable def box505 : List (Fin 29) := [3,9,11,14,19,20,24]
private noncomputable def box506 : List (Fin 29) := [2,8,9,14,17,20,28]
private noncomputable def box507 : List (Fin 29) := [5,7,11,14,17,20,24]
private noncomputable def box508 : List (Fin 29) := [2,5,10,13,20,21,27]
private noncomputable def box509 : List (Fin 29) := [1,6,11,14,20,23,26]
private noncomputable def box510 : List (Fin 29) := [2,8,11,17,18,20,25]
private noncomputable def box511 : List (Fin 29) := [2,5,8,14,18,23,27]
private noncomputable def box512 : List (Fin 29) := [3,8,13,14,18,20,24]
private noncomputable def box513 : List (Fin 29) := [3,8,12,14,17,21,24]
private noncomputable def box514 : List (Fin 29) := [3,6,9,14,18,21,26]
private noncomputable def box515 : List (Fin 29) := [3,8,11,15,17,21,24]
private noncomputable def box516 : List (Fin 29) := [2,7,9,14,17,23,26]
private noncomputable def box517 : List (Fin 29) := [2,8,9,12,18,23,26]
private noncomputable def box518 : List (Fin 29) := [2,5,12,14,20,21,26]
private noncomputable def box519 : List (Fin 29) := [1,9,12,16,18,21,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(28884,box446),(27202,box495),(10034,box496),(1073,box497),(4466,box498),(3045,box499),(1798,box500),(609,box501),(899,box502),(1972,box20),(725,box503),(17197,box504),(3103,box505),(174,box506),(3045,box507),(1247,box508),(1624,box509),(1972,box510),(2407,box511),(4176,box512),(696,box513),(2030,box514),(3654,box515),(2842,box516),(1044,box517),(1566,box518),(348,box519)] [] 30856
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box520 : List (Fin 29) := [5,6,9,13,15,21,26]
private noncomputable def pos77 := box520 :: pos75
private noncomputable def neg77 := box520 :: neg66
private noncomputable def mask77 := fullMask 1 box520 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box520 ||| a) eq75
private noncomputable def box521 : List (Fin 29) := [1,5,10,13,19,23,27]
private noncomputable def box522 : List (Fin 29) := [3,5,8,12,18,21,28]
private noncomputable def box523 : List (Fin 29) := [2,7,12,14,17,20,26]
private noncomputable def box524 : List (Fin 29) := [4,7,9,12,18,21,25]
private noncomputable def box525 : List (Fin 29) := [4,8,12,14,17,19,24]
private noncomputable def box526 : List (Fin 29) := [4,8,10,14,17,19,25]
private noncomputable def box527 : List (Fin 29) := [2,4,8,13,19,23,27]
private noncomputable def box528 : List (Fin 29) := [2,4,9,12,19,23,27]
private noncomputable def box529 : List (Fin 29) := [4,6,8,11,17,22,27]
private noncomputable def box530 : List (Fin 29) := [2,4,11,14,18,21,27]
private noncomputable def box531 : List (Fin 29) := [3,6,8,11,18,22,27]
private noncomputable def box532 : List (Fin 29) := [1,6,9,12,18,23,28]
private noncomputable def box533 : List (Fin 29) := [2,7,11,14,19,21,24]
private noncomputable def box534 : List (Fin 29) := [2,6,9,14,19,21,26]
private noncomputable def box535 : List (Fin 29) := [5,7,12,14,17,20,23]
private noncomputable def box536 : List (Fin 29) := [3,7,12,15,17,20,24]
private noncomputable def box537 : List (Fin 29) := [5,8,11,14,17,20,23]
private noncomputable def box538 : List (Fin 29) := [3,8,11,15,19,20,23]
private noncomputable def box539 : List (Fin 29) := [2,6,11,14,19,20,26]
private noncomputable def box540 : List (Fin 29) := [2,7,11,13,19,20,26]
private noncomputable def box541 : List (Fin 29) := [2,5,9,13,18,23,26]
private noncomputable def box542 : List (Fin 29) := [3,8,11,14,18,20,24]
private noncomputable def box543 : List (Fin 29) := [2,8,11,13,18,20,26]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(319,box521),(1856,box446),(319,box522),(29,box523),(1044,box520),(580,box19),(58,box524),(174,box525),(522,box526),(261,box527),(174,box528),(145,box529),(522,box530),(435,box531),(261,box532),(87,box533),(406,box534),(116,box535),(1305,box536),(145,box537),(87,box538),(145,box539),(261,box540),(493,box541),(290,box542),(58,box543)] [] 2436
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box544 : List (Fin 29) := [1,5,9,14,16,21,28]
private noncomputable def box545 : List (Fin 29) := [1,5,9,13,17,23,26]
private noncomputable def box546 : List (Fin 29) := [1,5,9,12,17,21,28]
private noncomputable def box547 : List (Fin 29) := [1,5,9,11,21,22,26]
private noncomputable def box548 : List (Fin 29) := [2,5,7,14,17,23,25]
private noncomputable def box549 : List (Fin 29) := [0,6,9,16,19,24,28]
private noncomputable def box550 : List (Fin 29) := [0,6,9,19,22,23,26]
private noncomputable def box551 : List (Fin 29) := [0,6,10,13,21,24,28]
private noncomputable def box552 : List (Fin 29) := [0,12,14,15,19,20,27]
private noncomputable def box553 : List (Fin 29) := [2,4,13,16,18,20,23]
private noncomputable def box554 : List (Fin 29) := [3,4,14,17,18,20,22]
private noncomputable def box555 : List (Fin 29) := [3,4,6,8,16,24,28]
private noncomputable def box556 : List (Fin 29) := [3,6,10,11,12,24,27]
private noncomputable def box557 : List (Fin 29) := [3,4,8,11,14,24,27]
private noncomputable def box558 : List (Fin 29) := [6,8,11,12,15,16,27]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(261,box544),(348,box545),(406,box546),(174,box547),(377,box548),(87,box549),(493,box550),(203,box551),(232,box552),(464,box553),(319,box554),(58,box555),(174,box556),(464,box557),(145,box558)] [] 1015
private theorem checked79 : leaf79.checkCount tally 6 376740 mask77 pos77 neg66 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq77 checked79
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg66 := SignCertificate.splitExcludes box520 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg66 := SignCertificate.splitExcludes box495 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg66 := SignCertificate.splitExcludes box480 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg66 := SignCertificate.splitExcludes box470 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg66 := SignCertificate.splitExcludes box457 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.splitExcludes box447 (by decide) ok69 ok68
private noncomputable def box559 : List (Fin 29) := [1,3,8,9,11,24,28]
private noncomputable def pos80 := box559 :: pos66
private noncomputable def neg80 := box559 :: seedNeg
private noncomputable def mask80 := fullMask 1 box559 ||| mask66
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box559 ||| a) eq66
private noncomputable def box560 : List (Fin 29) := [2,6,9,16,18,22,27]
private noncomputable def box561 : List (Fin 29) := [4,6,11,15,19,20,25]
private noncomputable def box562 : List (Fin 29) := [4,7,10,15,16,19,27]
private noncomputable def box563 : List (Fin 29) := [2,7,12,14,16,22,27]
private noncomputable def box564 : List (Fin 29) := [2,7,13,16,18,22,25]
private noncomputable def box565 : List (Fin 29) := [2,6,9,15,19,22,27]
private noncomputable def box566 : List (Fin 29) := [5,10,13,15,19,20,22]
private noncomputable def box567 : List (Fin 29) := [2,8,12,14,18,20,27]
private noncomputable def box568 : List (Fin 29) := [4,7,11,14,17,20,25]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(58,box560),(203,box559),(203,box20),(87,box561),(58,box562),(29,box563),(58,box564),(29,box565),(29,box566),(29,box567),(58,box568)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask66 pos66 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos66 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq66 checked81
private noncomputable def box569 : List (Fin 29) := [0,5,14,17,20,22,25]
private noncomputable def pos82 := box569 :: pos80
private noncomputable def neg82 := box569 :: seedNeg
private noncomputable def mask82 := fullMask 1 box569 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box569 ||| a) eq80
private noncomputable def box570 : List (Fin 29) := [1,4,6,11,15,24,28]
private noncomputable def pos83 := box570 :: pos80
private noncomputable def neg83 := box570 :: neg82
private noncomputable def mask83 := fullMask 1 box570 ||| mask80
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box570 ||| a) eq80
private noncomputable def box571 : List (Fin 29) := [2,7,9,13,18,23,27]
private noncomputable def box572 : List (Fin 29) := [6,9,10,13,19,21,23]
private noncomputable def box573 : List (Fin 29) := [3,7,9,12,16,23,27]
private noncomputable def box574 : List (Fin 29) := [3,8,10,13,16,22,26]
private noncomputable def box575 : List (Fin 29) := [3,8,12,14,16,20,26]
private noncomputable def box576 : List (Fin 29) := [3,8,12,13,18,19,27]
private noncomputable def box577 : List (Fin 29) := [3,7,11,13,17,21,26]
private noncomputable def box578 : List (Fin 29) := [6,8,12,16,18,19,23]
private noncomputable def box579 : List (Fin 29) := [3,6,9,15,19,21,26]
private noncomputable def box580 : List (Fin 29) := [2,7,10,13,19,23,26]
private noncomputable def box581 : List (Fin 29) := [3,7,9,12,18,23,26]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(1624,box570),(1624,box569),(145,box571),(841,box277),(29,box572),(435,box160),(377,box573),(116,box574),(203,box575),(261,box576),(29,box577),(203,box578),(87,box579),(203,box580),(551,box581)] [] 1624
private theorem checked84 : leaf84.checkCount tally 6 376740 mask80 pos80 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos80 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq80 checked84
private noncomputable def box582 : List (Fin 29) := [3,4,8,10,12,19,27]
private noncomputable def pos85 := box582 :: pos83
private noncomputable def neg85 := box582 :: neg82
private noncomputable def mask85 := fullMask 1 box582 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box582 ||| a) eq83
private noncomputable def box583 : List (Fin 29) := [2,7,12,13,18,22,26]
private noncomputable def box584 : List (Fin 29) := [1,11,13,15,18,23,26]
private noncomputable def box585 : List (Fin 29) := [1,9,11,13,18,24,28]
private noncomputable def box586 : List (Fin 29) := [2,10,11,15,18,21,25]
private noncomputable def box587 : List (Fin 29) := [2,9,11,16,18,21,25]
private noncomputable def box588 : List (Fin 29) := [2,7,11,16,20,21,25]
private noncomputable def box589 : List (Fin 29) := [2,7,10,15,17,23,26]
private noncomputable def box590 : List (Fin 29) := [5,7,9,14,18,21,24]
private noncomputable def box591 : List (Fin 29) := [6,7,9,15,17,21,24]
private noncomputable def box592 : List (Fin 29) := [1,7,9,15,21,23,28]
private noncomputable def box593 : List (Fin 29) := [2,6,9,15,16,23,28]
private noncomputable def box594 : List (Fin 29) := [1,6,13,16,21,23,26]
private noncomputable def box595 : List (Fin 29) := [1,6,12,16,21,24,26]
private noncomputable def box596 : List (Fin 29) := [2,6,9,13,21,24,26]
private noncomputable def box597 : List (Fin 29) := [1,7,11,17,18,22,28]
private noncomputable def box598 : List (Fin 29) := [1,7,10,15,18,24,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(174,box19),(1421,box582),(1247,box569),(145,box583),(203,box584),(174,box585),(29,box586),(174,box587),(174,box588),(116,box589),(174,box590),(29,box591),(87,box592),(464,box593),(377,box594),(58,box595),(319,box596),(29,box597),(493,box598)] [] 1421
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box599 : List (Fin 29) := [1,4,9,13,18,21,26]
private noncomputable def pos87 := box599 :: pos85
private noncomputable def neg87 := box599 :: neg82
private noncomputable def mask87 := fullMask 1 box599 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box599 ||| a) eq85
private noncomputable def box600 : List (Fin 29) := [3,8,11,14,17,20,25]
private noncomputable def box601 : List (Fin 29) := [2,6,10,12,18,22,28]
private noncomputable def box602 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def box603 : List (Fin 29) := [2,8,12,15,19,22,24]
private noncomputable def box604 : List (Fin 29) := [3,8,11,14,16,19,27]
private noncomputable def box605 : List (Fin 29) := [3,7,10,15,16,19,28]
private noncomputable def box606 : List (Fin 29) := [2,7,11,14,15,23,28]
private noncomputable def box607 : List (Fin 29) := [2,6,11,15,17,20,28]
private noncomputable def box608 : List (Fin 29) := [3,8,10,12,15,23,27]
private noncomputable def box609 : List (Fin 29) := [5,8,10,14,16,19,25]
private noncomputable def box610 : List (Fin 29) := [3,7,10,11,15,24,28]
private noncomputable def box611 : List (Fin 29) := [5,8,12,15,16,19,24]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(290,box19),(406,box599),(116,box569),(203,box600),(203,box601),(58,box602),(29,box603),(29,box604),(29,box605),(29,box606),(87,box607),(87,box608),(29,box609),(58,box610),(29,box611)] [] 406
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box612 : List (Fin 29) := [1,2,7,14,19,23,28]
private noncomputable def pos89 := box612 :: pos87
private noncomputable def neg89 := box612 :: neg82
private noncomputable def mask89 := fullMask 1 box612 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box612 ||| a) eq87
private noncomputable def box613 : List (Fin 29) := [4,9,10,11,18,20,26]
private noncomputable def box614 : List (Fin 29) := [3,6,10,13,18,20,27]
private noncomputable def box615 : List (Fin 29) := [3,6,11,13,18,22,25]
private noncomputable def box616 : List (Fin 29) := [4,6,10,13,16,21,26]
private noncomputable def box617 : List (Fin 29) := [5,6,10,12,16,21,26]
private noncomputable def box618 : List (Fin 29) := [3,7,10,12,16,21,27]
private noncomputable def box619 : List (Fin 29) := [3,9,11,13,18,21,24]
private noncomputable def box620 : List (Fin 29) := [6,8,11,12,15,18,27]
private noncomputable def box621 : List (Fin 29) := [3,8,9,13,17,21,26]
private noncomputable def box622 : List (Fin 29) := [5,9,11,12,17,18,26]
private noncomputable def box623 : List (Fin 29) := [4,8,11,12,15,22,25]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(116,box569),(87,box19),(29,box613),(203,box612),(58,box614),(29,box615),(29,box616),(58,box617),(29,box618),(29,box619),(29,box620),(58,box621),(29,box622),(58,box623)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box624 : List (Fin 29) := [2,3,7,8,16,23,28]
private noncomputable def pos91 := box624 :: pos89
private noncomputable def neg91 := box624 :: neg82
private noncomputable def mask91 := fullMask 1 box624 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box624 ||| a) eq89
private noncomputable def box625 : List (Fin 29) := [1,6,10,15,19,24,28]
private noncomputable def box626 : List (Fin 29) := [5,10,12,13,15,19,24]
private noncomputable def box627 : List (Fin 29) := [4,9,11,13,15,21,24]
private noncomputable def box628 : List (Fin 29) := [1,9,11,15,19,23,26]
private noncomputable def box629 : List (Fin 29) := [1,10,12,15,19,21,27]
private noncomputable def box630 : List (Fin 29) := [4,6,11,13,17,20,25]
private noncomputable def box631 : List (Fin 29) := [5,6,9,12,18,20,26]
private noncomputable def box632 : List (Fin 29) := [4,6,10,14,17,19,26]
private noncomputable def box633 : List (Fin 29) := [4,6,9,12,17,21,26]
private noncomputable def box634 : List (Fin 29) := [5,6,10,11,17,21,26]
private noncomputable def box635 : List (Fin 29) := [4,6,11,13,15,21,26]
private noncomputable def box636 : List (Fin 29) := [1,9,10,14,19,24,27]
private noncomputable def box637 : List (Fin 29) := [2,6,9,13,19,22,27]
private noncomputable def box638 : List (Fin 29) := [1,10,12,13,18,24,27]
private noncomputable def box639 : List (Fin 29) := [1,6,11,17,18,24,27]
private noncomputable def box640 : List (Fin 29) := [4,8,11,12,18,19,25]
private noncomputable def box641 : List (Fin 29) := [4,9,10,11,17,19,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(58,box625),(58,box19),(58,box20),(1102,box569),(1160,box624),(58,box626),(116,box627),(319,box628),(290,box629),(58,box630),(58,box631),(29,box632),(319,box633),(58,box634),(377,box635),(87,box636),(116,box637),(435,box638),(29,box639),(58,box640),(203,box641)] [] 1218
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box642 : List (Fin 29) := [3,5,6,13,17,18,25]
private noncomputable def pos93 := box642 :: pos91
private noncomputable def neg93 := box642 :: neg82
private noncomputable def mask93 := fullMask 1 box642 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box642 ||| a) eq91
private noncomputable def box643 : List (Fin 29) := [1,8,12,15,20,21,27]
private noncomputable def box644 : List (Fin 29) := [1,9,11,15,20,21,27]
private noncomputable def box645 : List (Fin 29) := [2,6,10,14,20,21,26]
private noncomputable def box646 : List (Fin 29) := [2,8,10,14,19,21,25]
private noncomputable def box647 : List (Fin 29) := [2,10,12,13,16,21,26]
private noncomputable def box648 : List (Fin 29) := [2,8,10,12,18,20,28]
private noncomputable def box649 : List (Fin 29) := [1,9,11,14,20,23,26]
private noncomputable def box650 : List (Fin 29) := [4,9,11,12,15,22,24]
private noncomputable def box651 : List (Fin 29) := [2,8,11,13,16,22,26]
private noncomputable def box652 : List (Fin 29) := [1,9,12,15,19,22,26]
private noncomputable def box653 : List (Fin 29) := [2,8,10,11,19,21,28]
private noncomputable def box654 : List (Fin 29) := [3,8,10,12,15,22,26]
private noncomputable def box655 : List (Fin 29) := [2,8,9,14,16,21,28]
private noncomputable def box656 : List (Fin 29) := [1,7,10,14,20,22,28]
private noncomputable def box657 : List (Fin 29) := [1,8,12,14,19,21,28]
private noncomputable def box658 : List (Fin 29) := [3,8,11,13,18,20,24]
private noncomputable def box659 : List (Fin 29) := [2,9,11,14,15,20,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(522,box19),(522,box642),(29,box643),(58,box644),(87,box645),(29,box646),(87,box569),(29,box647),(58,box648),(87,box649),(58,box650),(29,box651),(261,box652),(232,box653),(87,box654),(29,box655),(87,box656),(87,box657),(29,box658),(116,box659)] [] 609
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box660 : List (Fin 29) := [3,8,9,11,13,19,26]
private noncomputable def pos95 := box660 :: pos93
private noncomputable def neg95 := box660 :: neg82
private noncomputable def mask95 : Nat := unionDigits% 29 1 1 mask66 [1,3,8,9,11,24,28] [1,4,6,11,15,24,28] [3,4,8,10,12,19,27] [1,4,9,13,18,21,26] [1,2,7,14,19,23,28] [2,3,7,8,16,23,28] [3,5,6,13,17,18,25] [3,8,9,11,13,19,26]
private theorem cached95 : fullMask 1 box660 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box660 ||| a) eq93).trans cached95
private noncomputable def box661 : List (Fin 29) := [2,4,10,12,21,25,27]
private noncomputable def box662 : List (Fin 29) := [2,7,12,16,18,21,24]
private noncomputable def box663 : List (Fin 29) := [1,6,10,15,18,23,28]
private noncomputable def box664 : List (Fin 29) := [2,5,10,15,17,21,28]
private noncomputable def box665 : List (Fin 29) := [1,6,11,15,18,22,28]
private noncomputable def box666 : List (Fin 29) := [2,6,11,15,20,22,24]
private noncomputable def box667 : List (Fin 29) := [2,7,11,14,18,21,25]
private noncomputable def box668 : List (Fin 29) := [4,6,10,14,16,20,25]
private noncomputable def box669 : List (Fin 29) := [2,5,10,14,20,21,27]
private noncomputable def box670 : List (Fin 29) := [1,6,12,17,18,21,28]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(29,box661),(203,box660),(116,box569),(145,box19),(29,box662),(58,box663),(58,box664),(58,box665),(29,box666),(29,box667),(29,box668),(29,box669),(29,box670)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box671 : List (Fin 29) := [1,8,11,15,18,20,25]
private noncomputable def pos97 := box671 :: pos95
private noncomputable def neg97 := box671 :: neg82
private noncomputable def mask97 := fullMask 1 box671 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box671 ||| a) eq95
private noncomputable def box672 : List (Fin 29) := [1,5,11,13,19,24,28]
private noncomputable def box673 : List (Fin 29) := [2,6,8,14,18,23,26]
private noncomputable def box674 : List (Fin 29) := [3,6,10,13,18,19,27]
private noncomputable def box675 : List (Fin 29) := [3,5,8,12,19,22,27]
private noncomputable def box676 : List (Fin 29) := [3,6,10,12,17,21,26]
private noncomputable def box677 : List (Fin 29) := [1,9,10,14,18,21,28]
private noncomputable def box678 : List (Fin 29) := [2,5,10,13,17,21,28]
private noncomputable def box679 : List (Fin 29) := [2,8,10,14,19,21,24]
private noncomputable def box680 : List (Fin 29) := [3,7,11,13,14,20,28]
private noncomputable def box681 : List (Fin 29) := [2,6,9,13,14,26,28]
private noncomputable def box682 : List (Fin 29) := [5,9,11,12,14,19,26]
private noncomputable def box683 : List (Fin 29) := [2,9,12,13,14,21,28]
private noncomputable def box684 : List (Fin 29) := [2,7,12,13,14,22,28]
private noncomputable def box685 : List (Fin 29) := [3,5,10,13,15,21,28]
private noncomputable def box686 : List (Fin 29) := [3,5,11,14,16,19,28]
private noncomputable def box687 : List (Fin 29) := [3,5,8,14,18,22,26]
private noncomputable def box688 : List (Fin 29) := [1,6,12,15,19,22,26]
private noncomputable def box689 : List (Fin 29) := [1,5,12,15,19,22,27]
private noncomputable def box690 : List (Fin 29) := [1,9,12,14,19,22,25]
private noncomputable def box691 : List (Fin 29) := [2,4,10,14,19,22,27]
private noncomputable def box692 : List (Fin 29) := [2,6,9,13,19,22,26]
private noncomputable def box693 : List (Fin 29) := [2,7,9,12,19,20,28]
private noncomputable def box694 : List (Fin 29) := [4,6,9,12,14,21,28]
private noncomputable def box695 : List (Fin 29) := [3,9,12,14,18,19,23]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(377,box672),(2204,box569),(14848,box19),(12789,box671),(1392,box673),(667,box674),(319,box675),(5017,box358),(3161,box676),(667,box677),(6670,box678),(1827,box679),(1044,box680),(203,box681),(1189,box682),(377,box683),(145,box684),(3103,box685),(2204,box686),(725,box687),(899,box688),(261,box689),(2059,box690),(957,box691),(4466,box692),(1015,box693),(1247,box694),(812,box695)] [] 17052
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box696 : List (Fin 29) := [1,7,8,11,17,25,28]
private noncomputable def box697 : List (Fin 29) := [1,6,14,15,19,21,26]
private noncomputable def box698 : List (Fin 29) := [1,6,13,17,18,21,26]
private noncomputable def box699 : List (Fin 29) := [1,6,13,15,20,23,24]
private noncomputable def box700 : List (Fin 29) := [1,4,8,14,17,26,28]
private noncomputable def box701 : List (Fin 29) := [5,6,9,12,17,20,22]
private noncomputable def box702 : List (Fin 29) := [5,7,9,12,16,19,22]
private noncomputable def box703 : List (Fin 29) := [5,9,10,12,14,19,22]
private noncomputable def box704 : List (Fin 29) := [5,7,10,12,15,19,22]
private noncomputable def box705 : List (Fin 29) := [0,6,12,15,21,24,27]
private noncomputable def box706 : List (Fin 29) := [0,6,12,17,20,23,27]
private noncomputable def box707 : List (Fin 29) := [0,6,13,17,18,23,28]
private noncomputable def box708 : List (Fin 29) := [2,3,7,13,20,24,28]
private noncomputable def box709 : List (Fin 29) := [2,3,13,17,19,23,24]
private noncomputable def box710 : List (Fin 29) := [2,3,10,19,20,21,26]
private noncomputable def box711 : List (Fin 29) := [2,3,10,16,19,21,27]
private noncomputable def box712 : List (Fin 29) := [2,3,10,15,20,21,27]
private noncomputable def box713 : List (Fin 29) := [2,3,11,17,20,21,26]
private noncomputable def box714 : List (Fin 29) := [3,4,10,14,16,22,25]
private noncomputable def box715 : List (Fin 29) := [3,5,8,10,16,25,26]
private noncomputable def box716 : List (Fin 29) := [7,8,9,13,17,18,21]
private noncomputable def box717 : List (Fin 29) := [2,9,11,13,15,21,25]
private noncomputable def box718 : List (Fin 29) := [2,9,13,14,17,18,25]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(1537,box696),(667,box697),(435,box698),(609,box699),(1827,box700),(841,box701),(580,box702),(1856,box703),(725,box704),(58,box705),(1015,box706),(1450,box707),(261,box708),(522,box709),(551,box710),(174,box711),(1276,box712),(522,box713),(2552,box19),(696,box714),(1073,box715),(29,box716),(1740,box717),(29,box718)] [] 5075
private theorem checked99 : leaf99.checkCount tally 6 376740 mask97 pos97 neg82 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq97 checked99
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg82 := SignCertificate.splitExcludes box671 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg82 := SignCertificate.splitExcludes box660 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg82 := SignCertificate.splitExcludes box642 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg82 := SignCertificate.splitExcludes box624 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg82 := SignCertificate.splitExcludes box612 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg82 := SignCertificate.splitExcludes box599 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg82 := SignCertificate.splitExcludes box582 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.splitExcludes box570 (by decide) ok85 ok84
private noncomputable def box719 : List (Fin 29) := [0,5,9,11,21,25,28]
private noncomputable def pos100 := box719 :: pos82
private noncomputable def neg100 := box719 :: seedNeg
private noncomputable def mask100 := fullMask 1 box719 ||| mask82
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box719 ||| a) eq82
private noncomputable def box720 : List (Fin 29) := [1,6,12,15,18,19,23]
private noncomputable def pos101 := box720 :: pos82
private noncomputable def neg101 := box720 :: neg100
private noncomputable def mask101 := fullMask 1 box720 ||| mask82
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box720 ||| a) eq82
private noncomputable def box721 : List (Fin 29) := [2,5,11,16,19,22,26]
private noncomputable def box722 : List (Fin 29) := [3,7,10,13,17,21,26]
private noncomputable def box723 : List (Fin 29) := [2,8,9,14,17,22,27]
private noncomputable def box724 : List (Fin 29) := [3,4,8,13,20,25,27]
private noncomputable def box725 : List (Fin 29) := [3,8,11,14,16,20,26]
private noncomputable def box726 : List (Fin 29) := [5,8,10,13,16,20,25]
private noncomputable def box727 : List (Fin 29) := [2,4,10,14,20,22,28]
private noncomputable def box728 : List (Fin 29) := [2,4,8,14,22,25,27]
private noncomputable def box729 : List (Fin 29) := [2,5,9,13,17,24,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(29,box721),(87,box19),(203,box720),(116,box722),(116,box719),(58,box723),(29,box724),(58,box725),(29,box726),(58,box727),(29,box728),(29,box729)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask82 pos82 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos82 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq82 checked102
private noncomputable def box730 : List (Fin 29) := [1,5,8,13,15,22,26]
private noncomputable def pos103 := box730 :: pos101
private noncomputable def neg103 := box730 :: neg100
private noncomputable def mask103 := fullMask 1 box730 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box730 ||| a) eq101
private noncomputable def box731 : List (Fin 29) := [2,8,12,14,18,22,25]
private noncomputable def box732 : List (Fin 29) := [5,10,11,15,18,19,23]
private noncomputable def box733 : List (Fin 29) := [7,9,11,14,17,19,23]
private noncomputable def box734 : List (Fin 29) := [3,10,12,15,17,20,24]
private noncomputable def box735 : List (Fin 29) := [3,9,11,14,17,20,25]
private noncomputable def box736 : List (Fin 29) := [2,10,12,16,19,20,25]
private noncomputable def box737 : List (Fin 29) := [2,4,10,17,19,21,28]
private noncomputable def box738 : List (Fin 29) := [3,7,12,14,19,21,24]
private noncomputable def box739 : List (Fin 29) := [3,5,10,14,17,20,28]
private noncomputable def box740 : List (Fin 29) := [2,6,11,14,18,20,28]
private noncomputable def box741 : List (Fin 29) := [3,6,12,14,16,19,28]
private noncomputable def box742 : List (Fin 29) := [2,6,11,17,18,23,25]
private noncomputable def box743 : List (Fin 29) := [3,8,10,12,17,19,28]
private noncomputable def box744 : List (Fin 29) := [2,7,10,14,17,21,27]
private noncomputable def box745 : List (Fin 29) := [3,6,9,12,18,21,27]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(290,box19),(29,box731),(406,box730),(29,box732),(29,box733),(58,box734),(116,box735),(116,box736),(116,box719),(116,box737),(58,box738),(29,box739),(87,box740),(29,box741),(29,box742),(29,box743),(29,box744),(87,box745)] [] 406
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box746 : List (Fin 29) := [2,5,6,12,17,18,26]
private noncomputable def pos105 := box746 :: pos103
private noncomputable def neg105 := box746 :: neg100
private noncomputable def mask105 := fullMask 1 box746 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box746 ||| a) eq103
private noncomputable def box747 : List (Fin 29) := [1,8,12,15,19,21,28]
private noncomputable def box748 : List (Fin 29) := [4,8,10,13,15,22,25]
private noncomputable def box749 : List (Fin 29) := [1,9,11,15,19,22,27]
private noncomputable def box750 : List (Fin 29) := [3,10,11,14,18,20,24]
private noncomputable def box751 : List (Fin 29) := [3,8,10,14,18,20,25]
private noncomputable def box752 : List (Fin 29) := [3,9,10,15,20,22,23]
private noncomputable def box753 : List (Fin 29) := [3,8,10,13,19,22,24]
private noncomputable def box754 : List (Fin 29) := [1,10,12,14,19,21,28]
private noncomputable def box755 : List (Fin 29) := [1,4,12,14,20,25,28]
private noncomputable def box756 : List (Fin 29) := [1,9,12,14,20,22,27]
private noncomputable def box757 : List (Fin 29) := [3,8,11,14,16,21,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(145,box19),(203,box746),(58,box719),(58,box747),(29,box748),(58,box749),(29,box750),(29,box751),(58,box752),(29,box753),(29,box754),(29,box755),(29,box756),(58,box757)] [] 203
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box758 : List (Fin 29) := [1,3,5,11,18,24,28]
private noncomputable def pos107 := box758 :: pos105
private noncomputable def neg107 := box758 :: neg100
private noncomputable def mask107 := fullMask 1 box758 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box758 ||| a) eq105
private noncomputable def box759 : List (Fin 29) := [2,8,10,15,16,21,27]
private noncomputable def box760 : List (Fin 29) := [2,8,10,15,18,22,25]
private noncomputable def box761 : List (Fin 29) := [8,9,12,14,17,19,22]
private noncomputable def box762 : List (Fin 29) := [2,7,10,14,19,20,27]
private noncomputable def box763 : List (Fin 29) := [4,8,9,12,15,20,27]
private noncomputable def box764 : List (Fin 29) := [2,8,10,14,17,22,26]
private noncomputable def box765 : List (Fin 29) := [4,9,10,14,15,20,25]
private noncomputable def box766 : List (Fin 29) := [7,9,12,14,16,20,22]
private noncomputable def box767 : List (Fin 29) := [2,6,8,15,19,22,27]
private noncomputable def box768 : List (Fin 29) := [2,6,10,14,19,22,26]
private noncomputable def box769 : List (Fin 29) := [4,7,12,15,16,19,25]
private noncomputable def box770 : List (Fin 29) := [4,8,12,13,16,19,25]
private noncomputable def box771 : List (Fin 29) := [4,8,9,12,17,21,25]
private noncomputable def box772 : List (Fin 29) := [2,7,10,15,17,22,26]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(203,box19),(812,box758),(116,box759),(174,box760),(29,box761),(174,box762),(609,box20),(203,box763),(58,box764),(145,box765),(290,box766),(29,box767),(87,box768),(29,box212),(87,box769),(116,box770),(58,box771),(58,box772),(87,box637)] [] 812
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box773 : List (Fin 29) := [2,4,9,11,15,17,28]
private noncomputable def pos109 := box773 :: pos107
private noncomputable def neg109 := box773 :: neg100
private noncomputable def mask109 := fullMask 1 box773 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box773 ||| a) eq107
private noncomputable def box774 : List (Fin 29) := [1,6,8,17,20,25,27]
private noncomputable def box775 : List (Fin 29) := [1,6,9,14,19,25,28]
private noncomputable def box776 : List (Fin 29) := [1,9,10,16,19,22,27]
private noncomputable def box777 : List (Fin 29) := [1,7,12,14,21,22,27]
private noncomputable def box778 : List (Fin 29) := [1,10,12,13,20,22,27]
private noncomputable def box779 : List (Fin 29) := [3,7,10,14,18,21,24]
private noncomputable def box780 : List (Fin 29) := [3,7,10,13,19,20,25]
private noncomputable def box781 : List (Fin 29) := [1,8,13,15,20,22,26]
private noncomputable def box782 : List (Fin 29) := [1,8,13,16,19,22,26]
private noncomputable def box783 : List (Fin 29) := [3,6,8,14,20,22,25]
private noncomputable def box784 : List (Fin 29) := [2,6,12,14,19,22,25]
private noncomputable def box785 : List (Fin 29) := [1,8,12,14,20,23,26]
private noncomputable def box786 : List (Fin 29) := [6,8,10,14,18,20,22]
private noncomputable def box787 : List (Fin 29) := [5,6,10,12,18,20,25]
private noncomputable def box788 : List (Fin 29) := [1,6,10,16,20,23,27]
private noncomputable def box789 : List (Fin 29) := [3,6,10,14,17,20,26]
private noncomputable def box790 : List (Fin 29) := [1,6,11,14,19,25,27]
private noncomputable def box791 : List (Fin 29) := [3,6,10,12,19,22,25]
private noncomputable def box792 : List (Fin 29) := [3,6,12,14,18,20,25]
private noncomputable def box793 : List (Fin 29) := [1,8,12,16,19,21,27]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(725,box774),(377,box775),(6206,box20),(6583,box19),(12412,box773),(406,box776),(754,box777),(957,box778),(3451,box779),(2001,box780),(377,box781),(3248,box782),(3190,box783),(377,box784),(2581,box785),(290,box786),(1537,box787),(174,box788),(377,box789),(812,box790),(3190,box791),(580,box792),(2378,box793)] [] 12789
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box794 : List (Fin 29) := [1,4,13,15,17,21,25]
private noncomputable def pos111 := box794 :: pos109
private noncomputable def neg111 := box794 :: neg100
private noncomputable def mask111 : Nat := unionDigits% 29 1 1 mask66 [1,3,8,9,11,24,28] [0,5,14,17,20,22,25] [1,6,12,15,18,19,23] [1,5,8,13,15,22,26] [2,5,6,12,17,18,26] [1,3,5,11,18,24,28] [2,4,9,11,15,17,28] [1,4,13,15,17,21,25]
private theorem cached111 : fullMask 1 box794 ||| mask109 = mask111 := by decide +kernel
private theorem eq111 : fullUnion 1 pos111 = mask111 := (congrArg (fun a => fullMask 1 box794 ||| a) eq109).trans cached111
private noncomputable def box795 : List (Fin 29) := [3,8,11,13,16,19,26]
private noncomputable def box796 : List (Fin 29) := [2,6,10,14,18,22,26]
private noncomputable def box797 : List (Fin 29) := [2,6,10,12,17,23,27]
private noncomputable def box798 : List (Fin 29) := [3,7,9,12,18,19,28]
private noncomputable def box799 : List (Fin 29) := [2,6,10,13,19,20,28]
private noncomputable def box800 : List (Fin 29) := [2,6,8,12,19,22,28]
private noncomputable def box801 : List (Fin 29) := [5,8,11,12,15,20,24]
private noncomputable def box802 : List (Fin 29) := [3,8,9,11,19,20,27]
private noncomputable def box803 : List (Fin 29) := [3,9,11,14,16,20,24]
private noncomputable def box804 : List (Fin 29) := [3,8,9,12,18,20,26]
private noncomputable def box805 : List (Fin 29) := [1,7,10,14,19,22,28]
private noncomputable def box806 : List (Fin 29) := [3,10,11,14,18,20,23]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(58,box719),(29,box795),(145,box19),(87,box796),(29,box797),(174,box794),(29,box798),(29,box799),(58,box800),(29,box801),(29,box802),(29,box803),(58,box804),(29,box805),(29,box806)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box807 : List (Fin 29) := [1,2,8,17,20,24,27]
private noncomputable def pos113 := box807 :: pos111
private noncomputable def neg113 := box807 :: neg100
private noncomputable def mask113 := fullMask 1 box807 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box807 ||| a) eq111
private noncomputable def box808 : List (Fin 29) := [3,9,12,15,18,20,22]
private noncomputable def box809 : List (Fin 29) := [4,6,10,13,14,19,28]
private noncomputable def box810 : List (Fin 29) := [5,7,12,13,16,19,23]
private noncomputable def box811 : List (Fin 29) := [3,7,10,13,17,19,26]
private noncomputable def box812 : List (Fin 29) := [3,6,11,14,15,21,26]
private noncomputable def box813 : List (Fin 29) := [3,7,10,13,15,22,25]
private noncomputable def box814 : List (Fin 29) := [4,7,12,14,15,21,23]
private noncomputable def box815 : List (Fin 29) := [2,10,13,15,18,21,23]
private noncomputable def box816 : List (Fin 29) := [4,9,11,14,18,19,22]
private noncomputable def box817 : List (Fin 29) := [4,9,12,15,16,18,23]
private noncomputable def box818 : List (Fin 29) := [4,8,9,12,16,19,26]
private noncomputable def box819 : List (Fin 29) := [3,6,8,14,18,22,25]
private noncomputable def box820 : List (Fin 29) := [4,6,10,13,16,20,25]
private noncomputable def box821 : List (Fin 29) := [3,6,10,15,18,19,26]
private noncomputable def box822 : List (Fin 29) := [1,6,11,14,19,22,28]
private noncomputable def box823 : List (Fin 29) := [2,7,11,14,16,22,26]
private noncomputable def box824 : List (Fin 29) := [4,6,10,12,14,22,26]
private noncomputable def box825 : List (Fin 29) := [4,7,10,13,16,18,26]
private noncomputable def box826 : List (Fin 29) := [4,7,12,13,16,18,25]
private noncomputable def box827 : List (Fin 29) := [2,4,11,13,18,22,28]
private noncomputable def box828 : List (Fin 29) := [3,9,13,14,16,20,23]
private noncomputable def box829 : List (Fin 29) := [3,8,11,14,16,22,23]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(59740,box719),(9280,box808),(74066,box807),(17690,box19),(8874,box809),(18560,box810),(3364,box811),(3422,box812),(15515,box813),(11890,box814),(2378,box815),(3828,box816),(14326,box20),(11339,box817),(1508,box818),(6670,box819),(2349,box820),(37932,box821),(17690,box822),(9860,box823),(13949,box824),(7395,box825),(7482,box826),(5452,box827),(6061,box828),(9512,box829)] [] 91756
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box830 : List (Fin 29) := [1,11,13,14,19,22,25]
private noncomputable def box831 : List (Fin 29) := [1,11,12,16,17,20,27]
private noncomputable def box832 : List (Fin 29) := [2,8,11,12,18,20,26]
private noncomputable def box833 : List (Fin 29) := [3,5,8,13,16,23,26]
private noncomputable def box834 : List (Fin 29) := [1,6,9,17,18,22,28]
private noncomputable def box835 : List (Fin 29) := [1,7,9,14,19,23,27]
private noncomputable def box836 : List (Fin 29) := [1,6,8,12,19,25,28]
private noncomputable def box837 : List (Fin 29) := [2,6,9,15,18,22,25]
private noncomputable def box838 : List (Fin 29) := [2,6,9,16,19,21,25]
private noncomputable def box839 : List (Fin 29) := [2,4,11,13,18,21,28]
private noncomputable def box840 : List (Fin 29) := [2,5,10,14,17,21,27]
private noncomputable def box841 : List (Fin 29) := [3,5,10,12,19,20,26]
private noncomputable def box842 : List (Fin 29) := [3,5,10,13,17,20,26]
private noncomputable def box843 : List (Fin 29) := [3,7,10,12,15,20,26]
private noncomputable def box844 : List (Fin 29) := [3,7,10,13,15,19,26]
private noncomputable def box845 : List (Fin 29) := [1,10,12,15,18,21,26]
private noncomputable def box846 : List (Fin 29) := [3,8,10,14,16,20,23]
private noncomputable def box847 : List (Fin 29) := [4,7,10,13,16,19,23]
private noncomputable def box848 : List (Fin 29) := [4,6,10,14,16,20,23]
private noncomputable def box849 : List (Fin 29) := [3,6,12,13,17,20,24]
private noncomputable def box850 : List (Fin 29) := [3,8,9,12,17,21,24]
private noncomputable def box851 : List (Fin 29) := [1,8,12,15,18,22,26]
private noncomputable def box852 : List (Fin 29) := [2,4,11,14,19,22,26]
private noncomputable def box853 : List (Fin 29) := [1,7,12,15,18,20,28]
private noncomputable def box854 : List (Fin 29) := [1,8,11,14,19,20,28]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(11542,box830),(522,box831),(986,box832),(8439,box833),(13630,box834),(3886,box835),(19865,box836),(52751,box837),(6003,box838),(87522,box19),(15892,box839),(47734,box840),(8352,box841),(22997,box842),(1392,box843),(29116,box844),(2639,box20),(4002,box845),(49503,box719),(17226,box846),(10788,box847),(9164,box848),(38251,box849),(13891,box850),(45443,box851),(16298,box852),(6960,box853),(33814,box854)] [] 139664
private theorem checked115 : leaf115.checkCount tally 6 376740 mask113 pos113 neg100 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq113 checked115
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg100 := SignCertificate.splitExcludes box807 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg100 := SignCertificate.splitExcludes box794 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg100 := SignCertificate.splitExcludes box773 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg100 := SignCertificate.splitExcludes box758 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg100 := SignCertificate.splitExcludes box746 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg100 := SignCertificate.splitExcludes box730 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos82 neg100 := SignCertificate.splitExcludes box720 (by decide) ok103 ok102
private noncomputable def box855 : List (Fin 29) := [3,5,8,11,15,18,25]
private noncomputable def pos116 := box855 :: pos100
private noncomputable def neg116 := box855 :: seedNeg
private noncomputable def mask116 := fullMask 1 box855 ||| mask100
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box855 ||| a) eq100
private noncomputable def box856 : List (Fin 29) := [2,5,10,17,19,22,26]
private noncomputable def box857 : List (Fin 29) := [2,5,10,14,19,22,27]
private noncomputable def box858 : List (Fin 29) := [2,5,10,14,17,22,28]
private noncomputable def box859 : List (Fin 29) := [2,5,10,13,20,21,28]
private noncomputable def box860 : List (Fin 29) := [1,9,12,14,19,21,28]
private noncomputable def box861 : List (Fin 29) := [2,10,13,14,17,20,26]
private noncomputable def box862 : List (Fin 29) := [1,7,11,14,20,22,28]
private noncomputable def box863 : List (Fin 29) := [2,9,10,13,20,21,26]
private noncomputable def box864 : List (Fin 29) := [1,9,12,13,19,22,28]
private noncomputable def box865 : List (Fin 29) := [1,9,12,16,20,22,26]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(29,box856),(29,box857),(29,box858),(58,box859),(174,box19),(232,box855),(87,box860),(58,box20),(29,box861),(29,box862),(29,box863),(29,box864),(58,box865)] [(29,box719)] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask100 pos100 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos100 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq100 checked117
private noncomputable def box866 : List (Fin 29) := [2,5,6,11,13,19,28]
private noncomputable def pos118 := box866 :: pos116
private noncomputable def neg118 := box866 :: seedNeg
private noncomputable def mask118 := fullMask 1 box866 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box866 ||| a) eq116
private noncomputable def box867 : List (Fin 29) := [3,8,11,15,18,20,24]
private noncomputable def box868 : List (Fin 29) := [4,8,9,15,17,20,25]
private noncomputable def box869 : List (Fin 29) := [3,8,9,14,17,22,25]
private noncomputable def box870 : List (Fin 29) := [1,8,13,15,20,21,27]
private noncomputable def box871 : List (Fin 29) := [3,8,10,12,17,21,26]
private noncomputable def box872 : List (Fin 29) := [1,10,14,16,20,22,25]
private noncomputable def box873 : List (Fin 29) := [1,9,13,18,20,22,25]
private noncomputable def box874 : List (Fin 29) := [1,9,12,18,21,22,25]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(174,box19),(203,box866),(58,box867),(58,box197),(29,box20),(29,box868),(29,box869),(29,box870),(116,box871),(29,box872),(58,box873),(29,box874)] [] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box875 : List (Fin 29) := [2,3,7,11,18,19,27]
private noncomputable def pos120 := box875 :: pos118
private noncomputable def neg120 := box875 :: seedNeg
private noncomputable def mask120 := fullMask 1 box875 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box875 ||| a) eq118
private noncomputable def box876 : List (Fin 29) := [1,6,10,15,19,22,28]
private noncomputable def box877 : List (Fin 29) := [5,6,9,12,16,22,26]
private noncomputable def box878 : List (Fin 29) := [4,6,9,13,17,22,25]
private noncomputable def box879 : List (Fin 29) := [1,9,12,15,20,23,25]
private noncomputable def box880 : List (Fin 29) := [4,8,12,14,15,21,24]
private noncomputable def box881 : List (Fin 29) := [1,9,10,14,16,25,28]
private noncomputable def box882 : List (Fin 29) := [6,8,10,12,16,20,25]
private noncomputable def box883 : List (Fin 29) := [5,8,9,14,16,20,25]
private noncomputable def box884 : List (Fin 29) := [1,8,11,14,19,24,26]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(87,box876),(58,box19),(203,box875),(29,box877),(58,box878),(29,box879),(145,box20),(87,box880),(58,box881),(29,box882),(29,box883),(29,box884)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box885 : List (Fin 29) := [1,3,8,13,18,22,28]
private noncomputable def pos122 := box885 :: pos120
private noncomputable def neg122 := box885 :: seedNeg
private noncomputable def mask122 := fullMask 1 box885 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box885 ||| a) eq120
private noncomputable def box886 : List (Fin 29) := [2,9,12,14,17,21,25]
private noncomputable def box887 : List (Fin 29) := [2,10,11,14,17,21,25]
private noncomputable def box888 : List (Fin 29) := [2,10,12,15,17,20,25]
private noncomputable def box889 : List (Fin 29) := [5,6,11,15,17,19,25]
private noncomputable def box890 : List (Fin 29) := [2,9,11,15,19,21,24]
private noncomputable def box891 : List (Fin 29) := [2,8,11,14,18,20,26]
private noncomputable def box892 : List (Fin 29) := [2,9,10,15,18,21,25]
private noncomputable def box893 : List (Fin 29) := [5,6,9,14,18,20,25]
private noncomputable def box894 : List (Fin 29) := [4,6,10,11,19,21,26]
private noncomputable def box895 : List (Fin 29) := [5,6,10,14,18,20,24]
private noncomputable def box896 : List (Fin 29) := [2,7,11,14,17,21,26]
private noncomputable def box897 : List (Fin 29) := [2,6,12,15,17,21,26]
private noncomputable def box898 : List (Fin 29) := [5,8,10,12,15,20,26]
private noncomputable def box899 : List (Fin 29) := [5,10,11,12,16,19,25]
private noncomputable def box900 : List (Fin 29) := [4,6,10,12,17,20,27]
private noncomputable def box901 : List (Fin 29) := [6,8,11,12,15,20,25]
private noncomputable def box902 : List (Fin 29) := [2,6,10,14,18,21,27]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(406,box885),(58,box20),(348,box19),(29,box886),(58,box887),(29,box888),(58,box889),(29,box890),(58,box891),(29,box892),(87,box893),(29,box894),(29,box895),(58,box896),(87,box897),(116,box898),(58,box899),(29,box900),(58,box901),(29,box902)] [] 406
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box903 : List (Fin 29) := [1,10,11,14,17,20,22]
private noncomputable def pos124 := box903 :: pos122
private noncomputable def neg124 := box903 :: seedNeg
private noncomputable def mask124 : Nat := unionDigits% 29 1 1 mask66 [1,3,8,9,11,24,28] [0,5,14,17,20,22,25] [0,5,9,11,21,25,28] [3,5,8,11,15,18,25] [2,5,6,11,13,19,28] [2,3,7,11,18,19,27] [1,3,8,13,18,22,28] [1,10,11,14,17,20,22]
private theorem cached124 : fullMask 1 box903 ||| mask122 = mask124 := by decide +kernel
private theorem eq124 : fullUnion 1 pos124 = mask124 := (congrArg (fun a => fullMask 1 box903 ||| a) eq122).trans cached124
private noncomputable def box904 : List (Fin 29) := [3,6,8,13,16,21,28]
private noncomputable def box905 : List (Fin 29) := [3,5,9,15,18,21,26]
private noncomputable def box906 : List (Fin 29) := [3,5,8,12,15,26,28]
private noncomputable def box907 : List (Fin 29) := [4,5,11,12,15,21,28]
private noncomputable def box908 : List (Fin 29) := [2,9,12,13,19,21,24]
private noncomputable def box909 : List (Fin 29) := [3,9,11,13,15,21,25]
private noncomputable def box910 : List (Fin 29) := [5,6,9,13,15,19,28]
private noncomputable def box911 : List (Fin 29) := [2,8,9,13,19,21,26]
private noncomputable def box912 : List (Fin 29) := [2,6,9,12,18,25,26]
private noncomputable def box913 : List (Fin 29) := [3,8,12,13,18,19,25]
private noncomputable def box914 : List (Fin 29) := [2,5,6,15,19,25,28]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(406,box19),(406,box903),(116,box904),(87,box905),(87,box906),(29,box907),(29,box908),(29,box909),(29,box910),(116,box911),(116,box912),(87,box913),(145,box914)] [] 406
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box915 : List (Fin 29) := [1,6,10,15,18,21,26]
private noncomputable def pos126 := box915 :: pos124
private noncomputable def neg126 := box915 :: seedNeg
private noncomputable def mask126 := fullMask 1 box915 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box915 ||| a) eq124
private noncomputable def box916 : List (Fin 29) := [1,9,11,12,19,22,28]
private noncomputable def box917 : List (Fin 29) := [1,9,12,14,19,20,28]
private noncomputable def box918 : List (Fin 29) := [3,9,11,12,15,18,28]
private noncomputable def box919 : List (Fin 29) := [2,5,9,13,18,22,27]
private noncomputable def box920 : List (Fin 29) := [2,8,11,14,17,22,24]
private noncomputable def box921 : List (Fin 29) := [2,5,11,14,17,20,28]
private noncomputable def box922 : List (Fin 29) := [2,5,11,14,19,22,25]
private noncomputable def box923 : List (Fin 29) := [3,8,9,11,17,20,27]
private noncomputable def box924 : List (Fin 29) := [3,8,11,13,17,19,25]
private noncomputable def box925 : List (Fin 29) := [3,8,10,13,14,20,27]
private noncomputable def box926 : List (Fin 29) := [4,8,9,13,15,20,25]
private noncomputable def box927 : List (Fin 29) := [5,8,9,12,14,21,25]
private noncomputable def box928 : List (Fin 29) := [4,6,9,12,14,20,28]
private noncomputable def box929 : List (Fin 29) := [2,8,11,13,16,19,28]
private noncomputable def box930 : List (Fin 29) := [3,8,10,12,14,22,26]
private noncomputable def box931 : List (Fin 29) := [2,7,9,13,19,22,25]
private noncomputable def box932 : List (Fin 29) := [2,8,12,13,19,20,25]
private noncomputable def box933 : List (Fin 29) := [3,6,8,12,15,22,28]
private noncomputable def box934 : List (Fin 29) := [3,9,10,12,17,21,24]
private noncomputable def box935 : List (Fin 29) := [3,5,9,14,18,22,25]
private noncomputable def box936 : List (Fin 29) := [3,7,9,12,17,22,25]
private noncomputable def box937 : List (Fin 29) := [3,5,9,13,19,22,25]
private noncomputable def box938 : List (Fin 29) := [2,5,9,12,20,21,28]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(290,box20),(2552,box19),(377,box916),(174,box917),(58,box918),(2291,box915),(87,box919),(174,box920),(1363,box921),(58,box922),(29,box923),(493,box924),(174,box925),(58,box926),(116,box927),(232,box928),(290,box929),(261,box930),(174,box931),(667,box932),(116,box808),(319,box933),(116,box934),(290,box935),(377,box936),(609,box937),(29,box938)] [] 2842
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box939 : List (Fin 29) := [1,7,12,15,16,21,28]
private noncomputable def box940 : List (Fin 29) := [1,7,12,14,17,22,27]
private noncomputable def box941 : List (Fin 29) := [1,7,12,13,18,24,26]
private noncomputable def box942 : List (Fin 29) := [1,8,9,12,15,25,28]
private noncomputable def box943 : List (Fin 29) := [2,6,8,14,20,22,24]
private noncomputable def box944 : List (Fin 29) := [2,3,5,14,19,27,28]
private noncomputable def box945 : List (Fin 29) := [0,7,10,17,20,24,28]
private noncomputable def box946 : List (Fin 29) := [5,7,10,11,17,19,22]
private noncomputable def box947 : List (Fin 29) := [7,8,10,11,16,17,23]
private noncomputable def box948 : List (Fin 29) := [3,4,13,15,17,19,26]
private noncomputable def box949 : List (Fin 29) := [3,4,10,14,19,21,24]
private noncomputable def box950 : List (Fin 29) := [3,4,12,13,17,21,25]
private noncomputable def box951 : List (Fin 29) := [0,3,13,19,20,26,28]
private noncomputable def box952 : List (Fin 29) := [1,3,11,17,20,23,27]
private noncomputable def box953 : List (Fin 29) := [1,3,13,15,20,23,27]
private noncomputable def box954 : List (Fin 29) := [2,5,9,10,17,23,27]
private noncomputable def box955 : List (Fin 29) := [5,6,8,10,14,21,26]
private noncomputable def box956 : List (Fin 29) := [5,6,9,10,14,20,26]
private noncomputable def box957 : List (Fin 29) := [2,5,8,16,18,22,25]
private noncomputable def box958 : List (Fin 29) := [2,6,9,12,18,22,25]
private noncomputable def box959 : List (Fin 29) := [2,6,9,14,18,21,25]
private noncomputable def box960 : List (Fin 29) := [2,5,9,14,18,21,26]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(9947,box939),(2639,box940),(1450,box941),(7424,box942),(493,box943),(493,box944),(4147,box945),(14326,box946),(1943,box947),(6090,box948),(4379,box949),(2088,box950),(8410,box951),(2001,box952),(10237,box953),(464,box954),(1276,box955),(8410,box956),(21141,box19),(667,box957),(15573,box958),(7946,box959),(8062,box960)] [] 33698
private theorem checked128 : leaf128.checkCount tally 6 376740 mask126 pos126 seedNeg := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box915 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box903 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box885 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box875 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box866 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box855 (by decide) ok118 ok117
private theorem ok100 : SignCertificate.Excludes 28 6 pos82 seedNeg := SignCertificate.splitExcludes box719 (by decide) ok116 ok101
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 seedNeg := SignCertificate.splitExcludes box569 (by decide) ok100 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos66 seedNeg := SignCertificate.splitExcludes box559 (by decide) ok82 ok81
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 seedNeg := SignCertificate.splitExcludes box446 (by decide) ok80 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 seedNeg := SignCertificate.splitExcludes box435 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 seedNeg := SignCertificate.splitExcludes box427 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 seedNeg := SignCertificate.splitExcludes box422 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 seedNeg := SignCertificate.splitExcludes box411 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos2 seedNeg := SignCertificate.splitExcludes box400 (by decide) ok58 ok57
private theorem ok2 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box28 (by decide) ok56 ok3
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box21 (by decide) ok2 ok1

theorem region41 : SignCertificate.Excludes 28 6 [[0,8,13,16,20,21,24],[1,7,10,12,14,19,24],[2,6,11,12,15,17,19],[2,6,8,10,14,19,24],[1,3,7,11,16,22,25],[2,6,8,11,15,18,20],[3,7,8,10,12,15,19],[3,4,7,10,14,16,22],[0,9,10,14,15,23,27],[1,4,8,11,14,19,27],[0,3,8,11,20,26,28],[0,4,12,14,18,20,28],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,7,16,23,24,27],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
