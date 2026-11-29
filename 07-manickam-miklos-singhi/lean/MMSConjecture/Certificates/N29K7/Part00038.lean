import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,3,6,15,19,22,25]
private noncomputable def box1 : List (Fin 29) := [1,4,7,12,16,19,28]
private noncomputable def box2 : List (Fin 29) := [3,7,9,11,15,16,19]
private noncomputable def box3 : List (Fin 29) := [0,8,12,15,17,20,26]
private noncomputable def box4 : List (Fin 29) := [1,4,11,15,16,18,23]
private noncomputable def box5 : List (Fin 29) := [2,5,8,10,14,19,24]
private noncomputable def box6 : List (Fin 29) := [3,6,7,11,12,16,20]
private noncomputable def box7 : List (Fin 29) := [1,5,7,12,17,21,25]
private noncomputable def box8 : List (Fin 29) := [1,4,8,11,14,19,27]
private noncomputable def box9 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def box10 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box11 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box12 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box13 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box14 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box15 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box16 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box17 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17]
private noncomputable def box18 : List (Fin 29) := [0,6,8,14,20,24,27]
private noncomputable def box19 : List (Fin 29) := [0,9,10,14,15,23,27]
private noncomputable def box20 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box18,box19,box20]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [0,3,8,11,20,26,28] [1,4,8,11,14,19,27] [1,5,7,12,17,21,25] [3,6,7,11,12,16,20] [2,5,8,10,14,19,24] [1,4,11,15,16,18,23] [0,8,12,15,17,20,26] [3,7,9,11,15,16,19] [1,4,7,12,16,19,28] [1,3,6,15,19,22,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box21 : List (Fin 29) := [0,5,8,16,18,22,28]
private noncomputable def pos0 := box21 :: seedPos
private noncomputable def neg0 := box21 :: seedNeg
private noncomputable def mask0 := fullMask 1 box21 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box21 ||| a) seedEq
private noncomputable def box22 : List (Fin 29) := [3,4,7,12,17,20,25]
private noncomputable def pos1 := box22 :: seedPos
private noncomputable def neg1 := box22 :: neg0
private noncomputable def mask1 := fullMask 1 box22 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box22 ||| a) seedEq
private noncomputable def box23 : List (Fin 29) := [2,6,11,15,20,23,26]
private noncomputable def box24 : List (Fin 29) := [2,10,11,13,19,23,26]
private noncomputable def box25 : List (Fin 29) := [5,10,11,14,19,20,24]
private noncomputable def box26 : List (Fin 29) := [2,10,13,18,21,22,24]
private noncomputable def box27 : List (Fin 29) := [2,6,12,14,19,24,26]
private noncomputable def box28 : List (Fin 29) := [2,9,11,16,20,21,26]
private noncomputable def box29 : List (Fin 29) := [2,9,10,13,19,21,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(377,box21),(435,box22),(29,box23),(232,box19),(174,box24),(29,box25),(29,box26),(116,box27),(29,box28),(29,box20),(29,box29),(174,box18)] [] 406
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box30 : List (Fin 29) := [2,5,10,13,16,18,21]
private noncomputable def pos3 := box30 :: pos1
private noncomputable def neg3 := box30 :: neg0
private noncomputable def mask3 := fullMask 1 box30 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box30 ||| a) eq1
private noncomputable def box31 : List (Fin 29) := [1,4,9,21,23,25,28]
private noncomputable def box32 : List (Fin 29) := [1,4,11,16,21,26,28]
private noncomputable def box33 : List (Fin 29) := [1,4,12,15,23,25,28]
private noncomputable def box34 : List (Fin 29) := [3,9,10,12,18,23,26]
private noncomputable def box35 : List (Fin 29) := [1,9,12,17,20,23,26]
private noncomputable def box36 : List (Fin 29) := [4,7,9,12,18,24,26]
private noncomputable def box37 : List (Fin 29) := [3,4,9,12,24,25,28]
private noncomputable def box38 : List (Fin 29) := [1,7,12,15,23,25,26]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(58,box21),(638,box30),(87,box31),(87,box32),(58,box33),(377,box18),(29,box19),(58,box34),(29,box35),(58,box36),(116,box37),(87,box38)] [] 406
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box39 : List (Fin 29) := [1,3,6,10,18,21,28]
private noncomputable def pos5 := box39 :: pos3
private noncomputable def neg5 := box39 :: neg0
private noncomputable def mask5 := fullMask 1 box39 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box39 ||| a) eq3
private noncomputable def box40 : List (Fin 29) := [4,8,12,13,17,20,26]
private noncomputable def box41 : List (Fin 29) := [4,5,12,16,19,23,25]
private noncomputable def box42 : List (Fin 29) := [2,5,11,16,20,24,26]
private noncomputable def box43 : List (Fin 29) := [2,5,12,15,20,24,26]
private noncomputable def box44 : List (Fin 29) := [3,9,12,14,16,24,25]
private noncomputable def box45 : List (Fin 29) := [4,7,11,16,19,20,25]
private noncomputable def box46 : List (Fin 29) := [4,8,11,13,17,22,25]
private noncomputable def box47 : List (Fin 29) := [2,8,9,15,19,24,26]
private noncomputable def box48 : List (Fin 29) := [2,7,9,16,19,24,26]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(29,box21),(261,box39),(58,box20),(87,box40),(87,box18),(116,box19),(29,box41),(29,box42),(58,box43),(29,box44),(29,box45),(58,box46),(29,box47),(29,box48)] [(87,box9)] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box49 : List (Fin 29) := [2,4,6,12,19,21,26]
private noncomputable def pos7 := box49 :: pos5
private noncomputable def neg7 := box49 :: neg0
private noncomputable def mask7 := fullMask 1 box49 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box49 ||| a) eq5
private noncomputable def box50 : List (Fin 29) := [3,8,13,17,18,20,25]
private noncomputable def box51 : List (Fin 29) := [3,7,10,13,20,24,25]
private noncomputable def box52 : List (Fin 29) := [3,7,12,14,17,24,25]
private noncomputable def box53 : List (Fin 29) := [3,9,11,13,17,24,25]
private noncomputable def box54 : List (Fin 29) := [6,7,11,16,19,20,24]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(203,box49),(203,box21),(203,box19),(29,box50),(87,box51),(58,box52),(29,box53),(29,box54)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box55 : List (Fin 29) := [2,4,10,13,16,20,24]
private noncomputable def pos9 := box55 :: pos7
private noncomputable def neg9 := box55 :: neg0
private noncomputable def mask9 := fullMask 1 box55 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box55 ||| a) eq7
private noncomputable def box56 : List (Fin 29) := [1,6,12,15,19,23,28]
private noncomputable def box57 : List (Fin 29) := [3,6,9,12,19,23,27]
private noncomputable def box58 : List (Fin 29) := [3,7,9,15,18,22,26]
private noncomputable def box59 : List (Fin 29) := [1,7,12,17,21,23,26]
private noncomputable def box60 : List (Fin 29) := [5,7,10,11,18,23,26]
private noncomputable def box61 : List (Fin 29) := [1,7,11,15,22,25,26]
private noncomputable def box62 : List (Fin 29) := [1,7,11,14,19,26,27]
private noncomputable def box63 : List (Fin 29) := [1,9,12,15,19,25,26]
private noncomputable def box64 : List (Fin 29) := [3,7,9,12,19,21,28]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(58,box56),(261,box55),(29,box19),(87,box18),(116,box21),(58,box57),(58,box58),(29,box59),(29,box60),(29,box61),(29,box62),(29,box63),(29,box64)] [] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box65 : List (Fin 29) := [1,4,7,11,15,23,27]
private noncomputable def pos11 := box65 :: pos9
private noncomputable def neg11 := box65 :: neg0
private noncomputable def mask11 := fullMask 1 box65 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box65 ||| a) eq9
private noncomputable def box66 : List (Fin 29) := [2,6,12,20,21,22,25]
private noncomputable def box67 : List (Fin 29) := [3,10,11,13,17,21,26]
private noncomputable def box68 : List (Fin 29) := [2,9,13,14,19,21,26]
private noncomputable def box69 : List (Fin 29) := [3,6,9,13,19,24,26]
private noncomputable def box70 : List (Fin 29) := [3,9,12,14,17,20,26]
private noncomputable def box71 : List (Fin 29) := [3,9,13,14,19,20,25]
private noncomputable def box72 : List (Fin 29) := [3,6,10,14,20,24,25]
private noncomputable def box73 : List (Fin 29) := [3,8,12,16,17,21,25]
private noncomputable def box74 : List (Fin 29) := [2,6,10,14,20,24,26]
private noncomputable def box75 : List (Fin 29) := [2,10,13,17,18,21,25]
private noncomputable def box76 : List (Fin 29) := [2,10,12,16,19,21,25]
private noncomputable def box77 : List (Fin 29) := [6,8,12,13,17,21,24]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(58,box66),(638,box65),(29,box18),(551,box21),(29,box20),(58,box67),(58,box68),(174,box69),(116,box70),(145,box71),(87,box72),(29,box73),(174,box74),(58,box75),(232,box76),(87,box77)] [] 609
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box78 : List (Fin 29) := [3,4,10,12,15,19,25]
private noncomputable def pos13 := box78 :: pos11
private noncomputable def neg13 := box78 :: neg0
private noncomputable def mask13 := fullMask 1 box78 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box78 ||| a) eq11
private noncomputable def box79 : List (Fin 29) := [2,6,12,13,20,24,26]
private noncomputable def box80 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def box81 : List (Fin 29) := [2,9,14,17,20,21,24]
private noncomputable def box82 : List (Fin 29) := [2,7,11,13,17,23,27]
private noncomputable def box83 : List (Fin 29) := [2,7,11,13,20,23,26]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(29,box79),(58,box80),(232,box78),(29,box20),(29,box19),(145,box18),(203,box21),(29,box81),(29,box82),(58,box83)] [] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box84 : List (Fin 29) := [2,4,7,13,20,21,25]
private noncomputable def pos15 := box84 :: pos13
private noncomputable def neg15 := box84 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [3,4,7,12,17,20,25] [2,5,10,13,16,18,21] [1,3,6,10,18,21,28] [2,4,6,12,19,21,26] [2,4,10,13,16,20,24] [1,4,7,11,15,23,27] [3,4,10,12,15,19,25] [2,4,7,13,20,21,25]
private theorem cached15 : fullMask 1 box84 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box84 ||| a) eq13).trans cached15
private noncomputable def box85 : List (Fin 29) := [3,6,11,12,16,24,27]
private noncomputable def box86 : List (Fin 29) := [3,6,12,16,19,23,24]
private noncomputable def box87 : List (Fin 29) := [3,11,12,14,18,19,26]
private noncomputable def box88 : List (Fin 29) := [1,6,14,17,19,24,26]
private noncomputable def box89 : List (Fin 29) := [3,8,10,12,17,24,26]
private noncomputable def box90 : List (Fin 29) := [3,9,11,15,17,23,24]
private noncomputable def box91 : List (Fin 29) := [3,6,11,14,17,23,26]
private noncomputable def box92 : List (Fin 29) := [6,9,11,12,17,19,26]
private noncomputable def box93 : List (Fin 29) := [1,10,11,17,19,23,26]
private noncomputable def box94 : List (Fin 29) := [3,6,11,12,19,24,26]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(812,box84),(812,box21),(609,box19),(203,box85),(58,box86),(116,box87),(174,box88),(116,box89),(58,box90),(58,box91),(116,box92),(29,box93),(203,box94)] [] 812
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box95 : List (Fin 29) := [2,7,10,11,14,20,21]
private noncomputable def pos17 := box95 :: pos15
private noncomputable def neg17 := box95 :: neg0
private noncomputable def mask17 := fullMask 1 box95 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box95 ||| a) eq15
private noncomputable def box96 : List (Fin 29) := [3,6,9,14,17,22,27]
private noncomputable def box97 : List (Fin 29) := [1,6,12,14,19,25,27]
private noncomputable def box98 : List (Fin 29) := [4,8,9,12,19,23,25]
private noncomputable def box99 : List (Fin 29) := [3,4,13,17,19,24,26]
private noncomputable def box100 : List (Fin 29) := [1,4,12,16,24,25,27]
private noncomputable def box101 : List (Fin 29) := [1,4,9,17,22,25,28]
private noncomputable def box102 : List (Fin 29) := [4,6,9,12,15,25,27]
private noncomputable def box103 : List (Fin 29) := [3,6,12,13,17,23,26]
private noncomputable def box104 : List (Fin 29) := [3,6,9,13,18,25,26]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(58,box96),(319,box97),(1073,box21),(319,box18),(145,box20),(174,box19),(87,box98),(1305,box95),(638,box99),(261,box100),(145,box101),(87,box102),(116,box103),(319,box104)] [] 1218
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box105 : List (Fin 29) := [1,2,4,9,23,25,27]
private noncomputable def pos19 := box105 :: pos17
private noncomputable def neg19 := box105 :: neg0
private noncomputable def mask19 := fullMask 1 box105 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box105 ||| a) eq17
private noncomputable def box106 : List (Fin 29) := [3,9,12,14,19,21,24]
private noncomputable def box107 : List (Fin 29) := [1,11,14,17,19,21,26]
private noncomputable def box108 : List (Fin 29) := [3,7,13,15,17,20,26]
private noncomputable def box109 : List (Fin 29) := [6,9,11,13,17,20,24]
private noncomputable def box110 : List (Fin 29) := [6,9,11,14,17,19,24]
private noncomputable def box111 : List (Fin 29) := [6,7,11,13,17,20,25]
private noncomputable def box112 : List (Fin 29) := [6,10,12,13,17,19,24]
private noncomputable def box113 : List (Fin 29) := [7,11,12,14,18,20,22]
private noncomputable def box114 : List (Fin 29) := [2,7,12,15,20,21,26]
private noncomputable def box115 : List (Fin 29) := [6,7,12,15,19,20,23]
private noncomputable def box116 : List (Fin 29) := [6,8,11,12,15,21,26]
private noncomputable def box117 : List (Fin 29) := [5,7,11,13,15,21,26]
private noncomputable def box118 : List (Fin 29) := [6,7,11,14,16,19,26]
private noncomputable def box119 : List (Fin 29) := [3,6,10,14,17,20,28]
private noncomputable def box120 : List (Fin 29) := [4,6,11,15,17,20,26]
private noncomputable def box121 : List (Fin 29) := [3,10,12,15,19,20,24]
private noncomputable def box122 : List (Fin 29) := [1,10,12,14,20,21,28]
private noncomputable def box123 : List (Fin 29) := [6,10,11,12,15,20,26]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(754,box105),(29,box18),(754,box21),(29,box19),(435,box106),(29,box107),(319,box108),(87,box109),(116,box110),(58,box111),(116,box112),(58,box113),(58,box114),(29,box115),(29,box116),(232,box117),(58,box118),(29,box119),(58,box120),(29,box121),(29,box122),(29,box123)] [] 812
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box124 : List (Fin 29) := [1,2,5,18,20,24,26]
private noncomputable def pos21 := box124 :: pos19
private noncomputable def neg21 := box124 :: neg0
private noncomputable def mask21 := fullMask 1 box124 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box124 ||| a) eq19
private noncomputable def box125 : List (Fin 29) := [2,4,11,17,20,22,28]
private noncomputable def box126 : List (Fin 29) := [4,6,10,13,17,22,26]
private noncomputable def box127 : List (Fin 29) := [3,8,13,14,16,22,25]
private noncomputable def box128 : List (Fin 29) := [4,8,11,16,17,19,25]
private noncomputable def box129 : List (Fin 29) := [3,9,10,12,15,21,28]
private noncomputable def box130 : List (Fin 29) := [3,8,11,13,16,19,28]
private noncomputable def box131 : List (Fin 29) := [3,7,9,12,17,21,28]
private noncomputable def box132 : List (Fin 29) := [4,7,10,12,19,22,25]
private noncomputable def box133 : List (Fin 29) := [4,7,11,13,15,19,28]
private noncomputable def box134 : List (Fin 29) := [4,6,11,13,17,23,25]
private noncomputable def box135 : List (Fin 29) := [3,8,12,13,15,21,27]
private noncomputable def box136 : List (Fin 29) := [6,8,11,14,17,21,23]
private noncomputable def box137 : List (Fin 29) := [6,8,11,12,16,21,25]
private noncomputable def box138 : List (Fin 29) := [4,7,11,14,16,22,25]
private noncomputable def box139 : List (Fin 29) := [4,6,12,15,17,21,25]
private noncomputable def box140 : List (Fin 29) := [3,6,10,14,17,21,27]
private noncomputable def box141 : List (Fin 29) := [3,7,11,13,16,21,27]
private noncomputable def box142 : List (Fin 29) := [4,9,12,13,17,21,24]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(29,box125),(725,box21),(1131,box19),(29,box126),(1798,box124),(58,box96),(174,box127),(29,box128),(29,box129),(377,box130),(551,box131),(609,box132),(116,box133),(464,box134),(261,box135),(232,box136),(29,box137),(203,box138),(290,box139),(29,box140),(348,box141),(58,box142)] [] 1827
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box143 : List (Fin 29) := [2,4,11,13,17,21,25]
private noncomputable def pos23 := box143 :: pos21
private noncomputable def neg23 := box143 :: neg0
private noncomputable def mask23 := fullMask 1 box143 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box143 ||| a) eq21
private noncomputable def box144 : List (Fin 29) := [1,6,12,15,22,24,26]
private noncomputable def box145 : List (Fin 29) := [3,7,10,15,19,23,24]
private noncomputable def box146 : List (Fin 29) := [5,6,10,13,15,20,28]
private noncomputable def box147 : List (Fin 29) := [5,6,11,14,16,18,28]
private noncomputable def box148 : List (Fin 29) := [3,6,9,12,19,25,26]
private noncomputable def box149 : List (Fin 29) := [3,7,9,12,19,23,26]
private noncomputable def box150 : List (Fin 29) := [3,7,12,15,17,20,26]
private noncomputable def box151 : List (Fin 29) := [5,7,11,14,16,19,26]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(58,box144),(609,box143),(174,box19),(435,box18),(551,box21),(116,box145),(29,box146),(29,box147),(29,box148),(319,box149),(145,box150),(29,box151)] [] 609
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box152 : List (Fin 29) := [2,6,7,11,14,19,26]
private noncomputable def pos25 := box152 :: pos23
private noncomputable def neg25 := box152 :: neg0
private noncomputable def mask25 := fullMask 1 box152 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box152 ||| a) eq23
private noncomputable def box153 : List (Fin 29) := [1,8,12,17,21,23,25]
private noncomputable def box154 : List (Fin 29) := [4,9,10,13,18,21,24]
private noncomputable def box155 : List (Fin 29) := [1,5,10,17,21,24,27]
private noncomputable def box156 : List (Fin 29) := [1,4,11,19,21,25,27]
private noncomputable def box157 : List (Fin 29) := [1,4,13,17,20,25,27]
private noncomputable def box158 : List (Fin 29) := [3,4,9,17,21,23,27]
private noncomputable def box159 : List (Fin 29) := [3,8,13,15,20,21,23]
private noncomputable def box160 : List (Fin 29) := [3,5,12,18,21,23,24]
private noncomputable def box161 : List (Fin 29) := [3,5,10,16,20,24,25]
private noncomputable def box162 : List (Fin 29) := [3,9,10,13,20,23,24]
private noncomputable def box163 : List (Fin 29) := [3,5,13,15,21,22,25]
private noncomputable def box164 : List (Fin 29) := [4,10,11,12,15,23,25]
private noncomputable def box165 : List (Fin 29) := [1,4,11,15,23,24,28]
private noncomputable def box166 : List (Fin 29) := [3,9,10,15,18,22,24]
private noncomputable def box167 : List (Fin 29) := [3,10,11,16,17,21,24]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(2146,box19),(8613,box21),(12180,box152),(1972,box153),(1073,box154),(116,box155),(1624,box156),(4901,box157),(551,box158),(290,box159),(232,box160),(493,box161),(3190,box162),(1305,box163),(464,box164),(2146,box165),(841,box166),(2436,box167)] [] 10759
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box168 : List (Fin 29) := [1,5,10,13,15,19,26]
private noncomputable def pos27 := box168 :: pos25
private noncomputable def neg27 := box168 :: neg0
private noncomputable def mask27 := fullMask 1 box168 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box168 ||| a) eq25
private noncomputable def box169 : List (Fin 29) := [3,9,11,12,17,24,25]
private noncomputable def box170 : List (Fin 29) := [4,7,9,12,18,23,25]
private noncomputable def box171 : List (Fin 29) := [2,4,10,12,21,25,28]
private noncomputable def box172 : List (Fin 29) := [3,4,9,16,21,23,27]
private noncomputable def box173 : List (Fin 29) := [2,7,12,17,18,22,25]
private noncomputable def box174 : List (Fin 29) := [2,6,11,17,21,22,25]
private noncomputable def box175 : List (Fin 29) := [2,3,11,16,21,24,28]
private noncomputable def box176 : List (Fin 29) := [3,9,11,14,17,22,24]
private noncomputable def box177 : List (Fin 29) := [3,7,9,14,19,23,25]
private noncomputable def box178 : List (Fin 29) := [4,7,12,14,19,21,23]
private noncomputable def box179 : List (Fin 29) := [2,4,12,16,20,23,27]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(232,box168),(29,box169),(58,box170),(29,box171),(116,box21),(87,box18),(58,box172),(29,box173),(29,box174),(58,box175),(29,box176),(29,box177),(29,box178),(29,box179)] [] 203
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box180 : List (Fin 29) := [4,6,9,11,13,17,22]
private noncomputable def pos29 := box180 :: pos27
private noncomputable def neg29 := box180 :: neg0
private noncomputable def mask29 := fullMask 1 box180 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box180 ||| a) eq27
private noncomputable def box181 : List (Fin 29) := [1,3,14,19,21,26,27]
private noncomputable def box182 : List (Fin 29) := [1,3,16,19,21,25,27]
private noncomputable def box183 : List (Fin 29) := [1,3,12,19,20,25,28]
private noncomputable def box184 : List (Fin 29) := [2,8,15,16,19,21,24]
private noncomputable def box185 : List (Fin 29) := [2,7,10,12,21,24,26]
private noncomputable def box186 : List (Fin 29) := [1,7,10,16,21,24,26]
private noncomputable def box187 : List (Fin 29) := [1,7,11,16,19,24,26]
private noncomputable def box188 : List (Fin 29) := [2,7,12,14,18,24,25]
private noncomputable def box189 : List (Fin 29) := [2,3,12,15,21,24,28]
private noncomputable def box190 : List (Fin 29) := [2,8,12,15,20,21,25]
private noncomputable def box191 : List (Fin 29) := [2,5,10,15,20,25,26]
private noncomputable def box192 : List (Fin 29) := [2,3,10,18,20,24,28]
private noncomputable def box193 : List (Fin 29) := [2,7,10,15,20,23,25]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(1392,box180),(551,box181),(174,box182),(319,box18),(725,box21),(232,box183),(58,box184),(87,box185),(58,box186),(203,box187),(232,box188),(174,box189),(174,box19),(116,box190),(319,box191),(87,box192),(145,box193)] [] 1218
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box194 : List (Fin 29) := [2,3,7,11,13,25,27]
private noncomputable def pos31 := box194 :: pos29
private noncomputable def neg31 := box194 :: neg0
private noncomputable def mask31 : Nat := unionDigits% 29 1 1 mask15 [2,7,10,11,14,20,21] [1,2,4,9,23,25,27] [1,2,5,18,20,24,26] [2,4,11,13,17,21,25] [2,6,7,11,14,19,26] [1,5,10,13,15,19,26] [4,6,9,11,13,17,22] [2,3,7,11,13,25,27]
private theorem cached31 : fullMask 1 box194 ||| mask29 = mask31 := by decide +kernel
private theorem eq31 : fullUnion 1 pos31 = mask31 := (congrArg (fun a => fullMask 1 box194 ||| a) eq29).trans cached31
private noncomputable def box195 : List (Fin 29) := [3,5,9,16,18,23,26]
private noncomputable def box196 : List (Fin 29) := [1,5,15,19,21,24,25]
private noncomputable def box197 : List (Fin 29) := [4,6,10,14,19,22,24]
private noncomputable def box198 : List (Fin 29) := [5,9,10,14,17,19,24]
private noncomputable def box199 : List (Fin 29) := [1,9,10,15,19,24,26]
private noncomputable def box200 : List (Fin 29) := [1,9,12,17,20,21,26]
private noncomputable def box201 : List (Fin 29) := [1,6,12,15,20,24,26]
private noncomputable def box202 : List (Fin 29) := [3,8,13,14,20,21,23]
private noncomputable def box203 : List (Fin 29) := [3,7,12,17,19,21,23]
private noncomputable def box204 : List (Fin 29) := [3,8,14,15,17,20,24]
private noncomputable def box205 : List (Fin 29) := [2,6,10,15,18,23,26]
private noncomputable def box206 : List (Fin 29) := [4,6,9,15,19,21,25]
private noncomputable def box207 : List (Fin 29) := [1,6,13,16,19,23,26]
private noncomputable def box208 : List (Fin 29) := [4,6,11,14,20,21,24]
private noncomputable def box209 : List (Fin 29) := [4,7,10,15,19,20,24]
private noncomputable def box210 : List (Fin 29) := [4,9,12,15,16,19,24]
private noncomputable def box211 : List (Fin 29) := [4,10,12,14,16,21,23]
private noncomputable def box212 : List (Fin 29) := [4,10,12,15,18,20,22]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(377,box195),(377,box196),(8932,box194),(2233,box19),(9541,box21),(2581,box197),(58,box198),(725,box199),(4727,box200),(1276,box201),(58,box202),(232,box203),(754,box204),(1421,box205),(1044,box206),(1827,box207),(2204,box208),(1189,box209),(1189,box210),(2001,box211),(145,box212)] [] 10353
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box213 : List (Fin 29) := [1,7,9,14,17,20,24]
private noncomputable def pos33 := box213 :: pos31
private noncomputable def neg33 := box213 :: neg0
private noncomputable def mask33 := fullMask 1 box213 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box213 ||| a) eq31
private noncomputable def box214 : List (Fin 29) := [2,4,12,16,21,22,27]
private noncomputable def box215 : List (Fin 29) := [4,6,12,13,18,21,25]
private noncomputable def box216 : List (Fin 29) := [3,5,11,13,19,23,26]
private noncomputable def box217 : List (Fin 29) := [3,6,11,12,16,22,27]
private noncomputable def box218 : List (Fin 29) := [3,5,11,12,19,22,27]
private noncomputable def box219 : List (Fin 29) := [2,4,11,12,19,25,28]
private noncomputable def box220 : List (Fin 29) := [2,4,11,13,21,26,27]
private noncomputable def box221 : List (Fin 29) := [2,6,10,13,21,23,26]
private noncomputable def box222 : List (Fin 29) := [3,4,12,13,19,24,27]
private noncomputable def box223 : List (Fin 29) := [3,4,12,15,19,24,26]
private noncomputable def box224 : List (Fin 29) := [4,6,10,13,19,20,26]
private noncomputable def box225 : List (Fin 29) := [3,4,9,16,19,23,27]
private noncomputable def box226 : List (Fin 29) := [2,4,10,15,18,23,28]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(29,box214),(696,box213),(145,box18),(377,box21),(58,box215),(203,box216),(174,box217),(29,box218),(145,box219),(58,box220),(87,box19),(203,box221),(58,box222),(116,box223),(29,box224),(29,box225),(87,box226)] [] 609
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box227 : List (Fin 29) := [3,4,9,11,14,21,27]
private noncomputable def pos35 := box227 :: pos33
private noncomputable def neg35 := box227 :: neg0
private noncomputable def mask35 := fullMask 1 box227 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box227 ||| a) eq33
private noncomputable def box228 : List (Fin 29) := [3,7,9,14,18,22,25]
private noncomputable def box229 : List (Fin 29) := [2,6,11,15,19,23,25]
private noncomputable def box230 : List (Fin 29) := [1,8,10,15,19,24,26]
private noncomputable def box231 : List (Fin 29) := [1,6,10,13,19,23,28]
private noncomputable def box232 : List (Fin 29) := [2,6,10,13,20,23,26]
private noncomputable def box233 : List (Fin 29) := [4,7,10,13,19,21,24]
private noncomputable def box234 : List (Fin 29) := [1,7,12,16,20,24,25]
private noncomputable def box235 : List (Fin 29) := [1,7,12,17,20,23,25]
private noncomputable def box236 : List (Fin 29) := [2,10,13,16,17,20,25]
private noncomputable def box237 : List (Fin 29) := [6,7,10,15,17,19,24]
private noncomputable def box238 : List (Fin 29) := [2,7,10,13,17,25,26]
private noncomputable def box239 : List (Fin 29) := [5,7,10,13,15,20,26]
private noncomputable def box240 : List (Fin 29) := [6,7,10,13,17,19,25]
private noncomputable def box241 : List (Fin 29) := [2,7,12,15,19,23,24]
private noncomputable def box242 : List (Fin 29) := [1,6,12,15,19,24,26]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(783,box21),(29,box228),(116,box229),(783,box227),(58,box230),(29,box231),(261,box232),(29,box233),(174,box234),(203,box235),(145,box236),(29,box19),(29,box237),(116,box238),(29,box239),(29,box240),(174,box241),(348,box242)] [] 812
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box243 : List (Fin 29) := [1,2,6,13,21,25,28]
private noncomputable def pos37 := box243 :: pos35
private noncomputable def neg37 := box243 :: neg0
private noncomputable def mask37 := fullMask 1 box243 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box243 ||| a) eq35
private noncomputable def box244 : List (Fin 29) := [4,6,12,15,16,20,25]
private noncomputable def box245 : List (Fin 29) := [3,7,11,13,16,21,26]
private noncomputable def box246 : List (Fin 29) := [4,7,10,12,17,21,25]
private noncomputable def box247 : List (Fin 29) := [4,7,12,16,18,19,23]
private noncomputable def box248 : List (Fin 29) := [3,5,9,11,20,23,27]
private noncomputable def box249 : List (Fin 29) := [3,5,10,15,18,23,25]
private noncomputable def box250 : List (Fin 29) := [3,5,10,12,17,23,27]
private noncomputable def box251 : List (Fin 29) := [3,5,10,18,20,22,24]
private noncomputable def box252 : List (Fin 29) := [4,8,9,11,16,22,26]
private noncomputable def box253 : List (Fin 29) := [1,4,10,16,22,24,27]
private noncomputable def box254 : List (Fin 29) := [2,5,8,16,20,22,27]
private noncomputable def box255 : List (Fin 29) := [1,8,12,16,20,22,25]
private noncomputable def box256 : List (Fin 29) := [3,8,11,15,17,20,24]
private noncomputable def box257 : List (Fin 29) := [1,5,12,16,19,24,26]
private noncomputable def box258 : List (Fin 29) := [4,5,8,13,18,22,27]
private noncomputable def box259 : List (Fin 29) := [4,7,9,13,17,20,26]
private noncomputable def box260 : List (Fin 29) := [3,5,10,14,18,22,26]
private noncomputable def box261 : List (Fin 29) := [3,7,9,12,18,22,26]
private noncomputable def box262 : List (Fin 29) := [4,7,11,12,18,19,26]
private noncomputable def box263 : List (Fin 29) := [3,5,11,17,19,22,24]
private noncomputable def box264 : List (Fin 29) := [2,4,11,16,21,23,26]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(3683,box18),(4060,box21),(377,box244),(58,box245),(2987,box246),(15834,box243),(5742,box247),(406,box248),(203,box249),(87,box250),(87,box251),(754,box252),(12441,box19),(203,box253),(3045,box254),(493,box255),(7830,box256),(3074,box257),(29,box258),(3973,box259),(3886,box260),(2320,box261),(4814,box262),(5017,box263),(1015,box264)] [] 19894
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box265 : List (Fin 29) := [1,4,8,11,18,24,28]
private noncomputable def pos39 := box265 :: pos37
private noncomputable def neg39 := box265 :: neg0
private noncomputable def mask39 := fullMask 1 box265 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box265 ||| a) eq37
private noncomputable def box266 : List (Fin 29) := [1,5,11,15,19,23,27]
private noncomputable def box267 : List (Fin 29) := [3,7,12,14,17,22,23]
private noncomputable def box268 : List (Fin 29) := [2,6,10,15,19,21,26]
private noncomputable def box269 : List (Fin 29) := [3,6,9,13,19,22,25]
private noncomputable def box270 : List (Fin 29) := [3,5,12,15,17,21,26]
private noncomputable def box271 : List (Fin 29) := [2,5,11,13,20,23,26]
private noncomputable def box272 : List (Fin 29) := [1,5,13,17,19,22,26]
private noncomputable def box273 : List (Fin 29) := [3,7,10,12,17,21,26]
private noncomputable def box274 : List (Fin 29) := [3,7,13,15,16,19,25]
private noncomputable def box275 : List (Fin 29) := [3,7,12,13,15,21,26]
private noncomputable def box276 : List (Fin 29) := [4,7,11,13,16,19,25]
private noncomputable def box277 : List (Fin 29) := [3,7,9,13,16,20,27]
private noncomputable def box278 : List (Fin 29) := [2,4,13,16,20,23,25]
private noncomputable def box279 : List (Fin 29) := [2,5,10,15,17,22,27]
private noncomputable def box280 : List (Fin 29) := [1,6,12,16,20,23,25]
private noncomputable def box281 : List (Fin 29) := [3,6,11,14,16,22,25]
private noncomputable def box282 : List (Fin 29) := [2,3,12,16,20,23,27]
private noncomputable def box283 : List (Fin 29) := [2,7,12,14,19,21,25]
private noncomputable def box284 : List (Fin 29) := [2,5,9,15,19,23,26]
private noncomputable def box285 : List (Fin 29) := [4,6,11,13,17,20,25]
private noncomputable def box286 : List (Fin 29) := [3,7,11,15,17,22,23]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(203,box266),(2436,box19),(2784,box18),(928,box267),(2030,box268),(1624,box269),(5742,box265),(1189,box270),(754,box271),(2784,box21),(1102,box272),(522,box20),(2436,box273),(261,box274),(145,box275),(928,box276),(1334,box277),(1421,box278),(1624,box279),(1479,box280),(174,box281),(145,box282),(2204,box283),(348,box284),(435,box285),(290,box286)] [] 8526
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box287 : List (Fin 29) := [1,8,12,14,19,22,25]
private noncomputable def box288 : List (Fin 29) := [1,8,11,17,19,22,24]
private noncomputable def box289 : List (Fin 29) := [1,5,10,12,19,24,28]
private noncomputable def box290 : List (Fin 29) := [2,8,9,15,19,21,25]
private noncomputable def box291 : List (Fin 29) := [3,5,6,14,20,23,27]
private noncomputable def box292 : List (Fin 29) := [2,4,11,14,18,23,27]
private noncomputable def box293 : List (Fin 29) := [3,5,10,13,17,22,26]
private noncomputable def box294 : List (Fin 29) := [2,4,10,17,21,23,25]
private noncomputable def box295 : List (Fin 29) := [1,4,13,17,19,23,26]
private noncomputable def box296 : List (Fin 29) := [1,4,11,16,21,24,26]
private noncomputable def box297 : List (Fin 29) := [2,7,10,13,16,22,26]
private noncomputable def box298 : List (Fin 29) := [2,7,12,14,17,21,25]
private noncomputable def box299 : List (Fin 29) := [3,6,10,12,18,20,26]
private noncomputable def box300 : List (Fin 29) := [3,6,11,14,18,21,23]
private noncomputable def box301 : List (Fin 29) := [3,6,9,11,16,20,28]
private noncomputable def box302 : List (Fin 29) := [3,6,11,15,19,20,23]
private noncomputable def box303 : List (Fin 29) := [3,7,10,11,20,21,25]
private noncomputable def box304 : List (Fin 29) := [2,7,9,12,15,23,27]
private noncomputable def box305 : List (Fin 29) := [3,7,9,12,15,21,27]
private noncomputable def box306 : List (Fin 29) := [4,7,9,13,15,20,25]
private noncomputable def box307 : List (Fin 29) := [2,6,10,13,18,24,25]
private noncomputable def box308 : List (Fin 29) := [2,3,11,15,17,24,28]
private noncomputable def box309 : List (Fin 29) := [2,6,11,15,18,21,25]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(9251,box287),(8729,box288),(18357,box289),(2378,box290),(5887,box291),(28507,box18),(12325,box292),(13195,box19),(17458,box293),(55129,box21),(2552,box294),(40774,box295),(19720,box296),(6264,box297),(19691,box298),(12615,box299),(4959,box300),(15718,box301),(145,box302),(12499,box303),(16994,box304),(19923,box305),(21460,box306),(13891,box307),(7627,box308),(15109,box309)] [] 96831
private theorem checked41 : leaf41.checkCount tally 6 376740 mask39 pos39 neg0 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq39 checked41
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg0 := SignCertificate.splitExcludes box265 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg0 := SignCertificate.splitExcludes box243 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg0 := SignCertificate.splitExcludes box227 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg0 := SignCertificate.splitExcludes box213 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg0 := SignCertificate.splitExcludes box194 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg0 := SignCertificate.splitExcludes box180 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg0 := SignCertificate.splitExcludes box168 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg0 := SignCertificate.splitExcludes box152 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg0 := SignCertificate.splitExcludes box143 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg0 := SignCertificate.splitExcludes box124 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg0 := SignCertificate.splitExcludes box105 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg0 := SignCertificate.splitExcludes box95 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box84 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box78 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box65 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box55 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box49 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box39 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box30 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box22 (by decide) ok3 ok2
private noncomputable def box310 : List (Fin 29) := [0,2,12,19,22,24,26]
private noncomputable def pos42 := box310 :: pos0
private noncomputable def neg42 := box310 :: seedNeg
private noncomputable def mask42 := fullMask 1 box310 ||| mask0
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box310 ||| a) eq0
private noncomputable def box311 : List (Fin 29) := [1,5,10,13,16,20,25]
private noncomputable def pos43 := box311 :: pos0
private noncomputable def neg43 := box311 :: neg42
private noncomputable def mask43 := fullMask 1 box311 ||| mask0
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box311 ||| a) eq0
private noncomputable def box312 : List (Fin 29) := [3,7,8,13,18,22,28]
private noncomputable def box313 : List (Fin 29) := [3,7,8,15,17,23,27]
private noncomputable def box314 : List (Fin 29) := [4,6,9,11,18,22,28]
private noncomputable def box315 : List (Fin 29) := [4,8,11,15,18,21,24]
private noncomputable def box316 : List (Fin 29) := [3,4,10,15,19,23,28]
private noncomputable def box317 : List (Fin 29) := [4,7,9,15,18,19,28]
private noncomputable def box318 : List (Fin 29) := [3,6,9,15,17,21,28]
private noncomputable def box319 : List (Fin 29) := [3,7,9,14,18,21,27]
private noncomputable def box320 : List (Fin 29) := [4,7,8,12,16,23,28]
private noncomputable def box321 : List (Fin 29) := [4,6,8,12,17,23,28]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(290,box310),(522,box311),(29,box312),(145,box313),(116,box314),(58,box18),(58,box19),(58,box315),(58,box316),(58,box317),(29,box318),(145,box319),(29,box320),(87,box321)] [] 406
private theorem checked44 : leaf44.checkCount tally 6 376740 mask0 pos0 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos0 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq0 checked44
private noncomputable def box322 : List (Fin 29) := [1,3,9,12,17,22,26]
private noncomputable def pos45 := box322 :: pos43
private noncomputable def neg45 := box322 :: neg42
private noncomputable def mask45 := fullMask 1 box322 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box322 ||| a) eq43
private noncomputable def box323 : List (Fin 29) := [4,8,10,16,18,20,25]
private noncomputable def box324 : List (Fin 29) := [5,7,11,15,16,21,25]
private noncomputable def box325 : List (Fin 29) := [2,9,14,16,18,19,28]
private noncomputable def box326 : List (Fin 29) := [4,6,10,15,18,19,28]
private noncomputable def box327 : List (Fin 29) := [5,7,12,17,19,21,23]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(29,box310),(29,box323),(348,box322),(174,box324),(174,box18),(29,box325),(29,box326),(29,box327)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box328 : List (Fin 29) := [4,6,8,9,13,17,23]
private noncomputable def pos47 := box328 :: pos45
private noncomputable def neg47 := box328 :: neg42
private noncomputable def mask47 := fullMask 1 box328 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box328 ||| a) eq45
private noncomputable def box329 : List (Fin 29) := [1,5,11,16,20,25,28]
private noncomputable def box330 : List (Fin 29) := [1,5,13,17,18,27,28]
private noncomputable def box331 : List (Fin 29) := [3,7,11,14,16,21,27]
private noncomputable def box332 : List (Fin 29) := [3,11,14,15,16,21,25]
private noncomputable def box333 : List (Fin 29) := [3,7,12,15,18,20,26]
private noncomputable def box334 : List (Fin 29) := [1,9,14,17,19,21,28]
private noncomputable def box335 : List (Fin 29) := [1,3,15,20,21,27,28]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(203,box310),(290,box328),(87,box329),(29,box330),(87,box331),(29,box332),(29,box333),(29,box334),(58,box335)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box336 : List (Fin 29) := [3,5,10,13,17,18,21]
private noncomputable def pos49 := box336 :: pos47
private noncomputable def neg49 := box336 :: neg42
private noncomputable def mask49 := fullMask 1 box336 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box336 ||| a) eq47
private noncomputable def box337 : List (Fin 29) := [4,8,9,12,16,25,26]
private noncomputable def box338 : List (Fin 29) := [3,6,9,12,16,23,28]
private noncomputable def box339 : List (Fin 29) := [4,7,11,12,16,23,26]
private noncomputable def box340 : List (Fin 29) := [2,4,7,16,22,26,28]
private noncomputable def box341 : List (Fin 29) := [2,4,9,15,20,24,28]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(145,box310),(261,box336),(29,box337),(232,box18),(116,box19),(29,box338),(58,box339),(29,box340),(29,box341)] [(58,box3),(29,box12)] 203
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box342 : List (Fin 29) := [4,7,9,11,13,18,21]
private noncomputable def pos51 := box342 :: pos49
private noncomputable def neg51 := box342 :: neg42
private noncomputable def mask51 := fullMask 1 box342 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box342 ||| a) eq49
private noncomputable def box343 : List (Fin 29) := [2,6,12,15,16,22,28]
private noncomputable def box344 : List (Fin 29) := [2,6,13,16,18,20,28]
private noncomputable def box345 : List (Fin 29) := [3,5,9,15,17,22,28]
private noncomputable def box346 : List (Fin 29) := [2,5,9,16,17,24,28]
private noncomputable def box347 : List (Fin 29) := [3,5,8,15,17,23,28]
private noncomputable def box348 : List (Fin 29) := [3,7,10,15,17,24,25]
private noncomputable def box349 : List (Fin 29) := [3,6,12,15,17,20,27]
private noncomputable def box350 : List (Fin 29) := [3,5,6,16,20,25,28]
private noncomputable def box351 : List (Fin 29) := [3,6,10,15,16,25,26]
private noncomputable def box352 : List (Fin 29) := [1,6,10,16,19,24,28]
private noncomputable def box353 : List (Fin 29) := [2,6,14,16,20,22,25]
private noncomputable def box354 : List (Fin 29) := [1,4,14,17,20,24,28]
private noncomputable def box355 : List (Fin 29) := [3,9,13,15,17,20,25]
private noncomputable def box356 : List (Fin 29) := [3,5,13,16,18,24,25]
private noncomputable def box357 : List (Fin 29) := [1,5,11,16,20,24,28]
private noncomputable def box358 : List (Fin 29) := [1,5,13,16,18,25,28]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(203,box343),(493,box344),(16733,box310),(145,box345),(1479,box346),(19604,box342),(10469,box347),(493,box348),(7308,box19),(3161,box349),(3103,box350),(1044,box351),(1276,box352),(9628,box18),(1189,box353),(2320,box20),(493,box354),(1537,box355),(145,box356),(493,box357),(1943,box358)] [] 20097
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box359 : List (Fin 29) := [1,8,10,14,15,17,23]
private noncomputable def pos53 := box359 :: pos51
private noncomputable def neg53 := box359 :: neg42
private noncomputable def mask53 := fullMask 1 box359 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box359 ||| a) eq51
private noncomputable def box360 : List (Fin 29) := [4,6,9,13,18,21,27]
private noncomputable def box361 : List (Fin 29) := [3,6,7,12,18,25,28]
private noncomputable def box362 : List (Fin 29) := [3,5,7,11,20,26,28]
private noncomputable def box363 : List (Fin 29) := [4,6,9,13,16,21,28]
private noncomputable def box364 : List (Fin 29) := [4,5,9,13,19,22,27]
private noncomputable def box365 : List (Fin 29) := [3,6,11,16,20,21,25]
private noncomputable def box366 : List (Fin 29) := [2,5,7,13,21,25,28]
private noncomputable def box367 : List (Fin 29) := [3,5,9,13,18,22,28]
private noncomputable def box368 : List (Fin 29) := [4,5,11,13,19,21,27]
private noncomputable def box369 : List (Fin 29) := [4,7,11,15,18,20,25]
private noncomputable def box370 : List (Fin 29) := [3,4,7,17,21,25,27]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(145,box310),(29,box360),(232,box359),(58,box361),(58,box362),(29,box363),(29,box364),(29,box365),(58,box18),(29,box366),(29,box367),(58,box368),(29,box369),(29,box370)] [] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box371 : List (Fin 29) := [3,4,7,12,16,21,25]
private noncomputable def pos55 := box371 :: pos53
private noncomputable def neg55 := box371 :: neg42
private noncomputable def mask55 : Nat := unionDigits% 29 1 1 seedMask [0,5,8,16,18,22,28] [1,5,10,13,16,20,25] [1,3,9,12,17,22,26] [4,6,8,9,13,17,23] [3,5,10,13,17,18,21] [4,7,9,11,13,18,21] [1,8,10,14,15,17,23] [3,4,7,12,16,21,25]
private theorem cached55 : fullMask 1 box371 ||| mask53 = mask55 := by decide +kernel
private theorem eq55 : fullUnion 1 pos55 = mask55 := (congrArg (fun a => fullMask 1 box371 ||| a) eq53).trans cached55
private noncomputable def box372 : List (Fin 29) := [2,6,10,13,18,22,28]
private noncomputable def box373 : List (Fin 29) := [5,10,11,17,18,20,23]
private noncomputable def box374 : List (Fin 29) := [4,6,11,16,17,20,26]
private noncomputable def box375 : List (Fin 29) := [2,9,10,16,17,20,28]
private noncomputable def box376 : List (Fin 29) := [2,9,11,13,18,20,28]
private noncomputable def box377 : List (Fin 29) := [1,10,11,16,20,22,27]
private noncomputable def box378 : List (Fin 29) := [1,9,11,15,19,22,28]
private noncomputable def box379 : List (Fin 29) := [1,7,11,17,19,22,28]
private noncomputable def box380 : List (Fin 29) := [2,5,11,14,18,22,28]
private noncomputable def box381 : List (Fin 29) := [1,5,11,17,19,24,28]
private noncomputable def box382 : List (Fin 29) := [2,6,10,17,18,23,26]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(174,box372),(435,box310),(1363,box371),(609,box18),(725,box19),(145,box373),(87,box374),(87,box375),(58,box376),(29,box377),(203,box378),(58,box379),(116,box380),(319,box381),(145,box382)] [(348,box12)] 1015
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box383 : List (Fin 29) := [1,5,9,16,18,21,22]
private noncomputable def pos57 := box383 :: pos55
private noncomputable def neg57 := box383 :: neg42
private noncomputable def mask57 := fullMask 1 box383 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box383 ||| a) eq55
private noncomputable def box384 : List (Fin 29) := [3,6,8,13,15,25,28]
private noncomputable def box385 : List (Fin 29) := [4,7,11,14,15,19,28]
private noncomputable def box386 : List (Fin 29) := [3,6,10,12,14,25,28]
private noncomputable def box387 : List (Fin 29) := [2,4,11,14,17,25,28]
private noncomputable def box388 : List (Fin 29) := [3,7,10,15,19,20,26]
private noncomputable def box389 : List (Fin 29) := [4,7,11,13,17,20,26]
private noncomputable def box390 : List (Fin 29) := [2,7,8,12,17,25,28]
private noncomputable def box391 : List (Fin 29) := [3,7,8,12,17,24,27]
private noncomputable def box392 : List (Fin 29) := [3,5,8,12,19,25,27]
private noncomputable def box393 : List (Fin 29) := [4,8,11,13,19,20,25]
private noncomputable def box394 : List (Fin 29) := [2,7,11,13,19,20,28]
private noncomputable def box395 : List (Fin 29) := [4,7,10,13,16,19,28]
private noncomputable def box396 : List (Fin 29) := [2,7,10,11,19,24,27]
private noncomputable def box397 : List (Fin 29) := [3,6,7,11,19,25,28]
private noncomputable def box398 : List (Fin 29) := [3,4,10,13,19,23,28]
private noncomputable def box399 : List (Fin 29) := [3,6,11,12,15,25,27]
private noncomputable def box400 : List (Fin 29) := [2,4,10,12,19,26,28]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(16530,box310),(41876,box383),(12441,box384),(3625,box385),(9106,box19),(15167,box18),(1044,box386),(8410,box387),(4785,box388),(15080,box389),(6061,box390),(5336,box391),(29,box392),(1769,box393),(551,box394),(1392,box395),(319,box396),(203,box397),(6119,box398),(7395,box399),(957,box400)] [(3451,box21)] 37352
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box401 : List (Fin 29) := [2,4,5,8,17,21,28]
private noncomputable def pos59 := box401 :: pos57
private noncomputable def neg59 := box401 :: neg42
private noncomputable def mask59 := fullMask 1 box401 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box401 ||| a) eq57
private noncomputable def box402 : List (Fin 29) := [6,8,10,12,18,23,24]
private noncomputable def box403 : List (Fin 29) := [5,7,11,15,18,20,24]
private noncomputable def box404 : List (Fin 29) := [6,7,11,14,18,20,24]
private noncomputable def box405 : List (Fin 29) := [3,7,12,17,18,20,25]
private noncomputable def box406 : List (Fin 29) := [6,7,10,13,16,22,25]
private noncomputable def box407 : List (Fin 29) := [1,10,12,18,19,24,25]
private noncomputable def box408 : List (Fin 29) := [3,6,12,16,18,20,26]
private noncomputable def box409 : List (Fin 29) := [1,6,13,16,20,24,26]
private noncomputable def box410 : List (Fin 29) := [1,7,11,16,20,24,26]
private noncomputable def box411 : List (Fin 29) := [1,8,12,18,20,22,26]
private noncomputable def box412 : List (Fin 29) := [1,12,14,18,19,22,25]
private noncomputable def box413 : List (Fin 29) := [1,7,11,15,19,23,27]
private noncomputable def box414 : List (Fin 29) := [3,7,11,13,19,22,25]
private noncomputable def box415 : List (Fin 29) := [1,7,13,16,19,22,27]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(174,box310),(29,box402),(812,box401),(725,box19),(58,box403),(29,box404),(87,box405),(174,box406),(174,box407),(232,box408),(290,box409),(58,box410),(58,box411),(58,box412),(58,box413),(319,box414),(29,box415)] [] 812
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box416 : List (Fin 29) := [1,4,5,11,18,23,27]
private noncomputable def pos61 := box416 :: pos59
private noncomputable def neg61 := box416 :: neg42
private noncomputable def mask61 := fullMask 1 box416 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box416 ||| a) eq59
private noncomputable def box417 : List (Fin 29) := [6,8,10,12,16,20,26]
private noncomputable def box418 : List (Fin 29) := [5,8,9,13,16,21,26]
private noncomputable def box419 : List (Fin 29) := [3,7,10,15,19,21,25]
private noncomputable def box420 : List (Fin 29) := [3,8,12,16,17,20,25]
private noncomputable def box421 : List (Fin 29) := [7,10,12,14,17,21,22]
private noncomputable def box422 : List (Fin 29) := [2,8,11,17,19,21,25]
private noncomputable def box423 : List (Fin 29) := [2,9,12,14,17,21,26]
private noncomputable def box424 : List (Fin 29) := [2,7,9,13,17,22,28]
private noncomputable def box425 : List (Fin 29) := [2,7,10,14,17,21,28]
private noncomputable def box426 : List (Fin 29) := [2,8,10,13,17,21,28]
private noncomputable def box427 : List (Fin 29) := [3,6,13,14,16,22,26]
private noncomputable def box428 : List (Fin 29) := [5,9,12,16,19,20,22]
private noncomputable def box429 : List (Fin 29) := [5,7,12,14,16,20,25]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(232,box310),(609,box416),(58,box417),(87,box418),(290,box419),(203,box420),(203,box18),(174,box19),(29,box421),(29,box422),(116,box423),(174,box424),(29,box425),(29,box426),(116,box427),(58,box428),(87,box429)] [] 609
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box430 : List (Fin 29) := [3,6,8,13,14,18,23]
private noncomputable def pos63 := box430 :: pos61
private noncomputable def neg63 := box430 :: neg42
private noncomputable def mask63 := fullMask 1 box430 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box430 ||| a) eq61
private noncomputable def box431 : List (Fin 29) := [2,5,9,17,20,21,28]
private noncomputable def box432 : List (Fin 29) := [1,7,10,16,19,22,28]
private noncomputable def box433 : List (Fin 29) := [1,4,9,16,20,26,28]
private noncomputable def box434 : List (Fin 29) := [1,4,11,15,21,24,28]
private noncomputable def box435 : List (Fin 29) := [5,7,10,11,17,22,26]
private noncomputable def box436 : List (Fin 29) := [1,5,11,16,20,24,27]
private noncomputable def box437 : List (Fin 29) := [5,6,9,11,17,21,28]
private noncomputable def box438 : List (Fin 29) := [4,7,9,12,16,21,27]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(58,box431),(145,box310),(261,box430),(29,box432),(58,box19),(29,box433),(58,box434),(29,box435),(87,box436),(29,box437),(58,box438)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box439 : List (Fin 29) := [3,7,9,10,13,18,25]
private noncomputable def pos65 := box439 :: pos63
private noncomputable def neg65 := box439 :: neg42
private noncomputable def mask65 := fullMask 1 box439 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box439 ||| a) eq63
private noncomputable def box440 : List (Fin 29) := [2,6,12,14,16,21,28]
private noncomputable def box441 : List (Fin 29) := [2,6,11,16,17,21,27]
private noncomputable def box442 : List (Fin 29) := [2,5,12,16,17,21,28]
private noncomputable def box443 : List (Fin 29) := [3,4,8,16,21,22,28]
private noncomputable def box444 : List (Fin 29) := [1,5,12,16,21,22,28]
private noncomputable def box445 : List (Fin 29) := [1,5,14,16,19,22,28]
private noncomputable def box446 : List (Fin 29) := [1,4,16,17,21,22,28]
private noncomputable def box447 : List (Fin 29) := [2,4,12,16,20,22,27]
private noncomputable def box448 : List (Fin 29) := [4,8,12,15,17,22,23]
private noncomputable def box449 : List (Fin 29) := [1,5,11,15,20,23,28]
private noncomputable def box450 : List (Fin 29) := [4,6,8,15,16,22,27]
private noncomputable def box451 : List (Fin 29) := [4,6,8,14,17,23,26]
private noncomputable def box452 : List (Fin 29) := [5,6,12,16,19,21,23]
private noncomputable def box453 : List (Fin 29) := [2,4,12,15,19,23,27]
private noncomputable def box454 : List (Fin 29) := [4,6,14,16,17,21,24]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(2117,box310),(6554,box439),(232,box440),(783,box441),(812,box442),(1305,box20),(2929,box18),(29,box443),(261,box444),(667,box445),(1334,box446),(406,box447),(232,box448),(1943,box449),(232,box450),(580,box451),(290,box452),(928,box453),(232,box454)] [] 5278
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box455 : List (Fin 29) := [1,7,11,12,14,21,24]
private noncomputable def pos67 := box455 :: pos65
private noncomputable def neg67 := box455 :: neg42
private noncomputable def mask67 := fullMask 1 box455 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box455 ||| a) eq65
private noncomputable def box456 : List (Fin 29) := [3,6,10,13,17,20,28]
private noncomputable def box457 : List (Fin 29) := [2,5,8,15,18,23,28]
private noncomputable def box458 : List (Fin 29) := [2,4,8,15,18,25,28]
private noncomputable def box459 : List (Fin 29) := [3,5,10,16,19,23,25]
private noncomputable def box460 : List (Fin 29) := [3,5,9,13,18,23,27]
private noncomputable def box461 : List (Fin 29) := [3,5,9,16,19,22,26]
private noncomputable def box462 : List (Fin 29) := [2,4,10,16,19,23,27]
private noncomputable def box463 : List (Fin 29) := [4,6,9,16,18,20,26]
private noncomputable def box464 : List (Fin 29) := [3,5,8,15,17,22,28]
private noncomputable def box465 : List (Fin 29) := [4,5,8,13,17,22,28]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(87,box310),(203,box455),(58,box456),(58,box19),(58,box18),(29,box457),(29,box458),(29,box459),(29,box460),(29,box461),(58,box462),(87,box463),(58,box464),(29,box465)] [] 203
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box466 : List (Fin 29) := [3,6,8,10,14,16,27]
private noncomputable def pos69 := box466 :: pos67
private noncomputable def neg69 := box466 :: neg42
private noncomputable def mask69 := fullMask 1 box466 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box466 ||| a) eq67
private noncomputable def box467 : List (Fin 29) := [1,5,13,15,20,22,28]
private noncomputable def box468 : List (Fin 29) := [1,7,12,17,21,23,25]
private noncomputable def box469 : List (Fin 29) := [1,9,14,17,18,23,25]
private noncomputable def box470 : List (Fin 29) := [1,9,11,18,19,24,25]
private noncomputable def box471 : List (Fin 29) := [3,5,12,18,19,21,25]
private noncomputable def box472 : List (Fin 29) := [2,5,14,17,18,23,25]
private noncomputable def box473 : List (Fin 29) := [1,5,8,14,21,25,28]
private noncomputable def box474 : List (Fin 29) := [1,4,11,17,20,23,28]
private noncomputable def box475 : List (Fin 29) := [1,4,9,18,20,24,28]
private noncomputable def box476 : List (Fin 29) := [2,7,13,15,19,21,25]
private noncomputable def box477 : List (Fin 29) := [2,7,12,15,20,21,25]
private noncomputable def box478 : List (Fin 29) := [4,7,11,13,17,21,25]
private noncomputable def box479 : List (Fin 29) := [5,8,11,13,18,21,23]
private noncomputable def box480 : List (Fin 29) := [5,7,9,15,18,20,25]
private noncomputable def box481 : List (Fin 29) := [1,9,12,18,20,22,25]
private noncomputable def box482 : List (Fin 29) := [4,5,9,15,19,23,25]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(1769,box466),(319,box467),(1102,box310),(203,box468),(29,box469),(58,box470),(29,box471),(87,box472),(319,box20),(58,box473),(435,box474),(261,box475),(203,box476),(29,box477),(319,box478),(261,box479),(319,box480),(58,box481),(29,box482)] [] 1421
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box483 : List (Fin 29) := [1,5,7,9,13,25,28]
private noncomputable def pos71 := box483 :: pos69
private noncomputable def neg71 := box483 :: neg42
private noncomputable def mask71 : Nat := unionDigits% 29 1 1 mask55 [1,5,9,16,18,21,22] [2,4,5,8,17,21,28] [1,4,5,11,18,23,27] [3,6,8,13,14,18,23] [3,7,9,10,13,18,25] [1,7,11,12,14,21,24] [3,6,8,10,14,16,27] [1,5,7,9,13,25,28]
private theorem cached71 : fullMask 1 box483 ||| mask69 = mask71 := by decide +kernel
private theorem eq71 : fullUnion 1 pos71 = mask71 := (congrArg (fun a => fullMask 1 box483 ||| a) eq69).trans cached71
private noncomputable def box484 : List (Fin 29) := [3,6,8,14,19,21,27]
private noncomputable def box485 : List (Fin 29) := [3,6,12,17,18,21,24]
private noncomputable def box486 : List (Fin 29) := [3,6,11,16,17,20,26]
private noncomputable def box487 : List (Fin 29) := [3,6,10,15,17,21,26]
private noncomputable def box488 : List (Fin 29) := [3,9,11,16,18,21,23]
private noncomputable def box489 : List (Fin 29) := [4,8,11,15,17,21,23]
private noncomputable def box490 : List (Fin 29) := [4,9,11,14,17,21,23]
private noncomputable def box491 : List (Fin 29) := [4,10,14,15,17,20,22]
private noncomputable def box492 : List (Fin 29) := [2,6,14,15,17,20,27]
private noncomputable def box493 : List (Fin 29) := [2,8,12,15,18,19,27]
private noncomputable def box494 : List (Fin 29) := [2,4,15,16,19,22,26]
private noncomputable def box495 : List (Fin 29) := [2,4,12,15,19,22,27]
private noncomputable def box496 : List (Fin 29) := [3,4,13,16,18,22,26]
private noncomputable def box497 : List (Fin 29) := [3,8,11,16,18,20,24]
private noncomputable def box498 : List (Fin 29) := [4,8,12,14,18,20,23]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(435,box310),(1015,box483),(406,box18),(58,box484),(145,box485),(261,box486),(87,box487),(406,box488),(290,box489),(29,box490),(174,box19),(145,box491),(58,box492),(116,box493),(203,box494),(203,box495),(29,box496),(29,box497),(116,box498)] [] 1015
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box499 : List (Fin 29) := [2,3,5,12,20,24,26]
private noncomputable def pos73 := box499 :: pos71
private noncomputable def neg73 := box499 :: neg42
private noncomputable def mask73 := fullMask 1 box499 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box499 ||| a) eq71
private noncomputable def box500 : List (Fin 29) := [4,6,8,14,18,19,28]
private noncomputable def box501 : List (Fin 29) := [4,7,8,15,17,22,25]
private noncomputable def box502 : List (Fin 29) := [1,8,13,17,19,22,25]
private noncomputable def box503 : List (Fin 29) := [2,6,8,13,18,22,28]
private noncomputable def box504 : List (Fin 29) := [1,7,11,16,18,21,28]
private noncomputable def box505 : List (Fin 29) := [4,6,13,15,17,19,25]
private noncomputable def box506 : List (Fin 29) := [4,7,11,14,17,19,25]
private noncomputable def box507 : List (Fin 29) := [1,7,11,13,19,22,28]
private noncomputable def box508 : List (Fin 29) := [4,6,11,12,19,21,25]
private noncomputable def box509 : List (Fin 29) := [4,6,9,13,18,22,25]
private noncomputable def box510 : List (Fin 29) := [4,6,10,13,18,21,25]
private noncomputable def box511 : List (Fin 29) := [1,6,13,17,19,22,26]
private noncomputable def box512 : List (Fin 29) := [5,8,11,15,17,21,22]
private noncomputable def box513 : List (Fin 29) := [4,6,8,13,17,21,27]
private noncomputable def box514 : List (Fin 29) := [4,6,11,15,18,22,23]
private noncomputable def box515 : List (Fin 29) := [3,6,9,12,17,21,28]
private noncomputable def box516 : List (Fin 29) := [3,6,9,16,19,21,25]
private noncomputable def box517 : List (Fin 29) := [1,7,10,16,19,21,28]
private noncomputable def box518 : List (Fin 29) := [4,8,13,15,17,19,23]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(464,box500),(2958,box19),(3335,box499),(493,box501),(1073,box502),(319,box503),(1595,box504),(29,box505),(783,box506),(551,box507),(87,box508),(377,box509),(464,box510),(203,box511),(203,box512),(377,box513),(580,box18),(435,box514),(232,box515),(87,box516),(232,box517),(116,box20),(145,box518)] [] 3654
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box519 : List (Fin 29) := [3,7,8,11,17,21,23]
private noncomputable def pos75 := box519 :: pos73
private noncomputable def neg75 := box519 :: neg42
private noncomputable def mask75 := fullMask 1 box519 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box519 ||| a) eq73
private noncomputable def box520 : List (Fin 29) := [1,5,10,13,18,25,28]
private noncomputable def box521 : List (Fin 29) := [1,5,9,16,20,24,27]
private noncomputable def box522 : List (Fin 29) := [2,7,11,14,18,20,26]
private noncomputable def box523 : List (Fin 29) := [4,5,6,14,18,24,28]
private noncomputable def box524 : List (Fin 29) := [1,4,13,17,19,25,26]
private noncomputable def box525 : List (Fin 29) := [4,5,13,14,17,21,25]
private noncomputable def box526 : List (Fin 29) := [4,5,9,13,16,22,27]
private noncomputable def box527 : List (Fin 29) := [4,6,9,12,16,21,27]
private noncomputable def box528 : List (Fin 29) := [4,6,11,15,16,19,26]
private noncomputable def box529 : List (Fin 29) := [3,4,11,15,18,20,28]
private noncomputable def box530 : List (Fin 29) := [3,6,12,15,16,20,26]
private noncomputable def box531 : List (Fin 29) := [1,4,13,15,20,22,28]
private noncomputable def box532 : List (Fin 29) := [2,6,9,14,18,20,28]
private noncomputable def box533 : List (Fin 29) := [2,4,10,14,16,25,28]
private noncomputable def box534 : List (Fin 29) := [2,4,7,15,19,24,28]
private noncomputable def box535 : List (Fin 29) := [4,6,10,14,17,20,25]
private noncomputable def box536 : List (Fin 29) := [2,6,12,16,18,21,25]
private noncomputable def box537 : List (Fin 29) := [1,6,13,15,18,22,27]
private noncomputable def box538 : List (Fin 29) := [1,5,13,16,19,22,27]
private noncomputable def box539 : List (Fin 29) := [1,4,13,16,18,25,27]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(43558,box520),(20010,box521),(50315,box310),(3712,box522),(406,box523),(31523,box19),(8903,box18),(1073,box524),(4060,box525),(81838,box519),(15950,box526),(1247,box527),(27405,box528),(667,box529),(8236,box530),(12992,box531),(22011,box532),(5916,box533),(5191,box534),(14210,box535),(3596,box536),(4727,box537),(6757,box538),(1624,box539)] [] 90741
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box540 : List (Fin 29) := [1,4,10,13,17,23,28]
private noncomputable def pos77 := box540 :: pos75
private noncomputable def neg77 := box540 :: neg42
private noncomputable def mask77 := fullMask 1 box540 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box540 ||| a) eq75
private noncomputable def box541 : List (Fin 29) := [3,5,8,15,18,21,27]
private noncomputable def box542 : List (Fin 29) := [3,5,9,14,19,21,26]
private noncomputable def box543 : List (Fin 29) := [2,7,10,14,16,22,26]
private noncomputable def box544 : List (Fin 29) := [3,7,9,13,18,22,25]
private noncomputable def box545 : List (Fin 29) := [3,5,11,15,18,21,25]
private noncomputable def box546 : List (Fin 29) := [2,7,11,15,18,22,24]
private noncomputable def box547 : List (Fin 29) := [1,8,12,16,17,22,26]
private noncomputable def box548 : List (Fin 29) := [2,7,9,14,19,21,26]
private noncomputable def box549 : List (Fin 29) := [2,5,11,15,19,22,25]
private noncomputable def box550 : List (Fin 29) := [5,7,9,12,16,20,26]
private noncomputable def box551 : List (Fin 29) := [3,8,12,15,16,19,25]
private noncomputable def box552 : List (Fin 29) := [2,6,9,16,19,22,25]
private noncomputable def box553 : List (Fin 29) := [2,7,9,14,16,20,28]
private noncomputable def box554 : List (Fin 29) := [2,7,9,15,19,22,25]
private noncomputable def box555 : List (Fin 29) := [2,6,9,14,18,21,27]
private noncomputable def box556 : List (Fin 29) := [3,6,11,12,18,21,26]
private noncomputable def box557 : List (Fin 29) := [2,7,10,12,16,21,28]
private noncomputable def box558 : List (Fin 29) := [3,7,11,12,16,20,27]
private noncomputable def box559 : List (Fin 29) := [3,8,11,12,16,19,27]
private noncomputable def box560 : List (Fin 29) := [4,7,9,11,18,21,26]
private noncomputable def box561 : List (Fin 29) := [5,7,12,15,18,19,22]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(319,box541),(232,box19),(3016,box540),(783,box310),(261,box542),(2233,box18),(290,box543),(232,box544),(1392,box545),(232,box546),(232,box547),(261,box548),(261,box549),(783,box550),(377,box551),(406,box552),(58,box553),(580,box554),(203,box555),(406,box556),(174,box557),(174,box558),(87,box559),(232,box560),(232,box561)] [] 3248
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box562 : List (Fin 29) := [1,7,11,13,17,24,26]
private noncomputable def box563 : List (Fin 29) := [1,7,11,12,19,23,26]
private noncomputable def box564 : List (Fin 29) := [1,7,10,17,18,20,27]
private noncomputable def box565 : List (Fin 29) := [1,7,10,15,19,21,26]
private noncomputable def box566 : List (Fin 29) := [1,7,10,14,21,22,25]
private noncomputable def box567 : List (Fin 29) := [2,6,11,13,16,23,25]
private noncomputable def box568 : List (Fin 29) := [1,4,5,20,23,25,27]
private noncomputable def box569 : List (Fin 29) := [1,3,5,17,21,27,28]
private noncomputable def box570 : List (Fin 29) := [3,4,5,12,22,25,28]
private noncomputable def box571 : List (Fin 29) := [0,6,13,14,19,25,27]
private noncomputable def box572 : List (Fin 29) := [2,4,9,15,18,20,28]
private noncomputable def box573 : List (Fin 29) := [3,4,14,16,18,20,24]
private noncomputable def box574 : List (Fin 29) := [3,9,13,15,17,18,22]
private noncomputable def box575 : List (Fin 29) := [3,4,10,13,18,22,26]
private noncomputable def box576 : List (Fin 29) := [2,7,11,14,17,21,24]
private noncomputable def box577 : List (Fin 29) := [2,5,12,14,19,21,24]
private noncomputable def box578 : List (Fin 29) := [2,5,9,14,17,22,26]
private noncomputable def box579 : List (Fin 29) := [3,5,9,11,15,23,27]
private noncomputable def box580 : List (Fin 29) := [4,5,8,12,15,20,28]
private noncomputable def box581 : List (Fin 29) := [4,6,8,11,15,19,28]
private noncomputable def box582 : List (Fin 29) := [4,6,8,12,18,21,25]
private noncomputable def box583 : List (Fin 29) := [4,7,8,13,17,20,25]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(9309,box562),(3712,box563),(8323,box564),(21547,box565),(7192,box566),(17893,box567),(3712,box568),(11368,box569),(5075,box570),(4205,box571),(8352,box572),(2494,box573),(22301,box574),(551,box575),(4176,box576),(4698,box577),(24302,box310),(5742,box578),(23374,box579),(16472,box19),(11194,box580),(6699,box581),(20184,box18),(16182,box582),(10904,box583)] [] 65163
private theorem checked79 : leaf79.checkCount tally 6 376740 mask77 pos77 neg42 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq77 checked79
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg42 := SignCertificate.splitExcludes box540 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg42 := SignCertificate.splitExcludes box519 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg42 := SignCertificate.splitExcludes box499 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg42 := SignCertificate.splitExcludes box483 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg42 := SignCertificate.splitExcludes box466 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg42 := SignCertificate.splitExcludes box455 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg42 := SignCertificate.splitExcludes box439 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg42 := SignCertificate.splitExcludes box430 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg42 := SignCertificate.splitExcludes box416 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg42 := SignCertificate.splitExcludes box401 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg42 := SignCertificate.splitExcludes box383 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg42 := SignCertificate.splitExcludes box371 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg42 := SignCertificate.splitExcludes box359 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg42 := SignCertificate.splitExcludes box342 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg42 := SignCertificate.splitExcludes box336 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg42 := SignCertificate.splitExcludes box328 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg42 := SignCertificate.splitExcludes box322 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos0 neg42 := SignCertificate.splitExcludes box311 (by decide) ok45 ok44
private noncomputable def box584 : List (Fin 29) := [3,4,7,12,17,20,22]
private noncomputable def pos80 := box584 :: pos42
private noncomputable def neg80 := box584 :: seedNeg
private noncomputable def mask80 := fullMask 1 box584 ||| mask42
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box584 ||| a) eq42
private noncomputable def box585 : List (Fin 29) := [2,7,10,14,18,24,26]
private noncomputable def box586 : List (Fin 29) := [1,6,11,16,19,24,28]
private noncomputable def box587 : List (Fin 29) := [1,5,11,16,21,24,28]
private noncomputable def box588 : List (Fin 29) := [2,5,9,13,19,24,28]
private noncomputable def box589 : List (Fin 29) := [2,8,11,13,18,24,26]
private noncomputable def box590 : List (Fin 29) := [2,6,9,16,19,25,26]
private noncomputable def box591 : List (Fin 29) := [2,7,14,16,18,21,26]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(29,box585),(58,box20),(232,box584),(58,box18),(116,box586),(29,box587),(145,box19),(58,box588),(58,box589),(29,box590),(29,box591)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask42 pos42 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos42 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq42 checked81
private noncomputable def box592 : List (Fin 29) := [0,6,8,13,17,25,28]
private noncomputable def pos82 := box592 :: pos80
private noncomputable def neg82 := box592 :: seedNeg
private noncomputable def mask82 := fullMask 1 box592 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box592 ||| a) eq80
private noncomputable def box593 : List (Fin 29) := [3,7,9,11,14,18,21]
private noncomputable def pos83 := box593 :: pos80
private noncomputable def neg83 := box593 :: neg82
private noncomputable def mask83 := fullMask 1 box593 ||| mask80
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box593 ||| a) eq80
private noncomputable def box594 : List (Fin 29) := [2,5,10,16,20,24,26]
private noncomputable def box595 : List (Fin 29) := [2,4,11,17,19,24,27]
private noncomputable def box596 : List (Fin 29) := [2,5,11,16,20,23,26]
private noncomputable def box597 : List (Fin 29) := [1,4,11,16,22,25,28]
private noncomputable def box598 : List (Fin 29) := [2,4,10,15,19,24,28]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(116,box20),(232,box593),(116,box18),(87,box592),(29,box594),(58,box595),(29,box19),(58,box596),(58,box597),(58,box598)] [] 203
private theorem checked84 : leaf84.checkCount tally 6 376740 mask80 pos80 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos80 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq80 checked84
private noncomputable def box599 : List (Fin 29) := [1,3,7,16,19,21,26]
private noncomputable def pos85 := box599 :: pos83
private noncomputable def neg85 := box599 :: neg82
private noncomputable def mask85 := fullMask 1 box599 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box599 ||| a) eq83
private noncomputable def box600 : List (Fin 29) := [4,8,10,14,18,22,24]
private noncomputable def box601 : List (Fin 29) := [2,5,10,12,18,25,28]
private noncomputable def box602 : List (Fin 29) := [5,10,11,13,18,20,24]
private noncomputable def box603 : List (Fin 29) := [4,9,11,15,18,20,24]
private noncomputable def box604 : List (Fin 29) := [4,9,12,14,18,20,24]
private noncomputable def box605 : List (Fin 29) := [2,6,12,15,20,24,25]
private noncomputable def box606 : List (Fin 29) := [4,6,11,12,20,23,25]
private noncomputable def box607 : List (Fin 29) := [4,6,9,11,15,24,28]
private noncomputable def box608 : List (Fin 29) := [4,5,11,12,18,21,28]
private noncomputable def box609 : List (Fin 29) := [2,6,11,12,20,23,27]
private noncomputable def box610 : List (Fin 29) := [2,5,11,12,22,24,27]
private noncomputable def box611 : List (Fin 29) := [2,5,8,13,20,24,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(87,box600),(464,box19),(870,box599),(348,box592),(87,box601),(145,box602),(29,box603),(58,box604),(58,box605),(116,box606),(58,box607),(203,box608),(29,box609),(58,box610),(116,box611)] [(203,box9)] 609
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box612 : List (Fin 29) := [1,4,9,12,15,23,25]
private noncomputable def pos87 := box612 :: pos85
private noncomputable def neg87 := box612 :: neg82
private noncomputable def mask87 := fullMask 1 box612 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box612 ||| a) eq85
private noncomputable def box613 : List (Fin 29) := [3,7,15,16,18,21,24]
private noncomputable def box614 : List (Fin 29) := [3,7,10,16,18,20,26]
private noncomputable def box615 : List (Fin 29) := [3,7,11,15,18,19,27]
private noncomputable def box616 : List (Fin 29) := [3,7,11,13,18,19,28]
private noncomputable def box617 : List (Fin 29) := [2,5,14,17,19,22,26]
private noncomputable def box618 : List (Fin 29) := [2,7,11,16,19,21,26]
private noncomputable def box619 : List (Fin 29) := [5,10,13,17,19,20,22]
private noncomputable def box620 : List (Fin 29) := [3,5,11,13,18,21,28]
private noncomputable def box621 : List (Fin 29) := [3,5,10,13,19,22,27]
private noncomputable def box622 : List (Fin 29) := [3,5,10,14,16,22,28]
private noncomputable def box623 : List (Fin 29) := [2,6,11,15,19,22,26]
private noncomputable def box624 : List (Fin 29) := [2,8,10,15,18,22,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(58,box20),(406,box612),(319,box18),(29,box592),(29,box613),(29,box614),(58,box615),(29,box616),(29,box617),(29,box425),(174,box618),(58,box619),(116,box620),(29,box621),(116,box622),(29,box623),(87,box372),(58,box624)] [] 406
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box625 : List (Fin 29) := [2,5,7,16,18,20,22]
private noncomputable def pos89 := box625 :: pos87
private noncomputable def neg89 := box625 :: neg82
private noncomputable def mask89 := fullMask 1 box625 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box625 ||| a) eq87
private noncomputable def box626 : List (Fin 29) := [3,4,11,12,19,24,28]
private noncomputable def box627 : List (Fin 29) := [1,10,12,14,21,24,26]
private noncomputable def box628 : List (Fin 29) := [1,11,12,15,19,24,26]
private noncomputable def box629 : List (Fin 29) := [1,4,11,19,23,26,27]
private noncomputable def box630 : List (Fin 29) := [4,8,9,11,17,24,26]
private noncomputable def box631 : List (Fin 29) := [1,4,12,15,21,26,28]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(87,box626),(319,box625),(145,box19),(203,box592),(58,box627),(29,box628),(58,box629),(29,box630),(29,box631)] [(116,box21)] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box632 : List (Fin 29) := [1,5,10,12,18,21,24]
private noncomputable def pos91 := box632 :: pos89
private noncomputable def neg91 := box632 :: neg82
private noncomputable def mask91 : Nat := unionDigits% 29 1 1 seedMask [0,5,8,16,18,22,28] [0,2,12,19,22,24,26] [3,4,7,12,17,20,22] [3,7,9,11,14,18,21] [1,3,7,16,19,21,26] [1,4,9,12,15,23,25] [2,5,7,16,18,20,22] [1,5,10,12,18,21,24]
private theorem cached91 : fullMask 1 box632 ||| mask89 = mask91 := by decide +kernel
private theorem eq91 : fullUnion 1 pos91 = mask91 := (congrArg (fun a => fullMask 1 box632 ||| a) eq89).trans cached91
private noncomputable def box633 : List (Fin 29) := [2,6,9,15,19,22,27]
private noncomputable def box634 : List (Fin 29) := [3,4,13,15,20,23,26]
private noncomputable def box635 : List (Fin 29) := [3,4,12,16,20,23,26]
private noncomputable def box636 : List (Fin 29) := [3,4,9,14,19,23,28]
private noncomputable def box637 : List (Fin 29) := [3,7,9,14,19,20,27]
private noncomputable def box638 : List (Fin 29) := [3,7,9,15,17,22,26]
private noncomputable def box639 : List (Fin 29) := [2,4,7,16,22,25,28]
private noncomputable def box640 : List (Fin 29) := [2,4,11,16,18,23,28]
private noncomputable def box641 : List (Fin 29) := [4,7,8,13,16,22,27]
private noncomputable def box642 : List (Fin 29) := [3,7,11,13,16,22,26]
private noncomputable def box643 : List (Fin 29) := [2,8,13,16,18,20,26]
private noncomputable def box644 : List (Fin 29) := [2,7,13,14,19,20,27]
private noncomputable def box645 : List (Fin 29) := [2,4,9,14,18,26,28]
private noncomputable def box646 : List (Fin 29) := [2,8,13,14,16,23,26]
private noncomputable def box647 : List (Fin 29) := [3,4,9,16,20,22,28]
private noncomputable def box648 : List (Fin 29) := [4,8,11,14,16,20,25]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(261,box633),(2842,box632),(1247,box18),(928,box592),(464,box19),(203,box634),(348,box635),(58,box636),(29,box637),(1711,box638),(29,box639),(1508,box640),(145,box641),(232,box642),(29,box643),(493,box644),(58,box645),(58,box646),(58,box647),(232,box648)] [] 2639
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box649 : List (Fin 29) := [2,3,5,10,18,21,27]
private noncomputable def pos93 := box649 :: pos91
private noncomputable def neg93 := box649 :: neg82
private noncomputable def mask93 := fullMask 1 box649 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box649 ||| a) eq91
private noncomputable def box650 : List (Fin 29) := [4,7,13,14,19,20,24]
private noncomputable def box651 : List (Fin 29) := [4,8,12,15,16,21,24]
private noncomputable def box652 : List (Fin 29) := [1,9,12,16,20,23,26]
private noncomputable def box653 : List (Fin 29) := [1,8,13,16,19,24,26]
private noncomputable def box654 : List (Fin 29) := [1,9,16,17,19,24,25]
private noncomputable def box655 : List (Fin 29) := [4,7,11,13,18,22,24]
private noncomputable def box656 : List (Fin 29) := [4,6,11,14,19,22,24]
private noncomputable def box657 : List (Fin 29) := [4,7,9,12,17,22,26]
private noncomputable def box658 : List (Fin 29) := [1,7,12,17,20,24,26]
private noncomputable def box659 : List (Fin 29) := [3,7,12,15,18,22,24]
private noncomputable def box660 : List (Fin 29) := [1,7,15,18,19,23,26]
private noncomputable def box661 : List (Fin 29) := [4,7,10,14,16,22,25]
private noncomputable def box662 : List (Fin 29) := [1,9,13,16,21,22,26]
private noncomputable def box663 : List (Fin 29) := [1,8,14,17,20,22,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(1421,box649),(638,box19),(986,box592),(232,box650),(174,box651),(696,box652),(87,box653),(29,box654),(87,box655),(493,box656),(29,box657),(319,box658),(203,box659),(87,box660),(406,box661),(29,box662),(174,box663)] [(203,box12)] 1421
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box664 : List (Fin 29) := [1,3,5,9,21,23,28]
private noncomputable def pos95 := box664 :: pos93
private noncomputable def neg95 := box664 :: neg82
private noncomputable def mask95 := fullMask 1 box664 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box664 ||| a) eq93
private noncomputable def box665 : List (Fin 29) := [2,7,10,16,18,22,26]
private noncomputable def box666 : List (Fin 29) := [4,9,11,13,18,19,25]
private noncomputable def box667 : List (Fin 29) := [4,8,13,14,16,19,25]
private noncomputable def box668 : List (Fin 29) := [4,7,12,15,17,19,25]
private noncomputable def box669 : List (Fin 29) := [4,6,11,13,17,20,26]
private noncomputable def box670 : List (Fin 29) := [2,9,12,13,17,22,26]
private noncomputable def box671 : List (Fin 29) := [6,10,13,16,18,19,22]
private noncomputable def box672 : List (Fin 29) := [2,10,12,15,17,22,25]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(203,box664),(145,box18),(58,box19),(87,box665),(29,box666),(29,box667),(116,box668),(29,box669),(58,box670),(29,box671),(29,box672),(29,box643)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box673 : List (Fin 29) := [3,6,8,12,14,19,22]
private noncomputable def pos97 := box673 :: pos95
private noncomputable def neg97 := box673 :: neg82
private noncomputable def mask97 := fullMask 1 box673 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box673 ||| a) eq95
private noncomputable def box674 : List (Fin 29) := [2,5,11,15,18,25,26]
private noncomputable def box675 : List (Fin 29) := [1,5,11,16,20,25,27]
private noncomputable def box676 : List (Fin 29) := [1,4,10,18,20,25,28]
private noncomputable def box677 : List (Fin 29) := [2,5,11,16,17,23,27]
private noncomputable def box678 : List (Fin 29) := [2,4,9,16,21,24,27]
private noncomputable def box679 : List (Fin 29) := [2,4,10,15,18,24,28]
private noncomputable def box680 : List (Fin 29) := [2,7,11,13,16,21,28]
private noncomputable def box681 : List (Fin 29) := [1,7,10,18,21,24,26]
private noncomputable def box682 : List (Fin 29) := [1,7,11,17,20,24,26]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(232,box673),(87,box20),(58,box592),(58,box19),(29,box674),(58,box675),(58,box676),(29,box677),(58,box678),(58,box679),(29,box680),(29,box681),(58,box682)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box683 : List (Fin 29) := [1,6,7,13,17,21,25]
private noncomputable def pos99 := box683 :: pos97
private noncomputable def neg99 := box683 :: neg82
private noncomputable def mask99 := fullMask 1 box683 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box683 ||| a) eq97
private noncomputable def box684 : List (Fin 29) := [2,5,11,16,21,22,26]
private noncomputable def box685 : List (Fin 29) := [2,5,11,15,19,23,26]
private noncomputable def box686 : List (Fin 29) := [3,5,11,16,19,22,25]
private noncomputable def box687 : List (Fin 29) := [3,4,12,14,19,21,28]
private noncomputable def box688 : List (Fin 29) := [2,4,10,14,18,24,28]
private noncomputable def box689 : List (Fin 29) := [3,5,9,12,18,22,28]
private noncomputable def box690 : List (Fin 29) := [3,8,10,11,18,20,28]
private noncomputable def box691 : List (Fin 29) := [4,8,10,14,19,20,24]
private noncomputable def box692 : List (Fin 29) := [2,4,11,16,19,22,28]
private noncomputable def box693 : List (Fin 29) := [4,5,12,15,18,20,26]
private noncomputable def box694 : List (Fin 29) := [2,4,12,16,20,24,26]
private noncomputable def box695 : List (Fin 29) := [3,7,11,16,18,19,26]
private noncomputable def box696 : List (Fin 29) := [3,9,11,16,18,20,24]
private noncomputable def box697 : List (Fin 29) := [3,4,11,17,18,24,26]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(174,box684),(1914,box685),(406,box686),(899,box687),(174,box688),(4872,box683),(1827,box18),(3045,box19),(2204,box689),(580,box690),(522,box691),(1015,box692),(174,box693),(1595,box694),(116,box695),(174,box696),(493,box697)] [] 4872
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box698 : List (Fin 29) := [1,3,8,14,17,20,28]
private noncomputable def pos101 := box698 :: pos99
private noncomputable def neg101 := box698 :: neg82
private noncomputable def mask101 := fullMask 1 box698 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box698 ||| a) eq99
private noncomputable def box699 : List (Fin 29) := [2,6,11,13,19,23,26]
private noncomputable def box700 : List (Fin 29) := [4,7,10,13,16,22,25]
private noncomputable def box701 : List (Fin 29) := [4,7,11,13,18,21,24]
private noncomputable def box702 : List (Fin 29) := [4,5,11,12,19,22,26]
private noncomputable def box703 : List (Fin 29) := [2,7,12,15,18,22,25]
private noncomputable def box704 : List (Fin 29) := [2,7,9,12,19,23,27]
private noncomputable def box705 : List (Fin 29) := [2,5,11,15,18,24,26]
private noncomputable def box706 : List (Fin 29) := [5,6,11,12,19,21,25]
private noncomputable def box707 : List (Fin 29) := [4,6,10,12,19,22,25]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(87,box18),(58,box19),(203,box698),(29,box699),(87,box700),(29,box701),(29,box702),(58,box20),(29,box703),(58,box704),(87,box705),(29,box706),(58,box707)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box708 : List (Fin 29) := [1,4,5,11,16,25,28]
private noncomputable def pos103 := box708 :: pos101
private noncomputable def neg103 := box708 :: neg82
private noncomputable def mask103 := fullMask 1 box708 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box708 ||| a) eq101
private noncomputable def box709 : List (Fin 29) := [1,6,10,14,21,23,28]
private noncomputable def box710 : List (Fin 29) := [4,8,13,15,20,21,22]
private noncomputable def box711 : List (Fin 29) := [3,8,13,14,19,20,24]
private noncomputable def box712 : List (Fin 29) := [2,9,12,13,19,22,25]
private noncomputable def box713 : List (Fin 29) := [2,8,10,13,19,22,26]
private noncomputable def box714 : List (Fin 29) := [2,10,12,15,20,21,24]
private noncomputable def box715 : List (Fin 29) := [3,9,12,15,18,21,23]
private noncomputable def box716 : List (Fin 29) := [2,10,12,18,20,22,23]
private noncomputable def box717 : List (Fin 29) := [5,7,12,17,19,21,22]
private noncomputable def box718 : List (Fin 29) := [3,7,10,17,18,22,24]
private noncomputable def box719 : List (Fin 29) := [2,7,13,16,19,22,24]
private noncomputable def box720 : List (Fin 29) := [3,6,11,14,18,20,26]
private noncomputable def box721 : List (Fin 29) := [3,7,12,16,19,22,23]
private noncomputable def box722 : List (Fin 29) := [2,7,10,13,19,21,27]
private noncomputable def box723 : List (Fin 29) := [3,6,12,13,17,21,26]
private noncomputable def box724 : List (Fin 29) := [3,7,9,13,19,21,26]
private noncomputable def box725 : List (Fin 29) := [2,6,10,15,19,22,26]
private noncomputable def box726 : List (Fin 29) := [2,7,12,16,17,21,26]
private noncomputable def box727 : List (Fin 29) := [6,10,12,16,17,19,22]
private noncomputable def box728 : List (Fin 29) := [2,7,12,17,18,20,26]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(116,box709),(116,box710),(26883,box708),(754,box20),(522,box711),(8903,box19),(17342,box18),(116,box712),(9019,box713),(609,box714),(14558,box715),(551,box716),(3538,box717),(4031,box718),(4495,box719),(116,box720),(2117,box721),(754,box722),(2233,box723),(3422,box724),(2813,box725),(899,box726),(203,box727),(7743,box728)] [] 26999
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box729 : List (Fin 29) := [3,4,7,9,14,18,28]
private noncomputable def pos105 := box729 :: pos103
private noncomputable def neg105 := box729 :: neg82
private noncomputable def mask105 := fullMask 1 box729 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box729 ||| a) eq103
private noncomputable def box730 : List (Fin 29) := [2,5,11,15,20,22,26]
private noncomputable def box731 : List (Fin 29) := [1,9,12,16,19,22,26]
private noncomputable def box732 : List (Fin 29) := [2,7,12,13,21,22,25]
private noncomputable def box733 : List (Fin 29) := [2,10,11,13,18,22,25]
private noncomputable def box734 : List (Fin 29) := [2,5,11,17,20,23,25]
private noncomputable def box735 : List (Fin 29) := [2,5,12,16,20,23,25]
private noncomputable def box736 : List (Fin 29) := [2,6,9,12,19,23,27]
private noncomputable def box737 : List (Fin 29) := [2,6,11,12,19,24,26]
private noncomputable def box738 : List (Fin 29) := [2,6,11,13,16,23,27]
private noncomputable def box739 : List (Fin 29) := [1,10,13,17,19,22,25]
private noncomputable def box740 : List (Fin 29) := [5,8,11,12,16,21,24]
private noncomputable def box741 : List (Fin 29) := [2,10,11,16,17,21,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(406,box729),(319,box18),(29,box19),(29,box730),(174,box731),(174,box20),(29,box732),(58,box733),(58,box734),(87,box735),(29,box736),(29,box737),(29,box738),(116,box739),(58,box740),(58,box741)] [] 406
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box742 : List (Fin 29) := [2,4,9,13,16,20,26]
private noncomputable def pos107 := box742 :: pos105
private noncomputable def neg107 := box742 :: neg82
private noncomputable def mask107 : Nat := unionDigits% 29 1 1 mask91 [2,3,5,10,18,21,27] [1,3,5,9,21,23,28] [3,6,8,12,14,19,22] [1,6,7,13,17,21,25] [1,3,8,14,17,20,28] [1,4,5,11,16,25,28] [3,4,7,9,14,18,28] [2,4,9,13,16,20,26]
private theorem cached107 : fullMask 1 box742 ||| mask105 = mask107 := by decide +kernel
private theorem eq107 : fullUnion 1 pos107 = mask107 := (congrArg (fun a => fullMask 1 box742 ||| a) eq105).trans cached107
private noncomputable def box743 : List (Fin 29) := [1,5,11,17,21,23,27]
private noncomputable def box744 : List (Fin 29) := [1,5,10,15,19,24,28]
private noncomputable def box745 : List (Fin 29) := [3,8,12,16,18,19,24]
private noncomputable def box746 : List (Fin 29) := [3,7,11,12,18,22,25]
private noncomputable def box747 : List (Fin 29) := [3,7,12,14,19,22,23]
private noncomputable def box748 : List (Fin 29) := [5,7,10,14,17,21,23]
private noncomputable def box749 : List (Fin 29) := [1,6,10,17,19,22,28]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(87,box743),(29,box19),(87,box18),(87,box592),(203,box742),(87,box744),(29,box745),(116,box746),(58,box747),(29,box748),(29,box749)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box750 : List (Fin 29) := [2,5,8,10,18,22,26]
private noncomputable def pos109 := box750 :: pos107
private noncomputable def neg109 := box750 :: neg82
private noncomputable def mask109 := fullMask 1 box750 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box750 ||| a) eq107
private noncomputable def box751 : List (Fin 29) := [2,6,11,13,16,21,28]
private noncomputable def box752 : List (Fin 29) := [3,6,9,14,16,21,27]
private noncomputable def box753 : List (Fin 29) := [3,7,12,13,16,21,25]
private noncomputable def box754 : List (Fin 29) := [1,4,11,15,20,24,28]
private noncomputable def box755 : List (Fin 29) := [1,4,12,17,19,23,28]
private noncomputable def box756 : List (Fin 29) := [3,7,11,15,19,21,23]
private noncomputable def box757 : List (Fin 29) := [1,4,15,16,19,24,27]
private noncomputable def box758 : List (Fin 29) := [1,7,12,16,19,21,27]
private noncomputable def box759 : List (Fin 29) := [2,7,11,14,17,20,27]
private noncomputable def box760 : List (Fin 29) := [3,6,13,15,17,21,24]
private noncomputable def box761 : List (Fin 29) := [1,6,14,17,19,20,28]
private noncomputable def box762 : List (Fin 29) := [1,6,15,17,21,22,25]
private noncomputable def box763 : List (Fin 29) := [3,6,11,14,19,20,25]
private noncomputable def box764 : List (Fin 29) := [3,6,11,15,18,20,25]
private noncomputable def box765 : List (Fin 29) := [4,7,9,13,17,20,25]
private noncomputable def box766 : List (Fin 29) := [4,7,11,15,16,19,24]
private noncomputable def box767 : List (Fin 29) := [1,4,14,17,20,23,27]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(12209,box750),(174,box20),(3538,box19),(3654,box592),(5017,box18),(87,box751),(174,box752),(7134,box753),(3422,box754),(4437,box755),(2581,box756),(1102,box757),(812,box758),(87,box759),(1247,box760),(783,box761),(174,box762),(1044,box763),(203,box764),(174,box765),(1595,box766),(1653,box767)] [] 12383
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box768 : List (Fin 29) := [3,4,10,15,17,20,24]
private noncomputable def pos111 := box768 :: pos109
private noncomputable def neg111 := box768 :: neg82
private noncomputable def mask111 := fullMask 1 box768 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box768 ||| a) eq109
private noncomputable def box769 : List (Fin 29) := [1,7,12,16,18,22,26]
private noncomputable def box770 : List (Fin 29) := [1,7,11,16,19,23,25]
private noncomputable def box771 : List (Fin 29) := [2,5,9,14,19,23,27]
private noncomputable def box772 : List (Fin 29) := [3,6,9,13,18,21,26]
private noncomputable def box773 : List (Fin 29) := [1,5,11,16,21,22,27]
private noncomputable def box774 : List (Fin 29) := [1,7,11,14,18,21,28]
private noncomputable def box775 : List (Fin 29) := [1,5,12,16,20,23,26]
private noncomputable def box776 : List (Fin 29) := [2,7,11,12,19,22,26]
private noncomputable def box777 : List (Fin 29) := [2,7,9,12,16,22,28]
private noncomputable def box778 : List (Fin 29) := [2,8,11,14,16,22,25]
private noncomputable def box779 : List (Fin 29) := [1,5,9,14,20,25,27]
private noncomputable def box780 : List (Fin 29) := [4,7,9,13,19,21,23]
private noncomputable def box781 : List (Fin 29) := [4,8,11,13,16,19,23]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(58,box18),(290,box592),(58,box769),(29,box770),(348,box768),(145,box771),(58,box772),(87,box773),(58,box19),(58,box774),(116,box775),(174,box776),(58,box777),(29,box778),(58,box779),(29,box780),(29,box781)] [] 406
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box782 : List (Fin 29) := [1,3,13,17,18,22,28]
private noncomputable def pos113 := box782 :: pos111
private noncomputable def neg113 := box782 :: neg82
private noncomputable def mask113 := fullMask 1 box782 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box782 ||| a) eq111
private noncomputable def box783 : List (Fin 29) := [2,4,11,16,21,23,25]
private noncomputable def box784 : List (Fin 29) := [2,5,11,14,19,22,26]
private noncomputable def box785 : List (Fin 29) := [3,7,8,12,16,21,27]
private noncomputable def box786 : List (Fin 29) := [1,4,10,14,19,24,28]
private noncomputable def box787 : List (Fin 29) := [2,6,9,12,17,21,28]
private noncomputable def box788 : List (Fin 29) := [4,7,9,12,15,19,26]
private noncomputable def box789 : List (Fin 29) := [2,5,9,12,16,24,28]
private noncomputable def box790 : List (Fin 29) := [4,7,10,13,15,18,25]
private noncomputable def box791 : List (Fin 29) := [3,7,10,14,16,20,25]
private noncomputable def box792 : List (Fin 29) := [2,7,9,15,18,21,26]
private noncomputable def box793 : List (Fin 29) := [2,7,11,15,18,21,24]
private noncomputable def box794 : List (Fin 29) := [1,5,10,17,20,23,26]
private noncomputable def box795 : List (Fin 29) := [2,5,10,12,16,25,27]
private noncomputable def box796 : List (Fin 29) := [2,5,11,16,19,22,25]
private noncomputable def box797 : List (Fin 29) := [1,5,9,13,21,24,27]
private noncomputable def box798 : List (Fin 29) := [4,6,9,11,18,21,25]
private noncomputable def box799 : List (Fin 29) := [4,8,11,12,16,19,23]
private noncomputable def box800 : List (Fin 29) := [2,5,9,13,21,23,26]
private noncomputable def box801 : List (Fin 29) := [4,7,11,12,16,21,23]
private noncomputable def box802 : List (Fin 29) := [3,7,10,12,15,21,26]
private noncomputable def box803 : List (Fin 29) := [2,5,9,16,20,23,25]
private noncomputable def box804 : List (Fin 29) := [2,4,7,16,19,23,28]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(1131,box19),(870,box592),(3886,box18),(435,box783),(3625,box782),(145,box784),(145,box785),(551,box786),(29,box787),(1653,box788),(377,box789),(348,box790),(174,box791),(87,box792),(725,box793),(1363,box794),(377,box795),(2117,box796),(348,box797),(1102,box798),(986,box799),(696,box800),(377,box801),(1943,box802),(464,box803),(435,box804)] [] 5887
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box805 : List (Fin 29) := [1,5,11,14,17,23,26]
private noncomputable def box806 : List (Fin 29) := [1,5,11,13,19,24,25]
private noncomputable def box807 : List (Fin 29) := [1,5,10,18,19,20,27]
private noncomputable def box808 : List (Fin 29) := [1,7,9,10,13,25,28]
private noncomputable def box809 : List (Fin 29) := [2,5,6,10,17,24,28]
private noncomputable def box810 : List (Fin 29) := [0,6,11,14,18,24,27]
private noncomputable def box811 : List (Fin 29) := [0,6,11,15,19,24,26]
private noncomputable def box812 : List (Fin 29) := [0,4,16,18,20,23,26]
private noncomputable def box813 : List (Fin 29) := [5,6,7,9,19,20,25]
private noncomputable def box814 : List (Fin 29) := [4,6,8,9,17,22,24]
private noncomputable def box815 : List (Fin 29) := [3,6,8,9,20,21,26]
private noncomputable def box816 : List (Fin 29) := [4,5,8,9,19,21,26]
private noncomputable def box817 : List (Fin 29) := [2,3,11,13,19,22,28]
private noncomputable def box818 : List (Fin 29) := [3,8,12,15,16,17,21]
private noncomputable def box819 : List (Fin 29) := [2,3,15,17,19,21,26]
private noncomputable def box820 : List (Fin 29) := [2,3,14,16,20,22,25]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(1015,box805),(29,box806),(667,box807),(1363,box808),(203,box809),(754,box810),(1247,box811),(638,box812),(377,box813),(406,box814),(551,box815),(348,box816),(1073,box817),(1334,box818),(58,box819),(870,box820)] [] 2639
private theorem checked115 : leaf115.checkCount tally 6 376740 mask113 pos113 neg82 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq113 checked115
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg82 := SignCertificate.splitExcludes box782 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg82 := SignCertificate.splitExcludes box768 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg82 := SignCertificate.splitExcludes box750 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg82 := SignCertificate.splitExcludes box742 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg82 := SignCertificate.splitExcludes box729 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg82 := SignCertificate.splitExcludes box708 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg82 := SignCertificate.splitExcludes box698 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg82 := SignCertificate.splitExcludes box683 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg82 := SignCertificate.splitExcludes box673 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg82 := SignCertificate.splitExcludes box664 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg82 := SignCertificate.splitExcludes box649 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg82 := SignCertificate.splitExcludes box632 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg82 := SignCertificate.splitExcludes box625 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg82 := SignCertificate.splitExcludes box612 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg82 := SignCertificate.splitExcludes box599 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.splitExcludes box593 (by decide) ok85 ok84
private noncomputable def box821 : List (Fin 29) := [1,7,10,13,15,17,25]
private noncomputable def pos116 := box821 :: pos82
private noncomputable def neg116 := box821 :: seedNeg
private noncomputable def mask116 := fullMask 1 box821 ||| mask82
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box821 ||| a) eq82
private noncomputable def box822 : List (Fin 29) := [2,6,11,16,18,22,26]
private noncomputable def box823 : List (Fin 29) := [2,4,10,18,20,22,28]
private noncomputable def box824 : List (Fin 29) := [2,4,12,14,19,23,28]
private noncomputable def box825 : List (Fin 29) := [3,4,12,15,21,23,26]
private noncomputable def box826 : List (Fin 29) := [3,5,9,12,19,22,28]
private noncomputable def box827 : List (Fin 29) := [3,5,9,15,19,23,26]
private noncomputable def box828 : List (Fin 29) := [3,4,9,17,19,22,28]
private noncomputable def box829 : List (Fin 29) := [2,4,11,12,21,25,28]
private noncomputable def box830 : List (Fin 29) := [4,6,9,11,20,23,26]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(29,box822),(58,box20),(58,box823),(29,box824),(261,box821),(203,box18),(29,box825),(116,box826),(29,box827),(29,box828),(29,box829),(29,box830)] [(58,box592)] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask82 pos82 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos82 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq82 checked117
private noncomputable def box831 : List (Fin 29) := [1,4,5,8,19,24,28]
private noncomputable def pos118 := box831 :: pos116
private noncomputable def neg118 := box831 :: seedNeg
private noncomputable def mask118 := fullMask 1 box831 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box831 ||| a) eq116
private noncomputable def box832 : List (Fin 29) := [3,9,12,13,17,21,25]
private noncomputable def box833 : List (Fin 29) := [3,7,11,15,17,20,26]
private noncomputable def box834 : List (Fin 29) := [3,6,11,16,18,20,26]
private noncomputable def box835 : List (Fin 29) := [2,7,12,13,19,22,26]
private noncomputable def box836 : List (Fin 29) := [2,7,11,13,17,22,27]
private noncomputable def box837 : List (Fin 29) := [2,10,12,14,18,22,25]
private noncomputable def box838 : List (Fin 29) := [2,6,13,16,20,22,25]
private noncomputable def box839 : List (Fin 29) := [2,9,11,16,18,22,25]
private noncomputable def box840 : List (Fin 29) := [2,6,12,16,19,21,26]
private noncomputable def box841 : List (Fin 29) := [3,7,11,14,18,21,25]
private noncomputable def box842 : List (Fin 29) := [7,10,12,15,18,20,22]
private noncomputable def box843 : List (Fin 29) := [3,6,12,15,18,21,25]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(58,box20),(203,box831),(29,box832),(145,box19),(58,box833),(29,box834),(29,box835),(58,box836),(29,box837),(29,box838),(29,box839),(29,box840),(29,box841),(29,box842),(58,box843)] [] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box844 : List (Fin 29) := [1,4,10,15,16,22,25]
private noncomputable def pos120 := box844 :: pos118
private noncomputable def neg120 := box844 :: seedNeg
private noncomputable def mask120 := fullMask 1 box844 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box844 ||| a) eq118
private noncomputable def box845 : List (Fin 29) := [3,11,12,14,18,20,24]
private noncomputable def box846 : List (Fin 29) := [3,11,14,16,18,19,24]
private noncomputable def box847 : List (Fin 29) := [3,5,8,13,17,23,28]
private noncomputable def box848 : List (Fin 29) := [3,7,11,12,18,20,27]
private noncomputable def box849 : List (Fin 29) := [5,7,9,12,16,19,28]
private noncomputable def box850 : List (Fin 29) := [6,7,11,13,18,20,24]
private noncomputable def box851 : List (Fin 29) := [3,7,9,12,18,21,27]
private noncomputable def box852 : List (Fin 29) := [2,7,9,13,19,21,28]
private noncomputable def box853 : List (Fin 29) := [3,7,9,13,19,23,25]
private noncomputable def box854 : List (Fin 29) := [3,8,12,14,17,19,26]
private noncomputable def box855 : List (Fin 29) := [2,6,9,12,18,23,28]
private noncomputable def box856 : List (Fin 29) := [2,7,11,12,19,24,26]
private noncomputable def box857 : List (Fin 29) := [3,8,10,11,19,20,28]
private noncomputable def box858 : List (Fin 29) := [5,10,11,13,18,19,24]
private noncomputable def box859 : List (Fin 29) := [3,5,9,13,19,24,26]
private noncomputable def box860 : List (Fin 29) := [3,5,11,12,18,21,28]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(232,box845),(58,box846),(232,box847),(1015,box20),(3625,box18),(29,box19),(6235,box844),(580,box848),(290,box849),(174,box850),(435,box851),(1972,box852),(957,box853),(754,box854),(870,box855),(261,box856),(58,box857),(203,box858),(116,box859),(1247,box860)] [] 4669
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box861 : List (Fin 29) := [1,5,7,10,16,20,28]
private noncomputable def pos122 := box861 :: pos120
private noncomputable def neg122 := box861 :: seedNeg
private noncomputable def mask122 : Nat := unionDigits% 29 1 1 seedMask [0,5,8,16,18,22,28] [0,2,12,19,22,24,26] [3,4,7,12,17,20,22] [0,6,8,13,17,25,28] [1,7,10,13,15,17,25] [1,4,5,8,19,24,28] [1,4,10,15,16,22,25] [1,5,7,10,16,20,28]
private theorem cached122 : fullMask 1 box861 ||| mask120 = mask122 := by decide +kernel
private theorem eq122 : fullUnion 1 pos122 = mask122 := (congrArg (fun a => fullMask 1 box861 ||| a) eq120).trans cached122
private noncomputable def box862 : List (Fin 29) := [3,4,12,13,18,24,27]
private noncomputable def box863 : List (Fin 29) := [2,4,13,17,20,23,26]
private noncomputable def box864 : List (Fin 29) := [3,4,11,15,19,24,26]
private noncomputable def box865 : List (Fin 29) := [2,6,12,16,19,22,25]
private noncomputable def box866 : List (Fin 29) := [3,8,9,14,18,22,25]
private noncomputable def box867 : List (Fin 29) := [3,7,11,13,18,21,25]
private noncomputable def box868 : List (Fin 29) := [2,8,13,17,18,22,24]
private noncomputable def box869 : List (Fin 29) := [4,8,9,13,17,21,25]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(58,box18),(116,box19),(203,box861),(29,box862),(58,box863),(87,box864),(29,box20),(116,box865),(29,box261),(29,box866),(29,box867),(29,box868),(29,box869)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box870 : List (Fin 29) := [2,5,6,13,16,17,26]
private noncomputable def pos124 := box870 :: pos122
private noncomputable def neg124 := box870 :: seedNeg
private noncomputable def mask124 := fullMask 1 box870 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box870 ||| a) eq122
private noncomputable def box871 : List (Fin 29) := [3,8,11,17,19,21,23]
private noncomputable def box872 : List (Fin 29) := [1,7,10,15,20,23,28]
private noncomputable def box873 : List (Fin 29) := [1,4,11,18,21,24,28]
private noncomputable def box874 : List (Fin 29) := [3,7,11,12,19,22,25]
private noncomputable def box875 : List (Fin 29) := [3,7,10,12,20,22,25]
private noncomputable def box876 : List (Fin 29) := [3,4,9,15,19,22,28]
private noncomputable def box877 : List (Fin 29) := [4,8,10,12,19,20,25]
private noncomputable def box878 : List (Fin 29) := [1,9,12,18,21,23,25]
private noncomputable def box879 : List (Fin 29) := [1,8,16,20,21,22,25]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(29,box871),(29,box872),(203,box870),(87,box18),(116,box19),(116,box873),(87,box874),(29,box875),(58,box876),(29,box877),(29,box878),(29,box879)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box880 : List (Fin 29) := [1,7,9,16,17,21,22]
private noncomputable def pos126 := box880 :: pos124
private noncomputable def neg126 := box880 :: seedNeg
private noncomputable def mask126 := fullMask 1 box880 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box880 ||| a) eq124
private noncomputable def box881 : List (Fin 29) := [2,5,12,15,18,23,26]
private noncomputable def box882 : List (Fin 29) := [3,5,11,13,18,20,28]
private noncomputable def box883 : List (Fin 29) := [2,4,10,13,18,25,28]
private noncomputable def box884 : List (Fin 29) := [2,4,12,13,19,23,28]
private noncomputable def box885 : List (Fin 29) := [3,6,10,12,19,24,25]
private noncomputable def box886 : List (Fin 29) := [3,5,11,12,19,23,26]
private noncomputable def box887 : List (Fin 29) := [4,8,11,14,15,19,26]
private noncomputable def box888 : List (Fin 29) := [3,6,11,14,15,20,28]
private noncomputable def box889 : List (Fin 29) := [3,5,10,13,15,23,28]
private noncomputable def box890 : List (Fin 29) := [3,4,12,15,19,23,26]
private noncomputable def box891 : List (Fin 29) := [3,5,11,14,19,23,25]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(145,box881),(58,box882),(87,box19),(522,box18),(609,box880),(406,box883),(58,box884),(58,box885),(319,box886),(87,box887),(29,box888),(58,box889),(58,box890),(29,box891)] [] 609
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box892 : List (Fin 29) := [2,4,5,10,16,22,28]
private noncomputable def pos128 := box892 :: pos126
private noncomputable def neg128 := box892 :: seedNeg
private noncomputable def mask128 := fullMask 1 box892 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box892 ||| a) eq126
private noncomputable def box893 : List (Fin 29) := [3,9,14,16,17,19,24]
private noncomputable def box894 : List (Fin 29) := [1,8,12,15,19,24,26]
private noncomputable def box895 : List (Fin 29) := [1,9,11,16,19,24,26]
private noncomputable def box896 : List (Fin 29) := [3,7,10,13,18,20,26]
private noncomputable def box897 : List (Fin 29) := [3,7,11,14,17,21,25]
private noncomputable def box898 : List (Fin 29) := [3,6,12,15,17,21,25]
private noncomputable def box899 : List (Fin 29) := [6,7,9,12,19,20,25]
private noncomputable def box900 : List (Fin 29) := [1,9,15,18,19,21,26]
private noncomputable def box901 : List (Fin 29) := [1,9,12,18,19,22,26]
private noncomputable def box902 : List (Fin 29) := [5,8,11,15,17,19,23]
private noncomputable def box903 : List (Fin 29) := [1,6,16,18,19,23,26]
private noncomputable def box904 : List (Fin 29) := [1,7,13,16,20,23,26]
private noncomputable def box905 : List (Fin 29) := [3,7,12,13,17,21,25]
private noncomputable def box906 : List (Fin 29) := [1,9,13,16,20,23,25]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(609,box892),(203,box19),(406,box18),(29,box893),(145,box894),(29,box895),(58,box896),(29,box897),(232,box867),(58,box898),(29,box899),(87,box900),(174,box901),(58,box902),(58,box903),(58,box904),(203,box905),(58,box906)] [] 609
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box907 : List (Fin 29) := [1,2,5,15,20,26,28]
private noncomputable def pos130 := box907 :: pos128
private noncomputable def neg130 := box907 :: seedNeg
private noncomputable def mask130 := fullMask 1 box907 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box907 ||| a) eq128
private noncomputable def box908 : List (Fin 29) := [4,9,12,16,17,20,22]
private noncomputable def box909 : List (Fin 29) := [4,7,11,13,17,19,25]
private noncomputable def box910 : List (Fin 29) := [4,8,11,13,18,19,24]
private noncomputable def box911 : List (Fin 29) := [3,9,11,12,18,22,24]
private noncomputable def box912 : List (Fin 29) := [3,7,10,12,18,22,25]
private noncomputable def box913 : List (Fin 29) := [3,6,11,12,19,22,25]
private noncomputable def box914 : List (Fin 29) := [3,7,12,16,18,21,23]
private noncomputable def box915 : List (Fin 29) := [3,7,11,16,18,22,23]
private noncomputable def box916 : List (Fin 29) := [3,6,12,16,19,22,23]
private noncomputable def box917 : List (Fin 29) := [6,7,9,12,17,22,24]
private noncomputable def box918 : List (Fin 29) := [6,8,11,13,18,21,22]
private noncomputable def box919 : List (Fin 29) := [4,6,12,13,17,21,24]
private noncomputable def box920 : List (Fin 29) := [3,6,8,17,19,22,25]
private noncomputable def box921 : List (Fin 29) := [4,6,9,13,18,21,25]
private noncomputable def box922 : List (Fin 29) := [4,8,9,12,17,21,25]
private noncomputable def box923 : List (Fin 29) := [3,7,11,13,19,21,24]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(116,box908),(1276,box19),(551,box18),(1827,box907),(522,box909),(551,box910),(58,box911),(551,box912),(116,box913),(203,box914),(261,box915),(87,box916),(116,box917),(145,box918),(377,box919),(377,box920),(58,box921),(203,box922),(174,box923)] [] 1827
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box924 : List (Fin 29) := [1,4,11,13,15,22,28]
private noncomputable def pos132 := box924 :: pos130
private noncomputable def neg132 := box924 :: seedNeg
private noncomputable def mask132 := fullMask 1 box924 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box924 ||| a) eq130
private noncomputable def box925 : List (Fin 29) := [2,7,10,12,19,22,26]
private noncomputable def box926 : List (Fin 29) := [2,5,8,16,19,25,26]
private noncomputable def box927 : List (Fin 29) := [3,5,11,17,19,21,24]
private noncomputable def box928 : List (Fin 29) := [3,8,9,13,17,21,25]
private noncomputable def box929 : List (Fin 29) := [3,7,9,15,18,20,25]
private noncomputable def box930 : List (Fin 29) := [3,6,9,12,18,23,25]
private noncomputable def box931 : List (Fin 29) := [2,6,10,16,18,21,26]
private noncomputable def box932 : List (Fin 29) := [2,5,8,17,18,23,27]
private noncomputable def box933 : List (Fin 29) := [2,5,9,18,21,23,25]
private noncomputable def box934 : List (Fin 29) := [1,8,12,18,19,23,25]
private noncomputable def box935 : List (Fin 29) := [2,7,10,16,19,23,24]
private noncomputable def box936 : List (Fin 29) := [3,5,10,12,19,22,26]
private noncomputable def box937 : List (Fin 29) := [3,5,12,16,17,21,25]
private noncomputable def box938 : List (Fin 29) := [4,7,10,12,18,19,25]
private noncomputable def box939 : List (Fin 29) := [3,7,10,12,17,20,26]
private noncomputable def box940 : List (Fin 29) := [3,7,10,14,17,19,26]
private noncomputable def box941 : List (Fin 29) := [5,7,10,12,16,19,25]
private noncomputable def box942 : List (Fin 29) := [2,7,9,12,18,24,26]
private noncomputable def box943 : List (Fin 29) := [3,7,9,12,19,20,26]
private noncomputable def box944 : List (Fin 29) := [2,5,9,12,18,23,28]
private noncomputable def box945 : List (Fin 29) := [3,7,9,12,17,19,28]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(725,box20),(58,box925),(5365,box924),(1218,box19),(3741,box18),(812,box926),(319,box927),(87,box928),(1102,box929),(435,box930),(1508,box931),(725,box932),(725,box933),(319,box934),(1305,box935),(261,box936),(1392,box937),(319,box938),(290,box939),(232,box940),(493,box941),(319,box942),(1479,box943),(232,box944),(87,box945)] [] 5684
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box946 : List (Fin 29) := [2,7,10,13,16,19,24]
private noncomputable def pos134 := box946 :: pos132
private noncomputable def neg134 := box946 :: seedNeg
private noncomputable def mask134 := fullMask 1 box946 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box946 ||| a) eq132
private noncomputable def box947 : List (Fin 29) := [1,4,12,17,20,23,28]
private noncomputable def box948 : List (Fin 29) := [1,4,8,18,21,25,28]
private noncomputable def box949 : List (Fin 29) := [1,4,12,18,21,23,27]
private noncomputable def box950 : List (Fin 29) := [3,5,11,12,18,21,26]
private noncomputable def box951 : List (Fin 29) := [3,6,9,11,18,22,26]
private noncomputable def box952 : List (Fin 29) := [1,5,11,17,20,22,28]
private noncomputable def box953 : List (Fin 29) := [3,5,9,15,17,21,26]
private noncomputable def box954 : List (Fin 29) := [3,5,8,12,18,21,28]
private noncomputable def box955 : List (Fin 29) := [3,6,8,12,15,22,28]
private noncomputable def box956 : List (Fin 29) := [4,6,9,12,16,21,25]
private noncomputable def box957 : List (Fin 29) := [1,4,9,15,22,25,28]
private noncomputable def box958 : List (Fin 29) := [1,4,15,18,22,23,26]
private noncomputable def box959 : List (Fin 29) := [1,4,11,17,21,23,28]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(406,box946),(261,box18),(87,box947),(29,box948),(29,box949),(116,box950),(58,box951),(116,box19),(58,box952),(116,box953),(29,box20),(87,box954),(29,box955),(58,box956),(58,box957),(87,box958),(58,box959)] [] 406
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box960 : List (Fin 29) := [1,3,9,18,20,25,28]
private noncomputable def box961 : List (Fin 29) := [1,3,9,16,23,24,28]
private noncomputable def box962 : List (Fin 29) := [2,7,9,16,17,21,26]
private noncomputable def box963 : List (Fin 29) := [1,5,13,17,19,23,25]
private noncomputable def box964 : List (Fin 29) := [2,5,7,11,19,24,28]
private noncomputable def box965 : List (Fin 29) := [3,5,11,13,17,21,25]
private noncomputable def box966 : List (Fin 29) := [1,5,11,13,19,23,28]
private noncomputable def box967 : List (Fin 29) := [2,5,7,12,18,24,28]
private noncomputable def box968 : List (Fin 29) := [2,5,10,12,17,22,28]
private noncomputable def box969 : List (Fin 29) := [1,4,12,16,20,24,26]
private noncomputable def box970 : List (Fin 29) := [1,7,12,15,18,22,26]
private noncomputable def box971 : List (Fin 29) := [3,7,10,13,17,21,24]
private noncomputable def box972 : List (Fin 29) := [3,4,7,16,19,23,26]
private noncomputable def box973 : List (Fin 29) := [2,4,8,13,19,23,28]
private noncomputable def box974 : List (Fin 29) := [3,4,7,13,19,22,28]
private noncomputable def box975 : List (Fin 29) := [3,4,8,11,19,22,28]
private noncomputable def box976 : List (Fin 29) := [3,4,8,13,18,21,28]
private noncomputable def box977 : List (Fin 29) := [3,6,11,16,18,19,24]
private noncomputable def box978 : List (Fin 29) := [2,6,9,12,18,23,26]
private noncomputable def box979 : List (Fin 29) := [3,6,9,12,17,20,26]
private noncomputable def box980 : List (Fin 29) := [3,5,10,12,19,21,25]
private noncomputable def box981 : List (Fin 29) := [4,6,10,11,16,20,25]
private noncomputable def box982 : List (Fin 29) := [2,6,11,16,19,21,24]
private noncomputable def box983 : List (Fin 29) := [2,4,9,16,18,22,27]
private noncomputable def box984 : List (Fin 29) := [2,5,13,16,18,22,24]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(2204,box960),(928,box961),(16153,box18),(13485,box19),(7598,box962),(5945,box963),(2117,box964),(10266,box965),(1392,box966),(986,box967),(4060,box968),(3016,box969),(16153,box970),(870,box971),(1305,box972),(5916,box973),(609,box974),(3944,box975),(3625,box976),(1131,box977),(667,box978),(899,box979),(3857,box980),(7366,box981),(3422,box982),(3857,box983),(1015,box984)] [] 29638
private theorem checked136 : leaf136.checkCount tally 6 376740 mask134 pos134 seedNeg := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos134 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq134 checked136
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box946 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box924 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box907 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box892 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box880 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box870 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box861 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box844 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box831 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos82 seedNeg := SignCertificate.splitExcludes box821 (by decide) ok118 ok117
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 seedNeg := SignCertificate.splitExcludes box592 (by decide) ok116 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos42 seedNeg := SignCertificate.splitExcludes box584 (by decide) ok82 ok81
private theorem ok42 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box310 (by decide) ok80 ok43
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box21 (by decide) ok42 ok1

theorem region38 : SignCertificate.Excludes 28 6 [[1,3,6,15,19,22,25],[1,4,7,12,16,19,28],[3,7,9,11,15,16,19],[0,8,12,15,17,20,26],[1,4,11,15,16,18,23],[2,5,8,10,14,19,24],[3,6,7,11,12,16,20],[1,5,7,12,17,21,25],[1,4,8,11,14,19,27],[0,3,8,11,20,26,28],[0,4,12,14,18,20,28],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,6,8,14,20,24,27],[0,9,10,14,15,23,27],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
