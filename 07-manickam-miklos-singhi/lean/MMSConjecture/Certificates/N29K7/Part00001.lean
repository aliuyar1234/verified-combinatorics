import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,2,9,14,18,24,27]
private noncomputable def box1 : List (Fin 29) := [2,7,11,13,16,18,24]
private noncomputable def box2 : List (Fin 29) := [3,7,10,12,15,18,24]
private noncomputable def box3 : List (Fin 29) := [1,7,10,11,15,21,23]
private noncomputable def box4 : List (Fin 29) := [1,2,6,10,15,21,28]
private noncomputable def box5 : List (Fin 29) := [1,3,7,12,16,21,27]
private noncomputable def box6 : List (Fin 29) := [1,4,7,15,17,20,24]
private noncomputable def box7 : List (Fin 29) := [2,6,11,13,15,18,25]
private noncomputable def box8 : List (Fin 29) := [1,3,7,12,18,23,24]
private noncomputable def box9 : List (Fin 29) := [1,5,7,12,14,19,27]
private noncomputable def box10 : List (Fin 29) := [1,2,6,10,16,23,25]
private noncomputable def box11 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def box12 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box13 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box14 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 29) := [0,5,9,14,19,22,26]
private noncomputable def box16 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box15,box16]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [1,3,7,12,18,23,24] [2,6,11,13,15,18,25] [1,4,7,15,17,20,24] [1,3,7,12,16,21,27] [1,2,6,10,15,21,28] [1,7,10,11,15,21,23] [3,7,10,12,15,18,24] [2,7,11,13,16,18,24] [0,2,9,14,18,24,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box17 : List (Fin 29) := [0,7,14,15,19,21,23]
private noncomputable def pos0 := box17 :: seedPos
private noncomputable def neg0 := box17 :: seedNeg
private noncomputable def mask0 := fullMask 1 box17 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 29) := [3,6,10,11,12,16,28]
private noncomputable def pos1 := box18 :: seedPos
private noncomputable def neg1 := box18 :: neg0
private noncomputable def mask1 := fullMask 1 box18 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [2,9,12,16,21,23,25]
private noncomputable def box20 : List (Fin 29) := [2,9,12,15,23,24,25]
private noncomputable def box21 : List (Fin 29) := [2,8,12,13,18,25,27]
private noncomputable def box22 : List (Fin 29) := [2,5,13,16,18,25,27]
private noncomputable def box23 : List (Fin 29) := [5,9,12,13,18,24,25]
private noncomputable def box24 : List (Fin 29) := [2,7,12,18,22,24,25]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(377,box17),(435,box15),(609,box16),(609,box18),(29,box19),(29,box20),(29,box21),(145,box22),(87,box23),(174,box24)] [] 609
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box25 : List (Fin 29) := [2,4,6,10,11,21,28]
private noncomputable def pos3 := box25 :: pos1
private noncomputable def neg3 := box25 :: neg0
private noncomputable def mask3 := fullMask 1 box25 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box25 ||| a) eq1
private noncomputable def box26 : List (Fin 29) := [3,11,12,15,18,20,27]
private noncomputable def box27 : List (Fin 29) := [5,9,13,16,18,20,25]
private noncomputable def box28 : List (Fin 29) := [1,7,14,17,18,25,27]
private noncomputable def box29 : List (Fin 29) := [1,12,14,16,18,23,27]
private noncomputable def box30 : List (Fin 29) := [3,8,11,13,18,23,27]
private noncomputable def box31 : List (Fin 29) := [3,9,13,16,18,22,25]
private noncomputable def box32 : List (Fin 29) := [3,9,12,13,16,25,27]
private noncomputable def box33 : List (Fin 29) := [3,7,13,17,18,24,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(145,box16),(203,box25),(145,box17),(29,box26),(29,box27),(29,box28),(29,box29),(29,box30),(29,box31),(87,box32),(29,box33),(58,box15)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box34 : List (Fin 29) := [2,4,6,11,13,24,27]
private noncomputable def pos5 := box34 :: pos3
private noncomputable def neg5 := box34 :: neg0
private noncomputable def mask5 := fullMask 1 box34 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box34 ||| a) eq3
private noncomputable def box35 : List (Fin 29) := [3,8,10,14,18,21,28]
private noncomputable def box36 : List (Fin 29) := [1,9,10,16,18,24,28]
private noncomputable def box37 : List (Fin 29) := [1,8,12,14,17,26,28]
private noncomputable def box38 : List (Fin 29) := [3,7,10,17,18,23,26]
private noncomputable def box39 : List (Fin 29) := [3,10,11,13,18,24,26]
private noncomputable def box40 : List (Fin 29) := [3,9,12,15,17,20,28]
private noncomputable def box41 : List (Fin 29) := [7,9,11,17,18,20,25]
private noncomputable def box42 : List (Fin 29) := [7,8,10,12,17,21,28]
private noncomputable def box43 : List (Fin 29) := [3,10,12,16,18,22,25]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(203,box35),(3509,box34),(2175,box17),(580,box36),(116,box37),(261,box38),(58,box39),(406,box40),(290,box41),(58,box42),(435,box43),(2001,box15)] [] 2436
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box44 : List (Fin 29) := [2,6,10,12,16,21,24]
private noncomputable def pos7 := box44 :: pos5
private noncomputable def neg7 := box44 :: neg0
private noncomputable def mask7 := fullMask 1 box44 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box44 ||| a) eq5
private noncomputable def box45 : List (Fin 29) := [4,8,9,13,15,26,28]
private noncomputable def box46 : List (Fin 29) := [1,7,10,15,18,26,28]
private noncomputable def box47 : List (Fin 29) := [3,4,12,15,18,24,28]
private noncomputable def box48 : List (Fin 29) := [3,8,12,14,18,20,28]
private noncomputable def box49 : List (Fin 29) := [3,7,12,15,18,20,28]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(145,box16),(29,box45),(319,box44),(58,box46),(203,box15),(29,box47),(29,box48),(29,box49)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box50 : List (Fin 29) := [0,7,11,15,17,20,26]
private noncomputable def pos9 := box50 :: pos7
private noncomputable def neg9 := box50 :: neg0
private noncomputable def mask9 := fullMask 1 box50 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box50 ||| a) eq7
private noncomputable def box51 : List (Fin 29) := [2,4,6,12,19,23,25]
private noncomputable def pos10 := box51 :: pos7
private noncomputable def neg10 := box51 :: neg9
private noncomputable def mask10 := fullMask 1 box51 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box51 ||| a) eq7
private noncomputable def box52 : List (Fin 29) := [3,5,10,13,18,24,28]
private noncomputable def box53 : List (Fin 29) := [4,8,10,13,16,22,28]
private noncomputable def box54 : List (Fin 29) := [3,7,9,13,17,24,28]
private noncomputable def box55 : List (Fin 29) := [3,7,10,14,16,24,28]
private noncomputable def box56 : List (Fin 29) := [3,9,10,16,18,22,26]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(203,box51),(116,box15),(29,box17),(261,box50),(87,box52),(29,box53),(29,box54),(58,box55),(29,box56)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box57 : List (Fin 29) := [3,4,6,10,13,25,27]
private noncomputable def pos12 := box57 :: pos10
private noncomputable def neg12 := box57 :: neg9
private noncomputable def mask12 := fullMask 1 box57 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box57 ||| a) eq10
private noncomputable def box58 : List (Fin 29) := [2,7,9,15,19,22,28]
private noncomputable def box59 : List (Fin 29) := [2,9,14,15,16,24,27]
private noncomputable def box60 : List (Fin 29) := [2,5,12,16,18,22,28]
private noncomputable def box61 : List (Fin 29) := [2,8,11,12,18,24,28]
private noncomputable def box62 : List (Fin 29) := [5,7,12,16,18,23,24]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(29,box58),(261,box16),(406,box57),(29,box59),(406,box17),(87,box60),(261,box61),(145,box50),(58,box62)] [] 406
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box63 : List (Fin 29) := [2,3,6,12,16,24,28]
private noncomputable def pos14 := box63 :: pos12
private noncomputable def neg14 := box63 :: neg9
private noncomputable def mask14 := fullMask 1 box63 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box63 ||| a) eq12
private noncomputable def box64 : List (Fin 29) := [8,10,12,15,18,21,23]
private noncomputable def box65 : List (Fin 29) := [7,10,11,13,18,21,25]
private noncomputable def box66 : List (Fin 29) := [4,10,11,14,17,23,25]
private noncomputable def box67 : List (Fin 29) := [4,8,12,15,18,21,25]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(203,box63),(116,box16),(29,box64),(232,box15),(116,box65),(58,box50),(29,box66),(58,box67)] [] 203
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box68 : List (Fin 29) := [6,7,10,12,13,16,21]
private noncomputable def pos16 := box68 :: pos14
private noncomputable def neg16 := box68 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [3,6,10,11,12,16,28] [2,4,6,10,11,21,28] [2,4,6,11,13,24,27] [2,6,10,12,16,21,24] [2,4,6,12,19,23,25] [3,4,6,10,13,25,27] [2,3,6,12,16,24,28] [6,7,10,12,13,16,21]
private theorem cached16 : fullMask 1 box68 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box68 ||| a) eq14).trans cached16
private noncomputable def box69 : List (Fin 29) := [1,3,11,18,22,25,28]
private noncomputable def box70 : List (Fin 29) := [2,3,11,17,22,24,28]
private noncomputable def box71 : List (Fin 29) := [2,3,11,18,24,25,27]
private noncomputable def box72 : List (Fin 29) := [2,3,12,18,20,24,28]
private noncomputable def box73 : List (Fin 29) := [2,4,12,15,19,23,28]
private noncomputable def box74 : List (Fin 29) := [2,4,13,15,18,24,28]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(232,box68),(203,box15),(145,box16),(58,box69),(58,box70),(58,box71),(29,box72),(29,box73),(29,box74)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box75 : List (Fin 29) := [2,5,9,10,13,23,28]
private noncomputable def pos18 := box75 :: pos16
private noncomputable def neg18 := box75 :: neg9
private noncomputable def mask18 := fullMask 1 box75 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box75 ||| a) eq16
private noncomputable def box76 : List (Fin 29) := [3,6,12,14,17,25,26]
private noncomputable def box77 : List (Fin 29) := [3,8,12,16,18,21,25]
private noncomputable def box78 : List (Fin 29) := [3,6,11,15,16,25,27]
private noncomputable def box79 : List (Fin 29) := [3,4,12,15,18,25,27]
private noncomputable def box80 : List (Fin 29) := [3,6,11,12,19,24,27]
private noncomputable def box81 : List (Fin 29) := [3,6,12,16,18,24,25]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(29,box76),(87,box50),(203,box75),(145,box16),(58,box77),(116,box17),(29,box78),(29,box79),(29,box80),(58,box81),(58,box15)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box82 : List (Fin 29) := [1,4,8,10,18,21,28]
private noncomputable def pos20 := box82 :: pos18
private noncomputable def neg20 := box82 :: neg9
private noncomputable def mask20 := fullMask 1 box82 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box82 ||| a) eq18
private noncomputable def box83 : List (Fin 29) := [3,6,11,13,17,24,27]
private noncomputable def box84 : List (Fin 29) := [2,9,12,14,16,24,27]
private noncomputable def box85 : List (Fin 29) := [2,7,10,13,22,24,26]
private noncomputable def box86 : List (Fin 29) := [2,7,10,13,18,25,27]
private noncomputable def box87 : List (Fin 29) := [2,7,11,15,20,24,25]
private noncomputable def box88 : List (Fin 29) := [4,9,13,14,16,22,25]
private noncomputable def box89 : List (Fin 29) := [3,5,13,15,20,23,25]
private noncomputable def box90 : List (Fin 29) := [3,7,12,16,17,23,25]
private noncomputable def box91 : List (Fin 29) := [2,12,13,15,19,23,24]
private noncomputable def box92 : List (Fin 29) := [2,6,12,16,20,23,25]
private noncomputable def box93 : List (Fin 29) := [5,7,11,13,15,24,27]
private noncomputable def box94 : List (Fin 29) := [3,7,12,13,16,22,28]
private noncomputable def box95 : List (Fin 29) := [7,8,12,13,16,23,25]
private noncomputable def box96 : List (Fin 29) := [3,6,12,15,16,23,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(783,box82),(29,box17),(725,box15),(261,box50),(348,box83),(29,box84),(29,box85),(29,box86),(145,box87),(29,box88),(58,box89),(203,box90),(116,box91),(290,box92),(29,box93),(29,box94),(58,box95),(174,box96)] [] 812
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box97 : List (Fin 29) := [2,9,11,12,16,18,24]
private noncomputable def pos22 := box97 :: pos20
private noncomputable def neg22 := box97 :: neg9
private noncomputable def mask22 := fullMask 1 box97 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box97 ||| a) eq20
private noncomputable def box98 : List (Fin 29) := [3,6,8,15,21,23,26]
private noncomputable def box99 : List (Fin 29) := [3,5,6,15,23,25,28]
private noncomputable def box100 : List (Fin 29) := [3,5,7,13,21,25,28]
private noncomputable def box101 : List (Fin 29) := [3,4,6,15,24,27,28]
private noncomputable def box102 : List (Fin 29) := [3,6,8,15,17,24,28]
private noncomputable def box103 : List (Fin 29) := [4,6,10,13,15,25,28]
private noncomputable def box104 : List (Fin 29) := [3,4,8,15,20,24,28]
private noncomputable def box105 : List (Fin 29) := [1,3,13,15,21,25,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(174,box98),(1015,box97),(841,box15),(203,box17),(203,box50),(754,box16),(58,box99),(609,box100),(58,box101),(58,box102),(174,box103),(29,box104),(29,box105)] [] 1015
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box106 : List (Fin 29) := [1,4,11,13,16,23,25]
private noncomputable def pos24 := box106 :: pos22
private noncomputable def neg24 := box106 :: neg9
private noncomputable def mask24 := fullMask 1 box106 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box106 ||| a) eq22
private noncomputable def box107 : List (Fin 29) := [3,7,10,12,20,21,28]
private noncomputable def box108 : List (Fin 29) := [5,6,8,17,18,21,27]
private noncomputable def box109 : List (Fin 29) := [3,7,9,12,17,24,28]
private noncomputable def box110 : List (Fin 29) := [2,7,10,12,18,24,28]
private noncomputable def box111 : List (Fin 29) := [3,5,10,15,18,21,28]
private noncomputable def box112 : List (Fin 29) := [3,8,12,15,20,21,24]
private noncomputable def box113 : List (Fin 29) := [2,8,10,14,18,21,28]
private noncomputable def box114 : List (Fin 29) := [3,7,10,15,17,21,27]
private noncomputable def box115 : List (Fin 29) := [3,6,8,15,19,23,27]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(203,box106),(58,box50),(174,box15),(87,box16),(29,box107),(29,box108),(29,box109),(58,box110),(58,box111),(29,box112),(29,box113),(29,box114),(29,box115)] [] 203
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box116 : List (Fin 29) := [1,2,5,9,22,25,28]
private noncomputable def pos26 := box116 :: pos24
private noncomputable def neg26 := box116 :: neg9
private noncomputable def mask26 := fullMask 1 box116 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box116 ||| a) eq24
private noncomputable def box117 : List (Fin 29) := [2,4,11,17,19,23,27]
private noncomputable def box118 : List (Fin 29) := [4,6,8,13,18,24,27]
private noncomputable def box119 : List (Fin 29) := [4,7,12,14,16,20,27]
private noncomputable def box120 : List (Fin 29) := [4,8,12,13,16,20,27]
private noncomputable def box121 : List (Fin 29) := [4,8,12,14,18,21,24]
private noncomputable def box122 : List (Fin 29) := [4,8,12,16,18,19,25]
private noncomputable def box123 : List (Fin 29) := [4,6,11,15,19,23,24]
private noncomputable def box124 : List (Fin 29) := [3,7,10,12,18,23,27]
private noncomputable def box125 : List (Fin 29) := [3,6,10,14,17,23,27]
private noncomputable def box126 : List (Fin 29) := [3,6,10,13,17,24,27]
private noncomputable def box127 : List (Fin 29) := [3,8,12,16,18,21,24]
private noncomputable def box128 : List (Fin 29) := [4,6,11,13,17,20,28]
private noncomputable def box129 : List (Fin 29) := [4,10,12,13,17,21,25]
private noncomputable def box130 : List (Fin 29) := [4,8,11,13,19,21,25]
private noncomputable def box131 : List (Fin 29) := [3,6,11,14,18,21,27]
private noncomputable def box132 : List (Fin 29) := [4,6,10,13,17,22,27]
private noncomputable def box133 : List (Fin 29) := [4,10,11,13,16,19,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(145,box117),(11513,box116),(3799,box17),(5220,box15),(8613,box50),(116,box118),(1131,box119),(3306,box120),(1102,box121),(261,box122),(1189,box123),(58,box124),(2233,box125),(3828,box126),(7366,box127),(551,box128),(377,box129),(1450,box130),(116,box131),(2436,box132),(1537,box133)] [] 13601
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box134 : List (Fin 29) := [2,4,8,12,16,24,28]
private noncomputable def pos28 := box134 :: pos26
private noncomputable def neg28 := box134 :: neg9
private noncomputable def mask28 := fullMask 1 box134 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box134 ||| a) eq26
private noncomputable def box135 : List (Fin 29) := [2,6,10,17,20,23,25]
private noncomputable def box136 : List (Fin 29) := [3,5,10,16,20,23,25]
private noncomputable def box137 : List (Fin 29) := [3,9,12,13,18,22,25]
private noncomputable def box138 : List (Fin 29) := [3,8,11,13,20,22,25]
private noncomputable def box139 : List (Fin 29) := [5,6,11,13,18,23,25]
private noncomputable def box140 : List (Fin 29) := [3,6,10,13,18,22,27]
private noncomputable def box141 : List (Fin 29) := [1,6,11,18,21,24,25]
private noncomputable def box142 : List (Fin 29) := [1,5,10,13,21,24,28]
private noncomputable def box143 : List (Fin 29) := [3,7,11,15,18,21,25]
private noncomputable def box144 : List (Fin 29) := [1,9,13,17,20,21,25]
private noncomputable def box145 : List (Fin 29) := [5,8,10,13,18,21,25]
private noncomputable def box146 : List (Fin 29) := [3,6,10,17,20,21,25]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(377,box134),(116,box17),(261,box50),(29,box16),(290,box15),(29,box135),(29,box136),(29,box137),(29,box138),(29,box139),(232,box140),(58,box141),(29,box142),(29,box143),(29,box144),(29,box145),(58,box146)] [] 406
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box147 : List (Fin 29) := [1,2,6,16,20,24,28]
private noncomputable def pos30 := box147 :: pos28
private noncomputable def neg30 := box147 :: neg9
private noncomputable def mask30 := fullMask 1 box147 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box147 ||| a) eq28
private noncomputable def box148 : List (Fin 29) := [3,8,10,13,15,22,28]
private noncomputable def box149 : List (Fin 29) := [7,8,10,13,16,18,28]
private noncomputable def box150 : List (Fin 29) := [3,9,12,13,18,21,25]
private noncomputable def box151 : List (Fin 29) := [3,8,10,14,17,23,25]
private noncomputable def box152 : List (Fin 29) := [3,8,9,14,18,23,25]
private noncomputable def box153 : List (Fin 29) := [4,9,10,11,16,23,27]
private noncomputable def box154 : List (Fin 29) := [4,6,9,12,18,21,28]
private noncomputable def box155 : List (Fin 29) := [4,6,10,12,18,23,26]
private noncomputable def box156 : List (Fin 29) := [4,6,12,13,16,21,27]
private noncomputable def box157 : List (Fin 29) := [4,7,10,13,19,21,25]
private noncomputable def box158 : List (Fin 29) := [4,8,11,12,15,22,27]
private noncomputable def box159 : List (Fin 29) := [4,7,10,12,18,24,25]
private noncomputable def box160 : List (Fin 29) := [4,8,12,13,18,21,24]
private noncomputable def box161 : List (Fin 29) := [4,7,11,13,18,21,25]
private noncomputable def box162 : List (Fin 29) := [4,8,11,12,17,23,25]
private noncomputable def box163 : List (Fin 29) := [3,9,12,15,18,19,25]
private noncomputable def box164 : List (Fin 29) := [2,5,10,15,18,23,27]
private noncomputable def box165 : List (Fin 29) := [3,8,10,12,18,21,27]
private noncomputable def box166 : List (Fin 29) := [3,5,10,13,18,23,27]
private noncomputable def box167 : List (Fin 29) := [3,7,10,13,17,21,27]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(2407,box50),(812,box17),(5075,box15),(406,box148),(290,box149),(203,box150),(638,box151),(986,box152),(87,box153),(87,box154),(29,box155),(406,box156),(6728,box147),(551,box157),(2030,box158),(522,box159),(812,box160),(725,box161),(2262,box162),(1073,box163),(783,box164),(87,box165),(1914,box166),(2204,box167)] [] 7511
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box168 : List (Fin 29) := [1,3,7,12,23,25,28]
private noncomputable def pos32 := box168 :: pos30
private noncomputable def neg32 := box168 :: neg9
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [2,5,9,10,13,23,28] [1,4,8,10,18,21,28] [2,9,11,12,16,18,24] [1,4,11,13,16,23,25] [1,2,5,9,22,25,28] [2,4,8,12,16,24,28] [1,2,6,16,20,24,28] [1,3,7,12,23,25,28]
private theorem cached32 : fullMask 1 box168 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box168 ||| a) eq30).trans cached32
private noncomputable def box169 : List (Fin 29) := [1,4,13,15,21,22,27]
private noncomputable def box170 : List (Fin 29) := [4,6,13,15,16,22,24]
private noncomputable def box171 : List (Fin 29) := [4,6,8,13,15,24,28]
private noncomputable def box172 : List (Fin 29) := [2,6,11,13,16,24,28]
private noncomputable def box173 : List (Fin 29) := [1,6,10,12,21,23,28]
private noncomputable def box174 : List (Fin 29) := [2,5,10,13,18,23,28]
private noncomputable def box175 : List (Fin 29) := [3,8,11,13,16,19,28]
private noncomputable def box176 : List (Fin 29) := [2,6,10,16,17,21,27]
private noncomputable def box177 : List (Fin 29) := [2,8,10,16,18,21,25]
private noncomputable def box178 : List (Fin 29) := [2,8,10,15,16,22,27]
private noncomputable def box179 : List (Fin 29) := [3,6,10,15,18,21,25]
private noncomputable def box180 : List (Fin 29) := [4,8,11,13,18,20,24]
private noncomputable def box181 : List (Fin 29) := [4,6,11,15,17,21,24]
private noncomputable def box182 : List (Fin 29) := [2,4,10,15,19,23,27]
private noncomputable def box183 : List (Fin 29) := [3,8,12,15,17,20,24]
private noncomputable def box184 : List (Fin 29) := [2,5,10,16,18,21,27]
private noncomputable def box185 : List (Fin 29) := [2,8,12,14,16,21,27]
private noncomputable def box186 : List (Fin 29) := [4,9,12,13,15,18,28]
private noncomputable def box187 : List (Fin 29) := [4,8,9,13,16,20,27]
private noncomputable def box188 : List (Fin 29) := [3,9,12,13,18,21,24]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(58,box169),(11948,box15),(725,box16),(4205,box50),(1856,box170),(667,box171),(1334,box172),(145,box173),(928,box174),(9309,box168),(29,box175),(6206,box176),(1740,box177),(203,box178),(2146,box179),(6786,box180),(841,box181),(1218,box182),(1218,box183),(319,box184),(1247,box185),(783,box186),(261,box187),(493,box188)] [] 13195
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box189 : List (Fin 29) := [1,8,12,15,17,21,25]
private noncomputable def box190 : List (Fin 29) := [1,8,12,14,18,23,24]
private noncomputable def box191 : List (Fin 29) := [1,8,12,14,15,23,27]
private noncomputable def box192 : List (Fin 29) := [1,8,11,16,20,22,23]
private noncomputable def box193 : List (Fin 29) := [1,9,10,13,17,24,26]
private noncomputable def box194 : List (Fin 29) := [3,6,7,11,22,23,27]
private noncomputable def box195 : List (Fin 29) := [3,6,7,12,19,23,27]
private noncomputable def box196 : List (Fin 29) := [3,5,7,11,20,24,28]
private noncomputable def box197 : List (Fin 29) := [0,6,11,14,18,23,28]
private noncomputable def box198 : List (Fin 29) := [2,4,10,16,19,24,25]
private noncomputable def box199 : List (Fin 29) := [2,4,10,15,20,24,25]
private noncomputable def box200 : List (Fin 29) := [2,4,10,14,18,22,28]
private noncomputable def box201 : List (Fin 29) := [2,4,10,13,20,22,28]
private noncomputable def box202 : List (Fin 29) := [3,7,9,13,16,22,26]
private noncomputable def box203 : List (Fin 29) := [5,7,9,13,16,20,25]
private noncomputable def box204 : List (Fin 29) := [2,4,11,15,18,21,27]
private noncomputable def box205 : List (Fin 29) := [3,6,10,14,16,21,26]
private noncomputable def box206 : List (Fin 29) := [2,6,10,13,18,21,27]
private noncomputable def box207 : List (Fin 29) := [3,6,10,11,18,20,28]
private noncomputable def box208 : List (Fin 29) := [1,6,9,13,17,24,28]
private noncomputable def box209 : List (Fin 29) := [3,6,7,13,17,24,27]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(986,box189),(203,box190),(348,box191),(58,box192),(58,box193),(29,box194),(290,box195),(435,box196),(464,box197),(406,box198),(174,box199),(87,box200),(377,box201),(348,box202),(261,box203),(1131,box15),(551,box204),(58,box205),(232,box206),(290,box207),(174,box208),(377,box209),(232,box16)] [] 1827
private theorem checked34 : leaf34.checkCount tally 6 376740 mask32 pos32 neg9 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq32 checked34
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg9 := SignCertificate.splitExcludes box168 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg9 := SignCertificate.splitExcludes box147 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg9 := SignCertificate.splitExcludes box134 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg9 := SignCertificate.splitExcludes box116 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg9 := SignCertificate.splitExcludes box106 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg9 := SignCertificate.splitExcludes box97 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg9 := SignCertificate.splitExcludes box82 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg9 := SignCertificate.splitExcludes box75 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg9 := SignCertificate.splitExcludes box68 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg9 := SignCertificate.splitExcludes box63 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box57 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box51 (by decide) ok12 ok11
private noncomputable def box210 : List (Fin 29) := [2,3,6,10,15,24,28]
private noncomputable def pos35 := box210 :: pos9
private noncomputable def neg35 := box210 :: neg0
private noncomputable def mask35 := fullMask 1 box210 ||| mask9
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box210 ||| a) eq9
private noncomputable def box211 : List (Fin 29) := [5,8,12,13,18,22,25]
private noncomputable def box212 : List (Fin 29) := [7,11,12,13,16,23,25]
private noncomputable def box213 : List (Fin 29) := [1,9,11,16,18,25,27]
private noncomputable def box214 : List (Fin 29) := [4,9,12,13,18,20,27]
private noncomputable def box215 : List (Fin 29) := [5,8,12,16,17,21,25]
private noncomputable def box216 : List (Fin 29) := [5,7,12,13,17,21,27]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(145,box16),(203,box210),(87,box17),(116,box15),(58,box65),(29,box211),(29,box212),(58,box213),(58,box214),(29,box215),(29,box216)] [] 203
private theorem checked36 : leaf36.checkCount tally 6 376740 mask9 pos9 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos9 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq9 checked36
private noncomputable def box217 : List (Fin 29) := [1,4,8,12,16,18,28]
private noncomputable def pos37 := box217 :: pos35
private noncomputable def neg37 := box217 :: neg0
private noncomputable def mask37 := fullMask 1 box217 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box217 ||| a) eq35
private noncomputable def box218 : List (Fin 29) := [5,8,10,11,17,25,27]
private noncomputable def box219 : List (Fin 29) := [2,8,10,17,21,24,25]
private noncomputable def box220 : List (Fin 29) := [3,9,11,13,19,22,26]
private noncomputable def box221 : List (Fin 29) := [3,10,11,13,17,22,27]
private noncomputable def box222 : List (Fin 29) := [2,7,12,15,21,24,25]
private noncomputable def box223 : List (Fin 29) := [3,6,12,15,20,23,25]
private noncomputable def box224 : List (Fin 29) := [5,7,9,13,21,24,25]
private noncomputable def box225 : List (Fin 29) := [2,6,11,13,19,25,27]
private noncomputable def box226 : List (Fin 29) := [2,7,10,13,20,24,27]
private noncomputable def box227 : List (Fin 29) := [3,6,11,14,17,24,27]
private noncomputable def box228 : List (Fin 29) := [3,6,11,17,21,22,25]
private noncomputable def box229 : List (Fin 29) := [3,6,10,17,20,24,25]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(87,box218),(783,box15),(812,box217),(29,box219),(29,box220),(87,box221),(232,box17),(116,box222),(87,box223),(29,box224),(29,box225),(435,box226),(174,box227),(406,box228),(29,box229)] [] 812
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box230 : List (Fin 29) := [1,2,4,9,16,26,28]
private noncomputable def pos39 := box230 :: pos37
private noncomputable def neg39 := box230 :: neg0
private noncomputable def mask39 : Nat := unionDigits% 29 1 1 seedMask [3,6,10,11,12,16,28] [2,4,6,10,11,21,28] [2,4,6,11,13,24,27] [2,6,10,12,16,21,24] [0,7,11,15,17,20,26] [2,3,6,10,15,24,28] [1,4,8,12,16,18,28] [1,2,4,9,16,26,28]
private theorem cached39 : fullMask 1 box230 ||| mask37 = mask39 := by decide +kernel
private theorem eq39 : fullUnion 1 pos39 = mask39 := (congrArg (fun a => fullMask 1 box230 ||| a) eq37).trans cached39
private noncomputable def box231 : List (Fin 29) := [3,7,9,12,20,24,27]
private noncomputable def box232 : List (Fin 29) := [5,11,12,15,18,20,24]
private noncomputable def box233 : List (Fin 29) := [6,7,12,16,18,20,25]
private noncomputable def box234 : List (Fin 29) := [6,8,12,13,18,21,25]
private noncomputable def box235 : List (Fin 29) := [3,6,11,15,20,24,25]
private noncomputable def box236 : List (Fin 29) := [6,7,11,15,17,22,25]
private noncomputable def box237 : List (Fin 29) := [3,8,11,12,18,23,27]
private noncomputable def box238 : List (Fin 29) := [3,6,10,13,18,24,27]
private noncomputable def box239 : List (Fin 29) := [3,8,10,13,18,22,27]
private noncomputable def box240 : List (Fin 29) := [3,6,10,17,20,23,25]
private noncomputable def box241 : List (Fin 29) := [5,8,12,16,17,22,24]
private noncomputable def box242 : List (Fin 29) := [5,7,11,13,20,22,25]
private noncomputable def box243 : List (Fin 29) := [5,8,11,13,20,21,25]
private noncomputable def box244 : List (Fin 29) := [3,10,11,13,20,23,25]
private noncomputable def box245 : List (Fin 29) := [5,8,11,13,17,20,27]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(145,box231),(3045,box230),(1073,box15),(1972,box17),(406,box232),(493,box233),(348,box234),(493,box235),(174,box236),(58,box228),(522,box237),(899,box238),(377,box239),(87,box240),(1102,box241),(261,box242),(667,box243),(464,box244),(29,box245)] [] 3045
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box246 : List (Fin 29) := [0,5,10,16,19,23,24]
private noncomputable def pos41 := box246 :: pos39
private noncomputable def neg41 := box246 :: neg0
private noncomputable def mask41 := fullMask 1 box246 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box246 ||| a) eq39
private noncomputable def box247 : List (Fin 29) := [1,3,6,10,20,24,25]
private noncomputable def pos42 := box247 :: pos39
private noncomputable def neg42 := box247 :: neg41
private noncomputable def mask42 := fullMask 1 box247 ||| mask39
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box247 ||| a) eq39
private noncomputable def box248 : List (Fin 29) := [4,5,12,15,17,21,28]
private noncomputable def box249 : List (Fin 29) := [2,4,14,17,18,25,27]
private noncomputable def box250 : List (Fin 29) := [8,11,13,16,17,18,26]
private noncomputable def box251 : List (Fin 29) := [7,10,13,14,17,18,27]
private noncomputable def box252 : List (Fin 29) := [7,9,12,16,17,18,27]
private noncomputable def box253 : List (Fin 29) := [4,7,11,13,18,21,27]
private noncomputable def box254 : List (Fin 29) := [4,9,12,13,16,21,27]
private noncomputable def box255 : List (Fin 29) := [4,5,9,13,18,23,28]
private noncomputable def box256 : List (Fin 29) := [4,5,12,13,18,23,27]
private noncomputable def box257 : List (Fin 29) := [2,8,11,13,17,23,28]
private noncomputable def box258 : List (Fin 29) := [2,8,11,15,18,22,27]
private noncomputable def box259 : List (Fin 29) := [2,8,11,14,18,21,28]
private noncomputable def box260 : List (Fin 29) := [1,8,12,15,18,22,28]
private noncomputable def box261 : List (Fin 29) := [4,8,11,16,18,19,27]
private noncomputable def box262 : List (Fin 29) := [3,8,10,12,17,23,28]
private noncomputable def box263 : List (Fin 29) := [3,7,12,15,16,23,27]
private noncomputable def box264 : List (Fin 29) := [6,8,12,15,17,18,28]
private noncomputable def box265 : List (Fin 29) := [4,7,12,15,16,21,27]
private noncomputable def box266 : List (Fin 29) := [2,4,11,17,18,24,28]
private noncomputable def box267 : List (Fin 29) := [2,7,12,16,18,23,26]
private noncomputable def box268 : List (Fin 29) := [3,4,12,15,18,23,28]
private noncomputable def box269 : List (Fin 29) := [2,5,13,15,18,22,28]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(754,box248),(9338,box15),(551,box249),(11629,box247),(812,box250),(580,box251),(986,box252),(2291,box17),(1073,box253),(1102,box254),(754,box255),(580,box256),(6525,box257),(551,box16),(986,box258),(1334,box259),(551,box260),(551,box261),(319,box262),(145,box263),(551,box264),(5626,box265),(551,box266),(1479,box267),(87,box268),(754,box269)] [] 12180
private theorem checked43 : leaf43.checkCount tally 6 376740 mask39 pos39 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos39 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq39 checked43
private noncomputable def box270 : List (Fin 29) := [1,4,8,11,13,25,28]
private noncomputable def pos44 := box270 :: pos42
private noncomputable def neg44 := box270 :: neg41
private noncomputable def mask44 := fullMask 1 box270 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box270 ||| a) eq42
private noncomputable def box271 : List (Fin 29) := [3,8,10,15,18,22,26]
private noncomputable def box272 : List (Fin 29) := [3,9,12,14,18,22,25]
private noncomputable def box273 : List (Fin 29) := [3,8,11,16,18,22,25]
private noncomputable def box274 : List (Fin 29) := [3,9,13,15,17,22,25]
private noncomputable def box275 : List (Fin 29) := [3,6,15,16,18,21,26]
private noncomputable def box276 : List (Fin 29) := [6,8,9,17,18,20,26]
private noncomputable def box277 : List (Fin 29) := [5,7,12,14,18,20,26]
private noncomputable def box278 : List (Fin 29) := [2,7,10,15,18,23,27]
private noncomputable def box279 : List (Fin 29) := [6,10,12,15,17,18,27]
private noncomputable def box280 : List (Fin 29) := [2,7,12,17,18,21,27]
private noncomputable def box281 : List (Fin 29) := [3,7,12,15,17,21,27]
private noncomputable def box282 : List (Fin 29) := [3,6,12,15,18,20,28]
private noncomputable def box283 : List (Fin 29) := [3,6,9,16,18,21,28]
private noncomputable def box284 : List (Fin 29) := [4,8,11,13,18,20,27]
private noncomputable def box285 : List (Fin 29) := [3,7,13,15,18,20,27]
private noncomputable def box286 : List (Fin 29) := [3,6,12,14,18,23,26]
private noncomputable def box287 : List (Fin 29) := [3,6,9,17,18,22,27]
private noncomputable def box288 : List (Fin 29) := [3,9,13,16,18,22,24]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(12412,box246),(13282,box270),(841,box271),(319,box272),(986,box273),(29,box274),(1015,box275),(406,box276),(2929,box17),(116,box277),(9947,box15),(145,box278),(1218,box279),(4147,box280),(6351,box281),(1160,box282),(174,box283),(348,box284),(986,box16),(928,box285),(1305,box286),(1479,box287),(29,box288)] [] 14616
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box289 : List (Fin 29) := [1,6,8,12,18,21,25]
private noncomputable def pos46 := box289 :: pos44
private noncomputable def neg46 := box289 :: neg41
private noncomputable def mask46 := fullMask 1 box289 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box289 ||| a) eq44
private noncomputable def box290 : List (Fin 29) := [2,4,10,16,20,24,27]
private noncomputable def box291 : List (Fin 29) := [3,10,13,14,17,19,28]
private noncomputable def box292 : List (Fin 29) := [3,6,11,13,16,24,28]
private noncomputable def box293 : List (Fin 29) := [2,7,11,15,17,24,27]
private noncomputable def box294 : List (Fin 29) := [3,7,11,15,16,23,27]
private noncomputable def box295 : List (Fin 29) := [3,5,11,13,17,24,28]
private noncomputable def box296 : List (Fin 29) := [2,4,13,15,20,23,27]
private noncomputable def box297 : List (Fin 29) := [4,7,10,14,17,20,28]
private noncomputable def box298 : List (Fin 29) := [2,7,10,14,17,23,28]
private noncomputable def box299 : List (Fin 29) := [3,9,11,13,15,23,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(203,box289),(58,box290),(145,box15),(29,box246),(58,box16),(29,box291),(58,box292),(29,box293),(58,box294),(29,box295),(58,box296),(29,box297),(29,box298),(29,box299)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box300 : List (Fin 29) := [3,6,9,13,14,18,27]
private noncomputable def pos48 := box300 :: pos46
private noncomputable def neg48 := box300 :: neg41
private noncomputable def mask48 := fullMask 1 box300 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box300 ||| a) eq46
private noncomputable def box301 : List (Fin 29) := [2,7,12,16,19,23,25]
private noncomputable def box302 : List (Fin 29) := [2,8,11,16,21,22,25]
private noncomputable def box303 : List (Fin 29) := [1,7,12,16,20,21,28]
private noncomputable def box304 : List (Fin 29) := [4,7,10,12,15,24,28]
private noncomputable def box305 : List (Fin 29) := [2,4,11,12,21,26,28]
private noncomputable def box306 : List (Fin 29) := [2,5,11,12,20,24,28]
private noncomputable def box307 : List (Fin 29) := [2,7,10,12,18,25,28]
private noncomputable def box308 : List (Fin 29) := [2,7,10,13,17,24,28]
private noncomputable def box309 : List (Fin 29) := [2,8,10,12,17,25,28]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(1015,box300),(145,box15),(725,box16),(87,box301),(87,box302),(812,box246),(29,box303),(145,box304),(145,box305),(58,box306),(348,box307),(319,box17),(87,box308),(203,box309)] [] 1015
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box310 : List (Fin 29) := [1,4,7,11,16,23,28]
private noncomputable def pos50 := box310 :: pos48
private noncomputable def neg50 := box310 :: neg41
private noncomputable def mask50 := fullMask 1 box310 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box310 ||| a) eq48
private noncomputable def box311 : List (Fin 29) := [3,8,12,15,18,21,25]
private noncomputable def box312 : List (Fin 29) := [2,6,13,17,18,21,27]
private noncomputable def box313 : List (Fin 29) := [2,6,12,13,18,25,27]
private noncomputable def box314 : List (Fin 29) := [5,6,12,13,17,21,27]
private noncomputable def box315 : List (Fin 29) := [3,9,11,15,17,20,27]
private noncomputable def box316 : List (Fin 29) := [2,8,10,13,18,24,27]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(203,box310),(145,box311),(87,box246),(203,box15),(29,box312),(29,box313),(29,box314),(58,box315),(58,box316)] [] 203
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box317 : List (Fin 29) := [6,7,9,11,13,17,25]
private noncomputable def pos52 := box317 :: pos50
private noncomputable def neg52 := box317 :: neg41
private noncomputable def mask52 := fullMask 1 box317 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box317 ||| a) eq50
private noncomputable def box318 : List (Fin 29) := [2,5,12,15,16,26,28]
private noncomputable def box319 : List (Fin 29) := [2,4,10,15,20,24,27]
private noncomputable def box320 : List (Fin 29) := [2,3,8,16,21,26,28]
private noncomputable def box321 : List (Fin 29) := [2,3,13,15,21,23,28]
private noncomputable def box322 : List (Fin 29) := [2,3,11,16,20,24,28]
private noncomputable def box323 : List (Fin 29) := [1,3,12,14,21,27,28]
private noncomputable def box324 : List (Fin 29) := [3,4,12,15,18,24,27]
private noncomputable def box325 : List (Fin 29) := [2,9,12,15,18,20,27]
private noncomputable def box326 : List (Fin 29) := [2,5,11,16,18,23,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(58,box318),(406,box317),(58,box319),(145,box15),(87,box17),(174,box246),(290,box16),(29,box320),(87,box321),(116,box322),(116,box323),(58,box324),(29,box325),(29,box326)] [] 406
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box327 : List (Fin 29) := [3,8,10,11,13,20,25]
private noncomputable def pos54 := box327 :: pos52
private noncomputable def neg54 := box327 :: neg41
private noncomputable def mask54 := fullMask 1 box327 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box327 ||| a) eq52
private noncomputable def box328 : List (Fin 29) := [2,5,7,15,21,23,28]
private noncomputable def box329 : List (Fin 29) := [1,5,11,16,18,23,28]
private noncomputable def box330 : List (Fin 29) := [2,7,13,16,17,21,27]
private noncomputable def box331 : List (Fin 29) := [4,6,7,12,18,25,28]
private noncomputable def box332 : List (Fin 29) := [2,4,12,17,18,23,27]
private noncomputable def box333 : List (Fin 29) := [2,4,12,16,18,24,27]
private noncomputable def box334 : List (Fin 29) := [2,7,9,14,17,23,28]
private noncomputable def box335 : List (Fin 29) := [3,5,7,15,18,24,28]
private noncomputable def box336 : List (Fin 29) := [3,6,7,15,17,25,28]
private noncomputable def box337 : List (Fin 29) := [2,6,11,13,17,23,28]
private noncomputable def box338 : List (Fin 29) := [1,6,11,16,17,24,28]
private noncomputable def box339 : List (Fin 29) := [1,4,7,16,21,27,28]
private noncomputable def box340 : List (Fin 29) := [4,6,12,13,16,21,28]
private noncomputable def box341 : List (Fin 29) := [2,6,12,15,17,21,28]
private noncomputable def box342 : List (Fin 29) := [2,7,9,16,17,24,27]
private noncomputable def box343 : List (Fin 29) := [1,6,7,15,21,25,28]
private noncomputable def box344 : List (Fin 29) := [1,6,12,15,18,24,27]
private noncomputable def box345 : List (Fin 29) := [1,7,12,15,18,23,27]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(116,box328),(116,box329),(290,box16),(812,box327),(29,box330),(203,box246),(232,box17),(725,box15),(29,box331),(203,box332),(290,box333),(58,box334),(116,box335),(87,box336),(58,box337),(29,box338),(87,box339),(116,box340),(116,box341),(145,box342),(87,box343),(232,box344),(29,box345)] [] 1015
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box346 : List (Fin 29) := [3,4,8,11,17,20,28]
private noncomputable def pos56 := box346 :: pos54
private noncomputable def neg56 := box346 :: neg41
private noncomputable def mask56 : Nat := unionDigits% 29 1 1 mask39 [1,3,6,10,20,24,25] [1,4,8,11,13,25,28] [1,6,8,12,18,21,25] [3,6,9,13,14,18,27] [1,4,7,11,16,23,28] [6,7,9,11,13,17,25] [3,8,10,11,13,20,25] [3,4,8,11,17,20,28]
private theorem cached56 : fullMask 1 box346 ||| mask54 = mask56 := by decide +kernel
private theorem eq56 : fullUnion 1 pos56 = mask56 := (congrArg (fun a => fullMask 1 box346 ||| a) eq54).trans cached56
private noncomputable def box347 : List (Fin 29) := [2,6,13,15,18,24,25]
private noncomputable def box348 : List (Fin 29) := [7,9,11,12,15,21,27]
private noncomputable def box349 : List (Fin 29) := [2,7,10,13,18,23,27]
private noncomputable def box350 : List (Fin 29) := [2,7,12,13,18,22,27]
private noncomputable def box351 : List (Fin 29) := [2,7,12,14,16,24,27]
private noncomputable def box352 : List (Fin 29) := [1,8,11,13,18,25,27]
private noncomputable def box353 : List (Fin 29) := [1,7,12,13,18,26,27]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(203,box346),(174,box15),(29,box17),(145,box246),(87,box347),(29,box348),(29,box349),(29,box350),(58,box351),(29,box352),(29,box353)] [] 203
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box354 : List (Fin 29) := [3,6,8,12,14,21,28]
private noncomputable def pos58 := box354 :: pos56
private noncomputable def neg58 := box354 :: neg41
private noncomputable def mask58 := fullMask 1 box354 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box354 ||| a) eq56
private noncomputable def box355 : List (Fin 29) := [1,5,9,15,17,27,28]
private noncomputable def box356 : List (Fin 29) := [1,7,10,12,20,25,27]
private noncomputable def box357 : List (Fin 29) := [1,7,10,11,20,25,28]
private noncomputable def box358 : List (Fin 29) := [1,6,11,12,19,24,28]
private noncomputable def box359 : List (Fin 29) := [3,7,11,13,18,24,25]
private noncomputable def box360 : List (Fin 29) := [1,4,11,17,18,26,27]
private noncomputable def box361 : List (Fin 29) := [2,4,10,15,18,25,27]
private noncomputable def box362 : List (Fin 29) := [4,6,11,13,17,21,27]
private noncomputable def box363 : List (Fin 29) := [2,7,11,13,17,23,27]
private noncomputable def box364 : List (Fin 29) := [1,4,9,17,20,24,27]
private noncomputable def box365 : List (Fin 29) := [1,4,10,16,20,24,27]
private noncomputable def box366 : List (Fin 29) := [7,10,12,15,16,18,25]
private noncomputable def box367 : List (Fin 29) := [1,7,10,15,18,22,28]
private noncomputable def box368 : List (Fin 29) := [1,7,9,13,18,25,28]
private noncomputable def box369 : List (Fin 29) := [2,7,13,16,18,21,25]
private noncomputable def box370 : List (Fin 29) := [2,11,13,15,18,20,25]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(1653,box355),(30276,box15),(1044,box17),(1566,box356),(58,box357),(812,box358),(49590,box354),(9686,box359),(812,box360),(17197,box361),(1160,box362),(24969,box363),(2494,box364),(9425,box365),(28188,box16),(35061,box246),(7308,box366),(812,box367),(6351,box368),(7482,box369),(9628,box370)] [] 59276
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box371 : List (Fin 29) := [1,3,6,9,20,27,28]
private noncomputable def pos60 := box371 :: pos58
private noncomputable def neg60 := box371 :: neg41
private noncomputable def mask60 := fullMask 1 box371 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box371 ||| a) eq58
private noncomputable def box372 : List (Fin 29) := [3,7,12,13,18,22,25]
private noncomputable def box373 : List (Fin 29) := [4,6,11,13,17,23,25]
private noncomputable def box374 : List (Fin 29) := [4,7,11,13,16,21,27]
private noncomputable def box375 : List (Fin 29) := [2,8,12,16,18,21,24]
private noncomputable def box376 : List (Fin 29) := [1,6,12,14,17,24,27]
private noncomputable def box377 : List (Fin 29) := [2,7,11,15,18,21,26]
private noncomputable def box378 : List (Fin 29) := [2,7,12,15,16,23,26]
private noncomputable def box379 : List (Fin 29) := [2,8,12,15,18,22,24]
private noncomputable def box380 : List (Fin 29) := [2,4,12,15,17,22,28]
private noncomputable def box381 : List (Fin 29) := [4,8,11,14,16,18,28]
private noncomputable def box382 : List (Fin 29) := [4,10,12,16,17,18,25]
private noncomputable def box383 : List (Fin 29) := [3,7,13,15,16,22,25]
private noncomputable def box384 : List (Fin 29) := [4,8,11,14,17,20,25]
private noncomputable def box385 : List (Fin 29) := [2,5,11,13,18,23,27]
private noncomputable def box386 : List (Fin 29) := [2,8,11,13,17,23,26]
private noncomputable def box387 : List (Fin 29) := [5,8,13,15,17,18,25]
private noncomputable def box388 : List (Fin 29) := [4,7,12,14,17,21,24]
private noncomputable def box389 : List (Fin 29) := [2,4,11,15,17,25,27]
private noncomputable def box390 : List (Fin 29) := [5,8,11,13,16,21,25]
private noncomputable def box391 : List (Fin 29) := [4,9,12,13,16,21,25]
private noncomputable def box392 : List (Fin 29) := [1,7,11,13,16,25,28]
private noncomputable def box393 : List (Fin 29) := [4,8,10,13,16,23,25]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(5974,box15),(1624,box372),(1653,box373),(667,box374),(10904,box371),(1102,box375),(4698,box246),(232,box376),(3857,box377),(116,box378),(3741,box379),(667,box380),(87,box381),(986,box382),(261,box383),(1363,box384),(2117,box17),(522,box16),(174,box385),(2320,box386),(1218,box387),(3016,box388),(812,box389),(725,box390),(1305,box391),(1131,box392),(1711,box393)] [] 12789
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box394 : List (Fin 29) := [2,6,8,15,20,23,25]
private noncomputable def box395 : List (Fin 29) := [4,9,12,15,16,18,25]
private noncomputable def box396 : List (Fin 29) := [1,6,11,16,18,24,25]
private noncomputable def box397 : List (Fin 29) := [1,6,11,13,17,23,28]
private noncomputable def box398 : List (Fin 29) := [1,6,10,13,18,23,28]
private noncomputable def box399 : List (Fin 29) := [3,7,10,13,16,21,28]
private noncomputable def box400 : List (Fin 29) := [1,7,12,13,16,23,28]
private noncomputable def box401 : List (Fin 29) := [1,7,11,12,18,23,28]
private noncomputable def box402 : List (Fin 29) := [2,3,8,15,21,24,27]
private noncomputable def box403 : List (Fin 29) := [4,7,11,14,16,21,25]
private noncomputable def box404 : List (Fin 29) := [1,4,10,12,20,25,28]
private noncomputable def box405 : List (Fin 29) := [2,7,9,13,17,23,27]
private noncomputable def box406 : List (Fin 29) := [2,6,10,12,18,23,27]
private noncomputable def box407 : List (Fin 29) := [2,5,9,13,18,24,27]
private noncomputable def box408 : List (Fin 29) := [1,4,7,16,20,24,28]
private noncomputable def box409 : List (Fin 29) := [3,7,11,15,18,20,25]
private noncomputable def box410 : List (Fin 29) := [1,4,11,15,18,24,27]
private noncomputable def box411 : List (Fin 29) := [2,6,11,15,18,20,27]
private noncomputable def box412 : List (Fin 29) := [3,5,8,12,18,25,27]
private noncomputable def box413 : List (Fin 29) := [2,6,8,12,19,24,27]
private noncomputable def box414 : List (Fin 29) := [1,4,8,16,18,25,28]
private noncomputable def box415 : List (Fin 29) := [1,4,9,13,21,25,27]
private noncomputable def box416 : List (Fin 29) := [2,6,12,15,18,21,25]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(66120,box15),(27463,box16),(5742,box394),(4263,box395),(5249,box396),(28449,box397),(6090,box398),(34655,box399),(1189,box400),(1856,box401),(18357,box402),(23316,box183),(27463,box403),(16936,box404),(14355,box405),(19546,box406),(7076,box407),(841,box408),(13224,box409),(11281,box410),(6061,box411),(4031,box412),(11107,box413),(3567,box414),(16356,box246),(1769,box415),(11339,box416)] [] 93583
private theorem checked62 : leaf62.checkCount tally 6 376740 mask60 pos60 neg41 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq60 checked62
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg41 := SignCertificate.splitExcludes box371 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg41 := SignCertificate.splitExcludes box354 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg41 := SignCertificate.splitExcludes box346 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg41 := SignCertificate.splitExcludes box327 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg41 := SignCertificate.splitExcludes box317 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg41 := SignCertificate.splitExcludes box310 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg41 := SignCertificate.splitExcludes box300 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg41 := SignCertificate.splitExcludes box289 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg41 := SignCertificate.splitExcludes box270 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.splitExcludes box247 (by decide) ok44 ok43
private noncomputable def box417 : List (Fin 29) := [1,3,8,12,17,20,28]
private noncomputable def pos63 := box417 :: pos41
private noncomputable def neg63 := box417 :: neg0
private noncomputable def mask63 := fullMask 1 box417 ||| mask41
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box417 ||| a) eq41
private noncomputable def box418 : List (Fin 29) := [2,6,10,16,18,23,27]
private noncomputable def box419 : List (Fin 29) := [4,8,11,14,18,21,25]
private noncomputable def box420 : List (Fin 29) := [4,8,12,14,16,24,25]
private noncomputable def box421 : List (Fin 29) := [5,7,10,13,15,24,27]
private noncomputable def box422 : List (Fin 29) := [4,6,7,13,21,24,27]
private noncomputable def box423 : List (Fin 29) := [4,7,10,11,18,24,27]
private noncomputable def box424 : List (Fin 29) := [3,7,11,16,18,23,25]
private noncomputable def box425 : List (Fin 29) := [4,6,11,13,21,23,25]
private noncomputable def box426 : List (Fin 29) := [2,7,11,16,21,23,25]
private noncomputable def box427 : List (Fin 29) := [2,7,11,13,18,24,27]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(174,box418),(29,box419),(116,box420),(435,box15),(406,box417),(87,box17),(58,box421),(29,box422),(29,box423),(87,box424),(116,box425),(29,box426),(29,box86),(58,box427)] [] 406
private theorem checked64 : leaf64.checkCount tally 6 376740 mask41 pos41 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos41 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq41 checked64
private noncomputable def box428 : List (Fin 29) := [0,6,12,16,18,22,25]
private noncomputable def pos65 := box428 :: pos63
private noncomputable def neg65 := box428 :: neg0
private noncomputable def mask65 := fullMask 1 box428 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box428 ||| a) eq63
private noncomputable def box429 : List (Fin 29) := [1,7,11,15,16,20,23]
private noncomputable def pos66 := box429 :: pos63
private noncomputable def neg66 := box429 :: neg65
private noncomputable def mask66 := fullMask 1 box429 ||| mask63
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box429 ||| a) eq63
private noncomputable def box430 : List (Fin 29) := [3,7,12,13,17,21,28]
private noncomputable def box431 : List (Fin 29) := [3,5,9,13,18,24,28]
private noncomputable def box432 : List (Fin 29) := [3,6,10,12,19,24,27]
private noncomputable def box433 : List (Fin 29) := [4,8,10,12,18,21,27]
private noncomputable def box434 : List (Fin 29) := [2,4,12,17,18,25,27]
private noncomputable def box435 : List (Fin 29) := [2,6,10,13,17,25,28]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(29,box430),(29,box428),(290,box429),(145,box16),(203,box15),(87,box431),(87,box432),(29,box433),(29,box434),(87,box435)] [(87,box50),(87,box246)] 203
private theorem checked67 : leaf67.checkCount tally 6 376740 mask63 pos63 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos63 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq63 checked67
private noncomputable def box436 : List (Fin 29) := [2,5,8,11,13,24,28]
private noncomputable def pos68 := box436 :: pos66
private noncomputable def neg68 := box436 :: neg65
private noncomputable def mask68 := fullMask 1 box436 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box436 ||| a) eq66
private noncomputable def box437 : List (Fin 29) := [3,7,12,16,20,21,25]
private noncomputable def box438 : List (Fin 29) := [3,7,10,15,18,21,27]
private noncomputable def box439 : List (Fin 29) := [3,4,10,16,18,25,27]
private noncomputable def box440 : List (Fin 29) := [4,6,10,12,17,24,27]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(87,box15),(58,box315),(116,box16),(29,box437),(203,box436),(87,box428),(58,box438),(58,box439),(116,box17),(29,box440)] [] 203
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box441 : List (Fin 29) := [1,2,7,12,20,23,28]
private noncomputable def pos70 := box441 :: pos68
private noncomputable def neg70 := box441 :: neg65
private noncomputable def mask70 := fullMask 1 box441 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box441 ||| a) eq68
private noncomputable def box442 : List (Fin 29) := [4,9,11,15,16,19,27]
private noncomputable def box443 : List (Fin 29) := [5,8,11,14,18,21,24]
private noncomputable def box444 : List (Fin 29) := [4,6,11,15,17,24,25]
private noncomputable def box445 : List (Fin 29) := [4,8,10,16,17,21,25]
private noncomputable def box446 : List (Fin 29) := [3,8,10,15,18,21,26]
private noncomputable def box447 : List (Fin 29) := [3,5,10,15,17,24,27]
private noncomputable def box448 : List (Fin 29) := [3,6,11,13,17,23,27]
private noncomputable def box449 : List (Fin 29) := [3,8,10,13,18,21,27]
private noncomputable def box450 : List (Fin 29) := [4,8,13,15,16,21,25]
private noncomputable def box451 : List (Fin 29) := [3,6,10,14,18,23,26]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(58,box428),(203,box441),(58,box442),(145,box15),(29,box443),(58,box444),(58,box445),(29,box446),(29,box447),(58,box448),(58,box449),(29,box450),(29,box451)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box452 : List (Fin 29) := [1,3,11,15,18,23,25]
private noncomputable def pos72 := box452 :: pos70
private noncomputable def neg72 := box452 :: neg65
private noncomputable def mask72 := fullMask 1 box452 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box452 ||| a) eq70
private noncomputable def box453 : List (Fin 29) := [5,7,9,13,16,21,27]
private noncomputable def box454 : List (Fin 29) := [2,6,11,12,20,24,27]
private noncomputable def box455 : List (Fin 29) := [6,8,9,12,16,20,28]
private noncomputable def box456 : List (Fin 29) := [4,7,10,13,16,20,28]
private noncomputable def box457 : List (Fin 29) := [2,7,10,14,16,24,28]
private noncomputable def box458 : List (Fin 29) := [2,7,8,16,17,24,28]
private noncomputable def box459 : List (Fin 29) := [4,7,8,12,16,24,28]
private noncomputable def box460 : List (Fin 29) := [5,8,11,13,17,22,24]
private noncomputable def box461 : List (Fin 29) := [2,8,11,12,17,23,28]
private noncomputable def box462 : List (Fin 29) := [4,6,10,13,17,21,27]
private noncomputable def box463 : List (Fin 29) := [2,7,12,14,17,21,28]
private noncomputable def box464 : List (Fin 29) := [2,6,12,13,20,21,28]
private noncomputable def box465 : List (Fin 29) := [2,5,8,14,20,24,28]
private noncomputable def box466 : List (Fin 29) := [5,8,12,14,17,20,24]
private noncomputable def box467 : List (Fin 29) := [6,8,10,13,16,20,26]
private noncomputable def box468 : List (Fin 29) := [2,6,10,16,20,21,27]
private noncomputable def box469 : List (Fin 29) := [2,7,10,12,19,24,27]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(1015,box16),(3451,box452),(580,box453),(174,box454),(2291,box15),(580,box455),(203,box456),(406,box457),(493,box458),(290,box17),(580,box459),(145,box460),(58,box461),(1653,box462),(29,box463),(725,box464),(377,box465),(58,box466),(145,box467),(174,box468),(870,box469)] [] 3451
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box470 : List (Fin 29) := [3,4,8,10,17,24,27]
private noncomputable def pos74 := box470 :: pos72
private noncomputable def neg74 := box470 :: neg65
private noncomputable def mask74 := fullMask 1 box470 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box470 ||| a) eq72
private noncomputable def box471 : List (Fin 29) := [2,7,11,13,15,26,28]
private noncomputable def box472 : List (Fin 29) := [5,6,10,13,16,20,28]
private noncomputable def box473 : List (Fin 29) := [2,6,12,13,16,24,28]
private noncomputable def box474 : List (Fin 29) := [2,9,11,13,18,20,28]
private noncomputable def box475 : List (Fin 29) := [2,7,10,13,19,21,28]
private noncomputable def box476 : List (Fin 29) := [2,11,12,15,18,21,25]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(203,box470),(87,box17),(145,box428),(174,box15),(29,box471),(29,box472),(29,box473),(29,box474),(87,box475),(29,box476)] [] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box477 : List (Fin 29) := [1,3,12,15,16,24,27]
private noncomputable def pos76 := box477 :: pos74
private noncomputable def neg76 := box477 :: neg65
private noncomputable def mask76 : Nat := unionDigits% 29 1 1 mask39 [0,5,10,16,19,23,24] [1,3,8,12,17,20,28] [1,7,11,15,16,20,23] [2,5,8,11,13,24,28] [1,2,7,12,20,23,28] [1,3,11,15,18,23,25] [3,4,8,10,17,24,27] [1,3,12,15,16,24,27]
private theorem cached76 : fullMask 1 box477 ||| mask74 = mask76 := by decide +kernel
private theorem eq76 : fullUnion 1 pos76 = mask76 := (congrArg (fun a => fullMask 1 box477 ||| a) eq74).trans cached76
private noncomputable def box478 : List (Fin 29) := [6,8,10,11,17,21,25]
private noncomputable def box479 : List (Fin 29) := [6,7,10,11,19,21,25]
private noncomputable def box480 : List (Fin 29) := [5,7,9,14,17,20,25]
private noncomputable def box481 : List (Fin 29) := [4,8,10,13,17,20,25]
private noncomputable def box482 : List (Fin 29) := [2,5,11,12,18,24,28]
private noncomputable def box483 : List (Fin 29) := [2,5,11,17,20,23,25]
private noncomputable def box484 : List (Fin 29) := [2,7,9,11,20,23,28]
private noncomputable def box485 : List (Fin 29) := [3,6,9,11,18,23,28]
private noncomputable def box486 : List (Fin 29) := [2,6,9,13,18,22,28]
private noncomputable def box487 : List (Fin 29) := [2,7,10,14,18,20,28]
private noncomputable def box488 : List (Fin 29) := [2,7,11,16,18,19,28]
private noncomputable def box489 : List (Fin 29) := [2,7,10,11,17,25,28]
private noncomputable def box490 : List (Fin 29) := [2,7,10,13,18,22,27]
private noncomputable def box491 : List (Fin 29) := [5,7,8,13,18,22,25]
private noncomputable def box492 : List (Fin 29) := [4,8,11,14,18,20,23]
private noncomputable def box493 : List (Fin 29) := [4,6,10,14,18,21,25]
private noncomputable def box494 : List (Fin 29) := [4,6,9,11,18,21,28]
private noncomputable def box495 : List (Fin 29) := [5,7,11,13,19,21,23]
private noncomputable def box496 : List (Fin 29) := [2,6,10,13,19,21,28]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(1276,box16),(1160,box15),(58,box17),(377,box478),(29,box479),(2378,box477),(116,box480),(203,box481),(58,box482),(58,box483),(464,box484),(58,box485),(580,box486),(203,box487),(58,box488),(406,box489),(58,box490),(464,box491),(116,box492),(783,box493),(58,box494),(580,box495),(551,box496)] [] 2436
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box497 : List (Fin 29) := [2,6,11,15,18,21,25]
private noncomputable def pos78 := box497 :: pos76
private noncomputable def neg78 := box497 :: neg65
private noncomputable def mask78 := fullMask 1 box497 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box497 ||| a) eq76
private noncomputable def box498 : List (Fin 29) := [2,3,7,16,20,25,28]
private noncomputable def box499 : List (Fin 29) := [3,6,10,12,17,21,28]
private noncomputable def box500 : List (Fin 29) := [1,3,11,15,21,24,28]
private noncomputable def box501 : List (Fin 29) := [4,7,11,13,15,18,28]
private noncomputable def box502 : List (Fin 29) := [4,7,11,13,18,20,24]
private noncomputable def box503 : List (Fin 29) := [2,7,10,12,16,24,28]
private noncomputable def box504 : List (Fin 29) := [2,4,10,13,20,24,27]
private noncomputable def box505 : List (Fin 29) := [1,8,10,13,16,24,28]
private noncomputable def box506 : List (Fin 29) := [4,8,12,13,17,20,23]
private noncomputable def box507 : List (Fin 29) := [3,7,10,12,16,23,27]
private noncomputable def box508 : List (Fin 29) := [3,6,8,13,17,24,27]
private noncomputable def box509 : List (Fin 29) := [3,7,12,14,17,21,25]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(29,box498),(29,box428),(203,box15),(87,box16),(29,box499),(116,box497),(29,box500),(29,box501),(29,box502),(29,box503),(29,box504),(58,box505),(29,box506),(58,box507),(29,box508),(29,box509)] [] 203
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box510 : List (Fin 29) := [1,5,12,14,17,25,26]
private noncomputable def box511 : List (Fin 29) := [1,5,11,17,21,22,24]
private noncomputable def box512 : List (Fin 29) := [1,7,10,14,19,23,25]
private noncomputable def box513 : List (Fin 29) := [2,5,9,11,20,23,26]
private noncomputable def box514 : List (Fin 29) := [7,9,11,12,14,18,20]
private noncomputable def box515 : List (Fin 29) := [7,9,10,14,16,18,19]
private noncomputable def box516 : List (Fin 29) := [7,9,11,13,14,17,20]
private noncomputable def box517 : List (Fin 29) := [6,9,10,15,16,18,19]
private noncomputable def box518 : List (Fin 29) := [0,6,8,13,21,24,27]
private noncomputable def box519 : List (Fin 29) := [0,6,8,14,21,25,26]
private noncomputable def box520 : List (Fin 29) := [0,6,8,18,19,23,27]
private noncomputable def box521 : List (Fin 29) := [0,5,11,13,20,22,28]
private noncomputable def box522 : List (Fin 29) := [2,4,10,17,18,22,26]
private noncomputable def box523 : List (Fin 29) := [3,4,11,14,16,22,27]
private noncomputable def box524 : List (Fin 29) := [2,4,11,16,18,19,28]
private noncomputable def box525 : List (Fin 29) := [2,4,12,13,18,20,28]
private noncomputable def box526 : List (Fin 29) := [3,4,10,13,16,21,28]
private noncomputable def box527 : List (Fin 29) := [1,3,4,17,20,26,28]
private noncomputable def box528 : List (Fin 29) := [1,3,4,13,22,27,28]
private noncomputable def box529 : List (Fin 29) := [2,3,4,16,22,24,28]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(812,box510),(232,box511),(1624,box512),(754,box513),(986,box514),(145,box515),(725,box516),(145,box517),(1624,box518),(609,box519),(667,box520),(145,box521),(551,box522),(899,box523),(464,box524),(87,box525),(580,box526),(348,box527),(29,box528),(1189,box529)] [] 3045
private theorem checked80 : leaf80.checkCount tally 6 376740 mask78 pos78 neg65 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq78 checked80
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg65 := SignCertificate.splitExcludes box497 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg65 := SignCertificate.splitExcludes box477 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg65 := SignCertificate.splitExcludes box470 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg65 := SignCertificate.splitExcludes box452 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg65 := SignCertificate.splitExcludes box441 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg65 := SignCertificate.splitExcludes box436 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.splitExcludes box429 (by decide) ok68 ok67
private noncomputable def box530 : List (Fin 29) := [2,3,6,15,17,18,28]
private noncomputable def pos81 := box530 :: pos65
private noncomputable def neg81 := box530 :: neg0
private noncomputable def mask81 := fullMask 1 box530 ||| mask65
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box530 ||| a) eq65
private noncomputable def box531 : List (Fin 29) := [2,6,7,16,20,25,27]
private noncomputable def box532 : List (Fin 29) := [3,8,12,13,19,23,25]
private noncomputable def box533 : List (Fin 29) := [1,6,11,12,20,25,28]
private noncomputable def box534 : List (Fin 29) := [3,8,11,12,20,21,27]
private noncomputable def box535 : List (Fin 29) := [4,10,11,13,16,24,25]
private noncomputable def box536 : List (Fin 29) := [4,7,10,12,16,24,27]
private noncomputable def box537 : List (Fin 29) := [1,8,10,13,21,24,27]
private noncomputable def box538 : List (Fin 29) := [5,7,10,12,20,23,25]
private noncomputable def box539 : List (Fin 29) := [6,7,11,12,18,23,25]
private noncomputable def box540 : List (Fin 29) := [4,8,11,12,19,23,25]
private noncomputable def box541 : List (Fin 29) := [1,9,12,16,21,24,25]
private noncomputable def box542 : List (Fin 29) := [4,7,9,13,20,23,25]
private noncomputable def box543 : List (Fin 29) := [3,7,11,13,22,23,25]
private noncomputable def box544 : List (Fin 29) := [4,7,12,13,16,21,27]
private noncomputable def box545 : List (Fin 29) := [2,7,11,12,21,23,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(725,box531),(46661,box15),(43123,box530),(1479,box532),(5597,box533),(2349,box534),(2494,box454),(14529,box535),(7540,box536),(24592,box537),(5945,box16),(2059,box538),(5249,box539),(14355,box540),(464,box541),(14181,box17),(1595,box542),(1769,box543),(4756,box544),(2378,box545)] [] 48720
private theorem checked82 : leaf82.checkCount tally 6 376740 mask65 pos65 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos65 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq65 checked82
private noncomputable def box546 : List (Fin 29) := [3,9,11,12,15,16,25]
private noncomputable def pos83 := box546 :: pos81
private noncomputable def neg83 := box546 :: neg0
private noncomputable def mask83 := fullMask 1 box546 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box546 ||| a) eq81
private noncomputable def box547 : List (Fin 29) := [1,6,7,14,21,27,28]
private noncomputable def box548 : List (Fin 29) := [2,6,7,13,22,24,28]
private noncomputable def box549 : List (Fin 29) := [3,6,7,13,19,24,28]
private noncomputable def box550 : List (Fin 29) := [2,6,12,13,18,24,27]
private noncomputable def box551 : List (Fin 29) := [2,7,10,13,19,23,27]
private noncomputable def box552 : List (Fin 29) := [2,5,10,13,18,24,28]
private noncomputable def box553 : List (Fin 29) := [2,6,10,13,20,23,27]
private noncomputable def box554 : List (Fin 29) := [4,6,7,12,21,24,27]
private noncomputable def box555 : List (Fin 29) := [2,6,11,14,18,23,27]
private noncomputable def box556 : List (Fin 29) := [2,6,11,17,19,21,27]
private noncomputable def box557 : List (Fin 29) := [1,6,11,13,21,25,27]
private noncomputable def box558 : List (Fin 29) := [2,6,7,17,18,25,28]
private noncomputable def box559 : List (Fin 29) := [2,7,8,13,21,24,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(986,box16),(841,box546),(87,box547),(29,box548),(174,box549),(29,box550),(29,box551),(406,box17),(493,box15),(609,box552),(58,box553),(145,box554),(29,box555),(87,box556),(58,box557),(116,box558),(29,box559)] [] 1015
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box560 : List (Fin 29) := [1,2,4,10,22,25,27]
private noncomputable def pos85 := box560 :: pos83
private noncomputable def neg85 := box560 :: neg0
private noncomputable def mask85 := fullMask 1 box560 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box560 ||| a) eq83
private noncomputable def box561 : List (Fin 29) := [2,5,11,15,18,23,27]
private noncomputable def box562 : List (Fin 29) := [3,6,8,13,19,23,27]
private noncomputable def box563 : List (Fin 29) := [3,9,14,15,18,20,25]
private noncomputable def box564 : List (Fin 29) := [5,7,8,13,17,24,26]
private noncomputable def box565 : List (Fin 29) := [5,6,9,13,17,24,26]
private noncomputable def box566 : List (Fin 29) := [3,6,12,15,17,20,28]
private noncomputable def box567 : List (Fin 29) := [3,5,9,12,18,24,28]
private noncomputable def box568 : List (Fin 29) := [5,7,9,12,18,20,28]
private noncomputable def box569 : List (Fin 29) := [6,8,11,13,17,18,28]
private noncomputable def box570 : List (Fin 29) := [5,8,10,13,18,20,26]
private noncomputable def box571 : List (Fin 29) := [3,8,11,15,17,21,26]
private noncomputable def box572 : List (Fin 29) := [5,9,11,13,16,20,26]
private noncomputable def box573 : List (Fin 29) := [3,9,12,14,18,20,26]
private noncomputable def box574 : List (Fin 29) := [3,6,12,13,18,23,26]
private noncomputable def box575 : List (Fin 29) := [3,6,11,13,18,24,26]
private noncomputable def box576 : List (Fin 29) := [5,8,12,15,17,20,24]
private noncomputable def box577 : List (Fin 29) := [6,8,9,12,16,24,26]
private noncomputable def box578 : List (Fin 29) := [3,8,11,13,17,20,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(290,box561),(261,box562),(551,box16),(16501,box560),(15660,box17),(551,box563),(348,box564),(464,box565),(3770,box566),(4988,box567),(1044,box568),(5394,box569),(551,box570),(1392,box571),(4437,box572),(493,box573),(58,box574),(3683,box575),(3277,box576),(3422,box577),(1856,box578),(1653,box15)] [] 17052
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box579 : List (Fin 29) := [5,6,10,12,14,18,24]
private noncomputable def pos87 := box579 :: pos85
private noncomputable def neg87 := box579 :: neg0
private noncomputable def mask87 := fullMask 1 box579 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box579 ||| a) eq85
private noncomputable def box580 : List (Fin 29) := [2,3,10,16,19,25,28]
private noncomputable def box581 : List (Fin 29) := [2,3,12,13,21,25,28]
private noncomputable def box582 : List (Fin 29) := [2,7,9,13,16,25,28]
private noncomputable def box583 : List (Fin 29) := [3,9,10,13,17,21,27]
private noncomputable def box584 : List (Fin 29) := [3,8,11,13,17,21,27]
private noncomputable def box585 : List (Fin 29) := [1,3,11,15,21,25,28]
private noncomputable def box586 : List (Fin 29) := [2,3,11,16,21,23,28]
private noncomputable def box587 : List (Fin 29) := [1,3,13,16,23,25,27]
private noncomputable def box588 : List (Fin 29) := [2,9,12,13,16,24,27]
private noncomputable def box589 : List (Fin 29) := [1,7,11,13,19,25,27]
private noncomputable def box590 : List (Fin 29) := [2,4,11,13,20,25,27]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(58,box580),(29,box581),(116,box582),(87,box17),(348,box16),(377,box579),(232,box15),(29,box583),(58,box584),(87,box585),(116,box586),(29,box587),(29,box588),(29,box589),(58,box590)] [] 406
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box591 : List (Fin 29) := [3,7,12,15,16,18,23]
private noncomputable def pos89 := box591 :: pos87
private noncomputable def neg89 := box591 :: neg0
private noncomputable def mask89 : Nat := unionDigits% 29 1 1 mask39 [0,5,10,16,19,23,24] [1,3,8,12,17,20,28] [0,6,12,16,18,22,25] [2,3,6,15,17,18,28] [3,9,11,12,15,16,25] [1,2,4,10,22,25,27] [5,6,10,12,14,18,24] [3,7,12,15,16,18,23]
private theorem cached89 : fullMask 1 box591 ||| mask87 = mask89 := by decide +kernel
private theorem eq89 : fullUnion 1 pos89 = mask89 := (congrArg (fun a => fullMask 1 box591 ||| a) eq87).trans cached89
private noncomputable def box592 : List (Fin 29) := [2,4,11,16,20,21,28]
private noncomputable def box593 : List (Fin 29) := [1,5,11,13,18,25,28]
private noncomputable def box594 : List (Fin 29) := [1,8,10,13,17,24,28]
private noncomputable def box595 : List (Fin 29) := [2,5,11,13,17,23,28]
private noncomputable def box596 : List (Fin 29) := [2,4,8,13,19,25,28]
private noncomputable def box597 : List (Fin 29) := [2,4,10,12,19,25,28]
private noncomputable def box598 : List (Fin 29) := [2,6,10,11,21,24,27]
private noncomputable def box599 : List (Fin 29) := [2,6,9,11,20,25,27]
private noncomputable def box600 : List (Fin 29) := [1,6,10,14,17,25,28]
private noncomputable def box601 : List (Fin 29) := [1,3,11,14,21,25,28]
private noncomputable def box602 : List (Fin 29) := [5,8,11,13,17,21,25]
private noncomputable def box603 : List (Fin 29) := [1,6,10,13,19,23,28]
private noncomputable def box604 : List (Fin 29) := [1,6,9,13,21,25,27]
private noncomputable def box605 : List (Fin 29) := [1,4,10,14,20,24,28]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(58,box592),(58,box593),(406,box16),(551,box15),(754,box591),(116,box594),(58,box595),(174,box596),(58,box597),(319,box598),(145,box599),(58,box17),(58,box600),(58,box462),(58,box601),(116,box602),(87,box603),(145,box604),(87,box605)] [] 812
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box606 : List (Fin 29) := [2,5,8,11,16,24,28]
private noncomputable def pos91 := box606 :: pos89
private noncomputable def neg91 := box606 :: neg0
private noncomputable def mask91 := fullMask 1 box606 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box606 ||| a) eq89
private noncomputable def box607 : List (Fin 29) := [3,6,7,12,18,23,28]
private noncomputable def box608 : List (Fin 29) := [2,6,10,12,17,25,27]
private noncomputable def box609 : List (Fin 29) := [4,9,11,13,18,20,25]
private noncomputable def box610 : List (Fin 29) := [3,6,10,13,18,21,27]
private noncomputable def box611 : List (Fin 29) := [3,6,10,12,16,24,27]
private noncomputable def box612 : List (Fin 29) := [3,9,11,15,18,20,25]
private noncomputable def box613 : List (Fin 29) := [3,6,9,13,15,23,28]
private noncomputable def box614 : List (Fin 29) := [1,4,13,15,18,23,28]
private noncomputable def box615 : List (Fin 29) := [3,7,10,13,15,23,27]
private noncomputable def box616 : List (Fin 29) := [3,4,7,13,18,25,28]
private noncomputable def box617 : List (Fin 29) := [1,6,11,13,18,25,27]
private noncomputable def box618 : List (Fin 29) := [3,10,11,13,18,21,25]
private noncomputable def box619 : List (Fin 29) := [3,7,10,13,18,20,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(290,box17),(290,box16),(116,box15),(29,box607),(116,box608),(290,box606),(58,box609),(29,box610),(116,box611),(29,box612),(29,box613),(29,box614),(29,box615),(29,box616),(87,box617),(87,box618),(29,box619)] [] 406
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box620 : List (Fin 29) := [1,8,11,12,16,24,28]
private noncomputable def box621 : List (Fin 29) := [1,8,10,16,20,21,25]
private noncomputable def box622 : List (Fin 29) := [1,8,10,13,18,23,26]
private noncomputable def box623 : List (Fin 29) := [1,8,11,16,17,24,25]
private noncomputable def box624 : List (Fin 29) := [1,6,7,15,20,25,26]
private noncomputable def box625 : List (Fin 29) := [3,6,11,16,17,18,28]
private noncomputable def box626 : List (Fin 29) := [3,4,6,14,18,24,28]
private noncomputable def box627 : List (Fin 29) := [3,5,6,17,20,21,27]
private noncomputable def box628 : List (Fin 29) := [3,5,10,12,17,22,27]
private noncomputable def box629 : List (Fin 29) := [3,5,12,14,16,22,26]
private noncomputable def box630 : List (Fin 29) := [4,7,11,13,18,21,23]
private noncomputable def box631 : List (Fin 29) := [2,3,10,13,20,24,27]
private noncomputable def box632 : List (Fin 29) := [2,6,12,14,17,20,27]
private noncomputable def box633 : List (Fin 29) := [1,2,12,15,21,25,27]
private noncomputable def box634 : List (Fin 29) := [2,7,9,15,19,21,25]
private noncomputable def box635 : List (Fin 29) := [3,6,7,12,16,25,28]
private noncomputable def box636 : List (Fin 29) := [2,6,8,13,16,25,28]
private noncomputable def box637 : List (Fin 29) := [2,7,10,15,17,23,25]
private noncomputable def box638 : List (Fin 29) := [4,8,12,13,15,20,25]
private noncomputable def box639 : List (Fin 29) := [1,4,10,13,20,23,27]
private noncomputable def box640 : List (Fin 29) := [3,4,10,13,17,21,28]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(9773,box620),(6409,box621),(4669,box622),(3074,box623),(609,box624),(1856,box625),(8874,box626),(1537,box627),(1479,box628),(1247,box629),(24940,box15),(12818,box630),(6496,box631),(8497,box632),(2320,box633),(3277,box634),(4872,box635),(986,box636),(6641,box637),(29,box638),(1363,box639),(1856,box640),(3277,box16)] [] 28217
private theorem checked93 : leaf93.checkCount tally 6 376740 mask91 pos91 neg0 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq91 checked93
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box606 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box591 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box579 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box560 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box546 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box530 (by decide) ok83 ok82
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box428 (by decide) ok81 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box417 (by decide) ok65 ok64
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg0 := SignCertificate.splitExcludes box246 (by decide) ok63 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg0 := SignCertificate.splitExcludes box230 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg0 := SignCertificate.splitExcludes box217 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box210 (by decide) ok37 ok36
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box50 (by decide) ok35 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box44 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box34 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box25 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box18 (by decide) ok3 ok2
private noncomputable def box641 : List (Fin 29) := [2,6,10,11,13,16,28]
private noncomputable def pos94 := box641 :: pos0
private noncomputable def neg94 := box641 :: seedNeg
private noncomputable def mask94 := fullMask 1 box641 ||| mask0
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box641 ||| a) eq0
private noncomputable def box642 : List (Fin 29) := [3,7,12,15,20,24,25]
private noncomputable def box643 : List (Fin 29) := [3,13,16,17,18,21,25]
private noncomputable def box644 : List (Fin 29) := [3,7,15,17,18,24,25]
private noncomputable def box645 : List (Fin 29) := [7,9,12,16,18,21,24]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(203,box16),(203,box641),(145,box642),(203,box15),(29,box643),(29,box644),(29,box645)] [] 203
private theorem checked95 : leaf95.checkCount tally 6 376740 mask0 pos0 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos0 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq0 checked95
private noncomputable def box646 : List (Fin 29) := [3,4,7,12,16,21,24]
private noncomputable def pos96 := box646 :: pos94
private noncomputable def neg96 := box646 :: seedNeg
private noncomputable def mask96 := fullMask 1 box646 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box646 ||| a) eq94
private noncomputable def box647 : List (Fin 29) := [2,10,11,17,19,20,28]
private noncomputable def box648 : List (Fin 29) := [2,6,11,13,17,25,28]
private noncomputable def box649 : List (Fin 29) := [2,8,9,13,18,24,28]
private noncomputable def box650 : List (Fin 29) := [1,8,13,17,18,24,27]
private noncomputable def box651 : List (Fin 29) := [7,10,11,15,18,20,25]
private noncomputable def box652 : List (Fin 29) := [1,8,12,15,18,23,28]
private noncomputable def box653 : List (Fin 29) := [2,8,11,14,18,23,27]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(203,box646),(319,box15),(29,box647),(87,box648),(29,box649),(29,box650),(29,box651),(58,box652),(58,box653)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box654 : List (Fin 29) := [1,3,8,15,18,21,25]
private noncomputable def pos98 := box654 :: pos96
private noncomputable def neg98 := box654 :: seedNeg
private noncomputable def mask98 := fullMask 1 box654 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box654 ||| a) eq96
private noncomputable def box655 : List (Fin 29) := [2,7,11,15,16,24,28]
private noncomputable def box656 : List (Fin 29) := [4,6,10,12,17,23,28]
private noncomputable def box657 : List (Fin 29) := [3,6,10,12,20,24,27]
private noncomputable def box658 : List (Fin 29) := [7,10,12,16,19,20,24]
private noncomputable def box659 : List (Fin 29) := [2,7,11,13,17,24,28]
private noncomputable def box660 : List (Fin 29) := [2,7,10,12,20,23,28]
private noncomputable def box661 : List (Fin 29) := [2,6,11,13,20,24,27]
private noncomputable def box662 : List (Fin 29) := [7,10,12,13,16,20,27]
private noncomputable def box663 : List (Fin 29) := [4,6,12,13,17,23,27]
private noncomputable def box664 : List (Fin 29) := [4,7,11,14,16,23,27]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(58,box655),(290,box656),(29,box657),(609,box15),(696,box654),(87,box658),(232,box659),(29,box660),(203,box661),(87,box662),(87,box663),(116,box664)] [] 609
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box665 : List (Fin 29) := [1,3,7,8,13,24,28]
private noncomputable def pos100 := box665 :: pos98
private noncomputable def neg100 := box665 :: seedNeg
private noncomputable def mask100 := fullMask 1 box665 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box665 ||| a) eq98
private noncomputable def box666 : List (Fin 29) := [2,9,12,16,18,21,27]
private noncomputable def box667 : List (Fin 29) := [6,10,14,16,19,21,23]
private noncomputable def box668 : List (Fin 29) := [5,11,14,17,19,21,23]
private noncomputable def box669 : List (Fin 29) := [6,11,12,15,17,20,25]
private noncomputable def box670 : List (Fin 29) := [4,10,13,16,18,20,25]
private noncomputable def box671 : List (Fin 29) := [4,6,11,15,18,21,27]
private noncomputable def box672 : List (Fin 29) := [5,6,12,16,18,23,25]
private noncomputable def box673 : List (Fin 29) := [2,9,11,16,21,23,25]
private noncomputable def box674 : List (Fin 29) := [2,10,12,15,21,23,25]
private noncomputable def box675 : List (Fin 29) := [4,6,13,16,18,23,25]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(203,box16),(406,box665),(174,box666),(29,box667),(29,box668),(348,box15),(174,box669),(29,box670),(87,box671),(29,box672),(58,box673),(29,box674),(87,box675)] [] 406
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box676 : List (Fin 29) := [1,4,7,12,18,23,25]
private noncomputable def pos102 := box676 :: pos100
private noncomputable def neg102 := box676 :: seedNeg
private noncomputable def mask102 := fullMask 1 box676 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box676 ||| a) eq100
private noncomputable def box677 : List (Fin 29) := [5,10,15,16,17,21,24]
private noncomputable def box678 : List (Fin 29) := [3,8,10,14,17,21,28]
private noncomputable def box679 : List (Fin 29) := [2,9,11,16,17,21,28]
private noncomputable def box680 : List (Fin 29) := [3,7,10,16,17,21,28]
private noncomputable def box681 : List (Fin 29) := [3,9,11,15,17,21,27]
private noncomputable def box682 : List (Fin 29) := [3,10,13,15,16,20,28]
private noncomputable def box683 : List (Fin 29) := [3,6,11,14,16,23,28]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(29,box677),(203,box15),(348,box676),(29,box678),(58,box679),(29,box680),(58,box681),(58,box682),(29,box683)] [] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box684 : List (Fin 29) := [0,5,10,16,19,24,25]
private noncomputable def pos104 := box684 :: pos102
private noncomputable def neg104 := box684 :: seedNeg
private noncomputable def mask104 := fullMask 1 box684 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box684 ||| a) eq102
private noncomputable def box685 : List (Fin 29) := [1,4,8,12,16,21,27]
private noncomputable def pos105 := box685 :: pos102
private noncomputable def neg105 := box685 :: neg104
private noncomputable def mask105 := fullMask 1 box685 ||| mask102
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box685 ||| a) eq102
private noncomputable def box686 : List (Fin 29) := [5,9,12,15,17,23,24]
private noncomputable def box687 : List (Fin 29) := [2,5,12,14,18,23,28]
private noncomputable def box688 : List (Fin 29) := [2,5,11,15,18,23,28]
private noncomputable def box689 : List (Fin 29) := [3,11,14,15,18,20,26]
private noncomputable def box690 : List (Fin 29) := [7,11,12,15,18,20,24]
private noncomputable def box691 : List (Fin 29) := [3,7,11,15,20,24,25]
private noncomputable def box692 : List (Fin 29) := [3,7,11,15,18,20,28]
private noncomputable def box693 : List (Fin 29) := [2,7,11,17,18,24,26]
private noncomputable def box694 : List (Fin 29) := [3,7,12,17,18,24,25]
private noncomputable def box695 : List (Fin 29) := [3,7,10,17,20,23,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(87,box684),(29,box686),(29,box687),(58,box688),(696,box685),(58,box689),(319,box15),(29,box690),(203,box691),(29,box692),(29,box693),(29,box694),(87,box695)] [] 406
private theorem checked106 : leaf106.checkCount tally 6 376740 mask102 pos102 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos102 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq102 checked106
private noncomputable def box696 : List (Fin 29) := [1,3,4,12,17,23,28]
private noncomputable def pos107 := box696 :: pos105
private noncomputable def neg107 := box696 :: neg104
private noncomputable def mask107 : Nat := unionDigits% 29 1 1 seedMask [0,7,14,15,19,21,23] [2,6,10,11,13,16,28] [3,4,7,12,16,21,24] [1,3,8,15,18,21,25] [1,3,7,8,13,24,28] [1,4,7,12,18,23,25] [1,4,8,12,16,21,27] [1,3,4,12,17,23,28]
private theorem cached107 : fullMask 1 box696 ||| mask105 = mask107 := by decide +kernel
private theorem eq107 : fullUnion 1 pos107 = mask107 := (congrArg (fun a => fullMask 1 box696 ||| a) eq105).trans cached107
private noncomputable def box697 : List (Fin 29) := [7,10,11,13,15,21,27]
private noncomputable def box698 : List (Fin 29) := [2,8,11,14,17,24,27]
private noncomputable def box699 : List (Fin 29) := [7,8,12,15,18,21,24]
private noncomputable def box700 : List (Fin 29) := [2,8,12,16,18,21,27]
private noncomputable def box701 : List (Fin 29) := [5,7,11,15,16,21,27]
private noncomputable def box702 : List (Fin 29) := [6,8,10,15,18,21,25]
private noncomputable def box703 : List (Fin 29) := [6,8,12,15,18,20,25]
private noncomputable def box704 : List (Fin 29) := [6,8,10,13,18,20,27]
private noncomputable def box705 : List (Fin 29) := [6,8,9,13,18,21,27]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(406,box696),(29,box16),(290,box684),(377,box15),(145,box697),(58,box698),(58,box699),(58,box700),(58,box701),(58,box702),(58,box703),(58,box704),(29,box705)] [] 406
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box706 : List (Fin 29) := [3,7,11,14,15,19,21]
private noncomputable def pos109 := box706 :: pos107
private noncomputable def neg109 := box706 :: neg104
private noncomputable def mask109 := fullMask 1 box706 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box706 ||| a) eq107
private noncomputable def box707 : List (Fin 29) := [2,6,12,13,18,23,28]
private noncomputable def box708 : List (Fin 29) := [2,6,10,13,18,24,28]
private noncomputable def box709 : List (Fin 29) := [2,8,13,14,16,25,27]
private noncomputable def box710 : List (Fin 29) := [1,7,12,16,18,23,28]
private noncomputable def box711 : List (Fin 29) := [1,9,11,13,18,25,28]
private noncomputable def box712 : List (Fin 29) := [2,7,12,15,17,23,27]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(174,box16),(232,box706),(145,box684),(87,box707),(58,box708),(174,box15),(29,box709),(29,box710),(29,box711),(29,box712)] [(145,box17)] 203
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box713 : List (Fin 29) := [3,6,7,11,13,18,28]
private noncomputable def pos111 := box713 :: pos109
private noncomputable def neg111 := box713 :: neg104
private noncomputable def mask111 := fullMask 1 box713 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box713 ||| a) eq109
private noncomputable def box714 : List (Fin 29) := [2,8,13,15,17,24,26]
private noncomputable def box715 : List (Fin 29) := [2,11,14,15,17,21,27]
private noncomputable def box716 : List (Fin 29) := [4,9,12,14,20,22,24]
private noncomputable def box717 : List (Fin 29) := [2,4,12,16,21,23,27]
private noncomputable def box718 : List (Fin 29) := [2,10,12,14,21,23,25]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(116,box16),(145,box684),(203,box713),(29,box714),(58,box715),(29,box716),(145,box15),(58,box717),(58,box718)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box719 : List (Fin 29) := [6,7,10,11,13,18,21]
private noncomputable def pos113 := box719 :: pos111
private noncomputable def neg113 := box719 :: neg104
private noncomputable def mask113 := fullMask 1 box719 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box719 ||| a) eq111
private noncomputable def box720 : List (Fin 29) := [2,3,12,16,24,25,27]
private noncomputable def box721 : List (Fin 29) := [2,3,11,16,20,25,28]
private noncomputable def box722 : List (Fin 29) := [1,3,14,16,21,25,28]
private noncomputable def box723 : List (Fin 29) := [2,3,13,16,19,25,28]
private noncomputable def box724 : List (Fin 29) := [2,3,10,15,22,25,28]
private noncomputable def box725 : List (Fin 29) := [2,9,12,14,15,24,28]
private noncomputable def box726 : List (Fin 29) := [2,6,9,15,17,24,28]
private noncomputable def box727 : List (Fin 29) := [3,5,12,14,16,24,28]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(1189,box719),(1218,box16),(203,box684),(406,box720),(29,box721),(203,box722),(174,box723),(203,box724),(812,box15),(348,box725),(58,box726),(203,box727)] [] 1218
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box728 : List (Fin 29) := [2,6,10,12,17,20,24]
private noncomputable def pos115 := box728 :: pos113
private noncomputable def neg115 := box728 :: neg104
private noncomputable def mask115 := fullMask 1 box728 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box728 ||| a) eq113
private noncomputable def box729 : List (Fin 29) := [3,4,13,15,16,26,28]
private noncomputable def box730 : List (Fin 29) := [1,8,11,15,16,26,28]
private noncomputable def box731 : List (Fin 29) := [1,4,9,15,22,25,28]
private noncomputable def box732 : List (Fin 29) := [4,7,8,15,16,23,28]
private noncomputable def box733 : List (Fin 29) := [3,7,10,13,16,25,27]
private noncomputable def box734 : List (Fin 29) := [1,3,11,16,22,25,28]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(319,box728),(29,box729),(87,box16),(203,box15),(58,box730),(29,box731),(58,box732),(29,box733),(29,box734)] [] 203
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box735 : List (Fin 29) := [1,3,7,10,17,23,28]
private noncomputable def pos117 := box735 :: pos115
private noncomputable def neg117 := box735 :: neg104
private noncomputable def mask117 := fullMask 1 box735 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box735 ||| a) eq115
private noncomputable def box736 : List (Fin 29) := [2,6,9,13,20,24,27]
private noncomputable def box737 : List (Fin 29) := [2,8,12,13,16,25,27]
private noncomputable def box738 : List (Fin 29) := [3,4,13,15,18,24,27]
private noncomputable def box739 : List (Fin 29) := [4,11,13,16,18,20,24]
private noncomputable def box740 : List (Fin 29) := [4,10,12,15,18,21,24]
private noncomputable def box741 : List (Fin 29) := [2,6,11,16,20,21,27]
private noncomputable def box742 : List (Fin 29) := [4,10,13,14,18,20,25]
private noncomputable def box743 : List (Fin 29) := [6,8,12,15,16,21,25]
private noncomputable def box744 : List (Fin 29) := [4,8,14,15,18,20,25]
private noncomputable def box745 : List (Fin 29) := [2,6,11,15,17,24,27]
private noncomputable def box746 : List (Fin 29) := [6,8,12,13,15,21,27]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(203,box736),(203,box16),(812,box735),(609,box15),(174,box737),(58,box738),(29,box739),(261,box740),(174,box741),(145,box742),(232,box743),(58,box744),(58,box745),(203,box684),(145,box746)] [] 812
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box747 : List (Fin 29) := [1,2,4,11,20,24,28]
private noncomputable def pos119 := box747 :: pos117
private noncomputable def neg119 := box747 :: neg104
private noncomputable def mask119 := fullMask 1 box747 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box747 ||| a) eq117
private noncomputable def box748 : List (Fin 29) := [4,7,12,15,18,21,25]
private noncomputable def box749 : List (Fin 29) := [7,8,13,15,17,18,27]
private noncomputable def box750 : List (Fin 29) := [6,8,10,15,16,23,25]
private noncomputable def box751 : List (Fin 29) := [3,7,10,13,17,23,27]
private noncomputable def box752 : List (Fin 29) := [3,6,12,16,17,21,27]
private noncomputable def box753 : List (Fin 29) := [3,8,12,14,18,23,25]
private noncomputable def box754 : List (Fin 29) := [5,8,12,13,18,21,25]
private noncomputable def box755 : List (Fin 29) := [7,8,13,16,18,21,23]
private noncomputable def box756 : List (Fin 29) := [7,10,12,15,16,18,27]
private noncomputable def box757 : List (Fin 29) := [3,9,14,16,17,21,25]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(203,box747),(203,box15),(29,box748),(29,box749),(58,box750),(87,box751),(58,box752),(29,box753),(58,box754),(29,box755),(29,box756),(29,box757)] [] 203
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box758 : List (Fin 29) := [2,6,10,14,16,21,23]
private noncomputable def pos121 := box758 :: pos119
private noncomputable def neg121 := box758 :: neg104
private noncomputable def mask121 := fullMask 1 box758 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box758 ||| a) eq119
private noncomputable def box759 : List (Fin 29) := [2,5,12,13,18,23,28]
private noncomputable def box760 : List (Fin 29) := [3,4,10,13,20,25,27]
private noncomputable def box761 : List (Fin 29) := [4,7,9,12,18,21,28]
private noncomputable def box762 : List (Fin 29) := [3,7,9,12,18,24,27]
private noncomputable def box763 : List (Fin 29) := [3,7,10,12,17,24,27]
private noncomputable def box764 : List (Fin 29) := [4,8,12,15,18,20,25]
private noncomputable def box765 : List (Fin 29) := [1,7,12,13,17,25,28]
private noncomputable def box766 : List (Fin 29) := [3,7,11,13,19,20,28]
private noncomputable def box767 : List (Fin 29) := [3,8,11,13,15,24,27]
private noncomputable def box768 : List (Fin 29) := [1,4,11,15,19,25,28]
private noncomputable def box769 : List (Fin 29) := [4,6,8,14,15,25,28]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(290,box759),(29,box760),(2465,box15),(290,box684),(2117,box16),(116,box761),(3683,box758),(464,box762),(406,box763),(261,box764),(1508,box765),(609,box766),(609,box767),(464,box768),(58,box769)] [(754,box17)] 3045
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box770 : List (Fin 29) := [3,6,10,11,16,20,25]
private noncomputable def pos123 := box770 :: pos121
private noncomputable def neg123 := box770 :: neg104
private noncomputable def mask123 : Nat := unionDigits% 29 1 1 mask107 [3,7,11,14,15,19,21] [3,6,7,11,13,18,28] [6,7,10,11,13,18,21] [2,6,10,12,17,20,24] [1,3,7,10,17,23,28] [1,2,4,11,20,24,28] [2,6,10,14,16,21,23] [3,6,10,11,16,20,25]
private theorem cached123 : fullMask 1 box770 ||| mask121 = mask123 := by decide +kernel
private theorem eq123 : fullUnion 1 pos123 = mask123 := (congrArg (fun a => fullMask 1 box770 ||| a) eq121).trans cached123
private noncomputable def box771 : List (Fin 29) := [1,5,12,15,18,24,28]
private noncomputable def box772 : List (Fin 29) := [2,9,11,14,15,23,28]
private noncomputable def box773 : List (Fin 29) := [1,7,13,15,19,21,28]
private noncomputable def box774 : List (Fin 29) := [2,7,11,15,17,21,28]
private noncomputable def box775 : List (Fin 29) := [2,4,9,15,19,24,28]
private noncomputable def box776 : List (Fin 29) := [2,7,8,13,18,24,28]
private noncomputable def box777 : List (Fin 29) := [4,7,13,15,18,23,24]
private noncomputable def box778 : List (Fin 29) := [2,8,12,14,18,21,27]
private noncomputable def box779 : List (Fin 29) := [1,8,12,15,17,24,27]
private noncomputable def box780 : List (Fin 29) := [2,7,11,13,18,23,27]
private noncomputable def box781 : List (Fin 29) := [2,4,11,13,21,23,28]
private noncomputable def box782 : List (Fin 29) := [1,7,11,14,17,24,28]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(551,box771),(1392,box16),(2233,box770),(1682,box15),(116,box772),(232,box773),(232,box774),(435,box775),(319,box776),(319,box777),(174,box778),(348,box779),(870,box780),(87,box781),(261,box782)] [] 2233
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box783 : List (Fin 29) := [3,10,11,14,15,18,21]
private noncomputable def pos125 := box783 :: pos123
private noncomputable def neg125 := box783 :: neg104
private noncomputable def mask125 := fullMask 1 box783 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box783 ||| a) eq123
private noncomputable def box784 : List (Fin 29) := [2,5,7,13,22,24,28]
private noncomputable def box785 : List (Fin 29) := [2,6,7,13,19,25,28]
private noncomputable def box786 : List (Fin 29) := [2,7,11,13,16,23,28]
private noncomputable def box787 : List (Fin 29) := [4,7,9,12,16,24,27]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(203,box783),(174,box15),(203,box16),(58,box784),(87,box785),(58,box786),(116,box684),(29,box787)] [(87,box17)] 203
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box788 : List (Fin 29) := [2,4,7,11,17,23,27]
private noncomputable def pos127 := box788 :: pos125
private noncomputable def neg127 := box788 :: neg104
private noncomputable def mask127 := fullMask 1 box788 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box788 ||| a) eq125
private noncomputable def box789 : List (Fin 29) := [3,6,8,12,18,24,28]
private noncomputable def box790 : List (Fin 29) := [3,10,12,13,15,21,28]
private noncomputable def box791 : List (Fin 29) := [6,8,12,13,18,20,25]
private noncomputable def box792 : List (Fin 29) := [3,8,12,16,20,21,24]
private noncomputable def box793 : List (Fin 29) := [1,7,13,15,18,21,28]
private noncomputable def box794 : List (Fin 29) := [1,8,12,15,18,21,28]
private noncomputable def box795 : List (Fin 29) := [3,11,13,15,18,20,25]
private noncomputable def box796 : List (Fin 29) := [3,10,13,15,17,21,25]
private noncomputable def box797 : List (Fin 29) := [3,5,10,13,16,24,28]
private noncomputable def box798 : List (Fin 29) := [6,8,13,15,16,20,25]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(203,box684),(406,box15),(58,box789),(406,box788),(58,box790),(29,box791),(87,box792),(87,box793),(116,box794),(58,box795),(58,box796),(87,box797),(29,box798)] [] 406
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box799 : List (Fin 29) := [3,4,11,15,17,21,23]
private noncomputable def pos129 := box799 :: pos127
private noncomputable def neg129 := box799 :: neg104
private noncomputable def mask129 := fullMask 1 box799 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box799 ||| a) eq127
private noncomputable def box800 : List (Fin 29) := [1,5,8,16,18,25,28]
private noncomputable def box801 : List (Fin 29) := [2,7,11,13,18,22,27]
private noncomputable def box802 : List (Fin 29) := [2,7,9,13,17,25,27]
private noncomputable def box803 : List (Fin 29) := [2,7,8,12,20,23,28]
private noncomputable def box804 : List (Fin 29) := [7,8,10,12,16,20,27]
private noncomputable def box805 : List (Fin 29) := [1,7,10,13,16,26,28]
private noncomputable def box806 : List (Fin 29) := [1,6,10,13,18,24,28]
private noncomputable def box807 : List (Fin 29) := [2,7,13,15,18,20,27]
private noncomputable def box808 : List (Fin 29) := [1,8,12,14,16,25,27]
private noncomputable def box809 : List (Fin 29) := [2,6,8,12,20,25,27]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(29,box800),(58,box684),(203,box799),(174,box15),(29,box801),(29,box802),(58,box803),(29,box804),(29,box805),(87,box806),(29,box807),(29,box808),(58,box809)] [] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box810 : List (Fin 29) := [1,3,8,16,20,23,25]
private noncomputable def pos131 := box810 :: pos129
private noncomputable def neg131 := box810 :: neg104
private noncomputable def mask131 := fullMask 1 box810 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box810 ||| a) eq129
private noncomputable def box811 : List (Fin 29) := [4,6,11,12,15,24,27]
private noncomputable def box812 : List (Fin 29) := [4,6,11,12,18,21,27]
private noncomputable def box813 : List (Fin 29) := [2,4,10,14,17,25,28]
private noncomputable def box814 : List (Fin 29) := [2,7,12,15,18,20,27]
private noncomputable def box815 : List (Fin 29) := [2,7,10,12,17,23,28]
private noncomputable def box816 : List (Fin 29) := [2,7,10,14,16,24,27]
private noncomputable def box817 : List (Fin 29) := [1,7,10,13,17,24,28]
private noncomputable def box818 : List (Fin 29) := [6,7,11,13,17,18,28]
private noncomputable def box819 : List (Fin 29) := [4,8,13,15,17,21,24]
private noncomputable def box820 : List (Fin 29) := [3,7,10,13,15,24,27]
private noncomputable def box821 : List (Fin 29) := [2,6,11,13,18,21,28]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(203,box15),(29,box811),(87,box812),(174,box810),(29,box813),(29,box814),(58,box815),(29,box816),(29,box817),(29,box818),(58,box819),(29,box820),(58,box821)] [] 203
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box822 : List (Fin 29) := [1,3,11,13,17,23,28]
private noncomputable def pos133 := box822 :: pos131
private noncomputable def neg133 := box822 :: neg104
private noncomputable def mask133 := fullMask 1 box822 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box822 ||| a) eq131
private noncomputable def box823 : List (Fin 29) := [2,7,11,15,16,20,28]
private noncomputable def box824 : List (Fin 29) := [6,7,12,14,16,20,25]
private noncomputable def box825 : List (Fin 29) := [2,7,10,13,15,23,28]
private noncomputable def box826 : List (Fin 29) := [2,8,10,12,15,23,28]
private noncomputable def box827 : List (Fin 29) := [4,6,9,15,16,21,27]
private noncomputable def box828 : List (Fin 29) := [4,7,9,15,18,21,25]
private noncomputable def box829 : List (Fin 29) := [2,7,10,14,18,21,27]
private noncomputable def box830 : List (Fin 29) := [2,7,9,15,18,21,27]
private noncomputable def box831 : List (Fin 29) := [2,8,11,15,20,21,25]
private noncomputable def box832 : List (Fin 29) := [3,6,8,12,18,24,27]
private noncomputable def box833 : List (Fin 29) := [4,6,11,12,15,21,28]
private noncomputable def box834 : List (Fin 29) := [4,6,11,12,21,22,25]
private noncomputable def box835 : List (Fin 29) := [2,7,12,15,20,23,24]
private noncomputable def box836 : List (Fin 29) := [4,8,12,13,15,23,25]
private noncomputable def box837 : List (Fin 29) := [2,8,12,13,20,22,25]
private noncomputable def box838 : List (Fin 29) := [2,6,10,12,20,24,26]
private noncomputable def box839 : List (Fin 29) := [6,8,11,13,16,20,25]
private noncomputable def box840 : List (Fin 29) := [4,6,11,13,18,22,25]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(812,box822),(145,box823),(87,box824),(464,box16),(667,box15),(551,box684),(87,box825),(29,box826),(290,box827),(203,box828),(464,box829),(58,box830),(29,box831),(406,box832),(145,box833),(29,box834),(174,box835),(58,box836),(87,box837),(87,box838),(145,box839),(29,box840)] [] 1218
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box841 : List (Fin 29) := [1,9,10,12,16,23,28]
private noncomputable def box842 : List (Fin 29) := [2,4,12,15,19,21,27]
private noncomputable def box843 : List (Fin 29) := [3,8,11,16,18,20,24]
private noncomputable def box844 : List (Fin 29) := [4,8,11,12,16,21,25]
private noncomputable def box845 : List (Fin 29) := [3,8,10,12,16,21,27]
private noncomputable def box846 : List (Fin 29) := [1,4,7,14,21,24,28]
private noncomputable def box847 : List (Fin 29) := [1,6,7,14,21,24,27]
private noncomputable def box848 : List (Fin 29) := [3,6,10,13,18,23,25]
private noncomputable def box849 : List (Fin 29) := [2,7,8,12,15,24,28]
private noncomputable def box850 : List (Fin 29) := [1,7,12,15,18,23,25]
private noncomputable def box851 : List (Fin 29) := [2,4,9,13,18,25,27]
private noncomputable def box852 : List (Fin 29) := [2,6,11,13,15,24,27]
private noncomputable def box853 : List (Fin 29) := [1,8,11,14,17,20,28]
private noncomputable def box854 : List (Fin 29) := [2,7,9,13,17,21,28]
private noncomputable def box855 : List (Fin 29) := [2,7,10,14,16,20,28]
private noncomputable def box856 : List (Fin 29) := [2,5,10,14,17,21,28]
private noncomputable def box857 : List (Fin 29) := [3,6,11,12,17,20,28]
private noncomputable def box858 : List (Fin 29) := [1,3,12,17,19,24,27]
private noncomputable def box859 : List (Fin 29) := [1,6,10,11,18,24,28]
private noncomputable def box860 : List (Fin 29) := [4,7,10,12,17,19,27]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(29,box841),(261,box842),(464,box843),(580,box844),(348,box845),(1073,box16),(696,box846),(2378,box15),(116,box847),(1479,box848),(174,box849),(725,box850),(58,box851),(928,box852),(203,box853),(377,box854),(580,box855),(464,box856),(203,box857),(348,box858),(116,box859),(174,box860)] [] 2842
private theorem checked135 : leaf135.checkCount tally 6 376740 mask133 pos133 neg104 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq133 checked135
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg104 := SignCertificate.splitExcludes box822 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg104 := SignCertificate.splitExcludes box810 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg104 := SignCertificate.splitExcludes box799 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg104 := SignCertificate.splitExcludes box788 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg104 := SignCertificate.splitExcludes box783 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg104 := SignCertificate.splitExcludes box770 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg104 := SignCertificate.splitExcludes box758 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg104 := SignCertificate.splitExcludes box747 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg104 := SignCertificate.splitExcludes box735 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg104 := SignCertificate.splitExcludes box728 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg104 := SignCertificate.splitExcludes box719 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg104 := SignCertificate.splitExcludes box713 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg104 := SignCertificate.splitExcludes box706 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg104 := SignCertificate.splitExcludes box696 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.splitExcludes box685 (by decide) ok107 ok106
private noncomputable def box861 : List (Fin 29) := [3,6,7,11,16,21,25]
private noncomputable def pos136 := box861 :: pos104
private noncomputable def neg136 := box861 :: seedNeg
private noncomputable def mask136 : Nat := unionDigits% 29 1 1 seedMask [0,7,14,15,19,21,23] [2,6,10,11,13,16,28] [3,4,7,12,16,21,24] [1,3,8,15,18,21,25] [1,3,7,8,13,24,28] [1,4,7,12,18,23,25] [0,5,10,16,19,24,25] [3,6,7,11,16,21,25]
private theorem cached136 : fullMask 1 box861 ||| mask104 = mask136 := by decide +kernel
private theorem eq136 : fullUnion 1 pos136 = mask136 := (congrArg (fun a => fullMask 1 box861 ||| a) eq104).trans cached136
private noncomputable def box862 : List (Fin 29) := [3,10,13,15,19,23,24]
private noncomputable def box863 : List (Fin 29) := [2,8,12,13,18,23,27]
private noncomputable def box864 : List (Fin 29) := [2,8,11,13,17,22,28]
private noncomputable def box865 : List (Fin 29) := [2,8,10,13,18,22,28]
private noncomputable def box866 : List (Fin 29) := [1,9,12,13,18,24,28]
private noncomputable def box867 : List (Fin 29) := [2,4,12,15,18,24,28]
private noncomputable def box868 : List (Fin 29) := [2,9,13,17,18,20,27]
private noncomputable def box869 : List (Fin 29) := [8,11,13,15,18,20,23]
private noncomputable def box870 : List (Fin 29) := [7,9,13,15,17,20,24]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(696,box16),(1015,box861),(29,box862),(1015,box15),(145,box863),(58,box864),(58,box865),(319,box866),(290,box725),(290,box867),(174,box868),(29,box869),(87,box870)] [] 1015
private theorem checked137 : leaf137.checkCount tally 6 376740 mask104 pos104 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos104 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq104 checked137
private noncomputable def box871 : List (Fin 29) := [3,7,12,13,15,18,24]
private noncomputable def pos138 := box871 :: pos136
private noncomputable def neg138 := box871 :: seedNeg
private noncomputable def mask138 := fullMask 1 box871 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box871 ||| a) eq136
private noncomputable def box872 : List (Fin 29) := [2,4,11,16,17,25,28]
private noncomputable def box873 : List (Fin 29) := [2,8,11,16,21,23,25]
private noncomputable def box874 : List (Fin 29) := [2,4,10,16,20,25,27]
private noncomputable def box875 : List (Fin 29) := [2,5,10,11,21,25,28]
private noncomputable def box876 : List (Fin 29) := [2,6,11,16,18,21,28]
private noncomputable def box877 : List (Fin 29) := [2,10,11,16,17,20,28]
private noncomputable def box878 : List (Fin 29) := [1,9,11,16,20,21,28]
private noncomputable def box879 : List (Fin 29) := [2,8,11,14,16,25,27]
private noncomputable def box880 : List (Fin 29) := [4,6,10,15,16,21,28]
private noncomputable def box881 : List (Fin 29) := [5,8,11,15,17,21,25]
private noncomputable def box882 : List (Fin 29) := [2,6,10,14,16,25,28]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(1363,box15),(116,box872),(1218,box871),(87,box873),(29,box874),(986,box16),(696,box875),(58,box876),(29,box877),(87,box878),(58,box879),(87,box880),(87,box881),(145,box882)] [] 1218
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box883 : List (Fin 29) := [6,7,10,11,13,16,23]
private noncomputable def pos140 := box883 :: pos138
private noncomputable def neg140 := box883 :: seedNeg
private noncomputable def mask140 := fullMask 1 box883 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box883 ||| a) eq138
private noncomputable def box884 : List (Fin 29) := [2,3,11,14,21,25,28]
private noncomputable def box885 : List (Fin 29) := [2,3,13,18,20,23,28]
private noncomputable def box886 : List (Fin 29) := [2,3,12,17,18,27,28]
private noncomputable def box887 : List (Fin 29) := [2,5,14,16,18,21,28]
private noncomputable def box888 : List (Fin 29) := [3,12,15,17,18,21,24]
private noncomputable def box889 : List (Fin 29) := [3,8,14,17,18,21,25]
private noncomputable def box890 : List (Fin 29) := [2,9,13,18,20,21,25]
private noncomputable def box891 : List (Fin 29) := [3,9,11,17,19,21,25]
private noncomputable def box892 : List (Fin 29) := [1,4,14,17,18,25,28]
private noncomputable def box893 : List (Fin 29) := [1,7,11,16,18,25,27]
private noncomputable def box894 : List (Fin 29) := [2,10,12,16,18,24,25]
private noncomputable def box895 : List (Fin 29) := [1,8,13,17,18,21,28]
private noncomputable def box896 : List (Fin 29) := [2,6,14,17,18,20,28]
private noncomputable def box897 : List (Fin 29) := [2,7,12,15,19,21,27]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(1740,box883),(1682,box16),(1740,box15),(1305,box884),(29,box885),(145,box886),(87,box887),(174,box888),(116,box889),(29,box890),(58,box891),(145,box892),(58,box893),(116,box894),(29,box895),(87,box896),(29,box897)] [] 1827
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box898 : List (Fin 29) := [1,3,7,11,18,21,28]
private noncomputable def pos142 := box898 :: pos140
private noncomputable def neg142 := box898 :: seedNeg
private noncomputable def mask142 := fullMask 1 box898 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box898 ||| a) eq140
private noncomputable def box899 : List (Fin 29) := [5,11,13,15,17,20,24]
private noncomputable def box900 : List (Fin 29) := [5,10,14,15,17,20,24]
private noncomputable def box901 : List (Fin 29) := [5,10,12,13,16,23,25]
private noncomputable def box902 : List (Fin 29) := [4,6,10,13,16,24,27]
private noncomputable def box903 : List (Fin 29) := [2,11,12,13,17,22,27]
private noncomputable def box904 : List (Fin 29) := [2,8,13,15,17,21,27]
private noncomputable def box905 : List (Fin 29) := [2,7,12,13,17,24,27]
private noncomputable def box906 : List (Fin 29) := [2,6,9,15,17,23,28]
private noncomputable def box907 : List (Fin 29) := [2,5,11,16,17,25,27]
private noncomputable def box908 : List (Fin 29) := [3,9,12,15,17,23,25]
private noncomputable def box909 : List (Fin 29) := [3,8,13,15,17,23,25]
private noncomputable def box910 : List (Fin 29) := [2,10,12,15,18,24,25]
private noncomputable def box911 : List (Fin 29) := [2,8,12,15,20,23,25]
private noncomputable def box912 : List (Fin 29) := [5,9,11,16,17,20,25]
private noncomputable def box913 : List (Fin 29) := [2,8,12,17,19,22,25]
private noncomputable def box914 : List (Fin 29) := [2,8,12,16,19,23,25]
private noncomputable def box915 : List (Fin 29) := [5,10,13,16,17,19,25]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(1334,box898),(58,box899),(261,box900),(406,box16),(1189,box15),(116,box901),(928,box902),(29,box903),(87,box904),(87,box905),(87,box906),(116,box907),(87,box908),(87,box909),(87,box910),(638,box911),(58,box912),(29,box913),(174,box914),(29,box915)] [] 1421
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box916 : List (Fin 29) := [1,4,6,11,15,24,28]
private noncomputable def pos144 := box916 :: pos142
private noncomputable def neg144 := box916 :: seedNeg
private noncomputable def mask144 := fullMask 1 box916 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box916 ||| a) eq142
private noncomputable def box917 : List (Fin 29) := [3,7,10,13,18,22,27]
private noncomputable def box918 : List (Fin 29) := [3,8,10,16,18,23,25]
private noncomputable def box919 : List (Fin 29) := [3,8,12,17,18,21,25]
private noncomputable def box920 : List (Fin 29) := [2,9,13,16,20,21,25]
private noncomputable def box921 : List (Fin 29) := [2,8,12,15,17,21,27]
private noncomputable def box922 : List (Fin 29) := [2,7,13,16,20,22,25]
private noncomputable def box923 : List (Fin 29) := [3,6,12,16,18,20,27]
private noncomputable def box924 : List (Fin 29) := [7,10,13,16,17,20,23]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(203,box916),(203,box15),(29,box917),(29,box918),(116,box919),(29,box920),(58,box921),(29,box922),(29,box923),(87,box551),(29,box924)] [] 203
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box925 : List (Fin 29) := [3,8,11,12,15,17,25]
private noncomputable def pos146 := box925 :: pos144
private noncomputable def neg146 := box925 :: seedNeg
private noncomputable def mask146 := fullMask 1 box925 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box925 ||| a) eq144
private noncomputable def box926 : List (Fin 29) := [2,7,10,13,16,24,28]
private noncomputable def box927 : List (Fin 29) := [2,6,7,13,21,24,28]
private noncomputable def box928 : List (Fin 29) := [2,6,7,16,21,24,27]
private noncomputable def box929 : List (Fin 29) := [4,7,14,16,18,21,24]
private noncomputable def box930 : List (Fin 29) := [2,4,13,16,18,22,28]
private noncomputable def box931 : List (Fin 29) := [1,4,12,16,20,23,28]
private noncomputable def box932 : List (Fin 29) := [1,6,14,16,19,21,28]
private noncomputable def box933 : List (Fin 29) := [2,6,12,16,18,21,27]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(406,box925),(290,box16),(58,box926),(261,box927),(29,box928),(464,box15),(58,box929),(29,box930),(29,box931),(29,box932),(29,box933)] [] 406
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box934 : List (Fin 29) := [3,4,8,13,18,21,25]
private noncomputable def pos148 := box934 :: pos146
private noncomputable def neg148 := box934 :: seedNeg
private noncomputable def mask148 := fullMask 1 box934 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box934 ||| a) eq146
private noncomputable def box935 : List (Fin 29) := [1,9,12,16,17,21,28]
private noncomputable def box936 : List (Fin 29) := [2,6,10,12,17,24,28]
private noncomputable def box937 : List (Fin 29) := [2,7,12,15,17,20,28]
private noncomputable def box938 : List (Fin 29) := [2,7,11,15,16,23,27]
private noncomputable def box939 : List (Fin 29) := [1,10,11,16,17,23,27]
private noncomputable def box940 : List (Fin 29) := [1,6,11,14,18,24,28]
private noncomputable def box941 : List (Fin 29) := [1,7,12,14,17,23,28]
private noncomputable def box942 : List (Fin 29) := [3,7,11,15,16,20,28]
private noncomputable def box943 : List (Fin 29) := [1,6,11,13,19,24,28]
private noncomputable def box944 : List (Fin 29) := [2,7,11,16,19,24,25]
private noncomputable def box945 : List (Fin 29) := [7,10,12,15,16,20,24]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(29,box16),(580,box934),(957,box15),(29,box935),(348,box936),(58,box937),(174,box938),(58,box939),(29,box940),(87,box941),(29,box942),(29,box943),(29,box944),(87,box945)] [] 609
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box946 : List (Fin 29) := [3,4,8,11,13,20,28]
private noncomputable def pos150 := box946 :: pos148
private noncomputable def neg150 := box946 :: seedNeg
private noncomputable def mask150 := fullMask 1 box946 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box946 ||| a) eq148
private noncomputable def box947 : List (Fin 29) := [2,9,14,16,18,21,25]
private noncomputable def box948 : List (Fin 29) := [4,7,12,16,17,23,24]
private noncomputable def box949 : List (Fin 29) := [1,7,13,17,21,23,25]
private noncomputable def box950 : List (Fin 29) := [2,6,9,15,17,24,27]
private noncomputable def box951 : List (Fin 29) := [2,7,10,12,17,25,27]
private noncomputable def box952 : List (Fin 29) := [1,7,11,15,18,23,27]
private noncomputable def box953 : List (Fin 29) := [1,7,10,15,17,23,28]
private noncomputable def box954 : List (Fin 29) := [1,6,12,16,18,23,27]
private noncomputable def box955 : List (Fin 29) := [3,7,11,16,17,24,25]
private noncomputable def box956 : List (Fin 29) := [2,7,12,17,20,23,24]
private noncomputable def box957 : List (Fin 29) := [6,7,12,16,17,21,24]
private noncomputable def box958 : List (Fin 29) := [1,6,14,17,21,24,25]
private noncomputable def box959 : List (Fin 29) := [2,7,10,16,21,23,25]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(580,box946),(145,box947),(609,box15),(29,box948),(29,box949),(116,box950),(29,box951),(116,box952),(29,box953),(87,box954),(261,box344),(29,box955),(29,box956),(58,box957),(87,box958),(290,box959)] [] 609
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box960 : List (Fin 29) := [1,2,10,12,20,23,27]
private noncomputable def pos152 := box960 :: pos150
private noncomputable def neg152 := box960 :: seedNeg
private noncomputable def mask152 : Nat := unionDigits% 29 1 1 mask136 [3,7,12,13,15,18,24] [6,7,10,11,13,16,23] [1,3,7,11,18,21,28] [1,4,6,11,15,24,28] [3,8,11,12,15,17,25] [3,4,8,13,18,21,25] [3,4,8,11,13,20,28] [1,2,10,12,20,23,27]
private theorem cached152 : fullMask 1 box960 ||| mask150 = mask152 := by decide +kernel
private theorem eq152 : fullUnion 1 pos152 = mask152 := (congrArg (fun a => fullMask 1 box960 ||| a) eq150).trans cached152
private noncomputable def box961 : List (Fin 29) := [7,10,11,13,16,18,27]
private noncomputable def box962 : List (Fin 29) := [3,8,13,16,18,21,24]
private noncomputable def box963 : List (Fin 29) := [3,6,8,13,16,24,28]
private noncomputable def box964 : List (Fin 29) := [3,6,8,12,18,25,27]
private noncomputable def box965 : List (Fin 29) := [4,6,8,11,18,23,28]
private noncomputable def box966 : List (Fin 29) := [5,6,9,11,17,24,27]
private noncomputable def box967 : List (Fin 29) := [2,8,11,16,18,23,25]
private noncomputable def box968 : List (Fin 29) := [1,6,12,16,17,24,27]
private noncomputable def box969 : List (Fin 29) := [1,7,9,15,17,24,28]
private noncomputable def box970 : List (Fin 29) := [1,6,11,14,17,24,28]
private noncomputable def box971 : List (Fin 29) := [1,7,12,15,17,23,27]
private noncomputable def box972 : List (Fin 29) := [6,7,11,16,17,21,24]
private noncomputable def box973 : List (Fin 29) := [5,7,13,14,16,18,28]
private noncomputable def box974 : List (Fin 29) := [4,7,11,15,17,21,25]
private noncomputable def box975 : List (Fin 29) := [3,6,13,14,18,19,28]
private noncomputable def box976 : List (Fin 29) := [2,6,13,17,18,23,25]
private noncomputable def box977 : List (Fin 29) := [3,9,12,16,17,18,28]
private noncomputable def box978 : List (Fin 29) := [3,6,10,17,18,24,25]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(29,box961),(6061,box15),(1044,box16),(1073,box962),(3886,box963),(87,box964),(435,box965),(319,box966),(580,box967),(6409,box960),(203,box968),(377,box969),(58,box970),(58,box971),(29,box972),(957,box973),(5655,box974),(1044,box975),(116,box976),(348,box977),(667,box978)] [] 7105
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box979 : List (Fin 29) := [1,4,6,12,17,25,28]
private noncomputable def pos154 := box979 :: pos152
private noncomputable def neg154 := box979 :: seedNeg
private noncomputable def mask154 := fullMask 1 box979 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box979 ||| a) eq152
private noncomputable def box980 : List (Fin 29) := [3,9,10,16,20,21,24]
private noncomputable def box981 : List (Fin 29) := [3,7,11,16,18,23,24]
private noncomputable def box982 : List (Fin 29) := [2,7,10,15,17,21,27]
private noncomputable def box983 : List (Fin 29) := [2,8,11,15,17,20,27]
private noncomputable def box984 : List (Fin 29) := [3,7,13,14,16,20,27]
private noncomputable def box985 : List (Fin 29) := [3,8,13,15,18,21,24]
private noncomputable def box986 : List (Fin 29) := [3,7,11,15,19,21,25]
private noncomputable def box987 : List (Fin 29) := [2,8,11,16,19,23,24]
private noncomputable def box988 : List (Fin 29) := [1,6,11,13,21,23,27]
private noncomputable def box989 : List (Fin 29) := [2,8,10,13,18,20,28]
private noncomputable def box990 : List (Fin 29) := [4,10,11,13,18,21,24]
private noncomputable def box991 : List (Fin 29) := [7,10,11,13,19,20,23]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(609,box15),(203,box507),(551,box979),(29,box980),(58,box981),(203,box982),(87,box983),(58,box984),(203,box985),(58,box986),(261,box987),(58,box988),(58,box989),(58,box990),(29,box991)] [] 609
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box992 : List (Fin 29) := [1,3,12,13,18,24,28]
private noncomputable def pos156 := box992 :: pos154
private noncomputable def neg156 := box992 :: seedNeg
private noncomputable def mask156 := fullMask 1 box992 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box992 ||| a) eq154
private noncomputable def box993 : List (Fin 29) := [4,7,10,13,18,21,25]
private noncomputable def box994 : List (Fin 29) := [4,6,11,15,18,21,24]
private noncomputable def box995 : List (Fin 29) := [3,7,11,16,17,21,25]
private noncomputable def box996 : List (Fin 29) := [3,6,11,16,18,21,25]
private noncomputable def box997 : List (Fin 29) := [2,6,11,15,16,20,28]
private noncomputable def box998 : List (Fin 29) := [4,6,8,12,16,23,27]
private noncomputable def box999 : List (Fin 29) := [2,7,10,13,15,24,27]
private noncomputable def box1000 : List (Fin 29) := [2,8,10,13,19,24,25]
private noncomputable def box1001 : List (Fin 29) := [2,7,10,12,15,23,28]
private noncomputable def box1002 : List (Fin 29) := [5,8,10,12,17,21,25]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(116,box16),(203,box15),(29,box993),(87,box992),(29,box994),(58,box995),(58,box996),(58,box997),(29,box998),(58,box999),(29,box1000),(58,box1001),(29,box1002)] [] 203
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1003 : List (Fin 29) := [1,7,12,15,17,24,25]
private noncomputable def box1004 : List (Fin 29) := [1,7,11,16,18,20,26]
private noncomputable def box1005 : List (Fin 29) := [1,7,11,15,18,23,25]
private noncomputable def box1006 : List (Fin 29) := [1,7,11,14,18,21,26]
private noncomputable def box1007 : List (Fin 29) := [2,7,9,10,17,24,27]
private noncomputable def box1008 : List (Fin 29) := [4,6,11,12,13,21,28]
private noncomputable def box1009 : List (Fin 29) := [5,6,8,11,13,23,28]
private noncomputable def box1010 : List (Fin 29) := [2,10,12,15,16,20,24]
private noncomputable def box1011 : List (Fin 29) := [3,5,9,15,18,19,27]
private noncomputable def box1012 : List (Fin 29) := [2,5,9,15,19,23,25]
private noncomputable def box1013 : List (Fin 29) := [2,3,12,14,19,24,27]
private noncomputable def box1014 : List (Fin 29) := [2,3,10,13,21,23,28]
private noncomputable def box1015 : List (Fin 29) := [3,6,9,10,16,23,27]
private noncomputable def box1016 : List (Fin 29) := [3,6,13,14,16,21,25]
private noncomputable def leaf158 : SignCertificate.Tree 29 := .leaf [(29,box1003),(29,box1004),(58,box1005),(87,box1006),(29,box1007),(58,box1008),(29,box1009),(29,box1010),(29,box1011),(87,box1012),(145,box16),(58,box15),(29,box1013),(29,box1014),(87,box1015),(29,box1016)] [] 203
private theorem checked158 : leaf158.checkCount tally 6 376740 mask156 pos156 seedNeg := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf158 thresholdOK eq156 checked158
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 seedNeg := SignCertificate.splitExcludes box992 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 seedNeg := SignCertificate.splitExcludes box979 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box960 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box946 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.splitExcludes box934 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box925 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.splitExcludes box916 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box898 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box883 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box871 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box861 (by decide) ok138 ok137
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box684 (by decide) ok136 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box676 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box665 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box654 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 seedNeg := SignCertificate.splitExcludes box646 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box641 (by decide) ok96 ok95
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box17 (by decide) ok94 ok1

theorem region1 : SignCertificate.Excludes 28 6 [[0,2,9,14,18,24,27],[2,7,11,13,16,18,24],[3,7,10,12,15,18,24],[1,7,10,11,15,21,23],[1,2,6,10,15,21,28],[1,3,7,12,16,21,27],[1,4,7,15,17,20,24],[2,6,11,13,15,18,25],[1,3,7,12,18,23,24],[1,5,7,12,14,19,27],[1,2,6,10,16,23,25],[2,6,10,12,15,18,24],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,9,14,19,22,26],[0,4,8,17,20,22,26]] := ok0

end MMSConjecture.N29K7
