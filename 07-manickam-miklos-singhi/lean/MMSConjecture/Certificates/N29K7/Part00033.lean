import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [4,6,7,9,14,17,25]
private noncomputable def box1 : List (Fin 29) := [1,4,7,13,16,21,27]
private noncomputable def box2 : List (Fin 29) := [1,3,5,7,16,24,28]
private noncomputable def box3 : List (Fin 29) := [2,4,6,11,16,20,27]
private noncomputable def box4 : List (Fin 29) := [1,3,6,9,17,23,27]
private noncomputable def box5 : List (Fin 29) := [4,5,7,13,16,18,22]
private noncomputable def box6 : List (Fin 29) := [4,6,7,10,14,15,22]
private noncomputable def box7 : List (Fin 29) := [2,4,7,9,16,22,25]
private noncomputable def box8 : List (Fin 29) := [1,4,7,10,15,19,27]
private noncomputable def box9 : List (Fin 29) := [2,6,9,12,15,18,24]
private noncomputable def box10 : List (Fin 29) := [1,6,9,13,16,20,24]
private noncomputable def box11 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box12 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box13 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box14 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box15 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box16 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box17 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box18 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18]
private noncomputable def box19 : List (Fin 29) := [0,8,12,15,19,23,24]
private noncomputable def box20 : List (Fin 29) := [0,10,12,13,18,21,26]
private noncomputable def box21 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def box22 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box19,box20,box21,box22]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [1,6,9,13,16,20,24] [2,6,9,12,15,18,24] [1,4,7,10,15,19,27] [2,4,7,9,16,22,25] [4,6,7,10,14,15,22] [4,5,7,13,16,18,22] [1,3,6,9,17,23,27] [2,4,6,11,16,20,27] [1,3,5,7,16,24,28] [1,4,7,13,16,21,27] [4,6,7,9,14,17,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box23 : List (Fin 29) := [0,5,13,15,17,24,26]
private noncomputable def pos0 := box23 :: seedPos
private noncomputable def neg0 := box23 :: seedNeg
private noncomputable def mask0 := fullMask 1 box23 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box23 ||| a) seedEq
private noncomputable def box24 : List (Fin 29) := [2,4,7,11,19,21,23]
private noncomputable def pos1 := box24 :: seedPos
private noncomputable def neg1 := box24 :: neg0
private noncomputable def mask1 := fullMask 1 box24 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box24 ||| a) seedEq
private noncomputable def box25 : List (Fin 29) := [4,5,10,16,18,22,27]
private noncomputable def box26 : List (Fin 29) := [1,9,12,13,17,26,28]
private noncomputable def box27 : List (Fin 29) := [6,9,13,14,17,18,27]
private noncomputable def box28 : List (Fin 29) := [6,9,10,13,16,20,27]
private noncomputable def box29 : List (Fin 29) := [8,9,12,13,16,18,28]
private noncomputable def box30 : List (Fin 29) := [7,9,13,15,16,18,27]
private noncomputable def box31 : List (Fin 29) := [1,7,13,18,21,22,27]
private noncomputable def box32 : List (Fin 29) := [3,9,10,14,15,22,28]
private noncomputable def box33 : List (Fin 29) := [6,8,10,14,16,24,25]
private noncomputable def box34 : List (Fin 29) := [1,9,10,15,18,24,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(3683,box21),(464,box25),(15196,box24),(116,box26),(10846,box23),(1305,box27),(2349,box28),(580,box29),(29,box30),(783,box31),(1131,box20),(1827,box32),(435,box33),(4147,box34)] [] 10353
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box35 : List (Fin 29) := [1,4,6,14,18,22,25]
private noncomputable def pos3 := box35 :: pos1
private noncomputable def neg3 := box35 :: neg0
private noncomputable def mask3 := fullMask 1 box35 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box35 ||| a) eq1
private noncomputable def box36 : List (Fin 29) := [2,7,11,13,17,23,28]
private noncomputable def box37 : List (Fin 29) := [2,7,12,15,17,21,28]
private noncomputable def box38 : List (Fin 29) := [5,8,10,13,16,21,27]
private noncomputable def box39 : List (Fin 29) := [5,8,9,13,17,20,28]
private noncomputable def box40 : List (Fin 29) := [3,8,10,12,17,24,27]
private noncomputable def box41 : List (Fin 29) := [3,7,11,14,17,21,27]
private noncomputable def box42 : List (Fin 29) := [3,9,12,17,19,21,24]
private noncomputable def box43 : List (Fin 29) := [3,9,12,16,17,19,27]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(116,box36),(58,box37),(609,box35),(203,box21),(29,box20),(203,box19),(174,box38),(58,box28),(29,box39),(29,box40),(87,box41),(58,box42),(29,box43)] [] 406
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box44 : List (Fin 29) := [1,6,12,14,16,19,22]
private noncomputable def pos5 := box44 :: pos3
private noncomputable def neg5 := box44 :: neg0
private noncomputable def mask5 := fullMask 1 box44 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box44 ||| a) eq3
private noncomputable def box45 : List (Fin 29) := [3,5,9,17,18,24,27]
private noncomputable def box46 : List (Fin 29) := [4,8,10,13,18,24,25]
private noncomputable def box47 : List (Fin 29) := [2,5,10,14,21,25,27]
private noncomputable def box48 : List (Fin 29) := [4,5,10,21,22,23,25]
private noncomputable def box49 : List (Fin 29) := [4,5,7,18,23,24,27]
private noncomputable def box50 : List (Fin 29) := [5,7,10,13,18,24,25]
private noncomputable def box51 : List (Fin 29) := [4,7,10,14,18,23,25]
private noncomputable def box52 : List (Fin 29) := [2,5,9,16,18,24,28]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(725,box21),(986,box44),(261,box45),(174,box46),(203,box47),(29,box48),(29,box49),(58,box50),(145,box51),(29,box19),(29,box52)] [(145,box11)] 609
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box53 : List (Fin 29) := [1,2,4,9,16,26,28]
private noncomputable def pos7 := box53 :: pos5
private noncomputable def neg7 := box53 :: neg0
private noncomputable def mask7 := fullMask 1 box53 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box53 ||| a) eq5
private noncomputable def box54 : List (Fin 29) := [5,7,11,14,18,21,25]
private noncomputable def box55 : List (Fin 29) := [3,10,13,15,18,20,25]
private noncomputable def box56 : List (Fin 29) := [3,6,11,14,19,21,27]
private noncomputable def box57 : List (Fin 29) := [3,6,11,14,17,22,27]
private noncomputable def box58 : List (Fin 29) := [3,6,10,13,20,22,27]
private noncomputable def box59 : List (Fin 29) := [5,10,15,17,20,21,22]
private noncomputable def box60 : List (Fin 29) := [7,10,16,17,19,20,22]
private noncomputable def box61 : List (Fin 29) := [6,7,14,16,17,21,24]
private noncomputable def box62 : List (Fin 29) := [7,10,14,15,17,20,23]
private noncomputable def box63 : List (Fin 29) := [5,10,13,16,17,21,23]
private noncomputable def box64 : List (Fin 29) := [3,7,14,16,18,21,25]
private noncomputable def box65 : List (Fin 29) := [5,7,10,14,18,22,25]
private noncomputable def box66 : List (Fin 29) := [5,7,11,16,18,20,25]
private noncomputable def box67 : List (Fin 29) := [5,6,13,16,17,22,25]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(1218,box53),(725,box54),(58,box55),(1102,box19),(116,box20),(87,box56),(174,box57),(841,box58),(29,box59),(29,box60),(116,box61),(29,box62),(87,box63),(58,box64),(29,box65),(232,box66),(116,box67)] [] 1218
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box68 : List (Fin 29) := [0,2,9,17,22,25,27]
private noncomputable def pos9 := box68 :: pos7
private noncomputable def neg9 := box68 :: neg0
private noncomputable def mask9 := fullMask 1 box68 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box68 ||| a) eq7
private noncomputable def box69 : List (Fin 29) := [3,6,8,12,15,20,23]
private noncomputable def pos10 := box69 :: pos7
private noncomputable def neg10 := box69 :: neg9
private noncomputable def mask10 := fullMask 1 box69 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box69 ||| a) eq7
private noncomputable def box70 : List (Fin 29) := [2,7,9,17,19,21,28]
private noncomputable def box71 : List (Fin 29) := [1,7,10,15,19,24,28]
private noncomputable def box72 : List (Fin 29) := [3,5,11,17,19,21,27]
private noncomputable def box73 : List (Fin 29) := [4,10,11,14,18,19,26]
private noncomputable def box74 : List (Fin 29) := [2,4,11,13,19,27,28]
private noncomputable def box75 : List (Fin 29) := [1,7,11,13,19,25,28]
private noncomputable def box76 : List (Fin 29) := [4,5,10,14,17,22,28]
private noncomputable def box77 : List (Fin 29) := [5,7,10,13,17,19,28]
private noncomputable def box78 : List (Fin 29) := [2,5,10,16,19,22,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(29,box70),(116,box71),(1218,box68),(2059,box69),(116,box72),(116,box73),(290,box20),(87,box74),(203,box75),(348,box21),(667,box23),(116,box76),(435,box77),(87,box78)] [] 1421
private theorem checked11 : leaf11.checkCount tally 6 376740 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box79 : List (Fin 29) := [5,7,10,12,14,16,21]
private noncomputable def pos12 := box79 :: pos10
private noncomputable def neg12 := box79 :: neg9
private noncomputable def mask12 := fullMask 1 box79 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box79 ||| a) eq10
private noncomputable def box80 : List (Fin 29) := [2,6,15,17,19,23,25]
private noncomputable def box81 : List (Fin 29) := [3,4,14,17,19,24,26]
private noncomputable def box82 : List (Fin 29) := [3,4,12,13,20,23,28]
private noncomputable def box83 : List (Fin 29) := [4,6,13,16,19,23,24]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(29,box80),(174,box68),(232,box79),(29,box81),(29,box82),(174,box21),(116,box83),(29,box19),(29,box23)] [] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box84 : List (Fin 29) := [1,4,9,11,18,20,26]
private noncomputable def pos14 := box84 :: pos12
private noncomputable def neg14 := box84 :: neg9
private noncomputable def mask14 := fullMask 1 box84 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box84 ||| a) eq12
private noncomputable def box85 : List (Fin 29) := [2,6,9,13,20,22,28]
private noncomputable def box86 : List (Fin 29) := [3,7,8,14,16,23,28]
private noncomputable def box87 : List (Fin 29) := [2,6,14,17,20,22,25]
private noncomputable def box88 : List (Fin 29) := [3,7,12,14,19,22,25]
private noncomputable def box89 : List (Fin 29) := [3,7,13,14,17,24,25]
private noncomputable def box90 : List (Fin 29) := [6,7,12,14,16,22,25]
private noncomputable def box91 : List (Fin 29) := [6,8,10,13,17,22,25]
private noncomputable def box92 : List (Fin 29) := [5,6,10,15,19,22,25]
private noncomputable def box93 : List (Fin 29) := [3,6,10,13,16,22,28]
private noncomputable def box94 : List (Fin 29) := [3,5,7,16,19,23,28]
private noncomputable def box95 : List (Fin 29) := [2,5,7,15,21,24,28]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(116,box85),(145,box68),(2349,box84),(783,box86),(725,box19),(754,box23),(377,box87),(145,box88),(232,box89),(87,box90),(116,box91),(174,box92),(348,box93),(116,box94),(261,box95)] [] 1624
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box96 : List (Fin 29) := [2,5,7,11,14,16,28]
private noncomputable def pos16 := box96 :: pos14
private noncomputable def neg16 := box96 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,4,7,11,19,21,23] [1,4,6,14,18,22,25] [1,6,12,14,16,19,22] [1,2,4,9,16,26,28] [3,6,8,12,15,20,23] [5,7,10,12,14,16,21] [1,4,9,11,18,20,26] [2,5,7,11,14,16,28]
private theorem cached16 : fullMask 1 box96 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box96 ||| a) eq14).trans cached16
private noncomputable def box97 : List (Fin 29) := [4,6,12,13,20,21,26]
private noncomputable def box98 : List (Fin 29) := [4,6,9,14,19,21,27]
private noncomputable def box99 : List (Fin 29) := [3,6,13,17,19,21,25]
private noncomputable def box100 : List (Fin 29) := [3,8,13,15,19,20,25]
private noncomputable def box101 : List (Fin 29) := [4,6,10,15,18,20,27]
private noncomputable def box102 : List (Fin 29) := [4,6,10,13,19,22,26]
private noncomputable def box103 : List (Fin 29) := [3,6,10,13,20,23,26]
private noncomputable def box104 : List (Fin 29) := [4,9,10,16,19,21,24]
private noncomputable def box105 : List (Fin 29) := [4,6,10,16,18,21,26]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(348,box68),(406,box96),(377,box19),(58,box97),(87,box20),(29,box98),(29,box99),(29,box100),(29,box101),(58,box102),(29,box103),(29,box104),(174,box105)] [] 406
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box106 : List (Fin 29) := [1,3,6,11,16,23,28]
private noncomputable def pos18 := box106 :: pos16
private noncomputable def neg18 := box106 :: neg9
private noncomputable def mask18 := fullMask 1 box106 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box106 ||| a) eq16
private noncomputable def box107 : List (Fin 29) := [4,7,10,14,17,21,26]
private noncomputable def box108 : List (Fin 29) := [2,8,13,15,20,21,25]
private noncomputable def box109 : List (Fin 29) := [2,8,10,14,20,21,27]
private noncomputable def box110 : List (Fin 29) := [2,8,12,15,18,20,27]
private noncomputable def box111 : List (Fin 29) := [4,9,12,13,19,20,25]
private noncomputable def box112 : List (Fin 29) := [4,7,9,14,19,20,27]
private noncomputable def box113 : List (Fin 29) := [4,7,9,13,18,22,26]
private noncomputable def box114 : List (Fin 29) := [4,7,8,14,18,22,27]
private noncomputable def box115 : List (Fin 29) := [5,6,8,13,19,22,27]
private noncomputable def box116 : List (Fin 29) := [3,5,10,14,19,22,27]
private noncomputable def box117 : List (Fin 29) := [5,7,10,14,18,21,25]
private noncomputable def box118 : List (Fin 29) := [5,7,10,12,19,21,26]
private noncomputable def box119 : List (Fin 29) := [2,9,14,18,19,20,25]
private noncomputable def box120 : List (Fin 29) := [4,8,12,15,19,20,24]
private noncomputable def box121 : List (Fin 29) := [2,9,12,17,19,22,24]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(87,box107),(406,box68),(406,box23),(58,box19),(1015,box106),(58,box108),(261,box109),(116,box110),(116,box111),(145,box20),(29,box112),(290,box113),(58,box114),(87,box115),(58,box116),(377,box117),(87,box118),(58,box119),(377,box120),(116,box121)] [] 1015
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box122 : List (Fin 29) := [3,7,11,13,15,18,21]
private noncomputable def pos20 := box122 :: pos18
private noncomputable def neg20 := box122 :: neg9
private noncomputable def mask20 := fullMask 1 box122 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box122 ||| a) eq18
private noncomputable def box123 : List (Fin 29) := [1,6,9,13,23,24,28]
private noncomputable def box124 : List (Fin 29) := [5,6,8,10,19,24,28]
private noncomputable def box125 : List (Fin 29) := [5,6,9,14,20,23,25]
private noncomputable def box126 : List (Fin 29) := [5,6,10,16,19,23,24]
private noncomputable def box127 : List (Fin 29) := [2,6,10,14,20,22,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(29,box123),(174,box68),(261,box122),(29,box124),(145,box21),(58,box23),(29,box125),(87,box126),(29,box127)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box128 : List (Fin 29) := [1,5,9,12,15,23,25]
private noncomputable def pos22 := box128 :: pos20
private noncomputable def neg22 := box128 :: neg9
private noncomputable def mask22 := fullMask 1 box128 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box128 ||| a) eq20
private noncomputable def box129 : List (Fin 29) := [4,6,8,13,19,22,27]
private noncomputable def box130 : List (Fin 29) := [4,7,8,14,19,20,28]
private noncomputable def box131 : List (Fin 29) := [2,8,14,17,20,21,24]
private noncomputable def box132 : List (Fin 29) := [4,7,11,15,19,21,24]
private noncomputable def box133 : List (Fin 29) := [2,7,10,14,18,22,27]
private noncomputable def box134 : List (Fin 29) := [3,7,10,14,17,21,27]
private noncomputable def box135 : List (Fin 29) := [2,4,14,16,18,22,28]
private noncomputable def box136 : List (Fin 29) := [3,6,13,15,17,20,27]
private noncomputable def box137 : List (Fin 29) := [2,6,10,17,19,21,27]
private noncomputable def box138 : List (Fin 29) := [4,6,10,14,18,21,26]
private noncomputable def box139 : List (Fin 29) := [3,7,13,16,18,22,24]
private noncomputable def box140 : List (Fin 29) := [4,6,13,16,18,22,24]
private noncomputable def box141 : List (Fin 29) := [4,7,12,16,17,22,24]
private noncomputable def box142 : List (Fin 29) := [4,7,11,14,19,22,24]
private noncomputable def box143 : List (Fin 29) := [4,7,11,14,17,19,27]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(812,box128),(29,box19),(29,box129),(551,box21),(116,box130),(116,box20),(87,box131),(116,box132),(203,box133),(87,box134),(145,box135),(58,box136),(377,box137),(29,box138),(116,box139),(203,box140),(29,box141),(116,box23),(87,box142),(58,box143)] [] 812
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box144 : List (Fin 29) := [2,3,6,13,19,22,25]
private noncomputable def pos24 := box144 :: pos22
private noncomputable def neg24 := box144 :: neg9
private noncomputable def mask24 := fullMask 1 box144 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box144 ||| a) eq22
private noncomputable def box145 : List (Fin 29) := [1,8,10,16,18,24,27]
private noncomputable def box146 : List (Fin 29) := [1,9,10,15,18,24,27]
private noncomputable def box147 : List (Fin 29) := [4,7,9,15,16,21,27]
private noncomputable def box148 : List (Fin 29) := [5,8,10,12,16,20,27]
private noncomputable def box149 : List (Fin 29) := [4,9,10,15,16,18,28]
private noncomputable def box150 : List (Fin 29) := [4,7,9,12,16,23,27]
private noncomputable def box151 : List (Fin 29) := [1,7,11,17,18,23,27]
private noncomputable def box152 : List (Fin 29) := [1,9,10,17,18,23,27]
private noncomputable def box153 : List (Fin 29) := [5,8,11,16,18,21,23]
private noncomputable def box154 : List (Fin 29) := [4,6,9,14,17,21,27]
private noncomputable def box155 : List (Fin 29) := [1,5,9,15,21,24,28]
private noncomputable def box156 : List (Fin 29) := [5,7,9,11,17,21,28]
private noncomputable def box157 : List (Fin 29) := [1,7,9,14,21,23,28]
private noncomputable def box158 : List (Fin 29) := [4,8,10,11,16,21,28]
private noncomputable def box159 : List (Fin 29) := [1,5,11,16,18,24,28]
private noncomputable def box160 : List (Fin 29) := [4,7,10,14,16,20,27]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(232,box68),(3944,box21),(12151,box144),(754,box145),(87,box146),(4379,box23),(928,box147),(1160,box148),(1392,box149),(2291,box150),(1740,box151),(1711,box152),(1073,box153),(4872,box19),(4060,box20),(841,box154),(725,box155),(3480,box156),(696,box157),(580,box158),(1566,box159),(2639,box160)] [] 12383
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box161 : List (Fin 29) := [1,3,4,9,20,25,28]
private noncomputable def pos26 := box161 :: pos24
private noncomputable def neg26 := box161 :: neg9
private noncomputable def mask26 := fullMask 1 box161 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box161 ||| a) eq24
private noncomputable def box162 : List (Fin 29) := [5,6,10,14,17,21,26]
private noncomputable def box163 : List (Fin 29) := [6,7,10,12,16,22,26]
private noncomputable def box164 : List (Fin 29) := [2,7,13,14,17,21,27]
private noncomputable def box165 : List (Fin 29) := [2,7,11,13,18,22,27]
private noncomputable def box166 : List (Fin 29) := [2,7,11,14,17,22,27]
private noncomputable def box167 : List (Fin 29) := [3,9,14,16,18,21,23]
private noncomputable def box168 : List (Fin 29) := [5,6,11,16,18,22,24]
private noncomputable def box169 : List (Fin 29) := [5,8,10,13,16,19,27]
private noncomputable def box170 : List (Fin 29) := [2,6,11,16,18,21,27]
private noncomputable def box171 : List (Fin 29) := [4,7,10,14,16,22,26]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(203,box161),(174,box19),(87,box162),(29,box163),(29,box164),(58,box165),(58,box166),(29,box167),(29,box23),(29,box20),(29,box168),(29,box169),(58,box170),(29,box171)] [(29,box13)] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box172 : List (Fin 29) := [1,7,8,10,14,18,28]
private noncomputable def pos28 := box172 :: pos26
private noncomputable def neg28 := box172 :: neg9
private noncomputable def mask28 := fullMask 1 box172 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box172 ||| a) eq26
private noncomputable def box173 : List (Fin 29) := [3,5,11,15,20,23,25]
private noncomputable def box174 : List (Fin 29) := [3,4,12,17,22,23,25]
private noncomputable def box175 : List (Fin 29) := [3,4,12,16,21,22,26]
private noncomputable def box176 : List (Fin 29) := [3,4,11,15,20,22,27]
private noncomputable def box177 : List (Fin 29) := [3,6,11,12,20,21,27]
private noncomputable def box178 : List (Fin 29) := [3,6,12,13,17,21,27]
private noncomputable def box179 : List (Fin 29) := [4,6,9,13,18,21,27]
private noncomputable def box180 : List (Fin 29) := [4,6,11,15,19,22,24]
private noncomputable def box181 : List (Fin 29) := [4,5,13,16,19,23,24]
private noncomputable def box182 : List (Fin 29) := [2,9,12,16,20,21,24]
private noncomputable def box183 : List (Fin 29) := [2,5,11,16,20,21,27]
private noncomputable def box184 : List (Fin 29) := [2,4,11,16,21,24,26]
private noncomputable def box185 : List (Fin 29) := [4,6,9,12,19,23,26]
private noncomputable def box186 : List (Fin 29) := [3,6,13,18,19,21,24]
private noncomputable def box187 : List (Fin 29) := [3,5,13,16,21,23,24]
private noncomputable def box188 : List (Fin 29) := [2,6,13,16,19,22,25]
private noncomputable def box189 : List (Fin 29) := [2,6,11,16,20,23,25]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(522,box173),(783,box68),(2030,box172),(145,box174),(464,box175),(319,box176),(145,box177),(174,box178),(232,box179),(87,box20),(145,box180),(232,box19),(928,box23),(174,box181),(261,box182),(377,box183),(29,box184),(522,box185),(232,box186),(29,box187),(174,box188),(406,box189)] [] 2030
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box190 : List (Fin 29) := [1,6,10,12,19,21,24]
private noncomputable def pos30 := box190 :: pos28
private noncomputable def neg30 := box190 :: neg9
private noncomputable def mask30 := fullMask 1 box190 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box190 ||| a) eq28
private noncomputable def box191 : List (Fin 29) := [2,5,8,16,18,23,28]
private noncomputable def box192 : List (Fin 29) := [2,5,9,14,18,23,28]
private noncomputable def box193 : List (Fin 29) := [3,5,10,16,18,22,26]
private noncomputable def box194 : List (Fin 29) := [3,9,11,15,16,20,26]
private noncomputable def box195 : List (Fin 29) := [4,7,13,14,17,20,25]
private noncomputable def box196 : List (Fin 29) := [3,7,11,13,18,23,25]
private noncomputable def box197 : List (Fin 29) := [4,7,10,15,16,23,25]
private noncomputable def box198 : List (Fin 29) := [3,7,11,15,17,22,25]
private noncomputable def box199 : List (Fin 29) := [4,7,12,13,16,23,25]
private noncomputable def box200 : List (Fin 29) := [4,5,11,14,16,22,27]
private noncomputable def box201 : List (Fin 29) := [2,4,13,16,18,23,27]
private noncomputable def box202 : List (Fin 29) := [3,5,13,15,18,20,27]
private noncomputable def box203 : List (Fin 29) := [2,5,11,15,18,22,27]
private noncomputable def box204 : List (Fin 29) := [3,7,8,14,17,23,27]
private noncomputable def box205 : List (Fin 29) := [3,8,14,15,18,22,23]
private noncomputable def box206 : List (Fin 29) := [4,8,12,15,17,22,23]
private noncomputable def box207 : List (Fin 29) := [4,7,9,14,16,21,27]
private noncomputable def box208 : List (Fin 29) := [4,7,8,14,18,22,26]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(1827,box191),(3016,box192),(174,box193),(2784,box68),(11165,box190),(1247,box194),(6322,box21),(2697,box195),(203,box196),(957,box197),(1334,box198),(1131,box199),(116,box200),(1595,box201),(899,box202),(1943,box203),(3190,box23),(841,box204),(1276,box205),(319,box206),(4118,box207),(232,box208)] [(1131,box13)] 11165
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box209 : List (Fin 29) := [1,9,11,13,16,19,23]
private noncomputable def pos32 := box209 :: pos30
private noncomputable def neg32 := box209 :: neg9
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [1,3,6,11,16,23,28] [3,7,11,13,15,18,21] [1,5,9,12,15,23,25] [2,3,6,13,19,22,25] [1,3,4,9,20,25,28] [1,7,8,10,14,18,28] [1,6,10,12,19,21,24] [1,9,11,13,16,19,23]
private theorem cached32 : fullMask 1 box209 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box209 ||| a) eq30).trans cached32
private noncomputable def box210 : List (Fin 29) := [4,5,10,14,18,22,26]
private noncomputable def box211 : List (Fin 29) := [3,5,10,14,17,22,27]
private noncomputable def box212 : List (Fin 29) := [2,5,7,14,20,24,28]
private noncomputable def box213 : List (Fin 29) := [2,6,7,15,21,24,27]
private noncomputable def box214 : List (Fin 29) := [4,7,10,15,16,22,25]
private noncomputable def box215 : List (Fin 29) := [4,7,8,15,18,24,25]
private noncomputable def box216 : List (Fin 29) := [4,7,10,15,18,20,25]
private noncomputable def box217 : List (Fin 29) := [4,6,12,13,18,22,25]
private noncomputable def box218 : List (Fin 29) := [4,6,12,16,18,21,24]
private noncomputable def box219 : List (Fin 29) := [4,6,8,16,17,21,27]
private noncomputable def box220 : List (Fin 29) := [4,5,8,14,18,21,28]
private noncomputable def box221 : List (Fin 29) := [3,6,12,15,18,21,25]
private noncomputable def box222 : List (Fin 29) := [3,5,7,17,18,24,27]
private noncomputable def box223 : List (Fin 29) := [5,6,8,14,20,23,25]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(203,box68),(29,box23),(609,box209),(377,box21),(203,box210),(58,box211),(145,box212),(261,box213),(116,box214),(29,box215),(29,box216),(29,box217),(58,box218),(58,box219),(87,box220),(145,box221),(29,box222),(58,box223)] [] 609
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box224 : List (Fin 29) := [1,6,8,12,15,20,28]
private noncomputable def pos34 := box224 :: pos32
private noncomputable def neg34 := box224 :: neg9
private noncomputable def mask34 := fullMask 1 box224 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box224 ||| a) eq32
private noncomputable def box225 : List (Fin 29) := [4,5,11,16,19,21,25]
private noncomputable def box226 : List (Fin 29) := [3,5,13,16,20,22,24]
private noncomputable def box227 : List (Fin 29) := [3,5,9,14,19,23,26]
private noncomputable def box228 : List (Fin 29) := [4,7,11,14,17,22,24]
private noncomputable def box229 : List (Fin 29) := [3,7,10,16,18,23,24]
private noncomputable def box230 : List (Fin 29) := [2,4,11,14,19,24,27]
private noncomputable def box231 : List (Fin 29) := [2,4,11,16,18,23,27]
private noncomputable def box232 : List (Fin 29) := [4,7,10,13,17,22,25]
private noncomputable def box233 : List (Fin 29) := [4,5,10,13,18,21,27]
private noncomputable def box234 : List (Fin 29) := [2,7,11,14,19,21,26]
private noncomputable def box235 : List (Fin 29) := [4,7,11,13,16,23,25]
private noncomputable def box236 : List (Fin 29) := [3,5,11,13,20,22,26]
private noncomputable def box237 : List (Fin 29) := [3,5,10,14,18,21,27]
private noncomputable def box238 : List (Fin 29) := [3,4,10,13,21,23,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(493,box68),(232,box225),(232,box20),(812,box224),(29,box226),(319,box227),(203,box228),(377,box229),(116,box230),(58,box231),(58,box232),(87,box233),(145,box234),(87,box23),(29,box235),(29,box236),(29,box237),(29,box238)] [] 812
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box239 : List (Fin 29) := [2,7,10,14,18,19,23]
private noncomputable def pos36 := box239 :: pos34
private noncomputable def neg36 := box239 :: neg9
private noncomputable def mask36 := fullMask 1 box239 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box239 ||| a) eq34
private noncomputable def box240 : List (Fin 29) := [1,6,12,16,21,22,26]
private noncomputable def box241 : List (Fin 29) := [4,6,9,12,17,21,27]
private noncomputable def box242 : List (Fin 29) := [4,6,9,15,17,22,25]
private noncomputable def box243 : List (Fin 29) := [1,6,9,13,22,25,27]
private noncomputable def box244 : List (Fin 29) := [5,8,11,12,16,21,25]
private noncomputable def box245 : List (Fin 29) := [4,5,12,13,20,22,25]
private noncomputable def box246 : List (Fin 29) := [3,5,9,13,16,25,27]
private noncomputable def box247 : List (Fin 29) := [1,4,9,15,21,24,28]
private noncomputable def box248 : List (Fin 29) := [1,4,12,16,20,24,27]
private noncomputable def box249 : List (Fin 29) := [3,6,12,15,17,21,25]
private noncomputable def box250 : List (Fin 29) := [3,6,10,13,16,22,27]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(58,box19),(290,box23),(609,box239),(435,box21),(174,box240),(87,box241),(203,box242),(58,box243),(116,box244),(116,box245),(87,box246),(174,box247),(29,box248),(29,box249),(58,box250)] [] 609
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box251 : List (Fin 29) := [3,6,7,9,16,21,27]
private noncomputable def pos38 := box251 :: pos36
private noncomputable def neg38 := box251 :: neg9
private noncomputable def mask38 := fullMask 1 box251 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box251 ||| a) eq36
private noncomputable def box252 : List (Fin 29) := [4,8,10,13,17,20,25]
private noncomputable def box253 : List (Fin 29) := [4,8,11,14,17,20,24]
private noncomputable def box254 : List (Fin 29) := [1,4,11,17,18,23,28]
private noncomputable def box255 : List (Fin 29) := [2,5,10,15,18,23,26]
private noncomputable def box256 : List (Fin 29) := [2,5,10,14,19,22,27]
private noncomputable def box257 : List (Fin 29) := [2,5,12,16,19,22,25]
private noncomputable def box258 : List (Fin 29) := [1,4,12,14,20,23,28]
private noncomputable def box259 : List (Fin 29) := [3,6,11,14,17,22,25]
private noncomputable def box260 : List (Fin 29) := [2,7,10,14,19,24,25]
private noncomputable def box261 : List (Fin 29) := [2,8,11,14,18,22,25]
private noncomputable def box262 : List (Fin 29) := [2,6,11,14,19,24,25]
private noncomputable def box263 : List (Fin 29) := [4,5,11,13,19,22,25]
private noncomputable def box264 : List (Fin 29) := [1,7,11,15,20,22,26]
private noncomputable def box265 : List (Fin 29) := [1,5,9,17,20,22,28]
private noncomputable def box266 : List (Fin 29) := [1,5,13,17,20,22,26]
private noncomputable def box267 : List (Fin 29) := [2,6,10,14,19,20,28]
private noncomputable def box268 : List (Fin 29) := [1,4,9,15,20,24,28]
private noncomputable def box269 : List (Fin 29) := [1,4,10,13,20,25,28]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(522,box23),(377,box20),(493,box19),(1189,box251),(261,box252),(29,box253),(435,box254),(174,box255),(232,box256),(232,box257),(319,box258),(203,box21),(29,box259),(145,box260),(435,box261),(87,box262),(116,box263),(87,box264),(87,box265),(58,box266),(116,box267),(145,box268),(116,box269)] [] 1421
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box270 : List (Fin 29) := [1,7,12,14,19,21,25]
private noncomputable def pos40 := box270 :: pos38
private noncomputable def neg40 := box270 :: neg9
private noncomputable def mask40 := fullMask 1 box270 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box270 ||| a) eq38
private noncomputable def box271 : List (Fin 29) := [5,7,8,14,15,22,26]
private noncomputable def box272 : List (Fin 29) := [4,6,10,15,17,20,25]
private noncomputable def box273 : List (Fin 29) := [4,9,10,15,17,21,23]
private noncomputable def box274 : List (Fin 29) := [5,8,10,13,17,20,24]
private noncomputable def box275 : List (Fin 29) := [3,6,11,16,18,21,24]
private noncomputable def box276 : List (Fin 29) := [3,5,8,11,16,24,28]
private noncomputable def box277 : List (Fin 29) := [1,6,11,14,18,23,27]
private noncomputable def box278 : List (Fin 29) := [3,6,10,11,18,23,26]
private noncomputable def box279 : List (Fin 29) := [3,5,9,13,16,22,28]
private noncomputable def box280 : List (Fin 29) := [5,10,11,13,18,21,22]
private noncomputable def box281 : List (Fin 29) := [2,7,10,13,16,22,27]
private noncomputable def box282 : List (Fin 29) := [2,5,9,13,18,23,27]
private noncomputable def box283 : List (Fin 29) := [2,4,10,16,18,22,27]
private noncomputable def box284 : List (Fin 29) := [4,6,9,15,17,23,24]
private noncomputable def box285 : List (Fin 29) := [1,6,11,15,20,22,26]
private noncomputable def box286 : List (Fin 29) := [1,6,8,15,20,22,28]
private noncomputable def box287 : List (Fin 29) := [5,6,9,15,17,19,26]
private noncomputable def box288 : List (Fin 29) := [3,5,10,15,17,20,27]
private noncomputable def box289 : List (Fin 29) := [2,5,10,13,17,23,27]
private noncomputable def box290 : List (Fin 29) := [5,6,10,16,18,22,23]
private noncomputable def box291 : List (Fin 29) := [2,5,9,14,17,22,28]
private noncomputable def box292 : List (Fin 29) := [2,6,9,14,16,22,28]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(522,box271),(783,box68),(105531,box270),(19546,box272),(493,box273),(13456,box274),(10788,box275),(7946,box276),(8033,box277),(7714,box278),(80504,box21),(18850,box279),(5365,box280),(19807,box281),(37497,box282),(16646,box19),(53041,box283),(49097,box284),(3683,box241),(5510,box285),(6786,box286),(3683,box287),(58,box288),(2958,box289),(27927,box23),(3422,box290),(4176,box291),(7598,box292)] [] 125860
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box293 : List (Fin 29) := [1,7,10,14,21,24,25]
private noncomputable def box294 : List (Fin 29) := [1,7,10,13,18,22,27]
private noncomputable def box295 : List (Fin 29) := [1,7,10,11,17,23,28]
private noncomputable def box296 : List (Fin 29) := [1,6,10,14,17,25,26]
private noncomputable def box297 : List (Fin 29) := [2,7,9,11,20,22,26]
private noncomputable def box298 : List (Fin 29) := [2,4,5,12,20,25,28]
private noncomputable def box299 : List (Fin 29) := [1,4,5,13,21,26,28]
private noncomputable def box300 : List (Fin 29) := [7,10,13,15,16,18,20]
private noncomputable def box301 : List (Fin 29) := [4,8,13,14,19,20,21]
private noncomputable def box302 : List (Fin 29) := [3,6,13,15,17,21,23]
private noncomputable def box303 : List (Fin 29) := [2,3,6,17,18,24,28]
private noncomputable def box304 : List (Fin 29) := [0,2,14,18,19,25,28]
private noncomputable def box305 : List (Fin 29) := [0,5,9,14,18,25,28]
private noncomputable def box306 : List (Fin 29) := [0,8,9,14,16,25,28]
private noncomputable def box307 : List (Fin 29) := [2,4,11,12,16,24,27]
private noncomputable def box308 : List (Fin 29) := [4,6,9,13,16,19,26]
private noncomputable def box309 : List (Fin 29) := [4,6,10,12,16,19,26]
private noncomputable def box310 : List (Fin 29) := [4,6,10,11,16,19,27]
private noncomputable def box311 : List (Fin 29) := [3,5,8,14,18,21,26]
private noncomputable def box312 : List (Fin 29) := [3,5,9,16,17,21,25]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(609,box293),(48575,box294),(1392,box295),(10498,box296),(27144,box297),(20909,box298),(14645,box299),(1392,box300),(6264,box301),(23722,box302),(13659,box303),(3161,box304),(4901,box305),(9193,box306),(50605,box19),(10846,box307),(2407,box308),(9135,box309),(16298,box310),(4031,box311),(26448,box312),(7859,box21)] [] 75719
private theorem checked42 : leaf42.checkCount tally 6 376740 mask40 pos40 neg9 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq40 checked42
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg9 := SignCertificate.splitExcludes box270 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg9 := SignCertificate.splitExcludes box251 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg9 := SignCertificate.splitExcludes box239 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg9 := SignCertificate.splitExcludes box224 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg9 := SignCertificate.splitExcludes box209 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg9 := SignCertificate.splitExcludes box190 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg9 := SignCertificate.splitExcludes box172 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg9 := SignCertificate.splitExcludes box161 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg9 := SignCertificate.splitExcludes box144 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg9 := SignCertificate.splitExcludes box128 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg9 := SignCertificate.splitExcludes box122 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg9 := SignCertificate.splitExcludes box106 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg9 := SignCertificate.splitExcludes box96 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg9 := SignCertificate.splitExcludes box84 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box79 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box69 (by decide) ok12 ok11
private noncomputable def box313 : List (Fin 29) := [1,4,10,13,17,22,25]
private noncomputable def pos43 := box313 :: pos9
private noncomputable def neg43 := box313 :: neg0
private noncomputable def mask43 := fullMask 1 box313 ||| mask9
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box313 ||| a) eq9
private noncomputable def box314 : List (Fin 29) := [2,6,14,16,18,21,27]
private noncomputable def box315 : List (Fin 29) := [2,7,8,14,21,24,27]
private noncomputable def box316 : List (Fin 29) := [5,7,9,14,16,21,27]
private noncomputable def box317 : List (Fin 29) := [5,6,7,15,19,24,27]
private noncomputable def box318 : List (Fin 29) := [2,6,7,18,19,24,28]
private noncomputable def box319 : List (Fin 29) := [3,6,7,17,20,24,27]
private noncomputable def box320 : List (Fin 29) := [2,6,11,18,19,21,27]
private noncomputable def box321 : List (Fin 29) := [5,6,9,15,19,21,26]
private noncomputable def box322 : List (Fin 29) := [4,6,9,12,18,23,27]
private noncomputable def box323 : List (Fin 29) := [2,5,9,19,20,23,27]
private noncomputable def box324 : List (Fin 29) := [3,6,9,13,18,23,27]
private noncomputable def box325 : List (Fin 29) := [2,7,9,16,18,23,27]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(348,box314),(145,box315),(870,box21),(1479,box313),(348,box316),(580,box19),(58,box317),(145,box318),(87,box319),(58,box320),(116,box321),(58,box322),(58,box323),(58,box324),(232,box325)] [(435,box68)] 1015
private theorem checked44 : leaf44.checkCount tally 6 376740 mask9 pos9 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos9 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq9 checked44
private noncomputable def box326 : List (Fin 29) := [4,7,8,9,12,19,22]
private noncomputable def pos45 := box326 :: pos43
private noncomputable def neg45 := box326 :: neg0
private noncomputable def mask45 := fullMask 1 box326 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box326 ||| a) eq43
private noncomputable def box327 : List (Fin 29) := [2,6,13,17,18,21,27]
private noncomputable def box328 : List (Fin 29) := [2,6,12,16,22,23,25]
private noncomputable def box329 : List (Fin 29) := [1,6,11,18,21,23,27]
private noncomputable def box330 : List (Fin 29) := [3,6,13,16,19,21,25]
private noncomputable def box331 : List (Fin 29) := [2,3,11,16,21,25,28]
private noncomputable def box332 : List (Fin 29) := [2,6,10,17,18,21,28]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(58,box327),(58,box328),(29,box329),(116,box21),(203,box326),(203,box23),(58,box19),(29,box330),(58,box331),(29,box332)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box333 : List (Fin 29) := [0,6,8,14,20,23,27]
private noncomputable def pos47 := box333 :: pos45
private noncomputable def neg47 := box333 :: neg0
private noncomputable def mask47 : Nat := unionDigits% 29 1 1 seedMask [2,4,7,11,19,21,23] [1,4,6,14,18,22,25] [1,6,12,14,16,19,22] [1,2,4,9,16,26,28] [0,2,9,17,22,25,27] [1,4,10,13,17,22,25] [4,7,8,9,12,19,22] [0,6,8,14,20,23,27]
private theorem cached47 : fullMask 1 box333 ||| mask45 = mask47 := by decide +kernel
private theorem eq47 : fullUnion 1 pos47 = mask47 := (congrArg (fun a => fullMask 1 box333 ||| a) eq45).trans cached47
private noncomputable def box334 : List (Fin 29) := [2,4,7,11,12,22,28]
private noncomputable def pos48 := box334 :: pos45
private noncomputable def neg48 := box334 :: neg47
private noncomputable def mask48 : Nat := unionDigits% 29 1 1 seedMask [2,4,7,11,19,21,23] [1,4,6,14,18,22,25] [1,6,12,14,16,19,22] [1,2,4,9,16,26,28] [0,2,9,17,22,25,27] [1,4,10,13,17,22,25] [4,7,8,9,12,19,22] [2,4,7,11,12,22,28]
private theorem cached48 : fullMask 1 box334 ||| mask45 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box334 ||| a) eq45).trans cached48
private noncomputable def box335 : List (Fin 29) := [3,6,13,16,17,20,27]
private noncomputable def box336 : List (Fin 29) := [1,6,13,17,19,23,27]
private noncomputable def box337 : List (Fin 29) := [3,9,10,15,19,21,25]
private noncomputable def box338 : List (Fin 29) := [3,9,10,16,18,21,25]
private noncomputable def box339 : List (Fin 29) := [5,8,9,18,19,20,25]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(29,box335),(203,box334),(29,box336),(29,box19),(174,box23),(116,box337),(58,box338),(145,box333),(29,box20),(29,box339)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask45 pos45 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos45 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq45 checked49
private noncomputable def box340 : List (Fin 29) := [0,6,10,12,15,25,27]
private noncomputable def pos50 := box340 :: pos48
private noncomputable def neg50 := box340 :: neg47
private noncomputable def mask50 := fullMask 1 box340 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box340 ||| a) eq48
private noncomputable def box341 : List (Fin 29) := [2,4,9,16,17,22,25]
private noncomputable def pos51 := box341 :: pos48
private noncomputable def neg51 := box341 :: neg50
private noncomputable def mask51 := fullMask 1 box341 ||| mask48
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box341 ||| a) eq48
private noncomputable def box342 : List (Fin 29) := [3,7,12,16,18,22,24]
private noncomputable def box343 : List (Fin 29) := [2,7,11,12,18,24,27]
private noncomputable def box344 : List (Fin 29) := [3,6,7,13,19,24,28]
private noncomputable def box345 : List (Fin 29) := [2,7,11,13,18,21,28]
private noncomputable def box346 : List (Fin 29) := [1,7,12,17,19,21,28]
private noncomputable def box347 : List (Fin 29) := [2,7,12,15,19,21,26]
private noncomputable def box348 : List (Fin 29) := [1,7,13,16,19,22,27]
private noncomputable def box349 : List (Fin 29) := [2,6,11,14,19,22,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(580,box21),(1247,box341),(203,box20),(696,box333),(377,box23),(145,box19),(261,box340),(116,box342),(29,box343),(116,box344),(87,box345),(29,box346),(29,box347),(29,box348),(116,box349)] [(696,box68)] 812
private theorem checked52 : leaf52.checkCount tally 6 376740 mask48 pos48 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos48 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq48 checked52
private noncomputable def box350 : List (Fin 29) := [1,3,5,16,19,22,28]
private noncomputable def pos53 := box350 :: pos51
private noncomputable def neg53 := box350 :: neg50
private noncomputable def mask53 := fullMask 1 box350 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box350 ||| a) eq51
private noncomputable def box351 : List (Fin 29) := [4,9,10,14,18,21,24]
private noncomputable def box352 : List (Fin 29) := [2,9,12,17,18,21,25]
private noncomputable def box353 : List (Fin 29) := [2,7,13,15,18,24,25]
private noncomputable def box354 : List (Fin 29) := [6,8,11,14,16,20,24]
private noncomputable def box355 : List (Fin 29) := [2,8,9,13,20,24,26]
private noncomputable def box356 : List (Fin 29) := [2,8,11,13,18,23,26]
private noncomputable def box357 : List (Fin 29) := [2,7,11,13,17,23,27]
private noncomputable def box358 : List (Fin 29) := [2,9,12,15,17,21,26]
private noncomputable def box359 : List (Fin 29) := [4,7,10,13,18,20,26]
private noncomputable def box360 : List (Fin 29) := [4,7,9,14,17,21,26]
private noncomputable def box361 : List (Fin 29) := [4,8,11,14,17,21,24]
private noncomputable def box362 : List (Fin 29) := [4,10,11,14,17,20,24]
private noncomputable def box363 : List (Fin 29) := [4,7,11,13,18,23,24]
private noncomputable def box364 : List (Fin 29) := [2,7,9,13,21,24,26]
private noncomputable def box365 : List (Fin 29) := [2,8,10,15,20,23,25]
private noncomputable def box366 : List (Fin 29) := [6,9,11,13,15,20,25]
private noncomputable def box367 : List (Fin 29) := [2,7,11,14,18,23,26]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(348,box351),(3248,box350),(841,box352),(29,box353),(1885,box340),(116,box354),(522,box355),(899,box333),(348,box356),(464,box357),(58,box20),(58,box358),(638,box359),(783,box360),(812,box361),(174,box362),(493,box363),(406,box19),(348,box364),(145,box365),(348,box366),(493,box367)] [] 3248
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box368 : List (Fin 29) := [4,5,10,12,15,19,24]
private noncomputable def pos55 := box368 :: pos53
private noncomputable def neg55 := box368 :: neg50
private noncomputable def mask55 := fullMask 1 box368 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box368 ||| a) eq53
private noncomputable def box369 : List (Fin 29) := [2,5,9,13,21,24,27]
private noncomputable def box370 : List (Fin 29) := [2,4,13,18,21,22,27]
private noncomputable def box371 : List (Fin 29) := [1,9,14,16,17,23,26]
private noncomputable def box372 : List (Fin 29) := [2,8,13,15,17,23,25]
private noncomputable def box373 : List (Fin 29) := [2,10,12,15,17,22,25]
private noncomputable def box374 : List (Fin 29) := [1,7,13,15,17,22,28]
private noncomputable def box375 : List (Fin 29) := [3,6,13,16,17,22,25]
private noncomputable def box376 : List (Fin 29) := [3,7,11,14,17,22,25]
private noncomputable def box377 : List (Fin 29) := [3,7,14,16,17,20,25]
private noncomputable def box378 : List (Fin 29) := [1,7,13,16,18,22,27]
private noncomputable def box379 : List (Fin 29) := [2,7,9,15,18,21,28]
private noncomputable def box380 : List (Fin 29) := [2,9,12,16,18,21,25]
private noncomputable def box381 : List (Fin 29) := [2,7,13,16,18,22,25]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(29,box369),(2581,box21),(319,box170),(29,box370),(3016,box368),(2552,box333),(464,box371),(29,box372),(29,box373),(377,box374),(174,box375),(145,box376),(145,box377),(116,box378),(87,box379),(348,box380),(2175,box381)] [] 3045
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box382 : List (Fin 29) := [1,4,9,11,14,23,28]
private noncomputable def pos57 := box382 :: pos55
private noncomputable def neg57 := box382 :: neg50
private noncomputable def mask57 := fullMask 1 box382 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box382 ||| a) eq55
private noncomputable def box383 : List (Fin 29) := [2,5,10,16,19,22,27]
private noncomputable def box384 : List (Fin 29) := [3,7,12,15,18,21,24]
private noncomputable def box385 : List (Fin 29) := [3,6,8,16,19,22,26]
private noncomputable def box386 : List (Fin 29) := [2,7,13,17,18,21,25]
private noncomputable def box387 : List (Fin 29) := [2,7,12,17,18,20,26]
private noncomputable def box388 : List (Fin 29) := [3,5,13,17,20,21,25]
private noncomputable def box389 : List (Fin 29) := [3,8,12,15,18,20,24]
private noncomputable def box390 : List (Fin 29) := [3,7,12,13,19,21,25]
private noncomputable def box391 : List (Fin 29) := [2,7,10,17,20,22,25]
private noncomputable def box392 : List (Fin 29) := [5,7,10,12,18,21,25]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(29,box340),(203,box382),(29,box20),(58,box23),(87,box383),(29,box384),(87,box385),(58,box386),(29,box387),(87,box333),(29,box388),(29,box389),(29,box390),(29,box391),(29,box392)] [] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box393 : List (Fin 29) := [1,8,10,14,17,20,23]
private noncomputable def pos59 := box393 :: pos57
private noncomputable def neg59 := box393 :: neg50
private noncomputable def mask59 := fullMask 1 box393 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box393 ||| a) eq57
private noncomputable def box394 : List (Fin 29) := [4,6,7,12,18,24,27]
private noncomputable def box395 : List (Fin 29) := [4,5,12,16,19,21,25]
private noncomputable def box396 : List (Fin 29) := [4,5,12,15,18,22,25]
private noncomputable def box397 : List (Fin 29) := [3,5,12,16,20,21,25]
private noncomputable def box398 : List (Fin 29) := [3,6,7,13,19,22,28]
private noncomputable def box399 : List (Fin 29) := [3,7,9,12,18,22,26]
private noncomputable def box400 : List (Fin 29) := [2,7,13,16,18,21,25]
private noncomputable def box401 : List (Fin 29) := [2,7,11,13,18,22,26]
private noncomputable def box402 : List (Fin 29) := [2,5,7,14,19,24,28]
private noncomputable def box403 : List (Fin 29) := [2,6,9,16,21,22,26]
private noncomputable def box404 : List (Fin 29) := [2,5,9,16,20,22,27]
private noncomputable def box405 : List (Fin 29) := [4,6,9,13,18,24,25]
private noncomputable def box406 : List (Fin 29) := [3,4,7,16,19,24,28]
private noncomputable def box407 : List (Fin 29) := [4,7,9,12,19,22,25]
private noncomputable def box408 : List (Fin 29) := [3,6,9,13,18,21,27]
private noncomputable def box409 : List (Fin 29) := [2,4,12,16,18,24,27]
private noncomputable def box410 : List (Fin 29) := [2,5,6,18,19,25,28]
private noncomputable def box411 : List (Fin 29) := [2,4,13,16,19,24,26]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(290,box21),(58,box394),(145,box23),(812,box393),(58,box395),(174,box396),(29,box397),(145,box398),(29,box399),(29,box400),(145,box401),(145,box402),(29,box403),(232,box404),(377,box340),(58,box405),(203,box406),(58,box407),(116,box408),(29,box409),(29,box410),(174,box411)] [] 812
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box412 : List (Fin 29) := [3,4,9,10,16,21,28]
private noncomputable def pos61 := box412 :: pos59
private noncomputable def neg61 := box412 :: neg50
private noncomputable def mask61 := fullMask 1 box412 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box412 ||| a) eq59
private noncomputable def box413 : List (Fin 29) := [2,5,13,17,18,23,25]
private noncomputable def box414 : List (Fin 29) := [2,7,11,14,19,22,25]
private noncomputable def box415 : List (Fin 29) := [1,7,12,18,20,22,25]
private noncomputable def box416 : List (Fin 29) := [2,7,11,12,19,22,26]
private noncomputable def box417 : List (Fin 29) := [2,7,11,16,18,19,27]
private noncomputable def box418 : List (Fin 29) := [2,8,12,17,18,21,24]
private noncomputable def box419 : List (Fin 29) := [3,6,11,13,18,22,25]
private noncomputable def box420 : List (Fin 29) := [1,5,11,14,19,24,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(145,box333),(29,box340),(145,box23),(203,box412),(29,box413),(58,box414),(58,box415),(58,box416),(29,box417),(29,box418),(29,box19),(29,box419),(29,box420)] [(29,box13)] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box421 : List (Fin 29) := [1,3,12,16,18,22,28]
private noncomputable def pos63 := box421 :: pos61
private noncomputable def neg63 := box421 :: neg50
private noncomputable def mask63 := fullMask 1 box421 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box421 ||| a) eq61
private noncomputable def box422 : List (Fin 29) := [1,4,7,18,21,24,28]
private noncomputable def box423 : List (Fin 29) := [1,4,8,15,21,24,28]
private noncomputable def box424 : List (Fin 29) := [2,5,13,15,19,22,25]
private noncomputable def box425 : List (Fin 29) := [2,5,7,12,21,24,27]
private noncomputable def box426 : List (Fin 29) := [2,5,9,16,20,22,26]
private noncomputable def box427 : List (Fin 29) := [1,6,9,13,18,23,28]
private noncomputable def box428 : List (Fin 29) := [4,7,11,13,17,19,25]
private noncomputable def box429 : List (Fin 29) := [2,5,8,17,19,23,26]
private noncomputable def box430 : List (Fin 29) := [2,5,10,13,19,23,26]
private noncomputable def box431 : List (Fin 29) := [4,8,10,13,18,21,23]
private noncomputable def box432 : List (Fin 29) := [1,5,9,16,21,24,26]
private noncomputable def box433 : List (Fin 29) := [2,8,11,14,19,22,24]
private noncomputable def box434 : List (Fin 29) := [2,9,11,14,18,22,24]
private noncomputable def box435 : List (Fin 29) := [4,7,11,15,17,19,24]
private noncomputable def box436 : List (Fin 29) := [1,5,11,15,18,23,27]
private noncomputable def box437 : List (Fin 29) := [2,7,9,13,16,21,28]
private noncomputable def box438 : List (Fin 29) := [5,7,9,14,18,21,23]
private noncomputable def box439 : List (Fin 29) := [4,6,11,14,18,21,24]
private noncomputable def box440 : List (Fin 29) := [4,7,9,14,17,20,25]
private noncomputable def box441 : List (Fin 29) := [2,6,9,13,19,21,27]
private noncomputable def box442 : List (Fin 29) := [3,7,11,14,17,21,24]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(29,box422),(174,box423),(783,box421),(754,box340),(290,box21),(87,box424),(58,box425),(348,box426),(116,box427),(145,box428),(145,box429),(377,box430),(290,box431),(232,box432),(348,box333),(174,box433),(29,box23),(29,box434),(319,box435),(87,box436),(29,box437),(58,box438),(29,box439),(435,box440),(174,box441),(348,box442)] [] 1421
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box443 : List (Fin 29) := [1,7,12,14,19,20,26]
private noncomputable def box444 : List (Fin 29) := [1,7,11,17,18,22,25]
private noncomputable def box445 : List (Fin 29) := [1,7,11,15,21,22,24]
private noncomputable def box446 : List (Fin 29) := [2,3,5,18,19,26,28]
private noncomputable def box447 : List (Fin 29) := [2,7,9,14,17,20,26]
private noncomputable def box448 : List (Fin 29) := [0,6,11,14,20,22,28]
private noncomputable def box449 : List (Fin 29) := [0,6,12,16,19,24,26]
private noncomputable def box450 : List (Fin 29) := [0,6,13,14,17,23,28]
private noncomputable def box451 : List (Fin 29) := [5,6,10,13,18,21,22]
private noncomputable def box452 : List (Fin 29) := [4,5,6,9,21,23,28]
private noncomputable def box453 : List (Fin 29) := [2,4,10,16,21,23,25]
private noncomputable def box454 : List (Fin 29) := [3,4,7,17,20,24,25]
private noncomputable def box455 : List (Fin 29) := [3,4,10,17,20,23,24]
private noncomputable def box456 : List (Fin 29) := [3,4,5,15,23,24,27]
private noncomputable def box457 : List (Fin 29) := [1,5,8,10,20,26,27]
private noncomputable def box458 : List (Fin 29) := [1,3,9,13,20,25,28]
private noncomputable def box459 : List (Fin 29) := [1,5,8,9,20,25,28]
private noncomputable def box460 : List (Fin 29) := [4,8,11,13,16,19,22]
private noncomputable def box461 : List (Fin 29) := [4,8,11,15,16,18,22]
private noncomputable def box462 : List (Fin 29) := [2,9,11,14,18,19,24]
private noncomputable def box463 : List (Fin 29) := [3,8,13,15,16,18,23]
private noncomputable def box464 : List (Fin 29) := [2,9,12,16,17,19,23]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(17255,box443),(12789,box444),(16791,box445),(10353,box446),(29464,box447),(2378,box448),(1537,box449),(25114,box450),(17371,box451),(1856,box452),(11948,box453),(3074,box454),(6844,box455),(25607,box456),(12093,box457),(8352,box458),(31117,box340),(12093,box459),(19227,box21),(22620,box460),(7424,box461),(25520,box462),(5916,box463),(2088,box464)] [] 79373
private theorem checked65 : leaf65.checkCount tally 6 376740 mask63 pos63 neg50 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq63 checked65
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg50 := SignCertificate.splitExcludes box421 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg50 := SignCertificate.splitExcludes box412 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg50 := SignCertificate.splitExcludes box393 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg50 := SignCertificate.splitExcludes box382 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg50 := SignCertificate.splitExcludes box368 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg50 := SignCertificate.splitExcludes box350 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.splitExcludes box341 (by decide) ok53 ok52
private noncomputable def box465 : List (Fin 29) := [2,5,7,15,17,22,25]
private noncomputable def pos66 := box465 :: pos50
private noncomputable def neg66 := box465 :: neg47
private noncomputable def mask66 := fullMask 1 box465 ||| mask50
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box465 ||| a) eq50
private noncomputable def box466 : List (Fin 29) := [4,8,10,14,17,23,24]
private noncomputable def box467 : List (Fin 29) := [4,9,13,14,17,21,23]
private noncomputable def box468 : List (Fin 29) := [3,4,9,14,19,23,28]
private noncomputable def box469 : List (Fin 29) := [3,4,11,14,19,24,27]
private noncomputable def box470 : List (Fin 29) := [4,6,10,13,17,21,27]
private noncomputable def box471 : List (Fin 29) := [1,6,12,14,18,24,28]
private noncomputable def box472 : List (Fin 29) := [1,4,14,16,19,24,28]
private noncomputable def box473 : List (Fin 29) := [4,8,10,14,16,19,27]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(638,box21),(29,box23),(1073,box465),(58,box466),(29,box467),(116,box468),(174,box469),(203,box470),(464,box20),(406,box19),(29,box471),(290,box333),(29,box472),(87,box473)] [(261,box68)] 812
private theorem checked67 : leaf67.checkCount tally 6 376740 mask50 pos50 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos50 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq50 checked67
private noncomputable def box474 : List (Fin 29) := [4,7,10,12,16,18,22]
private noncomputable def pos68 := box474 :: pos66
private noncomputable def neg68 := box474 :: neg47
private noncomputable def mask68 := fullMask 1 box474 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box474 ||| a) eq66
private noncomputable def box475 : List (Fin 29) := [2,5,10,13,19,25,27]
private noncomputable def box476 : List (Fin 29) := [1,6,9,13,21,24,28]
private noncomputable def box477 : List (Fin 29) := [2,6,9,13,19,24,27]
private noncomputable def box478 : List (Fin 29) := [2,3,11,16,19,25,28]
private noncomputable def box479 : List (Fin 29) := [2,5,13,16,21,23,25]
private noncomputable def box480 : List (Fin 29) := [2,5,14,17,19,24,25]
private noncomputable def box481 : List (Fin 29) := [2,3,11,14,21,25,28]
private noncomputable def box482 : List (Fin 29) := [3,5,9,13,19,21,28]
private noncomputable def box483 : List (Fin 29) := [2,9,13,14,19,21,25]
private noncomputable def box484 : List (Fin 29) := [2,6,13,17,19,22,25]
private noncomputable def box485 : List (Fin 29) := [2,5,10,11,19,25,28]
private noncomputable def box486 : List (Fin 29) := [3,6,11,15,17,24,25]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(29,box475),(29,box476),(725,box21),(1015,box474),(87,box19),(87,box477),(377,box23),(812,box333),(58,box478),(87,box479),(406,box480),(87,box481),(87,box482),(203,box483),(29,box484),(29,box485),(58,box486)] [] 1015
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box487 : List (Fin 29) := [2,6,9,10,16,19,27]
private noncomputable def pos70 := box487 :: pos68
private noncomputable def neg70 := box487 :: neg47
private noncomputable def mask70 := fullMask 1 box487 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box487 ||| a) eq68
private noncomputable def box488 : List (Fin 29) := [1,5,11,18,21,23,26]
private noncomputable def box489 : List (Fin 29) := [1,5,13,14,18,23,28]
private noncomputable def box490 : List (Fin 29) := [3,7,13,16,18,22,23]
private noncomputable def box491 : List (Fin 29) := [4,7,13,14,19,21,23]
private noncomputable def box492 : List (Fin 29) := [3,7,12,14,17,21,25]
private noncomputable def box493 : List (Fin 29) := [4,7,11,13,16,22,25]
private noncomputable def box494 : List (Fin 29) := [1,4,8,14,22,25,28]
private noncomputable def box495 : List (Fin 29) := [1,4,8,16,22,24,28]
private noncomputable def box496 : List (Fin 29) := [4,5,13,14,18,22,25]
private noncomputable def box497 : List (Fin 29) := [1,4,11,18,21,22,28]
private noncomputable def box498 : List (Fin 29) := [3,5,7,12,19,23,28]
private noncomputable def box499 : List (Fin 29) := [1,4,11,15,20,23,28]
private noncomputable def box500 : List (Fin 29) := [4,5,7,13,18,23,28]
private noncomputable def box501 : List (Fin 29) := [1,7,12,16,21,23,25]
private noncomputable def box502 : List (Fin 29) := [4,7,11,14,20,22,23]
private noncomputable def box503 : List (Fin 29) := [1,5,7,15,21,25,28]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(2233,box487),(174,box488),(29,box489),(928,box21),(203,box490),(1131,box23),(928,box19),(29,box491),(986,box492),(145,box493),(203,box494),(174,box495),(609,box496),(522,box497),(116,box498),(87,box499),(87,box500),(203,box501),(377,box502),(87,box503)] [] 2233
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box504 : List (Fin 29) := [1,3,6,13,20,22,28]
private noncomputable def pos72 := box504 :: pos70
private noncomputable def neg72 := box504 :: neg47
private noncomputable def mask72 := fullMask 1 box504 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box504 ||| a) eq70
private noncomputable def box505 : List (Fin 29) := [2,4,9,16,19,24,27]
private noncomputable def box506 : List (Fin 29) := [1,5,10,16,19,24,27]
private noncomputable def box507 : List (Fin 29) := [2,7,11,14,17,21,27]
private noncomputable def box508 : List (Fin 29) := [4,7,11,15,16,19,26]
private noncomputable def box509 : List (Fin 29) := [4,7,9,11,16,25,26]
private noncomputable def box510 : List (Fin 29) := [4,8,9,16,17,19,26]
private noncomputable def box511 : List (Fin 29) := [5,9,10,12,16,19,26]
private noncomputable def box512 : List (Fin 29) := [4,7,10,12,17,23,25]
private noncomputable def box513 : List (Fin 29) := [4,8,9,11,18,24,25]
private noncomputable def box514 : List (Fin 29) := [2,7,9,16,18,21,27]
private noncomputable def box515 : List (Fin 29) := [2,8,10,14,18,23,25]
private noncomputable def box516 : List (Fin 29) := [5,7,11,15,16,19,25]
private noncomputable def box517 : List (Fin 29) := [2,7,11,16,19,21,25]
private noncomputable def box518 : List (Fin 29) := [4,8,11,12,17,21,25]
private noncomputable def box519 : List (Fin 29) := [4,8,10,11,18,23,25]
private noncomputable def box520 : List (Fin 29) := [4,6,9,11,18,22,27]
private noncomputable def box521 : List (Fin 29) := [4,5,9,11,19,23,27]
private noncomputable def box522 : List (Fin 29) := [4,7,10,12,15,21,27]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(116,box505),(87,box506),(87,box21),(348,box19),(1131,box504),(145,box507),(638,box23),(29,box508),(87,box509),(29,box510),(203,box511),(174,box512),(145,box20),(29,box513),(464,box514),(377,box515),(87,box516),(116,box517),(232,box518),(116,box519),(87,box520),(203,box521),(116,box522)] [] 1218
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box523 : List (Fin 29) := [1,10,13,15,16,18,24]
private noncomputable def pos74 := box523 :: pos72
private noncomputable def neg74 := box523 :: neg47
private noncomputable def mask74 := fullMask 1 box523 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box523 ||| a) eq72
private noncomputable def box524 : List (Fin 29) := [5,6,10,12,17,22,25]
private noncomputable def box525 : List (Fin 29) := [4,6,7,11,17,23,28]
private noncomputable def box526 : List (Fin 29) := [4,5,7,11,18,23,28]
private noncomputable def box527 : List (Fin 29) := [2,5,9,16,17,22,28]
private noncomputable def box528 : List (Fin 29) := [1,7,12,15,17,22,27]
private noncomputable def box529 : List (Fin 29) := [4,5,9,16,18,22,25]
private noncomputable def box530 : List (Fin 29) := [1,4,9,16,21,25,27]
private noncomputable def box531 : List (Fin 29) := [4,5,8,12,17,23,27]
private noncomputable def box532 : List (Fin 29) := [2,4,9,17,21,23,26]
private noncomputable def box533 : List (Fin 29) := [4,5,9,13,19,23,25]
private noncomputable def box534 : List (Fin 29) := [2,6,12,14,19,22,25]
private noncomputable def box535 : List (Fin 29) := [3,5,7,12,19,24,27]
private noncomputable def box536 : List (Fin 29) := [4,7,9,12,19,21,25]
private noncomputable def box537 : List (Fin 29) := [2,6,9,14,19,22,27]
private noncomputable def box538 : List (Fin 29) := [2,6,11,14,17,22,27]
private noncomputable def box539 : List (Fin 29) := [2,5,11,13,19,22,27]
private noncomputable def box540 : List (Fin 29) := [4,5,11,14,19,22,24]
private noncomputable def box541 : List (Fin 29) := [2,5,7,17,21,23,27]
private noncomputable def box542 : List (Fin 29) := [4,5,7,14,17,24,27]
private noncomputable def box543 : List (Fin 29) := [3,6,7,14,17,22,28]
private noncomputable def box544 : List (Fin 29) := [4,6,9,13,17,21,26]
private noncomputable def box545 : List (Fin 29) := [4,5,9,12,15,22,28]
private noncomputable def box546 : List (Fin 29) := [3,5,10,15,17,22,26]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(4495,box21),(1769,box333),(319,box524),(174,box525),(87,box526),(58,box527),(116,box528),(4959,box523),(638,box529),(29,box530),(580,box531),(667,box532),(348,box533),(2117,box534),(116,box535),(2233,box536),(232,box537),(290,box538),(261,box539),(377,box540),(2059,box541),(232,box542),(667,box543),(116,box544),(203,box545),(406,box546)] [] 5684
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box547 : List (Fin 29) := [1,9,10,13,20,21,27]
private noncomputable def box548 : List (Fin 29) := [2,8,11,13,16,21,26]
private noncomputable def box549 : List (Fin 29) := [3,5,12,15,17,22,24]
private noncomputable def box550 : List (Fin 29) := [2,5,12,17,18,21,25]
private noncomputable def box551 : List (Fin 29) := [4,5,9,12,18,23,25]
private noncomputable def box552 : List (Fin 29) := [3,7,8,10,19,22,27]
private noncomputable def box553 : List (Fin 29) := [3,7,8,11,18,22,26]
private noncomputable def box554 : List (Fin 29) := [3,6,12,14,16,19,26]
private noncomputable def box555 : List (Fin 29) := [1,4,9,15,19,26,27]
private noncomputable def box556 : List (Fin 29) := [4,6,11,12,18,19,26]
private noncomputable def box557 : List (Fin 29) := [4,6,10,15,17,19,25]
private noncomputable def box558 : List (Fin 29) := [3,4,10,15,19,21,26]
private noncomputable def box559 : List (Fin 29) := [1,4,13,16,19,22,27]
private noncomputable def box560 : List (Fin 29) := [2,5,10,12,18,21,28]
private noncomputable def box561 : List (Fin 29) := [3,5,10,13,16,19,28]
private noncomputable def box562 : List (Fin 29) := [1,5,10,14,16,24,28]
private noncomputable def box563 : List (Fin 29) := [2,7,9,14,18,23,25]
private noncomputable def box564 : List (Fin 29) := [2,7,11,13,17,23,25]
private noncomputable def box565 : List (Fin 29) := [2,7,12,15,18,21,24]
private noncomputable def box566 : List (Fin 29) := [5,6,9,11,17,22,25]
private noncomputable def box567 : List (Fin 29) := [2,6,9,13,17,24,26]
private noncomputable def box568 : List (Fin 29) := [1,6,9,13,17,23,28]
private noncomputable def box569 : List (Fin 29) := [4,6,9,13,16,22,25]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(4669,box547),(3364,box548),(10498,box549),(464,box550),(3654,box551),(899,box552),(406,box553),(17893,box333),(21895,box21),(1102,box554),(2552,box555),(1218,box556),(9164,box557),(8439,box558),(18444,box559),(2552,box560),(1218,box561),(12847,box562),(12615,box563),(4350,box564),(4669,box20),(20300,box565),(13224,box566),(812,box567),(5945,box568),(986,box569)] [] 44457
private theorem checked76 : leaf76.checkCount tally 6 376740 mask74 pos74 neg47 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq74 checked76
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg47 := SignCertificate.splitExcludes box523 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg47 := SignCertificate.splitExcludes box504 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg47 := SignCertificate.splitExcludes box487 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg47 := SignCertificate.splitExcludes box474 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos50 neg47 := SignCertificate.splitExcludes box465 (by decide) ok68 ok67
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg47 := SignCertificate.splitExcludes box340 (by decide) ok66 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.splitExcludes box334 (by decide) ok50 ok49
private noncomputable def box570 : List (Fin 29) := [3,4,7,9,11,21,28]
private noncomputable def pos77 := box570 :: pos47
private noncomputable def neg77 := box570 :: neg0
private noncomputable def mask77 := fullMask 1 box570 ||| mask47
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box570 ||| a) eq47
private noncomputable def box571 : List (Fin 29) := [2,6,10,13,20,23,27]
private noncomputable def box572 : List (Fin 29) := [1,6,13,16,20,23,27]
private noncomputable def box573 : List (Fin 29) := [2,6,14,16,20,22,25]
private noncomputable def box574 : List (Fin 29) := [2,8,10,17,20,22,25]
private noncomputable def box575 : List (Fin 29) := [2,6,10,15,19,22,27]
private noncomputable def box576 : List (Fin 29) := [2,8,11,15,18,20,27]
private noncomputable def box577 : List (Fin 29) := [5,6,9,14,18,20,27]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(29,box571),(29,box572),(203,box570),(58,box20),(145,box19),(174,box23),(58,box573),(29,box574),(58,box575),(29,box576),(29,box577)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask47 pos47 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos47 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq47 checked78
private noncomputable def box578 : List (Fin 29) := [5,7,9,10,13,18,21]
private noncomputable def pos79 := box578 :: pos77
private noncomputable def neg79 := box578 :: neg0
private noncomputable def mask79 := fullMask 1 box578 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box578 ||| a) eq77
private noncomputable def box579 : List (Fin 29) := [3,10,14,16,18,20,23]
private noncomputable def box580 : List (Fin 29) := [1,11,14,15,20,23,25]
private noncomputable def box581 : List (Fin 29) := [3,4,14,17,22,23,25]
private noncomputable def box582 : List (Fin 29) := [2,4,12,16,19,22,28]
private noncomputable def box583 : List (Fin 29) := [1,4,14,17,22,24,27]
private noncomputable def box584 : List (Fin 29) := [3,4,9,14,20,25,27]
private noncomputable def box585 : List (Fin 29) := [2,6,12,16,19,23,25]
private noncomputable def box586 : List (Fin 29) := [2,4,11,15,19,25,27]
private noncomputable def box587 : List (Fin 29) := [3,6,12,15,16,21,27]
private noncomputable def box588 : List (Fin 29) := [3,7,12,15,16,23,25]
private noncomputable def box589 : List (Fin 29) := [2,4,14,16,21,22,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(1682,box21),(58,box579),(145,box580),(174,box581),(348,box582),(1972,box578),(377,box19),(841,box23),(1015,box583),(29,box584),(1218,box585),(203,box586),(29,box587),(58,box588),(261,box589)] [] 2030
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box590 : List (Fin 29) := [2,6,10,14,18,19,22]
private noncomputable def pos81 := box590 :: pos79
private noncomputable def neg81 := box590 :: neg0
private noncomputable def mask81 := fullMask 1 box590 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box590 ||| a) eq79
private noncomputable def box591 : List (Fin 29) := [4,9,12,13,16,20,25]
private noncomputable def box592 : List (Fin 29) := [4,7,9,11,16,24,27]
private noncomputable def box593 : List (Fin 29) := [3,7,11,12,16,22,27]
private noncomputable def box594 : List (Fin 29) := [4,6,12,13,17,23,25]
private noncomputable def box595 : List (Fin 29) := [4,7,9,13,20,22,25]
private noncomputable def box596 : List (Fin 29) := [4,5,9,16,20,23,25]
private noncomputable def box597 : List (Fin 29) := [4,7,9,12,16,21,28]
private noncomputable def box598 : List (Fin 29) := [4,7,9,15,19,21,25]
private noncomputable def box599 : List (Fin 29) := [1,7,12,16,17,25,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(522,box21),(145,box19),(609,box590),(29,box591),(406,box23),(58,box592),(87,box593),(58,box594),(116,box595),(203,box596),(87,box597),(58,box598),(145,box599)] [] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box600 : List (Fin 29) := [1,3,5,10,18,25,28]
private noncomputable def pos83 := box600 :: pos81
private noncomputable def neg83 := box600 :: neg0
private noncomputable def mask83 := fullMask 1 box600 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box600 ||| a) eq81
private noncomputable def box601 : List (Fin 29) := [6,7,12,14,16,21,24]
private noncomputable def box602 : List (Fin 29) := [2,7,12,13,17,22,27]
private noncomputable def box603 : List (Fin 29) := [4,6,9,15,16,21,27]
private noncomputable def box604 : List (Fin 29) := [4,9,13,15,17,20,23]
private noncomputable def box605 : List (Fin 29) := [2,6,9,16,19,22,27]
private noncomputable def box606 : List (Fin 29) := [2,7,9,14,20,23,26]
private noncomputable def box607 : List (Fin 29) := [6,8,13,14,16,21,23]
private noncomputable def box608 : List (Fin 29) := [2,6,11,14,18,22,27]
private noncomputable def box609 : List (Fin 29) := [2,6,11,15,17,22,27]
private noncomputable def box610 : List (Fin 29) := [2,8,13,16,17,20,26]
private noncomputable def box611 : List (Fin 29) := [4,8,10,13,16,20,26]
private noncomputable def box612 : List (Fin 29) := [4,7,11,15,16,21,25]
private noncomputable def box613 : List (Fin 29) := [4,7,11,13,19,22,24]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(58,box601),(841,box19),(551,box360),(1015,box600),(203,box20),(174,box602),(87,box603),(87,box604),(290,box605),(58,box606),(29,box607),(319,box608),(203,box609),(29,box610),(116,box611),(29,box23),(87,box612),(87,box613)] [(58,box68)] 1015
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box614 : List (Fin 29) := [2,7,11,14,15,18,23]
private noncomputable def pos85 := box614 :: pos83
private noncomputable def neg85 := box614 :: neg0
private noncomputable def mask85 := fullMask 1 box614 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box614 ||| a) eq83
private noncomputable def box615 : List (Fin 29) := [4,5,10,13,20,24,25]
private noncomputable def box616 : List (Fin 29) := [4,6,9,13,21,22,25]
private noncomputable def box617 : List (Fin 29) := [1,5,10,17,21,22,28]
private noncomputable def box618 : List (Fin 29) := [1,5,13,17,21,22,27]
private noncomputable def box619 : List (Fin 29) := [1,6,10,16,19,24,27]
private noncomputable def box620 : List (Fin 29) := [4,5,9,16,19,23,25]
private noncomputable def box621 : List (Fin 29) := [4,6,9,16,19,21,25]
private noncomputable def box622 : List (Fin 29) := [3,5,10,12,17,24,27]
private noncomputable def box623 : List (Fin 29) := [1,8,10,17,19,22,27]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(174,box21),(203,box614),(29,box615),(87,box616),(29,box617),(29,box618),(58,box619),(29,box620),(58,box621),(29,box622),(58,box623),(58,box23)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box624 : List (Fin 29) := [2,6,9,11,17,21,25]
private noncomputable def pos87 := box624 :: pos85
private noncomputable def neg87 := box624 :: neg0
private noncomputable def mask87 := fullMask 1 box624 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box624 ||| a) eq85
private noncomputable def box625 : List (Fin 29) := [4,7,9,13,15,21,27]
private noncomputable def box626 : List (Fin 29) := [4,7,10,15,18,21,24]
private noncomputable def box627 : List (Fin 29) := [1,5,13,16,19,23,27]
private noncomputable def box628 : List (Fin 29) := [1,4,13,16,20,24,27]
private noncomputable def box629 : List (Fin 29) := [3,4,10,14,18,22,28]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(174,box21),(29,box625),(261,box624),(116,box626),(29,box19),(174,box627),(29,box628),(29,box20),(29,box23),(29,box629)] [(58,box68)] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box630 : List (Fin 29) := [1,6,7,14,16,23,27]
private noncomputable def pos89 := box630 :: pos87
private noncomputable def neg89 := box630 :: neg0
private noncomputable def mask89 := fullMask 1 box630 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box630 ||| a) eq87
private noncomputable def box631 : List (Fin 29) := [4,9,13,14,18,21,22]
private noncomputable def box632 : List (Fin 29) := [3,5,12,15,18,22,25]
private noncomputable def box633 : List (Fin 29) := [3,5,11,14,18,24,25]
private noncomputable def box634 : List (Fin 29) := [2,5,10,12,19,22,28]
private noncomputable def box635 : List (Fin 29) := [2,5,12,17,20,22,25]
private noncomputable def box636 : List (Fin 29) := [2,5,10,13,18,22,28]
private noncomputable def box637 : List (Fin 29) := [2,4,10,17,20,22,27]
private noncomputable def box638 : List (Fin 29) := [4,9,11,13,17,19,25]
private noncomputable def box639 : List (Fin 29) := [4,8,9,15,18,21,24]
private noncomputable def box640 : List (Fin 29) := [4,6,10,15,19,21,24]
private noncomputable def box641 : List (Fin 29) := [3,8,11,15,18,20,24]
private noncomputable def box642 : List (Fin 29) := [3,8,10,13,18,21,25]
private noncomputable def box643 : List (Fin 29) := [3,5,9,13,18,22,27]
private noncomputable def box644 : List (Fin 29) := [4,9,10,14,17,19,25]
private noncomputable def box645 : List (Fin 29) := [2,9,12,14,19,21,25]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(1914,box19),(1073,box23),(5249,box21),(7308,box630),(116,box631),(58,box632),(58,box633),(116,box634),(3161,box635),(1943,box636),(1015,box637),(1624,box638),(986,box20),(1972,box639),(1914,box640),(377,box641),(667,box642),(899,box643),(667,box644),(1073,box645)] [(1914,box333)] 7308
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box646 : List (Fin 29) := [4,7,10,12,15,17,24]
private noncomputable def pos91 := box646 :: pos89
private noncomputable def neg91 := box646 :: neg0
private noncomputable def mask91 : Nat := unionDigits% 29 1 1 mask47 [3,4,7,9,11,21,28] [5,7,9,10,13,18,21] [2,6,10,14,18,19,22] [1,3,5,10,18,25,28] [2,7,11,14,15,18,23] [2,6,9,11,17,21,25] [1,6,7,14,16,23,27] [4,7,10,12,15,17,24]
private theorem cached91 : fullMask 1 box646 ||| mask89 = mask91 := by decide +kernel
private theorem eq91 : fullUnion 1 pos91 = mask91 := (congrArg (fun a => fullMask 1 box646 ||| a) eq89).trans cached91
private noncomputable def box647 : List (Fin 29) := [1,5,9,14,18,25,28]
private noncomputable def box648 : List (Fin 29) := [1,5,9,18,21,23,27]
private noncomputable def box649 : List (Fin 29) := [2,6,8,13,19,22,28]
private noncomputable def box650 : List (Fin 29) := [2,5,13,14,21,23,25]
private noncomputable def box651 : List (Fin 29) := [3,6,13,16,19,21,23]
private noncomputable def box652 : List (Fin 29) := [3,5,11,14,19,22,25]
private noncomputable def box653 : List (Fin 29) := [1,6,11,13,19,25,27]
private noncomputable def box654 : List (Fin 29) := [2,6,9,14,18,23,27]
private noncomputable def box655 : List (Fin 29) := [2,6,11,14,18,21,27]
private noncomputable def box656 : List (Fin 29) := [1,7,13,16,20,22,25]
private noncomputable def box657 : List (Fin 29) := [1,4,14,17,20,22,27]
private noncomputable def box658 : List (Fin 29) := [2,4,13,17,21,22,25]
private noncomputable def box659 : List (Fin 29) := [1,6,10,16,21,22,27]
private noncomputable def box660 : List (Fin 29) := [2,5,13,16,19,22,25]
private noncomputable def box661 : List (Fin 29) := [2,6,9,16,19,22,26]
private noncomputable def box662 : List (Fin 29) := [4,6,9,14,19,22,24]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(2668,box647),(3393,box648),(2001,box19),(8265,box21),(522,box20),(377,box23),(9483,box646),(232,box649),(986,box650),(2059,box651),(841,box652),(319,box653),(2726,box654),(2291,box655),(2349,box656),(1276,box657),(29,box658),(1160,box659),(2900,box660),(2001,box661),(377,box662)] [] 11165
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box663 : List (Fin 29) := [3,5,7,12,18,21,27]
private noncomputable def pos93 := box663 :: pos91
private noncomputable def neg93 := box663 :: neg0
private noncomputable def mask93 := fullMask 1 box663 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box663 ||| a) eq91
private noncomputable def box664 : List (Fin 29) := [2,10,11,15,17,21,24]
private noncomputable def box665 : List (Fin 29) := [1,6,9,11,22,23,28]
private noncomputable def box666 : List (Fin 29) := [2,6,10,13,14,23,28]
private noncomputable def box667 : List (Fin 29) := [2,7,9,11,15,23,28]
private noncomputable def box668 : List (Fin 29) := [2,7,10,11,16,22,28]
private noncomputable def box669 : List (Fin 29) := [1,6,10,14,19,21,28]
private noncomputable def box670 : List (Fin 29) := [1,9,13,14,19,21,25]
private noncomputable def box671 : List (Fin 29) := [1,6,13,16,19,22,25]
private noncomputable def box672 : List (Fin 29) := [4,8,10,12,16,21,25]
private noncomputable def box673 : List (Fin 29) := [5,9,10,14,16,20,23]
private noncomputable def box674 : List (Fin 29) := [4,5,9,12,20,21,26]
private noncomputable def box675 : List (Fin 29) := [1,5,11,16,21,22,26]
private noncomputable def box676 : List (Fin 29) := [1,5,11,17,21,23,25]
private noncomputable def box677 : List (Fin 29) := [2,4,9,16,18,23,27]
private noncomputable def box678 : List (Fin 29) := [2,4,10,14,19,24,26]
private noncomputable def box679 : List (Fin 29) := [4,8,9,13,17,20,25]
private noncomputable def box680 : List (Fin 29) := [2,6,9,14,17,20,28]
private noncomputable def box681 : List (Fin 29) := [2,9,12,14,17,20,25]
private noncomputable def box682 : List (Fin 29) := [3,6,10,14,17,22,25]
private noncomputable def box683 : List (Fin 29) := [4,7,10,14,16,22,24]
private noncomputable def box684 : List (Fin 29) := [1,6,11,15,18,22,27]
private noncomputable def box685 : List (Fin 29) := [1,6,10,17,20,22,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(116,box664),(7801,box23),(232,box665),(1740,box666),(5655,box667),(1305,box668),(10353,box21),(7830,box19),(4901,box669),(1827,box670),(8468,box671),(1653,box672),(696,box673),(145,box674),(638,box675),(3103,box676),(13601,box663),(6728,box677),(1073,box283),(4814,box678),(6148,box679),(1798,box680),(2755,box681),(2030,box682),(5423,box683),(4582,box684),(2233,box685)] [] 25984
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box686 : List (Fin 29) := [1,7,8,15,19,23,26]
private noncomputable def box687 : List (Fin 29) := [1,7,8,12,20,23,27]
private noncomputable def box688 : List (Fin 29) := [1,6,9,13,22,24,25]
private noncomputable def box689 : List (Fin 29) := [2,6,10,14,18,19,27]
private noncomputable def box690 : List (Fin 29) := [5,10,12,13,16,17,22]
private noncomputable def box691 : List (Fin 29) := [0,10,13,17,20,22,23]
private noncomputable def box692 : List (Fin 29) := [3,8,10,11,17,19,26]
private noncomputable def box693 : List (Fin 29) := [3,8,10,12,16,18,26]
private noncomputable def box694 : List (Fin 29) := [5,6,9,14,18,20,23]
private noncomputable def box695 : List (Fin 29) := [5,6,7,15,18,22,24]
private noncomputable def box696 : List (Fin 29) := [2,4,13,15,17,22,25]
private noncomputable def box697 : List (Fin 29) := [2,4,12,16,18,21,25]
private noncomputable def box698 : List (Fin 29) := [2,4,13,16,18,20,25]
private noncomputable def box699 : List (Fin 29) := [1,4,13,16,18,23,25]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(87,box686),(174,box687),(29,box688),(145,box689),(174,box690),(29,box691),(29,box692),(29,box693),(377,box21),(87,box694),(145,box695),(174,box696),(29,box697),(58,box698),(116,box699)] [] 406
private theorem checked95 : leaf95.checkCount tally 6 376740 mask93 pos93 neg0 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq93 checked95
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box663 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box646 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box630 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box624 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box614 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box600 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box590 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box578 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box570 (by decide) ok79 ok78
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box333 (by decide) ok77 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box326 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box313 (by decide) ok45 ok44
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box68 (by decide) ok43 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box53 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box44 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box35 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box24 (by decide) ok3 ok2
private noncomputable def box700 : List (Fin 29) := [1,2,5,9,16,26,28]
private noncomputable def pos96 := box700 :: pos0
private noncomputable def neg96 := box700 :: seedNeg
private noncomputable def mask96 := fullMask 1 box700 ||| mask0
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box700 ||| a) eq0
private noncomputable def box701 : List (Fin 29) := [3,7,10,15,20,22,25]
private noncomputable def box702 : List (Fin 29) := [3,6,14,16,18,22,25]
private noncomputable def box703 : List (Fin 29) := [3,7,11,16,18,22,25]
private noncomputable def box704 : List (Fin 29) := [3,6,11,13,18,22,27]
private noncomputable def box705 : List (Fin 29) := [3,6,10,14,20,21,27]
private noncomputable def box706 : List (Fin 29) := [4,7,11,14,19,21,25]
private noncomputable def box707 : List (Fin 29) := [4,8,12,14,18,20,25]
private noncomputable def box708 : List (Fin 29) := [6,10,13,16,17,20,23]
private noncomputable def box709 : List (Fin 29) := [4,7,10,14,19,22,25]
private noncomputable def box710 : List (Fin 29) := [4,7,11,13,18,20,27]
private noncomputable def box711 : List (Fin 29) := [5,10,13,14,17,20,24]
private noncomputable def box712 : List (Fin 29) := [4,7,11,17,19,21,24]
private noncomputable def box713 : List (Fin 29) := [4,6,11,16,18,22,25]
private noncomputable def box714 : List (Fin 29) := [4,7,10,13,17,21,27]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(377,box19),(406,box700),(58,box701),(87,box702),(29,box703),(116,box704),(87,box705),(58,box20),(116,box706),(29,box707),(29,box708),(29,box57),(29,box709),(29,box710),(29,box711),(29,box712),(58,box713),(116,box714)] [(29,box23)] 406
private theorem checked97 : leaf97.checkCount tally 6 376740 mask0 pos0 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos0 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq0 checked97
private noncomputable def box715 : List (Fin 29) := [1,5,8,15,18,21,24]
private noncomputable def pos98 := box715 :: pos96
private noncomputable def neg98 := box715 :: seedNeg
private noncomputable def mask98 := fullMask 1 box715 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box715 ||| a) eq96
private noncomputable def box716 : List (Fin 29) := [4,7,12,14,17,19,27]
private noncomputable def box717 : List (Fin 29) := [3,6,12,14,16,23,27]
private noncomputable def box718 : List (Fin 29) := [4,6,10,13,17,22,27]
private noncomputable def box719 : List (Fin 29) := [2,9,12,14,16,23,27]
private noncomputable def box720 : List (Fin 29) := [4,7,12,13,17,23,25]
private noncomputable def box721 : List (Fin 29) := [4,7,11,14,17,22,25]
private noncomputable def box722 : List (Fin 29) := [2,6,12,13,17,23,28]
private noncomputable def box723 : List (Fin 29) := [2,7,12,14,20,22,26]
private noncomputable def box724 : List (Fin 29) := [2,7,13,14,18,23,26]
private noncomputable def box725 : List (Fin 29) := [4,7,10,12,16,23,27]
private noncomputable def box726 : List (Fin 29) := [4,7,11,13,17,20,27]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(348,box21),(638,box715),(87,box716),(58,box717),(58,box718),(58,box719),(145,box720),(29,box721),(58,box20),(58,box722),(29,box723),(29,box724),(58,box725),(29,box726)] [] 406
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box727 : List (Fin 29) := [1,8,10,12,15,18,22]
private noncomputable def pos100 := box727 :: pos98
private noncomputable def neg100 := box727 :: seedNeg
private noncomputable def mask100 := fullMask 1 box727 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box727 ||| a) eq98
private noncomputable def box728 : List (Fin 29) := [5,6,7,14,20,24,27]
private noncomputable def box729 : List (Fin 29) := [2,4,13,17,19,24,27]
private noncomputable def box730 : List (Fin 29) := [4,6,9,14,21,24,25]
private noncomputable def box731 : List (Fin 29) := [2,6,7,14,20,25,28]
private noncomputable def box732 : List (Fin 29) := [4,6,7,16,17,24,28]
private noncomputable def box733 : List (Fin 29) := [3,5,7,16,21,25,27]
private noncomputable def box734 : List (Fin 29) := [4,6,13,15,19,23,24]
private noncomputable def box735 : List (Fin 29) := [4,6,10,14,19,23,25]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(116,box21),(261,box727),(87,box22),(29,box728),(87,box729),(29,box730),(58,box731),(29,box732),(87,box733),(29,box734),(29,box735)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box736 : List (Fin 29) := [1,4,6,11,17,24,26]
private noncomputable def pos102 := box736 :: pos100
private noncomputable def neg102 := box736 :: seedNeg
private noncomputable def mask102 := fullMask 1 box736 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box736 ||| a) eq100
private noncomputable def box737 : List (Fin 29) := [3,5,9,14,18,22,28]
private noncomputable def box738 : List (Fin 29) := [3,5,14,16,20,22,25]
private noncomputable def box739 : List (Fin 29) := [2,8,10,13,19,21,28]
private noncomputable def box740 : List (Fin 29) := [3,7,9,15,16,21,28]
private noncomputable def box741 : List (Fin 29) := [3,7,10,15,16,20,28]
private noncomputable def box742 : List (Fin 29) := [5,8,10,14,15,20,27]
private noncomputable def box743 : List (Fin 29) := [2,5,9,15,19,23,28]
private noncomputable def box744 : List (Fin 29) := [2,5,14,16,18,21,28]
private noncomputable def box745 : List (Fin 29) := [2,5,12,16,19,22,27]
private noncomputable def box746 : List (Fin 29) := [2,7,9,16,17,22,28]
private noncomputable def box747 : List (Fin 29) := [4,9,13,15,16,20,25]
private noncomputable def box748 : List (Fin 29) := [5,7,9,13,16,20,28]
private noncomputable def box749 : List (Fin 29) := [3,5,9,15,20,22,27]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(522,box737),(754,box738),(4118,box736),(2465,box19),(232,box739),(406,box740),(406,box741),(2059,box20),(145,box742),(377,box743),(145,box744),(290,box745),(522,box746),(29,box747),(232,box748),(754,box749)] [(1682,box23)] 2842
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box750 : List (Fin 29) := [4,7,9,11,14,16,19]
private noncomputable def pos104 := box750 :: pos102
private noncomputable def neg104 := box750 :: seedNeg
private noncomputable def mask104 := fullMask 1 box750 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box750 ||| a) eq102
private noncomputable def box751 : List (Fin 29) := [2,6,13,18,21,22,25]
private noncomputable def box752 : List (Fin 29) := [1,6,10,16,18,25,28]
private noncomputable def box753 : List (Fin 29) := [1,6,10,17,22,24,27]
private noncomputable def box754 : List (Fin 29) := [2,5,10,15,19,24,27]
private noncomputable def box755 : List (Fin 29) := [2,3,10,15,23,25,28]
private noncomputable def box756 : List (Fin 29) := [3,5,15,17,18,24,25]
private noncomputable def box757 : List (Fin 29) := [2,6,10,15,17,25,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(87,box751),(29,box752),(58,box753),(145,box21),(203,box750),(58,box754),(58,box19),(116,box22),(29,box755),(29,box756),(29,box757)] [] 203
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box758 : List (Fin 29) := [2,5,7,13,16,22,25]
private noncomputable def pos106 := box758 :: pos104
private noncomputable def neg106 := box758 :: seedNeg
private noncomputable def mask106 := fullMask 1 box758 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box758 ||| a) eq104
private noncomputable def box759 : List (Fin 29) := [4,5,9,14,18,23,27]
private noncomputable def box760 : List (Fin 29) := [4,8,10,15,18,22,24]
private noncomputable def box761 : List (Fin 29) := [4,6,9,14,17,20,28]
private noncomputable def box762 : List (Fin 29) := [4,9,10,13,18,19,27]
private noncomputable def box763 : List (Fin 29) := [3,6,10,16,17,21,27]
private noncomputable def box764 : List (Fin 29) := [3,6,11,13,18,21,27]
private noncomputable def box765 : List (Fin 29) := [1,4,15,18,19,24,28]
private noncomputable def box766 : List (Fin 29) := [4,6,10,14,18,20,27]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(319,box21),(29,box759),(29,box760),(116,box20),(348,box19),(406,box758),(58,box761),(29,box762),(203,box763),(87,box764),(29,box765),(29,box766)] [] 406
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box767 : List (Fin 29) := [1,7,12,14,16,17,23]
private noncomputable def pos108 := box767 :: pos106
private noncomputable def neg108 := box767 :: seedNeg
private noncomputable def mask108 : Nat := unionDigits% 29 1 1 seedMask [0,5,13,15,17,24,26] [1,2,5,9,16,26,28] [1,5,8,15,18,21,24] [1,8,10,12,15,18,22] [1,4,6,11,17,24,26] [4,7,9,11,14,16,19] [2,5,7,13,16,22,25] [1,7,12,14,16,17,23]
private theorem cached108 : fullMask 1 box767 ||| mask106 = mask108 := by decide +kernel
private theorem eq108 : fullUnion 1 pos108 = mask108 := (congrArg (fun a => fullMask 1 box767 ||| a) eq106).trans cached108
private noncomputable def box768 : List (Fin 29) := [2,6,9,14,21,23,27]
private noncomputable def box769 : List (Fin 29) := [4,7,10,15,18,21,25]
private noncomputable def box770 : List (Fin 29) := [2,5,10,15,20,23,27]
private noncomputable def box771 : List (Fin 29) := [3,5,11,18,21,22,25]
private noncomputable def box772 : List (Fin 29) := [4,6,10,13,19,24,25]
private noncomputable def box773 : List (Fin 29) := [4,8,9,13,21,22,25]
private noncomputable def box774 : List (Fin 29) := [5,6,9,15,20,22,25]
private noncomputable def box775 : List (Fin 29) := [4,6,10,17,19,21,25]
private noncomputable def box776 : List (Fin 29) := [4,5,9,13,18,22,28]
private noncomputable def box777 : List (Fin 29) := [5,6,9,13,18,21,27]
private noncomputable def box778 : List (Fin 29) := [2,5,13,15,19,22,27]
private noncomputable def box779 : List (Fin 29) := [2,5,9,14,22,24,27]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(58,box768),(2523,box21),(29,box769),(2929,box767),(319,box770),(116,box771),(783,box772),(319,box773),(116,box774),(1247,box775),(145,box575),(145,box370),(116,box776),(290,box777),(464,box778),(1218,box779),(116,box20)] [] 2639
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box780 : List (Fin 29) := [2,4,7,9,16,18,28]
private noncomputable def pos110 := box780 :: pos108
private noncomputable def neg110 := box780 :: seedNeg
private noncomputable def mask110 := fullMask 1 box780 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box780 ||| a) eq108
private noncomputable def box781 : List (Fin 29) := [1,6,10,14,22,25,27]
private noncomputable def box782 : List (Fin 29) := [3,8,11,17,18,20,25]
private noncomputable def box783 : List (Fin 29) := [3,6,11,14,17,21,27]
private noncomputable def box784 : List (Fin 29) := [5,6,11,13,17,20,27]
private noncomputable def box785 : List (Fin 29) := [3,6,11,15,19,22,25]
private noncomputable def box786 : List (Fin 29) := [3,5,13,16,20,22,25]
private noncomputable def box787 : List (Fin 29) := [4,5,10,14,20,22,26]
private noncomputable def box788 : List (Fin 29) := [3,5,11,14,17,23,27]
private noncomputable def box789 : List (Fin 29) := [3,5,11,14,19,23,26]
private noncomputable def box790 : List (Fin 29) := [4,6,11,14,20,21,25]
private noncomputable def box791 : List (Fin 29) := [1,5,11,15,22,25,27]
private noncomputable def box792 : List (Fin 29) := [1,5,10,19,20,25,27]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(493,box781),(174,box21),(1218,box780),(290,box22),(522,box20),(986,box19),(58,box782),(377,box783),(116,box784),(145,box785),(290,box786),(145,box787),(87,box788),(87,box789),(87,box790),(87,box791),(58,box792)] [(174,box11)] 1218
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box793 : List (Fin 29) := [3,4,8,11,15,20,24]
private noncomputable def pos112 := box793 :: pos110
private noncomputable def neg112 := box793 :: seedNeg
private noncomputable def mask112 := fullMask 1 box793 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box793 ||| a) eq110
private noncomputable def box794 : List (Fin 29) := [2,6,9,14,18,25,27]
private noncomputable def box795 : List (Fin 29) := [2,6,9,12,17,25,28]
private noncomputable def box796 : List (Fin 29) := [1,6,14,18,19,22,27]
private noncomputable def box797 : List (Fin 29) := [2,6,7,16,21,25,27]
private noncomputable def box798 : List (Fin 29) := [2,7,9,14,19,23,27]
private noncomputable def box799 : List (Fin 29) := [2,6,12,14,17,23,27]
private noncomputable def box800 : List (Fin 29) := [1,5,9,16,19,25,28]
private noncomputable def box801 : List (Fin 29) := [1,7,10,16,19,22,28]
private noncomputable def box802 : List (Fin 29) := [1,7,9,14,18,25,28]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(58,box794),(29,box795),(87,box20),(232,box793),(29,box796),(29,box797),(29,box798),(116,box22),(58,box799),(29,box800),(116,box801),(29,box802)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box803 : List (Fin 29) := [2,6,7,10,16,18,27]
private noncomputable def pos114 := box803 :: pos112
private noncomputable def neg114 := box803 :: seedNeg
private noncomputable def mask114 := fullMask 1 box803 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box803 ||| a) eq112
private noncomputable def box804 : List (Fin 29) := [1,5,14,17,22,24,26]
private noncomputable def box805 : List (Fin 29) := [3,5,12,16,20,22,25]
private noncomputable def box806 : List (Fin 29) := [4,5,13,14,21,22,25]
private noncomputable def box807 : List (Fin 29) := [3,5,10,13,17,22,28]
private noncomputable def box808 : List (Fin 29) := [1,5,12,17,20,22,28]
private noncomputable def box809 : List (Fin 29) := [1,4,14,19,21,22,28]
private noncomputable def box810 : List (Fin 29) := [3,4,13,16,17,22,28]
private noncomputable def box811 : List (Fin 29) := [3,8,11,15,17,21,25]
private noncomputable def box812 : List (Fin 29) := [3,8,12,14,17,21,25]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(812,box803),(87,box804),(609,box21),(725,box19),(174,box805),(348,box806),(87,box807),(29,box808),(58,box809),(29,box810),(87,box811),(29,box20),(87,box22),(203,box812)] [] 812
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box813 : List (Fin 29) := [1,4,10,14,16,19,26]
private noncomputable def pos116 := box813 :: pos114
private noncomputable def neg116 := box813 :: seedNeg
private noncomputable def mask116 := fullMask 1 box813 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box813 ||| a) eq114
private noncomputable def box814 : List (Fin 29) := [5,7,9,15,17,22,25]
private noncomputable def box815 : List (Fin 29) := [5,7,11,13,18,22,24]
private noncomputable def box816 : List (Fin 29) := [2,6,9,13,17,24,28]
private noncomputable def box817 : List (Fin 29) := [2,7,13,15,18,23,25]
private noncomputable def box818 : List (Fin 29) := [3,6,7,15,18,23,28]
private noncomputable def box819 : List (Fin 29) := [2,7,9,13,18,22,28]
private noncomputable def box820 : List (Fin 29) := [2,5,7,17,21,23,28]
private noncomputable def box821 : List (Fin 29) := [2,6,9,13,20,24,27]
private noncomputable def box822 : List (Fin 29) := [3,6,8,17,18,22,27]
private noncomputable def box823 : List (Fin 29) := [2,6,9,14,18,22,28]
private noncomputable def box824 : List (Fin 29) := [2,6,7,15,22,25,27]
private noncomputable def box825 : List (Fin 29) := [2,6,12,16,21,22,25]
private noncomputable def box826 : List (Fin 29) := [6,7,9,12,18,24,25]
private noncomputable def box827 : List (Fin 29) := [3,5,7,12,21,24,28]
private noncomputable def box828 : List (Fin 29) := [3,5,9,13,18,22,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(2175,box21),(5017,box813),(1015,box814),(2291,box19),(580,box815),(348,box816),(203,box817),(87,box818),(58,box819),(725,box820),(667,box821),(232,box822),(783,box179),(261,box823),(58,box824),(1595,box825),(435,box826),(1160,box196),(145,box827),(667,box828)] [] 4466
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box829 : List (Fin 29) := [1,7,9,12,16,22,24]
private noncomputable def pos118 := box829 :: pos116
private noncomputable def neg118 := box829 :: seedNeg
private noncomputable def mask118 := fullMask 1 box829 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box829 ||| a) eq116
private noncomputable def box830 : List (Fin 29) := [2,4,11,15,18,23,28]
private noncomputable def box831 : List (Fin 29) := [4,6,13,15,18,20,25]
private noncomputable def box832 : List (Fin 29) := [4,6,12,14,18,21,25]
private noncomputable def box833 : List (Fin 29) := [4,6,10,17,18,19,27]
private noncomputable def box834 : List (Fin 29) := [2,5,12,17,19,21,27]
private noncomputable def box835 : List (Fin 29) := [2,5,10,13,18,23,28]
private noncomputable def box836 : List (Fin 29) := [2,5,13,14,17,25,27]
private noncomputable def box837 : List (Fin 29) := [3,5,10,14,17,23,27]
private noncomputable def box838 : List (Fin 29) := [2,5,11,17,19,23,26]
private noncomputable def box839 : List (Fin 29) := [4,6,10,15,19,21,25]
private noncomputable def box840 : List (Fin 29) := [2,6,8,15,21,23,27]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(145,box21),(29,box830),(29,box19),(203,box829),(58,box831),(29,box832),(29,box833),(58,box834),(29,box20),(29,box835),(29,box836),(58,box837),(29,box838),(58,box839),(29,box840)] [] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box841 : List (Fin 29) := [1,2,9,14,18,23,27]
private noncomputable def pos120 := box841 :: pos118
private noncomputable def neg120 := box841 :: seedNeg
private noncomputable def mask120 := fullMask 1 box841 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box841 ||| a) eq118
private noncomputable def box842 : List (Fin 29) := [4,7,10,13,19,21,25]
private noncomputable def box843 : List (Fin 29) := [4,7,13,14,16,21,25]
private noncomputable def box844 : List (Fin 29) := [5,6,11,13,16,19,28]
private noncomputable def box845 : List (Fin 29) := [5,6,10,15,17,22,25]
private noncomputable def box846 : List (Fin 29) := [3,6,10,16,17,22,26]
private noncomputable def box847 : List (Fin 29) := [4,6,12,15,19,21,24]
private noncomputable def box848 : List (Fin 29) := [5,8,12,16,18,21,22]
private noncomputable def box849 : List (Fin 29) := [5,10,13,16,17,20,22]
private noncomputable def box850 : List (Fin 29) := [5,7,12,13,16,21,25]
private noncomputable def box851 : List (Fin 29) := [4,5,10,13,17,21,28]
private noncomputable def box852 : List (Fin 29) := [5,6,7,16,17,22,28]
private noncomputable def box853 : List (Fin 29) := [2,6,11,13,17,22,28]
private noncomputable def box854 : List (Fin 29) := [4,7,10,15,18,22,24]
private noncomputable def box855 : List (Fin 29) := [4,7,11,15,17,20,25]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(1943,box21),(551,box842),(87,box843),(58,box844),(2639,box841),(638,box845),(667,box846),(957,box847),(667,box19),(29,box848),(29,box20),(319,box849),(986,box850),(319,box851),(290,box852),(232,box613),(29,box853),(116,box854),(377,box855)] [] 2639
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box856 : List (Fin 29) := [1,3,6,10,16,25,28]
private noncomputable def pos122 := box856 :: pos120
private noncomputable def neg122 := box856 :: seedNeg
private noncomputable def mask122 := fullMask 1 box856 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box856 ||| a) eq120
private noncomputable def box857 : List (Fin 29) := [2,5,9,17,21,22,27]
private noncomputable def box858 : List (Fin 29) := [4,5,11,14,19,20,27]
private noncomputable def box859 : List (Fin 29) := [2,8,13,15,18,20,26]
private noncomputable def box860 : List (Fin 29) := [2,9,12,14,17,20,27]
private noncomputable def box861 : List (Fin 29) := [2,7,9,14,18,23,27]
private noncomputable def box862 : List (Fin 29) := [4,8,9,14,17,19,27]
private noncomputable def box863 : List (Fin 29) := [3,7,9,14,18,22,26]
private noncomputable def box864 : List (Fin 29) := [4,7,9,13,18,21,26]
private noncomputable def box865 : List (Fin 29) := [5,7,11,14,17,21,24]
private noncomputable def box866 : List (Fin 29) := [3,7,11,15,17,20,26]
private noncomputable def box867 : List (Fin 29) := [2,7,11,13,20,22,26]
private noncomputable def box868 : List (Fin 29) := [2,4,11,17,20,24,26]
private noncomputable def box869 : List (Fin 29) := [4,7,13,17,18,20,23]
private noncomputable def box870 : List (Fin 29) := [4,5,9,14,18,22,27]
private noncomputable def box871 : List (Fin 29) := [2,5,12,14,20,22,27]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(232,box857),(609,box856),(464,box19),(145,box20),(87,box858),(87,box859),(29,box860),(29,box861),(58,box862),(29,box863),(116,box864),(29,box502),(116,box865),(58,box866),(145,box867),(29,box868),(87,box869),(116,box870),(58,box871)] [] 609
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box872 : List (Fin 29) := [1,4,6,7,20,23,28]
private noncomputable def pos124 := box872 :: pos122
private noncomputable def neg124 := box872 :: seedNeg
private noncomputable def mask124 : Nat := unionDigits% 29 1 1 mask108 [2,4,7,9,16,18,28] [3,4,8,11,15,20,24] [2,6,7,10,16,18,27] [1,4,10,14,16,19,26] [1,7,9,12,16,22,24] [1,2,9,14,18,23,27] [1,3,6,10,16,25,28] [1,4,6,7,20,23,28]
private theorem cached124 : fullMask 1 box872 ||| mask122 = mask124 := by decide +kernel
private theorem eq124 : fullUnion 1 pos124 = mask124 := (congrArg (fun a => fullMask 1 box872 ||| a) eq122).trans cached124
private noncomputable def box873 : List (Fin 29) := [2,5,8,17,21,25,26]
private noncomputable def box874 : List (Fin 29) := [3,5,10,14,19,21,27]
private noncomputable def box875 : List (Fin 29) := [3,8,11,14,16,22,25]
private noncomputable def box876 : List (Fin 29) := [2,5,12,16,17,23,27]
private noncomputable def box877 : List (Fin 29) := [2,7,10,15,17,24,26]
private noncomputable def box878 : List (Fin 29) := [2,8,10,14,16,23,27]
private noncomputable def box879 : List (Fin 29) := [2,8,9,13,17,24,27]
private noncomputable def box880 : List (Fin 29) := [2,5,12,14,19,22,27]
private noncomputable def box881 : List (Fin 29) := [2,6,9,15,19,22,27]
private noncomputable def box882 : List (Fin 29) := [2,5,9,15,18,25,27]
private noncomputable def box883 : List (Fin 29) := [2,4,11,17,20,22,27]
private noncomputable def box884 : List (Fin 29) := [2,10,12,15,17,19,27]
private noncomputable def box885 : List (Fin 29) := [2,8,11,14,17,21,27]
private noncomputable def box886 : List (Fin 29) := [2,9,12,16,17,19,27]
private noncomputable def box887 : List (Fin 29) := [2,5,10,16,17,22,28]
private noncomputable def box888 : List (Fin 29) := [5,9,11,15,17,19,23]
private noncomputable def box889 : List (Fin 29) := [3,5,9,17,19,22,26]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(58,box873),(203,box874),(1247,box875),(1769,box872),(580,box19),(1305,box20),(319,box876),(87,box877),(29,box878),(29,box879),(29,box880),(58,box881),(522,box882),(58,box883),(145,box884),(261,box885),(174,box886),(58,box887),(261,box888),(377,box889)] [] 1827
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box890 : List (Fin 29) := [4,6,10,13,16,17,22]
private noncomputable def pos126 := box890 :: pos124
private noncomputable def neg126 := box890 :: seedNeg
private noncomputable def mask126 := fullMask 1 box890 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box890 ||| a) eq124
private noncomputable def box891 : List (Fin 29) := [2,5,7,17,21,24,27]
private noncomputable def box892 : List (Fin 29) := [2,5,7,14,24,25,27]
private noncomputable def box893 : List (Fin 29) := [2,4,13,15,18,24,27]
private noncomputable def box894 : List (Fin 29) := [1,9,12,15,19,21,27]
private noncomputable def box895 : List (Fin 29) := [2,7,12,14,19,22,25]
private noncomputable def box896 : List (Fin 29) := [2,7,12,15,20,21,25]
private noncomputable def box897 : List (Fin 29) := [1,5,9,16,21,25,27]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(87,box891),(58,box892),(406,box21),(58,box893),(464,box890),(58,box894),(203,box19),(145,box895),(58,box896),(145,box897)] [] 406
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box898 : List (Fin 29) := [1,2,7,9,20,26,28]
private noncomputable def pos128 := box898 :: pos126
private noncomputable def neg128 := box898 :: seedNeg
private noncomputable def mask128 := fullMask 1 box898 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box898 ||| a) eq126
private noncomputable def box899 : List (Fin 29) := [5,6,13,14,17,18,27]
private noncomputable def box900 : List (Fin 29) := [3,9,11,14,18,20,24]
private noncomputable def box901 : List (Fin 29) := [3,5,13,14,18,23,25]
private noncomputable def box902 : List (Fin 29) := [4,7,12,16,18,19,24]
private noncomputable def box903 : List (Fin 29) := [3,5,10,15,17,21,27]
private noncomputable def box904 : List (Fin 29) := [3,5,11,13,17,22,27]
private noncomputable def box905 : List (Fin 29) := [4,5,11,16,18,21,25]
private noncomputable def box906 : List (Fin 29) := [4,6,10,14,17,22,25]
private noncomputable def box907 : List (Fin 29) := [3,7,11,14,17,18,28]
private noncomputable def box908 : List (Fin 29) := [3,6,11,13,16,21,27]
private noncomputable def box909 : List (Fin 29) := [1,7,11,15,18,23,27]
private noncomputable def box910 : List (Fin 29) := [3,8,11,16,18,21,23]
private noncomputable def box911 : List (Fin 29) := [3,5,12,14,16,22,27]
private noncomputable def box912 : List (Fin 29) := [3,8,13,16,18,19,24]
private noncomputable def box913 : List (Fin 29) := [1,5,14,16,18,22,28]
private noncomputable def box914 : List (Fin 29) := [4,5,10,14,16,22,27]
private noncomputable def box915 : List (Fin 29) := [3,10,14,16,18,19,23]
private noncomputable def box916 : List (Fin 29) := [5,10,11,15,17,18,24]
private noncomputable def box917 : List (Fin 29) := [5,10,13,14,16,19,23]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(6351,box898),(5481,box19),(609,box899),(290,box900),(203,box901),(87,box902),(783,box903),(1392,box904),(2262,box905),(1015,box20),(4031,box906),(29,box907),(1856,box908),(29,box909),(435,box910),(696,box911),(580,box912),(116,box913),(116,box914),(145,box203),(232,box915),(58,box916),(116,box917)] [] 6496
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box918 : List (Fin 29) := [2,7,13,14,16,19,22]
private noncomputable def pos130 := box918 :: pos128
private noncomputable def neg130 := box918 :: seedNeg
private noncomputable def mask130 := fullMask 1 box918 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box918 ||| a) eq128
private noncomputable def box919 : List (Fin 29) := [4,5,9,12,18,24,26]
private noncomputable def box920 : List (Fin 29) := [1,6,10,12,18,25,28]
private noncomputable def box921 : List (Fin 29) := [1,4,9,18,21,25,27]
private noncomputable def box922 : List (Fin 29) := [3,5,10,15,18,24,25]
private noncomputable def box923 : List (Fin 29) := [4,6,9,14,17,23,25]
private noncomputable def box924 : List (Fin 29) := [4,6,9,11,18,23,26]
private noncomputable def box925 : List (Fin 29) := [1,5,11,15,21,23,27]
private noncomputable def box926 : List (Fin 29) := [1,5,10,16,21,23,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(203,box918),(145,box21),(58,box19),(29,box919),(58,box920),(58,box241),(29,box921),(58,box922),(58,box923),(29,box924),(29,box925),(87,box926)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box927 : List (Fin 29) := [1,4,12,17,19,21,25]
private noncomputable def pos132 := box927 :: pos130
private noncomputable def neg132 := box927 :: seedNeg
private noncomputable def mask132 := fullMask 1 box927 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box927 ||| a) eq130
private noncomputable def box928 : List (Fin 29) := [5,8,9,13,18,22,23]
private noncomputable def box929 : List (Fin 29) := [4,8,9,13,18,22,24]
private noncomputable def box930 : List (Fin 29) := [5,7,9,14,18,20,24]
private noncomputable def box931 : List (Fin 29) := [5,7,8,14,20,21,24]
private noncomputable def box932 : List (Fin 29) := [4,7,12,14,16,21,24]
private noncomputable def box933 : List (Fin 29) := [1,7,11,14,16,23,28]
private noncomputable def box934 : List (Fin 29) := [2,6,10,14,16,23,27]
private noncomputable def box935 : List (Fin 29) := [2,5,10,13,20,23,26]
private noncomputable def box936 : List (Fin 29) := [5,7,9,14,15,22,25]
private noncomputable def box937 : List (Fin 29) := [1,7,10,13,16,24,28]
private noncomputable def box938 : List (Fin 29) := [5,6,10,11,13,22,28]
private noncomputable def box939 : List (Fin 29) := [3,5,9,13,18,23,26]
private noncomputable def box940 : List (Fin 29) := [5,7,10,13,15,18,27]
private noncomputable def box941 : List (Fin 29) := [3,5,10,13,15,24,27]
private noncomputable def box942 : List (Fin 29) := [3,7,11,15,17,21,24]
private noncomputable def box943 : List (Fin 29) := [3,9,11,15,16,21,24]
private noncomputable def box944 : List (Fin 29) := [2,5,7,15,18,23,28]
private noncomputable def box945 : List (Fin 29) := [5,6,11,15,16,22,24]
private noncomputable def box946 : List (Fin 29) := [4,7,9,15,17,22,24]
private noncomputable def box947 : List (Fin 29) := [3,7,10,12,16,22,26]
private noncomputable def box948 : List (Fin 29) := [2,6,9,14,18,22,27]
private noncomputable def box949 : List (Fin 29) := [5,7,9,12,16,22,25]
private noncomputable def box950 : List (Fin 29) := [1,7,9,13,22,23,27]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(115797,box21),(986,box928),(7308,box929),(22997,box930),(1131,box931),(140708,box927),(232,box932),(1972,box933),(70876,box934),(12470,box935),(7395,box936),(23577,box937),(5278,box938),(16037,box939),(26593,box940),(9425,box20),(5510,box941),(7540,box942),(8845,box943),(42659,box19),(21257,box944),(28449,box945),(19633,box946),(14152,box947),(63278,box948),(19778,box949),(1624,box950)] [] 167881
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box951 : List (Fin 29) := [1,8,14,17,18,23,24]
private noncomputable def box952 : List (Fin 29) := [1,8,12,17,20,22,24]
private noncomputable def box953 : List (Fin 29) := [4,6,11,14,16,22,24]
private noncomputable def box954 : List (Fin 29) := [3,4,10,14,17,24,26]
private noncomputable def box955 : List (Fin 29) := [2,6,9,12,18,23,26]
private noncomputable def box956 : List (Fin 29) := [4,6,9,15,19,21,23]
private noncomputable def box957 : List (Fin 29) := [2,5,9,13,17,21,28]
private noncomputable def box958 : List (Fin 29) := [1,5,7,15,18,25,28]
private noncomputable def box959 : List (Fin 29) := [1,4,7,17,22,23,28]
private noncomputable def box960 : List (Fin 29) := [1,4,7,14,23,24,28]
private noncomputable def box961 : List (Fin 29) := [1,5,7,16,22,24,27]
private noncomputable def box962 : List (Fin 29) := [1,10,11,14,17,20,27]
private noncomputable def box963 : List (Fin 29) := [4,7,10,12,16,20,25]
private noncomputable def box964 : List (Fin 29) := [4,7,9,14,16,20,25]
private noncomputable def box965 : List (Fin 29) := [3,5,11,13,19,21,25]
private noncomputable def box966 : List (Fin 29) := [3,6,7,13,19,22,26]
private noncomputable def box967 : List (Fin 29) := [3,5,10,13,18,22,25]
private noncomputable def box968 : List (Fin 29) := [3,6,9,13,17,19,27]
private noncomputable def box969 : List (Fin 29) := [3,7,10,15,17,19,25]
private noncomputable def box970 : List (Fin 29) := [2,4,10,15,18,22,27]
private noncomputable def box971 : List (Fin 29) := [2,6,11,14,18,22,25]
private noncomputable def box972 : List (Fin 29) := [1,6,13,15,18,23,26]
private noncomputable def box973 : List (Fin 29) := [1,6,12,14,17,23,27]
private noncomputable def box974 : List (Fin 29) := [1,6,10,16,19,23,26]
private noncomputable def box975 : List (Fin 29) := [3,6,10,14,16,20,26]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(15486,box951),(13050,box952),(28536,box20),(87522,box21),(7279,box953),(7018,box954),(14761,box955),(19778,box956),(75980,box957),(16269,box958),(1218,box959),(10643,box960),(75574,box19),(62582,box961),(18212,box962),(37178,box963),(50663,box964),(35583,box965),(5394,box966),(1218,box967),(30450,box968),(7685,box969),(57855,box970),(43036,box971),(14471,box972),(22533,box973),(17168,box974),(16762,box975)] [] 191632
private theorem checked134 : leaf134.checkCount tally 6 376740 mask132 pos132 seedNeg := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq132 checked134
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box927 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box918 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box898 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box890 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box872 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box856 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box841 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box829 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box813 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box803 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box793 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box780 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box767 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box758 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box750 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box736 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box727 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box715 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box700 (by decide) ok98 ok97
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box23 (by decide) ok96 ok1

theorem region33 : SignCertificate.Excludes 28 6 [[4,6,7,9,14,17,25],[1,4,7,13,16,21,27],[1,3,5,7,16,24,28],[2,4,6,11,16,20,27],[1,3,6,9,17,23,27],[4,5,7,13,16,18,22],[4,6,7,10,14,15,22],[2,4,7,9,16,22,25],[1,4,7,10,15,19,27],[2,6,9,12,15,18,24],[1,6,9,13,16,20,24],[0,4,12,14,18,20,28],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,8,12,15,19,23,24],[0,10,12,13,18,21,26],[0,3,8,11,20,26,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
