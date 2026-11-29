import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,4,10,12,16,20,24]
private noncomputable def box1 : List (Fin 29) := [2,6,9,12,15,19,22]
private noncomputable def box2 : List (Fin 29) := [2,4,6,13,16,19,26]
private noncomputable def box3 : List (Fin 29) := [1,2,7,11,16,21,28]
private noncomputable def box4 : List (Fin 29) := [1,3,7,12,18,23,25]
private noncomputable def box5 : List (Fin 29) := [0,5,7,15,17,25,28]
private noncomputable def box6 : List (Fin 29) := [1,4,11,15,16,19,22]
private noncomputable def box7 : List (Fin 29) := [4,6,8,9,12,17,20]
private noncomputable def box8 : List (Fin 29) := [0,4,12,14,20,24,26]
private noncomputable def box9 : List (Fin 29) := [1,4,7,9,15,20,26]
private noncomputable def box10 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box11 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box12 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box13 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box14 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box15 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box16 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16]
private noncomputable def box17 : List (Fin 29) := [0,7,9,14,18,22,27]
private noncomputable def box18 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box17,box18]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [0,4,12,14,20,24,26] [4,6,8,9,12,17,20] [1,4,11,15,16,19,22] [0,5,7,15,17,25,28] [1,3,7,12,18,23,25] [1,2,7,11,16,21,28] [2,4,6,13,16,19,26] [2,6,9,12,15,19,22] [2,4,10,12,16,20,24]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box19 : List (Fin 29) := [0,6,12,15,16,25,26]
private noncomputable def pos0 := box19 :: seedPos
private noncomputable def neg0 := box19 :: seedNeg
private noncomputable def mask0 := fullMask 1 box19 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [3,5,8,13,17,19,22]
private noncomputable def pos1 := box20 :: seedPos
private noncomputable def neg1 := box20 :: neg0
private noncomputable def mask1 := fullMask 1 box20 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 29) := [2,8,9,11,20,25,28]
private noncomputable def box22 : List (Fin 29) := [2,7,10,16,18,21,28]
private noncomputable def box23 : List (Fin 29) := [2,6,11,12,19,24,28]
private noncomputable def box24 : List (Fin 29) := [2,7,11,12,19,23,28]
private noncomputable def box25 : List (Fin 29) := [2,7,11,16,19,23,26]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(58,box21),(174,box18),(232,box20),(145,box19),(29,box22),(29,box23),(29,box24),(87,box17),(58,box25)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box26 : List (Fin 29) := [1,5,6,9,17,22,28]
private noncomputable def pos3 := box26 :: pos1
private noncomputable def neg3 := box26 :: neg0
private noncomputable def mask3 := fullMask 1 box26 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box26 ||| a) eq1
private noncomputable def box27 : List (Fin 29) := [4,10,12,16,18,20,24]
private noncomputable def box28 : List (Fin 29) := [4,8,13,14,18,20,25]
private noncomputable def box29 : List (Fin 29) := [2,7,13,17,19,23,25]
private noncomputable def box30 : List (Fin 29) := [2,8,14,16,18,21,26]
private noncomputable def box31 : List (Fin 29) := [3,8,11,16,18,20,26]
private noncomputable def box32 : List (Fin 29) := [4,11,13,15,18,19,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(348,box26),(174,box18),(29,box27),(145,box28),(145,box19),(29,box29),(29,box30),(29,box31),(29,box17),(29,box32)] [(145,box5)] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box33 : List (Fin 29) := [4,6,8,11,13,19,23]
private noncomputable def pos5 := box33 :: pos3
private noncomputable def neg5 := box33 :: neg0
private noncomputable def mask5 := fullMask 1 box33 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box33 ||| a) eq3
private noncomputable def box34 : List (Fin 29) := [2,9,12,15,18,24,25]
private noncomputable def box35 : List (Fin 29) := [2,5,11,16,18,22,28]
private noncomputable def box36 : List (Fin 29) := [1,5,9,17,20,26,28]
private noncomputable def box37 : List (Fin 29) := [1,5,14,17,18,25,28]
private noncomputable def box38 : List (Fin 29) := [2,5,15,17,21,22,26]
private noncomputable def box39 : List (Fin 29) := [2,5,12,18,20,23,26]
private noncomputable def box40 : List (Fin 29) := [2,5,13,17,19,24,26]
private noncomputable def box41 : List (Fin 29) := [2,9,13,17,19,20,26]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(406,box18),(464,box33),(29,box34),(145,box35),(29,box36),(29,box37),(29,box38),(203,box17),(145,box19),(29,box39),(87,box40),(87,box41)] [] 406
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box42 : List (Fin 29) := [0,5,16,17,20,21,25]
private noncomputable def pos7 := box42 :: pos5
private noncomputable def neg7 := box42 :: neg0
private noncomputable def mask7 := fullMask 1 box42 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box42 ||| a) eq5
private noncomputable def box43 : List (Fin 29) := [1,6,10,12,16,20,25]
private noncomputable def pos8 := box43 :: pos5
private noncomputable def neg8 := box43 :: neg7
private noncomputable def mask8 := fullMask 1 box43 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box43 ||| a) eq5
private noncomputable def box44 : List (Fin 29) := [3,5,8,16,18,23,28]
private noncomputable def box45 : List (Fin 29) := [2,5,8,15,21,23,28]
private noncomputable def box46 : List (Fin 29) := [3,4,9,15,19,24,28]
private noncomputable def box47 : List (Fin 29) := [3,4,14,18,19,24,26]
private noncomputable def box48 : List (Fin 29) := [4,5,9,15,19,24,26]
private noncomputable def box49 : List (Fin 29) := [4,5,9,17,19,23,26]
private noncomputable def box50 : List (Fin 29) := [3,4,11,15,18,23,28]
private noncomputable def box51 : List (Fin 29) := [4,5,8,13,19,23,28]
private noncomputable def box52 : List (Fin 29) := [3,5,13,15,18,23,26]
private noncomputable def box53 : List (Fin 29) := [2,4,13,17,19,22,28]
private noncomputable def box54 : List (Fin 29) := [2,4,8,17,21,24,28]
private noncomputable def box55 : List (Fin 29) := [4,8,11,14,18,22,24]
private noncomputable def box56 : List (Fin 29) := [2,8,14,17,19,23,24]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(145,box18),(58,box44),(609,box43),(87,box45),(261,box17),(58,box46),(29,box47),(58,box48),(29,box49),(29,box50),(87,box51),(87,box52),(29,box53),(58,box54),(29,box55),(29,box56)] [] 406
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box57 : List (Fin 29) := [1,4,8,15,19,21,24]
private noncomputable def pos10 := box57 :: pos8
private noncomputable def neg10 := box57 :: neg7
private noncomputable def mask10 := fullMask 1 box57 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box57 ||| a) eq8
private noncomputable def box58 : List (Fin 29) := [2,6,11,17,20,22,26]
private noncomputable def box59 : List (Fin 29) := [3,7,10,13,17,24,26]
private noncomputable def box60 : List (Fin 29) := [3,8,12,13,17,20,27]
private noncomputable def box61 : List (Fin 29) := [5,8,11,13,17,20,26]
private noncomputable def box62 : List (Fin 29) := [3,6,11,12,16,23,28]
private noncomputable def box63 : List (Fin 29) := [2,6,11,13,17,23,28]
private noncomputable def box64 : List (Fin 29) := [2,6,10,13,18,23,28]
private noncomputable def box65 : List (Fin 29) := [3,6,12,14,17,23,26]
private noncomputable def box66 : List (Fin 29) := [3,5,10,14,20,24,26]
private noncomputable def box67 : List (Fin 29) := [3,6,11,13,18,24,26]
private noncomputable def box68 : List (Fin 29) := [3,5,11,12,16,26,28]
private noncomputable def box69 : List (Fin 29) := [3,5,9,12,20,23,28]
private noncomputable def box70 : List (Fin 29) := [3,5,10,12,20,24,27]
private noncomputable def box71 : List (Fin 29) := [2,5,10,12,20,24,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(87,box58),(1189,box17),(1914,box57),(232,box59),(203,box60),(203,box61),(174,box62),(232,box19),(551,box63),(87,box64),(145,box65),(87,box66),(145,box67),(290,box68),(116,box69),(29,box70),(203,box71)] [] 1421
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box72 : List (Fin 29) := [3,4,8,11,17,21,24]
private noncomputable def pos12 := box72 :: pos10
private noncomputable def neg12 := box72 :: neg7
private noncomputable def mask12 := fullMask 1 box72 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box72 ||| a) eq10
private noncomputable def box73 : List (Fin 29) := [6,9,12,13,16,20,25]
private noncomputable def box74 : List (Fin 29) := [2,6,9,14,20,23,27]
private noncomputable def box75 : List (Fin 29) := [2,7,9,14,19,23,27]
private noncomputable def box76 : List (Fin 29) := [2,7,12,13,20,23,26]
private noncomputable def box77 : List (Fin 29) := [2,5,10,13,18,24,28]
private noncomputable def box78 : List (Fin 29) := [2,6,10,16,20,23,26]
private noncomputable def box79 : List (Fin 29) := [1,5,13,17,19,23,28]
private noncomputable def box80 : List (Fin 29) := [1,6,13,14,20,23,28]
private noncomputable def box81 : List (Fin 29) := [1,5,12,16,20,23,28]
private noncomputable def box82 : List (Fin 29) := [2,6,10,13,19,22,28]
private noncomputable def box83 : List (Fin 29) := [2,10,13,15,19,20,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(4611,box72),(29,box73),(2146,box19),(87,box74),(406,box75),(3567,box17),(87,box76),(58,box71),(1276,box77),(696,box78),(435,box79),(783,box80),(1189,box81),(319,box82),(1131,box83)] [] 4060
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box84 : List (Fin 29) := [2,4,5,10,13,24,28]
private noncomputable def pos14 := box84 :: pos12
private noncomputable def neg14 := box84 :: neg7
private noncomputable def mask14 := fullMask 1 box84 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box84 ||| a) eq12
private noncomputable def box85 : List (Fin 29) := [6,11,12,16,19,20,22]
private noncomputable def box86 : List (Fin 29) := [1,8,12,18,19,23,26]
private noncomputable def box87 : List (Fin 29) := [3,6,11,14,17,23,26]
private noncomputable def box88 : List (Fin 29) := [3,8,11,14,17,23,25]
private noncomputable def box89 : List (Fin 29) := [7,8,12,15,17,21,23]
private noncomputable def box90 : List (Fin 29) := [3,8,12,15,19,20,25]
private noncomputable def box91 : List (Fin 29) := [3,7,11,16,18,20,26]
private noncomputable def box92 : List (Fin 29) := [3,6,11,15,19,21,26]
private noncomputable def box93 : List (Fin 29) := [3,6,9,12,17,23,28]
private noncomputable def box94 : List (Fin 29) := [3,7,10,12,15,23,28]
private noncomputable def box95 : List (Fin 29) := [1,8,11,17,21,23,26]
private noncomputable def box96 : List (Fin 29) := [1,8,12,15,19,21,28]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(116,box85),(1479,box84),(1421,box17),(232,box86),(348,box19),(783,box42),(348,box87),(232,box88),(87,box89),(406,box90),(174,box91),(87,box92),(29,box93),(87,box94),(290,box95),(174,box96)] [(348,box5),(58,box8)] 1421
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box97 : List (Fin 29) := [2,5,8,11,19,22,23]
private noncomputable def pos16 := box97 :: pos14
private noncomputable def neg16 := box97 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [3,5,8,13,17,19,22] [1,5,6,9,17,22,28] [4,6,8,11,13,19,23] [1,6,10,12,16,20,25] [1,4,8,15,19,21,24] [3,4,8,11,17,21,24] [2,4,5,10,13,24,28] [2,5,8,11,19,22,23]
private theorem cached16 : fullMask 1 box97 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box97 ||| a) eq14).trans cached16
private noncomputable def box98 : List (Fin 29) := [2,6,9,13,19,25,27]
private noncomputable def box99 : List (Fin 29) := [4,8,10,15,17,21,25]
private noncomputable def box100 : List (Fin 29) := [4,5,11,13,17,21,28]
private noncomputable def box101 : List (Fin 29) := [1,9,13,17,18,20,28]
private noncomputable def box102 : List (Fin 29) := [3,7,12,15,17,20,26]
private noncomputable def box103 : List (Fin 29) := [4,7,10,15,17,20,26]
private noncomputable def box104 : List (Fin 29) := [4,6,12,16,17,20,26]
private noncomputable def box105 : List (Fin 29) := [3,4,12,14,18,25,27]
private noncomputable def box106 : List (Fin 29) := [4,7,10,16,17,18,28]
private noncomputable def box107 : List (Fin 29) := [4,7,12,13,18,21,25]
private noncomputable def box108 : List (Fin 29) := [3,7,9,13,18,20,28]
private noncomputable def box109 : List (Fin 29) := [3,7,10,13,17,20,28]
private noncomputable def box110 : List (Fin 29) := [1,4,12,17,20,24,28]
private noncomputable def box111 : List (Fin 29) := [4,6,9,13,17,21,28]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(87,box98),(232,box99),(1247,box18),(87,box100),(290,box101),(464,box17),(1740,box97),(203,box102),(29,box103),(232,box104),(1363,box19),(29,box105),(232,box106),(116,box107),(696,box108),(87,box109),(290,box110),(145,box111)] [] 1827
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box112 : List (Fin 29) := [1,2,5,15,21,24,26]
private noncomputable def pos18 := box112 :: pos16
private noncomputable def neg18 := box112 :: neg7
private noncomputable def mask18 := fullMask 1 box112 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box112 ||| a) eq16
private noncomputable def box113 : List (Fin 29) := [3,12,13,17,19,20,23]
private noncomputable def box114 : List (Fin 29) := [3,8,11,12,16,20,28]
private noncomputable def box115 : List (Fin 29) := [4,6,11,12,17,20,28]
private noncomputable def box116 : List (Fin 29) := [4,8,10,12,16,19,28]
private noncomputable def box117 : List (Fin 29) := [3,8,10,12,17,20,28]
private noncomputable def box118 : List (Fin 29) := [4,6,9,16,19,23,25]
private noncomputable def box119 : List (Fin 29) := [4,8,13,14,16,20,25]
private noncomputable def box120 : List (Fin 29) := [3,9,11,13,17,23,25]
private noncomputable def box121 : List (Fin 29) := [4,10,11,14,18,20,24]
private noncomputable def box122 : List (Fin 29) := [4,6,11,13,19,23,25]
private noncomputable def box123 : List (Fin 29) := [3,6,8,13,17,23,28]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(29,box113),(203,box112),(29,box114),(29,box115),(29,box116),(87,box117),(29,box118),(29,box19),(203,box17),(29,box119),(29,box120),(29,box121),(87,box122),(29,box123)] [(29,box8)] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box124 : List (Fin 29) := [4,7,8,11,16,18,23]
private noncomputable def pos20 := box124 :: pos18
private noncomputable def neg20 := box124 :: neg7
private noncomputable def mask20 := fullMask 1 box124 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box124 ||| a) eq18
private noncomputable def box125 : List (Fin 29) := [2,5,12,13,19,22,28]
private noncomputable def box126 : List (Fin 29) := [2,6,9,15,20,25,26]
private noncomputable def box127 : List (Fin 29) := [3,6,12,15,19,20,26]
private noncomputable def box128 : List (Fin 29) := [1,5,10,13,20,26,28]
private noncomputable def box129 : List (Fin 29) := [1,6,11,13,20,24,28]
private noncomputable def box130 : List (Fin 29) := [2,6,9,13,17,24,28]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(232,box125),(348,box18),(406,box124),(145,box19),(116,box42),(145,box126),(58,box127),(116,box17),(58,box128),(29,box129),(29,box130)] [] 406
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box131 : List (Fin 29) := [3,5,8,11,12,15,28]
private noncomputable def pos22 := box131 :: pos20
private noncomputable def neg22 := box131 :: neg7
private noncomputable def mask22 := fullMask 1 box131 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box131 ||| a) eq20
private noncomputable def box132 : List (Fin 29) := [1,7,13,17,18,24,26]
private noncomputable def box133 : List (Fin 29) := [2,7,12,13,18,23,26]
private noncomputable def box134 : List (Fin 29) := [2,8,10,13,19,23,26]
private noncomputable def box135 : List (Fin 29) := [2,7,9,15,19,23,26]
private noncomputable def box136 : List (Fin 29) := [2,7,10,16,19,24,25]
private noncomputable def box137 : List (Fin 29) := [1,9,14,16,19,23,25]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(348,box18),(464,box131),(406,box42),(29,box132),(116,box133),(29,box134),(232,box135),(29,box136),(29,box137),(58,box17)] [(58,box5)] 406
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box138 : List (Fin 29) := [2,5,8,12,17,20,26]
private noncomputable def pos24 := box138 :: pos22
private noncomputable def neg24 := box138 :: neg7
private noncomputable def mask24 := fullMask 1 box138 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box138 ||| a) eq22
private noncomputable def box139 : List (Fin 29) := [5,7,10,15,16,21,25]
private noncomputable def box140 : List (Fin 29) := [1,6,10,16,18,23,28]
private noncomputable def box141 : List (Fin 29) := [1,6,11,14,19,23,28]
private noncomputable def box142 : List (Fin 29) := [4,9,12,14,16,19,25]
private noncomputable def box143 : List (Fin 29) := [4,7,12,16,18,22,23]
private noncomputable def box144 : List (Fin 29) := [4,6,11,13,19,22,25]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(203,box138),(203,box18),(29,box139),(29,box140),(29,box141),(58,box142),(29,box143),(116,box144),(145,box17)] [] 203
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box145 : List (Fin 29) := [1,5,9,12,15,19,28]
private noncomputable def pos26 := box145 :: pos24
private noncomputable def neg26 := box145 :: neg7
private noncomputable def mask26 := fullMask 1 box145 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box145 ||| a) eq24
private noncomputable def box146 : List (Fin 29) := [2,4,13,17,19,24,26]
private noncomputable def box147 : List (Fin 29) := [4,7,13,17,18,20,23]
private noncomputable def box148 : List (Fin 29) := [3,8,10,13,18,22,25]
private noncomputable def box149 : List (Fin 29) := [2,7,10,16,20,22,25]
private noncomputable def box150 : List (Fin 29) := [2,6,7,17,20,24,27]
private noncomputable def box151 : List (Fin 29) := [2,6,11,13,17,23,27]
private noncomputable def box152 : List (Fin 29) := [4,7,8,13,17,25,26]
private noncomputable def box153 : List (Fin 29) := [4,6,8,13,20,23,26]
private noncomputable def box154 : List (Fin 29) := [2,7,11,16,18,21,26]
private noncomputable def box155 : List (Fin 29) := [2,8,11,13,17,23,26]
private noncomputable def box156 : List (Fin 29) := [2,7,8,16,22,23,26]
private noncomputable def box157 : List (Fin 29) := [4,6,11,16,18,20,25]
private noncomputable def box158 : List (Fin 29) := [4,7,11,13,18,22,24]
private noncomputable def box159 : List (Fin 29) := [4,6,11,14,17,22,25]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(29,box146),(609,box145),(493,box18),(116,box147),(116,box148),(29,box149),(58,box150),(58,box151),(116,box42),(58,box152),(87,box153),(87,box154),(116,box155),(232,box156),(174,box157),(29,box158),(116,box159)] [] 609
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box160 : List (Fin 29) := [1,5,7,16,18,22,26]
private noncomputable def pos28 := box160 :: pos26
private noncomputable def neg28 := box160 :: neg7
private noncomputable def mask28 := fullMask 1 box160 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box160 ||| a) eq26
private noncomputable def box161 : List (Fin 29) := [1,5,11,15,21,22,28]
private noncomputable def box162 : List (Fin 29) := [5,6,8,14,17,20,28]
private noncomputable def box163 : List (Fin 29) := [2,6,12,15,17,20,28]
private noncomputable def box164 : List (Fin 29) := [2,8,12,13,15,21,28]
private noncomputable def box165 : List (Fin 29) := [4,6,9,12,15,23,28]
private noncomputable def box166 : List (Fin 29) := [3,6,10,12,15,23,28]
private noncomputable def box167 : List (Fin 29) := [2,8,11,15,17,22,25]
private noncomputable def box168 : List (Fin 29) := [4,9,11,14,15,20,25]
private noncomputable def box169 : List (Fin 29) := [4,9,11,13,17,19,25]
private noncomputable def box170 : List (Fin 29) := [2,6,8,12,20,23,28]
private noncomputable def box171 : List (Fin 29) := [6,9,11,13,15,20,24]
private noncomputable def box172 : List (Fin 29) := [4,8,11,13,18,20,24]
private noncomputable def box173 : List (Fin 29) := [2,8,13,15,18,20,25]
private noncomputable def box174 : List (Fin 29) := [4,6,10,13,15,22,27]
private noncomputable def box175 : List (Fin 29) := [4,6,12,15,17,20,25]
private noncomputable def box176 : List (Fin 29) := [4,8,13,15,18,19,23]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(29,box161),(232,box17),(29,box19),(29,box162),(3016,box160),(551,box163),(232,box164),(319,box165),(261,box166),(2784,box18),(377,box167),(290,box168),(2059,box169),(1624,box170),(145,box171),(116,box172),(261,box173),(29,box174),(29,box175),(203,box176)] [] 3045
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box177 : List (Fin 29) := [2,5,7,9,20,23,26]
private noncomputable def pos30 := box177 :: pos28
private noncomputable def neg30 := box177 :: neg7
private noncomputable def mask30 := fullMask 1 box177 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box177 ||| a) eq28
private noncomputable def box178 : List (Fin 29) := [5,9,11,12,13,21,27]
private noncomputable def box179 : List (Fin 29) := [2,10,13,16,17,20,24]
private noncomputable def box180 : List (Fin 29) := [3,5,9,17,19,22,26]
private noncomputable def box181 : List (Fin 29) := [2,4,13,16,17,22,28]
private noncomputable def box182 : List (Fin 29) := [4,11,13,15,17,19,22]
private noncomputable def box183 : List (Fin 29) := [4,8,12,13,16,19,25]
private noncomputable def box184 : List (Fin 29) := [4,6,10,13,18,22,25]
private noncomputable def box185 : List (Fin 29) := [4,6,10,15,17,18,28]
private noncomputable def box186 : List (Fin 29) := [1,6,12,16,18,21,28]
private noncomputable def box187 : List (Fin 29) := [1,6,11,15,17,23,28]
private noncomputable def box188 : List (Fin 29) := [3,6,11,13,17,19,28]
private noncomputable def box189 : List (Fin 29) := [3,8,13,15,17,19,24]
private noncomputable def box190 : List (Fin 29) := [1,8,11,15,16,22,28]
private noncomputable def box191 : List (Fin 29) := [4,8,11,15,17,18,25]
private noncomputable def box192 : List (Fin 29) := [1,9,13,16,18,22,25]
private noncomputable def box193 : List (Fin 29) := [1,6,11,13,17,25,28]
private noncomputable def box194 : List (Fin 29) := [1,6,11,14,19,22,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(87,box178),(609,box179),(957,box19),(3683,box17),(28159,box18),(290,box42),(522,box180),(32190,box177),(290,box181),(7308,box182),(13079,box183),(203,box184),(174,box185),(16443,box186),(899,box187),(87,box188),(4321,box189),(870,box190),(12035,box191),(551,box192),(6554,box193),(7772,box194)] [] 33089
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box195 : List (Fin 29) := [2,10,11,13,15,16,20]
private noncomputable def pos32 := box195 :: pos30
private noncomputable def neg32 := box195 :: neg7
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [1,2,5,15,21,24,26] [4,7,8,11,16,18,23] [3,5,8,11,12,15,28] [2,5,8,12,17,20,26] [1,5,9,12,15,19,28] [1,5,7,16,18,22,26] [2,5,7,9,20,23,26] [2,10,11,13,15,16,20]
private theorem cached32 : fullMask 1 box195 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box195 ||| a) eq30).trans cached32
private noncomputable def box196 : List (Fin 29) := [3,4,7,17,19,23,28]
private noncomputable def box197 : List (Fin 29) := [1,5,9,18,22,25,26]
private noncomputable def box198 : List (Fin 29) := [2,6,12,17,19,22,24]
private noncomputable def box199 : List (Fin 29) := [3,4,8,17,22,24,26]
private noncomputable def box200 : List (Fin 29) := [4,7,8,12,18,23,26]
private noncomputable def box201 : List (Fin 29) := [1,3,9,19,22,25,27]
private noncomputable def box202 : List (Fin 29) := [4,6,9,12,19,24,25]
private noncomputable def box203 : List (Fin 29) := [3,6,9,18,19,21,25]
private noncomputable def box204 : List (Fin 29) := [1,4,8,17,21,24,28]
private noncomputable def box205 : List (Fin 29) := [3,5,8,12,19,23,28]
private noncomputable def box206 : List (Fin 29) := [1,3,6,19,24,26,28]
private noncomputable def box207 : List (Fin 29) := [1,4,13,19,22,23,26]
private noncomputable def box208 : List (Fin 29) := [1,6,11,19,21,23,25]
private noncomputable def box209 : List (Fin 29) := [5,6,8,13,17,23,26]
private noncomputable def box210 : List (Fin 29) := [4,6,8,14,18,22,26]
private noncomputable def box211 : List (Fin 29) := [2,4,6,13,22,26,28]
private noncomputable def box212 : List (Fin 29) := [2,4,8,17,19,25,27]
private noncomputable def box213 : List (Fin 29) := [1,5,6,15,23,26,28]
private noncomputable def box214 : List (Fin 29) := [2,6,8,16,22,23,26]
private noncomputable def box215 : List (Fin 29) := [3,5,7,12,21,23,28]
private noncomputable def box216 : List (Fin 29) := [1,5,7,14,23,25,28]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(10701,box196),(19082,box197),(62060,box17),(6206,box198),(86913,box195),(16240,box19),(22707,box42),(2784,box199),(18705,box200),(2233,box201),(25259,box202),(986,box203),(25665,box204),(28362,box205),(14239,box206),(1827,box207),(9947,box208),(35467,box18),(14848,box209),(8787,box210),(6032,box211),(9860,box212),(6467,box213),(609,box214),(14848,box215),(3306,box216)] [] 109620
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box217 : List (Fin 29) := [2,6,11,13,16,18,26]
private noncomputable def pos34 := box217 :: pos32
private noncomputable def neg34 := box217 :: neg7
private noncomputable def mask34 := fullMask 1 box217 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box217 ||| a) eq32
private noncomputable def box218 : List (Fin 29) := [2,4,11,12,20,23,28]
private noncomputable def box219 : List (Fin 29) := [1,5,8,14,21,24,28]
private noncomputable def box220 : List (Fin 29) := [4,7,10,15,17,20,24]
private noncomputable def box221 : List (Fin 29) := [1,4,8,19,22,23,28]
private noncomputable def box222 : List (Fin 29) := [4,8,10,12,17,20,25]
private noncomputable def box223 : List (Fin 29) := [3,7,9,15,18,21,25]
private noncomputable def box224 : List (Fin 29) := [3,7,9,13,17,24,25]
private noncomputable def box225 : List (Fin 29) := [3,5,9,15,20,23,25]
private noncomputable def box226 : List (Fin 29) := [4,6,7,12,17,23,28]
private noncomputable def box227 : List (Fin 29) := [1,7,11,12,18,23,28]
private noncomputable def box228 : List (Fin 29) := [1,5,7,15,21,25,28]
private noncomputable def box229 : List (Fin 29) := [5,7,11,12,15,21,25]
private noncomputable def box230 : List (Fin 29) := [1,4,9,12,21,26,28]
private noncomputable def box231 : List (Fin 29) := [1,3,12,15,22,23,28]
private noncomputable def box232 : List (Fin 29) := [4,5,8,12,17,23,28]
private noncomputable def box233 : List (Fin 29) := [3,5,12,15,17,22,25]
private noncomputable def box234 : List (Fin 29) := [1,5,9,12,23,24,28]
private noncomputable def box235 : List (Fin 29) := [1,5,9,17,21,22,28]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(145,box218),(5336,box217),(2871,box17),(1508,box219),(2610,box18),(1015,box220),(1798,box221),(1856,box222),(174,box223),(145,box224),(1798,box225),(203,box226),(783,box227),(87,box228),(145,box229),(145,box230),(145,box231),(319,box232),(609,box233),(667,box42),(203,box234),(145,box235)] [] 5481
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box236 : List (Fin 29) := [1,8,12,13,17,20,26]
private noncomputable def pos36 := box236 :: pos34
private noncomputable def neg36 := box236 :: neg7
private noncomputable def mask36 := fullMask 1 box236 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box236 ||| a) eq34
private noncomputable def box237 : List (Fin 29) := [4,5,12,16,19,21,23]
private noncomputable def box238 : List (Fin 29) := [2,4,11,14,16,23,28]
private noncomputable def box239 : List (Fin 29) := [2,4,8,16,19,22,28]
private noncomputable def box240 : List (Fin 29) := [2,4,11,17,20,23,25]
private noncomputable def box241 : List (Fin 29) := [5,7,9,14,16,19,25]
private noncomputable def box242 : List (Fin 29) := [5,7,10,12,15,22,24]
private noncomputable def box243 : List (Fin 29) := [2,5,7,12,19,25,28]
private noncomputable def box244 : List (Fin 29) := [2,5,7,13,19,24,28]
private noncomputable def box245 : List (Fin 29) := [4,6,9,11,18,22,26]
private noncomputable def box246 : List (Fin 29) := [5,6,10,15,19,20,23]
private noncomputable def box247 : List (Fin 29) := [2,6,11,15,18,22,25]
private noncomputable def box248 : List (Fin 29) := [4,6,10,15,18,22,23]
private noncomputable def box249 : List (Fin 29) := [3,6,11,16,19,21,23]
private noncomputable def box250 : List (Fin 29) := [1,4,6,17,21,25,28]
private noncomputable def box251 : List (Fin 29) := [1,4,7,16,20,25,28]
private noncomputable def box252 : List (Fin 29) := [3,5,9,11,16,23,28]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(29,box237),(116,box17),(319,box236),(29,box238),(87,box239),(29,box240),(290,box18),(116,box241),(29,box242),(29,box243),(87,box244),(87,box245),(29,box246),(145,box247),(58,box248),(29,box249),(58,box250),(29,box251),(87,box252)] [] 406
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box253 : List (Fin 29) := [1,6,11,13,17,21,28]
private noncomputable def box254 : List (Fin 29) := [1,6,11,12,16,24,27]
private noncomputable def box255 : List (Fin 29) := [1,6,10,14,19,21,27]
private noncomputable def box256 : List (Fin 29) := [2,6,8,13,19,23,26]
private noncomputable def box257 : List (Fin 29) := [2,3,5,16,19,25,28]
private noncomputable def box258 : List (Fin 29) := [0,4,5,18,22,26,28]
private noncomputable def box259 : List (Fin 29) := [1,3,5,15,20,26,28]
private noncomputable def box260 : List (Fin 29) := [2,4,5,18,20,24,27]
private noncomputable def box261 : List (Fin 29) := [2,5,9,13,20,24,25]
private noncomputable def box262 : List (Fin 29) := [2,5,8,18,20,22,25]
private noncomputable def box263 : List (Fin 29) := [2,5,8,16,19,24,25]
private noncomputable def box264 : List (Fin 29) := [4,6,8,10,19,23,25]
private noncomputable def box265 : List (Fin 29) := [0,6,15,18,19,23,25]
private noncomputable def box266 : List (Fin 29) := [7,9,12,14,15,16,22]
private noncomputable def box267 : List (Fin 29) := [7,10,12,13,15,16,22]
private noncomputable def box268 : List (Fin 29) := [5,8,13,14,16,18,20]
private noncomputable def box269 : List (Fin 29) := [4,11,12,13,16,17,23]
private noncomputable def box270 : List (Fin 29) := [5,9,10,13,15,17,23]
private noncomputable def box271 : List (Fin 29) := [5,8,11,14,15,17,22]
private noncomputable def box272 : List (Fin 29) := [3,7,9,11,18,21,25]
private noncomputable def box273 : List (Fin 29) := [3,6,9,12,18,20,26]
private noncomputable def box274 : List (Fin 29) := [3,8,9,12,16,20,26]
private noncomputable def box275 : List (Fin 29) := [1,4,9,12,17,25,28]
private noncomputable def box276 : List (Fin 29) := [2,4,9,17,20,22,25]
private noncomputable def box277 : List (Fin 29) := [1,4,9,14,18,23,28]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(82244,box253),(96628,box254),(39208,box255),(96019,box256),(13166,box257),(57971,box258),(23606,box259),(69455,box260),(928,box261),(3074,box262),(2175,box263),(29087,box264),(82621,box265),(27202,box266),(40020,box267),(3074,box268),(7714,box269),(32277,box270),(56550,box271),(19140,box272),(12383,box273),(121684,box18),(72297,box274),(6032,box275),(77459,box276),(14558,box277)] [] 262276
private theorem checked38 : leaf38.checkCount tally 6 376740 mask36 pos36 neg7 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq36 checked38
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg7 := SignCertificate.splitExcludes box236 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg7 := SignCertificate.splitExcludes box217 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg7 := SignCertificate.splitExcludes box195 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg7 := SignCertificate.splitExcludes box177 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg7 := SignCertificate.splitExcludes box160 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg7 := SignCertificate.splitExcludes box145 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg7 := SignCertificate.splitExcludes box138 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg7 := SignCertificate.splitExcludes box131 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg7 := SignCertificate.splitExcludes box124 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg7 := SignCertificate.splitExcludes box112 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg7 := SignCertificate.splitExcludes box97 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg7 := SignCertificate.splitExcludes box84 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box72 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box57 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box43 (by decide) ok10 ok9
private noncomputable def box278 : List (Fin 29) := [5,7,8,11,13,18,22]
private noncomputable def pos39 := box278 :: pos7
private noncomputable def neg39 := box278 :: neg0
private noncomputable def mask39 := fullMask 1 box278 ||| mask7
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box278 ||| a) eq7
private noncomputable def box279 : List (Fin 29) := [2,4,9,18,20,23,28]
private noncomputable def box280 : List (Fin 29) := [2,4,12,17,19,22,28]
private noncomputable def box281 : List (Fin 29) := [2,9,12,16,17,19,28]
private noncomputable def box282 : List (Fin 29) := [1,4,14,17,19,25,28]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(203,box18),(232,box278),(145,box279),(29,box280),(29,box281),(203,box19),(29,box282)] [(29,box5)] 203
private theorem checked40 : leaf40.checkCount tally 6 376740 mask7 pos7 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos7 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq7 checked40
private noncomputable def box283 : List (Fin 29) := [2,7,10,13,15,18,21]
private noncomputable def pos41 := box283 :: pos39
private noncomputable def neg41 := box283 :: neg0
private noncomputable def mask41 := fullMask 1 box283 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box283 ||| a) eq39
private noncomputable def box284 : List (Fin 29) := [1,5,8,18,23,24,28]
private noncomputable def box285 : List (Fin 29) := [1,4,9,15,22,26,28]
private noncomputable def box286 : List (Fin 29) := [1,5,9,16,20,25,28]
private noncomputable def box287 : List (Fin 29) := [3,6,8,12,17,24,28]
private noncomputable def box288 : List (Fin 29) := [4,5,8,12,17,25,28]
private noncomputable def box289 : List (Fin 29) := [4,5,8,17,20,23,26]
private noncomputable def box290 : List (Fin 29) := [4,6,9,14,18,22,26]
private noncomputable def box291 : List (Fin 29) := [4,6,9,11,19,23,27]
private noncomputable def box292 : List (Fin 29) := [4,6,9,17,18,23,25]
private noncomputable def box293 : List (Fin 29) := [1,6,9,18,20,23,28]
private noncomputable def box294 : List (Fin 29) := [1,4,12,18,20,24,28]
private noncomputable def box295 : List (Fin 29) := [4,5,9,11,18,24,28]
private noncomputable def box296 : List (Fin 29) := [3,5,9,12,18,24,28]
private noncomputable def box297 : List (Fin 29) := [3,5,8,12,19,24,28]
private noncomputable def box298 : List (Fin 29) := [4,8,9,12,18,22,26]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(2378,box18),(3335,box283),(58,box284),(29,box285),(667,box286),(29,box287),(725,box288),(1218,box289),(1479,box19),(58,box290),(319,box17),(348,box291),(174,box292),(957,box293),(203,box294),(29,box295),(203,box296),(145,box297),(261,box298)] [] 3045
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box299 : List (Fin 29) := [1,4,8,10,12,23,28]
private noncomputable def pos43 := box299 :: pos41
private noncomputable def neg43 := box299 :: neg0
private noncomputable def mask43 := fullMask 1 box299 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box299 ||| a) eq41
private noncomputable def box300 : List (Fin 29) := [2,6,12,15,19,22,26]
private noncomputable def box301 : List (Fin 29) := [3,7,13,16,17,21,25]
private noncomputable def box302 : List (Fin 29) := [2,5,11,16,19,24,26]
private noncomputable def box303 : List (Fin 29) := [2,5,15,17,20,24,25]
private noncomputable def box304 : List (Fin 29) := [5,6,13,16,18,20,25]
private noncomputable def box305 : List (Fin 29) := [2,10,14,17,19,20,25]
private noncomputable def box306 : List (Fin 29) := [3,6,9,17,20,21,26]
private noncomputable def box307 : List (Fin 29) := [3,7,11,15,19,21,25]
private noncomputable def box308 : List (Fin 29) := [5,9,11,14,18,20,24]
private noncomputable def box309 : List (Fin 29) := [3,6,12,16,17,21,26]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(58,box18),(203,box299),(58,box300),(145,box17),(29,box301),(58,box302),(58,box303),(58,box304),(29,box305),(29,box306),(29,box307),(29,box308),(58,box309)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box310 : List (Fin 29) := [2,3,6,16,19,21,23]
private noncomputable def pos45 := box310 :: pos43
private noncomputable def neg45 := box310 :: neg0
private noncomputable def mask45 : Nat := unionDigits% 29 1 1 seedMask [3,5,8,13,17,19,22] [1,5,6,9,17,22,28] [4,6,8,11,13,19,23] [0,5,16,17,20,21,25] [5,7,8,11,13,18,22] [2,7,10,13,15,18,21] [1,4,8,10,12,23,28] [2,3,6,16,19,21,23]
private theorem cached45 : fullMask 1 box310 ||| mask43 = mask45 := by decide +kernel
private theorem eq45 : fullUnion 1 pos45 = mask45 := (congrArg (fun a => fullMask 1 box310 ||| a) eq43).trans cached45
private noncomputable def box311 : List (Fin 29) := [3,5,11,12,18,22,28]
private noncomputable def box312 : List (Fin 29) := [5,10,11,13,15,20,26]
private noncomputable def box313 : List (Fin 29) := [5,8,10,13,17,20,26]
private noncomputable def box314 : List (Fin 29) := [1,8,11,12,20,24,28]
private noncomputable def box315 : List (Fin 29) := [4,5,9,13,15,25,28]
private noncomputable def box316 : List (Fin 29) := [4,5,10,12,15,25,28]
private noncomputable def box317 : List (Fin 29) := [1,8,11,13,17,25,28]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(58,box18),(29,box311),(232,box310),(58,box312),(58,box313),(87,box19),(58,box314),(145,box17),(29,box315),(29,box316),(58,box317)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box318 : List (Fin 29) := [1,7,11,12,16,19,25]
private noncomputable def pos47 := box318 :: pos45
private noncomputable def neg47 := box318 :: neg0
private noncomputable def mask47 := fullMask 1 box318 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box318 ||| a) eq45
private noncomputable def box319 : List (Fin 29) := [4,6,10,17,20,22,24]
private noncomputable def box320 : List (Fin 29) := [2,6,9,13,18,23,28]
private noncomputable def box321 : List (Fin 29) := [4,5,9,15,20,22,26]
private noncomputable def box322 : List (Fin 29) := [4,6,9,15,18,21,26]
private noncomputable def box323 : List (Fin 29) := [2,5,8,16,19,23,28]
private noncomputable def box324 : List (Fin 29) := [2,5,13,14,17,22,28]
private noncomputable def box325 : List (Fin 29) := [3,5,8,13,18,23,28]
private noncomputable def box326 : List (Fin 29) := [4,6,8,15,19,22,26]
private noncomputable def box327 : List (Fin 29) := [3,5,12,15,17,23,26]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(29,box319),(174,box18),(58,box320),(232,box318),(29,box321),(87,box322),(29,box17),(87,box323),(29,box324),(29,box325),(29,box326),(29,box327)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box328 : List (Fin 29) := [1,4,7,15,17,22,26]
private noncomputable def pos49 := box328 :: pos47
private noncomputable def neg49 := box328 :: neg0
private noncomputable def mask49 := fullMask 1 box328 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box328 ||| a) eq47
private noncomputable def box329 : List (Fin 29) := [2,6,12,15,20,23,25]
private noncomputable def box330 : List (Fin 29) := [5,6,11,15,19,20,25]
private noncomputable def box331 : List (Fin 29) := [5,10,11,12,19,20,25]
private noncomputable def box332 : List (Fin 29) := [5,6,10,12,19,24,25]
private noncomputable def box333 : List (Fin 29) := [6,8,11,12,19,20,25]
private noncomputable def box334 : List (Fin 29) := [2,5,9,13,19,23,28]
private noncomputable def box335 : List (Fin 29) := [2,6,9,12,19,23,28]
private noncomputable def box336 : List (Fin 29) := [2,9,11,14,16,20,28]
private noncomputable def box337 : List (Fin 29) := [2,6,11,13,16,23,28]
private noncomputable def box338 : List (Fin 29) := [5,8,12,14,17,20,24]
private noncomputable def box339 : List (Fin 29) := [5,9,12,13,18,20,24]
private noncomputable def box340 : List (Fin 29) := [5,9,11,12,17,21,25]
private noncomputable def box341 : List (Fin 29) := [2,6,10,13,19,21,28]
private noncomputable def box342 : List (Fin 29) := [6,8,10,12,18,21,25]
private noncomputable def box343 : List (Fin 29) := [3,8,11,16,18,20,25]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(812,box18),(1305,box328),(145,box19),(58,box329),(58,box330),(29,box331),(87,box332),(290,box333),(522,box334),(29,box335),(58,box336),(261,box337),(261,box17),(87,box338),(232,box339),(116,box340),(203,box341),(87,box342),(348,box343),(58,box114)] [] 1218
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box344 : List (Fin 29) := [2,5,8,11,17,20,26]
private noncomputable def pos51 := box344 :: pos49
private noncomputable def neg51 := box344 :: neg0
private noncomputable def mask51 := fullMask 1 box344 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box344 ||| a) eq49
private noncomputable def box345 : List (Fin 29) := [1,7,9,16,19,23,28]
private noncomputable def box346 : List (Fin 29) := [1,6,13,15,19,23,27]
private noncomputable def box347 : List (Fin 29) := [4,7,9,13,19,22,25]
private noncomputable def box348 : List (Fin 29) := [3,7,11,13,19,22,25]
private noncomputable def box349 : List (Fin 29) := [4,6,10,13,18,23,25]
private noncomputable def box350 : List (Fin 29) := [4,6,11,16,18,22,24]
private noncomputable def box351 : List (Fin 29) := [4,6,12,13,16,19,28]
private noncomputable def box352 : List (Fin 29) := [4,7,14,15,16,23,24]
private noncomputable def box353 : List (Fin 29) := [1,4,12,16,22,23,28]
private noncomputable def box354 : List (Fin 29) := [1,10,14,16,19,23,25]
private noncomputable def box355 : List (Fin 29) := [1,9,12,16,21,23,25]
private noncomputable def box356 : List (Fin 29) := [3,9,12,15,16,21,25]
private noncomputable def box357 : List (Fin 29) := [3,6,12,15,19,21,25]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(638,box18),(812,box344),(116,box345),(145,box346),(435,box17),(58,box19),(145,box347),(58,box348),(261,box349),(116,box350),(174,box351),(58,box352),(58,box353),(116,box354),(58,box355),(58,box356),(58,box357)] [] 812
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box358 : List (Fin 29) := [1,5,10,15,19,21,24]
private noncomputable def pos53 := box358 :: pos51
private noncomputable def neg53 := box358 :: neg0
private noncomputable def mask53 := fullMask 1 box358 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box358 ||| a) eq51
private noncomputable def box359 : List (Fin 29) := [2,5,9,13,17,25,28]
private noncomputable def box360 : List (Fin 29) := [3,4,12,13,18,22,28]
private noncomputable def box361 : List (Fin 29) := [3,7,8,13,16,22,28]
private noncomputable def box362 : List (Fin 29) := [2,8,12,13,17,23,26]
private noncomputable def box363 : List (Fin 29) := [4,6,11,13,18,22,25]
private noncomputable def box364 : List (Fin 29) := [3,4,9,13,19,23,28]
private noncomputable def box365 : List (Fin 29) := [2,4,8,17,20,23,28]
private noncomputable def box366 : List (Fin 29) := [3,8,12,15,17,20,25]
private noncomputable def box367 : List (Fin 29) := [3,6,12,13,20,22,25]
private noncomputable def box368 : List (Fin 29) := [3,5,7,13,20,23,28]
private noncomputable def box369 : List (Fin 29) := [4,5,11,13,17,20,28]
private noncomputable def box370 : List (Fin 29) := [3,6,10,13,17,20,28]
private noncomputable def box371 : List (Fin 29) := [4,7,8,13,18,23,26]
private noncomputable def box372 : List (Fin 29) := [4,6,9,13,17,23,26]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(58,box359),(2262,box19),(986,box18),(5597,box358),(2871,box17),(290,box360),(145,box361),(319,box362),(29,box363),(290,box364),(1740,box365),(29,box325),(986,box366),(58,box367),(203,box368),(232,box369),(870,box370),(638,box371),(638,box372)] [(2262,box42)] 3857
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box373 : List (Fin 29) := [4,5,8,11,16,20,24]
private noncomputable def pos55 := box373 :: pos53
private noncomputable def neg55 := box373 :: neg0
private noncomputable def mask55 := fullMask 1 box373 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box373 ||| a) eq53
private noncomputable def box374 : List (Fin 29) := [1,2,12,19,23,25,28]
private noncomputable def box375 : List (Fin 29) := [2,7,11,13,15,22,28]
private noncomputable def box376 : List (Fin 29) := [3,10,12,14,19,21,23]
private noncomputable def box377 : List (Fin 29) := [2,3,10,16,21,23,28]
private noncomputable def box378 : List (Fin 29) := [2,6,10,15,19,23,26]
private noncomputable def box379 : List (Fin 29) := [2,7,9,13,18,21,28]
private noncomputable def box380 : List (Fin 29) := [1,10,13,16,19,21,26]
private noncomputable def box381 : List (Fin 29) := [1,6,12,15,18,22,28]
private noncomputable def box382 : List (Fin 29) := [2,6,11,13,20,23,26]
private noncomputable def box383 : List (Fin 29) := [3,9,12,15,17,19,25]
private noncomputable def box384 : List (Fin 29) := [1,3,13,17,19,25,28]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(174,box18),(638,box373),(29,box374),(58,box375),(522,box17),(58,box376),(116,box377),(174,box378),(29,box379),(87,box380),(58,box381),(203,box382),(29,box383),(232,box384),(174,box19)] [(29,box8),(29,box42)] 609
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box385 : List (Fin 29) := [4,8,9,12,15,17,22]
private noncomputable def pos57 := box385 :: pos55
private noncomputable def neg57 := box385 :: neg0
private noncomputable def mask57 := fullMask 1 box385 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box385 ||| a) eq55
private noncomputable def box386 : List (Fin 29) := [1,5,13,15,20,23,27]
private noncomputable def box387 : List (Fin 29) := [1,5,11,13,20,26,27]
private noncomputable def box388 : List (Fin 29) := [2,4,7,13,20,25,28]
private noncomputable def box389 : List (Fin 29) := [2,6,7,18,21,24,26]
private noncomputable def box390 : List (Fin 29) := [1,7,11,18,19,23,26]
private noncomputable def box391 : List (Fin 29) := [2,5,6,16,19,25,28]
private noncomputable def box392 : List (Fin 29) := [1,6,11,13,19,23,28]
private noncomputable def box393 : List (Fin 29) := [1,6,14,19,20,24,25]
private noncomputable def box394 : List (Fin 29) := [2,5,11,15,20,23,26]
private noncomputable def box395 : List (Fin 29) := [1,3,14,18,20,23,28]
private noncomputable def box396 : List (Fin 29) := [2,5,10,16,20,23,26]
private noncomputable def box397 : List (Fin 29) := [2,7,13,17,18,20,26]
private noncomputable def box398 : List (Fin 29) := [3,6,11,16,18,21,25]
private noncomputable def box399 : List (Fin 29) := [5,6,11,16,17,20,25]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(58,box386),(29,box387),(1218,box385),(1131,box18),(406,box388),(58,box389),(580,box390),(203,box19),(406,box391),(348,box392),(29,box393),(87,box394),(58,box395),(87,box396),(174,box397),(29,box398),(145,box399)] [] 1218
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box400 : List (Fin 29) := [2,4,6,9,13,25,28]
private noncomputable def pos59 := box400 :: pos57
private noncomputable def neg59 := box400 :: neg0
private noncomputable def mask59 := fullMask 1 box400 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box400 ||| a) eq57
private noncomputable def box401 : List (Fin 29) := [1,8,13,16,17,23,26]
private noncomputable def box402 : List (Fin 29) := [4,7,12,16,19,20,23]
private noncomputable def box403 : List (Fin 29) := [5,8,11,14,18,20,23]
private noncomputable def box404 : List (Fin 29) := [5,8,11,17,18,19,23]
private noncomputable def box405 : List (Fin 29) := [3,8,11,15,19,20,24]
private noncomputable def box406 : List (Fin 29) := [1,8,12,16,18,22,26]
private noncomputable def box407 : List (Fin 29) := [1,7,12,17,19,22,26]
private noncomputable def box408 : List (Fin 29) := [3,7,13,15,17,21,24]
private noncomputable def box409 : List (Fin 29) := [2,5,14,16,20,21,26]
private noncomputable def box410 : List (Fin 29) := [5,10,11,15,16,20,23]
private noncomputable def box411 : List (Fin 29) := [1,7,12,15,19,20,28]
private noncomputable def box412 : List (Fin 29) := [1,5,13,16,20,22,27]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(29,box19),(58,box17),(29,box401),(377,box400),(29,box402),(319,box18),(174,box403),(87,box404),(29,box405),(87,box406),(232,box407),(58,box408),(29,box409),(87,box410),(29,box411),(29,box412)] [] 406
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box413 : List (Fin 29) := [1,2,6,17,20,24,28]
private noncomputable def pos61 := box413 :: pos59
private noncomputable def neg61 := box413 :: neg0
private noncomputable def mask61 : Nat := unionDigits% 29 1 1 mask45 [1,7,11,12,16,19,25] [1,4,7,15,17,22,26] [2,5,8,11,17,20,26] [1,5,10,15,19,21,24] [4,5,8,11,16,20,24] [4,8,9,12,15,17,22] [2,4,6,9,13,25,28] [1,2,6,17,20,24,28]
private theorem cached61 : fullMask 1 box413 ||| mask59 = mask61 := by decide +kernel
private theorem eq61 : fullUnion 1 pos61 = mask61 := (congrArg (fun a => fullMask 1 box413 ||| a) eq59).trans cached61
private noncomputable def box414 : List (Fin 29) := [4,7,10,12,16,19,27]
private noncomputable def box415 : List (Fin 29) := [4,9,12,14,16,20,23]
private noncomputable def box416 : List (Fin 29) := [3,8,11,13,17,19,26]
private noncomputable def box417 : List (Fin 29) := [4,5,10,13,19,21,26]
private noncomputable def box418 : List (Fin 29) := [5,8,11,14,18,19,23]
private noncomputable def box419 : List (Fin 29) := [3,7,9,13,15,23,26]
private noncomputable def box420 : List (Fin 29) := [4,8,11,14,15,20,25]
private noncomputable def box421 : List (Fin 29) := [2,8,11,13,16,22,26]
private noncomputable def box422 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def box423 : List (Fin 29) := [4,8,11,13,16,21,24]
private noncomputable def box424 : List (Fin 29) := [4,7,12,13,18,22,23]
private noncomputable def box425 : List (Fin 29) := [3,6,11,12,19,22,25]
private noncomputable def box426 : List (Fin 29) := [3,5,10,12,16,21,28]
private noncomputable def box427 : List (Fin 29) := [3,5,11,15,18,22,25]
private noncomputable def box428 : List (Fin 29) := [1,8,12,16,18,23,25]
private noncomputable def box429 : List (Fin 29) := [2,8,11,15,17,21,25]
private noncomputable def box430 : List (Fin 29) := [3,7,11,12,17,21,26]
private noncomputable def box431 : List (Fin 29) := [1,8,10,12,19,23,27]
private noncomputable def box432 : List (Fin 29) := [4,8,11,14,17,21,23]
private noncomputable def box433 : List (Fin 29) := [4,8,9,12,16,23,25]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(174,box18),(203,box19),(58,box414),(87,box415),(812,box413),(638,box17),(87,box416),(377,box417),(116,box418),(174,box419),(116,box420),(145,box421),(116,box422),(29,box423),(87,box424),(29,box425),(203,box426),(319,box427),(58,box428),(58,box429),(29,box430),(145,box431),(29,box432),(116,box433)] [] 1015
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box434 : List (Fin 29) := [1,9,12,13,17,20,27]
private noncomputable def box435 : List (Fin 29) := [1,9,11,15,17,21,26]
private noncomputable def box436 : List (Fin 29) := [2,8,11,15,19,20,24]
private noncomputable def box437 : List (Fin 29) := [3,5,7,13,17,23,27]
private noncomputable def box438 : List (Fin 29) := [3,5,7,14,21,22,26]
private noncomputable def box439 : List (Fin 29) := [3,5,7,17,19,24,25]
private noncomputable def box440 : List (Fin 29) := [2,4,9,16,20,23,26]
private noncomputable def box441 : List (Fin 29) := [4,6,10,13,16,20,26]
private noncomputable def box442 : List (Fin 29) := [4,6,8,10,20,22,26]
private noncomputable def box443 : List (Fin 29) := [1,5,12,16,19,20,28]
private noncomputable def box444 : List (Fin 29) := [1,5,11,15,18,21,28]
private noncomputable def box445 : List (Fin 29) := [1,4,13,17,18,21,28]
private noncomputable def box446 : List (Fin 29) := [2,6,11,12,17,23,26]
private noncomputable def box447 : List (Fin 29) := [2,7,11,13,17,22,25]
private noncomputable def box448 : List (Fin 29) := [1,5,10,12,19,23,28]
private noncomputable def box449 : List (Fin 29) := [1,4,9,13,22,23,28]
private noncomputable def box450 : List (Fin 29) := [2,6,8,11,16,23,28]
private noncomputable def box451 : List (Fin 29) := [4,8,9,12,16,21,25]
private noncomputable def box452 : List (Fin 29) := [3,4,8,16,18,24,26]
private noncomputable def box453 : List (Fin 29) := [1,4,10,14,18,24,28]
private noncomputable def box454 : List (Fin 29) := [3,6,9,15,17,21,25]
private noncomputable def box455 : List (Fin 29) := [1,6,12,16,19,23,25]
private noncomputable def box456 : List (Fin 29) := [3,5,8,14,19,23,25]
private noncomputable def box457 : List (Fin 29) := [3,6,8,13,19,22,25]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(1885,box434),(957,box435),(7598,box436),(2581,box437),(87,box438),(3364,box439),(2668,box440),(5858,box441),(2900,box442),(9976,box17),(4466,box19),(1015,box443),(6844,box444),(2639,box445),(2523,box446),(5916,box447),(4669,box448),(2523,box449),(3219,box450),(1856,box451),(2465,box452),(1015,box453),(7482,box18),(2059,box454),(377,box455),(3364,box456),(522,box457)] [] 21924
private theorem checked63 : leaf63.checkCount tally 6 376740 mask61 pos61 neg0 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq61 checked63
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box413 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box400 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box385 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box373 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box358 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box344 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box328 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box318 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box310 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box299 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg0 := SignCertificate.splitExcludes box283 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box278 (by decide) ok41 ok40
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box42 (by decide) ok39 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box33 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box26 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box20 (by decide) ok3 ok2
private noncomputable def box458 : List (Fin 29) := [0,3,9,11,22,25,28]
private noncomputable def pos64 := box458 :: pos0
private noncomputable def neg64 := box458 :: seedNeg
private noncomputable def mask64 := fullMask 1 box458 ||| mask0
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box458 ||| a) eq0
private noncomputable def box459 : List (Fin 29) := [2,5,6,8,13,23,26]
private noncomputable def pos65 := box459 :: pos0
private noncomputable def neg65 := box459 :: neg64
private noncomputable def mask65 := fullMask 1 box459 ||| mask0
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box459 ||| a) eq0
private noncomputable def box460 : List (Fin 29) := [4,10,13,16,17,19,25]
private noncomputable def box461 : List (Fin 29) := [4,9,12,15,19,20,24]
private noncomputable def box462 : List (Fin 29) := [3,8,12,17,19,20,25]
private noncomputable def box463 : List (Fin 29) := [1,10,12,16,19,21,28]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(203,box459),(87,box460),(29,box461),(174,box18),(203,box17),(116,box462),(29,box463)] [] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask0 pos0 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos0 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq0 checked66
private noncomputable def box464 : List (Fin 29) := [1,6,10,12,16,18,26]
private noncomputable def pos67 := box464 :: pos65
private noncomputable def neg67 := box464 :: neg64
private noncomputable def mask67 := fullMask 1 box464 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box464 ||| a) eq65
private noncomputable def box465 : List (Fin 29) := [4,8,9,17,20,23,24]
private noncomputable def box466 : List (Fin 29) := [2,5,8,15,20,24,28]
private noncomputable def box467 : List (Fin 29) := [2,5,8,16,21,23,28]
private noncomputable def box468 : List (Fin 29) := [4,5,12,15,20,23,25]
private noncomputable def box469 : List (Fin 29) := [5,7,8,16,19,24,25]
private noncomputable def box470 : List (Fin 29) := [5,8,9,14,19,21,25]
private noncomputable def box471 : List (Fin 29) := [4,7,14,16,17,22,24]
private noncomputable def box472 : List (Fin 29) := [4,7,8,16,22,23,25]
private noncomputable def box473 : List (Fin 29) := [4,7,8,14,17,21,28]
private noncomputable def box474 : List (Fin 29) := [4,5,8,15,17,23,28]
private noncomputable def box475 : List (Fin 29) := [5,7,9,15,17,24,25]
private noncomputable def box476 : List (Fin 29) := [4,8,11,14,17,21,25]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(754,box458),(2697,box464),(116,box465),(406,box466),(174,box467),(1073,box18),(783,box468),(870,box17),(174,box469),(58,box470),(29,box471),(174,box472),(174,box473),(203,box474),(29,box475),(348,box476),(377,box29)] [(870,box19)] 1827
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box477 : List (Fin 29) := [2,7,12,13,16,18,20]
private noncomputable def pos69 := box477 :: pos67
private noncomputable def neg69 := box477 :: neg64
private noncomputable def mask69 := fullMask 1 box477 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box477 ||| a) eq67
private noncomputable def box478 : List (Fin 29) := [4,6,8,15,19,24,26]
private noncomputable def box479 : List (Fin 29) := [4,6,10,14,17,23,26]
private noncomputable def box480 : List (Fin 29) := [5,6,8,17,19,22,26]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(203,box458),(232,box477),(174,box18),(29,box17),(29,box478),(58,box479),(116,box480)] [] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box481 : List (Fin 29) := [1,2,5,10,20,24,28]
private noncomputable def pos71 := box481 :: pos69
private noncomputable def neg71 := box481 :: neg64
private noncomputable def mask71 := fullMask 1 box481 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box481 ||| a) eq69
private noncomputable def box482 : List (Fin 29) := [6,8,12,14,16,19,26]
private noncomputable def box483 : List (Fin 29) := [4,9,13,16,17,19,25]
private noncomputable def box484 : List (Fin 29) := [3,6,11,13,19,23,26]
private noncomputable def box485 : List (Fin 29) := [4,6,12,15,17,23,25]
private noncomputable def box486 : List (Fin 29) := [4,8,12,17,19,21,23]
private noncomputable def box487 : List (Fin 29) := [4,6,9,16,19,21,26]
private noncomputable def box488 : List (Fin 29) := [3,8,11,15,17,22,25]
private noncomputable def box489 : List (Fin 29) := [4,8,10,15,16,21,26]
private noncomputable def box490 : List (Fin 29) := [4,8,12,15,16,21,25]
private noncomputable def box491 : List (Fin 29) := [3,10,12,13,17,21,26]
private noncomputable def box492 : List (Fin 29) := [3,6,12,16,17,22,26]
private noncomputable def box493 : List (Fin 29) := [3,8,13,15,17,21,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(406,box481),(406,box17),(29,box482),(87,box483),(203,box484),(58,box485),(58,box486),(29,box487),(29,box488),(58,box489),(145,box490),(29,box491),(58,box492),(87,box493)] [] 406
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box494 : List (Fin 29) := [4,7,8,12,13,16,22]
private noncomputable def pos73 := box494 :: pos71
private noncomputable def neg73 := box494 :: neg64
private noncomputable def mask73 := fullMask 1 box494 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box494 ||| a) eq71
private noncomputable def box495 : List (Fin 29) := [1,6,13,15,19,23,28]
private noncomputable def box496 : List (Fin 29) := [2,10,14,16,19,20,26]
private noncomputable def box497 : List (Fin 29) := [1,5,11,15,20,25,28]
private noncomputable def box498 : List (Fin 29) := [1,5,9,18,20,25,28]
private noncomputable def box499 : List (Fin 29) := [2,6,11,17,19,23,26]
private noncomputable def box500 : List (Fin 29) := [2,6,12,17,18,24,26]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(29,box495),(232,box494),(29,box496),(29,box497),(203,box18),(145,box498),(145,box499),(29,box500)] [] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box501 : List (Fin 29) := [2,4,5,12,15,17,28]
private noncomputable def pos75 := box501 :: pos73
private noncomputable def neg75 := box501 :: neg64
private noncomputable def mask75 := fullMask 1 box501 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box501 ||| a) eq73
private noncomputable def box502 : List (Fin 29) := [6,8,10,12,19,21,25]
private noncomputable def box503 : List (Fin 29) := [3,8,11,13,18,23,25]
private noncomputable def box504 : List (Fin 29) := [3,9,11,15,19,20,25]
private noncomputable def box505 : List (Fin 29) := [1,10,11,16,20,24,26]
private noncomputable def box506 : List (Fin 29) := [3,7,11,16,20,22,24]
private noncomputable def box507 : List (Fin 29) := [1,8,11,18,21,23,26]
private noncomputable def box508 : List (Fin 29) := [3,7,11,13,20,21,26]
private noncomputable def box509 : List (Fin 29) := [1,7,13,17,20,24,26]
private noncomputable def box510 : List (Fin 29) := [3,7,9,16,19,23,25]
private noncomputable def box511 : List (Fin 29) := [3,6,9,17,19,24,25]
private noncomputable def box512 : List (Fin 29) := [1,9,13,17,21,24,25]
private noncomputable def box513 : List (Fin 29) := [4,6,10,13,20,23,25]
private noncomputable def box514 : List (Fin 29) := [3,6,10,15,19,23,25]
private noncomputable def box515 : List (Fin 29) := [3,6,11,15,19,22,25]
private noncomputable def box516 : List (Fin 29) := [1,8,13,16,19,24,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(87,box458),(3248,box501),(522,box502),(841,box18),(2407,box17),(145,box503),(261,box504),(348,box505),(464,box506),(1421,box507),(232,box508),(87,box509),(145,box510),(116,box511),(232,box512),(870,box513),(667,box514),(290,box515),(1160,box516)] [(87,box5)] 3248
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box517 : List (Fin 29) := [1,3,10,13,17,23,24]
private noncomputable def pos77 := box517 :: pos75
private noncomputable def neg77 := box517 :: neg64
private noncomputable def mask77 : Nat := unionDigits% 29 1 1 seedMask [0,6,12,15,16,25,26] [2,5,6,8,13,23,26] [1,6,10,12,16,18,26] [2,7,12,13,16,18,20] [1,2,5,10,20,24,28] [4,7,8,12,13,16,22] [2,4,5,12,15,17,28] [1,3,10,13,17,23,24]
private theorem cached77 : fullMask 1 box517 ||| mask75 = mask77 := by decide +kernel
private theorem eq77 : fullUnion 1 pos77 = mask77 := (congrArg (fun a => fullMask 1 box517 ||| a) eq75).trans cached77
private noncomputable def box518 : List (Fin 29) := [5,6,8,14,18,20,28]
private noncomputable def box519 : List (Fin 29) := [4,6,7,16,19,21,28]
private noncomputable def box520 : List (Fin 29) := [2,8,11,15,20,21,26]
private noncomputable def box521 : List (Fin 29) := [3,5,8,16,20,25,26]
private noncomputable def box522 : List (Fin 29) := [2,5,8,16,19,26,27]
private noncomputable def box523 : List (Fin 29) := [5,6,10,12,16,21,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(29,box458),(174,box17),(290,box517),(58,box518),(29,box104),(29,box519),(87,box520),(29,box521),(29,box522),(87,box523)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box524 : List (Fin 29) := [1,4,6,12,15,22,28]
private noncomputable def pos79 := box524 :: pos77
private noncomputable def neg79 := box524 :: neg64
private noncomputable def mask79 := fullMask 1 box524 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box524 ||| a) eq77
private noncomputable def box525 : List (Fin 29) := [2,8,10,16,20,23,25]
private noncomputable def box526 : List (Fin 29) := [5,8,9,16,18,20,25]
private noncomputable def box527 : List (Fin 29) := [3,8,11,13,18,21,26]
private noncomputable def box528 : List (Fin 29) := [2,9,13,15,19,21,25]
private noncomputable def box529 : List (Fin 29) := [2,8,13,17,19,20,26]
private noncomputable def box530 : List (Fin 29) := [3,5,11,16,19,24,25]
private noncomputable def box531 : List (Fin 29) := [2,7,11,17,19,23,25]
private noncomputable def box532 : List (Fin 29) := [2,8,11,15,17,24,26]
private noncomputable def box533 : List (Fin 29) := [2,5,13,17,19,23,26]
private noncomputable def box534 : List (Fin 29) := [5,9,10,13,19,21,24]
private noncomputable def box535 : List (Fin 29) := [3,8,10,15,18,20,26]
private noncomputable def box536 : List (Fin 29) := [5,7,11,13,17,20,26]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(203,box524),(116,box18),(29,box525),(58,box526),(87,box17),(29,box527),(29,box528),(29,box529),(29,box530),(58,box531),(29,box532),(29,box533),(29,box534),(29,box535),(58,box536)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box537 : List (Fin 29) := [4,5,8,12,15,17,25]
private noncomputable def pos81 := box537 :: pos79
private noncomputable def neg81 := box537 :: neg64
private noncomputable def mask81 := fullMask 1 box537 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box537 ||| a) eq79
private noncomputable def box538 : List (Fin 29) := [1,6,11,16,18,24,28]
private noncomputable def box539 : List (Fin 29) := [1,7,13,17,20,23,26]
private noncomputable def box540 : List (Fin 29) := [2,7,11,13,21,23,26]
private noncomputable def box541 : List (Fin 29) := [2,6,11,16,19,20,28]
private noncomputable def box542 : List (Fin 29) := [2,6,9,12,20,23,28]
private noncomputable def box543 : List (Fin 29) := [2,10,13,16,18,23,24]
private noncomputable def box544 : List (Fin 29) := [1,11,12,13,18,23,28]
private noncomputable def box545 : List (Fin 29) := [2,6,11,17,19,22,26]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(29,box538),(58,box458),(696,box537),(406,box17),(551,box18),(87,box78),(261,box539),(58,box540),(145,box541),(116,box542),(29,box543),(29,box544),(174,box545)] [(116,box5)] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box546 : List (Fin 29) := [3,4,5,12,19,21,24]
private noncomputable def pos83 := box546 :: pos81
private noncomputable def neg83 := box546 :: neg64
private noncomputable def mask83 := fullMask 1 box546 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box546 ||| a) eq81
private noncomputable def box547 : List (Fin 29) := [1,6,11,16,17,25,28]
private noncomputable def box548 : List (Fin 29) := [2,8,11,14,17,23,26]
private noncomputable def box549 : List (Fin 29) := [1,6,10,13,20,25,28]
private noncomputable def box550 : List (Fin 29) := [2,6,10,16,19,23,26]
private noncomputable def box551 : List (Fin 29) := [2,8,12,15,16,20,28]
private noncomputable def box552 : List (Fin 29) := [2,9,10,15,17,23,26]
private noncomputable def box553 : List (Fin 29) := [1,8,13,15,16,24,28]
private noncomputable def box554 : List (Fin 29) := [6,8,11,13,16,20,25]
private noncomputable def box555 : List (Fin 29) := [1,9,13,16,18,23,26]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(58,box547),(203,box546),(203,box17),(116,box548),(87,box549),(29,box550),(29,box551),(29,box552),(29,box553),(29,box554),(29,box555)] [] 203
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box556 : List (Fin 29) := [1,4,11,16,19,20,23]
private noncomputable def pos85 := box556 :: pos83
private noncomputable def neg85 := box556 :: neg64
private noncomputable def mask85 := fullMask 1 box556 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box556 ||| a) eq83
private noncomputable def box557 : List (Fin 29) := [2,5,11,17,21,24,25]
private noncomputable def box558 : List (Fin 29) := [3,6,13,15,18,21,25]
private noncomputable def box559 : List (Fin 29) := [5,6,10,14,17,22,25]
private noncomputable def box560 : List (Fin 29) := [3,6,10,14,17,21,27]
private noncomputable def box561 : List (Fin 29) := [3,6,8,15,17,21,28]
private noncomputable def box562 : List (Fin 29) := [5,7,10,12,15,24,26]
private noncomputable def box563 : List (Fin 29) := [3,6,11,13,17,24,26]
private noncomputable def box564 : List (Fin 29) := [3,7,11,13,17,22,26]
private noncomputable def box565 : List (Fin 29) := [5,7,12,13,15,21,26]
private noncomputable def box566 : List (Fin 29) := [2,5,10,13,17,25,28]
private noncomputable def box567 : List (Fin 29) := [2,6,10,13,16,24,28]
private noncomputable def box568 : List (Fin 29) := [2,6,9,13,18,25,27]
private noncomputable def box569 : List (Fin 29) := [2,6,8,15,21,25,26]
private noncomputable def box570 : List (Fin 29) := [2,5,9,15,17,24,28]
private noncomputable def box571 : List (Fin 29) := [5,8,10,13,15,24,25]
private noncomputable def box572 : List (Fin 29) := [3,5,8,13,17,24,28]
private noncomputable def box573 : List (Fin 29) := [5,6,10,12,18,22,26]
private noncomputable def box574 : List (Fin 29) := [5,8,11,12,15,22,26]
private noncomputable def box575 : List (Fin 29) := [2,8,12,14,18,21,26]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(87,box557),(551,box458),(2639,box556),(1595,box17),(29,box558),(29,box559),(116,box560),(580,box561),(696,box562),(145,box563),(174,box564),(174,box565),(522,box566),(377,box567),(435,box568),(754,box569),(493,box18),(58,box570),(232,box571),(551,box572),(174,box573),(116,box574),(406,box575)] [] 2639
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box576 : List (Fin 29) := [2,6,8,10,18,20,24]
private noncomputable def pos87 := box576 :: pos85
private noncomputable def neg87 := box576 :: neg64
private noncomputable def mask87 := fullMask 1 box576 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box576 ||| a) eq85
private noncomputable def box577 : List (Fin 29) := [1,5,11,16,19,23,28]
private noncomputable def box578 : List (Fin 29) := [1,7,13,15,19,22,27]
private noncomputable def box579 : List (Fin 29) := [3,7,13,14,17,21,25]
private noncomputable def box580 : List (Fin 29) := [1,7,14,15,17,22,28]
private noncomputable def box581 : List (Fin 29) := [3,7,11,15,16,21,26]
private noncomputable def box582 : List (Fin 29) := [4,11,13,15,16,21,23]
private noncomputable def box583 : List (Fin 29) := [1,11,13,15,17,25,26]
private noncomputable def box584 : List (Fin 29) := [4,7,11,13,15,19,28]
private noncomputable def box585 : List (Fin 29) := [1,4,12,17,21,23,28]
private noncomputable def box586 : List (Fin 29) := [1,9,12,15,17,23,27]
private noncomputable def box587 : List (Fin 29) := [4,7,9,13,16,23,26]
private noncomputable def box588 : List (Fin 29) := [4,5,13,16,17,21,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(377,box458),(1015,box576),(348,box577),(319,box327),(58,box578),(464,box17),(29,box579),(116,box580),(29,box581),(116,box582),(464,box18),(145,box583),(145,box584),(29,box585),(29,box586),(174,box587),(348,box588)] [] 1015
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box589 : List (Fin 29) := [2,6,12,15,16,18,23]
private noncomputable def pos89 := box589 :: pos87
private noncomputable def neg89 := box589 :: neg64
private noncomputable def mask89 := fullMask 1 box589 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box589 ||| a) eq87
private noncomputable def box590 : List (Fin 29) := [5,8,10,13,17,19,26]
private noncomputable def box591 : List (Fin 29) := [5,7,8,13,20,21,26]
private noncomputable def box592 : List (Fin 29) := [4,5,8,15,20,23,26]
private noncomputable def box593 : List (Fin 29) := [1,5,8,16,20,25,28]
private noncomputable def box594 : List (Fin 29) := [4,7,11,13,17,20,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(145,box458),(58,box17),(232,box589),(58,box590),(58,box591),(29,box592),(145,box18),(58,box593),(58,box594)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box595 : List (Fin 29) := [2,7,8,13,15,17,26]
private noncomputable def pos91 := box595 :: pos89
private noncomputable def neg91 := box595 :: neg64
private noncomputable def mask91 := fullMask 1 box595 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box595 ||| a) eq89
private noncomputable def box596 : List (Fin 29) := [1,5,12,16,18,23,28]
private noncomputable def box597 : List (Fin 29) := [4,6,11,16,19,21,24]
private noncomputable def box598 : List (Fin 29) := [5,6,10,14,18,21,25]
private noncomputable def box599 : List (Fin 29) := [4,9,12,15,18,20,23]
private noncomputable def box600 : List (Fin 29) := [1,5,16,18,20,23,26]
private noncomputable def box601 : List (Fin 29) := [4,6,14,17,19,20,24]
private noncomputable def box602 : List (Fin 29) := [4,6,12,15,19,20,25]
private noncomputable def box603 : List (Fin 29) := [5,6,10,12,20,22,25]
private noncomputable def box604 : List (Fin 29) := [1,6,11,16,19,23,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(232,box458),(406,box595),(203,box596),(261,box18),(116,box597),(29,box598),(87,box17),(29,box599),(87,box600),(29,box601),(145,box602),(116,box603),(58,box604)] [(29,box5),(87,box19)] 406
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box605 : List (Fin 29) := [2,5,8,11,15,22,26]
private noncomputable def pos93 := box605 :: pos91
private noncomputable def neg93 := box605 :: neg64
private noncomputable def mask93 : Nat := unionDigits% 29 1 1 mask77 [1,4,6,12,15,22,28] [4,5,8,12,15,17,25] [3,4,5,12,19,21,24] [1,4,11,16,19,20,23] [2,6,8,10,18,20,24] [2,6,12,15,16,18,23] [2,7,8,13,15,17,26] [2,5,8,11,15,22,26]
private theorem cached93 : fullMask 1 box605 ||| mask91 = mask93 := by decide +kernel
private theorem eq93 : fullUnion 1 pos93 = mask93 := (congrArg (fun a => fullMask 1 box605 ||| a) eq91).trans cached93
private noncomputable def box606 : List (Fin 29) := [3,6,13,17,19,20,25]
private noncomputable def box607 : List (Fin 29) := [3,6,9,13,18,20,28]
private noncomputable def box608 : List (Fin 29) := [4,7,10,16,17,20,25]
private noncomputable def box609 : List (Fin 29) := [4,6,9,12,17,20,28]
private noncomputable def box610 : List (Fin 29) := [1,4,12,16,19,24,28]
private noncomputable def box611 : List (Fin 29) := [1,7,10,13,19,23,28]
private noncomputable def box612 : List (Fin 29) := [1,6,12,16,17,23,28]
private noncomputable def box613 : List (Fin 29) := [1,6,13,17,18,21,28]
private noncomputable def box614 : List (Fin 29) := [4,5,12,16,19,21,25]
private noncomputable def box615 : List (Fin 29) := [1,9,13,16,19,23,25]
private noncomputable def box616 : List (Fin 29) := [4,9,11,13,18,20,24]
private noncomputable def box617 : List (Fin 29) := [1,7,12,18,21,23,25]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(203,box605),(87,box17),(58,box606),(29,box607),(58,box608),(29,box609),(58,box610),(116,box18),(29,box611),(29,box612),(29,box613),(29,box614),(29,box615),(29,box616),(29,box617)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box618 : List (Fin 29) := [1,5,8,13,18,23,26]
private noncomputable def pos95 := box618 :: pos93
private noncomputable def neg95 := box618 :: neg64
private noncomputable def mask95 := fullMask 1 box618 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box618 ||| a) eq93
private noncomputable def box619 : List (Fin 29) := [2,4,9,17,19,22,28]
private noncomputable def box620 : List (Fin 29) := [2,4,9,15,17,25,28]
private noncomputable def box621 : List (Fin 29) := [2,4,9,14,18,24,28]
private noncomputable def box622 : List (Fin 29) := [2,6,8,16,19,21,28]
private noncomputable def box623 : List (Fin 29) := [4,6,7,16,19,20,28]
private noncomputable def box624 : List (Fin 29) := [4,7,12,15,17,20,24]
private noncomputable def box625 : List (Fin 29) := [4,7,10,15,17,20,25]
private noncomputable def box626 : List (Fin 29) := [3,7,10,11,16,21,28]
private noncomputable def box627 : List (Fin 29) := [4,7,11,14,16,21,25]
private noncomputable def box628 : List (Fin 29) := [3,6,11,16,17,22,25]
private noncomputable def box629 : List (Fin 29) := [2,6,10,15,16,22,28]
private noncomputable def box630 : List (Fin 29) := [4,6,11,15,16,19,27]
private noncomputable def box631 : List (Fin 29) := [2,9,12,16,19,20,25]
private noncomputable def box632 : List (Fin 29) := [6,9,11,12,15,20,25]
private noncomputable def box633 : List (Fin 29) := [4,6,10,14,18,21,25]
private noncomputable def box634 : List (Fin 29) := [2,6,12,14,18,21,27]
private noncomputable def box635 : List (Fin 29) := [2,6,11,17,20,22,25]
private noncomputable def box636 : List (Fin 29) := [4,6,10,12,17,19,28]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(522,box619),(551,box620),(58,box621),(1682,box458),(3973,box18),(1653,box17),(580,box622),(7308,box618),(174,box623),(3277,box624),(435,box625),(1131,box626),(638,box627),(522,box628),(1769,box629),(754,box630),(1740,box631),(522,box632),(58,box633),(928,box634),(1160,box635),(841,box636)] [] 7308
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box637 : List (Fin 29) := [3,5,8,10,13,17,28]
private noncomputable def pos97 := box637 :: pos95
private noncomputable def neg97 := box637 :: neg64
private noncomputable def mask97 := fullMask 1 box637 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box637 ||| a) eq95
private noncomputable def box638 : List (Fin 29) := [4,6,12,13,19,20,25]
private noncomputable def box639 : List (Fin 29) := [1,6,14,18,20,23,25]
private noncomputable def box640 : List (Fin 29) := [1,4,9,16,19,25,28]
private noncomputable def box641 : List (Fin 29) := [2,4,11,16,20,24,26]
private noncomputable def box642 : List (Fin 29) := [1,9,12,18,21,22,24]
private noncomputable def box643 : List (Fin 29) := [2,6,11,14,19,23,26]
private noncomputable def box644 : List (Fin 29) := [2,5,12,15,19,23,26]
private noncomputable def box645 : List (Fin 29) := [2,6,12,17,18,23,25]
private noncomputable def box646 : List (Fin 29) := [2,6,11,15,21,22,25]
private noncomputable def box647 : List (Fin 29) := [2,6,12,15,20,22,25]
private noncomputable def box648 : List (Fin 29) := [1,7,12,16,21,23,25]
private noncomputable def box649 : List (Fin 29) := [1,9,12,16,19,21,26]
private noncomputable def box650 : List (Fin 29) := [4,6,12,15,17,21,24]
private noncomputable def box651 : List (Fin 29) := [1,8,12,15,19,22,26]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(290,box17),(377,box637),(29,box638),(145,box639),(29,box640),(116,box18),(203,box641),(29,box642),(87,box643),(29,box644),(29,box645),(29,box646),(29,box647),(116,box648),(58,box649),(58,box650),(29,box651)] [] 406
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box652 : List (Fin 29) := [1,5,12,16,19,21,24]
private noncomputable def pos99 := box652 :: pos97
private noncomputable def neg99 := box652 :: neg64
private noncomputable def mask99 := fullMask 1 box652 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box652 ||| a) eq97
private noncomputable def box653 : List (Fin 29) := [2,5,10,15,17,23,27]
private noncomputable def box654 : List (Fin 29) := [4,6,10,13,17,18,28]
private noncomputable def box655 : List (Fin 29) := [2,6,10,12,17,22,28]
private noncomputable def box656 : List (Fin 29) := [2,6,8,13,17,24,28]
private noncomputable def box657 : List (Fin 29) := [2,4,13,15,20,23,26]
private noncomputable def box658 : List (Fin 29) := [2,6,8,15,18,23,27]
private noncomputable def box659 : List (Fin 29) := [2,8,11,13,17,20,27]
private noncomputable def box660 : List (Fin 29) := [2,6,11,14,17,20,28]
private noncomputable def box661 : List (Fin 29) := [3,8,9,14,17,20,26]
private noncomputable def box662 : List (Fin 29) := [3,6,8,14,17,20,28]
private noncomputable def box663 : List (Fin 29) := [4,8,10,13,17,21,23]
private noncomputable def box664 : List (Fin 29) := [2,7,10,12,15,23,28]
private noncomputable def box665 : List (Fin 29) := [2,6,10,15,17,25,26]
private noncomputable def box666 : List (Fin 29) := [4,7,10,13,17,19,26]
private noncomputable def box667 : List (Fin 29) := [4,7,11,13,15,20,26]
private noncomputable def box668 : List (Fin 29) := [4,6,10,13,14,20,28]
private noncomputable def box669 : List (Fin 29) := [4,6,13,14,16,20,25]
private noncomputable def box670 : List (Fin 29) := [2,4,7,14,18,26,28]
private noncomputable def box671 : List (Fin 29) := [4,6,8,14,18,23,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(667,box17),(1218,box458),(116,box18),(1653,box652),(174,box653),(29,box654),(232,box655),(145,box656),(174,box657),(812,box658),(58,box659),(29,box660),(464,box661),(29,box662),(58,box663),(58,box664),(87,box665),(522,box666),(522,box667),(29,box668),(174,box669),(58,box670),(261,box671)] [] 1827
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box672 : List (Fin 29) := [1,4,8,9,20,26,28]
private noncomputable def pos101 := box672 :: pos99
private noncomputable def neg101 := box672 :: neg64
private noncomputable def mask101 := fullMask 1 box672 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box672 ||| a) eq99
private noncomputable def box673 : List (Fin 29) := [4,6,11,15,17,21,23]
private noncomputable def box674 : List (Fin 29) := [1,5,7,16,20,24,28]
private noncomputable def box675 : List (Fin 29) := [3,7,10,13,16,22,25]
private noncomputable def box676 : List (Fin 29) := [3,8,12,13,16,19,25]
private noncomputable def box677 : List (Fin 29) := [2,4,8,13,17,25,28]
private noncomputable def box678 : List (Fin 29) := [1,6,10,16,18,21,28]
private noncomputable def box679 : List (Fin 29) := [4,8,10,12,16,20,24]
private noncomputable def box680 : List (Fin 29) := [2,6,11,15,19,22,25]
private noncomputable def box681 : List (Fin 29) := [2,7,12,14,17,23,25]
private noncomputable def box682 : List (Fin 29) := [3,6,12,14,17,20,25]
private noncomputable def box683 : List (Fin 29) := [1,5,10,15,18,23,28]
private noncomputable def box684 : List (Fin 29) := [5,7,11,13,17,19,23]
private noncomputable def box685 : List (Fin 29) := [5,7,9,13,16,20,24]
private noncomputable def box686 : List (Fin 29) := [2,6,10,16,18,24,25]
private noncomputable def box687 : List (Fin 29) := [2,6,12,15,18,21,26]
private noncomputable def box688 : List (Fin 29) := [2,5,12,16,18,22,26]
private noncomputable def box689 : List (Fin 29) := [1,8,12,15,17,23,26]
private noncomputable def box690 : List (Fin 29) := [1,6,9,16,17,23,28]
private noncomputable def box691 : List (Fin 29) := [4,7,11,13,16,20,24]
private noncomputable def box692 : List (Fin 29) := [4,6,12,13,16,20,25]
private noncomputable def box693 : List (Fin 29) := [1,8,13,15,18,21,26]
private noncomputable def box694 : List (Fin 29) := [4,8,12,15,17,18,23]
private noncomputable def box695 : List (Fin 29) := [2,8,11,13,18,22,25]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(58,box673),(319,box17),(145,box674),(58,box675),(174,box676),(58,box677),(58,box678),(29,box679),(812,box672),(1102,box18),(580,box680),(116,box681),(87,box682),(145,box683),(667,box684),(87,box685),(29,box686),(174,box687),(377,box688),(29,box689),(203,box690),(29,box691),(232,box692),(29,box693),(203,box694),(87,box695)] [] 1421
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box696 : List (Fin 29) := [1,6,10,15,18,21,27]
private noncomputable def box697 : List (Fin 29) := [1,6,10,13,21,23,26]
private noncomputable def box698 : List (Fin 29) := [1,6,10,12,18,21,28]
private noncomputable def box699 : List (Fin 29) := [1,8,11,12,15,20,28]
private noncomputable def box700 : List (Fin 29) := [2,4,5,13,21,24,28]
private noncomputable def box701 : List (Fin 29) := [4,5,11,13,17,19,25]
private noncomputable def box702 : List (Fin 29) := [4,5,11,14,16,20,24]
private noncomputable def box703 : List (Fin 29) := [1,11,12,14,18,19,25]
private noncomputable def box704 : List (Fin 29) := [3,7,9,10,15,19,28]
private noncomputable def box705 : List (Fin 29) := [7,8,9,15,17,19,20]
private noncomputable def box706 : List (Fin 29) := [5,8,9,10,18,20,23]
private noncomputable def box707 : List (Fin 29) := [3,7,8,9,20,23,26]
private noncomputable def box708 : List (Fin 29) := [3,7,8,17,19,20,23]
private noncomputable def box709 : List (Fin 29) := [0,2,8,17,24,26,28]
private noncomputable def box710 : List (Fin 29) := [0,2,14,16,22,26,27]
private noncomputable def box711 : List (Fin 29) := [5,6,8,12,16,20,25]
private noncomputable def box712 : List (Fin 29) := [4,6,9,12,14,22,25]
private noncomputable def box713 : List (Fin 29) := [3,6,9,12,17,22,24]
private noncomputable def box714 : List (Fin 29) := [3,6,8,13,18,22,24]
private noncomputable def box715 : List (Fin 29) := [5,6,9,12,16,19,24]
private noncomputable def box716 : List (Fin 29) := [3,6,8,11,19,22,25]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(1566,box696),(928,box697),(1044,box698),(406,box699),(1131,box700),(1595,box701),(1160,box702),(725,box703),(522,box704),(1015,box705),(319,box706),(203,box707),(899,box708),(435,box709),(3103,box710),(203,box711),(1131,box458),(841,box712),(725,box713),(1015,box714),(203,box715),(174,box716)] [] 4669
private theorem checked103 : leaf103.checkCount tally 6 376740 mask101 pos101 neg64 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq101 checked103
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg64 := SignCertificate.splitExcludes box672 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg64 := SignCertificate.splitExcludes box652 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg64 := SignCertificate.splitExcludes box637 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg64 := SignCertificate.splitExcludes box618 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg64 := SignCertificate.splitExcludes box605 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg64 := SignCertificate.splitExcludes box595 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg64 := SignCertificate.splitExcludes box589 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg64 := SignCertificate.splitExcludes box576 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg64 := SignCertificate.splitExcludes box556 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg64 := SignCertificate.splitExcludes box546 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg64 := SignCertificate.splitExcludes box537 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg64 := SignCertificate.splitExcludes box524 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg64 := SignCertificate.splitExcludes box517 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg64 := SignCertificate.splitExcludes box501 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg64 := SignCertificate.splitExcludes box494 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg64 := SignCertificate.splitExcludes box481 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg64 := SignCertificate.splitExcludes box477 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg64 := SignCertificate.splitExcludes box464 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos0 neg64 := SignCertificate.splitExcludes box459 (by decide) ok67 ok66
private noncomputable def box717 : List (Fin 29) := [1,2,6,11,20,23,28]
private noncomputable def pos104 := box717 :: pos64
private noncomputable def neg104 := box717 :: seedNeg
private noncomputable def mask104 := fullMask 1 box717 ||| mask64
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box717 ||| a) eq64
private noncomputable def box718 : List (Fin 29) := [5,8,9,15,16,21,26]
private noncomputable def box719 : List (Fin 29) := [4,8,9,13,16,24,26]
private noncomputable def box720 : List (Fin 29) := [4,8,12,16,18,19,25]
private noncomputable def box721 : List (Fin 29) := [5,9,11,15,17,19,25]
private noncomputable def box722 : List (Fin 29) := [4,8,12,14,17,19,26]
private noncomputable def box723 : List (Fin 29) := [5,8,12,13,17,19,26]
private noncomputable def box724 : List (Fin 29) := [4,7,10,15,17,22,25]
private noncomputable def box725 : List (Fin 29) := [3,5,13,16,18,22,26]
private noncomputable def box726 : List (Fin 29) := [3,5,10,15,19,24,26]
private noncomputable def box727 : List (Fin 29) := [3,7,12,15,18,21,25]
private noncomputable def box728 : List (Fin 29) := [5,9,13,14,16,21,24]
private noncomputable def box729 : List (Fin 29) := [4,5,13,16,19,22,25]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(406,box717),(232,box18),(29,box718),(87,box719),(174,box17),(87,box720),(58,box721),(58,box722),(145,box723),(145,box724),(58,box725),(29,box726),(87,box727),(58,box728),(29,box729)] [] 406
private theorem checked105 : leaf105.checkCount tally 6 376740 mask64 pos64 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos64 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq64 checked105
private noncomputable def box730 : List (Fin 29) := [1,6,8,13,16,22,23]
private noncomputable def pos106 := box730 :: pos104
private noncomputable def neg106 := box730 :: seedNeg
private noncomputable def mask106 := fullMask 1 box730 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box730 ||| a) eq104
private noncomputable def box731 : List (Fin 29) := [4,9,11,12,19,20,26]
private noncomputable def box732 : List (Fin 29) := [3,5,9,15,18,21,28]
private noncomputable def box733 : List (Fin 29) := [4,5,11,15,17,20,28]
private noncomputable def box734 : List (Fin 29) := [4,5,10,15,18,20,28]
private noncomputable def box735 : List (Fin 29) := [2,7,12,17,19,20,27]
private noncomputable def box736 : List (Fin 29) := [2,5,11,12,18,26,28]
private noncomputable def box737 : List (Fin 29) := [4,7,11,16,18,19,26]
private noncomputable def box738 : List (Fin 29) := [2,5,10,18,20,25,26]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(58,box731),(29,box732),(174,box18),(290,box730),(29,box733),(58,box734),(29,box735),(58,box736),(29,box17),(58,box737),(29,box738)] [] 203
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box739 : List (Fin 29) := [2,5,8,12,16,19,26]
private noncomputable def pos108 := box739 :: pos106
private noncomputable def neg108 := box739 :: seedNeg
private noncomputable def mask108 := fullMask 1 box739 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box739 ||| a) eq106
private noncomputable def box740 : List (Fin 29) := [5,10,11,16,18,20,23]
private noncomputable def box741 : List (Fin 29) := [4,7,9,16,20,23,24]
private noncomputable def box742 : List (Fin 29) := [1,9,15,19,20,23,25]
private noncomputable def box743 : List (Fin 29) := [4,6,11,16,17,22,25]
private noncomputable def box744 : List (Fin 29) := [5,6,10,13,20,22,25]
private noncomputable def box745 : List (Fin 29) := [4,7,10,13,18,22,25]
private noncomputable def box746 : List (Fin 29) := [4,9,11,13,18,20,25]
private noncomputable def box747 : List (Fin 29) := [6,9,12,13,19,21,23]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(1363,box18),(29,box740),(1479,box739),(58,box741),(58,box742),(928,box17),(551,box495),(667,box743),(58,box744),(435,box745),(261,box746),(58,box747)] [(58,box19)] 1421
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box748 : List (Fin 29) := [2,4,6,9,17,22,26]
private noncomputable def pos110 := box748 :: pos108
private noncomputable def neg110 := box748 :: seedNeg
private noncomputable def mask110 := fullMask 1 box748 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box748 ||| a) eq108
private noncomputable def box749 : List (Fin 29) := [5,7,12,13,18,20,25]
private noncomputable def box750 : List (Fin 29) := [6,8,13,14,16,19,25]
private noncomputable def box751 : List (Fin 29) := [4,8,11,16,18,19,25]
private noncomputable def box752 : List (Fin 29) := [1,8,11,15,18,23,28]
private noncomputable def box753 : List (Fin 29) := [1,7,11,16,18,23,28]
private noncomputable def box754 : List (Fin 29) := [1,5,13,16,20,23,28]
private noncomputable def box755 : List (Fin 29) := [3,8,12,15,18,20,25]
private noncomputable def box756 : List (Fin 29) := [5,10,11,13,16,20,25]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(203,box18),(87,box749),(203,box748),(29,box750),(29,box751),(29,box17),(116,box752),(58,box753),(29,box754),(29,box755),(58,box756)] [(29,box458)] 203
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box757 : List (Fin 29) := [1,4,6,8,15,24,28]
private noncomputable def pos112 := box757 :: pos110
private noncomputable def neg112 := box757 :: seedNeg
private noncomputable def mask112 := fullMask 1 box757 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box757 ||| a) eq110
private noncomputable def box758 : List (Fin 29) := [2,7,12,16,20,22,25]
private noncomputable def box759 : List (Fin 29) := [3,11,12,13,17,20,26]
private noncomputable def box760 : List (Fin 29) := [3,8,11,13,17,23,25]
private noncomputable def box761 : List (Fin 29) := [5,10,12,14,17,20,23]
private noncomputable def box762 : List (Fin 29) := [2,5,13,16,20,23,26]
private noncomputable def box763 : List (Fin 29) := [2,9,11,16,19,22,25]
private noncomputable def box764 : List (Fin 29) := [2,7,11,18,19,23,25]
private noncomputable def box765 : List (Fin 29) := [3,9,11,13,19,21,25]
private noncomputable def box766 : List (Fin 29) := [2,8,12,16,18,21,26]
private noncomputable def box767 : List (Fin 29) := [3,5,12,17,19,21,26]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(87,box18),(406,box757),(319,box17),(29,box758),(58,box759),(29,box760),(145,box761),(174,box762),(58,box763),(58,box764),(145,box765),(87,box766),(87,box767)] [] 406
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box768 : List (Fin 29) := [1,6,7,12,16,18,28]
private noncomputable def pos114 := box768 :: pos112
private noncomputable def neg114 := box768 :: seedNeg
private noncomputable def mask114 : Nat := unionDigits% 29 1 1 seedMask [0,6,12,15,16,25,26] [0,3,9,11,22,25,28] [1,2,6,11,20,23,28] [1,6,8,13,16,22,23] [2,5,8,12,16,19,26] [2,4,6,9,17,22,26] [1,4,6,8,15,24,28] [1,6,7,12,16,18,28]
private theorem cached114 : fullMask 1 box768 ||| mask112 = mask114 := by decide +kernel
private theorem eq114 : fullUnion 1 pos114 = mask114 := (congrArg (fun a => fullMask 1 box768 ||| a) eq112).trans cached114
private noncomputable def box769 : List (Fin 29) := [2,8,11,16,19,22,25]
private noncomputable def box770 : List (Fin 29) := [4,5,11,15,20,22,25]
private noncomputable def box771 : List (Fin 29) := [2,9,10,13,20,23,26]
private noncomputable def box772 : List (Fin 29) := [4,8,9,13,17,23,25]
private noncomputable def box773 : List (Fin 29) := [4,9,13,15,17,20,23]
private noncomputable def box774 : List (Fin 29) := [3,5,9,15,20,23,26]
private noncomputable def box775 : List (Fin 29) := [2,8,11,15,19,21,26]
private noncomputable def box776 : List (Fin 29) := [4,5,9,13,20,24,26]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(174,box18),(29,box17),(203,box768),(58,box769),(87,box770),(29,box771),(58,box533),(58,box772),(29,box773),(29,box774),(58,box775),(29,box776)] [] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box777 : List (Fin 29) := [1,3,4,17,19,23,26]
private noncomputable def pos116 := box777 :: pos114
private noncomputable def neg116 := box777 :: seedNeg
private noncomputable def mask116 := fullMask 1 box777 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box777 ||| a) eq114
private noncomputable def box778 : List (Fin 29) := [2,6,11,13,16,25,28]
private noncomputable def box779 : List (Fin 29) := [2,6,10,17,20,21,27]
private noncomputable def box780 : List (Fin 29) := [2,6,10,16,19,24,26]
private noncomputable def box781 : List (Fin 29) := [2,6,10,15,17,22,28]
private noncomputable def box782 : List (Fin 29) := [2,6,11,16,19,21,27]
private noncomputable def box783 : List (Fin 29) := [1,6,12,16,19,24,27]
private noncomputable def box784 : List (Fin 29) := [5,9,12,13,19,20,23]
private noncomputable def box785 : List (Fin 29) := [5,7,12,15,16,21,24]
private noncomputable def box786 : List (Fin 29) := [6,8,12,14,15,21,24]
private noncomputable def box787 : List (Fin 29) := [2,8,10,12,18,22,28]
private noncomputable def box788 : List (Fin 29) := [2,7,10,12,19,22,28]
private noncomputable def box789 : List (Fin 29) := [2,8,11,13,15,24,28]
private noncomputable def box790 : List (Fin 29) := [2,6,8,13,20,24,28]
private noncomputable def box791 : List (Fin 29) := [5,8,12,14,15,20,25]
private noncomputable def box792 : List (Fin 29) := [6,9,11,13,15,20,25]
private noncomputable def box793 : List (Fin 29) := [6,9,11,12,16,20,25]
private noncomputable def box794 : List (Fin 29) := [5,8,11,13,15,21,25]
private noncomputable def box795 : List (Fin 29) := [5,9,10,13,16,20,25]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(1624,box778),(435,box779),(87,box780),(87,box781),(754,box782),(87,box783),(2407,box18),(8236,box777),(87,box784),(5916,box17),(2059,box785),(667,box786),(1972,box787),(348,box788),(1189,box789),(1827,box790),(667,box791),(319,box792),(2436,box793),(2001,box794),(1276,box795)] [] 8323
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box796 : List (Fin 29) := [4,6,8,12,13,19,23]
private noncomputable def pos118 := box796 :: pos116
private noncomputable def neg118 := box796 :: seedNeg
private noncomputable def mask118 := fullMask 1 box796 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box796 ||| a) eq116
private noncomputable def box797 : List (Fin 29) := [2,10,14,16,17,20,26]
private noncomputable def box798 : List (Fin 29) := [2,5,11,16,19,25,26]
private noncomputable def box799 : List (Fin 29) := [2,9,14,15,17,22,25]
private noncomputable def box800 : List (Fin 29) := [1,4,15,17,18,26,28]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(203,box18),(29,box399),(174,box17),(203,box796),(29,box797),(145,box798),(29,box799),(29,box800)] [] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box801 : List (Fin 29) := [2,5,8,11,16,23,25]
private noncomputable def pos120 := box801 :: pos118
private noncomputable def neg120 := box801 :: seedNeg
private noncomputable def mask120 := fullMask 1 box801 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box801 ||| a) eq118
private noncomputable def box802 : List (Fin 29) := [4,8,11,13,19,20,24]
private noncomputable def box803 : List (Fin 29) := [4,6,13,15,17,22,24]
private noncomputable def box804 : List (Fin 29) := [3,6,13,16,17,20,26]
private noncomputable def box805 : List (Fin 29) := [4,6,10,15,18,20,26]
private noncomputable def box806 : List (Fin 29) := [4,7,12,13,18,19,26]
private noncomputable def box807 : List (Fin 29) := [1,9,12,15,19,20,28]
private noncomputable def box808 : List (Fin 29) := [4,6,11,12,20,21,26]
private noncomputable def box809 : List (Fin 29) := [1,4,13,17,19,24,28]
private noncomputable def box810 : List (Fin 29) := [1,6,11,16,19,22,28]
private noncomputable def box811 : List (Fin 29) := [1,6,13,14,20,22,28]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(290,box18),(406,box801),(319,box17),(29,box802),(29,box803),(29,box351),(116,box804),(87,box805),(87,box806),(58,box807),(29,box380),(87,box808),(58,box809),(29,box810),(29,box811)] [] 406
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box812 : List (Fin 29) := [1,2,10,16,18,23,26]
private noncomputable def pos122 := box812 :: pos120
private noncomputable def neg122 := box812 :: seedNeg
private noncomputable def mask122 := fullMask 1 box812 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box812 ||| a) eq120
private noncomputable def box813 : List (Fin 29) := [5,6,9,13,19,22,25]
private noncomputable def box814 : List (Fin 29) := [3,8,9,13,15,21,28]
private noncomputable def box815 : List (Fin 29) := [3,7,12,15,17,20,25]
private noncomputable def box816 : List (Fin 29) := [4,7,11,15,16,20,25]
private noncomputable def box817 : List (Fin 29) := [4,7,9,11,17,20,28]
private noncomputable def box818 : List (Fin 29) := [4,5,9,15,17,20,28]
private noncomputable def box819 : List (Fin 29) := [5,6,8,12,17,21,28]
private noncomputable def box820 : List (Fin 29) := [4,6,8,12,18,21,28]
private noncomputable def box821 : List (Fin 29) := [4,6,12,13,17,22,25]
private noncomputable def box822 : List (Fin 29) := [4,6,8,13,15,24,28]
private noncomputable def box823 : List (Fin 29) := [4,5,7,12,19,24,28]
private noncomputable def box824 : List (Fin 29) := [3,5,11,15,20,22,25]
private noncomputable def box825 : List (Fin 29) := [3,8,11,12,15,20,28]
private noncomputable def box826 : List (Fin 29) := [5,8,11,13,17,20,24]
private noncomputable def box827 : List (Fin 29) := [5,8,9,13,18,20,25]
private noncomputable def box828 : List (Fin 29) := [5,8,11,12,15,20,26]
private noncomputable def box829 : List (Fin 29) := [4,7,10,13,19,20,25]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(870,box18),(261,box813),(1421,box812),(29,box814),(406,box815),(145,box816),(29,box817),(174,box818),(377,box819),(145,box820),(377,box821),(696,box17),(406,box822),(87,box823),(87,box824),(29,box825),(58,box826),(232,box827),(145,box828),(58,box829)] [(145,box19)] 1421
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box830 : List (Fin 29) := [1,5,7,16,19,23,25]
private noncomputable def pos124 := box830 :: pos122
private noncomputable def neg124 := box830 :: seedNeg
private noncomputable def mask124 := fullMask 1 box830 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box830 ||| a) eq122
private noncomputable def box831 : List (Fin 29) := [1,8,12,16,18,20,28]
private noncomputable def box832 : List (Fin 29) := [4,7,10,12,18,20,26]
private noncomputable def box833 : List (Fin 29) := [2,6,12,13,18,22,27]
private noncomputable def box834 : List (Fin 29) := [2,6,10,13,17,22,28]
private noncomputable def box835 : List (Fin 29) := [4,8,9,13,17,20,26]
private noncomputable def box836 : List (Fin 29) := [4,6,9,15,18,20,26]
private noncomputable def box837 : List (Fin 29) := [4,6,9,12,15,22,28]
private noncomputable def box838 : List (Fin 29) := [4,8,11,12,18,21,24]
private noncomputable def box839 : List (Fin 29) := [3,8,12,13,17,20,25]
private noncomputable def box840 : List (Fin 29) := [4,9,12,15,17,19,23]
private noncomputable def box841 : List (Fin 29) := [5,9,11,12,17,20,24]
private noncomputable def box842 : List (Fin 29) := [2,8,11,15,18,20,26]
private noncomputable def box843 : List (Fin 29) := [4,8,12,13,17,18,26]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(551,box18),(29,box831),(58,box832),(580,box830),(29,box833),(290,box834),(29,box164),(116,box835),(58,box836),(58,box17),(232,box837),(29,box838),(58,box839),(29,box840),(29,box841),(261,box842),(87,box843)] [] 609
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box844 : List (Fin 29) := [4,5,7,11,17,20,25]
private noncomputable def pos126 := box844 :: pos124
private noncomputable def neg126 := box844 :: seedNeg
private noncomputable def mask126 := fullMask 1 box844 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box844 ||| a) eq124
private noncomputable def box845 : List (Fin 29) := [1,6,11,15,19,22,28]
private noncomputable def box846 : List (Fin 29) := [3,8,9,13,16,22,26]
private noncomputable def box847 : List (Fin 29) := [2,9,12,15,16,18,28]
private noncomputable def box848 : List (Fin 29) := [1,9,13,14,18,23,26]
private noncomputable def box849 : List (Fin 29) := [2,6,9,13,17,23,28]
private noncomputable def box850 : List (Fin 29) := [1,8,13,16,19,21,26]
private noncomputable def box851 : List (Fin 29) := [1,8,12,16,18,23,26]
private noncomputable def box852 : List (Fin 29) := [2,8,10,13,19,22,26]
private noncomputable def box853 : List (Fin 29) := [2,8,12,14,16,22,26]
private noncomputable def box854 : List (Fin 29) := [2,6,15,16,19,23,24]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(87,box845),(174,box18),(203,box844),(29,box17),(29,box846),(29,box847),(29,box848),(87,box849),(29,box850),(58,box851),(29,box852),(29,box853),(29,box854)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box855 : List (Fin 29) := [1,6,12,16,17,20,25]
private noncomputable def pos128 := box855 :: pos126
private noncomputable def neg128 := box855 :: seedNeg
private noncomputable def mask128 := fullMask 1 box855 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box855 ||| a) eq126
private noncomputable def box856 : List (Fin 29) := [2,4,8,14,19,24,28]
private noncomputable def box857 : List (Fin 29) := [2,5,8,11,18,26,28]
private noncomputable def box858 : List (Fin 29) := [2,5,8,12,19,24,28]
private noncomputable def box859 : List (Fin 29) := [4,6,10,13,15,23,26]
private noncomputable def box860 : List (Fin 29) := [4,7,11,13,18,21,23]
private noncomputable def box861 : List (Fin 29) := [3,5,8,14,22,23,26]
private noncomputable def box862 : List (Fin 29) := [3,4,8,14,18,23,28]
private noncomputable def box863 : List (Fin 29) := [5,8,9,14,15,19,26]
private noncomputable def box864 : List (Fin 29) := [4,7,10,13,15,22,25]
private noncomputable def box865 : List (Fin 29) := [4,7,11,13,15,21,25]
private noncomputable def box866 : List (Fin 29) := [2,5,10,15,20,23,26]
private noncomputable def box867 : List (Fin 29) := [3,5,11,13,19,22,26]
private noncomputable def box868 : List (Fin 29) := [2,8,9,13,19,22,26]
private noncomputable def box869 : List (Fin 29) := [4,8,9,12,15,22,26]
private noncomputable def box870 : List (Fin 29) := [3,7,9,13,16,23,26]
private noncomputable def box871 : List (Fin 29) := [2,8,10,11,15,23,28]
private noncomputable def box872 : List (Fin 29) := [2,5,9,11,19,24,28]
private noncomputable def box873 : List (Fin 29) := [4,5,9,11,16,23,28]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(174,box856),(145,box857),(58,box858),(87,box859),(348,box17),(609,box855),(348,box18),(145,box860),(29,box861),(29,box862),(29,box863),(58,box864),(29,box865),(87,box866),(174,box867),(87,box868),(29,box869),(29,box870),(29,box871),(29,box872),(58,box873)] [(87,box19)] 609
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box874 : List (Fin 29) := [1,6,8,18,20,22,26]
private noncomputable def pos130 := box874 :: pos128
private noncomputable def neg130 := box874 :: seedNeg
private noncomputable def mask130 : Nat := unionDigits% 29 1 1 mask114 [1,3,4,17,19,23,26] [4,6,8,12,13,19,23] [2,5,8,11,16,23,25] [1,2,10,16,18,23,26] [1,5,7,16,19,23,25] [4,5,7,11,17,20,25] [1,6,12,16,17,20,25] [1,6,8,18,20,22,26]
private theorem cached130 : fullMask 1 box874 ||| mask128 = mask130 := by decide +kernel
private theorem eq130 : fullUnion 1 pos130 = mask130 := (congrArg (fun a => fullMask 1 box874 ||| a) eq128).trans cached130
private noncomputable def box875 : List (Fin 29) := [2,5,12,15,16,20,28]
private noncomputable def box876 : List (Fin 29) := [2,6,11,15,16,19,28]
private noncomputable def box877 : List (Fin 29) := [2,6,9,13,16,21,28]
private noncomputable def box878 : List (Fin 29) := [2,6,11,13,16,20,28]
private noncomputable def box879 : List (Fin 29) := [4,8,9,12,17,20,25]
private noncomputable def box880 : List (Fin 29) := [4,7,12,13,16,18,25]
private noncomputable def box881 : List (Fin 29) := [3,8,12,13,17,18,25]
private noncomputable def box882 : List (Fin 29) := [4,9,12,13,16,18,23]
private noncomputable def box883 : List (Fin 29) := [4,9,11,12,16,18,25]
private noncomputable def box884 : List (Fin 29) := [4,6,11,16,17,21,23]
private noncomputable def box885 : List (Fin 29) := [2,5,8,13,17,23,28]
private noncomputable def box886 : List (Fin 29) := [5,7,11,13,15,19,24]
private noncomputable def box887 : List (Fin 29) := [1,5,11,13,19,23,28]
private noncomputable def box888 : List (Fin 29) := [1,4,11,15,19,23,28]
private noncomputable def box889 : List (Fin 29) := [2,6,10,15,17,23,26]
private noncomputable def box890 : List (Fin 29) := [3,7,10,12,17,20,26]
private noncomputable def box891 : List (Fin 29) := [3,7,9,12,16,22,26]
private noncomputable def box892 : List (Fin 29) := [2,8,11,12,17,22,26]
private noncomputable def box893 : List (Fin 29) := [2,6,11,17,19,21,25]
private noncomputable def box894 : List (Fin 29) := [2,4,9,12,17,25,28]
private noncomputable def box895 : List (Fin 29) := [2,5,12,15,20,22,25]
private noncomputable def box896 : List (Fin 29) := [5,7,9,12,17,20,25]
private noncomputable def box897 : List (Fin 29) := [5,7,9,13,16,19,25]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(522,box17),(406,box875),(174,box876),(29,box877),(116,box878),(319,box879),(609,box880),(29,box881),(203,box882),(174,box883),(319,box884),(3132,box18),(2117,box874),(870,box885),(522,box886),(29,box887),(1508,box888),(725,box889),(116,box890),(377,box891),(319,box892),(174,box893),(522,box894),(319,box895),(261,box896),(1247,box897)] [] 3654
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box898 : List (Fin 29) := [1,7,12,15,20,22,25]
private noncomputable def box899 : List (Fin 29) := [1,7,12,13,19,23,26]
private noncomputable def box900 : List (Fin 29) := [1,7,14,15,19,23,24]
private noncomputable def box901 : List (Fin 29) := [2,6,11,16,18,20,25]
private noncomputable def box902 : List (Fin 29) := [4,8,9,10,14,17,28]
private noncomputable def box903 : List (Fin 29) := [5,8,9,10,16,18,26]
private noncomputable def box904 : List (Fin 29) := [4,8,9,10,16,22,25]
private noncomputable def box905 : List (Fin 29) := [4,6,8,9,16,23,27]
private noncomputable def box906 : List (Fin 29) := [0,6,15,19,22,23,25]
private noncomputable def box907 : List (Fin 29) := [0,6,17,20,21,22,26]
private noncomputable def box908 : List (Fin 29) := [4,5,12,17,18,19,23]
private noncomputable def box909 : List (Fin 29) := [2,5,13,15,18,22,24]
private noncomputable def box910 : List (Fin 29) := [0,5,12,17,21,22,28]
private noncomputable def box911 : List (Fin 29) := [3,5,13,15,19,21,22]
private noncomputable def box912 : List (Fin 29) := [3,8,11,13,16,17,24]
private noncomputable def box913 : List (Fin 29) := [2,6,8,14,17,19,28]
private noncomputable def box914 : List (Fin 29) := [1,4,7,13,19,26,28]
private noncomputable def box915 : List (Fin 29) := [1,4,6,15,19,26,28]
private noncomputable def box916 : List (Fin 29) := [2,5,7,12,17,23,28]
private noncomputable def box917 : List (Fin 29) := [2,5,9,11,17,21,28]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(3045,box898),(5046,box899),(812,box900),(5771,box901),(3132,box902),(3509,box903),(1218,box904),(2668,box905),(1943,box906),(348,box907),(1885,box908),(2030,box909),(377,box910),(1624,box911),(1044,box912),(10527,box18),(1624,box913),(3451,box914),(841,box915),(841,box916),(2929,box917)] [] 13195
private theorem checked132 : leaf132.checkCount tally 6 376740 mask130 pos130 seedNeg := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq130 checked132
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box874 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box855 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box844 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box830 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box812 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box801 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box796 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box777 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box768 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box757 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box748 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box739 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box730 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos64 seedNeg := SignCertificate.splitExcludes box717 (by decide) ok106 ok105
private theorem ok64 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box458 (by decide) ok104 ok65
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box19 (by decide) ok64 ok1

theorem region24 : SignCertificate.Excludes 28 6 [[2,4,10,12,16,20,24],[2,6,9,12,15,19,22],[2,4,6,13,16,19,26],[1,2,7,11,16,21,28],[1,3,7,12,18,23,25],[0,5,7,15,17,25,28],[1,4,11,15,16,19,22],[4,6,8,9,12,17,20],[0,4,12,14,20,24,26],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,7,9,14,18,22,27],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
