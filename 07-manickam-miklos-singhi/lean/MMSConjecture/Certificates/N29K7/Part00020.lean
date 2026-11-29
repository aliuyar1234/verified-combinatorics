import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [3,8,9,10,15,17,23]
private noncomputable def box1 : List (Fin 29) := [2,6,9,15,17,19,22]
private noncomputable def box2 : List (Fin 29) := [4,7,8,11,15,17,20]
private noncomputable def box3 : List (Fin 29) := [2,5,9,13,15,18,24]
private noncomputable def box4 : List (Fin 29) := [2,4,5,7,15,19,28]
private noncomputable def box5 : List (Fin 29) := [1,3,5,11,18,23,26]
private noncomputable def box6 : List (Fin 29) := [1,6,8,11,15,21,25]
private noncomputable def box7 : List (Fin 29) := [2,5,8,9,13,18,26]
private noncomputable def box8 : List (Fin 29) := [1,3,8,13,18,21,23]
private noncomputable def box9 : List (Fin 29) := [0,5,9,13,18,24,27]
private noncomputable def box10 : List (Fin 29) := [5,6,8,9,13,17,22]
private noncomputable def box11 : List (Fin 29) := [1,5,8,10,15,18,27]
private noncomputable def box12 : List (Fin 29) := [1,5,11,13,16,18,22]
private noncomputable def box13 : List (Fin 29) := [1,4,7,9,15,20,26]
private noncomputable def box14 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box15 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box16 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box17 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box18 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box19 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box20 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18,box19,box20]
private noncomputable def box21 : List (Fin 29) := [0,4,7,13,21,25,27]
private noncomputable def box22 : List (Fin 29) := [0,8,12,16,20,21,25]
private noncomputable def box23 : List (Fin 29) := [0,4,12,14,20,24,26]
private noncomputable def box24 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box21,box22,box23,box24]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [1,5,11,13,16,18,22] [1,5,8,10,15,18,27] [5,6,8,9,13,17,22] [0,5,9,13,18,24,27] [1,3,8,13,18,21,23] [2,5,8,9,13,18,26] [1,6,8,11,15,21,25] [1,3,5,11,18,23,26] [2,4,5,7,15,19,28] [2,5,9,13,15,18,24] [4,7,8,11,15,17,20] [2,6,9,15,17,19,22] [3,8,9,10,15,17,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box25 : List (Fin 29) := [0,10,13,15,17,21,24]
private noncomputable def pos0 := box25 :: seedPos
private noncomputable def neg0 := box25 :: seedNeg
private noncomputable def mask0 := fullMask 1 box25 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box25 ||| a) seedEq
private noncomputable def box26 : List (Fin 29) := [1,2,6,11,18,22,28]
private noncomputable def pos1 := box26 :: seedPos
private noncomputable def neg1 := box26 :: neg0
private noncomputable def mask1 := fullMask 1 box26 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box26 ||| a) seedEq
private noncomputable def box27 : List (Fin 29) := [5,8,9,14,20,23,25]
private noncomputable def box28 : List (Fin 29) := [3,7,9,16,19,23,26]
private noncomputable def box29 : List (Fin 29) := [5,8,11,14,17,20,26]
private noncomputable def box30 : List (Fin 29) := [5,9,11,15,16,20,26]
private noncomputable def box31 : List (Fin 29) := [5,8,12,15,16,20,26]
private noncomputable def box32 : List (Fin 29) := [4,8,9,14,16,23,27]
private noncomputable def box33 : List (Fin 29) := [4,9,10,15,17,23,25]
private noncomputable def box34 : List (Fin 29) := [5,8,12,15,18,20,25]
private noncomputable def box35 : List (Fin 29) := [5,7,10,14,18,20,27]
private noncomputable def box36 : List (Fin 29) := [4,8,10,16,19,20,26]
private noncomputable def box37 : List (Fin 29) := [3,5,10,14,19,24,27]
private noncomputable def box38 : List (Fin 29) := [3,8,9,15,17,23,27]
private noncomputable def box39 : List (Fin 29) := [3,5,9,16,18,25,27]
private noncomputable def box40 : List (Fin 29) := [5,8,9,14,17,23,26]
private noncomputable def box41 : List (Fin 29) := [3,9,10,15,19,23,25]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(1827,box26),(145,box27),(957,box25),(464,box21),(435,box28),(116,box29),(406,box23),(116,box30),(116,box31),(377,box32),(87,box33),(319,box34),(116,box35),(87,box36),(58,box37),(116,box38),(290,box39),(145,box40),(116,box41)] [(406,box14)] 1421
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box42 : List (Fin 29) := [3,4,7,11,12,20,26]
private noncomputable def pos3 := box42 :: pos1
private noncomputable def neg3 := box42 :: neg0
private noncomputable def mask3 := fullMask 1 box42 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box42 ||| a) eq1
private noncomputable def box43 : List (Fin 29) := [1,6,12,17,19,25,27]
private noncomputable def box44 : List (Fin 29) := [2,5,9,18,19,23,28]
private noncomputable def box45 : List (Fin 29) := [2,9,13,16,18,23,25]
private noncomputable def box46 : List (Fin 29) := [1,8,13,16,18,22,28]
private noncomputable def box47 : List (Fin 29) := [2,6,9,15,19,23,28]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(29,box43),(232,box42),(116,box44),(29,box45),(203,box25),(29,box46),(145,box21),(58,box47)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box48 : List (Fin 29) := [2,5,7,9,16,19,28]
private noncomputable def pos5 := box48 :: pos3
private noncomputable def neg5 := box48 :: neg0
private noncomputable def mask5 := fullMask 1 box48 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box48 ||| a) eq3
private noncomputable def box49 : List (Fin 29) := [3,6,11,15,19,22,26]
private noncomputable def box50 : List (Fin 29) := [4,6,11,14,18,22,26]
private noncomputable def box51 : List (Fin 29) := [3,6,10,14,18,23,27]
private noncomputable def box52 : List (Fin 29) := [3,6,11,13,18,23,27]
private noncomputable def box53 : List (Fin 29) := [3,8,11,12,17,23,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(58,box24),(203,box48),(116,box25),(58,box49),(58,box21),(58,box23),(116,box22),(87,box50),(29,box51),(29,box52),(29,box53)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box54 : List (Fin 29) := [1,3,5,8,14,25,28]
private noncomputable def pos7 := box54 :: pos5
private noncomputable def neg7 := box54 :: neg0
private noncomputable def mask7 := fullMask 1 box54 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box54 ||| a) eq5
private noncomputable def box55 : List (Fin 29) := [7,10,12,16,18,20,23]
private noncomputable def box56 : List (Fin 29) := [4,9,11,19,20,22,23]
private noncomputable def box57 : List (Fin 29) := [4,7,9,15,18,22,26]
private noncomputable def box58 : List (Fin 29) := [4,7,9,13,18,22,27]
private noncomputable def box59 : List (Fin 29) := [2,7,9,18,20,22,27]
private noncomputable def box60 : List (Fin 29) := [3,7,12,16,19,20,26]
private noncomputable def box61 : List (Fin 29) := [4,6,11,12,20,23,26]
private noncomputable def box62 : List (Fin 29) := [3,7,11,12,20,23,26]
private noncomputable def box63 : List (Fin 29) := [4,7,11,12,18,23,26]
private noncomputable def box64 : List (Fin 29) := [4,9,11,12,19,20,27]
private noncomputable def box65 : List (Fin 29) := [6,9,11,12,19,20,26]
private noncomputable def box66 : List (Fin 29) := [2,6,11,15,19,22,27]
private noncomputable def box67 : List (Fin 29) := [2,9,12,16,17,22,26]
private noncomputable def box68 : List (Fin 29) := [3,6,9,17,19,23,26]
private noncomputable def box69 : List (Fin 29) := [2,7,9,16,19,23,27]
private noncomputable def box70 : List (Fin 29) := [5,9,12,17,18,21,23]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(5278,box54),(4814,box25),(580,box55),(174,box56),(203,box57),(464,box58),(1479,box59),(696,box60),(1305,box61),(348,box62),(667,box63),(58,box64),(464,box23),(174,box65),(2436,box66),(522,box67),(899,box68),(841,box69),(464,box70)] [] 5278
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box71 : List (Fin 29) := [0,8,13,14,17,19,26]
private noncomputable def pos9 := box71 :: pos7
private noncomputable def neg9 := box71 :: neg0
private noncomputable def mask9 := fullMask 1 box71 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box71 ||| a) eq7
private noncomputable def box72 : List (Fin 29) := [3,5,9,10,16,22,24]
private noncomputable def pos10 := box72 :: pos7
private noncomputable def neg10 := box72 :: neg9
private noncomputable def mask10 := fullMask 1 box72 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box72 ||| a) eq7
private noncomputable def box73 : List (Fin 29) := [1,6,12,15,19,23,28]
private noncomputable def box74 : List (Fin 29) := [2,7,12,16,18,21,27]
private noncomputable def box75 : List (Fin 29) := [2,6,11,15,20,23,26]
private noncomputable def box76 : List (Fin 29) := [2,8,11,15,18,20,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(116,box73),(232,box72),(116,box71),(58,box74),(145,box21),(58,box75),(87,box76),(29,box23)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box77 : List (Fin 29) := [2,4,6,12,18,20,26]
private noncomputable def pos12 := box77 :: pos10
private noncomputable def neg12 := box77 :: neg9
private noncomputable def mask12 := fullMask 1 box77 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box77 ||| a) eq10
private noncomputable def box78 : List (Fin 29) := [3,7,9,13,16,23,28]
private noncomputable def box79 : List (Fin 29) := [4,8,9,11,16,24,28]
private noncomputable def box80 : List (Fin 29) := [5,8,10,15,16,23,25]
private noncomputable def box81 : List (Fin 29) := [1,7,9,16,21,23,28]
private noncomputable def box82 : List (Fin 29) := [3,7,10,11,17,24,28]
private noncomputable def box83 : List (Fin 29) := [3,8,11,16,18,21,25]
private noncomputable def box84 : List (Fin 29) := [5,7,10,11,17,22,28]
private noncomputable def box85 : List (Fin 29) := [1,7,11,16,19,22,28]
private noncomputable def box86 : List (Fin 29) := [3,8,9,11,19,23,28]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(522,box24),(2407,box77),(1537,box25),(174,box78),(145,box79),(638,box80),(464,box81),(609,box71),(1218,box21),(29,box82),(377,box83),(58,box84),(116,box85),(957,box86)] [] 2233
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box87 : List (Fin 29) := [3,5,8,11,16,18,26]
private noncomputable def pos14 := box87 :: pos12
private noncomputable def neg14 := box87 :: neg9
private noncomputable def mask14 := fullMask 1 box87 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box87 ||| a) eq12
private noncomputable def box88 : List (Fin 29) := [2,6,9,15,20,22,28]
private noncomputable def box89 : List (Fin 29) := [2,9,12,18,19,23,24]
private noncomputable def box90 : List (Fin 29) := [2,7,15,17,20,23,24]
private noncomputable def box91 : List (Fin 29) := [2,6,9,14,19,23,28]
private noncomputable def box92 : List (Fin 29) := [1,6,10,16,20,23,28]
private noncomputable def box93 : List (Fin 29) := [2,7,10,12,21,22,28]
private noncomputable def box94 : List (Fin 29) := [1,5,12,14,22,23,28]
private noncomputable def box95 : List (Fin 29) := [2,7,12,15,20,23,25]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(464,box87),(87,box22),(261,box25),(261,box21),(58,box88),(29,box89),(29,box90),(174,box91),(87,box92),(58,box93),(29,box94),(87,box23),(58,box95)] [] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box96 : List (Fin 29) := [3,5,6,10,11,23,28]
private noncomputable def pos16 := box96 :: pos14
private noncomputable def neg16 := box96 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [1,2,6,11,18,22,28] [3,4,7,11,12,20,26] [2,5,7,9,16,19,28] [1,3,5,8,14,25,28] [3,5,9,10,16,22,24] [2,4,6,12,18,20,26] [3,5,8,11,16,18,26] [3,5,6,10,11,23,28]
private theorem cached16 : fullMask 1 box96 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box96 ||| a) eq14).trans cached16
private noncomputable def box97 : List (Fin 29) := [2,8,12,17,18,22,25]
private noncomputable def box98 : List (Fin 29) := [2,9,13,16,20,22,24]
private noncomputable def box99 : List (Fin 29) := [4,8,12,15,19,20,24]
private noncomputable def box100 : List (Fin 29) := [2,9,12,17,20,22,24]
private noncomputable def box101 : List (Fin 29) := [2,6,12,15,18,22,27]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(174,box21),(203,box71),(29,box97),(203,box96),(58,box98),(29,box25),(29,box99),(87,box100),(29,box101)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box102 : List (Fin 29) := [5,6,10,12,16,18,20]
private noncomputable def pos18 := box102 :: pos16
private noncomputable def neg18 := box102 :: neg9
private noncomputable def mask18 := fullMask 1 box102 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box102 ||| a) eq16
private noncomputable def box103 : List (Fin 29) := [2,4,11,15,19,23,28]
private noncomputable def box104 : List (Fin 29) := [2,7,9,17,20,23,26]
private noncomputable def box105 : List (Fin 29) := [2,8,9,15,21,23,26]
private noncomputable def box106 : List (Fin 29) := [2,3,9,16,22,25,28]
private noncomputable def box107 : List (Fin 29) := [3,8,9,15,19,24,25]
private noncomputable def box108 : List (Fin 29) := [1,8,9,17,18,24,28]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(145,box24),(203,box102),(58,box103),(87,box71),(145,box21),(58,box104),(58,box105),(29,box106),(29,box107),(29,box108)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box109 : List (Fin 29) := [1,4,7,13,19,22,25]
private noncomputable def pos20 := box109 :: pos18
private noncomputable def neg20 := box109 :: neg9
private noncomputable def mask20 := fullMask 1 box109 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box109 ||| a) eq18
private noncomputable def box110 : List (Fin 29) := [2,6,10,11,18,26,28]
private noncomputable def box111 : List (Fin 29) := [2,9,10,11,17,25,28]
private noncomputable def box112 : List (Fin 29) := [6,9,10,12,16,20,27]
private noncomputable def box113 : List (Fin 29) := [3,6,11,14,17,23,26]
private noncomputable def box114 : List (Fin 29) := [3,6,9,12,18,23,28]
private noncomputable def box115 : List (Fin 29) := [5,8,9,11,18,21,28]
private noncomputable def box116 : List (Fin 29) := [5,6,10,11,16,24,28]
private noncomputable def box117 : List (Fin 29) := [5,8,10,12,16,21,27]
private noncomputable def box118 : List (Fin 29) := [3,9,11,12,16,21,28]
private noncomputable def box119 : List (Fin 29) := [5,9,11,14,17,18,27]
private noncomputable def box120 : List (Fin 29) := [3,8,11,12,17,22,27]
private noncomputable def box121 : List (Fin 29) := [2,5,11,15,18,24,27]
private noncomputable def box122 : List (Fin 29) := [2,6,11,16,17,21,28]
private noncomputable def box123 : List (Fin 29) := [2,9,11,12,17,24,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(1334,box24),(5916,box109),(377,box110),(116,box111),(203,box23),(1102,box25),(783,box112),(1624,box71),(290,box113),(2030,box114),(464,box115),(145,box116),(406,box117),(493,box118),(145,box119),(116,box120),(1247,box121),(638,box122),(232,box123)] [] 4263
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box124 : List (Fin 29) := [1,2,5,9,21,25,28]
private noncomputable def pos22 := box124 :: pos20
private noncomputable def neg22 := box124 :: neg9
private noncomputable def mask22 := fullMask 1 box124 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box124 ||| a) eq20
private noncomputable def box125 : List (Fin 29) := [4,7,12,16,19,20,24]
private noncomputable def box126 : List (Fin 29) := [6,8,12,15,18,20,23]
private noncomputable def box127 : List (Fin 29) := [3,7,12,15,16,20,27]
private noncomputable def box128 : List (Fin 29) := [4,7,10,12,17,22,27]
private noncomputable def box129 : List (Fin 29) := [3,6,10,14,20,22,26]
private noncomputable def box130 : List (Fin 29) := [3,6,10,16,18,22,26]
private noncomputable def box131 : List (Fin 29) := [3,6,11,17,20,23,24]
private noncomputable def box132 : List (Fin 29) := [3,8,11,13,17,20,27]
private noncomputable def box133 : List (Fin 29) := [3,8,11,12,16,23,27]
private noncomputable def box134 : List (Fin 29) := [3,6,11,14,16,23,27]
private noncomputable def box135 : List (Fin 29) := [4,7,11,15,18,22,24]
private noncomputable def box136 : List (Fin 29) := [4,6,10,12,20,23,26]
private noncomputable def box137 : List (Fin 29) := [4,7,10,11,18,23,27]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(29,box24),(261,box125),(812,box124),(232,box25),(145,box126),(551,box71),(87,box127),(174,box128),(116,box129),(87,box130),(116,box131),(29,box132),(87,box133),(290,box134),(174,box135),(58,box136),(116,box137)] [] 812
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box138 : List (Fin 29) := [3,6,10,11,16,20,24]
private noncomputable def pos24 := box138 :: pos22
private noncomputable def neg24 := box138 :: neg9
private noncomputable def mask24 := fullMask 1 box138 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box138 ||| a) eq22
private noncomputable def box139 : List (Fin 29) := [2,5,10,12,21,23,28]
private noncomputable def box140 : List (Fin 29) := [2,7,9,12,19,23,28]
private noncomputable def box141 : List (Fin 29) := [4,5,9,16,17,23,27]
private noncomputable def box142 : List (Fin 29) := [2,5,9,16,18,23,28]
private noncomputable def box143 : List (Fin 29) := [1,9,12,15,18,23,26]
private noncomputable def box144 : List (Fin 29) := [2,5,9,15,20,22,28]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(58,box139),(203,box138),(29,box140),(29,box141),(58,box142),(174,box21),(29,box143),(174,box71),(29,box22),(58,box144)] [] 203
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box145 : List (Fin 29) := [1,3,5,11,21,23,28]
private noncomputable def pos26 := box145 :: pos24
private noncomputable def neg26 := box145 :: neg9
private noncomputable def mask26 := fullMask 1 box145 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box145 ||| a) eq24
private noncomputable def box146 : List (Fin 29) := [4,7,8,16,18,22,26]
private noncomputable def box147 : List (Fin 29) := [6,7,10,15,18,21,24]
private noncomputable def box148 : List (Fin 29) := [2,5,10,15,18,24,27]
private noncomputable def box149 : List (Fin 29) := [5,6,9,15,18,20,27]
private noncomputable def box150 : List (Fin 29) := [2,6,12,15,16,23,27]
private noncomputable def box151 : List (Fin 29) := [4,7,9,12,16,23,27]
private noncomputable def box152 : List (Fin 29) := [2,6,9,12,20,25,27]
private noncomputable def box153 : List (Fin 29) := [2,7,11,15,16,22,27]
private noncomputable def box154 : List (Fin 29) := [2,9,10,15,20,22,25]
private noncomputable def box155 : List (Fin 29) := [4,6,10,16,18,22,25]
private noncomputable def box156 : List (Fin 29) := [2,7,12,15,19,22,25]
private noncomputable def box157 : List (Fin 29) := [4,7,12,15,17,20,25]
private noncomputable def box158 : List (Fin 29) := [4,7,12,16,18,20,24]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(29,box146),(812,box145),(783,box71),(116,box147),(174,box148),(58,box149),(29,box150),(261,box151),(174,box152),(58,box153),(319,box154),(203,box155),(58,box21),(29,box156),(29,box157),(232,box158)] [] 812
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box159 : List (Fin 29) := [1,5,6,15,17,19,28]
private noncomputable def pos28 := box159 :: pos26
private noncomputable def neg28 := box159 :: neg9
private noncomputable def mask28 := fullMask 1 box159 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box159 ||| a) eq26
private noncomputable def box160 : List (Fin 29) := [2,8,10,12,21,23,26]
private noncomputable def box161 : List (Fin 29) := [2,9,12,16,19,20,25]
private noncomputable def box162 : List (Fin 29) := [4,8,9,12,18,22,26]
private noncomputable def box163 : List (Fin 29) := [3,7,9,15,21,22,25]
private noncomputable def box164 : List (Fin 29) := [4,8,9,13,19,22,25]
private noncomputable def box165 : List (Fin 29) := [2,7,12,16,19,23,24]
private noncomputable def box166 : List (Fin 29) := [2,7,11,13,18,23,26]
private noncomputable def box167 : List (Fin 29) := [3,7,11,14,20,23,24]
private noncomputable def box168 : List (Fin 29) := [4,8,10,16,20,22,23]
private noncomputable def box169 : List (Fin 29) := [4,8,10,14,16,22,25]
private noncomputable def box170 : List (Fin 29) := [2,8,11,15,20,23,24]
private noncomputable def box171 : List (Fin 29) := [2,8,11,12,18,22,27]
private noncomputable def box172 : List (Fin 29) := [4,9,11,13,16,21,25]
private noncomputable def box173 : List (Fin 29) := [3,7,10,12,16,24,27]
private noncomputable def box174 : List (Fin 29) := [3,8,10,12,16,23,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(1392,box24),(2030,box159),(58,box160),(435,box161),(29,box23),(783,box162),(290,box22),(116,box163),(319,box21),(232,box164),(116,box165),(1160,box166),(290,box167),(29,box168),(319,box169),(174,box170),(87,box171),(319,box172),(29,box173),(203,box174)] [] 2030
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box175 : List (Fin 29) := [3,8,11,14,15,18,19]
private noncomputable def pos30 := box175 :: pos28
private noncomputable def neg30 := box175 :: neg9
private noncomputable def mask30 := fullMask 1 box175 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box175 ||| a) eq28
private noncomputable def box176 : List (Fin 29) := [2,6,9,12,17,25,28]
private noncomputable def box177 : List (Fin 29) := [2,6,10,12,20,23,27]
private noncomputable def box178 : List (Fin 29) := [3,6,10,14,17,23,26]
private noncomputable def box179 : List (Fin 29) := [5,6,9,13,17,23,26]
private noncomputable def box180 : List (Fin 29) := [2,5,6,17,23,24,28]
private noncomputable def box181 : List (Fin 29) := [2,5,9,17,21,23,26]
private noncomputable def box182 : List (Fin 29) := [2,5,9,16,22,23,26]
private noncomputable def box183 : List (Fin 29) := [1,6,11,16,20,23,26]
private noncomputable def box184 : List (Fin 29) := [1,5,10,16,18,24,28]
private noncomputable def box185 : List (Fin 29) := [1,6,9,14,19,24,28]
private noncomputable def box186 : List (Fin 29) := [1,5,10,17,21,22,28]
private noncomputable def box187 : List (Fin 29) := [1,6,8,17,22,24,27]
private noncomputable def box188 : List (Fin 29) := [2,6,9,17,21,24,25]
private noncomputable def box189 : List (Fin 29) := [1,7,10,12,19,24,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(1943,box175),(174,box25),(58,box71),(29,box24),(1479,box21),(348,box176),(493,box177),(58,box178),(319,box179),(116,box180),(87,box181),(551,box23),(783,box182),(174,box183),(87,box184),(290,box185),(638,box186),(29,box187),(203,box188),(551,box189)] [] 2030
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box190 : List (Fin 29) := [2,6,8,12,17,20,26]
private noncomputable def pos32 := box190 :: pos30
private noncomputable def neg32 := box190 :: neg9
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [5,6,10,12,16,18,20] [1,4,7,13,19,22,25] [1,2,5,9,21,25,28] [3,6,10,11,16,20,24] [1,3,5,11,21,23,28] [1,5,6,15,17,19,28] [3,8,11,14,15,18,19] [2,6,8,12,17,20,26]
private theorem cached32 : fullMask 1 box190 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box190 ||| a) eq30).trans cached32
private noncomputable def box191 : List (Fin 29) := [1,5,10,14,18,25,28]
private noncomputable def box192 : List (Fin 29) := [5,9,11,15,16,22,23]
private noncomputable def box193 : List (Fin 29) := [4,9,11,16,18,19,24]
private noncomputable def box194 : List (Fin 29) := [1,7,9,15,18,23,28]
private noncomputable def box195 : List (Fin 29) := [3,5,10,16,19,23,25]
private noncomputable def box196 : List (Fin 29) := [1,5,10,16,19,23,28]
private noncomputable def box197 : List (Fin 29) := [3,5,8,14,19,22,28]
private noncomputable def box198 : List (Fin 29) := [3,7,9,11,18,22,28]
private noncomputable def box199 : List (Fin 29) := [3,5,10,14,16,22,28]
private noncomputable def box200 : List (Fin 29) := [3,5,11,14,15,23,28]
private noncomputable def box201 : List (Fin 29) := [1,4,11,15,20,23,28]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(58,box191),(841,box21),(1218,box190),(261,box192),(406,box24),(116,box71),(493,box25),(319,box193),(290,box194),(319,box195),(174,box196),(145,box197),(87,box198),(145,box199),(116,box200),(58,box201)] [] 1218
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box202 : List (Fin 29) := [2,3,9,12,16,24,26]
private noncomputable def pos34 := box202 :: pos32
private noncomputable def neg34 := box202 :: neg9
private noncomputable def mask34 := fullMask 1 box202 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box202 ||| a) eq32
private noncomputable def box203 : List (Fin 29) := [1,5,9,15,19,24,28]
private noncomputable def box204 : List (Fin 29) := [3,7,8,11,20,22,28]
private noncomputable def box205 : List (Fin 29) := [5,6,8,15,20,22,25]
private noncomputable def box206 : List (Fin 29) := [1,6,10,16,20,21,28]
private noncomputable def box207 : List (Fin 29) := [1,7,11,14,19,22,27]
private noncomputable def box208 : List (Fin 29) := [1,6,11,14,19,23,27]
private noncomputable def box209 : List (Fin 29) := [6,8,10,15,18,20,23]
private noncomputable def box210 : List (Fin 29) := [4,7,11,15,18,22,23]
private noncomputable def box211 : List (Fin 29) := [5,7,11,16,18,20,23]
private noncomputable def box212 : List (Fin 29) := [1,6,10,14,18,23,28]
private noncomputable def box213 : List (Fin 29) := [5,6,11,15,18,20,25]
private noncomputable def box214 : List (Fin 29) := [5,10,11,15,19,20,22]
private noncomputable def box215 : List (Fin 29) := [5,8,11,15,19,21,22]
private noncomputable def box216 : List (Fin 29) := [4,6,11,15,19,20,25]
private noncomputable def box217 : List (Fin 29) := [1,8,11,17,20,22,25]
private noncomputable def box218 : List (Fin 29) := [1,4,11,17,20,23,27]
private noncomputable def box219 : List (Fin 29) := [1,5,12,15,18,22,28]
private noncomputable def box220 : List (Fin 29) := [5,8,12,14,17,20,23]
private noncomputable def box221 : List (Fin 29) := [4,6,10,15,17,22,25]
private noncomputable def box222 : List (Fin 29) := [2,5,10,15,17,22,28]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(1972,box203),(24824,box202),(9918,box71),(406,box204),(2581,box205),(4408,box206),(145,box207),(16878,box21),(319,box208),(2059,box209),(3248,box210),(6119,box211),(13369,box212),(203,box213),(3596,box214),(5510,box215),(2465,box216),(3277,box217),(1508,box218),(1798,box219),(174,box220),(2871,box197),(1392,box221),(1972,box222)] [] 26796
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box223 : List (Fin 29) := [3,5,9,16,18,20,24]
private noncomputable def pos36 := box223 :: pos34
private noncomputable def neg36 := box223 :: neg9
private noncomputable def mask36 := fullMask 1 box223 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box223 ||| a) eq34
private noncomputable def box224 : List (Fin 29) := [2,7,10,12,18,21,28]
private noncomputable def box225 : List (Fin 29) := [2,5,10,15,16,23,28]
private noncomputable def box226 : List (Fin 29) := [6,10,12,14,15,20,23]
private noncomputable def box227 : List (Fin 29) := [4,6,10,12,15,23,27]
private noncomputable def box228 : List (Fin 29) := [2,5,11,15,19,22,26]
private noncomputable def box229 : List (Fin 29) := [1,7,11,15,18,23,26]
private noncomputable def box230 : List (Fin 29) := [1,6,10,15,22,23,26]
private noncomputable def box231 : List (Fin 29) := [1,8,11,14,16,22,28]
private noncomputable def box232 : List (Fin 29) := [1,8,11,12,17,23,28]
private noncomputable def box233 : List (Fin 29) := [1,6,10,14,19,22,28]
private noncomputable def box234 : List (Fin 29) := [2,6,11,12,17,22,28]
private noncomputable def box235 : List (Fin 29) := [2,7,11,15,20,22,24]
private noncomputable def box236 : List (Fin 29) := [2,9,11,12,20,23,25]
private noncomputable def box237 : List (Fin 29) := [3,7,10,12,14,23,28]
private noncomputable def box238 : List (Fin 29) := [2,6,12,14,19,22,25]
private noncomputable def box239 : List (Fin 29) := [2,6,10,15,19,22,26]
private noncomputable def box240 : List (Fin 29) := [2,8,11,14,17,23,25]
private noncomputable def box241 : List (Fin 29) := [5,9,11,12,15,21,25]
private noncomputable def box242 : List (Fin 29) := [4,8,9,12,14,21,28]
private noncomputable def box243 : List (Fin 29) := [2,8,9,14,15,23,28]
private noncomputable def box244 : List (Fin 29) := [4,9,10,12,15,22,26]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(13572,box71),(38947,box21),(1392,box224),(41847,box223),(2349,box225),(2958,box226),(4901,box227),(3103,box228),(5017,box229),(1508,box230),(3103,box231),(22156,box232),(5742,box233),(7308,box234),(899,box235),(493,box236),(1102,box23),(4408,box24),(1044,box237),(2639,box238),(22243,box239),(4263,box240),(957,box241),(1595,box242),(2610,box243),(754,box244)] [(957,box9)] 47299
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box245 : List (Fin 29) := [1,5,11,13,18,23,26]
private noncomputable def pos38 := box245 :: pos36
private noncomputable def neg38 := box245 :: neg9
private noncomputable def mask38 := fullMask 1 box245 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box245 ||| a) eq36
private noncomputable def box246 : List (Fin 29) := [3,6,10,12,17,20,28]
private noncomputable def box247 : List (Fin 29) := [3,6,9,10,19,22,28]
private noncomputable def box248 : List (Fin 29) := [2,5,8,11,19,24,28]
private noncomputable def box249 : List (Fin 29) := [2,4,8,14,19,23,28]
private noncomputable def box250 : List (Fin 29) := [3,8,12,15,18,20,23]
private noncomputable def box251 : List (Fin 29) := [6,8,12,15,16,19,22]
private noncomputable def box252 : List (Fin 29) := [4,7,10,15,19,20,24]
private noncomputable def box253 : List (Fin 29) := [1,7,9,15,17,22,28]
private noncomputable def box254 : List (Fin 29) := [2,7,9,12,16,22,28]
private noncomputable def box255 : List (Fin 29) := [2,4,9,17,19,21,28]
private noncomputable def box256 : List (Fin 29) := [3,7,10,16,18,22,24]
private noncomputable def box257 : List (Fin 29) := [2,8,11,15,17,22,24]
private noncomputable def box258 : List (Fin 29) := [2,6,10,15,17,21,27]
private noncomputable def box259 : List (Fin 29) := [2,8,10,15,17,22,25]
private noncomputable def box260 : List (Fin 29) := [4,6,9,12,16,20,28]
private noncomputable def box261 : List (Fin 29) := [2,8,12,16,18,20,24]
private noncomputable def box262 : List (Fin 29) := [3,7,9,16,19,21,25]
private noncomputable def box263 : List (Fin 29) := [3,6,9,14,17,21,27]
private noncomputable def box264 : List (Fin 29) := [2,6,12,15,17,22,25]
private noncomputable def box265 : List (Fin 29) := [3,6,8,17,19,23,25]
private noncomputable def box266 : List (Fin 29) := [5,8,10,14,17,20,23]
private noncomputable def box267 : List (Fin 29) := [1,4,10,16,20,23,27]
private noncomputable def box268 : List (Fin 29) := [2,4,7,16,20,24,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(13949,box21),(2117,box22),(261,box246),(10585,box247),(8207,box248),(58,box249),(33727,box245),(6409,box250),(2900,box251),(3364,box252),(8497,box253),(377,box254),(116,box255),(290,box256),(1914,box257),(10121,box71),(1479,box258),(6670,box259),(15747,box260),(3422,box261),(17661,box24),(8381,box262),(145,box263),(12615,box264),(116,box265),(1914,box266),(1624,box267),(8990,box268)] [] 43848
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box269 : List (Fin 29) := [1,6,12,15,17,24,25]
private noncomputable def box270 : List (Fin 29) := [1,6,11,17,20,21,25]
private noncomputable def box271 : List (Fin 29) := [2,6,10,13,14,21,28]
private noncomputable def box272 : List (Fin 29) := [3,4,5,15,21,23,28]
private noncomputable def box273 : List (Fin 29) := [2,4,5,16,22,24,27]
private noncomputable def box274 : List (Fin 29) := [2,3,4,17,21,26,28]
private noncomputable def box275 : List (Fin 29) := [7,8,9,10,15,18,27]
private noncomputable def box276 : List (Fin 29) := [7,8,10,11,18,19,23]
private noncomputable def box277 : List (Fin 29) := [0,7,15,16,18,22,26]
private noncomputable def box278 : List (Fin 29) := [2,3,7,15,19,25,27]
private noncomputable def box279 : List (Fin 29) := [2,3,11,12,16,25,28]
private noncomputable def box280 : List (Fin 29) := [1,3,10,16,20,23,27]
private noncomputable def box281 : List (Fin 29) := [2,3,9,16,20,22,27]
private noncomputable def box282 : List (Fin 29) := [2,3,8,16,20,23,27]
private noncomputable def box283 : List (Fin 29) := [1,4,9,12,17,25,28]
private noncomputable def box284 : List (Fin 29) := [1,5,9,12,18,24,28]
private noncomputable def box285 : List (Fin 29) := [5,7,9,11,14,22,25]
private noncomputable def box286 : List (Fin 29) := [5,7,9,12,18,21,23]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(3016,box269),(16617,box270),(16675,box271),(10150,box272),(22011,box273),(2494,box274),(3277,box275),(14616,box276),(1392,box277),(34017,box71),(15283,box23),(2494,box25),(4553,box278),(6438,box279),(16124,box280),(5945,box281),(1276,box282),(3248,box283),(14181,box284),(15515,box285),(11020,box286)] [] 53186
private theorem checked40 : leaf40.checkCount tally 6 376740 mask38 pos38 neg9 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq38 checked40
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg9 := SignCertificate.splitExcludes box245 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg9 := SignCertificate.splitExcludes box223 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg9 := SignCertificate.splitExcludes box202 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg9 := SignCertificate.splitExcludes box190 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg9 := SignCertificate.splitExcludes box175 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg9 := SignCertificate.splitExcludes box159 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg9 := SignCertificate.splitExcludes box145 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg9 := SignCertificate.splitExcludes box138 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg9 := SignCertificate.splitExcludes box124 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg9 := SignCertificate.splitExcludes box109 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg9 := SignCertificate.splitExcludes box102 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg9 := SignCertificate.splitExcludes box96 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg9 := SignCertificate.splitExcludes box87 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box77 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box72 (by decide) ok12 ok11
private noncomputable def box287 : List (Fin 29) := [1,3,11,12,17,20,26]
private noncomputable def pos41 := box287 :: pos9
private noncomputable def neg41 := box287 :: neg0
private noncomputable def mask41 := fullMask 1 box287 ||| mask9
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box287 ||| a) eq9
private noncomputable def box288 : List (Fin 29) := [2,7,9,14,19,22,28]
private noncomputable def box289 : List (Fin 29) := [6,8,10,14,16,22,25]
private noncomputable def box290 : List (Fin 29) := [5,7,8,14,16,22,28]
private noncomputable def box291 : List (Fin 29) := [5,8,13,15,16,22,24]
private noncomputable def box292 : List (Fin 29) := [5,6,10,15,18,22,25]
private noncomputable def box293 : List (Fin 29) := [2,7,10,14,19,22,27]
private noncomputable def box294 : List (Fin 29) := [5,8,9,16,19,23,24]
private noncomputable def box295 : List (Fin 29) := [5,7,10,16,18,22,24]
private noncomputable def box296 : List (Fin 29) := [4,6,8,16,18,22,27]
private noncomputable def box297 : List (Fin 29) := [4,8,10,15,19,22,24]
private noncomputable def box298 : List (Fin 29) := [2,5,10,15,18,23,28]
private noncomputable def box299 : List (Fin 29) := [2,8,9,15,16,24,28]
private noncomputable def box300 : List (Fin 29) := [2,5,9,15,18,24,28]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(406,box287),(29,box288),(203,box91),(58,box289),(29,box290),(58,box291),(58,box292),(116,box25),(290,box21),(29,box293),(116,box294),(29,box295),(87,box296),(29,box297),(87,box298),(29,box299),(29,box300)] [] 406
private theorem checked42 : leaf42.checkCount tally 6 376740 mask9 pos9 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos9 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq9 checked42
private noncomputable def box301 : List (Fin 29) := [2,5,8,11,14,18,28]
private noncomputable def pos43 := box301 :: pos41
private noncomputable def neg43 := box301 :: neg0
private noncomputable def mask43 := fullMask 1 box301 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box301 ||| a) eq41
private noncomputable def box302 : List (Fin 29) := [4,7,11,12,19,23,25]
private noncomputable def box303 : List (Fin 29) := [5,7,12,16,19,20,24]
private noncomputable def box304 : List (Fin 29) := [3,7,10,16,18,20,27]
private noncomputable def box305 : List (Fin 29) := [6,7,11,16,20,22,23]
private noncomputable def box306 : List (Fin 29) := [3,6,9,15,19,23,26]
private noncomputable def box307 : List (Fin 29) := [1,8,12,17,19,22,27]
private noncomputable def box308 : List (Fin 29) := [5,6,10,12,19,21,27]
private noncomputable def box309 : List (Fin 29) := [6,9,10,16,19,22,23]
private noncomputable def box310 : List (Fin 29) := [3,10,12,18,19,22,23]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(348,box24),(1827,box301),(609,box22),(841,box25),(29,box302),(1189,box21),(29,box303),(203,box304),(377,box305),(1218,box306),(609,box23),(58,box307),(29,box308),(145,box309),(58,box310)] [] 1827
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box311 : List (Fin 29) := [1,4,6,12,14,22,28]
private noncomputable def pos45 := box311 :: pos43
private noncomputable def neg45 := box311 :: neg0
private noncomputable def mask45 : Nat := unionDigits% 29 1 1 seedMask [1,2,6,11,18,22,28] [3,4,7,11,12,20,26] [2,5,7,9,16,19,28] [1,3,5,8,14,25,28] [0,8,13,14,17,19,26] [1,3,11,12,17,20,26] [2,5,8,11,14,18,28] [1,4,6,12,14,22,28]
private theorem cached45 : fullMask 1 box311 ||| mask43 = mask45 := by decide +kernel
private theorem eq45 : fullUnion 1 pos45 = mask45 := (congrArg (fun a => fullMask 1 box311 ||| a) eq43).trans cached45
private noncomputable def box312 : List (Fin 29) := [2,5,11,16,19,24,26]
private noncomputable def box313 : List (Fin 29) := [2,7,9,16,20,23,26]
private noncomputable def box314 : List (Fin 29) := [2,9,11,16,18,23,25]
private noncomputable def box315 : List (Fin 29) := [2,7,11,16,19,23,25]
private noncomputable def box316 : List (Fin 29) := [5,8,9,15,18,20,26]
private noncomputable def box317 : List (Fin 29) := [3,9,11,16,19,20,25]
private noncomputable def box318 : List (Fin 29) := [3,7,8,16,19,23,26]
private noncomputable def box319 : List (Fin 29) := [3,7,11,16,19,20,26]
private noncomputable def box320 : List (Fin 29) := [3,8,10,13,19,23,25]
private noncomputable def box321 : List (Fin 29) := [5,8,11,13,18,20,25]
private noncomputable def box322 : List (Fin 29) := [2,8,9,15,18,23,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(58,box24),(58,box21),(203,box311),(58,box312),(29,box313),(29,box314),(29,box315),(58,box316),(29,box317),(87,box25),(29,box318),(29,box319),(29,box304),(29,box320),(29,box321),(58,box322)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box323 : List (Fin 29) := [2,4,6,9,15,23,27]
private noncomputable def pos47 := box323 :: pos45
private noncomputable def neg47 := box323 :: neg0
private noncomputable def mask47 := fullMask 1 box323 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box323 ||| a) eq45
private noncomputable def box324 : List (Fin 29) := [3,8,11,12,19,20,28]
private noncomputable def box325 : List (Fin 29) := [5,8,11,14,17,19,26]
private noncomputable def box326 : List (Fin 29) := [1,7,13,17,19,22,27]
private noncomputable def box327 : List (Fin 29) := [3,7,10,14,19,21,26]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(29,box24),(290,box323),(145,box25),(116,box22),(29,box324),(58,box325),(58,box326),(58,box327),(58,box23)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box328 : List (Fin 29) := [1,2,4,6,22,26,28]
private noncomputable def pos49 := box328 :: pos47
private noncomputable def neg49 := box328 :: neg0
private noncomputable def mask49 := fullMask 1 box328 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box328 ||| a) eq47
private noncomputable def box329 : List (Fin 29) := [7,9,13,16,18,19,23]
private noncomputable def box330 : List (Fin 29) := [5,9,11,14,16,20,25]
private noncomputable def box331 : List (Fin 29) := [3,9,12,14,19,20,25]
private noncomputable def box332 : List (Fin 29) := [5,8,11,15,16,20,25]
private noncomputable def box333 : List (Fin 29) := [5,7,8,12,18,23,27]
private noncomputable def box334 : List (Fin 29) := [3,7,8,13,19,23,27]
private noncomputable def box335 : List (Fin 29) := [4,9,11,16,18,19,25]
private noncomputable def box336 : List (Fin 29) := [5,7,11,16,19,20,24]
private noncomputable def box337 : List (Fin 29) := [7,8,11,17,18,20,23]
private noncomputable def box338 : List (Fin 29) := [3,7,10,14,18,23,25]
private noncomputable def box339 : List (Fin 29) := [7,10,11,14,18,20,23]
private noncomputable def box340 : List (Fin 29) := [3,8,9,16,19,20,27]
private noncomputable def box341 : List (Fin 29) := [5,7,11,13,17,19,27]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(145,box329),(1624,box328),(348,box330),(551,box331),(87,box332),(1537,box25),(87,box22),(696,box333),(290,box133),(58,box334),(203,box335),(87,box336),(29,box337),(348,box338),(58,box339),(377,box340),(203,box341)] [] 1624
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box342 : List (Fin 29) := [3,8,11,12,15,18,20]
private noncomputable def pos51 := box342 :: pos49
private noncomputable def neg51 := box342 :: neg0
private noncomputable def mask51 := fullMask 1 box342 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box342 ||| a) eq49
private noncomputable def box343 : List (Fin 29) := [2,6,9,16,21,23,26]
private noncomputable def box344 : List (Fin 29) := [2,6,10,14,17,23,28]
private noncomputable def box345 : List (Fin 29) := [2,6,10,17,18,24,26]
private noncomputable def box346 : List (Fin 29) := [1,5,9,15,22,24,28]
private noncomputable def box347 : List (Fin 29) := [2,5,9,14,19,24,28]
private noncomputable def box348 : List (Fin 29) := [1,6,10,16,19,23,28]
private noncomputable def box349 : List (Fin 29) := [1,4,10,17,19,26,28]
private noncomputable def box350 : List (Fin 29) := [4,5,9,16,19,22,26]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(203,box342),(203,box21),(87,box343),(29,box344),(58,box25),(29,box345),(29,box346),(58,box347),(58,box348),(29,box23),(29,box349),(29,box350)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box351 : List (Fin 29) := [2,3,6,9,19,23,28]
private noncomputable def pos53 := box351 :: pos51
private noncomputable def neg53 := box351 :: neg0
private noncomputable def mask53 := fullMask 1 box351 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box351 ||| a) eq51
private noncomputable def box352 : List (Fin 29) := [4,7,11,13,18,20,26]
private noncomputable def box353 : List (Fin 29) := [5,7,11,12,16,22,26]
private noncomputable def box354 : List (Fin 29) := [3,5,11,15,18,22,26]
private noncomputable def box355 : List (Fin 29) := [3,8,10,16,18,20,26]
private noncomputable def box356 : List (Fin 29) := [5,8,11,14,17,18,27]
private noncomputable def box357 : List (Fin 29) := [1,9,11,16,18,25,26]
private noncomputable def box358 : List (Fin 29) := [5,7,10,15,16,20,26]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(406,box351),(203,box21),(29,box352),(116,box23),(290,box25),(174,box22),(116,box353),(29,box354),(29,box355),(203,box356),(29,box357),(58,box358)] [] 406
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box359 : List (Fin 29) := [1,3,8,12,17,23,28]
private noncomputable def pos55 := box359 :: pos53
private noncomputable def neg55 := box359 :: neg0
private noncomputable def mask55 := fullMask 1 box359 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box359 ||| a) eq53
private noncomputable def box360 : List (Fin 29) := [2,5,10,16,19,24,26]
private noncomputable def box361 : List (Fin 29) := [2,5,11,14,20,24,26]
private noncomputable def box362 : List (Fin 29) := [5,7,11,14,19,20,24]
private noncomputable def box363 : List (Fin 29) := [5,6,9,15,18,22,25]
private noncomputable def box364 : List (Fin 29) := [2,9,11,15,18,22,25]
private noncomputable def box365 : List (Fin 29) := [5,7,10,14,18,20,25]
private noncomputable def box366 : List (Fin 29) := [4,6,9,14,17,22,26]
private noncomputable def box367 : List (Fin 29) := [2,6,10,16,20,22,26]
private noncomputable def box368 : List (Fin 29) := [2,6,9,16,19,22,27]
private noncomputable def box369 : List (Fin 29) := [4,6,10,15,18,20,26]
private noncomputable def box370 : List (Fin 29) := [5,7,11,14,16,21,25]
private noncomputable def box371 : List (Fin 29) := [5,6,11,15,16,22,25]
private noncomputable def box372 : List (Fin 29) := [4,6,10,14,16,22,26]
private noncomputable def box373 : List (Fin 29) := [5,8,11,14,16,19,26]
private noncomputable def box374 : List (Fin 29) := [5,7,9,13,19,20,26]
private noncomputable def box375 : List (Fin 29) := [5,8,10,13,16,20,26]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(58,box360),(145,box361),(812,box359),(464,box21),(29,box23),(319,box25),(261,box362),(29,box363),(203,box364),(29,box365),(29,box366),(58,box367),(348,box368),(203,box369),(29,box370),(58,box371),(87,box372),(116,box373),(29,box374),(58,box375)] [] 812
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box376 : List (Fin 29) := [1,8,11,15,16,20,23]
private noncomputable def pos57 := box376 :: pos55
private noncomputable def neg57 := box376 :: neg0
private noncomputable def mask57 := fullMask 1 box376 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box376 ||| a) eq55
private noncomputable def box377 : List (Fin 29) := [2,5,9,14,17,25,28]
private noncomputable def box378 : List (Fin 29) := [2,5,9,12,19,25,28]
private noncomputable def box379 : List (Fin 29) := [4,6,10,14,17,19,28]
private noncomputable def box380 : List (Fin 29) := [4,6,9,12,18,23,26]
private noncomputable def box381 : List (Fin 29) := [5,6,9,12,18,22,26]
private noncomputable def box382 : List (Fin 29) := [3,6,10,13,18,22,26]
private noncomputable def box383 : List (Fin 29) := [3,5,7,14,19,24,28]
private noncomputable def box384 : List (Fin 29) := [2,5,12,16,19,22,26]
private noncomputable def box385 : List (Fin 29) := [2,5,10,15,18,22,28]
private noncomputable def box386 : List (Fin 29) := [3,6,9,13,18,24,26]
private noncomputable def box387 : List (Fin 29) := [3,7,10,14,18,19,28]
private noncomputable def box388 : List (Fin 29) := [2,6,9,12,19,24,28]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(29,box377),(29,box378),(58,box24),(145,box21),(232,box376),(29,box379),(29,box380),(29,box381),(58,box382),(29,box383),(58,box384),(29,box385),(29,box386),(29,box387),(29,box388)] [] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box389 : List (Fin 29) := [6,8,9,12,16,17,20]
private noncomputable def pos59 := box389 :: pos57
private noncomputable def neg59 := box389 :: neg0
private noncomputable def mask59 := fullMask 1 box389 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box389 ||| a) eq57
private noncomputable def box390 : List (Fin 29) := [2,5,11,15,18,24,26]
private noncomputable def box391 : List (Fin 29) := [2,4,11,17,19,24,26]
private noncomputable def box392 : List (Fin 29) := [1,7,13,15,19,23,26]
private noncomputable def box393 : List (Fin 29) := [1,5,11,18,19,22,28]
private noncomputable def box394 : List (Fin 29) := [3,5,9,15,18,23,26]
private noncomputable def box395 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def box396 : List (Fin 29) := [2,5,11,14,18,23,27]
private noncomputable def box397 : List (Fin 29) := [2,7,11,14,19,23,25]
private noncomputable def box398 : List (Fin 29) := [2,4,11,16,18,22,28]
private noncomputable def box399 : List (Fin 29) := [2,5,10,15,20,23,26]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(174,box389),(145,box21),(145,box24),(29,box390),(29,box391),(58,box392),(58,box393),(58,box394),(29,box395),(29,box396),(29,box397),(29,box398),(29,box399)] [] 203
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box400 : List (Fin 29) := [4,6,9,12,13,18,25]
private noncomputable def pos61 := box400 :: pos59
private noncomputable def neg61 := box400 :: neg0
private noncomputable def mask61 : Nat := unionDigits% 29 1 1 mask45 [2,4,6,9,15,23,27] [1,2,4,6,22,26,28] [3,8,11,12,15,18,20] [2,3,6,9,19,23,28] [1,3,8,12,17,23,28] [1,8,11,15,16,20,23] [6,8,9,12,16,17,20] [4,6,9,12,13,18,25]
private theorem cached61 : fullMask 1 box400 ||| mask59 = mask61 := by decide +kernel
private theorem eq61 : fullUnion 1 pos61 = mask61 := (congrArg (fun a => fullMask 1 box400 ||| a) eq59).trans cached61
private noncomputable def box401 : List (Fin 29) := [2,4,11,15,18,22,28]
private noncomputable def box402 : List (Fin 29) := [1,5,11,16,18,23,28]
private noncomputable def box403 : List (Fin 29) := [2,8,11,13,17,23,26]
private noncomputable def box404 : List (Fin 29) := [2,7,9,14,17,23,27]
private noncomputable def box405 : List (Fin 29) := [2,5,8,13,17,26,28]
private noncomputable def box406 : List (Fin 29) := [2,5,8,16,19,22,28]
private noncomputable def box407 : List (Fin 29) := [3,5,8,15,19,23,26]
private noncomputable def box408 : List (Fin 29) := [1,7,11,17,20,22,26]
private noncomputable def box409 : List (Fin 29) := [2,7,11,14,17,20,28]
private noncomputable def box410 : List (Fin 29) := [2,7,8,13,20,23,27]
private noncomputable def box411 : List (Fin 29) := [1,6,11,14,20,23,27]
private noncomputable def box412 : List (Fin 29) := [1,7,13,15,20,22,26]
private noncomputable def box413 : List (Fin 29) := [2,7,8,15,19,22,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(29,box401),(116,box402),(29,box22),(493,box24),(116,box25),(29,box403),(29,box404),(580,box400),(29,box405),(348,box406),(116,box407),(319,box408),(87,box409),(29,box410),(29,box411),(116,box412),(29,box413)] [] 609
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box414 : List (Fin 29) := [2,8,10,12,18,20,24]
private noncomputable def pos63 := box414 :: pos61
private noncomputable def neg63 := box414 :: neg0
private noncomputable def mask63 := fullMask 1 box414 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box414 ||| a) eq61
private noncomputable def box415 : List (Fin 29) := [1,5,10,14,17,26,28]
private noncomputable def box416 : List (Fin 29) := [2,6,11,15,17,22,26]
private noncomputable def box417 : List (Fin 29) := [2,5,11,14,18,23,26]
private noncomputable def box418 : List (Fin 29) := [4,6,10,14,16,19,28]
private noncomputable def box419 : List (Fin 29) := [1,6,12,15,19,23,26]
private noncomputable def box420 : List (Fin 29) := [1,6,9,16,19,22,28]
private noncomputable def box421 : List (Fin 29) := [1,4,13,16,18,23,28]
private noncomputable def box422 : List (Fin 29) := [3,5,9,15,17,23,26]
private noncomputable def box423 : List (Fin 29) := [3,5,9,14,16,22,28]
private noncomputable def box424 : List (Fin 29) := [3,5,8,15,16,23,28]
private noncomputable def box425 : List (Fin 29) := [3,5,12,15,16,22,26]
private noncomputable def box426 : List (Fin 29) := [3,6,11,14,17,22,25]
private noncomputable def box427 : List (Fin 29) := [1,5,13,14,19,22,28]
private noncomputable def box428 : List (Fin 29) := [3,7,12,16,17,19,26]
private noncomputable def box429 : List (Fin 29) := [3,7,10,15,17,20,26]
private noncomputable def box430 : List (Fin 29) := [3,5,11,17,18,20,26]
private noncomputable def box431 : List (Fin 29) := [1,7,11,15,19,23,26]
private noncomputable def box432 : List (Fin 29) := [4,5,11,14,16,22,26]
private noncomputable def box433 : List (Fin 29) := [4,8,11,14,16,19,26]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(58,box415),(203,box25),(812,box21),(58,box416),(87,box417),(870,box414),(29,box418),(29,box201),(58,box419),(464,box420),(29,box421),(377,box422),(174,box423),(116,box424),(29,box425),(145,box426),(261,box208),(58,box427),(58,box428),(87,box429),(29,box430),(58,box431),(87,box432),(29,box433)] [] 1015
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box434 : List (Fin 29) := [2,5,10,12,16,20,28]
private noncomputable def pos65 := box434 :: pos63
private noncomputable def neg65 := box434 :: neg0
private noncomputable def mask65 := fullMask 1 box434 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box434 ||| a) eq63
private noncomputable def box435 : List (Fin 29) := [1,5,11,15,20,23,26]
private noncomputable def box436 : List (Fin 29) := [4,6,8,14,17,23,25]
private noncomputable def box437 : List (Fin 29) := [2,3,13,17,19,23,26]
private noncomputable def box438 : List (Fin 29) := [3,7,9,15,18,19,27]
private noncomputable def box439 : List (Fin 29) := [1,7,9,15,19,24,26]
private noncomputable def box440 : List (Fin 29) := [3,7,9,16,18,22,24]
private noncomputable def box441 : List (Fin 29) := [1,4,9,17,22,24,26]
private noncomputable def box442 : List (Fin 29) := [1,6,11,18,19,23,25]
private noncomputable def box443 : List (Fin 29) := [3,7,12,14,19,22,23]
private noncomputable def box444 : List (Fin 29) := [4,8,12,16,18,19,23]
private noncomputable def box445 : List (Fin 29) := [1,6,9,14,19,22,28]
private noncomputable def box446 : List (Fin 29) := [3,6,8,12,20,22,26]
private noncomputable def box447 : List (Fin 29) := [3,7,8,17,19,20,26]
private noncomputable def box448 : List (Fin 29) := [3,6,8,11,17,22,28]
private noncomputable def box449 : List (Fin 29) := [2,6,8,15,18,22,27]
private noncomputable def box450 : List (Fin 29) := [3,4,10,14,19,22,26]
private noncomputable def box451 : List (Fin 29) := [3,5,9,14,18,22,26]
private noncomputable def box452 : List (Fin 29) := [3,6,9,13,17,22,26]
private noncomputable def box453 : List (Fin 29) := [1,8,11,14,18,23,26]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(667,box24),(493,box435),(1160,box436),(87,box437),(725,box438),(2059,box21),(3364,box434),(1334,box25),(870,box439),(783,box440),(406,box441),(841,box442),(348,box443),(174,box444),(493,box445),(174,box446),(29,box447),(203,box448),(609,box449),(261,box450),(203,box451),(580,box452),(957,box453)] [] 4060
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box454 : List (Fin 29) := [1,8,9,10,18,25,28]
private noncomputable def box455 : List (Fin 29) := [2,7,11,12,20,22,25]
private noncomputable def box456 : List (Fin 29) := [5,10,11,15,17,20,21]
private noncomputable def box457 : List (Fin 29) := [3,5,8,12,15,25,27]
private noncomputable def box458 : List (Fin 29) := [1,2,12,16,21,23,28]
private noncomputable def box459 : List (Fin 29) := [2,3,12,16,18,21,28]
private noncomputable def box460 : List (Fin 29) := [4,7,8,11,18,19,28]
private noncomputable def box461 : List (Fin 29) := [2,5,8,13,18,23,28]
private noncomputable def box462 : List (Fin 29) := [2,6,7,11,20,23,28]
private noncomputable def box463 : List (Fin 29) := [4,6,8,13,16,20,27]
private noncomputable def box464 : List (Fin 29) := [2,7,8,14,16,23,27]
private noncomputable def box465 : List (Fin 29) := [5,7,8,11,15,20,28]
private noncomputable def box466 : List (Fin 29) := [2,7,9,11,19,22,27]
private noncomputable def box467 : List (Fin 29) := [3,6,10,13,16,22,25]
private noncomputable def box468 : List (Fin 29) := [3,6,9,11,18,22,26]
private noncomputable def box469 : List (Fin 29) := [3,5,9,16,18,20,26]
private noncomputable def box470 : List (Fin 29) := [2,4,9,16,19,24,25]
private noncomputable def box471 : List (Fin 29) := [1,5,9,17,19,21,28]
private noncomputable def box472 : List (Fin 29) := [3,8,9,15,17,20,25]
private noncomputable def box473 : List (Fin 29) := [3,5,8,15,17,23,25]
private noncomputable def box474 : List (Fin 29) := [2,6,10,15,18,20,27]
private noncomputable def box475 : List (Fin 29) := [1,5,12,15,19,23,25]
private noncomputable def box476 : List (Fin 29) := [1,6,10,15,18,22,27]
private noncomputable def box477 : List (Fin 29) := [1,6,11,14,18,23,26]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(3045,box454),(2465,box455),(1247,box456),(36221,box23),(8091,box457),(7192,box458),(4234,box459),(11426,box460),(5655,box461),(6119,box462),(7366,box463),(10846,box464),(290,box465),(19981,box466),(23316,box467),(5655,box468),(21924,box25),(3248,box21),(116,box24),(5307,box469),(3248,box470),(23548,box471),(725,box472),(14065,box473),(1769,box474),(3306,box475),(10092,box476),(14326,box477)] [] 61509
private theorem checked67 : leaf67.checkCount tally 6 376740 mask65 pos65 neg0 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq65 checked67
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box434 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box414 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box400 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box389 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box376 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box359 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box351 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box342 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box328 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box323 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box311 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box301 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box287 (by decide) ok43 ok42
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box71 (by decide) ok41 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box54 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box48 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box42 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box26 (by decide) ok3 ok2
private noncomputable def box478 : List (Fin 29) := [2,5,10,14,17,19,23]
private noncomputable def pos68 := box478 :: pos0
private noncomputable def neg68 := box478 :: seedNeg
private noncomputable def mask68 := fullMask 1 box478 ||| mask0
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box478 ||| a) eq0
private noncomputable def box479 : List (Fin 29) := [1,6,11,17,18,24,28]
private noncomputable def box480 : List (Fin 29) := [3,8,11,16,17,21,26]
private noncomputable def box481 : List (Fin 29) := [5,8,9,14,15,21,28]
private noncomputable def box482 : List (Fin 29) := [4,7,9,12,16,22,28]
private noncomputable def box483 : List (Fin 29) := [1,8,9,15,18,26,28]
private noncomputable def box484 : List (Fin 29) := [1,7,9,12,22,26,28]
private noncomputable def box485 : List (Fin 29) := [3,7,9,12,16,24,28]
private noncomputable def box486 : List (Fin 29) := [3,6,10,12,16,24,28]
private noncomputable def box487 : List (Fin 29) := [3,10,11,13,16,24,26]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(29,box479),(29,box24),(29,box480),(116,box481),(1334,box478),(348,box22),(29,box482),(203,box483),(232,box484),(783,box21),(58,box485),(145,box486),(29,box487)] [] 812
private theorem checked69 : leaf69.checkCount tally 6 376740 mask0 pos0 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos0 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq0 checked69
private noncomputable def box488 : List (Fin 29) := [0,4,6,13,18,25,28]
private noncomputable def pos70 := box488 :: pos68
private noncomputable def neg70 := box488 :: seedNeg
private noncomputable def mask70 := fullMask 1 box488 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box488 ||| a) eq68
private noncomputable def box489 : List (Fin 29) := [1,5,11,14,16,21,24]
private noncomputable def pos71 := box489 :: pos68
private noncomputable def neg71 := box489 :: neg70
private noncomputable def mask71 := fullMask 1 box489 ||| mask68
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box489 ||| a) eq68
private noncomputable def box490 : List (Fin 29) := [2,7,9,12,20,23,28]
private noncomputable def box491 : List (Fin 29) := [3,8,10,15,19,20,27]
private noncomputable def box492 : List (Fin 29) := [2,8,10,15,18,22,27]
private noncomputable def box493 : List (Fin 29) := [2,7,9,15,19,23,27]
private noncomputable def box494 : List (Fin 29) := [3,7,9,13,19,22,27]
private noncomputable def box495 : List (Fin 29) := [3,8,9,13,20,23,26]
private noncomputable def box496 : List (Fin 29) := [3,7,9,16,19,22,26]
private noncomputable def box497 : List (Fin 29) := [3,7,10,15,17,23,26]
private noncomputable def box498 : List (Fin 29) := [3,7,10,13,19,23,26]
private noncomputable def box499 : List (Fin 29) := [2,8,10,13,19,23,27]
private noncomputable def box500 : List (Fin 29) := [4,9,10,12,17,23,26]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(87,box490),(29,box24),(522,box489),(319,box488),(145,box491),(87,box492),(87,box493),(29,box494),(29,box495),(116,box22),(87,box496),(29,box497),(58,box498),(29,box499),(87,box500)] [(58,box25)] 406
private theorem checked72 : leaf72.checkCount tally 6 376740 mask68 pos68 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos68 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq68 checked72
private noncomputable def box501 : List (Fin 29) := [1,3,7,10,19,22,27]
private noncomputable def pos73 := box501 :: pos71
private noncomputable def neg73 := box501 :: neg70
private noncomputable def mask73 := fullMask 1 box501 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box501 ||| a) eq71
private noncomputable def box502 : List (Fin 29) := [6,9,11,13,16,20,26]
private noncomputable def box503 : List (Fin 29) := [5,9,11,15,18,21,24]
private noncomputable def box504 : List (Fin 29) := [2,9,13,15,17,23,26]
private noncomputable def box505 : List (Fin 29) := [2,8,13,16,17,23,26]
private noncomputable def box506 : List (Fin 29) := [5,9,12,16,17,21,24]
private noncomputable def box507 : List (Fin 29) := [6,8,12,14,16,21,25]
private noncomputable def box508 : List (Fin 29) := [5,8,11,14,17,21,25]
private noncomputable def box509 : List (Fin 29) := [5,8,12,14,16,20,26]
private noncomputable def box510 : List (Fin 29) := [5,10,12,15,18,20,24]
private noncomputable def box511 : List (Fin 29) := [6,10,13,15,17,20,24]
private noncomputable def box512 : List (Fin 29) := [2,6,12,15,16,23,28]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(29,box502),(145,box503),(232,box488),(522,box501),(145,box504),(87,box505),(87,box506),(58,box22),(116,box23),(58,box507),(58,box508),(29,box509),(29,box510),(29,box511),(58,box512)] [] 406
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box513 : List (Fin 29) := [2,7,9,15,17,20,23]
private noncomputable def pos75 := box513 :: pos73
private noncomputable def neg75 := box513 :: neg70
private noncomputable def mask75 := fullMask 1 box513 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box513 ||| a) eq73
private noncomputable def box514 : List (Fin 29) := [3,7,8,13,19,24,27]
private noncomputable def box515 : List (Fin 29) := [1,6,12,18,20,23,27]
private noncomputable def box516 : List (Fin 29) := [4,5,11,15,19,22,26]
private noncomputable def box517 : List (Fin 29) := [3,6,10,12,17,22,28]
private noncomputable def box518 : List (Fin 29) := [5,9,11,14,18,19,26]
private noncomputable def box519 : List (Fin 29) := [5,8,10,12,17,19,28]
private noncomputable def box520 : List (Fin 29) := [7,10,11,12,17,19,27]
private noncomputable def box521 : List (Fin 29) := [6,8,12,15,16,19,26]
private noncomputable def box522 : List (Fin 29) := [5,8,11,12,16,22,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(87,box514),(29,box515),(1015,box24),(1305,box513),(232,box516),(29,box517),(1131,box488),(261,box518),(58,box519),(87,box520),(29,box521),(522,box522),(261,box22)] [] 1218
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box523 : List (Fin 29) := [2,8,12,14,16,18,20]
private noncomputable def pos77 := box523 :: pos75
private noncomputable def neg77 := box523 :: neg70
private noncomputable def mask77 := fullMask 1 box523 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box523 ||| a) eq75
private noncomputable def box524 : List (Fin 29) := [1,6,9,17,21,23,28]
private noncomputable def box525 : List (Fin 29) := [5,6,9,11,17,22,28]
private noncomputable def box526 : List (Fin 29) := [5,7,10,15,19,23,24]
private noncomputable def box527 : List (Fin 29) := [1,7,11,17,21,24,26]
private noncomputable def box528 : List (Fin 29) := [4,9,10,11,19,23,26]
private noncomputable def box529 : List (Fin 29) := [3,5,9,15,22,23,26]
private noncomputable def box530 : List (Fin 29) := [3,7,11,14,17,22,26]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(29,box524),(116,box24),(58,box525),(203,box523),(87,box21),(116,box488),(29,box526),(58,box527),(58,box528),(58,box529),(29,box530)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box531 : List (Fin 29) := [2,5,9,11,15,23,24]
private noncomputable def pos79 := box531 :: pos77
private noncomputable def neg79 := box531 :: neg70
private noncomputable def mask79 := fullMask 1 box531 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box531 ||| a) eq77
private noncomputable def box532 : List (Fin 29) := [2,6,10,15,19,21,28]
private noncomputable def box533 : List (Fin 29) := [4,7,9,15,18,20,27]
private noncomputable def box534 : List (Fin 29) := [1,9,13,16,19,22,27]
private noncomputable def box535 : List (Fin 29) := [1,6,14,17,21,22,27]
private noncomputable def box536 : List (Fin 29) := [3,7,14,16,18,19,27]
private noncomputable def box537 : List (Fin 29) := [3,8,9,12,19,22,27]
private noncomputable def box538 : List (Fin 29) := [3,7,10,13,19,22,26]
private noncomputable def box539 : List (Fin 29) := [3,7,10,13,17,22,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(29,box532),(29,box533),(406,box531),(377,box22),(348,box488),(58,box534),(29,box535),(116,box536),(29,box537),(87,box538),(174,box539)] [] 406
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box540 : List (Fin 29) := [1,5,9,12,15,22,26]
private noncomputable def pos81 := box540 :: pos79
private noncomputable def neg81 := box540 :: neg70
private noncomputable def mask81 : Nat := unionDigits% 29 1 1 seedMask [0,10,13,15,17,21,24] [2,5,10,14,17,19,23] [1,5,11,14,16,21,24] [1,3,7,10,19,22,27] [2,7,9,15,17,20,23] [2,8,12,14,16,18,20] [2,5,9,11,15,23,24] [1,5,9,12,15,22,26]
private theorem cached81 : fullMask 1 box540 ||| mask79 = mask81 := by decide +kernel
private theorem eq81 : fullUnion 1 pos81 = mask81 := (congrArg (fun a => fullMask 1 box540 ||| a) eq79).trans cached81
private noncomputable def box541 : List (Fin 29) := [2,6,7,16,20,23,28]
private noncomputable def box542 : List (Fin 29) := [4,8,13,17,19,20,24]
private noncomputable def box543 : List (Fin 29) := [4,7,8,12,18,21,28]
private noncomputable def box544 : List (Fin 29) := [3,7,11,17,19,21,25]
private noncomputable def box545 : List (Fin 29) := [3,7,11,14,18,20,27]
private noncomputable def box546 : List (Fin 29) := [2,7,10,17,19,20,28]
private noncomputable def box547 : List (Fin 29) := [2,8,11,16,17,20,28]
private noncomputable def box548 : List (Fin 29) := [6,8,11,16,18,20,24]
private noncomputable def box549 : List (Fin 29) := [3,8,11,17,19,23,24]
private noncomputable def box550 : List (Fin 29) := [4,7,11,16,18,23,24]
private noncomputable def box551 : List (Fin 29) := [2,4,10,14,20,23,28]
private noncomputable def box552 : List (Fin 29) := [2,6,11,16,20,21,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(58,box541),(203,box24),(928,box540),(87,box22),(174,box542),(58,box543),(319,box488),(203,box544),(29,box545),(58,box546),(87,box547),(29,box548),(174,box549),(29,box550),(29,box551),(58,box552)] [] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box553 : List (Fin 29) := [2,5,7,10,14,21,27]
private noncomputable def pos83 := box553 :: pos81
private noncomputable def neg83 := box553 :: neg70
private noncomputable def mask83 := fullMask 1 box553 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box553 ||| a) eq81
private noncomputable def box554 : List (Fin 29) := [1,6,13,17,19,23,27]
private noncomputable def box555 : List (Fin 29) := [1,9,13,16,19,23,26]
private noncomputable def box556 : List (Fin 29) := [3,8,11,17,19,22,24]
private noncomputable def box557 : List (Fin 29) := [3,9,12,16,18,22,24]
private noncomputable def box558 : List (Fin 29) := [3,10,15,16,17,19,26]
private noncomputable def box559 : List (Fin 29) := [3,10,11,16,17,20,26]
private noncomputable def box560 : List (Fin 29) := [1,7,10,17,18,23,28]
private noncomputable def box561 : List (Fin 29) := [8,9,14,16,17,20,23]
private noncomputable def box562 : List (Fin 29) := [6,9,12,16,18,20,23]
private noncomputable def box563 : List (Fin 29) := [6,9,14,15,18,20,23]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(1015,box553),(29,box554),(319,box22),(319,box23),(377,box555),(493,box488),(348,box556),(145,box557),(58,box558),(58,box559),(87,box560),(29,box561),(29,box562),(58,box563)] [] 812
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box564 : List (Fin 29) := [2,6,9,15,17,22,23]
private noncomputable def pos85 := box564 :: pos83
private noncomputable def neg85 := box564 :: neg70
private noncomputable def mask85 := fullMask 1 box564 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box564 ||| a) eq83
private noncomputable def box565 : List (Fin 29) := [5,8,10,11,16,20,28]
private noncomputable def box566 : List (Fin 29) := [3,8,11,15,18,19,27]
private noncomputable def box567 : List (Fin 29) := [5,8,11,13,18,19,26]
private noncomputable def box568 : List (Fin 29) := [5,7,10,16,18,19,26]
private noncomputable def box569 : List (Fin 29) := [5,7,11,12,17,21,26]
private noncomputable def box570 : List (Fin 29) := [5,8,11,13,16,19,27]
private noncomputable def box571 : List (Fin 29) := [3,9,11,12,16,20,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(145,box24),(29,box565),(203,box564),(145,box488),(87,box23),(29,box566),(58,box567),(29,box568),(58,box22),(29,box569),(29,box570),(29,box571)] [(29,box25)] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box572 : List (Fin 29) := [4,6,9,12,16,20,22]
private noncomputable def pos87 := box572 :: pos85
private noncomputable def neg87 := box572 :: neg70
private noncomputable def mask87 := fullMask 1 box572 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box572 ||| a) eq85
private noncomputable def box573 : List (Fin 29) := [2,8,11,15,18,23,26]
private noncomputable def box574 : List (Fin 29) := [2,7,14,16,17,23,26]
private noncomputable def box575 : List (Fin 29) := [2,10,12,16,17,19,28]
private noncomputable def box576 : List (Fin 29) := [1,8,12,17,19,23,26]
private noncomputable def box577 : List (Fin 29) := [5,8,11,13,17,19,26]
private noncomputable def box578 : List (Fin 29) := [2,8,11,16,19,23,25]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(203,box24),(203,box572),(116,box573),(29,box574),(174,box488),(29,box575),(29,box576),(29,box577),(29,box578)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box579 : List (Fin 29) := [2,3,6,11,17,19,28]
private noncomputable def pos89 := box579 :: pos87
private noncomputable def neg89 := box579 :: neg70
private noncomputable def mask89 := fullMask 1 box579 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box579 ||| a) eq87
private noncomputable def box580 : List (Fin 29) := [1,9,10,16,21,23,26]
private noncomputable def box581 : List (Fin 29) := [7,9,10,15,17,18,26]
private noncomputable def box582 : List (Fin 29) := [6,7,10,14,15,20,27]
private noncomputable def box583 : List (Fin 29) := [5,8,9,14,15,21,27]
private noncomputable def box584 : List (Fin 29) := [4,7,10,13,16,23,26]
private noncomputable def box585 : List (Fin 29) := [5,8,10,14,16,20,26]
private noncomputable def box586 : List (Fin 29) := [5,8,12,15,18,22,23]
private noncomputable def box587 : List (Fin 29) := [5,9,10,13,18,23,24]
private noncomputable def box588 : List (Fin 29) := [1,9,13,15,17,23,27]
private noncomputable def box589 : List (Fin 29) := [1,7,15,16,18,24,26]
private noncomputable def box590 : List (Fin 29) := [1,9,13,15,20,22,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(116,box24),(609,box579),(290,box22),(87,box580),(29,box581),(29,box582),(319,box21),(116,box583),(87,box584),(29,box585),(145,box23),(174,box586),(232,box587),(29,box588),(116,box589),(116,box590)] [] 609
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box591 : List (Fin 29) := [2,9,11,13,15,20,23]
private noncomputable def pos91 := box591 :: pos89
private noncomputable def neg91 := box591 :: neg70
private noncomputable def mask91 := fullMask 1 box591 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box591 ||| a) eq89
private noncomputable def box592 : List (Fin 29) := [5,7,8,15,17,22,26]
private noncomputable def box593 : List (Fin 29) := [3,7,10,12,19,22,26]
private noncomputable def box594 : List (Fin 29) := [5,8,12,16,18,19,24]
private noncomputable def box595 : List (Fin 29) := [1,5,7,17,21,24,28]
private noncomputable def box596 : List (Fin 29) := [1,8,12,17,19,22,26]
private noncomputable def box597 : List (Fin 29) := [5,6,10,12,17,21,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(174,box488),(145,box24),(203,box591),(87,box592),(58,box593),(58,box594),(29,box595),(58,box596),(29,box597),(29,box21)] [(29,box25)] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box598 : List (Fin 29) := [2,7,9,11,16,20,26]
private noncomputable def pos93 := box598 :: pos91
private noncomputable def neg93 := box598 :: neg70
private noncomputable def mask93 := fullMask 1 box598 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box598 ||| a) eq91
private noncomputable def box599 : List (Fin 29) := [1,5,10,18,20,23,27]
private noncomputable def box600 : List (Fin 29) := [1,4,12,18,19,24,27]
private noncomputable def box601 : List (Fin 29) := [5,7,11,14,18,21,24]
private noncomputable def box602 : List (Fin 29) := [3,6,10,15,19,22,25]
private noncomputable def box603 : List (Fin 29) := [3,6,12,15,19,21,25]
private noncomputable def box604 : List (Fin 29) := [1,8,11,14,17,22,28]
private noncomputable def box605 : List (Fin 29) := [1,6,12,14,17,23,28]
private noncomputable def box606 : List (Fin 29) := [5,8,14,16,17,19,24]
private noncomputable def box607 : List (Fin 29) := [1,8,13,15,17,23,27]
private noncomputable def box608 : List (Fin 29) := [5,8,13,16,17,22,23]
private noncomputable def box609 : List (Fin 29) := [1,5,11,15,18,23,28]
private noncomputable def box610 : List (Fin 29) := [4,5,10,12,19,22,27]
private noncomputable def box611 : List (Fin 29) := [4,8,12,15,19,22,23]
private noncomputable def box612 : List (Fin 29) := [1,5,12,15,19,22,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(87,box599),(203,box600),(1856,box24),(1740,box488),(116,box22),(58,box601),(2436,box598),(377,box602),(203,box603),(58,box604),(116,box605),(319,box606),(174,box607),(667,box608),(348,box609),(116,box610),(1044,box611),(174,box612)] [] 2436
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box613 : List (Fin 29) := [1,3,7,10,16,24,28]
private noncomputable def pos95 := box613 :: pos93
private noncomputable def neg95 := box613 :: neg70
private noncomputable def mask95 := fullMask 1 box613 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box613 ||| a) eq93
private noncomputable def box614 : List (Fin 29) := [5,9,11,12,15,19,27]
private noncomputable def box615 : List (Fin 29) := [2,5,13,15,18,23,26]
private noncomputable def box616 : List (Fin 29) := [2,4,11,15,21,23,26]
private noncomputable def box617 : List (Fin 29) := [2,6,11,15,18,23,26]
private noncomputable def box618 : List (Fin 29) := [6,9,11,14,18,20,23]
private noncomputable def box619 : List (Fin 29) := [2,7,11,14,17,22,27]
private noncomputable def box620 : List (Fin 29) := [5,9,11,14,15,19,26]
private noncomputable def box621 : List (Fin 29) := [4,6,9,13,18,22,26]
private noncomputable def box622 : List (Fin 29) := [2,8,9,15,18,22,27]
private noncomputable def box623 : List (Fin 29) := [4,5,9,14,19,22,26]
private noncomputable def box624 : List (Fin 29) := [1,6,11,15,20,22,27]
private noncomputable def box625 : List (Fin 29) := [2,6,10,14,19,22,27]
private noncomputable def box626 : List (Fin 29) := [5,9,12,15,19,21,22]
private noncomputable def box627 : List (Fin 29) := [4,6,11,15,17,20,26]
private noncomputable def box628 : List (Fin 29) := [6,9,13,15,17,19,23]
private noncomputable def box629 : List (Fin 29) := [2,4,12,14,19,23,27]
private noncomputable def box630 : List (Fin 29) := [4,8,12,17,19,20,23]
private noncomputable def box631 : List (Fin 29) := [3,5,11,15,19,22,25]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(29,box488),(551,box22),(29,box23),(203,box21),(783,box613),(58,box614),(232,box615),(29,box616),(29,box617),(87,box618),(29,box619),(58,box620),(203,box621),(29,box622),(145,box623),(29,box624),(203,box625),(87,box626),(87,box627),(145,box628),(58,box629),(29,box630),(203,box396),(29,box631)] [] 812
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box632 : List (Fin 29) := [2,5,9,13,20,22,24]
private noncomputable def pos97 := box632 :: pos95
private noncomputable def neg97 := box632 :: neg70
private noncomputable def mask97 : Nat := unionDigits% 29 1 1 mask81 [2,5,7,10,14,21,27] [2,6,9,15,17,22,23] [4,6,9,12,16,20,22] [2,3,6,11,17,19,28] [2,9,11,13,15,20,23] [2,7,9,11,16,20,26] [1,3,7,10,16,24,28] [2,5,9,13,20,22,24]
private theorem cached97 : fullMask 1 box632 ||| mask95 = mask97 := by decide +kernel
private theorem eq97 : fullUnion 1 pos97 = mask97 := (congrArg (fun a => fullMask 1 box632 ||| a) eq95).trans cached97
private noncomputable def box633 : List (Fin 29) := [3,8,11,14,16,19,27]
private noncomputable def box634 : List (Fin 29) := [4,8,10,12,17,19,27]
private noncomputable def box635 : List (Fin 29) := [2,6,12,15,17,21,27]
private noncomputable def box636 : List (Fin 29) := [1,6,12,16,17,21,28]
private noncomputable def box637 : List (Fin 29) := [2,7,11,15,17,21,27]
private noncomputable def box638 : List (Fin 29) := [1,4,12,15,18,23,28]
private noncomputable def box639 : List (Fin 29) := [3,5,12,15,16,21,27]
private noncomputable def box640 : List (Fin 29) := [3,5,10,14,17,23,26]
private noncomputable def box641 : List (Fin 29) := [3,7,9,12,17,22,27]
private noncomputable def box642 : List (Fin 29) := [3,7,8,15,17,21,27]
private noncomputable def box643 : List (Fin 29) := [4,8,10,14,16,21,25]
private noncomputable def box644 : List (Fin 29) := [3,8,12,14,17,19,26]
private noncomputable def box645 : List (Fin 29) := [1,8,11,16,18,23,26]
private noncomputable def box646 : List (Fin 29) := [3,6,10,12,16,21,28]
private noncomputable def box647 : List (Fin 29) := [3,7,10,15,17,19,27]
private noncomputable def box648 : List (Fin 29) := [5,8,11,12,16,21,25]
private noncomputable def box649 : List (Fin 29) := [1,8,10,15,16,23,28]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(1392,box488),(406,box22),(1682,box632),(116,box633),(406,box634),(348,box24),(116,box635),(145,box636),(232,box637),(1044,box431),(29,box638),(58,box639),(261,box640),(348,box641),(58,box642),(203,box643),(116,box644),(609,box645),(377,box646),(348,box647),(29,box648),(87,box649)] [] 2030
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box650 : List (Fin 29) := [1,4,11,15,19,23,25]
private noncomputable def pos99 := box650 :: pos97
private noncomputable def neg99 := box650 :: neg70
private noncomputable def mask99 := fullMask 1 box650 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box650 ||| a) eq97
private noncomputable def box651 : List (Fin 29) := [2,7,9,16,17,24,26]
private noncomputable def box652 : List (Fin 29) := [2,6,9,13,18,23,27]
private noncomputable def box653 : List (Fin 29) := [2,5,8,14,18,22,28]
private noncomputable def box654 : List (Fin 29) := [5,7,10,15,18,19,24]
private noncomputable def box655 : List (Fin 29) := [7,8,10,12,17,20,24]
private noncomputable def box656 : List (Fin 29) := [2,7,9,12,17,22,28]
private noncomputable def box657 : List (Fin 29) := [2,6,10,17,19,21,26]
private noncomputable def box658 : List (Fin 29) := [2,6,10,14,17,20,28]
private noncomputable def box659 : List (Fin 29) := [5,7,9,14,16,19,26]
private noncomputable def box660 : List (Fin 29) := [5,7,10,13,16,22,24]
private noncomputable def box661 : List (Fin 29) := [5,8,9,12,15,21,26]
private noncomputable def box662 : List (Fin 29) := [5,7,11,13,16,21,24]
private noncomputable def box663 : List (Fin 29) := [2,5,9,16,19,20,28]
private noncomputable def box664 : List (Fin 29) := [3,6,12,15,16,20,26]
private noncomputable def box665 : List (Fin 29) := [2,6,11,15,18,20,27]
private noncomputable def box666 : List (Fin 29) := [3,8,10,12,16,20,27]
private noncomputable def box667 : List (Fin 29) := [3,5,12,16,17,20,26]
private noncomputable def box668 : List (Fin 29) := [5,6,9,12,17,20,27]
private noncomputable def box669 : List (Fin 29) := [3,6,8,13,17,22,27]
private noncomputable def box670 : List (Fin 29) := [1,6,8,16,20,23,27]
private noncomputable def box671 : List (Fin 29) := [4,7,9,13,17,20,26]
private noncomputable def box672 : List (Fin 29) := [1,6,12,16,18,21,27]
private noncomputable def box673 : List (Fin 29) := [3,6,9,13,18,22,26]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(2146,box651),(9541,box24),(16124,box650),(4843,box22),(4495,box488),(1682,box652),(5771,box653),(812,box654),(2552,box655),(5452,box656),(29,box657),(2407,box658),(1160,box659),(1711,box660),(667,box661),(2117,box662),(754,box663),(638,box664),(638,box665),(1827,box666),(928,box667),(290,box668),(2146,box669),(1073,box670),(2929,box671),(1682,box672),(3799,box673)] [] 18879
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box674 : List (Fin 29) := [1,7,13,14,18,22,26]
private noncomputable def box675 : List (Fin 29) := [1,7,12,15,18,22,26]
private noncomputable def box676 : List (Fin 29) := [1,6,14,15,20,23,25]
private noncomputable def box677 : List (Fin 29) := [2,7,10,14,16,21,27]
private noncomputable def box678 : List (Fin 29) := [2,3,5,20,22,23,28]
private noncomputable def box679 : List (Fin 29) := [6,7,11,12,15,20,24]
private noncomputable def box680 : List (Fin 29) := [6,8,10,13,15,20,23]
private noncomputable def box681 : List (Fin 29) := [0,2,10,17,22,25,28]
private noncomputable def box682 : List (Fin 29) := [0,2,11,16,22,25,28]
private noncomputable def box683 : List (Fin 29) := [3,9,11,15,17,19,24]
private noncomputable def box684 : List (Fin 29) := [4,8,11,15,16,18,24]
private noncomputable def box685 : List (Fin 29) := [4,9,10,11,18,21,24]
private noncomputable def box686 : List (Fin 29) := [5,7,9,14,17,22,23]
private noncomputable def box687 : List (Fin 29) := [1,5,9,12,21,22,28]
private noncomputable def box688 : List (Fin 29) := [3,5,9,12,17,23,26]
private noncomputable def box689 : List (Fin 29) := [1,2,8,16,22,26,27]
private noncomputable def box690 : List (Fin 29) := [1,6,11,16,19,20,27]
private noncomputable def box691 : List (Fin 29) := [1,5,9,11,20,26,27]
private noncomputable def box692 : List (Fin 29) := [1,2,10,18,21,24,27]
private noncomputable def box693 : List (Fin 29) := [3,8,11,14,17,20,24]
private noncomputable def box694 : List (Fin 29) := [3,8,12,15,19,21,22]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(18502,box674),(48459,box675),(3886,box676),(77865,box677),(22591,box678),(3219,box679),(39556,box680),(8787,box681),(16443,box682),(129311,box488),(21808,box683),(56608,box684),(783,box685),(39324,box686),(10237,box687),(82012,box688),(4524,box689),(11397,box690),(33205,box691),(57159,box692),(43906,box693),(667,box23),(13833,box694),(3219,box24),(28942,box22)] [] 187369
private theorem checked101 : leaf101.checkCount tally 6 376740 mask99 pos99 neg70 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq99 checked101
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg70 := SignCertificate.splitExcludes box650 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg70 := SignCertificate.splitExcludes box632 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg70 := SignCertificate.splitExcludes box613 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg70 := SignCertificate.splitExcludes box598 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg70 := SignCertificate.splitExcludes box591 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg70 := SignCertificate.splitExcludes box579 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg70 := SignCertificate.splitExcludes box572 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg70 := SignCertificate.splitExcludes box564 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg70 := SignCertificate.splitExcludes box553 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg70 := SignCertificate.splitExcludes box540 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg70 := SignCertificate.splitExcludes box531 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg70 := SignCertificate.splitExcludes box523 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg70 := SignCertificate.splitExcludes box513 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg70 := SignCertificate.splitExcludes box501 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.splitExcludes box489 (by decide) ok73 ok72
private noncomputable def box695 : List (Fin 29) := [2,5,7,10,15,18,28]
private noncomputable def pos102 := box695 :: pos70
private noncomputable def neg102 := box695 :: seedNeg
private noncomputable def mask102 := fullMask 1 box695 ||| mask70
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box695 ||| a) eq70
private noncomputable def box696 : List (Fin 29) := [1,9,13,17,19,23,26]
private noncomputable def box697 : List (Fin 29) := [4,6,11,13,17,23,26]
private noncomputable def box698 : List (Fin 29) := [4,6,9,17,19,23,25]
private noncomputable def box699 : List (Fin 29) := [4,6,9,13,18,22,27]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(145,box24),(232,box695),(58,box696),(58,box23),(174,box22),(29,box306),(58,box697),(58,box698),(58,box699)] [(29,box488)] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask70 pos70 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos70 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq70 checked103
private noncomputable def box700 : List (Fin 29) := [2,5,9,12,15,18,26]
private noncomputable def pos104 := box700 :: pos102
private noncomputable def neg104 := box700 :: seedNeg
private noncomputable def mask104 := fullMask 1 box700 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box700 ||| a) eq102
private noncomputable def box701 : List (Fin 29) := [4,8,9,16,17,23,25]
private noncomputable def box702 : List (Fin 29) := [3,7,10,19,20,23,24]
private noncomputable def box703 : List (Fin 29) := [4,7,11,15,19,22,24]
private noncomputable def box704 : List (Fin 29) := [4,7,11,14,19,23,24]
private noncomputable def box705 : List (Fin 29) := [3,7,11,17,19,23,24]
private noncomputable def box706 : List (Fin 29) := [1,8,10,16,19,22,28]
private noncomputable def box707 : List (Fin 29) := [1,6,11,15,19,23,28]
private noncomputable def box708 : List (Fin 29) := [1,6,11,16,20,22,28]
private noncomputable def box709 : List (Fin 29) := [6,8,10,14,17,23,24]
private noncomputable def box710 : List (Fin 29) := [4,6,8,14,17,23,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(261,box24),(29,box701),(754,box700),(261,box22),(87,box702),(29,box703),(116,box704),(116,box705),(319,box21),(87,box706),(87,box707),(261,box708),(58,box709),(116,box710)] [(58,box9)] 609
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box711 : List (Fin 29) := [3,5,7,10,15,21,23]
private noncomputable def pos106 := box711 :: pos104
private noncomputable def neg106 := box711 :: seedNeg
private noncomputable def mask106 := fullMask 1 box711 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box711 ||| a) eq104
private noncomputable def box712 : List (Fin 29) := [2,8,9,17,18,25,26]
private noncomputable def box713 : List (Fin 29) := [1,6,9,17,19,24,28]
private noncomputable def box714 : List (Fin 29) := [2,10,13,16,18,19,28]
private noncomputable def box715 : List (Fin 29) := [1,9,11,17,19,22,27]
private noncomputable def box716 : List (Fin 29) := [2,9,13,14,17,20,28]
private noncomputable def box717 : List (Fin 29) := [2,9,12,16,18,20,27]
private noncomputable def box718 : List (Fin 29) := [2,8,12,17,18,20,27]
private noncomputable def box719 : List (Fin 29) := [1,6,11,14,18,25,28]
private noncomputable def box720 : List (Fin 29) := [1,6,12,16,18,26,27]
private noncomputable def box721 : List (Fin 29) := [2,6,9,13,19,25,27]
private noncomputable def box722 : List (Fin 29) := [2,8,13,16,17,22,26]
private noncomputable def box723 : List (Fin 29) := [1,8,9,17,19,26,27]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(464,box711),(58,box22),(232,box23),(29,box712),(116,box713),(116,box714),(87,box715),(29,box716),(58,box717),(29,box718),(145,box719),(29,box720),(58,box721),(116,box21),(87,box722),(29,box723)] [] 406
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box724 : List (Fin 29) := [1,5,9,12,18,20,25]
private noncomputable def pos108 := box724 :: pos106
private noncomputable def neg108 := box724 :: seedNeg
private noncomputable def mask108 := fullMask 1 box724 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box724 ||| a) eq106
private noncomputable def box725 : List (Fin 29) := [3,7,8,15,19,23,26]
private noncomputable def box726 : List (Fin 29) := [2,7,8,14,22,23,27]
private noncomputable def box727 : List (Fin 29) := [4,7,11,13,17,19,28]
private noncomputable def box728 : List (Fin 29) := [4,8,11,16,17,22,24]
private noncomputable def box729 : List (Fin 29) := [2,7,13,15,17,23,26]
private noncomputable def box730 : List (Fin 29) := [2,6,10,15,17,22,28]
private noncomputable def box731 : List (Fin 29) := [4,6,8,13,16,23,28]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(174,box24),(29,box725),(290,box724),(29,box726),(87,box727),(29,box728),(58,box729),(29,box22),(29,box730),(87,box731)] [] 203
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box732 : List (Fin 29) := [2,5,8,9,16,22,25]
private noncomputable def pos110 := box732 :: pos108
private noncomputable def neg110 := box732 :: seedNeg
private noncomputable def mask110 : Nat := unionDigits% 29 1 1 seedMask [0,10,13,15,17,21,24] [2,5,10,14,17,19,23] [0,4,6,13,18,25,28] [2,5,7,10,15,18,28] [2,5,9,12,15,18,26] [3,5,7,10,15,21,23] [1,5,9,12,18,20,25] [2,5,8,9,16,22,25]
private theorem cached110 : fullMask 1 box732 ||| mask108 = mask110 := by decide +kernel
private theorem eq110 : fullUnion 1 pos110 = mask110 := (congrArg (fun a => fullMask 1 box732 ||| a) eq108).trans cached110
private noncomputable def box733 : List (Fin 29) := [3,8,12,15,18,19,27]
private noncomputable def box734 : List (Fin 29) := [1,7,12,15,17,23,28]
private noncomputable def box735 : List (Fin 29) := [1,7,13,15,20,21,28]
private noncomputable def box736 : List (Fin 29) := [3,6,11,13,19,21,27]
private noncomputable def box737 : List (Fin 29) := [6,9,12,15,18,20,23]
private noncomputable def box738 : List (Fin 29) := [4,7,11,15,17,19,27]
private noncomputable def box739 : List (Fin 29) := [1,7,12,17,19,21,28]
private noncomputable def box740 : List (Fin 29) := [1,6,11,16,18,23,28]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(58,box24),(261,box732),(29,box733),(58,box734),(29,box735),(145,box23),(58,box736),(29,box737),(58,box738),(58,box739),(58,box740)] [] 203
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box741 : List (Fin 29) := [1,3,6,11,16,23,28]
private noncomputable def pos112 := box741 :: pos110
private noncomputable def neg112 := box741 :: seedNeg
private noncomputable def mask112 := fullMask 1 box741 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box741 ||| a) eq110
private noncomputable def box742 : List (Fin 29) := [2,8,13,15,18,20,27]
private noncomputable def box743 : List (Fin 29) := [4,8,9,13,17,22,26]
private noncomputable def box744 : List (Fin 29) := [5,8,12,13,17,19,26]
private noncomputable def box745 : List (Fin 29) := [5,9,13,15,16,19,25]
private noncomputable def box746 : List (Fin 29) := [5,9,10,13,19,20,25]
private noncomputable def box747 : List (Fin 29) := [2,5,10,16,18,24,27]
private noncomputable def box748 : List (Fin 29) := [2,9,12,15,18,21,26]
private noncomputable def box749 : List (Fin 29) := [2,7,13,15,19,21,26]
private noncomputable def box750 : List (Fin 29) := [5,9,10,14,18,21,24]
private noncomputable def box751 : List (Fin 29) := [5,7,9,14,18,22,25]
private noncomputable def box752 : List (Fin 29) := [4,8,9,15,18,22,25]
private noncomputable def box753 : List (Fin 29) := [5,8,14,16,18,19,24]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box22),(290,box23),(638,box741),(58,box742),(87,box743),(116,box744),(29,box745),(145,box21),(58,box746),(87,box747),(87,box748),(319,box293),(29,box749),(145,box750),(116,box751),(87,box752),(58,box753)] [(29,box488)] 609
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box754 : List (Fin 29) := [1,4,8,10,17,20,28]
private noncomputable def pos114 := box754 :: pos112
private noncomputable def neg114 := box754 :: seedNeg
private noncomputable def mask114 := fullMask 1 box754 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box754 ||| a) eq112
private noncomputable def box755 : List (Fin 29) := [2,9,13,15,18,22,25]
private noncomputable def box756 : List (Fin 29) := [5,9,11,13,16,19,26]
private noncomputable def box757 : List (Fin 29) := [5,7,12,15,16,19,26]
private noncomputable def box758 : List (Fin 29) := [2,7,11,14,18,23,26]
private noncomputable def box759 : List (Fin 29) := [5,6,12,15,18,22,24]
private noncomputable def box760 : List (Fin 29) := [3,6,9,14,19,23,26]
private noncomputable def box761 : List (Fin 29) := [3,6,9,15,18,23,26]
private noncomputable def box762 : List (Fin 29) := [3,6,12,16,19,23,24]
private noncomputable def box763 : List (Fin 29) := [2,6,13,16,19,23,25]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(116,box24),(87,box21),(232,box754),(58,box755),(29,box756),(29,box22),(58,box757),(58,box758),(58,box759),(29,box760),(29,box761),(29,box762),(58,box763)] [(29,box488)] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box764 : List (Fin 29) := [2,5,8,14,16,20,24]
private noncomputable def pos116 := box764 :: pos114
private noncomputable def neg116 := box764 :: seedNeg
private noncomputable def mask116 := fullMask 1 box764 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box764 ||| a) eq114
private noncomputable def box765 : List (Fin 29) := [4,6,10,13,17,22,26]
private noncomputable def box766 : List (Fin 29) := [1,6,12,15,18,23,28]
private noncomputable def box767 : List (Fin 29) := [1,8,12,18,19,22,26]
private noncomputable def box768 : List (Fin 29) := [3,8,11,12,17,23,26]
private noncomputable def box769 : List (Fin 29) := [3,9,11,16,18,19,26]
private noncomputable def box770 : List (Fin 29) := [1,9,11,15,19,22,27]
private noncomputable def box771 : List (Fin 29) := [1,8,10,15,18,23,28]
private noncomputable def box772 : List (Fin 29) := [1,7,10,14,19,23,28]
private noncomputable def box773 : List (Fin 29) := [3,6,10,11,19,22,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(29,box765),(232,box764),(87,box766),(174,box21),(29,box767),(29,box22),(58,box768),(58,box769),(29,box770),(29,box771),(29,box772),(58,box773)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box774 : List (Fin 29) := [1,4,6,14,17,23,26]
private noncomputable def pos118 := box774 :: pos116
private noncomputable def neg118 := box774 :: seedNeg
private noncomputable def mask118 := fullMask 1 box774 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box774 ||| a) eq116
private noncomputable def box775 : List (Fin 29) := [4,8,10,13,18,21,25]
private noncomputable def box776 : List (Fin 29) := [2,4,11,16,19,22,28]
private noncomputable def box777 : List (Fin 29) := [4,7,9,13,16,20,28]
private noncomputable def box778 : List (Fin 29) := [5,8,9,13,15,20,28]
private noncomputable def box779 : List (Fin 29) := [3,8,11,13,18,22,25]
private noncomputable def box780 : List (Fin 29) := [2,9,13,16,19,22,24]
private noncomputable def box781 : List (Fin 29) := [2,7,9,11,19,24,28]
private noncomputable def box782 : List (Fin 29) := [2,7,10,12,19,22,28]
private noncomputable def box783 : List (Fin 29) := [2,7,10,13,19,21,28]
private noncomputable def box784 : List (Fin 29) := [5,7,9,11,17,22,27]
private noncomputable def box785 : List (Fin 29) := [5,9,11,13,19,20,24]
private noncomputable def box786 : List (Fin 29) := [5,8,10,13,16,19,27]
private noncomputable def box787 : List (Fin 29) := [3,8,9,13,18,20,28]
private noncomputable def box788 : List (Fin 29) := [3,9,11,13,15,20,28]
private noncomputable def box789 : List (Fin 29) := [3,9,11,15,17,18,28]
private noncomputable def box790 : List (Fin 29) := [3,5,9,14,18,22,28]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(754,box24),(29,box775),(203,box776),(2726,box774),(87,box777),(87,box778),(1276,box22),(725,box779),(29,box780),(290,box781),(754,box782),(58,box783),(145,box784),(261,box785),(435,box786),(58,box787),(261,box788),(145,box789),(87,box790)] [] 2030
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box791 : List (Fin 29) := [4,7,9,13,15,17,21]
private noncomputable def pos120 := box791 :: pos118
private noncomputable def neg120 := box791 :: seedNeg
private noncomputable def mask120 := fullMask 1 box791 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box791 ||| a) eq118
private noncomputable def box792 : List (Fin 29) := [2,5,8,12,20,25,28]
private noncomputable def box793 : List (Fin 29) := [1,8,11,17,19,23,26]
private noncomputable def box794 : List (Fin 29) := [1,6,12,17,20,23,26]
private noncomputable def box795 : List (Fin 29) := [2,5,8,17,19,23,28]
private noncomputable def box796 : List (Fin 29) := [1,6,11,16,19,22,28]
private noncomputable def box797 : List (Fin 29) := [2,6,10,16,19,23,26]
private noncomputable def box798 : List (Fin 29) := [1,3,11,18,20,25,28]
private noncomputable def box799 : List (Fin 29) := [1,5,11,16,19,25,27]
private noncomputable def box800 : List (Fin 29) := [2,6,10,12,18,24,28]
private noncomputable def box801 : List (Fin 29) := [2,6,12,16,18,22,26]
private noncomputable def box802 : List (Fin 29) := [2,8,11,15,18,24,25]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(145,box24),(232,box791),(29,box792),(29,box793),(29,box22),(29,box794),(58,box23),(29,box795),(58,box796),(29,box21),(58,box797),(58,box798),(29,box799),(29,box800),(29,box801),(29,box802)] [(58,box25)] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box803 : List (Fin 29) := [1,2,10,13,18,21,27]
private noncomputable def pos122 := box803 :: pos120
private noncomputable def neg122 := box803 :: seedNeg
private noncomputable def mask122 := fullMask 1 box803 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box803 ||| a) eq120
private noncomputable def box804 : List (Fin 29) := [3,5,11,15,16,23,27]
private noncomputable def box805 : List (Fin 29) := [4,7,11,14,16,22,25]
private noncomputable def box806 : List (Fin 29) := [5,6,10,16,17,20,26]
private noncomputable def box807 : List (Fin 29) := [3,8,13,15,17,19,26]
private noncomputable def box808 : List (Fin 29) := [6,8,11,16,17,19,24]
private noncomputable def box809 : List (Fin 29) := [3,7,9,16,18,23,25]
private noncomputable def box810 : List (Fin 29) := [3,6,15,16,19,20,25]
private noncomputable def box811 : List (Fin 29) := [3,8,9,15,16,20,28]
private noncomputable def box812 : List (Fin 29) := [3,6,8,13,17,23,28]
private noncomputable def box813 : List (Fin 29) := [3,6,11,16,17,21,26]
private noncomputable def box814 : List (Fin 29) := [3,6,8,11,19,23,28]
private noncomputable def box815 : List (Fin 29) := [5,6,9,14,16,23,26]
private noncomputable def box816 : List (Fin 29) := [5,7,9,14,17,22,25]
private noncomputable def box817 : List (Fin 29) := [4,5,9,15,16,22,28]
private noncomputable def box818 : List (Fin 29) := [5,8,11,15,17,22,23]
private noncomputable def box819 : List (Fin 29) := [5,9,11,15,18,20,23]
private noncomputable def box820 : List (Fin 29) := [5,7,10,12,16,19,28]
private noncomputable def box821 : List (Fin 29) := [3,5,7,17,19,22,28]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(928,box804),(754,box805),(957,box21),(11977,box803),(58,box806),(87,box807),(2378,box808),(1421,box22),(1856,box809),(29,box810),(9599,box23),(696,box811),(1276,box812),(609,box813),(6003,box814),(1624,box815),(6960,box816),(667,box817),(116,box818),(174,box819),(957,box820),(493,box821)] [] 11977
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box822 : List (Fin 29) := [2,8,10,14,16,19,23]
private noncomputable def pos124 := box822 :: pos122
private noncomputable def neg124 := box822 :: seedNeg
private noncomputable def mask124 := fullMask 1 box822 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box822 ||| a) eq122
private noncomputable def box823 : List (Fin 29) := [1,5,12,17,18,23,28]
private noncomputable def box824 : List (Fin 29) := [4,6,8,11,18,22,28]
private noncomputable def box825 : List (Fin 29) := [1,6,11,12,20,24,28]
private noncomputable def box826 : List (Fin 29) := [3,6,9,15,18,22,26]
private noncomputable def box827 : List (Fin 29) := [5,6,9,12,17,20,28]
private noncomputable def box828 : List (Fin 29) := [1,5,12,15,20,22,28]
private noncomputable def box829 : List (Fin 29) := [3,7,9,11,17,22,28]
private noncomputable def box830 : List (Fin 29) := [1,3,11,17,20,25,28]
private noncomputable def box831 : List (Fin 29) := [3,5,10,12,18,22,28]
private noncomputable def box832 : List (Fin 29) := [1,6,11,17,18,24,27]
private noncomputable def box833 : List (Fin 29) := [1,9,11,17,19,22,26]
private noncomputable def box834 : List (Fin 29) := [5,6,9,13,17,22,26]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(29,box823),(29,box24),(29,box824),(464,box822),(377,box21),(29,box825),(174,box826),(58,box827),(174,box23),(29,box828),(29,box829),(29,box830),(87,box831),(87,box832),(29,box833),(29,box834)] [] 406
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box835 : List (Fin 29) := [5,8,9,13,16,18,20]
private noncomputable def pos126 := box835 :: pos124
private noncomputable def neg126 := box835 :: seedNeg
private noncomputable def mask126 : Nat := unionDigits% 29 1 1 mask110 [1,3,6,11,16,23,28] [1,4,8,10,17,20,28] [2,5,8,14,16,20,24] [1,4,6,14,17,23,26] [4,7,9,13,15,17,21] [1,2,10,13,18,21,27] [2,8,10,14,16,19,23] [5,8,9,13,16,18,20]
private theorem cached126 : fullMask 1 box835 ||| mask124 = mask126 := by decide +kernel
private theorem eq126 : fullUnion 1 pos126 = mask126 := (congrArg (fun a => fullMask 1 box835 ||| a) eq124).trans cached126
private noncomputable def box836 : List (Fin 29) := [2,6,11,12,17,23,28]
private noncomputable def box837 : List (Fin 29) := [1,6,12,16,19,24,26]
private noncomputable def box838 : List (Fin 29) := [1,7,11,16,19,23,26]
private noncomputable def box839 : List (Fin 29) := [3,6,10,12,18,23,26]
private noncomputable def box840 : List (Fin 29) := [2,6,11,14,19,22,26]
private noncomputable def box841 : List (Fin 29) := [2,3,11,17,19,23,28]
private noncomputable def box842 : List (Fin 29) := [2,7,10,16,19,23,25]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(203,box835),(145,box24),(145,box21),(87,box836),(29,box837),(29,box838),(29,box839),(58,box840),(58,box23),(29,box841),(29,box842)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box843 : List (Fin 29) := [4,6,8,12,17,19,23]
private noncomputable def pos128 := box843 :: pos126
private noncomputable def neg128 := box843 :: seedNeg
private noncomputable def mask128 := fullMask 1 box843 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box843 ||| a) eq126
private noncomputable def box844 : List (Fin 29) := [1,5,9,14,20,24,28]
private noncomputable def box845 : List (Fin 29) := [2,7,11,15,16,24,26]
private noncomputable def box846 : List (Fin 29) := [2,7,10,14,15,25,27]
private noncomputable def box847 : List (Fin 29) := [2,7,10,15,18,22,26]
private noncomputable def box848 : List (Fin 29) := [2,5,13,16,18,22,26]
private noncomputable def box849 : List (Fin 29) := [1,8,11,13,18,22,28]
private noncomputable def box850 : List (Fin 29) := [1,3,10,16,20,25,28]
private noncomputable def box851 : List (Fin 29) := [3,9,11,14,16,20,26]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(87,box844),(29,box22),(58,box21),(203,box843),(29,box845),(29,box846),(87,box847),(116,box24),(58,box848),(58,box849),(58,box850),(29,box851)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box852 : List (Fin 29) := [3,5,9,14,18,20,24]
private noncomputable def pos130 := box852 :: pos128
private noncomputable def neg130 := box852 :: seedNeg
private noncomputable def mask130 := fullMask 1 box852 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box852 ||| a) eq128
private noncomputable def box853 : List (Fin 29) := [1,7,12,15,16,22,28]
private noncomputable def box854 : List (Fin 29) := [2,6,11,14,17,23,26]
private noncomputable def box855 : List (Fin 29) := [1,6,12,17,19,22,26]
private noncomputable def box856 : List (Fin 29) := [1,7,10,17,19,23,26]
private noncomputable def box857 : List (Fin 29) := [1,8,11,15,19,22,26]
private noncomputable def box858 : List (Fin 29) := [1,9,11,13,17,22,28]
private noncomputable def box859 : List (Fin 29) := [2,6,10,12,16,23,28]
private noncomputable def box860 : List (Fin 29) := [2,7,11,16,17,19,28]
private noncomputable def box861 : List (Fin 29) := [3,8,10,14,17,19,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(29,box853),(29,box22),(174,box21),(58,box854),(203,box852),(29,box855),(29,box856),(87,box857),(29,box858),(116,box859),(29,box860),(29,box861)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box862 : List (Fin 29) := [3,6,8,10,14,20,28]
private noncomputable def pos132 := box862 :: pos130
private noncomputable def neg132 := box862 :: seedNeg
private noncomputable def mask132 := fullMask 1 box862 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box862 ||| a) eq130
private noncomputable def box863 : List (Fin 29) := [1,7,12,15,17,23,26]
private noncomputable def box864 : List (Fin 29) := [2,9,12,16,17,22,24]
private noncomputable def box865 : List (Fin 29) := [2,5,9,16,18,22,27]
private noncomputable def box866 : List (Fin 29) := [1,5,12,17,19,22,26]
private noncomputable def box867 : List (Fin 29) := [4,9,12,15,17,19,24]
private noncomputable def box868 : List (Fin 29) := [1,9,11,16,18,23,25]
private noncomputable def box869 : List (Fin 29) := [1,7,11,14,16,22,28]
private noncomputable def box870 : List (Fin 29) := [2,6,11,18,19,22,24]
private noncomputable def box871 : List (Fin 29) := [1,5,12,16,19,23,26]
private noncomputable def box872 : List (Fin 29) := [2,8,11,15,18,23,24]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(145,box21),(29,box22),(29,box863),(58,box417),(174,box862),(29,box864),(29,box865),(87,box866),(58,box867),(29,box868),(29,box24),(29,box869),(29,box870),(29,box871),(58,box872)] [] 203
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box873 : List (Fin 29) := [1,8,12,15,18,20,26]
private noncomputable def box874 : List (Fin 29) := [1,8,11,16,19,22,24]
private noncomputable def box875 : List (Fin 29) := [6,7,10,14,15,18,26]
private noncomputable def box876 : List (Fin 29) := [5,7,10,13,15,18,27]
private noncomputable def box877 : List (Fin 29) := [2,7,10,13,17,19,28]
private noncomputable def box878 : List (Fin 29) := [1,6,7,15,19,23,28]
private noncomputable def box879 : List (Fin 29) := [2,3,7,16,19,23,28]
private noncomputable def box880 : List (Fin 29) := [2,7,9,16,17,23,25]
private noncomputable def box881 : List (Fin 29) := [4,5,9,15,16,22,26]
private noncomputable def box882 : List (Fin 29) := [2,5,9,14,17,21,28]
private noncomputable def box883 : List (Fin 29) := [3,6,9,11,17,21,28]
private noncomputable def box884 : List (Fin 29) := [2,6,11,13,17,22,26]
private noncomputable def box885 : List (Fin 29) := [2,5,11,13,18,22,26]
private noncomputable def box886 : List (Fin 29) := [2,6,9,11,18,23,27]
private noncomputable def box887 : List (Fin 29) := [4,5,9,10,18,23,27]
private noncomputable def box888 : List (Fin 29) := [5,9,10,13,19,20,23]
private noncomputable def box889 : List (Fin 29) := [3,6,9,12,19,23,25]
private noncomputable def box890 : List (Fin 29) := [1,5,11,15,17,23,27]
private noncomputable def box891 : List (Fin 29) := [1,5,11,15,20,23,25]
private noncomputable def box892 : List (Fin 29) := [4,6,8,10,17,22,28]
private noncomputable def box893 : List (Fin 29) := [3,6,10,13,16,19,28]
private noncomputable def box894 : List (Fin 29) := [3,6,11,16,18,22,23]
private noncomputable def box895 : List (Fin 29) := [3,6,9,14,18,22,25]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(8729,box873),(8961,box874),(29,box875),(6235,box876),(1943,box877),(638,box878),(4611,box879),(3132,box880),(1595,box22),(9048,box23),(5945,box24),(957,box881),(7801,box882),(1247,box883),(3944,box884),(1247,box885),(1276,box886),(1914,box887),(174,box888),(4582,box889),(1218,box890),(4408,box891),(7366,box21),(4669,box892),(3045,box893),(1653,box894),(2871,box895)] [] 23954
private theorem checked134 : leaf134.checkCount tally 6 376740 mask132 pos132 seedNeg := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq132 checked134
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box862 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box852 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box843 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box835 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box822 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box803 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box791 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box774 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box764 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box754 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box741 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box732 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box724 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box711 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box700 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos70 seedNeg := SignCertificate.splitExcludes box695 (by decide) ok104 ok103
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 seedNeg := SignCertificate.splitExcludes box488 (by decide) ok102 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box478 (by decide) ok70 ok69
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box25 (by decide) ok68 ok1

theorem region20 : SignCertificate.Excludes 28 6 [[3,8,9,10,15,17,23],[2,6,9,15,17,19,22],[4,7,8,11,15,17,20],[2,5,9,13,15,18,24],[2,4,5,7,15,19,28],[1,3,5,11,18,23,26],[1,6,8,11,15,21,25],[2,5,8,9,13,18,26],[1,3,8,13,18,21,23],[0,5,9,13,18,24,27],[5,6,8,9,13,17,22],[1,5,8,10,15,18,27],[1,5,11,13,16,18,22],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,7,13,21,25,27],[0,8,12,16,20,21,25],[0,4,12,14,20,24,26],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
