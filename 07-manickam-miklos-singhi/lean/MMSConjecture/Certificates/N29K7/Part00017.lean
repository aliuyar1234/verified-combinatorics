import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00016

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [4,7,8,12,16,17,22]
private noncomputable def box1 : List (Fin 29) := [1,5,7,11,16,21,26]
private noncomputable def box2 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box3 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box4 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box5 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box6 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box7 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7]
private noncomputable def box8 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box9 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box8,box9]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [1,5,7,11,16,21,26] [4,7,8,12,16,17,22]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box10 : List (Fin 29) := [0,4,10,12,14,22,28]
private noncomputable def pos0 := box10 :: seedPos
private noncomputable def neg0 := box10 :: seedNeg
private noncomputable def mask0 := fullMask 1 box10 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box10 ||| a) seedEq
private noncomputable def box11 : List (Fin 29) := [2,5,7,15,17,19,25]
private noncomputable def pos1 := box11 :: seedPos
private noncomputable def neg1 := box11 :: neg0
private noncomputable def mask1 := fullMask 1 box11 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box11 ||| a) seedEq
private noncomputable def box12 : List (Fin 29) := [5,8,9,12,20,23,27]
private noncomputable def box13 : List (Fin 29) := [6,7,9,13,22,24,26]
private noncomputable def box14 : List (Fin 29) := [1,8,13,17,21,23,27]
private noncomputable def box15 : List (Fin 29) := [1,9,13,19,23,24,26]
private noncomputable def box16 : List (Fin 29) := [6,8,11,13,17,23,26]
private noncomputable def box17 : List (Fin 29) := [7,9,11,13,20,21,26]
private noncomputable def box18 : List (Fin 29) := [6,9,11,17,20,22,24]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(290,box11),(203,box10),(116,box9),(29,box12),(29,box13),(58,box14),(29,box15),(29,box16),(29,box17),(29,box18)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box19 : List (Fin 29) := [1,6,11,13,16,17,24]
private noncomputable def pos3 := box19 :: pos1
private noncomputable def neg3 := box19 :: neg0
private noncomputable def mask3 := fullMask 1 box19 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box19 ||| a) eq1
private noncomputable def box20 : List (Fin 29) := [4,8,10,16,19,22,26]
private noncomputable def box21 : List (Fin 29) := [5,7,10,15,20,22,26]
private noncomputable def box22 : List (Fin 29) := [3,5,8,18,21,25,27]
private noncomputable def box23 : List (Fin 29) := [3,7,9,15,19,23,27]
private noncomputable def box24 : List (Fin 29) := [4,7,9,17,20,23,26]
private noncomputable def box25 : List (Fin 29) := [5,8,9,15,19,23,26]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(87,box8),(290,box19),(29,box20),(29,box21),(145,box22),(116,box10),(29,box23),(58,box24),(29,box25),(29,box9)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box26 : List (Fin 29) := [1,3,6,9,19,24,25]
private noncomputable def pos5 := box26 :: pos3
private noncomputable def neg5 := box26 :: neg0
private noncomputable def mask5 := fullMask 1 box26 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box26 ||| a) eq3
private noncomputable def box27 : List (Fin 29) := [2,8,15,16,21,22,26]
private noncomputable def box28 : List (Fin 29) := [5,7,13,16,17,20,27]
private noncomputable def box29 : List (Fin 29) := [2,8,13,16,17,23,27]
private noncomputable def box30 : List (Fin 29) := [2,8,12,14,18,23,27]
private noncomputable def box31 : List (Fin 29) := [2,10,13,17,18,23,26]
private noncomputable def box32 : List (Fin 29) := [7,11,15,18,20,21,23]
private noncomputable def box33 : List (Fin 29) := [5,8,13,16,18,20,26]
private noncomputable def box34 : List (Fin 29) := [5,7,11,15,17,21,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(29,box27),(232,box26),(29,box8),(29,box28),(174,box10),(58,box29),(29,box30),(29,box31),(58,box32),(87,box33),(87,box34)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box35 : List (Fin 29) := [1,2,6,8,16,18,28]
private noncomputable def pos7 := box35 :: pos5
private noncomputable def neg7 := box35 :: neg0
private noncomputable def mask7 := fullMask 1 box35 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box35 ||| a) eq5
private noncomputable def box36 : List (Fin 29) := [5,9,13,18,19,20,25]
private noncomputable def box37 : List (Fin 29) := [4,9,11,15,17,22,26]
private noncomputable def box38 : List (Fin 29) := [5,10,12,13,17,22,26]
private noncomputable def box39 : List (Fin 29) := [5,7,11,13,19,23,26]
private noncomputable def box40 : List (Fin 29) := [4,7,12,15,20,23,25]
private noncomputable def box41 : List (Fin 29) := [5,9,13,15,17,22,25]
private noncomputable def box42 : List (Fin 29) := [7,11,13,16,20,22,23]
private noncomputable def box43 : List (Fin 29) := [5,9,12,15,18,20,26]
private noncomputable def box44 : List (Fin 29) := [4,9,12,16,18,22,25]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(29,box36),(203,box35),(203,box9),(58,box37),(29,box38),(87,box39),(87,box40),(29,box41),(29,box42),(29,box43),(58,box44)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box45 : List (Fin 29) := [1,5,11,13,17,20,23]
private noncomputable def pos9 := box45 :: pos7
private noncomputable def neg9 := box45 :: neg0
private noncomputable def mask9 := fullMask 1 box45 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box45 ||| a) eq7
private noncomputable def box46 : List (Fin 29) := [4,6,8,16,18,25,27]
private noncomputable def box47 : List (Fin 29) := [4,8,9,16,18,24,26]
private noncomputable def box48 : List (Fin 29) := [4,7,8,16,23,25,26]
private noncomputable def box49 : List (Fin 29) := [3,7,9,15,21,22,27]
private noncomputable def box50 : List (Fin 29) := [2,8,10,16,21,22,27]
private noncomputable def box51 : List (Fin 29) := [3,6,8,15,19,26,27]
private noncomputable def box52 : List (Fin 29) := [5,7,8,10,21,26,28]
private noncomputable def box53 : List (Fin 29) := [3,7,9,18,19,25,26]
private noncomputable def box54 : List (Fin 29) := [3,7,10,15,19,24,26]
private noncomputable def box55 : List (Fin 29) := [5,7,10,16,19,24,25]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(290,box8),(435,box10),(1247,box45),(87,box46),(203,box47),(87,box48),(232,box49),(29,box50),(319,box51),(145,box9),(87,box52),(87,box53),(29,box54),(87,box55)] [] 812
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box56 : List (Fin 29) := [0,3,7,17,21,24,27]
private noncomputable def pos11 := box56 :: pos9
private noncomputable def neg11 := box56 :: neg0
private noncomputable def mask11 := fullMask 1 box56 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box56 ||| a) eq9
private noncomputable def box57 : List (Fin 29) := [5,8,10,11,14,18,22]
private noncomputable def pos12 := box57 :: pos9
private noncomputable def neg12 := box57 :: neg11
private noncomputable def mask12 := fullMask 1 box57 ||| mask9
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box57 ||| a) eq9
private noncomputable def box58 : List (Fin 29) := [2,6,12,16,20,25,26]
private noncomputable def box59 : List (Fin 29) := [4,6,12,13,20,24,26]
private noncomputable def box60 : List (Fin 29) := [4,9,13,15,19,20,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(145,box8),(232,box57),(203,box56),(58,box58),(116,box59),(58,box10),(29,box60)] [] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask9 pos9 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos9 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq9 checked13
private noncomputable def box61 : List (Fin 29) := [1,5,8,10,14,18,27]
private noncomputable def pos14 := box61 :: pos12
private noncomputable def neg14 := box61 :: neg11
private noncomputable def mask14 := fullMask 1 box61 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box61 ||| a) eq12
private noncomputable def box62 : List (Fin 29) := [3,7,12,18,19,23,25]
private noncomputable def box63 : List (Fin 29) := [3,6,11,19,21,24,25]
private noncomputable def box64 : List (Fin 29) := [3,6,13,17,20,24,25]
private noncomputable def box65 : List (Fin 29) := [2,7,11,16,20,24,26]
private noncomputable def box66 : List (Fin 29) := [2,6,12,16,20,24,26]
private noncomputable def box67 : List (Fin 29) := [2,9,13,16,21,23,25]
private noncomputable def box68 : List (Fin 29) := [2,6,13,16,21,23,26]
private noncomputable def box69 : List (Fin 29) := [5,9,13,17,19,21,24]
private noncomputable def box70 : List (Fin 29) := [5,7,13,17,21,22,24]
private noncomputable def box71 : List (Fin 29) := [3,7,13,16,20,21,26]
private noncomputable def box72 : List (Fin 29) := [3,9,10,16,19,22,26]
private noncomputable def box73 : List (Fin 29) := [3,9,11,17,20,22,25]
private noncomputable def box74 : List (Fin 29) := [4,7,12,16,19,22,25]
private noncomputable def box75 : List (Fin 29) := [3,7,9,17,21,23,26]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(2581,box8),(6090,box61),(145,box62),(754,box63),(2552,box64),(3509,box10),(1160,box65),(754,box66),(435,box67),(1160,box68),(638,box69),(232,box70),(1102,box71),(145,box72),(522,box73),(1682,box74),(1769,box75)] [] 6090
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box76 : List (Fin 29) := [0,4,9,13,16,25,27]
private noncomputable def pos16 := box76 :: pos14
private noncomputable def neg16 := box76 :: neg11
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,5,7,15,17,19,25] [1,6,11,13,16,17,24] [1,3,6,9,19,24,25] [1,2,6,8,16,18,28] [1,5,11,13,17,20,23] [5,8,10,11,14,18,22] [1,5,8,10,14,18,27] [0,4,9,13,16,25,27]
private theorem cached16 : fullMask 1 box76 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box76 ||| a) eq14).trans cached16
private noncomputable def box77 : List (Fin 29) := [3,6,8,14,18,21,24]
private noncomputable def pos17 := box77 :: pos14
private noncomputable def neg17 := box77 :: neg16
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [2,5,7,15,17,19,25] [1,6,11,13,16,17,24] [1,3,6,9,19,24,25] [1,2,6,8,16,18,28] [1,5,11,13,17,20,23] [5,8,10,11,14,18,22] [1,5,8,10,14,18,27] [3,6,8,14,18,21,24]
private theorem cached17 : fullMask 1 box77 ||| mask14 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box77 ||| a) eq14).trans cached17
private noncomputable def box78 : List (Fin 29) := [2,10,12,16,19,22,26]
private noncomputable def box79 : List (Fin 29) := [5,7,12,17,19,20,26]
private noncomputable def box80 : List (Fin 29) := [7,9,11,16,17,20,26]
private noncomputable def box81 : List (Fin 29) := [2,7,11,17,20,23,26]
private noncomputable def box82 : List (Fin 29) := [5,11,14,18,19,22,23]
private noncomputable def box83 : List (Fin 29) := [1,9,13,18,20,22,27]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(116,box8),(290,box10),(435,box77),(377,box76),(29,box78),(87,box79),(29,box80),(261,box81),(29,box82),(29,box83)] [] 406
private theorem checked18 : leaf18.checkCount tally 6 376740 mask14 pos14 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos14 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq14 checked18
private noncomputable def box84 : List (Fin 29) := [1,4,6,10,17,21,27]
private noncomputable def pos19 := box84 :: pos17
private noncomputable def neg19 := box84 :: neg16
private noncomputable def mask19 := fullMask 1 box84 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box84 ||| a) eq17
private noncomputable def box85 : List (Fin 29) := [5,8,11,15,19,20,26]
private noncomputable def box86 : List (Fin 29) := [5,7,9,14,18,24,26]
private noncomputable def box87 : List (Fin 29) := [3,8,12,17,18,23,25]
private noncomputable def box88 : List (Fin 29) := [3,8,13,15,18,24,25]
private noncomputable def box89 : List (Fin 29) := [3,8,13,16,18,23,25]
private noncomputable def box90 : List (Fin 29) := [7,11,13,16,18,20,24]
private noncomputable def box91 : List (Fin 29) := [5,7,9,13,19,24,26]
private noncomputable def box92 : List (Fin 29) := [3,7,14,16,20,22,25]
private noncomputable def box93 : List (Fin 29) := [2,7,13,16,20,22,26]
private noncomputable def box94 : List (Fin 29) := [3,9,13,15,19,22,25]
private noncomputable def box95 : List (Fin 29) := [3,7,12,15,20,24,25]
private noncomputable def box96 : List (Fin 29) := [2,8,12,17,20,23,25]
private noncomputable def box97 : List (Fin 29) := [6,8,12,15,19,22,24]
private noncomputable def box98 : List (Fin 29) := [2,9,12,16,20,23,25]
private noncomputable def box99 : List (Fin 29) := [2,7,13,14,19,24,26]
private noncomputable def box100 : List (Fin 29) := [3,8,9,15,19,24,26]
private noncomputable def box101 : List (Fin 29) := [3,7,11,16,20,24,25]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(957,box8),(406,box85),(2436,box84),(1479,box10),(435,box86),(261,box87),(319,box88),(696,box89),(290,box90),(116,box91),(203,box92),(638,box93),(58,box94),(116,box95),(174,box96),(58,box97),(348,box98),(319,box99),(522,box100),(261,box101)] [] 2436
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box102 : List (Fin 29) := [3,5,7,17,19,21,24]
private noncomputable def pos21 := box102 :: pos19
private noncomputable def neg21 := box102 :: neg16
private noncomputable def mask21 := fullMask 1 box102 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box102 ||| a) eq19
private noncomputable def box103 : List (Fin 29) := [2,8,11,17,18,23,26]
private noncomputable def box104 : List (Fin 29) := [5,8,12,15,18,20,26]
private noncomputable def box105 : List (Fin 29) := [2,7,11,15,20,23,26]
private noncomputable def box106 : List (Fin 29) := [2,8,11,15,18,22,27]
private noncomputable def box107 : List (Fin 29) := [6,11,13,14,18,20,25]
private noncomputable def box108 : List (Fin 29) := [1,10,15,16,19,23,26]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(29,box8),(174,box10),(203,box102),(174,box76),(58,box103),(29,box104),(87,box105),(29,box106),(29,box107),(29,box108)] [] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box109 : List (Fin 29) := [1,3,6,8,16,25,27]
private noncomputable def pos23 := box109 :: pos21
private noncomputable def neg23 := box109 :: neg16
private noncomputable def mask23 := fullMask 1 box109 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box109 ||| a) eq21
private noncomputable def box110 : List (Fin 29) := [5,9,12,17,19,21,24]
private noncomputable def box111 : List (Fin 29) := [5,7,11,15,18,21,26]
private noncomputable def box112 : List (Fin 29) := [4,7,11,14,18,22,26]
private noncomputable def box113 : List (Fin 29) := [2,7,11,14,20,24,26]
private noncomputable def box114 : List (Fin 29) := [4,10,13,17,19,21,24]
private noncomputable def box115 : List (Fin 29) := [5,9,13,17,20,22,23]
private noncomputable def box116 : List (Fin 29) := [2,7,12,14,20,23,26]
private noncomputable def box117 : List (Fin 29) := [5,10,13,18,19,20,24]
private noncomputable def box118 : List (Fin 29) := [5,11,13,15,18,21,24]
private noncomputable def box119 : List (Fin 29) := [2,9,11,15,20,22,26]
private noncomputable def box120 : List (Fin 29) := [7,11,13,15,18,20,24]
private noncomputable def box121 : List (Fin 29) := [7,9,14,16,18,20,24]
private noncomputable def box122 : List (Fin 29) := [2,7,10,18,20,23,26]
private noncomputable def box123 : List (Fin 29) := [2,7,11,16,19,23,26]
private noncomputable def box124 : List (Fin 29) := [4,9,13,14,18,20,26]
private noncomputable def box125 : List (Fin 29) := [7,9,13,17,20,21,23]
private noncomputable def box126 : List (Fin 29) := [2,7,12,16,20,22,26]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(232,box8),(145,box110),(609,box109),(377,box10),(116,box111),(58,box112),(29,box113),(116,box114),(87,box115),(58,box116),(58,box117),(203,box118),(29,box119),(29,box120),(29,box121),(58,box122),(145,box123),(58,box124),(29,box125),(58,box126)] [] 609
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box127 : List (Fin 29) := [1,3,6,13,19,23,26]
private noncomputable def pos25 := box127 :: pos23
private noncomputable def neg25 := box127 :: neg16
private noncomputable def mask25 := fullMask 1 box127 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box127 ||| a) eq23
private noncomputable def box128 : List (Fin 29) := [5,8,11,14,18,22,25]
private noncomputable def box129 : List (Fin 29) := [4,7,9,16,17,20,28]
private noncomputable def box130 : List (Fin 29) := [7,9,13,16,17,21,24]
private noncomputable def box131 : List (Fin 29) := [6,9,11,16,20,21,24]
private noncomputable def box132 : List (Fin 29) := [5,8,11,12,18,21,27]
private noncomputable def box133 : List (Fin 29) := [8,10,11,16,18,21,24]
private noncomputable def box134 : List (Fin 29) := [2,8,15,17,18,20,27]
private noncomputable def box135 : List (Fin 29) := [4,8,12,17,18,21,25]
private noncomputable def box136 : List (Fin 29) := [6,8,11,15,18,21,25]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(116,box8),(203,box128),(1595,box127),(1015,box10),(87,box129),(87,box130),(377,box131),(29,box132),(261,box133),(261,box134),(551,box76),(174,box135),(290,box136)] [] 1218
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box137 : List (Fin 29) := [3,7,11,15,17,19,21]
private noncomputable def pos27 := box137 :: pos25
private noncomputable def neg27 := box137 :: neg16
private noncomputable def mask27 := fullMask 1 box137 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box137 ||| a) eq25
private noncomputable def box138 : List (Fin 29) := [2,6,12,16,19,23,26]
private noncomputable def box139 : List (Fin 29) := [5,6,8,17,20,24,26]
private noncomputable def box140 : List (Fin 29) := [2,8,10,13,22,24,26]
private noncomputable def box141 : List (Fin 29) := [2,8,11,14,18,24,26]
private noncomputable def box142 : List (Fin 29) := [2,6,13,19,21,23,25]
private noncomputable def box143 : List (Fin 29) := [5,8,10,14,18,23,25]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(58,box138),(58,box8),(174,box137),(145,box76),(145,box10),(87,box139),(58,box56),(29,box140),(29,box141),(29,box142),(29,box143)] [] 203
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box144 : List (Fin 29) := [6,8,11,13,17,18,20]
private noncomputable def pos29 := box144 :: pos27
private noncomputable def neg29 := box144 :: neg16
private noncomputable def mask29 := fullMask 1 box144 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box144 ||| a) eq27
private noncomputable def box145 : List (Fin 29) := [2,5,13,15,19,25,26]
private noncomputable def box146 : List (Fin 29) := [5,7,9,16,20,23,25]
private noncomputable def box147 : List (Fin 29) := [3,5,12,16,19,23,26]
private noncomputable def box148 : List (Fin 29) := [2,6,12,16,22,24,25]
private noncomputable def box149 : List (Fin 29) := [2,7,9,15,21,24,26]
private noncomputable def box150 : List (Fin 29) := [2,6,10,15,21,24,26]
private noncomputable def box151 : List (Fin 29) := [2,5,10,15,22,25,26]
private noncomputable def box152 : List (Fin 29) := [2,5,10,16,22,24,26]
private noncomputable def box153 : List (Fin 29) := [3,7,8,15,23,24,26]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(58,box145),(203,box8),(406,box10),(551,box144),(377,box56),(116,box146),(232,box76),(174,box147),(29,box148),(58,box149),(29,box150),(174,box151),(58,box152),(58,box153)] [] 609
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box154 : List (Fin 29) := [2,5,9,11,18,23,25]
private noncomputable def pos31 := box154 :: pos29
private noncomputable def neg31 := box154 :: neg16
private noncomputable def mask31 := fullMask 1 box154 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box154 ||| a) eq29
private noncomputable def box155 : List (Fin 29) := [1,8,14,16,20,21,27]
private noncomputable def box156 : List (Fin 29) := [7,8,12,14,18,19,26]
private noncomputable def box157 : List (Fin 29) := [3,7,15,16,19,20,26]
private noncomputable def box158 : List (Fin 29) := [6,7,12,15,17,20,26]
private noncomputable def box159 : List (Fin 29) := [5,8,13,16,17,19,26]
private noncomputable def box160 : List (Fin 29) := [6,8,13,16,18,21,24]
private noncomputable def box161 : List (Fin 29) := [5,6,13,16,19,20,26]
private noncomputable def box162 : List (Fin 29) := [1,7,13,15,20,24,26]
private noncomputable def box163 : List (Fin 29) := [5,8,12,14,15,20,27]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(406,box154),(406,box10),(58,box155),(290,box56),(29,box156),(116,box157),(29,box158),(87,box159),(58,box160),(87,box161),(58,box162),(58,box163)] [] 406
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box164 : List (Fin 29) := [1,3,7,10,18,21,28]
private noncomputable def pos33 := box164 :: pos31
private noncomputable def neg33 := box164 :: neg16
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask17 [1,4,6,10,17,21,27] [3,5,7,17,19,21,24] [1,3,6,8,16,25,27] [1,3,6,13,19,23,26] [3,7,11,15,17,19,21] [6,8,11,13,17,18,20] [2,5,9,11,18,23,25] [1,3,7,10,18,21,28]
private theorem cached33 : fullMask 1 box164 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box164 ||| a) eq31).trans cached33
private noncomputable def box165 : List (Fin 29) := [5,8,12,14,19,22,24]
private noncomputable def box166 : List (Fin 29) := [2,7,14,15,17,23,26]
private noncomputable def box167 : List (Fin 29) := [2,6,11,15,20,23,26]
private noncomputable def box168 : List (Fin 29) := [2,6,12,17,19,22,26]
private noncomputable def box169 : List (Fin 29) := [5,8,12,17,20,22,23]
private noncomputable def box170 : List (Fin 29) := [5,10,13,16,17,20,24]
private noncomputable def box171 : List (Fin 29) := [6,8,14,15,19,20,24]
private noncomputable def box172 : List (Fin 29) := [5,10,11,15,17,23,24]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(203,box164),(203,box76),(116,box165),(29,box166),(116,box167),(58,box168),(29,box169),(29,box170),(29,box171),(29,box172)] [] 203
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box173 : List (Fin 29) := [5,8,9,13,16,19,25]
private noncomputable def pos35 := box173 :: pos33
private noncomputable def neg35 := box173 :: neg16
private noncomputable def mask35 := fullMask 1 box173 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box173 ||| a) eq33
private noncomputable def box174 : List (Fin 29) := [4,7,12,17,20,21,24]
private noncomputable def box175 : List (Fin 29) := [5,7,13,16,18,21,24]
private noncomputable def box176 : List (Fin 29) := [5,9,13,14,19,20,24]
private noncomputable def box177 : List (Fin 29) := [1,6,11,14,20,23,27]
private noncomputable def box178 : List (Fin 29) := [4,6,13,14,19,20,26]
private noncomputable def box179 : List (Fin 29) := [1,6,11,16,20,24,26]
private noncomputable def box180 : List (Fin 29) := [1,7,11,17,20,23,26]
private noncomputable def box181 : List (Fin 29) := [6,8,11,15,17,20,25]
private noncomputable def box182 : List (Fin 29) := [3,6,11,16,20,23,25]
private noncomputable def box183 : List (Fin 29) := [3,6,11,15,20,21,26]
private noncomputable def box184 : List (Fin 29) := [2,5,14,17,18,23,26]
private noncomputable def box185 : List (Fin 29) := [2,6,11,17,18,23,26]
private noncomputable def box186 : List (Fin 29) := [2,7,13,15,17,20,27]
private noncomputable def box187 : List (Fin 29) := [2,6,10,15,20,23,26]
private noncomputable def box188 : List (Fin 29) := [2,11,15,18,20,22,23]
private noncomputable def box189 : List (Fin 29) := [2,7,12,15,20,23,25]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(203,box8),(116,box174),(29,box175),(3248,box10),(203,box176),(203,box177),(87,box178),(290,box179),(145,box180),(2813,box56),(29,box181),(87,box182),(551,box183),(3045,box173),(174,box184),(1421,box185),(435,box186),(783,box187),(145,box188),(290,box189)] [] 3451
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box190 : List (Fin 29) := [1,8,12,15,18,22,24]
private noncomputable def pos37 := box190 :: pos35
private noncomputable def neg37 := box190 :: neg16
private noncomputable def mask37 := fullMask 1 box190 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box190 ||| a) eq35
private noncomputable def box191 : List (Fin 29) := [3,5,8,17,20,23,26]
private noncomputable def box192 : List (Fin 29) := [3,7,11,17,19,21,25]
private noncomputable def box193 : List (Fin 29) := [5,7,10,14,18,20,26]
private noncomputable def box194 : List (Fin 29) := [1,7,13,16,19,21,26]
private noncomputable def box195 : List (Fin 29) := [2,6,8,11,20,24,27]
private noncomputable def box196 : List (Fin 29) := [3,6,11,16,19,20,26]
private noncomputable def box197 : List (Fin 29) := [5,7,11,13,16,21,26]
private noncomputable def box198 : List (Fin 29) := [3,6,9,11,17,21,28]
private noncomputable def box199 : List (Fin 29) := [2,6,11,17,19,23,25]
private noncomputable def box200 : List (Fin 29) := [2,5,10,13,17,23,27]
private noncomputable def box201 : List (Fin 29) := [4,7,9,14,19,21,26]
private noncomputable def box202 : List (Fin 29) := [2,5,10,14,20,23,26]
private noncomputable def box203 : List (Fin 29) := [2,6,9,15,19,21,27]
private noncomputable def box204 : List (Fin 29) := [3,5,7,13,16,23,28]
private noncomputable def box205 : List (Fin 29) := [5,7,10,15,19,21,25]
private noncomputable def box206 : List (Fin 29) := [2,5,7,13,18,23,28]
private noncomputable def box207 : List (Fin 29) := [3,6,8,13,16,21,28]
private noncomputable def box208 : List (Fin 29) := [5,8,11,14,19,20,25]
private noncomputable def box209 : List (Fin 29) := [4,7,11,14,17,20,26]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(1392,box76),(261,box8),(986,box10),(261,box191),(116,box192),(493,box193),(203,box194),(667,box56),(1769,box190),(203,box195),(580,box196),(87,box197),(638,box198),(667,box199),(87,box200),(58,box201),(754,box202),(290,box203),(116,box204),(319,box205),(377,box206),(261,box207),(145,box208),(203,box209)] [] 2639
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box210 : List (Fin 29) := [1,7,10,13,16,22,27]
private noncomputable def box211 : List (Fin 29) := [1,7,9,15,21,22,26]
private noncomputable def box212 : List (Fin 29) := [1,7,9,13,19,24,26]
private noncomputable def box213 : List (Fin 29) := [1,7,11,14,20,24,25]
private noncomputable def box214 : List (Fin 29) := [2,7,11,16,19,21,25]
private noncomputable def box215 : List (Fin 29) := [3,4,6,12,16,23,28]
private noncomputable def box216 : List (Fin 29) := [3,4,6,13,15,23,28]
private noncomputable def box217 : List (Fin 29) := [0,5,11,16,21,22,27]
private noncomputable def box218 : List (Fin 29) := [0,5,12,16,18,23,27]
private noncomputable def box219 : List (Fin 29) := [2,5,10,14,16,20,27]
private noncomputable def box220 : List (Fin 29) := [2,5,10,12,19,20,27]
private noncomputable def box221 : List (Fin 29) := [5,6,8,10,16,19,28]
private noncomputable def box222 : List (Fin 29) := [3,6,9,10,17,19,28]
private noncomputable def box223 : List (Fin 29) := [4,10,14,15,17,20,22]
private noncomputable def box224 : List (Fin 29) := [4,9,13,15,17,18,25]
private noncomputable def box225 : List (Fin 29) := [2,4,8,14,18,22,27]
private noncomputable def box226 : List (Fin 29) := [1,3,14,18,20,24,25]
private noncomputable def box227 : List (Fin 29) := [0,4,8,15,18,24,28]
private noncomputable def box228 : List (Fin 29) := [3,6,8,15,17,22,26]
private noncomputable def box229 : List (Fin 29) := [3,7,8,16,18,21,26]
private noncomputable def box230 : List (Fin 29) := [0,5,9,13,18,23,28]
private noncomputable def box231 : List (Fin 29) := [2,6,9,13,18,23,26]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(754,box210),(4930,box211),(8149,box212),(13369,box213),(9715,box214),(5452,box215),(6844,box216),(5104,box217),(7569,box218),(3741,box219),(5945,box220),(2552,box221),(2668,box222),(4147,box223),(4118,box224),(1073,box225),(1827,box226),(841,box227),(2958,box228),(4437,box229),(4843,box56),(609,box230),(8555,box231),(10063,box10)] [] 29029
private theorem checked39 : leaf39.checkCount tally 6 376740 mask37 pos37 neg16 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq37 checked39
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg16 := SignCertificate.splitExcludes box190 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg16 := SignCertificate.splitExcludes box173 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg16 := SignCertificate.splitExcludes box164 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg16 := SignCertificate.splitExcludes box154 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg16 := SignCertificate.splitExcludes box144 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg16 := SignCertificate.splitExcludes box137 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg16 := SignCertificate.splitExcludes box127 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg16 := SignCertificate.splitExcludes box109 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg16 := SignCertificate.splitExcludes box102 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg16 := SignCertificate.splitExcludes box84 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.splitExcludes box77 (by decide) ok19 ok18
private noncomputable def box232 : List (Fin 29) := [5,8,11,13,16,18,20]
private noncomputable def pos40 := box232 :: pos16
private noncomputable def neg40 := box232 :: neg11
private noncomputable def mask40 := fullMask 1 box232 ||| mask16
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box232 ||| a) eq16
private noncomputable def box233 : List (Fin 29) := [2,7,12,18,21,23,25]
private noncomputable def box234 : List (Fin 29) := [5,8,10,17,20,21,25]
private noncomputable def box235 : List (Fin 29) := [4,6,9,14,21,23,26]
private noncomputable def box236 : List (Fin 29) := [4,6,9,17,18,24,26]
private noncomputable def box237 : List (Fin 29) := [4,6,10,14,19,23,26]
private noncomputable def box238 : List (Fin 29) := [2,6,10,16,21,25,26]
private noncomputable def box239 : List (Fin 29) := [2,6,11,15,21,24,26]
private noncomputable def box240 : List (Fin 29) := [5,7,9,12,21,24,26]
private noncomputable def box241 : List (Fin 29) := [2,8,10,15,19,25,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(87,box233),(29,box234),(1044,box232),(841,box56),(522,box8),(174,box9),(493,box10),(203,box235),(87,box236),(232,box237),(29,box238),(319,box239),(87,box240),(58,box241)] [] 1015
private theorem checked41 : leaf41.checkCount tally 6 376740 mask16 pos16 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos16 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq16 checked41
private noncomputable def box242 : List (Fin 29) := [2,6,9,15,18,20,24]
private noncomputable def pos42 := box242 :: pos40
private noncomputable def neg42 := box242 :: neg11
private noncomputable def mask42 := fullMask 1 box242 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box242 ||| a) eq40
private noncomputable def box243 : List (Fin 29) := [5,7,10,13,19,22,26]
private noncomputable def box244 : List (Fin 29) := [4,8,10,15,16,24,26]
private noncomputable def box245 : List (Fin 29) := [1,8,12,16,19,23,27]
private noncomputable def box246 : List (Fin 29) := [5,8,12,15,16,21,26]
private noncomputable def box247 : List (Fin 29) := [3,5,11,17,19,23,26]
private noncomputable def box248 : List (Fin 29) := [5,7,11,13,17,23,26]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(145,box56),(232,box242),(203,box10),(87,box243),(29,box244),(58,box245),(29,box246),(29,box247),(29,box248)] [] 203
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box249 : List (Fin 29) := [4,6,8,11,15,19,26]
private noncomputable def pos44 := box249 :: pos42
private noncomputable def neg44 := box249 :: neg11
private noncomputable def mask44 := fullMask 1 box249 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box249 ||| a) eq42
private noncomputable def box250 : List (Fin 29) := [2,9,13,17,19,22,25]
private noncomputable def box251 : List (Fin 29) := [1,5,13,15,22,24,27]
private noncomputable def box252 : List (Fin 29) := [3,9,13,16,18,21,25]
private noncomputable def box253 : List (Fin 29) := [5,7,10,16,18,23,25]
private noncomputable def box254 : List (Fin 29) := [5,7,12,14,17,23,25]
private noncomputable def box255 : List (Fin 29) := [2,7,13,17,20,23,25]
private noncomputable def box256 : List (Fin 29) := [2,10,14,16,18,23,25]
private noncomputable def box257 : List (Fin 29) := [2,12,13,18,20,23,24]
private noncomputable def box258 : List (Fin 29) := [1,8,13,16,18,23,27]
private noncomputable def box259 : List (Fin 29) := [5,9,12,16,18,20,25]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(174,box8),(609,box249),(145,box250),(29,box251),(435,box10),(435,box56),(58,box9),(116,box252),(29,box253),(29,box254),(116,box255),(87,box256),(87,box257),(87,box258),(87,box259)] [] 609
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box260 : List (Fin 29) := [2,5,8,11,15,23,26]
private noncomputable def pos46 := box260 :: pos44
private noncomputable def neg46 := box260 :: neg11
private noncomputable def mask46 := fullMask 1 box260 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box260 ||| a) eq44
private noncomputable def box261 : List (Fin 29) := [6,10,13,15,18,19,25]
private noncomputable def box262 : List (Fin 29) := [5,9,12,15,18,20,25]
private noncomputable def box263 : List (Fin 29) := [7,9,12,16,18,20,24]
private noncomputable def box264 : List (Fin 29) := [3,6,12,18,19,22,25]
private noncomputable def box265 : List (Fin 29) := [6,8,13,16,17,20,25]
private noncomputable def box266 : List (Fin 29) := [4,8,13,16,19,20,25]
private noncomputable def box267 : List (Fin 29) := [1,8,14,18,19,21,27]
private noncomputable def box268 : List (Fin 29) := [5,9,11,16,19,20,25]
private noncomputable def box269 : List (Fin 29) := [5,6,13,18,19,20,26]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(29,box8),(174,box56),(174,box260),(174,box10),(29,box261),(58,box262),(29,box263),(29,box264),(29,box265),(29,box266),(29,box267),(29,box268),(29,box269)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box270 : List (Fin 29) := [1,5,6,15,19,21,26]
private noncomputable def pos48 := box270 :: pos46
private noncomputable def neg48 := box270 :: neg11
private noncomputable def mask48 := fullMask 1 box270 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box270 ||| a) eq46
private noncomputable def box271 : List (Fin 29) := [2,5,9,16,19,24,27]
private noncomputable def box272 : List (Fin 29) := [3,8,11,14,18,20,27]
private noncomputable def box273 : List (Fin 29) := [8,9,11,17,18,20,24]
private noncomputable def box274 : List (Fin 29) := [3,8,12,16,17,22,25]
private noncomputable def box275 : List (Fin 29) := [3,7,9,13,18,23,27]
private noncomputable def box276 : List (Fin 29) := [2,8,10,13,18,23,27]
private noncomputable def box277 : List (Fin 29) := [4,7,11,16,17,23,25]
private noncomputable def box278 : List (Fin 29) := [2,7,11,16,20,24,25]
private noncomputable def box279 : List (Fin 29) := [2,8,11,16,19,24,25]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(29,box271),(29,box8),(203,box270),(29,box272),(29,box273),(174,box10),(87,box274),(87,box275),(58,box276),(29,box277),(58,box278),(29,box279)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box280 : List (Fin 29) := [2,3,5,9,18,24,27]
private noncomputable def pos50 := box280 :: pos48
private noncomputable def neg50 := box280 :: neg11
private noncomputable def mask50 := fullMask 1 box280 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box280 ||| a) eq48
private noncomputable def box281 : List (Fin 29) := [1,9,11,16,20,23,26]
private noncomputable def box282 : List (Fin 29) := [3,6,11,16,17,21,27]
private noncomputable def box283 : List (Fin 29) := [6,7,13,14,17,21,25]
private noncomputable def box284 : List (Fin 29) := [1,8,11,15,20,24,26]
private noncomputable def box285 : List (Fin 29) := [1,8,15,17,19,24,25]
private noncomputable def box286 : List (Fin 29) := [1,8,12,16,19,23,26]
private noncomputable def box287 : List (Fin 29) := [6,8,10,16,20,21,24]
private noncomputable def box288 : List (Fin 29) := [3,7,11,15,19,21,26]
private noncomputable def box289 : List (Fin 29) := [6,8,11,15,18,20,25]
private noncomputable def box290 : List (Fin 29) := [6,8,11,19,20,21,23]
private noncomputable def box291 : List (Fin 29) := [1,10,15,18,19,21,26]
private noncomputable def box292 : List (Fin 29) := [1,7,15,16,19,23,26]
private noncomputable def box293 : List (Fin 29) := [1,7,12,17,20,23,26]
private noncomputable def box294 : List (Fin 29) := [5,7,14,18,20,21,23]
private noncomputable def box295 : List (Fin 29) := [1,7,16,17,21,23,25]
private noncomputable def box296 : List (Fin 29) := [5,8,11,13,17,21,26]
private noncomputable def box297 : List (Fin 29) := [2,8,13,16,18,21,26]
private noncomputable def box298 : List (Fin 29) := [2,8,11,17,19,20,27]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(609,box281),(319,box282),(3799,box280),(1653,box283),(4263,box10),(116,box284),(87,box285),(957,box286),(261,box287),(145,box288),(1798,box289),(232,box290),(145,box291),(638,box292),(986,box293),(116,box294),(725,box295),(348,box296),(319,box297),(145,box298)] [] 4263
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box299 : List (Fin 29) := [1,3,7,13,18,24,27]
private noncomputable def pos52 := box299 :: pos50
private noncomputable def neg52 := box299 :: neg11
private noncomputable def mask52 := fullMask 1 box299 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box299 ||| a) eq50
private noncomputable def box300 : List (Fin 29) := [5,8,11,14,17,21,25]
private noncomputable def box301 : List (Fin 29) := [2,6,11,17,20,22,26]
private noncomputable def box302 : List (Fin 29) := [5,9,13,16,19,20,23]
private noncomputable def box303 : List (Fin 29) := [4,8,14,16,19,21,23]
private noncomputable def box304 : List (Fin 29) := [2,10,12,16,19,21,25]
private noncomputable def box305 : List (Fin 29) := [4,8,11,15,17,20,26]
private noncomputable def box306 : List (Fin 29) := [4,6,12,15,16,23,26]
private noncomputable def box307 : List (Fin 29) := [2,8,11,16,20,21,26]
private noncomputable def box308 : List (Fin 29) := [2,8,12,15,19,21,26]
private noncomputable def box309 : List (Fin 29) := [6,8,9,16,19,21,25]
private noncomputable def box310 : List (Fin 29) := [2,7,10,16,19,23,26]
private noncomputable def box311 : List (Fin 29) := [6,8,10,15,17,20,26]
private noncomputable def box312 : List (Fin 29) := [2,5,12,17,19,23,26]
private noncomputable def box313 : List (Fin 29) := [5,6,12,15,19,21,25]
private noncomputable def box314 : List (Fin 29) := [5,6,9,16,20,23,25]
private noncomputable def box315 : List (Fin 29) := [2,9,11,16,19,21,26]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(377,box8),(1624,box299),(638,box300),(1247,box10),(435,box301),(58,box302),(174,box303),(58,box304),(174,box305),(29,box306),(29,box307),(145,box308),(145,box309),(87,box310),(232,box311),(145,box312),(87,box313),(696,box314),(348,box315)] [] 1624
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box316 : List (Fin 29) := [1,5,9,11,14,19,28]
private noncomputable def pos54 := box316 :: pos52
private noncomputable def neg54 := box316 :: neg11
private noncomputable def mask54 : Nat := unionDigits% 29 1 1 mask16 [5,8,11,13,16,18,20] [2,6,9,15,18,20,24] [4,6,8,11,15,19,26] [2,5,8,11,15,23,26] [1,5,6,15,19,21,26] [2,3,5,9,18,24,27] [1,3,7,13,18,24,27] [1,5,9,11,14,19,28]
private theorem cached54 : fullMask 1 box316 ||| mask52 = mask54 := by decide +kernel
private theorem eq54 : fullUnion 1 pos54 = mask54 := (congrArg (fun a => fullMask 1 box316 ||| a) eq52).trans cached54
private noncomputable def box317 : List (Fin 29) := [5,8,10,14,19,22,24]
private noncomputable def box318 : List (Fin 29) := [4,5,8,15,21,24,26]
private noncomputable def box319 : List (Fin 29) := [2,8,10,15,20,22,26]
private noncomputable def box320 : List (Fin 29) := [4,8,12,13,18,20,26]
private noncomputable def box321 : List (Fin 29) := [4,7,10,13,20,22,25]
private noncomputable def box322 : List (Fin 29) := [3,6,10,17,18,22,26]
private noncomputable def box323 : List (Fin 29) := [5,6,13,16,17,20,26]
private noncomputable def box324 : List (Fin 29) := [2,6,13,16,18,22,26]
private noncomputable def box325 : List (Fin 29) := [2,6,13,15,18,23,26]
private noncomputable def box326 : List (Fin 29) := [5,6,12,15,18,20,26]
private noncomputable def box327 : List (Fin 29) := [4,6,10,16,18,20,27]
private noncomputable def box328 : List (Fin 29) := [1,6,11,16,20,25,26]
private noncomputable def box329 : List (Fin 29) := [3,8,10,15,16,23,26]
private noncomputable def box330 : List (Fin 29) := [4,8,12,16,18,22,23]
private noncomputable def box331 : List (Fin 29) := [1,7,12,16,19,23,26]
private noncomputable def box332 : List (Fin 29) := [4,8,10,12,17,23,26]
private noncomputable def box333 : List (Fin 29) := [3,6,12,16,17,24,25]
private noncomputable def box334 : List (Fin 29) := [2,6,12,16,20,23,25]
private noncomputable def box335 : List (Fin 29) := [4,9,12,14,16,21,25]
private noncomputable def box336 : List (Fin 29) := [2,8,13,15,18,22,25]
private noncomputable def box337 : List (Fin 29) := [4,8,11,15,17,21,25]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(29145,box316),(435,box317),(145,box318),(696,box10),(7279,box9),(21866,box56),(1218,box319),(4147,box320),(7714,box321),(1247,box322),(1160,box323),(5046,box324),(2958,box325),(2668,box326),(696,box327),(435,box328),(5365,box329),(4263,box330),(261,box331),(5191,box332),(116,box333),(11803,box334),(696,box335),(8816,box336),(261,box337)] [] 29841
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box338 : List (Fin 29) := [1,2,13,16,20,21,26]
private noncomputable def pos56 := box338 :: pos54
private noncomputable def neg56 := box338 :: neg11
private noncomputable def mask56 := fullMask 1 box338 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box338 ||| a) eq54
private noncomputable def box339 : List (Fin 29) := [3,6,11,13,19,24,25]
private noncomputable def box340 : List (Fin 29) := [3,6,8,14,18,23,27]
private noncomputable def box341 : List (Fin 29) := [3,6,8,15,17,24,27]
private noncomputable def box342 : List (Fin 29) := [5,8,11,16,18,19,25]
private noncomputable def box343 : List (Fin 29) := [5,7,9,15,17,23,25]
private noncomputable def box344 : List (Fin 29) := [5,7,9,11,19,24,26]
private noncomputable def box345 : List (Fin 29) := [5,7,11,17,19,20,24]
private noncomputable def box346 : List (Fin 29) := [3,8,11,15,18,22,24]
private noncomputable def box347 : List (Fin 29) := [2,6,9,16,18,23,27]
private noncomputable def box348 : List (Fin 29) := [2,6,9,13,20,23,27]
private noncomputable def box349 : List (Fin 29) := [4,8,12,15,18,20,24]
private noncomputable def box350 : List (Fin 29) := [5,7,9,12,20,23,25]
private noncomputable def box351 : List (Fin 29) := [3,6,9,13,18,23,27]
private noncomputable def box352 : List (Fin 29) := [6,8,11,15,17,19,25]
private noncomputable def box353 : List (Fin 29) := [3,6,9,16,19,24,25]
private noncomputable def box354 : List (Fin 29) := [5,8,10,15,18,20,25]
private noncomputable def box355 : List (Fin 29) := [3,7,9,13,18,24,26]
private noncomputable def box356 : List (Fin 29) := [4,7,9,11,17,24,27]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(145,box8),(377,box339),(1827,box338),(812,box56),(2494,box10),(986,box340),(87,box341),(754,box342),(754,box343),(725,box344),(145,box345),(145,box346),(348,box347),(319,box348),(87,box349),(58,box350),(29,box351),(377,box352),(116,box353),(203,box354),(87,box355),(58,box356)] [] 2639
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box357 : List (Fin 29) := [3,6,9,15,16,22,25]
private noncomputable def pos58 := box357 :: pos56
private noncomputable def neg58 := box357 :: neg11
private noncomputable def mask58 := fullMask 1 box357 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box357 ||| a) eq56
private noncomputable def box358 : List (Fin 29) := [5,8,11,14,16,20,25]
private noncomputable def box359 : List (Fin 29) := [1,8,11,15,18,24,26]
private noncomputable def box360 : List (Fin 29) := [2,6,11,15,18,23,26]
private noncomputable def box361 : List (Fin 29) := [2,8,11,13,18,22,26]
private noncomputable def box362 : List (Fin 29) := [2,6,10,13,18,23,27]
private noncomputable def box363 : List (Fin 29) := [5,7,12,13,18,20,25]
private noncomputable def box364 : List (Fin 29) := [5,7,10,13,18,21,25]
private noncomputable def box365 : List (Fin 29) := [5,8,10,12,18,20,26]
private noncomputable def box366 : List (Fin 29) := [5,8,10,16,18,20,24]
private noncomputable def box367 : List (Fin 29) := [4,8,13,14,17,19,25]
private noncomputable def box368 : List (Fin 29) := [2,9,13,16,18,19,26]
private noncomputable def box369 : List (Fin 29) := [1,7,13,16,19,23,25]
private noncomputable def box370 : List (Fin 29) := [1,8,13,16,19,20,27]
private noncomputable def box371 : List (Fin 29) := [2,6,11,13,19,24,26]
private noncomputable def box372 : List (Fin 29) := [2,5,11,15,19,23,26]
private noncomputable def box373 : List (Fin 29) := [5,8,11,13,17,21,24]
private noncomputable def box374 : List (Fin 29) := [6,8,11,12,18,20,25]
private noncomputable def box375 : List (Fin 29) := [5,8,9,13,19,20,26]
private noncomputable def box376 : List (Fin 29) := [5,6,11,17,18,20,25]
private noncomputable def box377 : List (Fin 29) := [4,6,12,16,18,20,25]
private noncomputable def box378 : List (Fin 29) := [2,9,11,16,18,20,26]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(2494,box8),(1972,box358),(6583,box56),(377,box359),(5829,box10),(2784,box360),(87,box361),(1276,box362),(261,box363),(580,box364),(2407,box357),(609,box365),(29,box366),(522,box367),(116,box368),(899,box369),(464,box370),(174,box371),(870,box372),(1160,box373),(319,box374),(2784,box375),(58,box376),(1305,box377),(522,box378)] [] 8323
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box379 : List (Fin 29) := [1,9,10,13,19,21,27]
private noncomputable def box380 : List (Fin 29) := [2,9,10,15,19,22,24]
private noncomputable def box381 : List (Fin 29) := [4,6,14,16,18,20,23]
private noncomputable def box382 : List (Fin 29) := [4,6,13,16,17,20,24]
private noncomputable def box383 : List (Fin 29) := [3,6,8,11,20,25,26]
private noncomputable def box384 : List (Fin 29) := [2,8,11,15,18,19,26]
private noncomputable def box385 : List (Fin 29) := [2,6,8,15,20,23,26]
private noncomputable def box386 : List (Fin 29) := [5,7,9,13,18,23,24]
private noncomputable def box387 : List (Fin 29) := [5,8,9,13,16,23,25]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(29,box379),(29,box380),(29,box381),(87,box382),(174,box56),(203,box10),(29,box383),(116,box384),(58,box385),(29,box386),(58,box387)] [] 203
private theorem checked60 : leaf60.checkCount tally 6 376740 mask58 pos58 neg11 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq58 checked60
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg11 := SignCertificate.splitExcludes box357 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg11 := SignCertificate.splitExcludes box338 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg11 := SignCertificate.splitExcludes box316 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg11 := SignCertificate.splitExcludes box299 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg11 := SignCertificate.splitExcludes box280 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg11 := SignCertificate.splitExcludes box270 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg11 := SignCertificate.splitExcludes box260 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg11 := SignCertificate.splitExcludes box249 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg11 := SignCertificate.splitExcludes box242 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos16 neg11 := SignCertificate.splitExcludes box232 (by decide) ok42 ok41
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg11 := SignCertificate.splitExcludes box76 (by decide) ok40 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg11 := SignCertificate.splitExcludes box61 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.splitExcludes box57 (by decide) ok14 ok13
private noncomputable def box388 : List (Fin 29) := [5,6,8,9,13,20,25]
private noncomputable def pos61 := box388 :: pos11
private noncomputable def neg61 := box388 :: neg0
private noncomputable def mask61 := fullMask 1 box388 ||| mask11
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box388 ||| a) eq11
private noncomputable def box389 : List (Fin 29) := [4,7,12,15,18,21,26]
private noncomputable def box390 : List (Fin 29) := [4,7,16,17,19,22,24]
private noncomputable def box391 : List (Fin 29) := [2,7,15,17,18,23,26]
private noncomputable def box392 : List (Fin 29) := [4,11,15,16,18,19,26]
private noncomputable def box393 : List (Fin 29) := [3,7,10,17,19,22,26]
private noncomputable def box394 : List (Fin 29) := [1,10,14,17,19,22,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(87,box8),(116,box10),(174,box9),(203,box388),(29,box389),(29,box390),(116,box391),(29,box392),(29,box393),(29,box394)] [] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask11 pos11 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos11 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq11 checked62
private noncomputable def box395 : List (Fin 29) := [1,6,8,10,14,18,27]
private noncomputable def pos63 := box395 :: pos61
private noncomputable def neg63 := box395 :: neg0
private noncomputable def mask63 : Nat := unionDigits% 29 1 1 seedMask [2,5,7,15,17,19,25] [1,6,11,13,16,17,24] [1,3,6,9,19,24,25] [1,2,6,8,16,18,28] [1,5,11,13,17,20,23] [0,3,7,17,21,24,27] [5,6,8,9,13,20,25] [1,6,8,10,14,18,27]
private theorem cached63 : fullMask 1 box395 ||| mask61 = mask63 := by decide +kernel
private theorem eq63 : fullUnion 1 pos63 = mask63 := (congrArg (fun a => fullMask 1 box395 ||| a) eq61).trans cached63
private noncomputable def box396 : List (Fin 29) := [2,7,12,17,20,22,26]
private noncomputable def box397 : List (Fin 29) := [3,7,12,18,19,22,25]
private noncomputable def box398 : List (Fin 29) := [2,5,13,19,21,23,26]
private noncomputable def box399 : List (Fin 29) := [3,5,11,17,19,24,26]
private noncomputable def box400 : List (Fin 29) := [3,5,9,19,21,25,26]
private noncomputable def box401 : List (Fin 29) := [2,7,13,17,20,24,25]
private noncomputable def box402 : List (Fin 29) := [4,8,13,17,20,21,24]
private noncomputable def box403 : List (Fin 29) := [4,9,13,16,19,21,24]
private noncomputable def box404 : List (Fin 29) := [4,7,9,13,20,24,26]
private noncomputable def box405 : List (Fin 29) := [3,5,12,15,21,23,26]
private noncomputable def box406 : List (Fin 29) := [4,7,13,16,21,22,24]
private noncomputable def box407 : List (Fin 29) := [3,8,13,16,20,21,25]
private noncomputable def box408 : List (Fin 29) := [5,7,13,16,17,22,25]
private noncomputable def box409 : List (Fin 29) := [5,9,11,16,20,21,24]
private noncomputable def box410 : List (Fin 29) := [4,7,11,15,20,22,25]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(87,box396),(29,box397),(841,box8),(1624,box395),(783,box10),(58,box398),(435,box399),(174,box400),(638,box401),(87,box402),(58,box403),(145,box404),(725,box405),(203,box406),(261,box407),(174,box408),(58,box409),(348,box410)] [] 1624
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box411 : List (Fin 29) := [1,6,8,15,17,21,25]
private noncomputable def pos65 := box411 :: pos63
private noncomputable def neg65 := box411 :: neg0
private noncomputable def mask65 := fullMask 1 box411 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box411 ||| a) eq63
private noncomputable def box412 : List (Fin 29) := [3,5,11,14,19,23,27]
private noncomputable def box413 : List (Fin 29) := [3,5,12,13,20,23,27]
private noncomputable def box414 : List (Fin 29) := [4,9,11,13,18,20,27]
private noncomputable def box415 : List (Fin 29) := [6,8,13,18,19,20,24]
private noncomputable def box416 : List (Fin 29) := [2,6,11,13,20,24,27]
private noncomputable def box417 : List (Fin 29) := [3,5,11,16,19,24,26]
private noncomputable def box418 : List (Fin 29) := [3,5,10,17,20,24,26]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(29,box8),(319,box411),(58,box412),(58,box413),(174,box10),(29,box414),(29,box415),(58,box416),(58,box417),(29,box418)] [] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box419 : List (Fin 29) := [5,7,11,12,13,18,20]
private noncomputable def pos67 := box419 :: pos65
private noncomputable def neg67 := box419 :: neg0
private noncomputable def mask67 := fullMask 1 box419 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box419 ||| a) eq65
private noncomputable def box420 : List (Fin 29) := [3,7,8,17,21,25,26]
private noncomputable def box421 : List (Fin 29) := [3,6,12,16,17,24,26]
private noncomputable def box422 : List (Fin 29) := [4,6,8,16,21,25,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(203,box8),(232,box419),(29,box420),(203,box9),(58,box421),(116,box422)] [] 203
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box423 : List (Fin 29) := [0,6,12,13,19,21,27]
private noncomputable def pos69 := box423 :: pos67
private noncomputable def neg69 := box423 :: neg0
private noncomputable def mask69 := fullMask 1 box423 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box423 ||| a) eq67
private noncomputable def box424 : List (Fin 29) := [3,5,7,11,16,23,25]
private noncomputable def pos70 := box424 :: pos67
private noncomputable def neg70 := box424 :: neg69
private noncomputable def mask70 := fullMask 1 box424 ||| mask67
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box424 ||| a) eq67
private noncomputable def box425 : List (Fin 29) := [7,9,10,16,17,20,26]
private noncomputable def box426 : List (Fin 29) := [2,8,12,17,18,22,26]
private noncomputable def box427 : List (Fin 29) := [5,9,14,17,18,20,24]
private noncomputable def box428 : List (Fin 29) := [4,8,14,15,17,20,26]
private noncomputable def box429 : List (Fin 29) := [4,8,10,15,18,21,26]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(145,box8),(58,box10),(203,box424),(29,box9),(174,box423),(29,box425),(58,box426),(29,box427),(29,box428),(87,box429)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask67 pos67 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos67 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq67 checked71
private noncomputable def box430 : List (Fin 29) := [1,3,5,8,17,26,27]
private noncomputable def pos72 := box430 :: pos70
private noncomputable def neg72 := box430 :: neg69
private noncomputable def mask72 := fullMask 1 box430 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box430 ||| a) eq70
private noncomputable def box431 : List (Fin 29) := [5,6,11,15,19,23,25]
private noncomputable def box432 : List (Fin 29) := [4,10,12,14,18,23,24]
private noncomputable def box433 : List (Fin 29) := [6,7,12,16,20,21,24]
private noncomputable def box434 : List (Fin 29) := [2,9,11,16,20,23,25]
private noncomputable def box435 : List (Fin 29) := [2,11,14,15,18,23,25]
private noncomputable def box436 : List (Fin 29) := [7,10,13,16,18,20,23]
private noncomputable def box437 : List (Fin 29) := [2,11,15,18,19,22,24]
private noncomputable def box438 : List (Fin 29) := [2,11,14,17,19,21,25]
private noncomputable def box439 : List (Fin 29) := [2,7,13,18,21,22,25]
private noncomputable def box440 : List (Fin 29) := [2,7,14,18,20,22,25]
private noncomputable def box441 : List (Fin 29) := [7,11,13,16,18,19,24]
private noncomputable def box442 : List (Fin 29) := [5,7,13,16,19,21,24]
private noncomputable def box443 : List (Fin 29) := [4,7,13,15,19,21,25]
private noncomputable def box444 : List (Fin 29) := [4,7,13,16,18,21,25]
private noncomputable def box445 : List (Fin 29) := [7,11,12,15,17,20,24]
private noncomputable def box446 : List (Fin 29) := [6,9,11,15,18,21,24]
private noncomputable def box447 : List (Fin 29) := [5,9,13,15,19,20,24]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(406,box431),(1131,box8),(377,box432),(3335,box10),(4466,box430),(464,box433),(1740,box434),(174,box435),(638,box436),(29,box437),(290,box438),(812,box439),(290,box440),(116,box441),(1102,box442),(348,box443),(406,box444),(290,box445),(1044,box446),(1044,box447)] [] 4466
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box448 : List (Fin 29) := [3,5,8,15,18,20,23]
private noncomputable def pos74 := box448 :: pos72
private noncomputable def neg74 := box448 :: neg69
private noncomputable def mask74 := fullMask 1 box448 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box448 ||| a) eq72
private noncomputable def box449 : List (Fin 29) := [2,9,11,13,16,25,27]
private noncomputable def box450 : List (Fin 29) := [2,9,11,15,17,24,26]
private noncomputable def box451 : List (Fin 29) := [2,6,11,14,17,25,27]
private noncomputable def box452 : List (Fin 29) := [2,7,9,16,20,25,26]
private noncomputable def box453 : List (Fin 29) := [1,7,11,17,22,25,26]
private noncomputable def box454 : List (Fin 29) := [5,7,11,13,16,24,26]
private noncomputable def box455 : List (Fin 29) := [1,7,10,17,19,25,27]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(58,box8),(232,box448),(29,box9),(87,box423),(145,box10),(29,box449),(29,box450),(29,box451),(58,box452),(58,box453),(58,box454),(29,box455)] [] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box456 : List (Fin 29) := [4,6,8,11,17,18,26]
private noncomputable def pos76 := box456 :: pos74
private noncomputable def neg76 := box456 :: neg69
private noncomputable def mask76 := fullMask 1 box456 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box456 ||| a) eq74
private noncomputable def box457 : List (Fin 29) := [2,7,13,15,21,23,25]
private noncomputable def box458 : List (Fin 29) := [4,5,13,16,20,23,25]
private noncomputable def box459 : List (Fin 29) := [2,8,13,16,19,22,25]
private noncomputable def box460 : List (Fin 29) := [3,7,12,16,19,22,25]
private noncomputable def box461 : List (Fin 29) := [4,7,12,15,20,22,24]
private noncomputable def box462 : List (Fin 29) := [6,9,13,15,16,20,25]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(145,box8),(203,box456),(58,box10),(145,box9),(58,box423),(29,box457),(58,box458),(29,box459),(58,box460),(29,box461),(29,box462)] [] 203
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box463 : List (Fin 29) := [1,7,11,16,17,19,21]
private noncomputable def pos78 := box463 :: pos76
private noncomputable def neg78 := box463 :: neg69
private noncomputable def mask78 := fullMask 1 box463 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box463 ||| a) eq76
private noncomputable def box464 : List (Fin 29) := [2,5,13,15,19,24,26]
private noncomputable def box465 : List (Fin 29) := [3,5,8,18,21,23,27]
private noncomputable def box466 : List (Fin 29) := [3,6,8,15,18,25,27]
private noncomputable def box467 : List (Fin 29) := [3,5,9,16,20,25,26]
private noncomputable def box468 : List (Fin 29) := [2,6,9,16,22,24,26]
private noncomputable def box469 : List (Fin 29) := [4,5,9,13,18,25,27]
private noncomputable def box470 : List (Fin 29) := [2,5,8,12,19,25,28]
private noncomputable def box471 : List (Fin 29) := [3,6,8,13,20,25,27]
private noncomputable def box472 : List (Fin 29) := [2,8,9,15,22,23,26]
private noncomputable def box473 : List (Fin 29) := [3,6,9,15,20,24,26]
private noncomputable def box474 : List (Fin 29) := [3,8,9,15,22,24,25]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(319,box464),(29,box8),(754,box10),(841,box463),(87,box465),(174,box466),(29,box467),(261,box468),(203,box469),(58,box9),(29,box470),(290,box471),(116,box472),(87,box473),(87,box474)] [] 812
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box475 : List (Fin 29) := [1,5,7,9,15,20,28]
private noncomputable def pos80 := box475 :: pos78
private noncomputable def neg80 := box475 :: neg69
private noncomputable def mask80 : Nat := unionDigits% 29 1 1 mask63 [1,6,8,15,17,21,25] [5,7,11,12,13,18,20] [3,5,7,11,16,23,25] [1,3,5,8,17,26,27] [3,5,8,15,18,20,23] [4,6,8,11,17,18,26] [1,7,11,16,17,19,21] [1,5,7,9,15,20,28]
private theorem cached80 : fullMask 1 box475 ||| mask78 = mask80 := by decide +kernel
private theorem eq80 : fullUnion 1 pos80 = mask80 := (congrArg (fun a => fullMask 1 box475 ||| a) eq78).trans cached80
private noncomputable def box476 : List (Fin 29) := [4,8,14,16,17,19,26]
private noncomputable def box477 : List (Fin 29) := [2,10,13,16,17,23,25]
private noncomputable def box478 : List (Fin 29) := [4,8,10,16,17,23,25]
private noncomputable def box479 : List (Fin 29) := [2,8,12,15,17,23,26]
private noncomputable def box480 : List (Fin 29) := [2,8,14,15,18,23,25]
private noncomputable def box481 : List (Fin 29) := [3,6,11,16,18,22,26]
private noncomputable def box482 : List (Fin 29) := [3,8,12,16,18,23,24]
private noncomputable def box483 : List (Fin 29) := [3,6,12,17,19,22,25]
private noncomputable def box484 : List (Fin 29) := [4,8,11,13,18,23,25]
private noncomputable def box485 : List (Fin 29) := [4,8,13,14,18,22,24]
private noncomputable def box486 : List (Fin 29) := [2,9,11,15,19,23,25]
private noncomputable def box487 : List (Fin 29) := [2,6,12,16,19,22,26]
private noncomputable def box488 : List (Fin 29) := [2,9,12,17,18,22,25]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(1218,box475),(1044,box9),(174,box423),(174,box476),(232,box477),(87,box478),(29,box479),(29,box480),(203,box481),(87,box482),(29,box483),(725,box484),(87,box485),(29,box486),(812,box487),(87,box488)] [] 1218
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box489 : List (Fin 29) := [2,6,9,11,19,20,23]
private noncomputable def pos82 := box489 :: pos80
private noncomputable def neg82 := box489 :: neg69
private noncomputable def mask82 := fullMask 1 box489 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box489 ||| a) eq80
private noncomputable def box490 : List (Fin 29) := [1,5,12,16,18,26,27]
private noncomputable def box491 : List (Fin 29) := [1,5,12,17,21,25,26]
private noncomputable def box492 : List (Fin 29) := [1,7,8,16,21,23,28]
private noncomputable def box493 : List (Fin 29) := [3,5,8,16,18,26,27]
private noncomputable def box494 : List (Fin 29) := [4,5,8,15,18,25,27]
private noncomputable def box495 : List (Fin 29) := [5,8,13,14,17,21,24]
private noncomputable def box496 : List (Fin 29) := [1,8,13,17,18,23,26]
private noncomputable def box497 : List (Fin 29) := [3,7,14,16,17,22,25]
private noncomputable def box498 : List (Fin 29) := [3,6,8,15,18,24,27]
private noncomputable def box499 : List (Fin 29) := [5,7,12,14,16,21,26]
private noncomputable def box500 : List (Fin 29) := [1,7,13,17,18,25,26]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(29,box490),(58,box491),(29,box492),(203,box489),(174,box10),(29,box493),(29,box494),(29,box495),(29,box496),(58,box497),(58,box498),(58,box9),(29,box499),(29,box500)] [] 203
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box501 : List (Fin 29) := [1,7,9,13,17,20,26]
private noncomputable def pos84 := box501 :: pos82
private noncomputable def neg84 := box501 :: neg69
private noncomputable def mask84 := fullMask 1 box501 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box501 ||| a) eq82
private noncomputable def box502 : List (Fin 29) := [2,5,8,16,21,24,27]
private noncomputable def box503 : List (Fin 29) := [4,6,11,15,19,22,25]
private noncomputable def box504 : List (Fin 29) := [2,6,11,14,17,23,27]
private noncomputable def box505 : List (Fin 29) := [2,8,12,18,19,23,24]
private noncomputable def box506 : List (Fin 29) := [4,6,15,16,18,23,24]
private noncomputable def box507 : List (Fin 29) := [5,6,11,16,18,22,25]
private noncomputable def box508 : List (Fin 29) := [3,6,14,17,19,21,25]
private noncomputable def box509 : List (Fin 29) := [3,5,8,15,19,24,27]
private noncomputable def box510 : List (Fin 29) := [3,6,12,16,19,22,25]
private noncomputable def box511 : List (Fin 29) := [3,8,12,15,18,21,25]
private noncomputable def box512 : List (Fin 29) := [3,8,11,15,19,21,25]
private noncomputable def box513 : List (Fin 29) := [3,6,10,17,20,23,25]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(232,box502),(174,box8),(609,box501),(116,box503),(435,box10),(87,box504),(29,box505),(58,box506),(174,box507),(29,box508),(203,box509),(87,box9),(29,box510),(116,box511),(29,box512),(116,box513)] [] 609
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box514 : List (Fin 29) := [2,5,8,11,17,24,26]
private noncomputable def pos86 := box514 :: pos84
private noncomputable def neg86 := box514 :: neg69
private noncomputable def mask86 := fullMask 1 box514 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box514 ||| a) eq84
private noncomputable def box515 : List (Fin 29) := [4,9,15,16,18,20,23]
private noncomputable def box516 : List (Fin 29) := [3,7,13,16,18,21,25]
private noncomputable def box517 : List (Fin 29) := [1,7,10,15,20,23,27]
private noncomputable def box518 : List (Fin 29) := [1,7,16,17,20,23,25]
private noncomputable def box519 : List (Fin 29) := [1,6,9,15,20,25,27]
private noncomputable def box520 : List (Fin 29) := [3,6,9,14,19,22,27]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(203,box514),(58,box8),(58,box515),(87,box423),(145,box10),(29,box205),(87,box516),(29,box517),(58,box518),(29,box519),(58,box520)] [] 203
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box521 : List (Fin 29) := [5,7,8,11,16,20,26]
private noncomputable def pos88 := box521 :: pos86
private noncomputable def neg88 := box521 :: neg69
private noncomputable def mask88 := fullMask 1 box521 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box521 ||| a) eq86
private noncomputable def box522 : List (Fin 29) := [4,6,11,17,18,23,24]
private noncomputable def box523 : List (Fin 29) := [2,5,13,18,20,22,25]
private noncomputable def box524 : List (Fin 29) := [4,7,9,16,18,23,25]
private noncomputable def box525 : List (Fin 29) := [1,4,13,18,21,24,26]
private noncomputable def box526 : List (Fin 29) := [3,6,13,16,17,23,25]
private noncomputable def box527 : List (Fin 29) := [2,8,13,16,17,22,25]
private noncomputable def box528 : List (Fin 29) := [3,6,12,15,18,22,25]
private noncomputable def box529 : List (Fin 29) := [2,6,9,13,18,25,27]
private noncomputable def box530 : List (Fin 29) := [4,9,14,15,17,19,24]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(116,box8),(174,box521),(87,box10),(58,box423),(116,box9),(29,box522),(29,box523),(29,box524),(29,box525),(29,box526),(29,box527),(58,box528),(29,box529),(29,box530)] [] 203
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box531 : List (Fin 29) := [3,6,8,13,15,21,27]
private noncomputable def pos90 := box531 :: pos88
private noncomputable def neg90 := box531 :: neg69
private noncomputable def mask90 := fullMask 1 box531 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box531 ||| a) eq88
private noncomputable def box532 : List (Fin 29) := [5,9,10,15,18,20,24]
private noncomputable def box533 : List (Fin 29) := [1,7,10,18,19,24,26]
private noncomputable def box534 : List (Fin 29) := [1,5,13,15,20,24,26]
private noncomputable def box535 : List (Fin 29) := [1,5,11,17,20,24,26]
private noncomputable def box536 : List (Fin 29) := [1,7,12,18,19,23,25]
private noncomputable def box537 : List (Fin 29) := [2,8,10,14,19,23,25]
private noncomputable def box538 : List (Fin 29) := [2,7,9,18,20,23,25]
private noncomputable def box539 : List (Fin 29) := [5,7,11,15,17,20,25]
private noncomputable def box540 : List (Fin 29) := [2,5,9,17,19,25,26]
private noncomputable def box541 : List (Fin 29) := [2,5,13,17,19,22,25]
private noncomputable def box542 : List (Fin 29) := [4,9,12,15,17,19,24]
private noncomputable def box543 : List (Fin 29) := [2,7,9,16,20,22,26]
private noncomputable def box544 : List (Fin 29) := [2,5,10,17,19,23,26]
private noncomputable def box545 : List (Fin 29) := [2,5,14,17,18,23,25]
private noncomputable def box546 : List (Fin 29) := [2,7,11,16,18,23,25]
private noncomputable def box547 : List (Fin 29) := [5,7,9,16,19,22,24]
private noncomputable def box548 : List (Fin 29) := [4,7,9,16,18,22,25]
private noncomputable def box549 : List (Fin 29) := [4,9,11,16,18,19,24]
private noncomputable def box550 : List (Fin 29) := [5,9,11,14,16,19,25]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(609,box8),(2233,box531),(29,box532),(1624,box10),(377,box533),(29,box534),(1421,box535),(406,box536),(145,box537),(348,box538),(145,box539),(87,box540),(58,box541),(203,box542),(261,box543),(58,box544),(261,box545),(406,box546),(29,box547),(261,box548),(145,box549),(116,box550)] [] 2233
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box551 : List (Fin 29) := [4,7,10,14,16,19,27]
private noncomputable def box552 : List (Fin 29) := [3,8,13,14,16,19,25]
private noncomputable def box553 : List (Fin 29) := [2,4,8,13,20,25,27]
private noncomputable def box554 : List (Fin 29) := [2,5,11,13,19,23,26]
private noncomputable def box555 : List (Fin 29) := [1,8,11,15,17,23,26]
private noncomputable def box556 : List (Fin 29) := [1,5,11,17,20,22,26]
private noncomputable def box557 : List (Fin 29) := [5,8,11,13,17,19,24]
private noncomputable def box558 : List (Fin 29) := [2,7,11,13,18,24,25]
private noncomputable def box559 : List (Fin 29) := [3,8,10,13,17,21,26]
private noncomputable def box560 : List (Fin 29) := [3,7,9,16,17,22,26]
private noncomputable def box561 : List (Fin 29) := [3,7,10,13,16,23,26]
private noncomputable def box562 : List (Fin 29) := [2,6,8,16,18,23,27]
private noncomputable def box563 : List (Fin 29) := [2,6,11,16,19,21,25]
private noncomputable def box564 : List (Fin 29) := [3,6,12,15,18,21,24]
private noncomputable def box565 : List (Fin 29) := [1,6,8,15,20,24,27]
private noncomputable def box566 : List (Fin 29) := [1,6,9,15,18,24,27]
private noncomputable def box567 : List (Fin 29) := [4,8,9,15,19,20,25]
private noncomputable def box568 : List (Fin 29) := [5,7,9,14,18,21,25]
private noncomputable def box569 : List (Fin 29) := [3,7,13,17,18,19,24]
private noncomputable def box570 : List (Fin 29) := [3,5,7,13,19,25,27]
private noncomputable def box571 : List (Fin 29) := [3,5,11,15,18,20,27]
private noncomputable def box572 : List (Fin 29) := [5,7,11,13,17,20,25]
private noncomputable def box573 : List (Fin 29) := [3,5,7,17,20,22,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(261,box551),(261,box552),(5075,box8),(4292,box553),(1711,box554),(3132,box555),(4495,box556),(1247,box557),(29,box558),(10353,box10),(1827,box559),(1276,box560),(2987,box561),(348,box562),(3973,box563),(5075,box564),(3799,box565),(4002,box566),(522,box567),(4553,box568),(1276,box569),(1102,box570),(145,box571),(696,box572),(1479,box573)] [] 15428
private theorem checked92 : leaf92.checkCount tally 6 376740 mask90 pos90 neg69 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq90 checked92
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg69 := SignCertificate.splitExcludes box531 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg69 := SignCertificate.splitExcludes box521 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg69 := SignCertificate.splitExcludes box514 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg69 := SignCertificate.splitExcludes box501 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg69 := SignCertificate.splitExcludes box489 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg69 := SignCertificate.splitExcludes box475 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg69 := SignCertificate.splitExcludes box463 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg69 := SignCertificate.splitExcludes box456 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg69 := SignCertificate.splitExcludes box448 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg69 := SignCertificate.splitExcludes box430 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.splitExcludes box424 (by decide) ok72 ok71
private noncomputable def box574 : List (Fin 29) := [1,3,6,10,17,25,27]
private noncomputable def pos93 := box574 :: pos69
private noncomputable def neg93 := box574 :: neg0
private noncomputable def mask93 := fullMask 1 box574 ||| mask69
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box574 ||| a) eq69
private noncomputable def box575 : List (Fin 29) := [6,8,13,16,19,21,23]
private noncomputable def box576 : List (Fin 29) := [5,7,12,17,19,21,24]
private noncomputable def box577 : List (Fin 29) := [2,7,12,15,20,22,26]
private noncomputable def box578 : List (Fin 29) := [5,8,11,15,20,21,24]
private noncomputable def box579 : List (Fin 29) := [2,9,12,14,19,22,26]
private noncomputable def box580 : List (Fin 29) := [4,9,14,16,17,19,26]
private noncomputable def box581 : List (Fin 29) := [5,8,13,16,19,20,24]
private noncomputable def box582 : List (Fin 29) := [4,7,9,14,18,23,26]
private noncomputable def box583 : List (Fin 29) := [5,8,9,16,18,21,26]
private noncomputable def box584 : List (Fin 29) := [4,7,12,17,18,23,24]
private noncomputable def box585 : List (Fin 29) := [2,8,12,17,20,21,26]
private noncomputable def box586 : List (Fin 29) := [4,8,12,16,19,21,24]
private noncomputable def box587 : List (Fin 29) := [2,7,12,16,18,23,26]
private noncomputable def box588 : List (Fin 29) := [5,9,12,16,17,21,24]
private noncomputable def box589 : List (Fin 29) := [5,9,14,15,19,21,23]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(1827,box574),(261,box575),(667,box8),(1160,box10),(145,box576),(609,box577),(580,box578),(58,box579),(87,box141),(29,box580),(493,box581),(464,box582),(174,box583),(87,box584),(145,box585),(87,box586),(261,box587),(348,box588),(87,box589)] [] 1827
private theorem checked94 : leaf94.checkCount tally 6 376740 mask69 pos69 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos69 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq69 checked94
private noncomputable def box590 : List (Fin 29) := [1,5,8,9,13,24,27]
private noncomputable def pos95 := box590 :: pos93
private noncomputable def neg95 := box590 :: neg0
private noncomputable def mask95 := fullMask 1 box590 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box590 ||| a) eq93
private noncomputable def box591 : List (Fin 29) := [3,7,12,17,19,21,25]
private noncomputable def box592 : List (Fin 29) := [3,6,12,16,19,21,26]
private noncomputable def box593 : List (Fin 29) := [5,6,12,16,17,23,25]
private noncomputable def box594 : List (Fin 29) := [3,6,10,15,18,23,26]
private noncomputable def box595 : List (Fin 29) := [3,10,11,16,18,21,25]
private noncomputable def box596 : List (Fin 29) := [4,6,11,16,19,22,25]
private noncomputable def box597 : List (Fin 29) := [3,7,15,16,18,20,26]
private noncomputable def box598 : List (Fin 29) := [5,7,13,16,18,20,25]
private noncomputable def box599 : List (Fin 29) := [2,7,14,17,19,21,26]
private noncomputable def box600 : List (Fin 29) := [3,7,12,16,18,22,25]
private noncomputable def box601 : List (Fin 29) := [4,11,14,16,18,21,23]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(377,box8),(609,box590),(58,box591),(145,box592),(29,box593),(116,box594),(87,box595),(232,box596),(232,box10),(116,box597),(58,box598),(232,box599),(145,box600),(87,box601)] [] 609
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box602 : List (Fin 29) := [1,3,5,18,19,24,25]
private noncomputable def pos97 := box602 :: pos95
private noncomputable def neg97 := box602 :: neg0
private noncomputable def mask97 := fullMask 1 box602 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box602 ||| a) eq95
private noncomputable def box603 : List (Fin 29) := [4,7,10,13,17,23,26]
private noncomputable def box604 : List (Fin 29) := [4,7,9,13,17,22,27]
private noncomputable def box605 : List (Fin 29) := [6,8,11,13,16,21,26]
private noncomputable def box606 : List (Fin 29) := [6,7,12,14,17,20,26]
private noncomputable def box607 : List (Fin 29) := [5,7,10,14,16,21,27]
private noncomputable def box608 : List (Fin 29) := [2,8,11,15,17,22,27]
private noncomputable def box609 : List (Fin 29) := [2,9,12,15,17,21,27]
private noncomputable def box610 : List (Fin 29) := [8,9,12,16,18,20,23]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(29,box167),(87,box8),(203,box602),(29,box603),(58,box604),(116,box10),(116,box605),(29,box606),(58,box607),(58,box608),(29,box609),(29,box610)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box611 : List (Fin 29) := [5,6,8,12,16,18,26]
private noncomputable def pos99 := box611 :: pos97
private noncomputable def neg99 := box611 :: neg0
private noncomputable def mask99 := fullMask 1 box611 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box611 ||| a) eq97
private noncomputable def box612 : List (Fin 29) := [4,7,11,13,20,22,25]
private noncomputable def box613 : List (Fin 29) := [7,11,13,15,17,20,23]
private noncomputable def box614 : List (Fin 29) := [4,7,13,17,18,20,25]
private noncomputable def box615 : List (Fin 29) := [2,7,14,16,20,22,25]
private noncomputable def box616 : List (Fin 29) := [4,8,11,14,17,22,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(174,box8),(203,box611),(203,box9),(116,box612),(29,box10),(29,box613),(29,box614),(29,box615),(29,box616)] [] 203
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box617 : List (Fin 29) := [1,5,8,16,19,23,25]
private noncomputable def pos101 := box617 :: pos99
private noncomputable def neg101 := box617 :: neg0
private noncomputable def mask101 : Nat := unionDigits% 29 1 1 mask63 [1,6,8,15,17,21,25] [5,7,11,12,13,18,20] [0,6,12,13,19,21,27] [1,3,6,10,17,25,27] [1,5,8,9,13,24,27] [1,3,5,18,19,24,25] [5,6,8,12,16,18,26] [1,5,8,16,19,23,25]
private theorem cached101 : fullMask 1 box617 ||| mask99 = mask101 := by decide +kernel
private theorem eq101 : fullUnion 1 pos101 = mask101 := (congrArg (fun a => fullMask 1 box617 ||| a) eq99).trans cached101
private noncomputable def box618 : List (Fin 29) := [3,7,12,15,17,21,26]
private noncomputable def box619 : List (Fin 29) := [2,7,13,17,18,20,27]
private noncomputable def box620 : List (Fin 29) := [2,6,11,14,17,24,27]
private noncomputable def box621 : List (Fin 29) := [2,7,9,15,18,23,27]
private noncomputable def box622 : List (Fin 29) := [3,6,11,15,18,22,26]
private noncomputable def box623 : List (Fin 29) := [3,7,11,13,18,21,27]
private noncomputable def box624 : List (Fin 29) := [2,9,11,15,19,21,26]
private noncomputable def box625 : List (Fin 29) := [2,6,9,15,21,24,26]
private noncomputable def box626 : List (Fin 29) := [3,6,13,15,18,20,27]
private noncomputable def box627 : List (Fin 29) := [6,9,11,15,17,20,24]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(87,box618),(609,box617),(406,box10),(29,box619),(29,box620),(58,box621),(29,box622),(232,box623),(58,box624),(29,box625),(58,box626),(58,box627)] [] 406
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box628 : List (Fin 29) := [1,2,7,9,19,23,28]
private noncomputable def pos103 := box628 :: pos101
private noncomputable def neg103 := box628 :: neg0
private noncomputable def mask103 := fullMask 1 box628 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box628 ||| a) eq101
private noncomputable def box629 : List (Fin 29) := [1,8,13,16,18,24,26]
private noncomputable def box630 : List (Fin 29) := [2,7,12,16,17,22,26]
private noncomputable def box631 : List (Fin 29) := [4,6,12,15,17,21,26]
private noncomputable def box632 : List (Fin 29) := [5,8,11,13,18,20,25]
private noncomputable def box633 : List (Fin 29) := [5,8,12,14,16,20,25]
private noncomputable def box634 : List (Fin 29) := [5,9,13,15,17,20,23]
private noncomputable def box635 : List (Fin 29) := [4,6,12,16,18,19,27]
private noncomputable def box636 : List (Fin 29) := [4,6,10,15,17,22,26]
private noncomputable def box637 : List (Fin 29) := [3,6,13,15,18,22,25]
private noncomputable def box638 : List (Fin 29) := [3,6,12,14,17,22,26]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(174,box628),(29,box629),(29,box10),(174,box9),(29,box630),(29,box631),(116,box632),(58,box633),(29,box634),(29,box635),(87,box636),(29,box637),(29,box638)] [] 203
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box639 : List (Fin 29) := [4,5,7,11,17,22,26]
private noncomputable def pos105 := box639 :: pos103
private noncomputable def neg105 := box639 :: neg0
private noncomputable def mask105 := fullMask 1 box639 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box639 ||| a) eq103
private noncomputable def box640 : List (Fin 29) := [3,8,12,14,18,20,25]
private noncomputable def box641 : List (Fin 29) := [3,8,13,16,18,21,23]
private noncomputable def box642 : List (Fin 29) := [2,8,12,13,17,21,27]
private noncomputable def box643 : List (Fin 29) := [6,8,13,14,16,19,25]
private noncomputable def box644 : List (Fin 29) := [5,9,12,13,16,20,25]
private noncomputable def box645 : List (Fin 29) := [1,7,11,16,18,24,27]
private noncomputable def box646 : List (Fin 29) := [1,6,12,17,20,24,26]
private noncomputable def box647 : List (Fin 29) := [5,6,12,16,18,20,25]
private noncomputable def box648 : List (Fin 29) := [4,8,12,13,18,20,25]
private noncomputable def box649 : List (Fin 29) := [6,8,10,13,18,20,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(174,box8),(174,box639),(145,box9),(29,box10),(29,box640),(29,box641),(29,box642),(58,box643),(29,box644),(29,box645),(29,box646),(29,box647),(29,box648),(29,box649)] [] 203
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box650 : List (Fin 29) := [1,3,11,16,17,21,27]
private noncomputable def pos107 := box650 :: pos105
private noncomputable def neg107 := box650 :: neg0
private noncomputable def mask107 := fullMask 1 box650 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box650 ||| a) eq105
private noncomputable def box651 : List (Fin 29) := [1,5,10,17,20,24,27]
private noncomputable def box652 : List (Fin 29) := [4,7,12,14,18,20,24]
private noncomputable def box653 : List (Fin 29) := [4,7,9,16,18,20,26]
private noncomputable def box654 : List (Fin 29) := [6,7,10,13,19,20,25]
private noncomputable def box655 : List (Fin 29) := [5,6,8,13,19,25,26]
private noncomputable def box656 : List (Fin 29) := [4,6,8,13,20,25,26]
private noncomputable def box657 : List (Fin 29) := [5,8,9,14,18,22,24]
private noncomputable def box658 : List (Fin 29) := [5,7,9,13,21,23,24]
private noncomputable def box659 : List (Fin 29) := [2,8,12,13,18,23,25]
private noncomputable def box660 : List (Fin 29) := [5,7,12,15,18,20,23]
private noncomputable def box661 : List (Fin 29) := [2,7,8,18,21,23,26]
private noncomputable def box662 : List (Fin 29) := [5,6,8,15,18,24,26]
private noncomputable def box663 : List (Fin 29) := [2,6,10,17,20,23,25]
private noncomputable def box664 : List (Fin 29) := [2,7,9,14,19,24,26]
private noncomputable def box665 : List (Fin 29) := [3,7,9,13,19,22,26]
private noncomputable def box666 : List (Fin 29) := [2,7,11,14,20,22,25]
private noncomputable def box667 : List (Fin 29) := [2,8,9,15,20,24,25]
private noncomputable def box668 : List (Fin 29) := [2,5,9,15,20,25,26]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(29,box651),(435,box8),(203,box652),(29,box653),(232,box654),(783,box10),(1189,box650),(290,box655),(203,box656),(116,box657),(232,box658),(145,box659),(174,box660),(58,box661),(319,box662),(174,box663),(232,box664),(29,box665),(29,box666),(87,box667),(58,box668)] [] 1218
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box669 : List (Fin 29) := [1,5,7,16,19,26,27]
private noncomputable def pos109 := box669 :: pos107
private noncomputable def neg109 := box669 :: neg0
private noncomputable def mask109 := fullMask 1 box669 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box669 ||| a) eq107
private noncomputable def box670 : List (Fin 29) := [3,8,11,13,16,22,25]
private noncomputable def box671 : List (Fin 29) := [1,8,14,17,18,22,25]
private noncomputable def box672 : List (Fin 29) := [3,6,12,16,18,21,24]
private noncomputable def box673 : List (Fin 29) := [3,7,13,17,18,20,23]
private noncomputable def box674 : List (Fin 29) := [3,7,12,16,18,21,23]
private noncomputable def box675 : List (Fin 29) := [2,5,11,14,17,23,27]
private noncomputable def box676 : List (Fin 29) := [3,7,8,16,18,23,26]
private noncomputable def box677 : List (Fin 29) := [2,6,11,15,18,24,25]
private noncomputable def box678 : List (Fin 29) := [2,6,9,15,18,22,27]
private noncomputable def box679 : List (Fin 29) := [3,8,11,14,18,20,24]
private noncomputable def box680 : List (Fin 29) := [3,8,11,15,17,20,24]
private noncomputable def box681 : List (Fin 29) := [1,8,11,16,21,23,25]
private noncomputable def box682 : List (Fin 29) := [2,6,10,15,20,23,25]
private noncomputable def box683 : List (Fin 29) := [5,6,11,14,17,21,25]
private noncomputable def box684 : List (Fin 29) := [2,6,10,17,20,22,25]
private noncomputable def box685 : List (Fin 29) := [5,6,11,13,17,22,25]
private noncomputable def box686 : List (Fin 29) := [4,8,9,13,18,21,25]
private noncomputable def box687 : List (Fin 29) := [2,6,12,13,18,23,26]
private noncomputable def box688 : List (Fin 29) := [2,6,9,12,18,24,27]
private noncomputable def box689 : List (Fin 29) := [2,6,9,13,20,24,26]
private noncomputable def box690 : List (Fin 29) := [6,7,11,14,17,21,23]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(3509,box8),(87,box670),(87,box671),(5220,box10),(1856,box9),(522,box672),(493,box673),(1305,box674),(116,box675),(29,box676),(6206,box669),(406,box677),(203,box678),(493,box679),(3944,box680),(580,box681),(667,box682),(261,box683),(986,box684),(2146,box685),(3509,box686),(1334,box687),(348,box688),(1160,box689),(696,box690)] [] 8729
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box691 : List (Fin 29) := [1,8,9,10,16,24,28]
private noncomputable def box692 : List (Fin 29) := [1,7,15,16,19,20,25]
private noncomputable def box693 : List (Fin 29) := [1,7,14,15,18,23,24]
private noncomputable def box694 : List (Fin 29) := [1,7,13,16,17,22,25]
private noncomputable def box695 : List (Fin 29) := [1,8,9,17,18,23,26]
private noncomputable def box696 : List (Fin 29) := [2,7,9,13,15,18,28]
private noncomputable def box697 : List (Fin 29) := [1,3,6,13,21,27,28]
private noncomputable def box698 : List (Fin 29) := [2,4,6,20,22,23,27]
private noncomputable def box699 : List (Fin 29) := [7,8,11,12,14,19,24]
private noncomputable def box700 : List (Fin 29) := [6,8,9,13,14,19,26]
private noncomputable def box701 : List (Fin 29) := [3,4,12,13,17,23,26]
private noncomputable def box702 : List (Fin 29) := [3,5,10,13,18,21,26]
private noncomputable def box703 : List (Fin 29) := [2,6,9,16,17,24,25]
private noncomputable def box704 : List (Fin 29) := [2,5,11,14,17,24,25]
private noncomputable def box705 : List (Fin 29) := [2,6,9,11,16,25,27]
private noncomputable def box706 : List (Fin 29) := [2,7,11,16,17,20,24]
private noncomputable def box707 : List (Fin 29) := [3,7,8,17,18,21,25]
private noncomputable def box708 : List (Fin 29) := [4,7,8,15,19,21,24]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(435,box691),(6438,box692),(899,box693),(1073,box694),(5655,box695),(1189,box696),(725,box697),(6554,box698),(1218,box699),(2900,box700),(12876,box10),(1131,box701),(2349,box9),(8555,box702),(2465,box703),(203,box704),(2581,box705),(2233,box706),(2465,box707),(1131,box708)] [] 15225
private theorem checked111 : leaf111.checkCount tally 6 376740 mask109 pos109 neg0 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq109 checked111
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg0 := SignCertificate.splitExcludes box669 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg0 := SignCertificate.splitExcludes box650 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg0 := SignCertificate.splitExcludes box639 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg0 := SignCertificate.splitExcludes box628 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg0 := SignCertificate.splitExcludes box617 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg0 := SignCertificate.splitExcludes box611 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg0 := SignCertificate.splitExcludes box602 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.splitExcludes box590 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box574 (by decide) ok95 ok94
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box423 (by decide) ok93 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box419 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box411 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box395 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box388 (by decide) ok63 ok62
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box56 (by decide) ok61 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box45 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box35 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box26 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box19 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box11 (by decide) ok3 ok2
private noncomputable def box709 : List (Fin 29) := [1,6,10,12,16,18,25]
private noncomputable def pos112 := box709 :: pos0
private noncomputable def neg112 := box709 :: seedNeg
private noncomputable def mask112 := fullMask 1 box709 ||| mask0
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box709 ||| a) eq0
private noncomputable def box710 : List (Fin 29) := [3,5,12,15,21,22,27]
private noncomputable def box711 : List (Fin 29) := [3,5,9,14,22,24,27]
private noncomputable def box712 : List (Fin 29) := [5,8,13,14,22,23,24]
private noncomputable def box713 : List (Fin 29) := [4,8,13,16,21,22,24]
private noncomputable def box714 : List (Fin 29) := [3,5,8,18,22,24,27]
private noncomputable def box715 : List (Fin 29) := [4,5,8,14,19,24,28]
private noncomputable def box716 : List (Fin 29) := [4,8,9,14,20,23,26]
private noncomputable def box717 : List (Fin 29) := [5,8,9,13,19,22,27]
private noncomputable def box718 : List (Fin 29) := [4,7,8,14,22,23,27]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(841,box8),(1972,box709),(174,box710),(29,box711),(58,box712),(87,box713),(493,box714),(174,box9),(174,box715),(58,box716),(87,box717),(58,box718)] [] 1015
private theorem checked113 : leaf113.checkCount tally 6 376740 mask0 pos0 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos0 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq0 checked113
private noncomputable def box719 : List (Fin 29) := [0,3,6,11,21,26,27]
private noncomputable def pos114 := box719 :: pos112
private noncomputable def neg114 := box719 :: seedNeg
private noncomputable def mask114 := fullMask 1 box719 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box719 ||| a) eq112
private noncomputable def box720 : List (Fin 29) := [5,7,10,13,16,18,22]
private noncomputable def pos115 := box720 :: pos112
private noncomputable def neg115 := box720 :: neg114
private noncomputable def mask115 := fullMask 1 box720 ||| mask112
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box720 ||| a) eq112
private noncomputable def box721 : List (Fin 29) := [1,7,12,19,22,23,27]
private noncomputable def box722 : List (Fin 29) := [4,7,11,12,22,24,26]
private noncomputable def box723 : List (Fin 29) := [4,12,16,17,18,20,25]
private noncomputable def box724 : List (Fin 29) := [4,10,13,14,17,23,25]
private noncomputable def box725 : List (Fin 29) := [3,8,12,14,20,24,25]
private noncomputable def box726 : List (Fin 29) := [4,8,12,16,20,21,25]
private noncomputable def box727 : List (Fin 29) := [4,8,12,15,17,24,25]
private noncomputable def box728 : List (Fin 29) := [4,8,13,16,17,23,25]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(29,box721),(2233,box8),(29,box722),(2523,box720),(2204,box719),(377,box723),(232,box724),(1131,box725),(29,box726),(116,box727),(348,box728)] [] 2233
private theorem checked116 : leaf116.checkCount tally 6 376740 mask112 pos112 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos112 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq112 checked116
private noncomputable def box729 : List (Fin 29) := [1,4,11,13,18,20,24]
private noncomputable def pos117 := box729 :: pos115
private noncomputable def neg117 := box729 :: neg114
private noncomputable def mask117 := fullMask 1 box729 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box729 ||| a) eq115
private noncomputable def box730 : List (Fin 29) := [2,8,10,16,19,22,27]
private noncomputable def box731 : List (Fin 29) := [4,8,9,16,17,25,26]
private noncomputable def box732 : List (Fin 29) := [6,8,10,15,16,24,26]
private noncomputable def box733 : List (Fin 29) := [5,7,10,12,17,22,28]
private noncomputable def box734 : List (Fin 29) := [3,7,8,16,17,23,28]
private noncomputable def box735 : List (Fin 29) := [5,7,8,14,17,25,27]
private noncomputable def box736 : List (Fin 29) := [5,7,10,14,16,23,27]
private noncomputable def box737 : List (Fin 29) := [6,7,10,15,17,23,26]
private noncomputable def box738 : List (Fin 29) := [5,7,9,16,17,22,27]
private noncomputable def box739 : List (Fin 29) := [5,8,10,15,21,22,25]
private noncomputable def box740 : List (Fin 29) := [3,8,10,15,17,22,27]
private noncomputable def box741 : List (Fin 29) := [3,7,9,10,22,25,28]
private noncomputable def box742 : List (Fin 29) := [3,8,10,14,16,22,28]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(29,box730),(812,box8),(2407,box729),(290,box731),(29,box732),(29,box733),(174,box734),(174,box735),(812,box719),(145,box736),(493,box737),(435,box738),(261,box739),(29,box740),(87,box741),(522,box742)] [] 1624
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box743 : List (Fin 29) := [4,8,12,13,14,18,22]
private noncomputable def pos119 := box743 :: pos117
private noncomputable def neg119 := box743 :: neg114
private noncomputable def mask119 := fullMask 1 box743 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box743 ||| a) eq117
private noncomputable def box744 : List (Fin 29) := [6,7,10,16,18,24,25]
private noncomputable def box745 : List (Fin 29) := [5,6,10,16,20,24,25]
private noncomputable def box746 : List (Fin 29) := [4,7,14,16,17,24,25]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(203,box8),(261,box743),(203,box719),(29,box744),(116,box745),(29,box746)] [] 203
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box747 : List (Fin 29) := [1,4,7,11,17,22,26]
private noncomputable def pos121 := box747 :: pos119
private noncomputable def neg121 := box747 :: neg114
private noncomputable def mask121 := fullMask 1 box747 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box747 ||| a) eq119
private noncomputable def box748 : List (Fin 29) := [5,6,11,15,16,21,28]
private noncomputable def box749 : List (Fin 29) := [3,6,12,16,20,24,25]
private noncomputable def box750 : List (Fin 29) := [3,10,14,15,20,21,25]
private noncomputable def box751 : List (Fin 29) := [6,9,11,15,19,23,24]
private noncomputable def box752 : List (Fin 29) := [6,9,13,16,18,20,25]
private noncomputable def box753 : List (Fin 29) := [5,10,13,15,19,20,25]
private noncomputable def box754 : List (Fin 29) := [6,8,13,14,16,20,27]
private noncomputable def box755 : List (Fin 29) := [5,10,12,16,20,21,24]
private noncomputable def box756 : List (Fin 29) := [6,8,14,16,17,21,25]
private noncomputable def box757 : List (Fin 29) := [5,8,13,15,18,21,25]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(319,box8),(1044,box747),(29,box748),(58,box749),(29,box750),(29,box751),(377,box9),(261,box752),(145,box753),(145,box754),(58,box755),(58,box756),(58,box757)] [(87,box4)] 609
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box758 : List (Fin 29) := [0,3,6,13,16,25,28]
private noncomputable def pos123 := box758 :: pos121
private noncomputable def neg123 := box758 :: neg114
private noncomputable def mask123 := fullMask 1 box758 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box758 ||| a) eq121
private noncomputable def box759 : List (Fin 29) := [0,7,11,13,16,24,26]
private noncomputable def pos124 := box759 :: pos121
private noncomputable def neg124 := box759 :: neg123
private noncomputable def mask124 := fullMask 1 box759 ||| mask121
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box759 ||| a) eq121
private noncomputable def box760 : List (Fin 29) := [2,8,10,15,18,20,22]
private noncomputable def pos125 := box760 :: pos121
private noncomputable def neg125 := box760 :: neg124
private noncomputable def mask125 := fullMask 1 box760 ||| mask121
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box760 ||| a) eq121
private noncomputable def box761 : List (Fin 29) := [2,7,12,13,18,22,28]
private noncomputable def box762 : List (Fin 29) := [3,5,11,12,21,24,27]
private noncomputable def box763 : List (Fin 29) := [4,5,9,12,22,24,27]
private noncomputable def box764 : List (Fin 29) := [4,5,9,13,22,23,27]
private noncomputable def box765 : List (Fin 29) := [4,5,9,14,18,24,27]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(29,box761),(29,box8),(609,box760),(348,box758),(58,box762),(145,box719),(290,box759),(29,box763),(58,box764),(87,box765)] [] 406
private theorem checked126 : leaf126.checkCount tally 6 376740 mask121 pos121 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos121 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq121 checked126
private noncomputable def box766 : List (Fin 29) := [1,2,6,9,18,21,28]
private noncomputable def pos127 := box766 :: pos125
private noncomputable def neg127 := box766 :: neg124
private noncomputable def mask127 : Nat := unionDigits% 29 1 1 seedMask [0,4,10,12,14,22,28] [1,6,10,12,16,18,25] [5,7,10,13,16,18,22] [1,4,11,13,18,20,24] [4,8,12,13,14,18,22] [1,4,7,11,17,22,26] [2,8,10,15,18,20,22] [1,2,6,9,18,21,28]
private theorem cached127 : fullMask 1 box766 ||| mask125 = mask127 := by decide +kernel
private theorem eq127 : fullUnion 1 pos127 = mask127 := (congrArg (fun a => fullMask 1 box766 ||| a) eq125).trans cached127
private noncomputable def box767 : List (Fin 29) := [3,5,10,16,19,22,27]
private noncomputable def box768 : List (Fin 29) := [3,9,12,15,19,22,25]
private noncomputable def box769 : List (Fin 29) := [3,7,12,15,19,23,25]
private noncomputable def box770 : List (Fin 29) := [3,10,13,15,17,23,25]
private noncomputable def box771 : List (Fin 29) := [3,5,9,14,20,23,27]
private noncomputable def box772 : List (Fin 29) := [4,8,12,14,17,20,27]
private noncomputable def box773 : List (Fin 29) := [5,10,14,17,20,22,23]
private noncomputable def box774 : List (Fin 29) := [4,5,13,17,20,23,25]
private noncomputable def box775 : List (Fin 29) := [4,5,8,15,20,23,27]
private noncomputable def box776 : List (Fin 29) := [4,7,12,15,19,22,25]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(203,box759),(203,box766),(58,box767),(29,box768),(29,box769),(29,box770),(58,box771),(58,box772),(29,box773),(29,box774),(29,box775),(87,box776)] [] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box777 : List (Fin 29) := [4,5,10,14,18,21,22]
private noncomputable def pos129 := box777 :: pos127
private noncomputable def neg129 := box777 :: neg124
private noncomputable def mask129 := fullMask 1 box777 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box777 ||| a) eq127
private noncomputable def box778 : List (Fin 29) := [2,6,14,17,20,24,25]
private noncomputable def box779 : List (Fin 29) := [3,7,8,12,20,24,27]
private noncomputable def box780 : List (Fin 29) := [3,8,12,14,19,20,27]
private noncomputable def box781 : List (Fin 29) := [2,7,10,12,20,24,27]
private noncomputable def box782 : List (Fin 29) := [5,6,9,12,17,24,27]
private noncomputable def box783 : List (Fin 29) := [8,9,12,16,17,20,25]
private noncomputable def box784 : List (Fin 29) := [5,9,12,16,19,20,25]
private noncomputable def box785 : List (Fin 29) := [6,9,12,15,18,20,25]
private noncomputable def box786 : List (Fin 29) := [2,6,11,12,19,25,27]
private noncomputable def box787 : List (Fin 29) := [4,5,8,12,20,25,27]
private noncomputable def box788 : List (Fin 29) := [2,6,8,15,19,25,27]
private noncomputable def box789 : List (Fin 29) := [2,7,8,17,20,23,27]
private noncomputable def box790 : List (Fin 29) := [4,8,11,14,17,20,27]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(87,box778),(1450,box8),(2378,box777),(464,box779),(1798,box759),(986,box758),(638,box719),(348,box780),(58,box781),(29,box782),(638,box783),(203,box784),(116,box785),(261,box786),(29,box787),(116,box788),(464,box789),(29,box790)] [] 2436
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box791 : List (Fin 29) := [2,4,7,10,14,20,27]
private noncomputable def pos131 := box791 :: pos129
private noncomputable def neg131 := box791 :: neg124
private noncomputable def mask131 := fullMask 1 box791 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box791 ||| a) eq129
private noncomputable def box792 : List (Fin 29) := [4,5,14,18,21,22,25]
private noncomputable def box793 : List (Fin 29) := [4,6,12,17,19,22,25]
private noncomputable def box794 : List (Fin 29) := [1,6,11,18,20,22,28]
private noncomputable def box795 : List (Fin 29) := [1,6,12,16,20,22,28]
private noncomputable def box796 : List (Fin 29) := [1,6,16,20,21,23,26]
private noncomputable def box797 : List (Fin 29) := [5,6,12,16,18,21,26]
private noncomputable def box798 : List (Fin 29) := [5,9,12,16,18,22,24]
private noncomputable def box799 : List (Fin 29) := [5,8,10,18,20,21,25]
private noncomputable def box800 : List (Fin 29) := [5,12,14,18,20,21,23]
private noncomputable def box801 : List (Fin 29) := [1,10,15,18,20,22,26]
private noncomputable def box802 : List (Fin 29) := [1,11,14,18,21,23,25]
private noncomputable def box803 : List (Fin 29) := [5,7,9,18,21,22,25]
private noncomputable def box804 : List (Fin 29) := [6,8,12,14,18,21,25]
private noncomputable def box805 : List (Fin 29) := [3,8,12,17,18,22,25]
private noncomputable def box806 : List (Fin 29) := [6,8,16,18,20,22,23]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(2059,box8),(3306,box791),(2349,box759),(29,box792),(1189,box793),(899,box758),(116,box794),(116,box795),(290,box796),(377,box797),(899,box798),(58,box799),(319,box800),(232,box801),(435,box802),(290,box803),(116,box804),(232,box805),(145,box806)] [] 3248
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box807 : List (Fin 29) := [2,6,12,14,18,20,22]
private noncomputable def pos133 := box807 :: pos131
private noncomputable def neg133 := box807 :: neg124
private noncomputable def mask133 := fullMask 1 box807 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box807 ||| a) eq131
private noncomputable def box808 : List (Fin 29) := [5,8,10,15,17,24,25]
private noncomputable def box809 : List (Fin 29) := [4,5,9,13,19,23,27]
private noncomputable def box810 : List (Fin 29) := [3,8,10,16,17,21,27]
private noncomputable def box811 : List (Fin 29) := [5,8,10,16,20,21,25]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(145,box8),(203,box807),(58,box758),(116,box719),(116,box808),(87,box759),(58,box809),(29,box810),(29,box811)] [] 203
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box812 : List (Fin 29) := [4,8,12,14,17,19,21]
private noncomputable def pos135 := box812 :: pos133
private noncomputable def neg135 := box812 :: neg124
private noncomputable def mask135 := fullMask 1 box812 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box812 ||| a) eq133
private noncomputable def box813 : List (Fin 29) := [3,8,10,16,18,24,25]
private noncomputable def box814 : List (Fin 29) := [4,5,10,18,20,24,25]
private noncomputable def box815 : List (Fin 29) := [4,5,10,13,18,23,27]
private noncomputable def box816 : List (Fin 29) := [6,7,10,16,18,22,25]
private noncomputable def box817 : List (Fin 29) := [2,7,9,13,18,24,27]
private noncomputable def box818 : List (Fin 29) := [2,6,10,15,18,23,27]
private noncomputable def box819 : List (Fin 29) := [4,7,10,15,21,22,25]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(203,box812),(145,box8),(87,box759),(116,box719),(58,box758),(29,box813),(58,box814),(29,box815),(29,box816),(29,box817),(29,box818),(29,box819)] [] 203
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box820 : List (Fin 29) := [3,5,8,14,18,20,25]
private noncomputable def pos137 := box820 :: pos135
private noncomputable def neg137 := box820 :: neg124
private noncomputable def mask137 := fullMask 1 box820 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box820 ||| a) eq135
private noncomputable def box821 : List (Fin 29) := [4,6,9,13,17,21,28]
private noncomputable def box822 : List (Fin 29) := [7,10,12,16,17,21,24]
private noncomputable def box823 : List (Fin 29) := [6,8,11,12,16,21,27]
private noncomputable def box824 : List (Fin 29) := [4,7,10,12,17,22,27]
private noncomputable def box825 : List (Fin 29) := [4,9,11,15,21,22,24]
private noncomputable def box826 : List (Fin 29) := [3,10,12,17,19,22,24]
private noncomputable def box827 : List (Fin 29) := [4,6,10,13,17,22,27]
private noncomputable def box828 : List (Fin 29) := [1,6,13,17,21,22,27]
private noncomputable def box829 : List (Fin 29) := [6,9,12,17,20,22,23]
private noncomputable def box830 : List (Fin 29) := [2,6,11,17,21,22,26]
private noncomputable def box831 : List (Fin 29) := [5,10,12,16,17,22,24]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(377,box8),(29,box821),(406,box820),(29,box822),(261,box759),(58,box823),(116,box824),(58,box825),(29,box826),(58,box827),(116,box719),(58,box828),(29,box829),(29,box830),(29,box831)] [] 406
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box832 : List (Fin 29) := [2,7,9,12,20,21,23]
private noncomputable def pos139 := box832 :: pos137
private noncomputable def neg139 := box832 :: neg124
private noncomputable def mask139 := fullMask 1 box832 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box832 ||| a) eq137
private noncomputable def box833 : List (Fin 29) := [4,9,10,13,15,22,27]
private noncomputable def box834 : List (Fin 29) := [1,5,11,15,19,24,27]
private noncomputable def box835 : List (Fin 29) := [3,5,10,16,18,22,27]
private noncomputable def box836 : List (Fin 29) := [1,8,12,16,18,22,27]
private noncomputable def box837 : List (Fin 29) := [1,9,14,16,19,22,26]
private noncomputable def box838 : List (Fin 29) := [4,10,13,15,18,19,26]
private noncomputable def box839 : List (Fin 29) := [5,8,14,15,18,19,26]
private noncomputable def box840 : List (Fin 29) := [4,8,11,17,19,22,24]
private noncomputable def box841 : List (Fin 29) := [4,8,10,13,18,22,26]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(406,box758),(145,box759),(29,box833),(406,box832),(203,box834),(145,box835),(29,box836),(29,box837),(58,box838),(58,box839),(58,box840),(116,box841)] [] 406
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box842 : List (Fin 29) := [5,7,10,12,14,17,25]
private noncomputable def pos141 := box842 :: pos139
private noncomputable def neg141 := box842 :: neg124
private noncomputable def mask141 := fullMask 1 box842 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box842 ||| a) eq139
private noncomputable def box843 : List (Fin 29) := [4,9,11,17,18,22,24]
private noncomputable def box844 : List (Fin 29) := [1,4,13,18,19,22,28]
private noncomputable def box845 : List (Fin 29) := [3,8,16,17,20,21,24]
private noncomputable def box846 : List (Fin 29) := [4,7,13,16,19,22,24]
private noncomputable def box847 : List (Fin 29) := [3,4,14,18,20,22,26]
private noncomputable def box848 : List (Fin 29) := [4,8,12,17,20,21,24]
private noncomputable def box849 : List (Fin 29) := [1,6,13,15,20,22,27]
private noncomputable def box850 : List (Fin 29) := [4,7,8,15,17,22,27]
private noncomputable def box851 : List (Fin 29) := [2,4,13,15,18,23,27]
private noncomputable def box852 : List (Fin 29) := [4,6,15,17,19,22,24]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(377,box8),(406,box842),(290,box719),(29,box843),(29,box844),(58,box845),(116,box846),(29,box847),(116,box848),(58,box849),(29,box850),(58,box759),(29,box851),(29,box481),(29,box852)] [] 406
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box853 : List (Fin 29) := [1,2,6,11,18,24,27]
private noncomputable def pos143 := box853 :: pos141
private noncomputable def neg143 := box853 :: neg124
private noncomputable def mask143 : Nat := unionDigits% 29 1 1 mask127 [4,5,10,14,18,21,22] [2,4,7,10,14,20,27] [2,6,12,14,18,20,22] [4,8,12,14,17,19,21] [3,5,8,14,18,20,25] [2,7,9,12,20,21,23] [5,7,10,12,14,17,25] [1,2,6,11,18,24,27]
private theorem cached143 : fullMask 1 box853 ||| mask141 = mask143 := by decide +kernel
private theorem eq143 : fullUnion 1 pos143 = mask143 := (congrArg (fun a => fullMask 1 box853 ||| a) eq141).trans cached143
private noncomputable def box854 : List (Fin 29) := [4,7,10,15,20,22,25]
private noncomputable def box855 : List (Fin 29) := [5,7,11,14,17,21,26]
private noncomputable def box856 : List (Fin 29) := [5,9,13,16,20,21,23]
private noncomputable def box857 : List (Fin 29) := [5,10,12,16,20,21,23]
private noncomputable def box858 : List (Fin 29) := [5,9,10,12,17,22,26]
private noncomputable def box859 : List (Fin 29) := [4,8,10,13,17,22,26]
private noncomputable def box860 : List (Fin 29) := [5,8,12,15,16,22,25]
private noncomputable def box861 : List (Fin 29) := [5,7,12,14,19,20,26]
private noncomputable def box862 : List (Fin 29) := [5,9,12,16,17,20,25]
private noncomputable def box863 : List (Fin 29) := [8,10,14,17,19,21,22]
private noncomputable def box864 : List (Fin 29) := [4,8,12,14,20,21,25]
private noncomputable def box865 : List (Fin 29) := [5,9,14,16,19,21,23]
private noncomputable def box866 : List (Fin 29) := [4,10,12,15,16,20,26]
private noncomputable def box867 : List (Fin 29) := [5,8,14,17,20,21,23]
private noncomputable def box868 : List (Fin 29) := [5,9,11,14,17,20,26]
private noncomputable def box869 : List (Fin 29) := [7,10,14,17,20,21,22]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(493,box8),(145,box854),(812,box853),(174,box855),(87,box856),(58,box857),(29,box858),(406,box859),(116,box860),(116,box861),(319,box758),(29,box862),(58,box863),(203,box864),(145,box865),(58,box866),(29,box867),(29,box868),(58,box869)] [] 812
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box870 : List (Fin 29) := [1,4,7,12,20,22,27]
private noncomputable def pos145 := box870 :: pos143
private noncomputable def neg145 := box870 :: neg124
private noncomputable def mask145 := fullMask 1 box870 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box870 ||| a) eq143
private noncomputable def box871 : List (Fin 29) := [5,8,11,15,17,21,25]
private noncomputable def box872 : List (Fin 29) := [5,8,11,14,18,21,25]
private noncomputable def box873 : List (Fin 29) := [6,8,10,17,19,21,24]
private noncomputable def box874 : List (Fin 29) := [3,5,9,15,19,23,26]
private noncomputable def box875 : List (Fin 29) := [3,8,11,14,18,21,26]
private noncomputable def box876 : List (Fin 29) := [3,10,11,17,18,22,24]
private noncomputable def box877 : List (Fin 29) := [3,6,10,12,18,24,26]
private noncomputable def box878 : List (Fin 29) := [6,10,14,16,17,19,24]
private noncomputable def box879 : List (Fin 29) := [2,9,10,14,17,23,26]
private noncomputable def box880 : List (Fin 29) := [5,8,11,16,19,21,24]
private noncomputable def box881 : List (Fin 29) := [5,8,12,16,18,21,24]
private noncomputable def box882 : List (Fin 29) := [2,5,9,16,18,21,28]
private noncomputable def box883 : List (Fin 29) := [5,10,13,14,17,21,24]
private noncomputable def box884 : List (Fin 29) := [2,5,9,15,18,23,27]
private noncomputable def box885 : List (Fin 29) := [4,10,13,16,18,20,24]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(174,box871),(174,box872),(29,box873),(319,box8),(87,box759),(580,box870),(261,box758),(58,box874),(87,box875),(29,box876),(174,box877),(145,box878),(174,box879),(29,box880),(58,box881),(29,box882),(29,box883),(29,box884),(29,box885),(29,box372)] [] 609
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box886 : List (Fin 29) := [1,5,8,14,19,23,26]
private noncomputable def pos147 := box886 :: pos145
private noncomputable def neg147 := box886 :: neg124
private noncomputable def mask147 := fullMask 1 box886 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box886 ||| a) eq145
private noncomputable def box887 : List (Fin 29) := [1,9,11,15,18,21,27]
private noncomputable def box888 : List (Fin 29) := [3,6,10,12,17,22,27]
private noncomputable def box889 : List (Fin 29) := [2,9,11,15,17,21,26]
private noncomputable def box890 : List (Fin 29) := [2,10,11,16,19,21,25]
private noncomputable def box891 : List (Fin 29) := [2,8,11,15,17,20,27]
private noncomputable def box892 : List (Fin 29) := [4,7,11,16,18,22,24]
private noncomputable def box893 : List (Fin 29) := [2,5,11,15,17,22,27]
private noncomputable def box894 : List (Fin 29) := [4,10,11,14,20,21,24]
private noncomputable def box895 : List (Fin 29) := [4,7,10,13,17,20,27]
private noncomputable def box896 : List (Fin 29) := [4,7,9,12,18,21,27]
private noncomputable def box897 : List (Fin 29) := [2,8,12,16,20,22,24]
private noncomputable def box898 : List (Fin 29) := [2,10,12,15,19,22,24]
private noncomputable def box899 : List (Fin 29) := [7,9,11,15,17,20,24]
private noncomputable def box900 : List (Fin 29) := [2,7,10,18,20,22,25]
private noncomputable def box901 : List (Fin 29) := [5,9,10,17,18,21,24]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(58,box8),(348,box758),(348,box886),(58,box887),(58,box888),(58,box889),(29,box890),(29,box891),(116,box892),(29,box893),(58,box894),(58,box895),(174,box896),(29,box897),(145,box898),(29,box899),(29,box900),(29,box901)] [] 406
private theorem checked148 : leaf148.checkCount tally 6 376740 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box902 : List (Fin 29) := [1,9,11,14,17,21,27]
private noncomputable def box903 : List (Fin 29) := [4,8,9,11,14,20,28]
private noncomputable def box904 : List (Fin 29) := [3,5,10,12,17,20,28]
private noncomputable def box905 : List (Fin 29) := [3,5,10,13,16,22,27]
private noncomputable def box906 : List (Fin 29) := [2,5,9,17,20,22,26]
private noncomputable def box907 : List (Fin 29) := [5,7,10,12,15,20,27]
private noncomputable def box908 : List (Fin 29) := [4,5,10,14,18,20,27]
private noncomputable def box909 : List (Fin 29) := [4,6,8,12,18,21,27]
private noncomputable def box910 : List (Fin 29) := [2,7,10,14,18,20,27]
private noncomputable def box911 : List (Fin 29) := [3,8,11,15,17,22,24]
private noncomputable def box912 : List (Fin 29) := [4,7,11,14,18,22,24]
private noncomputable def box913 : List (Fin 29) := [1,9,12,14,19,21,26]
private noncomputable def box914 : List (Fin 29) := [3,6,10,13,19,23,25]
private noncomputable def box915 : List (Fin 29) := [4,9,10,12,17,20,26]
private noncomputable def box916 : List (Fin 29) := [2,5,11,15,20,23,25]
private noncomputable def box917 : List (Fin 29) := [1,7,12,16,20,22,25]
private noncomputable def box918 : List (Fin 29) := [1,7,14,17,20,22,24]
private noncomputable def box919 : List (Fin 29) := [1,8,12,14,20,23,25]
private noncomputable def box920 : List (Fin 29) := [3,7,10,14,17,21,26]
private noncomputable def box921 : List (Fin 29) := [5,8,10,15,17,21,24]
private noncomputable def box922 : List (Fin 29) := [3,5,10,17,19,22,25]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(4466,box902),(435,box903),(29609,box759),(1334,box904),(1247,box9),(4495,box905),(20126,box758),(37584,box8),(16037,box906),(841,box907),(14848,box908),(32973,box909),(609,box910),(8671,box911),(11049,box912),(5974,box913),(6380,box914),(174,box915),(5249,box916),(7917,box917),(1769,box918),(10266,box919),(7685,box920),(7134,box921),(9541,box922)] [] 59479
private theorem checked149 : leaf149.checkCount tally 6 376740 mask147 pos147 neg124 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos147 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq147 checked149
private theorem ok147 : SignCertificate.Excludes 28 6 pos145 neg124 := SignCertificate.splitExcludes box886 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg124 := SignCertificate.splitExcludes box870 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg124 := SignCertificate.splitExcludes box853 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg124 := SignCertificate.splitExcludes box842 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg124 := SignCertificate.splitExcludes box832 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg124 := SignCertificate.splitExcludes box820 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg124 := SignCertificate.splitExcludes box812 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg124 := SignCertificate.splitExcludes box807 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg124 := SignCertificate.splitExcludes box791 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg124 := SignCertificate.splitExcludes box777 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg124 := SignCertificate.splitExcludes box766 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos121 neg124 := SignCertificate.splitExcludes box760 (by decide) ok127 ok126
private noncomputable def box923 : List (Fin 29) := [2,7,9,15,18,19,23]
private noncomputable def pos150 := box923 :: pos124
private noncomputable def neg150 := box923 :: neg123
private noncomputable def mask150 : Nat := unionDigits% 29 1 1 seedMask [0,4,10,12,14,22,28] [1,6,10,12,16,18,25] [5,7,10,13,16,18,22] [1,4,11,13,18,20,24] [4,8,12,13,14,18,22] [1,4,7,11,17,22,26] [0,7,11,13,16,24,26] [2,7,9,15,18,19,23]
private theorem cached150 : fullMask 1 box923 ||| mask124 = mask150 := by decide +kernel
private theorem eq150 : fullUnion 1 pos150 = mask150 := (congrArg (fun a => fullMask 1 box923 ||| a) eq124).trans cached150
private noncomputable def box924 : List (Fin 29) := [1,10,12,16,20,21,28]
private noncomputable def box925 : List (Fin 29) := [4,11,12,14,17,22,25]
private noncomputable def box926 : List (Fin 29) := [5,8,12,13,17,22,26]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(290,box923),(29,box924),(116,box719),(116,box9),(145,box758),(87,box925),(58,box926)] [] 203
private theorem checked151 : leaf151.checkCount tally 6 376740 mask124 pos124 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos124 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq124 checked151
private noncomputable def box927 : List (Fin 29) := [3,5,7,8,12,14,27]
private noncomputable def pos152 := box927 :: pos150
private noncomputable def neg152 := box927 :: neg123
private noncomputable def mask152 := fullMask 1 box927 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box927 ||| a) eq150
private noncomputable def box928 : List (Fin 29) := [1,11,15,19,20,22,26]
private noncomputable def box929 : List (Fin 29) := [1,11,16,18,20,22,26]
private noncomputable def box930 : List (Fin 29) := [1,9,17,18,21,24,25]
private noncomputable def box931 : List (Fin 29) := [6,9,10,16,20,22,24]
private noncomputable def box932 : List (Fin 29) := [2,10,11,13,20,24,26]
private noncomputable def box933 : List (Fin 29) := [4,10,13,17,18,21,24]
private noncomputable def box934 : List (Fin 29) := [1,10,13,16,21,23,26]
private noncomputable def box935 : List (Fin 29) := [1,6,13,18,21,25,26]
private noncomputable def box936 : List (Fin 29) := [2,6,11,17,20,23,26]
private noncomputable def box937 : List (Fin 29) := [4,9,10,15,19,22,25]
private noncomputable def box938 : List (Fin 29) := [4,6,11,16,21,22,25]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(261,box8),(406,box927),(116,box928),(87,box929),(145,box930),(58,box931),(29,box932),(145,box758),(145,box933),(29,box403),(29,box934),(29,box935),(116,box936),(29,box937),(58,box938)] [] 406
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box939 : List (Fin 29) := [4,7,12,14,16,18,22]
private noncomputable def pos154 := box939 :: pos152
private noncomputable def neg154 := box939 :: neg123
private noncomputable def mask154 := fullMask 1 box939 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box939 ||| a) eq152
private noncomputable def box940 : List (Fin 29) := [6,8,9,11,20,25,26]
private noncomputable def box941 : List (Fin 29) := [5,8,10,13,19,23,25]
private noncomputable def box942 : List (Fin 29) := [4,8,10,13,21,23,25]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(203,box8),(290,box939),(29,box9),(174,box719),(29,box940),(87,box941),(29,box942)] [] 203
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box943 : List (Fin 29) := [1,3,8,10,17,22,27]
private noncomputable def pos156 := box943 :: pos154
private noncomputable def neg156 := box943 :: neg123
private noncomputable def mask156 := fullMask 1 box943 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box943 ||| a) eq154
private noncomputable def box944 : List (Fin 29) := [5,8,11,15,18,21,25]
private noncomputable def box945 : List (Fin 29) := [5,8,11,14,20,23,24]
private noncomputable def box946 : List (Fin 29) := [5,6,12,17,18,22,25]
private noncomputable def box947 : List (Fin 29) := [4,7,11,15,18,21,26]
private noncomputable def box948 : List (Fin 29) := [2,6,16,18,19,24,25]
private noncomputable def box949 : List (Fin 29) := [6,7,12,14,20,21,25]
private noncomputable def box950 : List (Fin 29) := [2,7,13,16,18,23,26]
private noncomputable def box951 : List (Fin 29) := [6,7,14,16,18,22,24]
private noncomputable def box952 : List (Fin 29) := [5,10,13,14,19,21,24]
private noncomputable def box953 : List (Fin 29) := [2,6,12,14,20,24,26]
private noncomputable def box954 : List (Fin 29) := [4,9,12,14,18,20,26]
private noncomputable def box955 : List (Fin 29) := [5,10,13,16,19,20,24]
private noncomputable def box956 : List (Fin 29) := [6,9,12,13,19,23,24]
private noncomputable def box957 : List (Fin 29) := [5,7,11,13,20,21,26]
private noncomputable def box958 : List (Fin 29) := [5,7,12,16,18,21,25]
private noncomputable def box959 : List (Fin 29) := [5,7,11,14,19,22,25]
private noncomputable def box960 : List (Fin 29) := [4,7,11,14,18,24,25]
private noncomputable def box961 : List (Fin 29) := [4,7,13,15,20,23,24]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(1450,box8),(174,box944),(406,box945),(29,box946),(870,box947),(1189,box758),(2639,box943),(29,box948),(116,box949),(145,box950),(58,box951),(406,box952),(1015,box953),(406,box954),(348,box955),(203,box956),(203,box957),(870,box958),(203,box959),(29,box960),(145,box961)] [] 2639
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box962 : List (Fin 29) := [4,6,8,12,16,17,26]
private noncomputable def pos158 := box962 :: pos156
private noncomputable def neg158 := box962 :: neg123
private noncomputable def mask158 := fullMask 1 box962 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box962 ||| a) eq156
private noncomputable def box963 : List (Fin 29) := [5,7,10,16,18,22,25]
private noncomputable def box964 : List (Fin 29) := [1,7,13,18,20,22,27]
private noncomputable def box965 : List (Fin 29) := [5,7,13,17,19,21,24]
private noncomputable def box966 : List (Fin 29) := [5,7,11,13,20,22,25]
private noncomputable def box967 : List (Fin 29) := [5,10,12,14,18,20,25]
private noncomputable def box968 : List (Fin 29) := [3,9,11,15,18,22,25]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(203,box8),(203,box962),(174,box9),(29,box963),(29,box964),(29,box965),(116,box966),(29,box967),(29,box968)] [] 203
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box969 : List (Fin 29) := [1,8,11,15,18,20,23]
private noncomputable def pos160 := box969 :: pos158
private noncomputable def neg160 := box969 :: neg123
private noncomputable def mask160 := fullMask 1 box969 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box969 ||| a) eq158
private noncomputable def box970 : List (Fin 29) := [5,7,9,11,17,22,28]
private noncomputable def box971 : List (Fin 29) := [5,10,11,14,20,21,24]
private noncomputable def box972 : List (Fin 29) := [4,7,10,14,17,21,27]
private noncomputable def box973 : List (Fin 29) := [4,5,10,13,22,23,26]
private noncomputable def box974 : List (Fin 29) := [4,9,10,14,18,22,25]
private noncomputable def box975 : List (Fin 29) := [4,7,10,15,17,22,26]
private noncomputable def box976 : List (Fin 29) := [2,5,9,14,19,24,27]
private noncomputable def box977 : List (Fin 29) := [5,7,10,13,18,22,26]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(29,box970),(29,box971),(174,box758),(29,box972),(87,box719),(261,box969),(29,box973),(29,box974),(58,box975),(87,box976),(29,box977)] [] 203
private theorem checked161 : leaf161.checkCount tally 6 376740 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box978 : List (Fin 29) := [1,5,8,14,15,19,27]
private noncomputable def pos162 := box978 :: pos160
private noncomputable def neg162 := box978 :: neg123
private noncomputable def mask162 := fullMask 1 box978 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box978 ||| a) eq160
private noncomputable def box979 : List (Fin 29) := [3,7,11,17,20,23,24]
private noncomputable def box980 : List (Fin 29) := [2,8,11,12,21,24,26]
private noncomputable def box981 : List (Fin 29) := [4,7,9,13,18,23,26]
private noncomputable def box982 : List (Fin 29) := [2,6,10,18,21,22,26]
private noncomputable def box983 : List (Fin 29) := [2,10,11,13,18,24,26]
private noncomputable def box984 : List (Fin 29) := [4,10,11,12,21,22,25]
private noncomputable def box985 : List (Fin 29) := [6,9,11,12,18,22,25]
private noncomputable def box986 : List (Fin 29) := [4,10,12,16,17,22,24]
private noncomputable def leaf163 : SignCertificate.Tree 29 := .leaf [(87,box8),(203,box978),(58,box979),(116,box758),(29,box980),(58,box981),(58,box982),(29,box322),(29,box983),(58,box174),(58,box984),(29,box985),(29,box986)] [] 203
private theorem checked163 : leaf163.checkCount tally 6 376740 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 28 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box987 : List (Fin 29) := [2,7,9,13,17,22,23]
private noncomputable def pos164 := box987 :: pos162
private noncomputable def neg164 := box987 :: neg123
private noncomputable def mask164 := fullMask 1 box987 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box987 ||| a) eq162
private noncomputable def box988 : List (Fin 29) := [1,5,11,18,19,24,27]
private noncomputable def box989 : List (Fin 29) := [4,10,11,15,19,20,25]
private noncomputable def box990 : List (Fin 29) := [5,10,12,15,19,20,24]
private noncomputable def box991 : List (Fin 29) := [1,9,12,15,19,22,27]
private noncomputable def box992 : List (Fin 29) := [1,10,14,15,20,21,27]
private noncomputable def box993 : List (Fin 29) := [1,8,14,15,18,21,28]
private noncomputable def box994 : List (Fin 29) := [3,8,12,16,18,20,26]
private noncomputable def box995 : List (Fin 29) := [4,10,12,15,18,21,24]
private noncomputable def box996 : List (Fin 29) := [5,7,12,14,18,20,26]
private noncomputable def box997 : List (Fin 29) := [4,8,10,17,18,21,25]
private noncomputable def box998 : List (Fin 29) := [5,9,10,14,18,20,26]
private noncomputable def leaf165 : SignCertificate.Tree 29 := .leaf [(377,box988),(58,box8),(1218,box758),(986,box719),(1392,box987),(58,box989),(899,box990),(29,box991),(29,box992),(145,box993),(290,box994),(116,box995),(87,box996),(145,box997),(58,box998)] [] 1421
private theorem checked165 : leaf165.checkCount tally 6 376740 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 28 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box999 : List (Fin 29) := [4,5,8,14,16,20,25]
private noncomputable def pos166 := box999 :: pos164
private noncomputable def neg166 := box999 :: neg123
private noncomputable def mask166 : Nat := unionDigits% 29 1 1 mask150 [3,5,7,8,12,14,27] [4,7,12,14,16,18,22] [1,3,8,10,17,22,27] [4,6,8,12,16,17,26] [1,8,11,15,18,20,23] [1,5,8,14,15,19,27] [2,7,9,13,17,22,23] [4,5,8,14,16,20,25]
private theorem cached166 : fullMask 1 box999 ||| mask164 = mask166 := by decide +kernel
private theorem eq166 : fullUnion 1 pos166 = mask166 := (congrArg (fun a => fullMask 1 box999 ||| a) eq164).trans cached166
private noncomputable def box1000 : List (Fin 29) := [4,6,12,13,18,22,26]
private noncomputable def box1001 : List (Fin 29) := [7,10,12,15,16,21,24]
private noncomputable def box1002 : List (Fin 29) := [7,9,12,13,17,22,24]
private noncomputable def box1003 : List (Fin 29) := [8,10,11,13,18,21,24]
private noncomputable def box1004 : List (Fin 29) := [1,6,11,17,18,24,27]
private noncomputable def box1005 : List (Fin 29) := [1,9,15,17,18,21,27]
private noncomputable def box1006 : List (Fin 29) := [1,11,13,17,18,21,27]
private noncomputable def box1007 : List (Fin 29) := [1,7,12,16,18,23,27]
private noncomputable def box1008 : List (Fin 29) := [3,7,12,13,18,22,26]
private noncomputable def box1009 : List (Fin 29) := [7,10,12,16,18,19,24]
private noncomputable def box1010 : List (Fin 29) := [2,9,12,16,18,21,26]
private noncomputable def box1011 : List (Fin 29) := [3,9,10,18,20,22,24]
private noncomputable def box1012 : List (Fin 29) := [5,7,11,17,18,22,24]
private noncomputable def box1013 : List (Fin 29) := [5,8,10,17,18,22,24]
private noncomputable def leaf167 : SignCertificate.Tree 29 := .leaf [(29,box1000),(58,box758),(29,box1001),(725,box719),(29,box9),(957,box8),(986,box999),(609,box1002),(29,box1003),(58,box1004),(29,box1005),(116,box1006),(58,box1007),(174,box1008),(58,box1009),(58,box1010),(29,box1011),(87,box1012),(87,box1013)] [] 1015
private theorem checked167 : leaf167.checkCount tally 6 376740 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 28 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1014 : List (Fin 29) := [1,2,6,12,19,24,27]
private noncomputable def pos168 := box1014 :: pos166
private noncomputable def neg168 := box1014 :: neg123
private noncomputable def mask168 := fullMask 1 box1014 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1014 ||| a) eq166
private noncomputable def box1015 : List (Fin 29) := [4,8,11,13,18,22,25]
private noncomputable def box1016 : List (Fin 29) := [5,8,10,14,18,20,26]
private noncomputable def box1017 : List (Fin 29) := [4,8,9,15,17,22,26]
private noncomputable def box1018 : List (Fin 29) := [5,9,11,17,20,21,23]
private noncomputable def box1019 : List (Fin 29) := [5,10,15,16,20,21,22]
private noncomputable def box1020 : List (Fin 29) := [4,9,11,14,16,21,26]
private noncomputable def box1021 : List (Fin 29) := [4,7,9,17,18,21,26]
private noncomputable def box1022 : List (Fin 29) := [5,10,14,15,17,22,23]
private noncomputable def box1023 : List (Fin 29) := [8,10,11,15,18,21,23]
private noncomputable def box1024 : List (Fin 29) := [4,8,10,13,18,21,26]
private noncomputable def box1025 : List (Fin 29) := [4,7,11,13,17,22,26]
private noncomputable def leaf169 : SignCertificate.Tree 29 := .leaf [(58,box8),(145,box758),(203,box1014),(58,box1015),(58,box1016),(29,box1017),(58,box1018),(29,box1019),(29,box1020),(29,box1021),(58,box1022),(29,box1023),(29,box1024),(29,box1025)] [] 203
private theorem checked169 : leaf169.checkCount tally 6 376740 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 28 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1026 : List (Fin 29) := [1,2,5,10,20,23,28]
private noncomputable def pos170 := box1026 :: pos168
private noncomputable def neg170 := box1026 :: neg123
private noncomputable def mask170 := fullMask 1 box1026 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1026 ||| a) eq168
private noncomputable def box1027 : List (Fin 29) := [7,8,12,13,17,18,27]
private noncomputable def box1028 : List (Fin 29) := [4,7,12,16,18,20,25]
private noncomputable def box1029 : List (Fin 29) := [4,7,12,15,17,21,25]
private noncomputable def box1030 : List (Fin 29) := [3,7,15,17,18,20,25]
private noncomputable def box1031 : List (Fin 29) := [6,7,11,13,18,21,25]
private noncomputable def box1032 : List (Fin 29) := [2,7,13,16,18,22,25]
private noncomputable def box1033 : List (Fin 29) := [5,7,9,15,18,22,25]
private noncomputable def box1034 : List (Fin 29) := [8,10,13,15,16,19,24]
private noncomputable def box1035 : List (Fin 29) := [7,10,14,15,16,19,24]
private noncomputable def box1036 : List (Fin 29) := [6,8,13,15,16,21,24]
private noncomputable def box1037 : List (Fin 29) := [4,8,9,14,18,21,26]
private noncomputable def box1038 : List (Fin 29) := [4,9,12,14,17,22,24]
private noncomputable def box1039 : List (Fin 29) := [4,7,9,13,16,22,27]
private noncomputable def box1040 : List (Fin 29) := [1,9,14,16,17,21,27]
private noncomputable def box1041 : List (Fin 29) := [3,8,12,14,17,19,27]
private noncomputable def box1042 : List (Fin 29) := [4,8,13,14,18,20,25]
private noncomputable def box1043 : List (Fin 29) := [1,8,13,15,19,22,26]
private noncomputable def box1044 : List (Fin 29) := [1,8,13,14,17,23,27]
private noncomputable def box1045 : List (Fin 29) := [5,8,13,15,18,19,25]
private noncomputable def box1046 : List (Fin 29) := [6,9,12,16,17,19,24]
private noncomputable def box1047 : List (Fin 29) := [7,11,13,16,17,19,23]
private noncomputable def box1048 : List (Fin 29) := [7,8,11,15,18,19,25]
private noncomputable def box1049 : List (Fin 29) := [4,8,10,16,18,22,24]
private noncomputable def leaf171 : SignCertificate.Tree 29 := .leaf [(8816,box1027),(31465,box8),(249284,box1026),(249284,box719),(65569,box1028),(7076,box1029),(13369,box1030),(6815,box1031),(48720,box1032),(25027,box1033),(31639,box1034),(38164,box1035),(26216,box1036),(36598,box1037),(191922,box1038),(9831,box1039),(3480,box1040),(48720,box758),(24940,box1041),(1247,box1042),(43587,box1043),(33118,box1044),(55158,box1045),(31146,box1046),(15602,box1047),(57768,box1048),(10382,box1049)] [] 329469
private theorem checked171 : leaf171.checkCount tally 6 376740 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 28 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1050 : List (Fin 29) := [2,4,12,14,17,21,26]
private noncomputable def pos172 := box1050 :: pos170
private noncomputable def neg172 := box1050 :: neg123
private noncomputable def mask172 := fullMask 1 box1050 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box1050 ||| a) eq170
private noncomputable def box1051 : List (Fin 29) := [3,4,10,14,20,23,26]
private noncomputable def box1052 : List (Fin 29) := [5,7,10,14,18,23,24]
private noncomputable def box1053 : List (Fin 29) := [5,7,11,12,18,22,25]
private noncomputable def box1054 : List (Fin 29) := [6,7,10,11,19,23,25]
private noncomputable def box1055 : List (Fin 29) := [7,9,10,12,18,22,24]
private noncomputable def box1056 : List (Fin 29) := [1,8,9,17,19,22,27]
private noncomputable def box1057 : List (Fin 29) := [5,8,11,15,19,20,24]
private noncomputable def box1058 : List (Fin 29) := [1,5,11,16,20,22,27]
private noncomputable def box1059 : List (Fin 29) := [7,8,11,14,18,20,24]
private noncomputable def box1060 : List (Fin 29) := [5,9,11,16,17,20,24]
private noncomputable def box1061 : List (Fin 29) := [7,9,12,14,18,20,23]
private noncomputable def box1062 : List (Fin 29) := [1,7,10,13,20,23,27]
private noncomputable def box1063 : List (Fin 29) := [4,9,11,16,19,21,23]
private noncomputable def box1064 : List (Fin 29) := [1,7,10,16,19,22,27]
private noncomputable def box1065 : List (Fin 29) := [8,9,11,15,18,20,23]
private noncomputable def box1066 : List (Fin 29) := [4,8,10,15,18,22,24]
private noncomputable def box1067 : List (Fin 29) := [1,7,9,14,20,23,27]
private noncomputable def box1068 : List (Fin 29) := [5,8,10,14,18,22,24]
private noncomputable def box1069 : List (Fin 29) := [4,8,9,12,19,23,25]
private noncomputable def leaf173 : SignCertificate.Tree 29 := .leaf [(145,box1051),(6554,box8),(3190,box1052),(4002,box1053),(145,box1054),(13543,box1050),(6409,box719),(2001,box354),(13543,box758),(522,box1055),(4930,box1056),(4727,box1057),(870,box1058),(493,box1059),(2349,box1060),(1624,box1061),(6554,box1062),(2233,box547),(145,box1063),(957,box1064),(957,box1065),(5858,box1066),(377,box1067),(725,box1068),(406,box1069)] [] 20097
private theorem checked173 : leaf173.checkCount tally 6 376740 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 28 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1070 : List (Fin 29) := [1,9,12,14,17,19,28]
private noncomputable def box1071 : List (Fin 29) := [1,9,11,16,18,22,26]
private noncomputable def box1072 : List (Fin 29) := [2,5,7,8,21,25,28]
private noncomputable def box1073 : List (Fin 29) := [5,8,11,14,15,21,25]
private noncomputable def box1074 : List (Fin 29) := [5,7,12,14,19,21,23]
private noncomputable def box1075 : List (Fin 29) := [3,7,11,17,19,22,23]
private noncomputable def box1076 : List (Fin 29) := [5,9,10,17,18,20,23]
private noncomputable def box1077 : List (Fin 29) := [2,4,11,17,20,22,26]
private noncomputable def box1078 : List (Fin 29) := [2,4,8,14,20,23,27]
private noncomputable def box1079 : List (Fin 29) := [1,8,13,17,19,22,24]
private noncomputable def box1080 : List (Fin 29) := [4,8,12,15,17,20,24]
private noncomputable def box1081 : List (Fin 29) := [2,6,9,12,20,23,26]
private noncomputable def box1082 : List (Fin 29) := [2,7,10,12,15,21,28]
private noncomputable def box1083 : List (Fin 29) := [1,5,9,15,18,24,27]
private noncomputable def box1084 : List (Fin 29) := [2,6,10,12,18,22,27]
private noncomputable def box1085 : List (Fin 29) := [2,5,10,12,20,22,27]
private noncomputable def box1086 : List (Fin 29) := [5,7,10,11,14,22,27]
private noncomputable def box1087 : List (Fin 29) := [5,7,9,14,18,22,24]
private noncomputable def box1088 : List (Fin 29) := [1,5,10,14,18,24,27]
private noncomputable def box1089 : List (Fin 29) := [4,8,10,14,18,19,26]
private noncomputable def box1090 : List (Fin 29) := [4,7,10,14,16,21,26]
private noncomputable def box1091 : List (Fin 29) := [4,7,10,11,19,21,26]
private noncomputable def box1092 : List (Fin 29) := [4,7,10,13,18,21,25]
private noncomputable def leaf174 : SignCertificate.Tree 29 := .leaf [(7453,box1070),(45269,box1071),(2755,box1072),(45153,box1073),(45820,box719),(156368,box758),(38831,box1074),(28014,box1075),(27840,box1076),(27347,box1077),(37294,box1078),(65946,box1079),(73602,box1080),(45733,box1081),(11136,box1082),(52490,box8),(47821,box1083),(35061,box1084),(18386,box1085),(6583,box1086),(3596,box1087),(39237,box1088),(5452,box1089),(28565,box1090),(32016,box1091),(25926,box1092)] [] 230202
private theorem checked174 : leaf174.checkCount tally 6 376740 mask172 pos172 neg123 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 28 6 pos172 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf174 thresholdOK eq172 checked174
private theorem ok172 : SignCertificate.Excludes 28 6 pos170 neg123 := SignCertificate.splitExcludes box1050 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 28 6 pos168 neg123 := SignCertificate.splitExcludes box1026 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 28 6 pos166 neg123 := SignCertificate.splitExcludes box1014 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 28 6 pos164 neg123 := SignCertificate.splitExcludes box999 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 28 6 pos162 neg123 := SignCertificate.splitExcludes box987 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 neg123 := SignCertificate.splitExcludes box978 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 neg123 := SignCertificate.splitExcludes box969 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 neg123 := SignCertificate.splitExcludes box962 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 neg123 := SignCertificate.splitExcludes box943 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 neg123 := SignCertificate.splitExcludes box939 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 neg123 := SignCertificate.splitExcludes box927 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos124 neg123 := SignCertificate.splitExcludes box923 (by decide) ok152 ok151
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.splitExcludes box759 (by decide) ok150 ok125
private noncomputable def box1093 : List (Fin 29) := [1,4,6,8,14,19,28]
private noncomputable def pos175 := box1093 :: pos123
private noncomputable def neg175 := box1093 :: neg114
private noncomputable def mask175 : Nat := unionDigits% 29 1 1 seedMask [0,4,10,12,14,22,28] [1,6,10,12,16,18,25] [5,7,10,13,16,18,22] [1,4,11,13,18,20,24] [4,8,12,13,14,18,22] [1,4,7,11,17,22,26] [0,3,6,13,16,25,28] [1,4,6,8,14,19,28]
private theorem cached175 : fullMask 1 box1093 ||| mask123 = mask175 := by decide +kernel
private theorem eq175 : fullUnion 1 pos175 = mask175 := (congrArg (fun a => fullMask 1 box1093 ||| a) eq123).trans cached175
private noncomputable def box1094 : List (Fin 29) := [7,11,13,16,18,22,23]
private noncomputable def box1095 : List (Fin 29) := [2,5,13,17,20,23,26]
private noncomputable def box1096 : List (Fin 29) := [7,10,12,13,17,22,25]
private noncomputable def box1097 : List (Fin 29) := [2,9,12,17,20,22,25]
private noncomputable def box1098 : List (Fin 29) := [5,9,13,15,18,20,25]
private noncomputable def box1099 : List (Fin 29) := [4,7,12,16,17,23,25]
private noncomputable def box1100 : List (Fin 29) := [7,8,12,16,17,23,24]
private noncomputable def box1101 : List (Fin 29) := [2,9,13,16,20,22,25]
private noncomputable def box1102 : List (Fin 29) := [5,10,11,16,18,22,24]
private noncomputable def box1103 : List (Fin 29) := [4,11,12,17,18,20,25]
private noncomputable def box1104 : List (Fin 29) := [2,8,12,15,18,23,26]
private noncomputable def leaf176 : SignCertificate.Tree 29 := .leaf [(203,box1093),(29,box1094),(116,box9),(87,box719),(58,box1095),(29,box1096),(29,box1097),(29,box1098),(29,box1099),(29,box1100),(58,box1101),(58,box1102),(29,box1103),(58,box1104)] [] 203
private theorem checked176 : leaf176.checkCount tally 6 376740 mask123 pos123 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 28 6 pos123 neg175 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf176 thresholdOK eq123 checked176
private noncomputable def box1105 : List (Fin 29) := [1,5,12,15,17,19,24]
private noncomputable def pos177 := box1105 :: pos175
private noncomputable def neg177 := box1105 :: neg114
private noncomputable def mask177 := fullMask 1 box1105 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1105 ||| a) eq175
private noncomputable def box1106 : List (Fin 29) := [7,8,9,13,22,23,25]
private noncomputable def box1107 : List (Fin 29) := [3,7,9,13,16,23,28]
private noncomputable def box1108 : List (Fin 29) := [4,7,8,14,16,23,28]
private noncomputable def box1109 : List (Fin 29) := [2,8,10,11,21,23,28]
private noncomputable def box1110 : List (Fin 29) := [4,9,10,14,20,22,25]
private noncomputable def box1111 : List (Fin 29) := [4,9,10,14,17,22,26]
private noncomputable def box1112 : List (Fin 29) := [4,6,8,14,18,23,27]
private noncomputable def box1113 : List (Fin 29) := [2,8,10,13,18,22,28]
private noncomputable def leaf178 : SignCertificate.Tree 29 := .leaf [(174,box719),(290,box1105),(29,box1106),(29,box1107),(58,box1108),(29,box1109),(29,box8),(87,box1110),(29,box1111),(29,box1112),(58,box1113)] [] 203
private theorem checked178 : leaf178.checkCount tally 6 376740 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 28 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1114 : List (Fin 29) := [4,7,10,13,16,20,22]
private noncomputable def pos179 := box1114 :: pos177
private noncomputable def neg179 := box1114 :: neg114
private noncomputable def mask179 := fullMask 1 box1114 ||| mask177
private theorem eq179 : fullUnion 1 pos179 = mask179 := congrArg (fun a => fullMask 1 box1114 ||| a) eq177
private noncomputable def box1115 : List (Fin 29) := [3,5,12,17,18,23,26]
private noncomputable def box1116 : List (Fin 29) := [3,6,12,13,18,24,26]
private noncomputable def box1117 : List (Fin 29) := [5,6,13,16,17,24,25]
private noncomputable def box1118 : List (Fin 29) := [1,7,12,17,18,25,27]
private noncomputable def leaf180 : SignCertificate.Tree 29 := .leaf [(203,box8),(348,box1114),(145,box719),(29,box1115),(29,box1116),(29,box1117),(58,box1118)] [] 203
private theorem checked180 : leaf180.checkCount tally 6 376740 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 28 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1119 : List (Fin 29) := [0,4,11,17,18,21,27]
private noncomputable def pos181 := box1119 :: pos179
private noncomputable def neg181 := box1119 :: neg114
private noncomputable def mask181 := fullMask 1 box1119 ||| mask179
private theorem eq181 : fullUnion 1 pos181 = mask181 := congrArg (fun a => fullMask 1 box1119 ||| a) eq179
private noncomputable def box1120 : List (Fin 29) := [4,7,10,13,16,20,24]
private noncomputable def pos182 := box1120 :: pos179
private noncomputable def neg182 := box1120 :: neg181
private noncomputable def mask182 := fullMask 1 box1120 ||| mask179
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1120 ||| a) eq179
private noncomputable def box1121 : List (Fin 29) := [4,8,11,14,19,22,25]
private noncomputable def box1122 : List (Fin 29) := [1,6,11,14,18,25,28]
private noncomputable def box1123 : List (Fin 29) := [5,6,9,14,17,25,26]
private noncomputable def box1124 : List (Fin 29) := [2,8,13,15,18,22,26]
private noncomputable def box1125 : List (Fin 29) := [3,8,11,17,18,22,25]
private noncomputable def leaf183 : SignCertificate.Tree 29 := .leaf [(377,box8),(29,box1121),(667,box1120),(290,box719),(29,box1122),(29,box258),(87,box1119),(29,box1123),(29,box1124),(58,box1125),(58,box481)] [] 406
private theorem checked183 : leaf183.checkCount tally 6 376740 mask179 pos179 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 28 6 pos179 neg182 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf183 thresholdOK eq179 checked183
private noncomputable def box1126 : List (Fin 29) := [3,5,7,10,13,24,26]
private noncomputable def pos184 := box1126 :: pos182
private noncomputable def neg184 := box1126 :: neg181
private noncomputable def mask184 := fullMask 1 box1126 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1126 ||| a) eq182
private noncomputable def box1127 : List (Fin 29) := [4,8,12,15,17,22,25]
private noncomputable def box1128 : List (Fin 29) := [1,6,12,14,20,22,28]
private noncomputable def box1129 : List (Fin 29) := [6,9,12,16,17,20,25]
private noncomputable def box1130 : List (Fin 29) := [5,8,12,14,18,21,25]
private noncomputable def box1131 : List (Fin 29) := [6,12,14,16,19,20,23]
private noncomputable def box1132 : List (Fin 29) := [6,8,13,15,16,22,25]
private noncomputable def box1133 : List (Fin 29) := [1,8,12,15,19,22,27]
private noncomputable def box1134 : List (Fin 29) := [3,8,11,16,20,21,25]
private noncomputable def box1135 : List (Fin 29) := [2,8,12,16,20,22,25]
private noncomputable def box1136 : List (Fin 29) := [6,8,9,14,20,22,25]
private noncomputable def box1137 : List (Fin 29) := [1,8,11,14,19,23,27]
private noncomputable def box1138 : List (Fin 29) := [1,7,11,14,20,23,27]
private noncomputable def box1139 : List (Fin 29) := [4,8,10,14,20,22,25]
private noncomputable def leaf185 : SignCertificate.Tree 29 := .leaf [(464,box8),(609,box1126),(29,box1127),(522,box1119),(145,box1128),(29,box262),(58,box1129),(58,box1130),(87,box1131),(174,box1132),(29,box1133),(29,box1134),(145,box1135),(58,box1136),(29,box1137),(29,box1138),(29,box1139)] [] 609
private theorem checked185 : leaf185.checkCount tally 6 376740 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 28 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1140 : List (Fin 29) := [1,2,6,12,16,23,28]
private noncomputable def pos186 := box1140 :: pos184
private noncomputable def neg186 := box1140 :: neg181
private noncomputable def mask186 := fullMask 1 box1140 ||| mask184
private theorem eq186 : fullUnion 1 pos186 = mask186 := congrArg (fun a => fullMask 1 box1140 ||| a) eq184
private noncomputable def box1141 : List (Fin 29) := [5,7,10,14,19,22,25]
private noncomputable def box1142 : List (Fin 29) := [4,7,10,13,19,22,26]
private noncomputable def box1143 : List (Fin 29) := [3,7,9,15,20,24,25]
private noncomputable def box1144 : List (Fin 29) := [3,8,9,13,18,24,26]
private noncomputable def box1145 : List (Fin 29) := [5,9,14,15,19,20,24]
private noncomputable def box1146 : List (Fin 29) := [5,8,10,14,19,20,26]
private noncomputable def box1147 : List (Fin 29) := [5,8,11,15,17,20,26]
private noncomputable def box1148 : List (Fin 29) := [5,9,11,15,18,20,25]
private noncomputable def box1149 : List (Fin 29) := [5,8,11,13,18,22,25]
private noncomputable def box1150 : List (Fin 29) := [4,8,9,13,19,22,26]
private noncomputable def box1151 : List (Fin 29) := [3,7,13,15,17,21,26]
private noncomputable def box1152 : List (Fin 29) := [7,8,12,15,17,20,25]
private noncomputable def leaf187 : SignCertificate.Tree 29 := .leaf [(116,box1119),(58,box1141),(29,box1142),(203,box1140),(58,box1143),(29,box1144),(29,box1145),(29,box1146),(29,box1147),(87,box9),(29,box1148),(29,box1149),(58,box1150),(29,box1151),(29,box1152)] [] 203
private theorem checked187 : leaf187.checkCount tally 6 376740 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 28 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1153 : List (Fin 29) := [4,7,10,14,17,19,22]
private noncomputable def pos188 := box1153 :: pos186
private noncomputable def neg188 := box1153 :: neg181
private noncomputable def mask188 := fullMask 1 box1153 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1153 ||| a) eq186
private noncomputable def box1154 : List (Fin 29) := [1,9,12,13,16,24,28]
private noncomputable def box1155 : List (Fin 29) := [2,7,12,15,18,24,25]
private noncomputable def box1156 : List (Fin 29) := [2,5,8,12,18,25,28]
private noncomputable def box1157 : List (Fin 29) := [1,8,11,16,22,24,25]
private noncomputable def box1158 : List (Fin 29) := [4,5,12,16,18,24,25]
private noncomputable def box1159 : List (Fin 29) := [5,9,12,13,16,24,25]
private noncomputable def leaf189 : SignCertificate.Tree 29 := .leaf [(116,box8),(290,box1153),(203,box719),(58,box1154),(58,box1155),(29,box1156),(29,box1157),(29,box1158),(29,box1159)] [] 203
private theorem checked189 : leaf189.checkCount tally 6 376740 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 28 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1160 : List (Fin 29) := [1,7,9,14,16,22,25]
private noncomputable def pos190 := box1160 :: pos188
private noncomputable def neg190 := box1160 :: neg181
private noncomputable def mask190 := fullMask 1 box1160 ||| mask188
private theorem eq190 : fullUnion 1 pos190 = mask190 := congrArg (fun a => fullMask 1 box1160 ||| a) eq188
private noncomputable def box1161 : List (Fin 29) := [3,6,12,16,20,23,24]
private noncomputable def box1162 : List (Fin 29) := [3,6,8,13,18,21,28]
private noncomputable def box1163 : List (Fin 29) := [3,4,10,15,20,24,26]
private noncomputable def box1164 : List (Fin 29) := [2,5,10,15,20,23,26]
private noncomputable def box1165 : List (Fin 29) := [3,5,8,13,19,23,27]
private noncomputable def box1166 : List (Fin 29) := [4,5,8,15,19,24,26]
private noncomputable def box1167 : List (Fin 29) := [4,6,10,13,17,24,26]
private noncomputable def box1168 : List (Fin 29) := [3,8,11,12,17,24,26]
private noncomputable def box1169 : List (Fin 29) := [4,8,11,12,20,21,26]
private noncomputable def box1170 : List (Fin 29) := [6,8,12,15,18,21,24]
private noncomputable def box1171 : List (Fin 29) := [2,6,8,15,20,24,26]
private noncomputable def box1172 : List (Fin 29) := [4,6,10,12,18,24,26]
private noncomputable def box1173 : List (Fin 29) := [3,6,8,12,17,23,28]
private noncomputable def box1174 : List (Fin 29) := [2,6,11,13,17,21,28]
private noncomputable def box1175 : List (Fin 29) := [3,5,12,13,19,20,28]
private noncomputable def leaf191 : SignCertificate.Tree 29 := .leaf [(1015,box8),(2436,box1160),(1305,box1119),(116,box719),(87,box1161),(87,box1162),(116,box990),(29,box1163),(435,box1164),(1015,box1165),(174,box1166),(58,box1167),(348,box1168),(87,box1169),(261,box1170),(406,box1171),(783,box1172),(58,box1173),(580,box1174),(696,box1175)] [] 2436
private theorem checked191 : leaf191.checkCount tally 6 376740 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 28 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf191 thresholdOK eq188 checked191
private noncomputable def box1176 : List (Fin 29) := [4,8,10,13,16,19,24]
private noncomputable def pos192 := box1176 :: pos190
private noncomputable def neg192 := box1176 :: neg181
private noncomputable def mask192 : Nat := unionDigits% 29 1 1 mask175 [1,5,12,15,17,19,24] [4,7,10,13,16,20,22] [4,7,10,13,16,20,24] [3,5,7,10,13,24,26] [1,2,6,12,16,23,28] [4,7,10,14,17,19,22] [1,7,9,14,16,22,25] [4,8,10,13,16,19,24]
private theorem cached192 : fullMask 1 box1176 ||| mask190 = mask192 := by decide +kernel
private theorem eq192 : fullUnion 1 pos192 = mask192 := (congrArg (fun a => fullMask 1 box1176 ||| a) eq190).trans cached192
private noncomputable def box1177 : List (Fin 29) := [2,5,7,12,18,25,28]
private noncomputable def box1178 : List (Fin 29) := [2,6,12,14,21,23,25]
private noncomputable def box1179 : List (Fin 29) := [3,7,12,15,18,22,25]
private noncomputable def box1180 : List (Fin 29) := [4,7,12,15,17,22,25]
private noncomputable def box1181 : List (Fin 29) := [1,7,13,14,20,23,26]
private noncomputable def box1182 : List (Fin 29) := [5,6,9,14,18,22,26]
private noncomputable def box1183 : List (Fin 29) := [1,7,12,13,18,22,28]
private noncomputable def leaf193 : SignCertificate.Tree 29 := .leaf [(145,box8),(232,box1176),(145,box719),(58,box1119),(29,box1177),(29,box1178),(58,box1179),(58,box1180),(29,box1181),(29,box1182),(29,box1183)] [] 203
private theorem checked193 : leaf193.checkCount tally 6 376740 mask190 pos190 neg192 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 28 6 pos190 neg192 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf193 thresholdOK eq190 checked193
private noncomputable def box1184 : List (Fin 29) := [3,5,8,12,16,21,26]
private noncomputable def pos194 := box1184 :: pos192
private noncomputable def neg194 := box1184 :: neg181
private noncomputable def mask194 := fullMask 1 box1184 ||| mask192
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1184 ||| a) eq192
private noncomputable def box1185 : List (Fin 29) := [1,6,13,14,17,24,27]
private noncomputable def box1186 : List (Fin 29) := [1,7,9,14,18,25,27]
private noncomputable def box1187 : List (Fin 29) := [6,7,11,16,18,20,25]
private noncomputable def box1188 : List (Fin 29) := [5,7,10,13,20,22,25]
private noncomputable def box1189 : List (Fin 29) := [1,7,11,14,17,22,28]
private noncomputable def box1190 : List (Fin 29) := [7,10,13,14,17,20,24]
private noncomputable def box1191 : List (Fin 29) := [4,6,10,14,19,23,25]
private noncomputable def box1192 : List (Fin 29) := [1,7,11,13,18,24,27]
private noncomputable def box1193 : List (Fin 29) := [2,9,11,14,20,22,25]
private noncomputable def leaf195 : SignCertificate.Tree 29 := .leaf [(377,box8),(406,box1184),(58,box1185),(29,box1186),(29,box637),(29,box1187),(203,box1119),(116,box1188),(29,box1189),(87,box1190),(174,box1191),(116,box1192),(29,box1193)] [] 406
private theorem checked195 : leaf195.checkCount tally 6 376740 mask192 pos192 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 28 6 pos192 neg194 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf195 thresholdOK eq192 checked195
private noncomputable def box1194 : List (Fin 29) := [1,2,7,15,18,20,28]
private noncomputable def pos196 := box1194 :: pos194
private noncomputable def neg196 := box1194 :: neg181
private noncomputable def mask196 := fullMask 1 box1194 ||| mask194
private theorem eq196 : fullUnion 1 pos196 = mask196 := congrArg (fun a => fullMask 1 box1194 ||| a) eq194
private noncomputable def box1195 : List (Fin 29) := [5,7,8,12,18,24,26]
private noncomputable def box1196 : List (Fin 29) := [8,9,11,14,16,22,24]
private noncomputable def box1197 : List (Fin 29) := [4,9,10,12,14,23,27]
private noncomputable def box1198 : List (Fin 29) := [7,8,10,13,17,22,25]
private noncomputable def box1199 : List (Fin 29) := [7,10,13,16,17,19,23]
private noncomputable def box1200 : List (Fin 29) := [1,8,12,16,19,23,25]
private noncomputable def box1201 : List (Fin 29) := [1,10,13,16,19,23,24]
private noncomputable def box1202 : List (Fin 29) := [4,8,12,14,16,23,25]
private noncomputable def box1203 : List (Fin 29) := [4,9,13,14,17,22,24]
private noncomputable def box1204 : List (Fin 29) := [4,9,10,13,17,24,25]
private noncomputable def box1205 : List (Fin 29) := [4,7,12,16,19,22,23]
private noncomputable def box1206 : List (Fin 29) := [5,8,10,13,18,22,25]
private noncomputable def box1207 : List (Fin 29) := [6,8,12,13,19,21,24]
private noncomputable def box1208 : List (Fin 29) := [6,10,12,13,19,20,24]
private noncomputable def box1209 : List (Fin 29) := [5,6,9,13,19,24,25]
private noncomputable def box1210 : List (Fin 29) := [5,9,10,12,16,20,27]
private noncomputable def box1211 : List (Fin 29) := [5,8,10,12,17,22,26]
private noncomputable def box1212 : List (Fin 29) := [6,10,12,14,17,21,23]
private noncomputable def box1213 : List (Fin 29) := [3,5,10,16,19,23,25]
private noncomputable def leaf197 : SignCertificate.Tree 29 := .leaf [(232,box8),(58,box1195),(232,box1196),(1798,box1194),(1479,box719),(87,box1197),(29,box1198),(319,box1119),(29,box1199),(87,box1200),(145,box1201),(725,box1202),(928,box1203),(174,box1204),(116,box1205),(232,box1206),(174,box1207),(87,box1208),(232,box1209),(145,box1210),(493,box1211),(58,box1212),(551,box1213)] [] 2030
private theorem checked197 : leaf197.checkCount tally 6 376740 mask194 pos194 neg196 := by decide +kernel
private theorem ok197 : SignCertificate.Excludes 28 6 pos194 neg196 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf197 thresholdOK eq194 checked197
private noncomputable def box1214 : List (Fin 29) := [4,5,8,10,17,20,27]
private noncomputable def pos198 := box1214 :: pos196
private noncomputable def neg198 := box1214 :: neg181
private noncomputable def mask198 := fullMask 1 box1214 ||| mask196
private theorem eq198 : fullUnion 1 pos198 = mask198 := congrArg (fun a => fullMask 1 box1214 ||| a) eq196
private noncomputable def box1215 : List (Fin 29) := [3,7,13,15,18,22,24]
private noncomputable def box1216 : List (Fin 29) := [1,8,12,16,18,24,25]
private noncomputable def box1217 : List (Fin 29) := [1,7,12,14,16,22,28]
private noncomputable def box1218 : List (Fin 29) := [1,7,11,13,19,24,26]
private noncomputable def box1219 : List (Fin 29) := [3,9,12,14,17,21,25]
private noncomputable def box1220 : List (Fin 29) := [2,6,12,14,18,24,25]
private noncomputable def box1221 : List (Fin 29) := [1,6,9,14,21,24,26]
private noncomputable def box1222 : List (Fin 29) := [1,7,13,16,18,22,26]
private noncomputable def box1223 : List (Fin 29) := [3,6,12,14,16,23,26]
private noncomputable def box1224 : List (Fin 29) := [3,6,13,16,19,21,24]
private noncomputable def box1225 : List (Fin 29) := [1,6,12,16,20,23,25]
private noncomputable def box1226 : List (Fin 29) := [4,6,12,16,19,21,24]
private noncomputable def box1227 : List (Fin 29) := [4,7,11,14,16,22,26]
private noncomputable def box1228 : List (Fin 29) := [3,7,11,14,21,22,24]
private noncomputable def box1229 : List (Fin 29) := [1,8,12,14,16,21,28]
private noncomputable def box1230 : List (Fin 29) := [1,5,13,15,21,24,25]
private noncomputable def box1231 : List (Fin 29) := [5,7,12,13,18,21,25]
private noncomputable def box1232 : List (Fin 29) := [5,11,13,14,16,21,24]
private noncomputable def box1233 : List (Fin 29) := [1,6,12,15,20,24,25]
private noncomputable def box1234 : List (Fin 29) := [1,6,11,16,18,24,26]
private noncomputable def box1235 : List (Fin 29) := [3,10,11,14,18,22,24]
private noncomputable def box1236 : List (Fin 29) := [3,6,11,13,21,22,25]
private noncomputable def box1237 : List (Fin 29) := [3,7,10,11,16,21,28]
private noncomputable def leaf199 : SignCertificate.Tree 29 := .leaf [(1595,box8),(290,box1215),(174,box1216),(435,box719),(1682,box1214),(116,box1217),(377,box1218),(348,box1219),(435,box1220),(116,box1221),(580,box1222),(145,box1223),(29,box1224),(290,box1225),(29,box1226),(319,box1227),(58,box1228),(174,box1229),(58,box1230),(232,box1231),(58,box1232),(87,box1233),(58,box1234),(261,box1235),(406,box1236),(58,box1237)] [] 2030
private theorem checked199 : leaf199.checkCount tally 6 376740 mask196 pos196 neg198 := by decide +kernel
private theorem ok199 : SignCertificate.Excludes 28 6 pos196 neg198 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf199 thresholdOK eq196 checked199
private noncomputable def box1238 : List (Fin 29) := [1,10,12,15,19,22,24]
private noncomputable def box1239 : List (Fin 29) := [2,10,13,14,16,20,26]
private noncomputable def box1240 : List (Fin 29) := [4,7,9,12,15,20,28]
private noncomputable def box1241 : List (Fin 29) := [2,7,10,12,20,23,25]
private noncomputable def box1242 : List (Fin 29) := [4,6,8,13,19,23,25]
private noncomputable def box1243 : List (Fin 29) := [2,6,10,15,20,23,24]
private noncomputable def box1244 : List (Fin 29) := [1,5,9,14,20,24,26]
private noncomputable def box1245 : List (Fin 29) := [3,6,11,15,16,22,26]
private noncomputable def box1246 : List (Fin 29) := [3,6,10,14,18,21,26]
private noncomputable def box1247 : List (Fin 29) := [2,6,8,14,16,22,28]
private noncomputable def box1248 : List (Fin 29) := [2,7,12,13,17,22,26]
private noncomputable def box1249 : List (Fin 29) := [3,7,10,13,17,22,26]
private noncomputable def box1250 : List (Fin 29) := [3,8,12,14,17,21,25]
private noncomputable def box1251 : List (Fin 29) := [5,8,11,16,17,20,24]
private noncomputable def box1252 : List (Fin 29) := [3,6,12,16,17,21,25]
private noncomputable def box1253 : List (Fin 29) := [5,8,12,13,16,21,25]
private noncomputable def box1254 : List (Fin 29) := [7,10,11,14,16,18,25]
private noncomputable def box1255 : List (Fin 29) := [1,5,10,14,18,23,27]
private noncomputable def box1256 : List (Fin 29) := [1,7,13,16,20,22,24]
private noncomputable def box1257 : List (Fin 29) := [1,7,11,16,20,22,25]
private noncomputable def box1258 : List (Fin 29) := [2,4,8,12,17,24,28]
private noncomputable def box1259 : List (Fin 29) := [1,5,8,13,19,24,27]
private noncomputable def box1260 : List (Fin 29) := [2,5,11,15,19,22,25]
private noncomputable def box1261 : List (Fin 29) := [2,7,12,16,18,22,24]
private noncomputable def box1262 : List (Fin 29) := [3,8,10,13,18,22,25]
private noncomputable def leaf200 : SignCertificate.Tree 29 := .leaf [(1131,box1238),(812,box1239),(5655,box1119),(6061,box1240),(319,box1241),(4698,box1242),(522,box1243),(5655,box1244),(8178,box8),(1131,box1245),(5046,box719),(1827,box1246),(2175,box1247),(348,box1248),(4060,box1249),(1276,box1250),(1595,box1251),(3480,box1252),(1595,box1253),(1972,box1254),(5162,box1255),(2291,box1256),(1624,box1257),(2465,box1258),(3016,box1259),(1856,box1260),(2204,box1261),(2059,box1262)] [] 18879
private theorem checked200 : leaf200.checkCount tally 6 376740 mask198 pos198 neg181 := by decide +kernel
private theorem ok200 : SignCertificate.Excludes 28 6 pos198 neg181 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf200 thresholdOK eq198 checked200
private theorem ok198 : SignCertificate.Excludes 28 6 pos196 neg181 := SignCertificate.splitExcludes box1214 (by decide) ok200 ok199
private theorem ok196 : SignCertificate.Excludes 28 6 pos194 neg181 := SignCertificate.splitExcludes box1194 (by decide) ok198 ok197
private theorem ok194 : SignCertificate.Excludes 28 6 pos192 neg181 := SignCertificate.splitExcludes box1184 (by decide) ok196 ok195
private theorem ok192 : SignCertificate.Excludes 28 6 pos190 neg181 := SignCertificate.splitExcludes box1176 (by decide) ok194 ok193
private theorem ok190 : SignCertificate.Excludes 28 6 pos188 neg181 := SignCertificate.splitExcludes box1160 (by decide) ok192 ok191
private theorem ok188 : SignCertificate.Excludes 28 6 pos186 neg181 := SignCertificate.splitExcludes box1153 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 28 6 pos184 neg181 := SignCertificate.splitExcludes box1140 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 28 6 pos182 neg181 := SignCertificate.splitExcludes box1126 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 28 6 pos179 neg181 := SignCertificate.splitExcludes box1120 (by decide) ok184 ok183
private noncomputable def box1263 : List (Fin 29) := [0,7,11,16,17,20,27]
private noncomputable def pos201 := box1263 :: pos181
private noncomputable def neg201 := box1263 :: neg114
private noncomputable def mask201 := fullMask 1 box1263 ||| mask181
private theorem eq201 : fullUnion 1 pos201 = mask201 := congrArg (fun a => fullMask 1 box1263 ||| a) eq181
private noncomputable def box1264 : List (Fin 29) := [4,5,10,13,18,21,24]
private noncomputable def pos202 := box1264 :: pos181
private noncomputable def neg202 := box1264 :: neg201
private noncomputable def mask202 := fullMask 1 box1264 ||| mask181
private theorem eq202 : fullUnion 1 pos202 = mask202 := congrArg (fun a => fullMask 1 box1264 ||| a) eq181
private noncomputable def box1265 : List (Fin 29) := [3,9,12,14,18,22,25]
private noncomputable def box1266 : List (Fin 29) := [4,6,8,14,19,24,26]
private noncomputable def box1267 : List (Fin 29) := [3,7,8,15,18,25,26]
private noncomputable def box1268 : List (Fin 29) := [3,7,11,14,18,22,26]
private noncomputable def box1269 : List (Fin 29) := [4,8,12,14,17,22,25]
private noncomputable def leaf203 : SignCertificate.Tree 29 := .leaf [(203,box8),(29,box1265),(174,box1263),(29,box1266),(203,box1264),(29,box1267),(29,box1268),(116,box719),(116,box1269)] [(87,box1119)] 203
private theorem checked203 : leaf203.checkCount tally 6 376740 mask181 pos181 neg202 := by decide +kernel
private theorem ok203 : SignCertificate.Excludes 28 6 pos181 neg202 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf203 thresholdOK eq181 checked203
private noncomputable def box1270 : List (Fin 29) := [4,6,8,12,16,18,26]
private noncomputable def pos204 := box1270 :: pos202
private noncomputable def neg204 := box1270 :: neg201
private noncomputable def mask204 := fullMask 1 box1270 ||| mask202
private theorem eq204 : fullUnion 1 pos204 = mask204 := congrArg (fun a => fullMask 1 box1270 ||| a) eq202
private noncomputable def box1271 : List (Fin 29) := [2,5,8,14,21,23,27]
private noncomputable def box1272 : List (Fin 29) := [1,5,12,16,22,24,26]
private noncomputable def box1273 : List (Fin 29) := [1,5,13,16,19,22,28]
private noncomputable def box1274 : List (Fin 29) := [3,7,10,13,21,24,25]
private noncomputable def box1275 : List (Fin 29) := [2,12,13,16,19,22,24]
private noncomputable def box1276 : List (Fin 29) := [1,9,13,18,21,22,25]
private noncomputable def box1277 : List (Fin 29) := [1,7,11,15,21,22,27]
private noncomputable def box1278 : List (Fin 29) := [5,8,14,15,17,22,24]
private noncomputable def box1279 : List (Fin 29) := [6,10,13,14,17,21,24]
private noncomputable def box1280 : List (Fin 29) := [7,10,11,14,17,22,24]
private noncomputable def box1281 : List (Fin 29) := [4,7,12,16,17,22,25]
private noncomputable def box1282 : List (Fin 29) := [5,9,11,14,16,22,25]
private noncomputable def box1283 : List (Fin 29) := [3,7,13,14,19,22,25]
private noncomputable def box1284 : List (Fin 29) := [3,5,10,16,21,24,25]
private noncomputable def box1285 : List (Fin 29) := [5,10,13,15,19,21,23]
private noncomputable def box1286 : List (Fin 29) := [3,5,11,17,20,23,25]
private noncomputable def leaf205 : SignCertificate.Tree 29 := .leaf [(232,box1271),(116,box1272),(841,box1273),(9512,box8),(667,box1274),(609,box1275),(10237,box1270),(116,box1276),(145,box1277),(7395,box9),(2581,box1263),(203,box1278),(116,box1279),(58,box1280),(348,box1281),(1363,box1282),(986,box1283),(5568,box966),(1189,box1284),(493,box1285),(116,box1286)] [] 10353
private theorem checked205 : leaf205.checkCount tally 6 376740 mask202 pos202 neg204 := by decide +kernel
private theorem ok205 : SignCertificate.Excludes 28 6 pos202 neg204 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf205 thresholdOK eq202 checked205
private noncomputable def box1287 : List (Fin 29) := [1,4,10,17,18,21,25]
private noncomputable def pos206 := box1287 :: pos204
private noncomputable def neg206 := box1287 :: neg201
private noncomputable def mask206 := fullMask 1 box1287 ||| mask204
private theorem eq206 : fullUnion 1 pos206 = mask206 := congrArg (fun a => fullMask 1 box1287 ||| a) eq204
private noncomputable def box1288 : List (Fin 29) := [5,7,8,13,17,22,27]
private noncomputable def box1289 : List (Fin 29) := [4,6,11,14,18,20,27]
private noncomputable def box1290 : List (Fin 29) := [2,6,10,13,19,24,26]
private noncomputable def box1291 : List (Fin 29) := [4,7,11,12,14,22,28]
private noncomputable def box1292 : List (Fin 29) := [5,7,12,14,19,22,24]
private noncomputable def box1293 : List (Fin 29) := [3,5,11,13,16,22,28]
private noncomputable def box1294 : List (Fin 29) := [5,7,9,13,16,20,28]
private noncomputable def box1295 : List (Fin 29) := [3,4,8,12,18,24,28]
private noncomputable def box1296 : List (Fin 29) := [4,10,13,15,18,20,24]
private noncomputable def box1297 : List (Fin 29) := [4,6,9,13,16,23,27]
private noncomputable def box1298 : List (Fin 29) := [3,5,9,13,18,23,27]
private noncomputable def box1299 : List (Fin 29) := [5,8,12,15,18,21,24]
private noncomputable def box1300 : List (Fin 29) := [5,8,11,14,15,20,27]
private noncomputable def box1301 : List (Fin 29) := [3,8,13,14,15,21,27]
private noncomputable def box1302 : List (Fin 29) := [3,6,12,14,18,22,26]
private noncomputable def box1303 : List (Fin 29) := [2,7,12,14,18,22,26]
private noncomputable def box1304 : List (Fin 29) := [4,8,12,13,15,23,26]
private noncomputable def box1305 : List (Fin 29) := [4,8,12,14,19,22,24]
private noncomputable def box1306 : List (Fin 29) := [5,8,12,14,18,22,24]
private noncomputable def leaf207 : SignCertificate.Tree 29 := .leaf [(4785,box8),(725,box1288),(145,box1289),(4321,box1263),(8207,box1287),(1479,box1290),(319,box1291),(1102,box1292),(1102,box1293),(493,box1294),(4147,box719),(812,box1295),(319,box1296),(1595,box1297),(638,box1298),(232,box1299),(1015,box1300),(667,box1301),(145,box1302),(551,box1303),(493,box1304),(1363,box1305),(2204,box1306)] [(5742,box1119)] 7511
private theorem checked207 : leaf207.checkCount tally 6 376740 mask204 pos204 neg206 := by decide +kernel
private theorem ok207 : SignCertificate.Excludes 28 6 pos204 neg206 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf207 thresholdOK eq204 checked207
private noncomputable def box1307 : List (Fin 29) := [4,7,10,14,16,18,25]
private noncomputable def pos208 := box1307 :: pos206
private noncomputable def neg208 := box1307 :: neg201
private noncomputable def mask208 := fullMask 1 box1307 ||| mask206
private theorem eq208 : fullUnion 1 pos208 = mask208 := congrArg (fun a => fullMask 1 box1307 ||| a) eq206
private noncomputable def box1308 : List (Fin 29) := [6,8,13,15,17,20,24]
private noncomputable def box1309 : List (Fin 29) := [2,8,13,16,19,22,24]
private noncomputable def box1310 : List (Fin 29) := [1,5,12,16,21,22,27]
private noncomputable def box1311 : List (Fin 29) := [5,9,12,16,17,20,24]
private noncomputable def box1312 : List (Fin 29) := [5,8,12,13,19,22,24]
private noncomputable def leaf209 : SignCertificate.Tree 29 := .leaf [(29,box1025),(203,box1307),(174,box719),(203,box8),(29,box1308),(29,box1309),(29,box1310),(29,box1311),(116,box1312)] [] 203
private theorem checked209 : leaf209.checkCount tally 6 376740 mask206 pos206 neg208 := by decide +kernel
private theorem ok209 : SignCertificate.Excludes 28 6 pos206 neg208 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf209 thresholdOK eq206 checked209
private noncomputable def box1313 : List (Fin 29) := [2,5,7,10,14,22,28]
private noncomputable def pos210 := box1313 :: pos208
private noncomputable def neg210 := box1313 :: neg201
private noncomputable def mask210 : Nat := unionDigits% 29 1 1 mask175 [1,5,12,15,17,19,24] [4,7,10,13,16,20,22] [0,4,11,17,18,21,27] [4,5,10,13,18,21,24] [4,6,8,12,16,18,26] [1,4,10,17,18,21,25] [4,7,10,14,16,18,25] [2,5,7,10,14,22,28]
private theorem cached210 : fullMask 1 box1313 ||| mask208 = mask210 := by decide +kernel
private theorem eq210 : fullUnion 1 pos210 = mask210 := (congrArg (fun a => fullMask 1 box1313 ||| a) eq208).trans cached210
private noncomputable def box1314 : List (Fin 29) := [1,4,11,15,19,24,27]
private noncomputable def box1315 : List (Fin 29) := [5,7,9,13,18,24,25]
private noncomputable def box1316 : List (Fin 29) := [1,6,13,16,18,23,26]
private noncomputable def box1317 : List (Fin 29) := [1,8,12,14,18,23,26]
private noncomputable def box1318 : List (Fin 29) := [3,8,13,15,17,21,25]
private noncomputable def box1319 : List (Fin 29) := [4,9,12,14,19,22,23]
private noncomputable def box1320 : List (Fin 29) := [4,8,12,15,18,20,25]
private noncomputable def box1321 : List (Fin 29) := [1,6,12,18,20,23,25]
private noncomputable def box1322 : List (Fin 29) := [4,9,13,16,17,20,24]
private noncomputable def box1323 : List (Fin 29) := [4,9,14,17,18,20,23]
private noncomputable def box1324 : List (Fin 29) := [1,6,10,15,19,24,26]
private noncomputable def box1325 : List (Fin 29) := [1,8,11,17,19,23,25]
private noncomputable def box1326 : List (Fin 29) := [5,9,12,15,18,21,23]
private noncomputable def box1327 : List (Fin 29) := [4,8,11,15,18,22,24]
private noncomputable def box1328 : List (Fin 29) := [1,5,10,13,19,24,27]
private noncomputable def box1329 : List (Fin 29) := [3,9,12,14,18,21,25]
private noncomputable def box1330 : List (Fin 29) := [3,9,12,15,18,20,25]
private noncomputable def box1331 : List (Fin 29) := [1,9,12,17,19,22,25]
private noncomputable def box1332 : List (Fin 29) := [3,8,13,16,18,21,24]
private noncomputable def leaf211 : SignCertificate.Tree 29 := .leaf [(116,box1314),(203,box8),(58,box1315),(812,box1313),(116,box1200),(174,box1316),(58,box1317),(116,box1318),(145,box1263),(667,box719),(87,box1319),(290,box1320),(58,box1321),(435,box1322),(29,box1323),(116,box1324),(232,box1325),(58,box1326),(58,box1327),(87,box1328),(29,box1329),(58,box1330),(58,box1331),(145,box1332)] [] 1015
private theorem checked211 : leaf211.checkCount tally 6 376740 mask208 pos208 neg210 := by decide +kernel
private theorem ok211 : SignCertificate.Excludes 28 6 pos208 neg210 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf211 thresholdOK eq208 checked211
private noncomputable def box1333 : List (Fin 29) := [1,9,12,14,19,22,25]
private noncomputable def box1334 : List (Fin 29) := [1,9,11,16,21,22,24]
private noncomputable def box1335 : List (Fin 29) := [3,4,8,12,17,23,28]
private noncomputable def box1336 : List (Fin 29) := [3,4,8,13,20,24,26]
private noncomputable def box1337 : List (Fin 29) := [1,9,10,14,17,23,26]
private noncomputable def box1338 : List (Fin 29) := [1,6,9,15,18,24,26]
private noncomputable def box1339 : List (Fin 29) := [5,8,10,13,18,21,25]
private noncomputable def box1340 : List (Fin 29) := [2,5,10,14,20,23,25]
private noncomputable def box1341 : List (Fin 29) := [5,8,12,14,15,21,25]
private noncomputable def box1342 : List (Fin 29) := [5,8,10,15,16,21,25]
private noncomputable def box1343 : List (Fin 29) := [1,6,13,14,17,22,27]
private noncomputable def box1344 : List (Fin 29) := [4,6,10,13,17,22,26]
private noncomputable def box1345 : List (Fin 29) := [4,8,11,14,17,22,24]
private noncomputable def box1346 : List (Fin 29) := [4,6,8,12,16,21,28]
private noncomputable def box1347 : List (Fin 29) := [3,8,12,16,18,20,24]
private noncomputable def box1348 : List (Fin 29) := [3,6,10,12,16,22,27]
private noncomputable def box1349 : List (Fin 29) := [1,5,10,14,19,24,26]
private noncomputable def box1350 : List (Fin 29) := [1,5,7,13,18,24,28]
private noncomputable def box1351 : List (Fin 29) := [4,7,9,13,19,22,25]
private noncomputable def box1352 : List (Fin 29) := [2,7,12,15,17,22,25]
private noncomputable def box1353 : List (Fin 29) := [1,4,7,15,19,25,27]
private noncomputable def box1354 : List (Fin 29) := [4,7,9,15,19,21,25]
private noncomputable def box1355 : List (Fin 29) := [4,9,13,15,18,21,22]
private noncomputable def box1356 : List (Fin 29) := [3,7,11,13,18,22,25]
private noncomputable def leaf212 : SignCertificate.Tree 29 := .leaf [(1363,box1333),(58,box1334),(1972,box1335),(1479,box1336),(5394,box1263),(3625,box719),(58,box1337),(1421,box231),(1015,box1338),(1972,box1339),(3683,box1340),(203,box1341),(5249,box8),(116,box1342),(1015,box1343),(319,box1344),(1595,box1345),(3219,box1346),(1827,box1347),(1769,box1348),(4466,box1349),(1943,box1350),(29,box1351),(2030,box1352),(580,box1353),(696,box1354),(2494,box1355),(1711,box1356)] [] 12383
private theorem checked212 : leaf212.checkCount tally 6 376740 mask210 pos210 neg201 := by decide +kernel
private theorem ok212 : SignCertificate.Excludes 28 6 pos210 neg201 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf212 thresholdOK eq210 checked212
private theorem ok210 : SignCertificate.Excludes 28 6 pos208 neg201 := SignCertificate.splitExcludes box1313 (by decide) ok212 ok211
private theorem ok208 : SignCertificate.Excludes 28 6 pos206 neg201 := SignCertificate.splitExcludes box1307 (by decide) ok210 ok209
private theorem ok206 : SignCertificate.Excludes 28 6 pos204 neg201 := SignCertificate.splitExcludes box1287 (by decide) ok208 ok207
private theorem ok204 : SignCertificate.Excludes 28 6 pos202 neg201 := SignCertificate.splitExcludes box1270 (by decide) ok206 ok205
private theorem ok202 : SignCertificate.Excludes 28 6 pos181 neg201 := SignCertificate.splitExcludes box1264 (by decide) ok204 ok203
private noncomputable def box1357 : List (Fin 29) := [1,3,7,13,18,23,25]
private noncomputable def pos213 := box1357 :: pos201
private noncomputable def neg213 := box1357 :: neg114
private noncomputable def mask213 := fullMask 1 box1357 ||| mask201
private theorem eq213 : fullUnion 1 pos213 = mask213 := congrArg (fun a => fullMask 1 box1357 ||| a) eq201
private noncomputable def box1358 : List (Fin 29) := [5,10,12,16,19,20,24]
private noncomputable def box1359 : List (Fin 29) := [8,12,16,17,20,21,22]
private noncomputable def box1360 : List (Fin 29) := [4,6,10,14,17,21,27]
private noncomputable def box1361 : List (Fin 29) := [5,6,9,14,17,20,28]
private noncomputable def box1362 : List (Fin 29) := [2,10,12,15,17,22,26]
private noncomputable def box1363 : List (Fin 29) := [4,8,11,15,19,22,24]
private noncomputable def box1364 : List (Fin 29) := [2,9,11,15,20,21,26]
private noncomputable def box1365 : List (Fin 29) := [4,8,11,14,16,22,26]
private noncomputable def box1366 : List (Fin 29) := [5,8,12,13,16,20,27]
private noncomputable def box1367 : List (Fin 29) := [5,7,9,12,17,22,27]
private noncomputable def box1368 : List (Fin 29) := [2,6,10,12,20,22,28]
private noncomputable def box1369 : List (Fin 29) := [5,8,10,12,16,20,28]
private noncomputable def leaf214 : SignCertificate.Tree 29 := .leaf [(261,box8),(116,box1358),(406,box1357),(145,box719),(58,box1359),(174,box1360),(58,box1361),(58,box1362),(29,box1363),(29,box1364),(29,box319),(145,box1365),(29,box1366),(58,box1367),(29,box1368),(58,box1369)] [] 406
private theorem checked214 : leaf214.checkCount tally 6 376740 mask201 pos201 neg213 := by decide +kernel
private theorem ok214 : SignCertificate.Excludes 28 6 pos201 neg213 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf214 thresholdOK eq201 checked214
private noncomputable def box1370 : List (Fin 29) := [5,7,10,14,17,18,22]
private noncomputable def pos215 := box1370 :: pos213
private noncomputable def neg215 := box1370 :: neg114
private noncomputable def mask215 := fullMask 1 box1370 ||| mask213
private theorem eq215 : fullUnion 1 pos215 = mask215 := congrArg (fun a => fullMask 1 box1370 ||| a) eq213
private noncomputable def box1371 : List (Fin 29) := [4,8,10,13,19,23,25]
private noncomputable def box1372 : List (Fin 29) := [4,8,13,14,16,23,25]
private noncomputable def box1373 : List (Fin 29) := [6,8,12,13,16,23,25]
private noncomputable def box1374 : List (Fin 29) := [4,8,12,15,19,20,25]
private noncomputable def leaf216 : SignCertificate.Tree 29 := .leaf [(116,box1371),(203,box8),(203,box1370),(29,box9),(174,box719),(29,box866),(29,box1372),(29,box1373),(29,box1374)] [] 203
private theorem checked216 : leaf216.checkCount tally 6 376740 mask213 pos213 neg215 := by decide +kernel
private theorem ok216 : SignCertificate.Excludes 28 6 pos213 neg215 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf216 thresholdOK eq213 checked216
private noncomputable def box1375 : List (Fin 29) := [1,3,7,12,15,20,28]
private noncomputable def pos217 := box1375 :: pos215
private noncomputable def neg217 := box1375 :: neg114
private noncomputable def mask217 := fullMask 1 box1375 ||| mask215
private theorem eq217 : fullUnion 1 pos217 = mask217 := congrArg (fun a => fullMask 1 box1375 ||| a) eq215
private noncomputable def box1376 : List (Fin 29) := [2,8,10,16,19,24,25]
private noncomputable def box1377 : List (Fin 29) := [4,6,10,16,18,23,25]
private noncomputable def box1378 : List (Fin 29) := [5,10,14,16,17,19,25]
private noncomputable def box1379 : List (Fin 29) := [5,9,13,14,17,22,24]
private noncomputable def box1380 : List (Fin 29) := [6,8,13,14,17,22,24]
private noncomputable def box1381 : List (Fin 29) := [2,8,12,16,19,22,25]
private noncomputable def box1382 : List (Fin 29) := [2,7,13,17,18,23,25]
private noncomputable def box1383 : List (Fin 29) := [2,6,12,14,18,24,26]
private noncomputable def box1384 : List (Fin 29) := [4,8,10,13,18,23,25]
private noncomputable def box1385 : List (Fin 29) := [5,6,9,16,18,24,25]
private noncomputable def box1386 : List (Fin 29) := [5,9,10,16,18,22,24]
private noncomputable def box1387 : List (Fin 29) := [5,6,11,14,18,23,25]
private noncomputable def leaf218 : SignCertificate.Tree 29 := .leaf [(145,box8),(406,box1375),(377,box719),(29,box1376),(29,box1377),(116,box1378),(145,box1379),(29,box9),(58,box1380),(116,box1381),(87,box1382),(29,box1383),(116,box1384),(29,box1385),(87,box1386),(29,box1387)] [(145,box758)] 406
private theorem checked218 : leaf218.checkCount tally 6 376740 mask215 pos215 neg217 := by decide +kernel
private theorem ok218 : SignCertificate.Excludes 28 6 pos215 neg217 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf218 thresholdOK eq215 checked218
private noncomputable def box1388 : List (Fin 29) := [1,8,10,16,18,20,24]
private noncomputable def pos219 := box1388 :: pos217
private noncomputable def neg219 := box1388 :: neg114
private noncomputable def mask219 : Nat := unionDigits% 29 1 1 mask175 [1,5,12,15,17,19,24] [4,7,10,13,16,20,22] [0,4,11,17,18,21,27] [0,7,11,16,17,20,27] [1,3,7,13,18,23,25] [5,7,10,14,17,18,22] [1,3,7,12,15,20,28] [1,8,10,16,18,20,24]
private theorem cached219 : fullMask 1 box1388 ||| mask217 = mask219 := by decide +kernel
private theorem eq219 : fullUnion 1 pos219 = mask219 := (congrArg (fun a => fullMask 1 box1388 ||| a) eq217).trans cached219
private noncomputable def box1389 : List (Fin 29) := [2,5,13,14,19,22,27]
private noncomputable def box1390 : List (Fin 29) := [2,5,12,15,18,25,26]
private noncomputable def box1391 : List (Fin 29) := [4,7,9,13,17,21,27]
private noncomputable def box1392 : List (Fin 29) := [5,6,12,13,18,23,25]
private noncomputable def box1393 : List (Fin 29) := [3,5,12,14,19,22,26]
private noncomputable def box1394 : List (Fin 29) := [4,5,11,15,17,20,28]
private noncomputable def box1395 : List (Fin 29) := [3,6,13,14,17,22,26]
private noncomputable def box1396 : List (Fin 29) := [4,7,12,14,17,22,25]
private noncomputable def box1397 : List (Fin 29) := [3,5,10,13,17,22,28]
private noncomputable def box1398 : List (Fin 29) := [4,5,10,13,15,23,28]
private noncomputable def leaf220 : SignCertificate.Tree 29 := .leaf [(29,box1389),(29,box1390),(261,box8),(145,box1391),(58,box1392),(435,box1388),(319,box719),(58,box1393),(29,box1394),(29,box1395),(290,box1396),(29,box1397),(87,box1398)] [(58,box1119),(29,box1263),(29,box4)] 406
private theorem checked220 : leaf220.checkCount tally 6 376740 mask217 pos217 neg219 := by decide +kernel
private theorem ok220 : SignCertificate.Excludes 28 6 pos217 neg219 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf220 thresholdOK eq217 checked220
private noncomputable def box1399 : List (Fin 29) := [3,6,7,10,14,17,27]
private noncomputable def pos221 := box1399 :: pos219
private noncomputable def neg221 := box1399 :: neg114
private noncomputable def mask221 := fullMask 1 box1399 ||| mask219
private theorem eq221 : fullUnion 1 pos221 = mask221 := congrArg (fun a => fullMask 1 box1399 ||| a) eq219
private noncomputable def box1400 : List (Fin 29) := [1,5,12,17,22,24,26]
private noncomputable def box1401 : List (Fin 29) := [1,10,13,18,19,24,25]
private noncomputable def box1402 : List (Fin 29) := [4,5,11,15,19,21,26]
private noncomputable def box1403 : List (Fin 29) := [4,5,10,16,21,22,25]
private noncomputable def box1404 : List (Fin 29) := [4,8,12,15,18,22,24]
private noncomputable def box1405 : List (Fin 29) := [1,8,11,16,20,24,26]
private noncomputable def box1406 : List (Fin 29) := [1,9,13,16,21,22,26]
private noncomputable def box1407 : List (Fin 29) := [4,7,12,13,20,21,25]
private noncomputable def box1408 : List (Fin 29) := [5,8,11,13,18,21,25]
private noncomputable def box1409 : List (Fin 29) := [4,5,13,16,18,22,25]
private noncomputable def leaf222 : SignCertificate.Tree 29 := .leaf [(87,box1400),(203,box8),(203,box1399),(29,box1401),(29,box1402),(29,box1403),(29,box1404),(58,box1405),(29,box1406),(87,box1407),(29,box1408),(29,box1409)] [] 203
private theorem checked222 : leaf222.checkCount tally 6 376740 mask219 pos219 neg221 := by decide +kernel
private theorem ok222 : SignCertificate.Excludes 28 6 pos219 neg221 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf222 thresholdOK eq219 checked222
private noncomputable def box1410 : List (Fin 29) := [1,6,10,12,17,21,27]
private noncomputable def pos223 := box1410 :: pos221
private noncomputable def neg223 := box1410 :: neg114
private noncomputable def mask223 := fullMask 1 box1410 ||| mask221
private theorem eq223 : fullUnion 1 pos223 = mask223 := congrArg (fun a => fullMask 1 box1410 ||| a) eq221
private noncomputable def box1411 : List (Fin 29) := [3,5,12,13,19,22,26]
private noncomputable def box1412 : List (Fin 29) := [3,7,11,14,18,22,25]
private noncomputable def box1413 : List (Fin 29) := [4,7,8,14,18,22,26]
private noncomputable def box1414 : List (Fin 29) := [4,7,11,13,16,22,26]
private noncomputable def box1415 : List (Fin 29) := [4,5,8,16,20,24,25]
private noncomputable def box1416 : List (Fin 29) := [3,5,11,13,18,23,26]
private noncomputable def box1417 : List (Fin 29) := [3,7,11,14,16,22,26]
private noncomputable def box1418 : List (Fin 29) := [7,8,13,14,18,20,24]
private noncomputable def leaf224 : SignCertificate.Tree 29 := .leaf [(203,box8),(203,box1410),(29,box1042),(29,box1411),(58,box1412),(29,box1413),(29,box1414),(116,box1415),(58,box1416),(58,box1417),(29,box1418)] [] 203
private theorem checked224 : leaf224.checkCount tally 6 376740 mask221 pos221 neg223 := by decide +kernel
private theorem ok224 : SignCertificate.Excludes 28 6 pos221 neg223 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf224 thresholdOK eq221 checked224
private noncomputable def box1419 : List (Fin 29) := [3,5,7,14,16,21,26]
private noncomputable def pos225 := box1419 :: pos223
private noncomputable def neg225 := box1419 :: neg114
private noncomputable def mask225 := fullMask 1 box1419 ||| mask223
private theorem eq225 : fullUnion 1 pos225 = mask225 := congrArg (fun a => fullMask 1 box1419 ||| a) eq223
private noncomputable def box1420 : List (Fin 29) := [1,9,12,13,18,24,27]
private noncomputable def box1421 : List (Fin 29) := [4,8,10,12,18,22,25]
private noncomputable def box1422 : List (Fin 29) := [1,8,12,15,17,24,27]
private noncomputable def box1423 : List (Fin 29) := [1,6,12,17,20,22,27]
private noncomputable def box1424 : List (Fin 29) := [6,8,11,13,17,20,25]
private noncomputable def box1425 : List (Fin 29) := [4,6,11,14,17,22,25]
private noncomputable def box1426 : List (Fin 29) := [4,10,11,16,18,20,24]
private noncomputable def box1427 : List (Fin 29) := [1,6,11,13,20,24,27]
private noncomputable def leaf226 : SignCertificate.Tree 29 := .leaf [(203,box8),(203,box1419),(29,box1420),(145,box1421),(29,box1422),(29,box1423),(29,box1424),(29,box1425),(29,box1426),(116,box1427)] [] 203
private theorem checked226 : leaf226.checkCount tally 6 376740 mask223 pos223 neg225 := by decide +kernel
private theorem ok226 : SignCertificate.Excludes 28 6 pos223 neg225 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf226 thresholdOK eq223 checked226
private noncomputable def box1428 : List (Fin 29) := [2,5,12,13,18,22,27]
private noncomputable def box1429 : List (Fin 29) := [1,7,12,13,17,24,27]
private noncomputable def box1430 : List (Fin 29) := [5,9,12,14,17,18,25]
private noncomputable def box1431 : List (Fin 29) := [4,7,10,14,16,22,25]
private noncomputable def box1432 : List (Fin 29) := [1,5,8,14,18,24,28]
private noncomputable def box1433 : List (Fin 29) := [6,7,10,13,18,20,25]
private noncomputable def box1434 : List (Fin 29) := [6,9,12,13,17,19,24]
private noncomputable def box1435 : List (Fin 29) := [1,7,12,17,20,22,25]
private noncomputable def box1436 : List (Fin 29) := [5,7,11,13,18,20,25]
private noncomputable def box1437 : List (Fin 29) := [3,8,13,15,18,20,24]
private noncomputable def box1438 : List (Fin 29) := [5,8,11,13,18,19,25]
private noncomputable def box1439 : List (Fin 29) := [5,10,13,14,16,19,24]
private noncomputable def box1440 : List (Fin 29) := [1,5,10,14,20,23,27]
private noncomputable def box1441 : List (Fin 29) := [7,8,13,14,17,20,23]
private noncomputable def box1442 : List (Fin 29) := [5,8,12,14,18,21,23]
private noncomputable def box1443 : List (Fin 29) := [2,5,13,17,18,22,25]
private noncomputable def box1444 : List (Fin 29) := [4,8,12,13,16,21,25]
private noncomputable def box1445 : List (Fin 29) := [5,8,10,14,18,21,24]
private noncomputable def box1446 : List (Fin 29) := [5,8,10,12,17,20,26]
private noncomputable def box1447 : List (Fin 29) := [1,5,13,14,18,22,28]
private noncomputable def box1448 : List (Fin 29) := [5,6,12,13,18,22,24]
private noncomputable def leaf227 : SignCertificate.Tree 29 := .leaf [(261,box1428),(5365,box8),(580,box1429),(4872,box719),(2900,box1080),(435,box1430),(2987,box1431),(116,box1432),(522,box1433),(58,box1434),(261,box1435),(232,box1087),(638,box1249),(696,box1436),(580,box1437),(522,box1438),(145,box1439),(377,box1440),(174,box1441),(174,box1442),(464,box1443),(203,box1444),(841,box1445),(580,box1446),(609,box1447),(638,box1448)] [] 6090
private theorem checked227 : leaf227.checkCount tally 6 376740 mask225 pos225 neg114 := by decide +kernel
private theorem ok227 : SignCertificate.Excludes 28 6 pos225 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf227 thresholdOK eq225 checked227
private theorem ok225 : SignCertificate.Excludes 28 6 pos223 neg114 := SignCertificate.splitExcludes box1419 (by decide) ok227 ok226
private theorem ok223 : SignCertificate.Excludes 28 6 pos221 neg114 := SignCertificate.splitExcludes box1410 (by decide) ok225 ok224
private theorem ok221 : SignCertificate.Excludes 28 6 pos219 neg114 := SignCertificate.splitExcludes box1399 (by decide) ok223 ok222
private theorem ok219 : SignCertificate.Excludes 28 6 pos217 neg114 := SignCertificate.splitExcludes box1388 (by decide) ok221 ok220
private theorem ok217 : SignCertificate.Excludes 28 6 pos215 neg114 := SignCertificate.splitExcludes box1375 (by decide) ok219 ok218
private theorem ok215 : SignCertificate.Excludes 28 6 pos213 neg114 := SignCertificate.splitExcludes box1370 (by decide) ok217 ok216
private theorem ok213 : SignCertificate.Excludes 28 6 pos201 neg114 := SignCertificate.splitExcludes box1357 (by decide) ok215 ok214
private theorem ok201 : SignCertificate.Excludes 28 6 pos181 neg114 := SignCertificate.splitExcludes box1263 (by decide) ok213 ok202
private theorem ok181 : SignCertificate.Excludes 28 6 pos179 neg114 := SignCertificate.splitExcludes box1119 (by decide) ok201 ok182
private theorem ok179 : SignCertificate.Excludes 28 6 pos177 neg114 := SignCertificate.splitExcludes box1114 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 28 6 pos175 neg114 := SignCertificate.splitExcludes box1105 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 28 6 pos123 neg114 := SignCertificate.splitExcludes box1093 (by decide) ok177 ok176
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg114 := SignCertificate.splitExcludes box758 (by decide) ok175 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg114 := SignCertificate.splitExcludes box747 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg114 := SignCertificate.splitExcludes box743 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg114 := SignCertificate.splitExcludes box729 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.splitExcludes box720 (by decide) ok117 ok116
private noncomputable def box1449 : List (Fin 29) := [1,4,8,12,18,22,25]
private noncomputable def pos228 := box1449 :: pos114
private noncomputable def neg228 := box1449 :: seedNeg
private noncomputable def mask228 := fullMask 1 box1449 ||| mask114
private theorem eq228 : fullUnion 1 pos228 = mask228 := congrArg (fun a => fullMask 1 box1449 ||| a) eq114
private noncomputable def box1450 : List (Fin 29) := [5,7,11,15,17,20,27]
private noncomputable def box1451 : List (Fin 29) := [3,6,11,14,16,23,28]
private noncomputable def box1452 : List (Fin 29) := [3,6,12,14,17,21,28]
private noncomputable def box1453 : List (Fin 29) := [5,7,10,14,17,21,27]
private noncomputable def box1454 : List (Fin 29) := [6,7,11,16,17,21,26]
private noncomputable def box1455 : List (Fin 29) := [7,10,13,14,16,20,26]
private noncomputable def box1456 : List (Fin 29) := [6,10,13,16,19,20,24]
private noncomputable def leaf229 : SignCertificate.Tree 29 := .leaf [(116,box8),(87,box1450),(319,box1449),(58,box1451),(29,box1452),(29,box1453),(87,box9),(58,box1454),(29,box1455),(29,box1456)] [] 203
private theorem checked229 : leaf229.checkCount tally 6 376740 mask114 pos114 neg228 := by decide +kernel
private theorem ok229 : SignCertificate.Excludes 28 6 pos114 neg228 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf229 thresholdOK eq114 checked229
private theorem ok228 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box1449 (by decide) region16 ok229
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box719 (by decide) ok228 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box709 (by decide) ok114 ok113
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box10 (by decide) ok112 ok1

theorem region17 : SignCertificate.Excludes 28 6 [[4,7,8,12,16,17,22],[1,5,7,11,16,21,26],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,2,9,15,19,23,28],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
