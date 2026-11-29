import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [3,7,10,12,13,16,24]
private noncomputable def box1 : List (Fin 29) := [0,7,10,16,18,19,27]
private noncomputable def box2 : List (Fin 29) := [1,3,6,10,14,19,28]
private noncomputable def box3 : List (Fin 29) := [0,5,7,15,18,25,27]
private noncomputable def box4 : List (Fin 29) := [1,6,9,13,16,19,23]
private noncomputable def box5 : List (Fin 29) := [0,5,9,14,19,22,26]
private noncomputable def box6 : List (Fin 29) := [1,5,7,12,14,19,27]
private noncomputable def box7 : List (Fin 29) := [1,2,6,10,16,23,25]
private noncomputable def box8 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def box9 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box10 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box11 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11]
private noncomputable def box12 : List (Fin 29) := [0,5,11,14,19,25,26]
private noncomputable def box13 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box12,box13]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [0,5,9,14,19,22,26] [1,6,9,13,16,19,23] [0,5,7,15,18,25,27] [1,3,6,10,14,19,28] [0,7,10,16,18,19,27] [3,7,10,12,13,16,24]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box14 : List (Fin 29) := [0,3,11,12,18,23,28]
private noncomputable def pos0 := box14 :: seedPos
private noncomputable def neg0 := box14 :: seedNeg
private noncomputable def mask0 := fullMask 1 box14 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box14 ||| a) seedEq
private noncomputable def box15 : List (Fin 29) := [4,6,8,10,16,20,22]
private noncomputable def pos1 := box15 :: seedPos
private noncomputable def neg1 := box15 :: neg0
private noncomputable def mask1 := fullMask 1 box15 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [2,9,10,12,23,25,27]
private noncomputable def box17 : List (Fin 29) := [2,6,8,18,21,25,27]
private noncomputable def box18 : List (Fin 29) := [2,9,12,15,19,21,27]
private noncomputable def box19 : List (Fin 29) := [2,7,13,15,17,24,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(29,box16),(406,box14),(464,box15),(261,box12),(87,box17),(145,box13),(87,box18),(203,box19)] [] 406
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box20 : List (Fin 29) := [6,7,10,13,15,16,21]
private noncomputable def pos3 := box20 :: pos1
private noncomputable def neg3 := box20 :: neg0
private noncomputable def mask3 := fullMask 1 box20 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box20 ||| a) eq1
private noncomputable def box21 : List (Fin 29) := [2,8,11,14,18,23,27]
private noncomputable def box22 : List (Fin 29) := [2,5,9,16,21,25,27]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(29,box21),(203,box14),(232,box20),(145,box22),(203,box13),(58,box12)] [(29,box1)] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box23 : List (Fin 29) := [2,6,8,10,15,20,27]
private noncomputable def pos5 := box23 :: pos3
private noncomputable def neg5 := box23 :: neg0
private noncomputable def mask5 := fullMask 1 box23 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box23 ||| a) eq3
private noncomputable def box24 : List (Fin 29) := [5,7,12,16,19,23,24]
private noncomputable def box25 : List (Fin 29) := [5,7,12,15,17,23,25]
private noncomputable def box26 : List (Fin 29) := [4,7,12,16,19,21,25]
private noncomputable def box27 : List (Fin 29) := [5,7,12,14,18,22,25]
private noncomputable def box28 : List (Fin 29) := [7,9,12,14,16,22,25]
private noncomputable def box29 : List (Fin 29) := [4,9,13,16,19,21,24]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(203,box14),(203,box23),(58,box12),(145,box13),(58,box24),(58,box25),(29,box26),(29,box27),(29,box28),(29,box29)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box30 : List (Fin 29) := [1,4,6,10,19,22,26]
private noncomputable def pos7 := box30 :: pos5
private noncomputable def neg7 := box30 :: neg0
private noncomputable def mask7 := fullMask 1 box30 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box30 ||| a) eq5
private noncomputable def box31 : List (Fin 29) := [2,8,13,15,18,21,27]
private noncomputable def box32 : List (Fin 29) := [2,11,14,15,17,21,27]
private noncomputable def box33 : List (Fin 29) := [3,7,14,16,17,24,25]
private noncomputable def box34 : List (Fin 29) := [8,9,13,14,16,21,25]
private noncomputable def box35 : List (Fin 29) := [5,9,13,15,17,20,25]
private noncomputable def box36 : List (Fin 29) := [2,7,9,15,17,24,28]
private noncomputable def box37 : List (Fin 29) := [6,8,15,16,17,21,24]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(174,box14),(319,box30),(29,box31),(29,box32),(29,box33),(116,box34),(58,box35),(29,box36),(29,box13),(29,box37)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box38 : List (Fin 29) := [1,3,6,7,15,24,28]
private noncomputable def pos9 := box38 :: pos7
private noncomputable def neg9 := box38 :: neg0
private noncomputable def mask9 := fullMask 1 box38 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box38 ||| a) eq7
private noncomputable def box39 : List (Fin 29) := [5,9,11,15,18,20,25]
private noncomputable def box40 : List (Fin 29) := [8,10,13,15,17,19,25]
private noncomputable def box41 : List (Fin 29) := [4,12,13,15,17,20,25]
private noncomputable def box42 : List (Fin 29) := [2,11,12,14,19,24,25]
private noncomputable def box43 : List (Fin 29) := [2,9,11,16,19,23,25]
private noncomputable def box44 : List (Fin 29) := [2,10,13,16,18,22,25]
private noncomputable def box45 : List (Fin 29) := [2,11,14,16,19,21,25]
private noncomputable def box46 : List (Fin 29) := [5,9,11,14,16,23,25]
private noncomputable def box47 : List (Fin 29) := [5,9,12,13,18,21,25]
private noncomputable def box48 : List (Fin 29) := [5,10,12,17,19,21,23]
private noncomputable def box49 : List (Fin 29) := [6,11,12,15,19,21,23]
private noncomputable def box50 : List (Fin 29) := [5,9,13,16,19,21,23]
private noncomputable def box51 : List (Fin 29) := [5,10,11,14,16,20,27]
private noncomputable def box52 : List (Fin 29) := [2,10,11,13,18,23,27]
private noncomputable def box53 : List (Fin 29) := [4,8,11,14,16,21,27]
private noncomputable def box54 : List (Fin 29) := [2,9,12,14,19,21,27]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(4205,box38),(261,box39),(493,box40),(58,box41),(58,box14),(3538,box13),(58,box42),(725,box12),(145,box43),(725,box44),(145,box45),(899,box46),(754,box47),(812,box48),(116,box49),(406,box50),(406,box51),(1827,box52),(667,box53),(1363,box54)] [] 4263
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box55 : List (Fin 29) := [1,4,7,15,16,21,27]
private noncomputable def pos11 := box55 :: pos9
private noncomputable def neg11 := box55 :: neg0
private noncomputable def mask11 := fullMask 1 box55 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box55 ||| a) eq9
private noncomputable def box56 : List (Fin 29) := [5,8,9,14,19,23,25]
private noncomputable def box57 : List (Fin 29) := [6,9,10,13,17,24,25]
private noncomputable def box58 : List (Fin 29) := [2,9,10,14,19,25,26]
private noncomputable def box59 : List (Fin 29) := [6,9,12,14,17,20,25]
private noncomputable def box60 : List (Fin 29) := [3,6,12,14,20,24,25]
private noncomputable def box61 : List (Fin 29) := [6,8,10,13,18,23,25]
private noncomputable def box62 : List (Fin 29) := [2,5,10,13,19,24,28]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(116,box13),(319,box55),(174,box14),(29,box56),(58,box57),(58,box58),(58,box59),(29,box60),(58,box61),(29,box12),(29,box62)] [(116,box3)] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box63 : List (Fin 29) := [5,6,9,10,15,19,25]
private noncomputable def pos13 := box63 :: pos11
private noncomputable def neg13 := box63 :: neg0
private noncomputable def mask13 := fullMask 1 box63 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box63 ||| a) eq11
private noncomputable def box64 : List (Fin 29) := [2,6,12,14,18,24,27]
private noncomputable def box65 : List (Fin 29) := [2,10,13,16,20,22,24]
private noncomputable def box66 : List (Fin 29) := [3,6,12,15,16,24,27]
private noncomputable def box67 : List (Fin 29) := [2,9,12,14,16,24,27]
private noncomputable def box68 : List (Fin 29) := [1,7,12,14,21,24,27]
private noncomputable def box69 : List (Fin 29) := [2,7,12,13,16,24,28]
private noncomputable def box70 : List (Fin 29) := [2,7,12,16,19,21,27]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(174,box14),(203,box63),(203,box13),(58,box64),(29,box65),(29,box66),(29,box67),(29,box68),(29,box69),(58,box70)] [] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box71 : List (Fin 29) := [4,7,9,14,16,18,20]
private noncomputable def pos15 := box71 :: pos13
private noncomputable def neg15 := box71 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [4,6,8,10,16,20,22] [6,7,10,13,15,16,21] [2,6,8,10,15,20,27] [1,4,6,10,19,22,26] [1,3,6,7,15,24,28] [1,4,7,15,16,21,27] [5,6,9,10,15,19,25] [4,7,9,14,16,18,20]
private theorem cached15 : fullMask 1 box71 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box71 ||| a) eq13).trans cached15
private noncomputable def box72 : List (Fin 29) := [2,5,10,13,21,25,27]
private noncomputable def box73 : List (Fin 29) := [2,6,10,15,22,23,26]
private noncomputable def box74 : List (Fin 29) := [2,8,10,14,17,25,27]
private noncomputable def box75 : List (Fin 29) := [1,6,11,15,21,24,27]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(203,box14),(232,box71),(29,box12),(145,box13),(116,box72),(29,box73),(58,box74),(58,box75)] [(29,box1)] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box76 : List (Fin 29) := [2,5,11,14,15,18,25]
private noncomputable def pos17 := box76 :: pos15
private noncomputable def neg17 := box76 :: neg0
private noncomputable def mask17 := fullMask 1 box76 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box76 ||| a) eq15
private noncomputable def box77 : List (Fin 29) := [1,6,10,13,21,24,28]
private noncomputable def box78 : List (Fin 29) := [3,9,10,13,19,21,27]
private noncomputable def box79 : List (Fin 29) := [3,6,9,13,19,24,27]
private noncomputable def box80 : List (Fin 29) := [3,7,10,13,17,23,27]
private noncomputable def box81 : List (Fin 29) := [6,7,9,14,16,23,27]
private noncomputable def box82 : List (Fin 29) := [3,6,9,12,20,24,27]
private noncomputable def box83 : List (Fin 29) := [7,9,10,15,19,21,24]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(116,box77),(87,box14),(203,box76),(203,box13),(29,box78),(29,box79),(29,box80),(87,box81),(29,box82),(29,box83)] [] 203
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box84 : List (Fin 29) := [5,7,9,13,15,17,24]
private noncomputable def pos19 := box84 :: pos17
private noncomputable def neg19 := box84 :: neg0
private noncomputable def mask19 := fullMask 1 box84 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box84 ||| a) eq17
private noncomputable def box85 : List (Fin 29) := [1,6,10,16,21,24,27]
private noncomputable def box86 : List (Fin 29) := [3,5,10,14,21,22,27]
private noncomputable def box87 : List (Fin 29) := [2,4,10,14,21,26,27]
private noncomputable def box88 : List (Fin 29) := [2,6,10,16,20,22,27]
private noncomputable def box89 : List (Fin 29) := [2,6,10,14,20,25,26]
private noncomputable def box90 : List (Fin 29) := [2,6,10,13,20,24,27]
private noncomputable def box91 : List (Fin 29) := [2,4,12,16,20,23,27]
private noncomputable def box92 : List (Fin 29) := [2,4,8,15,21,24,28]
private noncomputable def box93 : List (Fin 29) := [2,8,14,16,19,21,25]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(145,box85),(580,box14),(29,box86),(406,box13),(667,box84),(87,box87),(174,box88),(29,box89),(87,box90),(87,box12),(87,box91),(29,box92),(116,box93)] [] 609
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box94 : List (Fin 29) := [1,6,8,13,18,21,25]
private noncomputable def pos21 := box94 :: pos19
private noncomputable def neg21 := box94 :: neg0
private noncomputable def mask21 := fullMask 1 box94 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box94 ||| a) eq19
private noncomputable def box95 : List (Fin 29) := [5,9,13,16,17,20,24]
private noncomputable def box96 : List (Fin 29) := [4,5,10,14,17,24,27]
private noncomputable def box97 : List (Fin 29) := [2,7,12,15,16,24,27]
private noncomputable def box98 : List (Fin 29) := [5,7,10,15,16,20,28]
private noncomputable def box99 : List (Fin 29) := [3,9,10,15,16,22,27]
private noncomputable def box100 : List (Fin 29) := [3,5,11,14,16,23,28]
private noncomputable def box101 : List (Fin 29) := [3,7,11,13,16,24,27]
private noncomputable def box102 : List (Fin 29) := [3,5,10,15,20,23,26]
private noncomputable def box103 : List (Fin 29) := [2,5,11,14,20,23,27]
private noncomputable def box104 : List (Fin 29) := [4,9,10,13,16,24,26]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(261,box14),(580,box94),(29,box95),(174,box96),(145,box97),(87,box98),(29,box99),(203,box13),(58,box100),(29,box101),(29,box102),(58,box103),(29,box104)] [(29,box3)] 406
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box105 : List (Fin 29) := [2,4,7,12,14,22,26]
private noncomputable def pos23 := box105 :: pos21
private noncomputable def neg23 := box105 :: neg0
private noncomputable def mask23 := fullMask 1 box105 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box105 ||| a) eq21
private noncomputable def box106 : List (Fin 29) := [1,9,10,17,19,23,27]
private noncomputable def box107 : List (Fin 29) := [1,6,15,16,19,21,28]
private noncomputable def box108 : List (Fin 29) := [3,8,11,15,19,21,25]
private noncomputable def box109 : List (Fin 29) := [6,9,10,15,19,20,25]
private noncomputable def box110 : List (Fin 29) := [6,9,10,16,18,21,24]
private noncomputable def box111 : List (Fin 29) := [5,9,10,16,17,21,25]
private noncomputable def box112 : List (Fin 29) := [1,8,13,16,20,24,25]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(145,box14),(116,box13),(232,box105),(29,box106),(58,box107),(29,box108),(58,box109),(58,box110),(58,box111),(29,box112),(29,box12)] [] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box113 : List (Fin 29) := [1,5,9,11,14,20,28]
private noncomputable def pos25 := box113 :: pos23
private noncomputable def neg25 := box113 :: neg0
private noncomputable def mask25 := fullMask 1 box113 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box113 ||| a) eq23
private noncomputable def box114 : List (Fin 29) := [2,7,12,16,18,23,25]
private noncomputable def box115 : List (Fin 29) := [4,6,10,13,16,24,27]
private noncomputable def box116 : List (Fin 29) := [2,6,10,13,19,24,27]
private noncomputable def box117 : List (Fin 29) := [3,7,13,15,19,22,24]
private noncomputable def box118 : List (Fin 29) := [3,6,10,15,18,23,26]
private noncomputable def box119 : List (Fin 29) := [3,7,10,13,16,24,27]
private noncomputable def box120 : List (Fin 29) := [3,8,12,15,18,21,25]
private noncomputable def box121 : List (Fin 29) := [3,8,13,15,16,24,25]
private noncomputable def box122 : List (Fin 29) := [3,6,13,16,19,21,25]
private noncomputable def box123 : List (Fin 29) := [3,10,12,15,17,19,27]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(406,box113),(348,box13),(261,box114),(58,box115),(58,box12),(145,box116),(116,box117),(116,box118),(29,box119),(29,box120),(29,box121),(29,box122),(58,box123)] [] 406
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box124 : List (Fin 29) := [1,2,7,9,17,26,27]
private noncomputable def pos27 := box124 :: pos25
private noncomputable def neg27 := box124 :: neg0
private noncomputable def mask27 := fullMask 1 box124 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box124 ||| a) eq25
private noncomputable def box125 : List (Fin 29) := [2,5,10,14,20,23,27]
private noncomputable def box126 : List (Fin 29) := [2,5,10,13,18,24,28]
private noncomputable def box127 : List (Fin 29) := [1,5,11,16,20,22,28]
private noncomputable def box128 : List (Fin 29) := [3,7,8,12,20,22,28]
private noncomputable def box129 : List (Fin 29) := [5,7,8,15,20,24,25]
private noncomputable def box130 : List (Fin 29) := [6,8,10,15,16,22,25]
private noncomputable def box131 : List (Fin 29) := [5,6,10,15,19,22,25]
private noncomputable def box132 : List (Fin 29) := [3,6,10,15,19,24,25]
private noncomputable def box133 : List (Fin 29) := [4,6,10,15,20,22,25]
private noncomputable def box134 : List (Fin 29) := [4,6,13,16,19,21,24]
private noncomputable def box135 : List (Fin 29) := [4,10,13,14,18,20,24]
private noncomputable def box136 : List (Fin 29) := [3,9,13,15,19,20,24]
private noncomputable def box137 : List (Fin 29) := [5,8,13,14,19,21,23]
private noncomputable def box138 : List (Fin 29) := [2,8,12,14,20,22,25]
private noncomputable def box139 : List (Fin 29) := [5,6,13,14,15,21,28]
private noncomputable def box140 : List (Fin 29) := [2,5,11,15,19,21,28]
private noncomputable def box141 : List (Fin 29) := [5,8,12,14,16,21,25]
private noncomputable def box142 : List (Fin 29) := [5,10,12,15,16,21,24]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(203,box125),(145,box126),(1334,box127),(12557,box14),(580,box128),(754,box129),(2465,box13),(13688,box124),(2813,box130),(1972,box131),(551,box132),(4727,box133),(4872,box134),(2958,box135),(1334,box136),(4205,box137),(667,box138),(87,box139),(319,box140),(3538,box141),(2465,box142)] [] 15022
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box143 : List (Fin 29) := [1,3,6,9,21,24,26]
private noncomputable def pos29 := box143 :: pos27
private noncomputable def neg29 := box143 :: neg0
private noncomputable def mask29 := fullMask 1 box143 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box143 ||| a) eq27
private noncomputable def box144 : List (Fin 29) := [5,7,11,14,16,19,28]
private noncomputable def box145 : List (Fin 29) := [2,8,10,15,19,23,25]
private noncomputable def box146 : List (Fin 29) := [2,8,10,15,17,22,27]
private noncomputable def box147 : List (Fin 29) := [2,7,13,14,16,23,27]
private noncomputable def box148 : List (Fin 29) := [5,7,13,14,18,20,25]
private noncomputable def box149 : List (Fin 29) := [5,9,12,14,18,19,25]
private noncomputable def box150 : List (Fin 29) := [5,10,13,15,17,20,23]
private noncomputable def box151 : List (Fin 29) := [5,8,14,15,16,20,25]
private noncomputable def box152 : List (Fin 29) := [2,8,11,15,19,20,27]
private noncomputable def box153 : List (Fin 29) := [2,10,13,16,17,21,25]
private noncomputable def box154 : List (Fin 29) := [7,10,12,15,16,19,25]
private noncomputable def box155 : List (Fin 29) := [2,8,13,16,18,21,25]
private noncomputable def box156 : List (Fin 29) := [2,7,12,14,17,22,27]
private noncomputable def box157 : List (Fin 29) := [2,5,9,15,19,22,28]
private noncomputable def box158 : List (Fin 29) := [5,8,10,14,16,19,28]
private noncomputable def box159 : List (Fin 29) := [2,5,10,13,19,25,27]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(145,box13),(406,box143),(261,box14),(87,box144),(29,box145),(29,box146),(29,box147),(58,box148),(29,box149),(87,box150),(58,box151),(58,box152),(29,box153),(116,box154),(58,box155),(116,box156),(29,box157),(29,box158),(29,box159)] [] 406
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box160 : List (Fin 29) := [2,6,10,14,17,20,24]
private noncomputable def pos31 := box160 :: pos29
private noncomputable def neg31 := box160 :: neg0
private noncomputable def mask31 : Nat := unionDigits% 29 1 1 mask15 [2,5,11,14,15,18,25] [5,7,9,13,15,17,24] [1,6,8,13,18,21,25] [2,4,7,12,14,22,26] [1,5,9,11,14,20,28] [1,2,7,9,17,26,27] [1,3,6,9,21,24,26] [2,6,10,14,17,20,24]
private theorem cached31 : fullMask 1 box160 ||| mask29 = mask31 := by decide +kernel
private theorem eq31 : fullUnion 1 pos31 = mask31 := (congrArg (fun a => fullMask 1 box160 ||| a) eq29).trans cached31
private noncomputable def box161 : List (Fin 29) := [5,8,9,13,19,21,26]
private noncomputable def box162 : List (Fin 29) := [5,7,9,14,16,22,27]
private noncomputable def box163 : List (Fin 29) := [4,7,9,12,16,25,27]
private noncomputable def box164 : List (Fin 29) := [5,7,8,13,16,25,27]
private noncomputable def box165 : List (Fin 29) := [1,6,9,15,21,25,27]
private noncomputable def box166 : List (Fin 29) := [4,8,13,14,16,21,25]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(116,box13),(203,box14),(203,box160),(29,box161),(87,box162),(58,box163),(29,box164),(58,box12),(29,box165),(29,box166)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box167 : List (Fin 29) := [3,5,9,11,14,23,25]
private noncomputable def pos33 := box167 :: pos31
private noncomputable def neg33 := box167 :: neg0
private noncomputable def mask33 := fullMask 1 box167 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box167 ||| a) eq31
private noncomputable def box168 : List (Fin 29) := [1,5,10,15,18,24,28]
private noncomputable def box169 : List (Fin 29) := [2,7,12,15,19,20,27]
private noncomputable def box170 : List (Fin 29) := [2,7,10,15,16,24,27]
private noncomputable def box171 : List (Fin 29) := [1,7,13,16,19,21,27]
private noncomputable def box172 : List (Fin 29) := [2,7,10,16,19,21,27]
private noncomputable def box173 : List (Fin 29) := [2,9,12,16,18,22,24]
private noncomputable def box174 : List (Fin 29) := [2,8,12,15,17,19,28]
private noncomputable def box175 : List (Fin 29) := [2,6,12,13,18,21,28]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(87,box168),(232,box167),(174,box13),(29,box14),(29,box169),(29,box170),(116,box171),(29,box172),(29,box173),(29,box174),(58,box175)] [] 203
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box176 : List (Fin 29) := [1,3,6,10,18,25,28]
private noncomputable def pos35 := box176 :: pos33
private noncomputable def neg35 := box176 :: neg0
private noncomputable def mask35 := fullMask 1 box176 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box176 ||| a) eq33
private noncomputable def box177 : List (Fin 29) := [5,8,11,12,15,21,27]
private noncomputable def box178 : List (Fin 29) := [6,9,11,12,15,20,27]
private noncomputable def box179 : List (Fin 29) := [6,8,10,12,15,21,27]
private noncomputable def box180 : List (Fin 29) := [4,7,12,15,18,21,24]
private noncomputable def box181 : List (Fin 29) := [2,9,13,15,16,21,26]
private noncomputable def box182 : List (Fin 29) := [2,4,12,14,19,23,27]
private noncomputable def box183 : List (Fin 29) := [2,9,12,14,16,21,27]
private noncomputable def box184 : List (Fin 29) := [2,7,11,14,16,23,27]
private noncomputable def box185 : List (Fin 29) := [2,7,10,12,19,23,27]
private noncomputable def box186 : List (Fin 29) := [6,9,12,14,17,19,24]
private noncomputable def box187 : List (Fin 29) := [5,10,13,15,16,19,24]
private noncomputable def box188 : List (Fin 29) := [1,9,13,16,19,23,24]
private noncomputable def box189 : List (Fin 29) := [5,9,12,15,16,21,23]
private noncomputable def box190 : List (Fin 29) := [2,9,11,15,19,22,24]
private noncomputable def box191 : List (Fin 29) := [4,7,9,13,15,24,27]
private noncomputable def box192 : List (Fin 29) := [5,9,12,13,15,20,26]
private noncomputable def box193 : List (Fin 29) := [1,5,11,14,20,24,27]
private noncomputable def box194 : List (Fin 29) := [2,7,13,14,17,21,27]
private noncomputable def box195 : List (Fin 29) := [2,5,9,13,20,24,27]
private noncomputable def box196 : List (Fin 29) := [4,7,11,13,19,21,25]
private noncomputable def box197 : List (Fin 29) := [5,7,11,13,19,22,24]
private noncomputable def box198 : List (Fin 29) := [2,8,14,15,19,21,24]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(3161,box177),(1421,box178),(2494,box179),(4930,box180),(51156,box176),(45095,box13),(9135,box14),(3132,box181),(1885,box182),(5365,box183),(20851,box184),(2059,box185),(5220,box186),(4582,box187),(7743,box188),(18618,box189),(1102,box190),(5307,box191),(6003,box192),(1392,box193),(9976,box194),(6380,box195),(3074,box196),(14094,box197),(9541,box198),(6061,box12)] [] 60291
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box199 : List (Fin 29) := [5,9,10,13,15,19,25]
private noncomputable def pos37 := box199 :: pos35
private noncomputable def neg37 := box199 :: neg0
private noncomputable def mask37 := fullMask 1 box199 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box199 ||| a) eq35
private noncomputable def box200 : List (Fin 29) := [4,7,8,9,19,24,28]
private noncomputable def box201 : List (Fin 29) := [1,8,11,14,18,23,26]
private noncomputable def box202 : List (Fin 29) := [2,6,7,14,21,24,27]
private noncomputable def box203 : List (Fin 29) := [2,9,12,15,16,22,25]
private noncomputable def box204 : List (Fin 29) := [2,6,10,15,16,24,27]
private noncomputable def box205 : List (Fin 29) := [2,8,12,14,16,21,27]
private noncomputable def box206 : List (Fin 29) := [5,7,11,15,16,21,25]
private noncomputable def box207 : List (Fin 29) := [5,7,13,14,16,19,26]
private noncomputable def box208 : List (Fin 29) := [1,7,14,16,20,21,25]
private noncomputable def box209 : List (Fin 29) := [4,6,10,14,16,21,27]
private noncomputable def box210 : List (Fin 29) := [5,7,9,13,16,21,27]
private noncomputable def box211 : List (Fin 29) := [2,6,13,16,19,22,24]
private noncomputable def box212 : List (Fin 29) := [2,7,9,14,16,22,28]
private noncomputable def box213 : List (Fin 29) := [2,4,7,15,19,24,28]
private noncomputable def box214 : List (Fin 29) := [3,6,7,16,17,25,27]
private noncomputable def box215 : List (Fin 29) := [2,6,12,16,19,21,25]
private noncomputable def box216 : List (Fin 29) := [1,8,14,15,17,24,25]
private noncomputable def box217 : List (Fin 29) := [3,6,13,16,18,21,24]
private noncomputable def box218 : List (Fin 29) := [2,7,13,14,17,24,25]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(58,box200),(580,box201),(5916,box202),(29,box12),(11426,box14),(11310,box13),(8990,box199),(116,box203),(2958,box204),(87,box205),(348,box206),(464,box207),(1073,box208),(435,box209),(2900,box210),(1015,box211),(319,box212),(580,box213),(87,box214),(754,box215),(348,box216),(870,box217),(638,box218)] [] 12383
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box219 : List (Fin 29) := [1,7,10,14,17,24,26]
private noncomputable def box220 : List (Fin 29) := [1,7,10,12,17,22,28]
private noncomputable def box221 : List (Fin 29) := [1,7,10,11,19,22,28]
private noncomputable def box222 : List (Fin 29) := [2,7,9,15,18,21,26]
private noncomputable def box223 : List (Fin 29) := [2,7,9,16,19,22,24]
private noncomputable def box224 : List (Fin 29) := [3,4,5,13,20,24,28]
private noncomputable def box225 : List (Fin 29) := [2,5,6,16,20,24,26]
private noncomputable def box226 : List (Fin 29) := [3,5,6,14,16,23,28]
private noncomputable def box227 : List (Fin 29) := [0,7,13,15,20,23,25]
private noncomputable def box228 : List (Fin 29) := [0,8,12,14,21,23,25]
private noncomputable def box229 : List (Fin 29) := [0,9,12,13,20,23,26]
private noncomputable def box230 : List (Fin 29) := [1,6,13,16,18,21,25]
private noncomputable def box231 : List (Fin 29) := [1,4,12,17,19,21,26]
private noncomputable def box232 : List (Fin 29) := [2,4,12,16,19,21,25]
private noncomputable def box233 : List (Fin 29) := [4,10,13,15,18,19,21]
private noncomputable def box234 : List (Fin 29) := [3,5,8,13,17,22,27]
private noncomputable def box235 : List (Fin 29) := [3,5,10,12,18,19,28]
private noncomputable def box236 : List (Fin 29) := [4,6,9,11,15,23,27]
private noncomputable def box237 : List (Fin 29) := [3,6,8,12,15,24,27]
private noncomputable def box238 : List (Fin 29) := [5,6,9,10,15,24,27]
private noncomputable def box239 : List (Fin 29) := [2,6,8,14,20,21,27]
private noncomputable def box240 : List (Fin 29) := [2,8,10,13,20,21,25]
private noncomputable def box241 : List (Fin 29) := [2,8,13,14,17,20,25]
private noncomputable def box242 : List (Fin 29) := [1,5,11,16,18,22,26]
private noncomputable def box243 : List (Fin 29) := [1,5,10,16,19,22,26]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(7163,box219),(87,box220),(4756,box221),(9048,box222),(4263,box223),(2581,box224),(290,box225),(7192,box226),(5336,box227),(5249,box228),(1885,box229),(5017,box230),(3219,box231),(3480,box232),(116,box233),(4147,box234),(4843,box235),(11194,box14),(14268,box236),(696,box237),(1189,box238),(2001,box239),(2523,box240),(9048,box241),(435,box242),(9976,box243),(6989,box13)] [] 30653
private theorem checked39 : leaf39.checkCount tally 6 376740 mask37 pos37 neg0 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq37 checked39
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg0 := SignCertificate.splitExcludes box199 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg0 := SignCertificate.splitExcludes box176 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg0 := SignCertificate.splitExcludes box167 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg0 := SignCertificate.splitExcludes box160 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg0 := SignCertificate.splitExcludes box143 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg0 := SignCertificate.splitExcludes box124 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg0 := SignCertificate.splitExcludes box113 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg0 := SignCertificate.splitExcludes box105 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg0 := SignCertificate.splitExcludes box94 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg0 := SignCertificate.splitExcludes box84 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg0 := SignCertificate.splitExcludes box76 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box71 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box63 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box55 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box38 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box30 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box23 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box20 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box15 (by decide) ok3 ok2
private noncomputable def box244 : List (Fin 29) := [1,7,10,12,15,21,23]
private noncomputable def pos40 := box244 :: pos0
private noncomputable def neg40 := box244 :: seedNeg
private noncomputable def mask40 := fullMask 1 box244 ||| mask0
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box244 ||| a) eq0
private noncomputable def box245 : List (Fin 29) := [3,5,9,14,18,24,28]
private noncomputable def box246 : List (Fin 29) := [3,6,13,15,18,20,28]
private noncomputable def box247 : List (Fin 29) := [4,6,12,16,18,20,27]
private noncomputable def box248 : List (Fin 29) := [2,6,9,13,19,25,28]
private noncomputable def box249 : List (Fin 29) := [3,5,9,15,17,25,28]
private noncomputable def box250 : List (Fin 29) := [2,6,9,15,17,26,28]
private noncomputable def box251 : List (Fin 29) := [3,4,14,17,18,25,27]
private noncomputable def box252 : List (Fin 29) := [3,6,9,15,19,23,27]
private noncomputable def box253 : List (Fin 29) := [3,4,12,16,19,24,27]
private noncomputable def box254 : List (Fin 29) := [3,4,13,16,18,26,27]
private noncomputable def box255 : List (Fin 29) := [3,6,9,16,18,23,27]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(783,box244),(435,box13),(232,box245),(348,box12),(87,box246),(87,box247),(203,box248),(29,box249),(58,box250),(29,box251),(29,box252),(29,box253),(29,box254),(145,box255)] [] 609
private theorem checked41 : leaf41.checkCount tally 6 376740 mask0 pos0 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos0 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq0 checked41
private noncomputable def box256 : List (Fin 29) := [3,6,9,10,16,18,23]
private noncomputable def pos42 := box256 :: pos40
private noncomputable def neg42 := box256 :: seedNeg
private noncomputable def mask42 := fullMask 1 box256 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box256 ||| a) eq40
private noncomputable def box257 : List (Fin 29) := [2,4,13,15,20,23,28]
private noncomputable def box258 : List (Fin 29) := [2,7,12,15,17,22,28]
private noncomputable def box259 : List (Fin 29) := [2,7,8,15,20,23,28]
private noncomputable def box260 : List (Fin 29) := [1,8,11,13,22,24,28]
private noncomputable def box261 : List (Fin 29) := [1,8,12,13,21,24,28]
private noncomputable def box262 : List (Fin 29) := [2,6,11,13,21,24,27]
private noncomputable def box263 : List (Fin 29) := [1,7,11,15,21,23,28]
private noncomputable def box264 : List (Fin 29) := [2,7,13,15,20,21,27]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(261,box13),(464,box256),(87,box257),(406,box12),(116,box258),(29,box259),(29,box260),(87,box261),(58,box262),(58,box263),(116,box264)] [(29,box1)] 406
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box265 : List (Fin 29) := [0,7,13,14,18,24,25]
private noncomputable def pos44 := box265 :: pos42
private noncomputable def neg44 := box265 :: seedNeg
private noncomputable def mask44 := fullMask 1 box265 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box265 ||| a) eq42
private noncomputable def box266 : List (Fin 29) := [3,6,9,10,12,16,28]
private noncomputable def pos45 := box266 :: pos42
private noncomputable def neg45 := box266 :: neg44
private noncomputable def mask45 := fullMask 1 box266 ||| mask42
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box266 ||| a) eq42
private noncomputable def box267 : List (Fin 29) := [2,5,14,15,19,23,27]
private noncomputable def box268 : List (Fin 29) := [2,8,11,15,20,21,27]
private noncomputable def box269 : List (Fin 29) := [5,7,11,15,20,23,24]
private noncomputable def box270 : List (Fin 29) := [2,5,11,18,19,23,27]
private noncomputable def box271 : List (Fin 29) := [2,9,15,18,20,21,25]
private noncomputable def box272 : List (Fin 29) := [2,5,12,15,20,23,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(232,box13),(203,box266),(174,box265),(58,box267),(29,box268),(29,box269),(58,box270),(29,box271),(29,box272)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask42 pos42 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos42 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq42 checked46
private noncomputable def box273 : List (Fin 29) := [3,5,9,13,15,19,21]
private noncomputable def pos47 := box273 :: pos45
private noncomputable def neg47 := box273 :: neg44
private noncomputable def mask47 := fullMask 1 box273 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box273 ||| a) eq45
private noncomputable def box274 : List (Fin 29) := [2,8,11,12,17,25,28]
private noncomputable def box275 : List (Fin 29) := [2,8,10,12,22,24,27]
private noncomputable def box276 : List (Fin 29) := [2,7,10,12,18,25,28]
private noncomputable def box277 : List (Fin 29) := [2,9,10,14,16,24,28]
private noncomputable def box278 : List (Fin 29) := [1,6,11,16,22,24,27]
private noncomputable def box279 : List (Fin 29) := [2,8,11,15,16,23,28]
private noncomputable def box280 : List (Fin 29) := [2,6,12,14,16,25,28]
private noncomputable def box281 : List (Fin 29) := [1,10,12,14,22,23,27]
private noncomputable def box282 : List (Fin 29) := [2,6,11,16,18,23,27]
private noncomputable def box283 : List (Fin 29) := [2,7,11,12,17,26,28]
private noncomputable def box284 : List (Fin 29) := [1,9,12,14,18,24,28]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(870,box13),(1160,box273),(58,box274),(29,box275),(667,box276),(29,box277),(638,box278),(58,box279),(261,box265),(58,box280),(58,box281),(145,box12),(29,box282),(87,box283),(58,box284)] [] 1015
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box285 : List (Fin 29) := [1,5,11,14,16,18,24]
private noncomputable def pos49 := box285 :: pos47
private noncomputable def neg49 := box285 :: neg44
private noncomputable def mask49 := fullMask 1 box285 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box285 ||| a) eq47
private noncomputable def box286 : List (Fin 29) := [3,7,10,14,15,25,28]
private noncomputable def box287 : List (Fin 29) := [3,6,9,13,20,22,28]
private noncomputable def box288 : List (Fin 29) := [3,8,9,12,21,23,27]
private noncomputable def box289 : List (Fin 29) := [2,7,10,12,21,25,27]
private noncomputable def box290 : List (Fin 29) := [4,8,10,13,15,23,28]
private noncomputable def box291 : List (Fin 29) := [5,7,10,13,15,23,28]
private noncomputable def box292 : List (Fin 29) := [2,6,10,13,19,23,28]
private noncomputable def box293 : List (Fin 29) := [3,7,8,13,19,26,27]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(754,box13),(174,box286),(1102,box285),(377,box287),(174,box288),(377,box289),(58,box290),(58,box291),(145,box292),(58,box265),(87,box293)] [] 812
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box294 : List (Fin 29) := [1,4,6,10,18,21,27]
private noncomputable def pos51 := box294 :: pos49
private noncomputable def neg51 := box294 :: neg44
private noncomputable def mask51 := fullMask 1 box294 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box294 ||| a) eq49
private noncomputable def box295 : List (Fin 29) := [3,9,12,16,17,22,25]
private noncomputable def box296 : List (Fin 29) := [5,8,12,14,15,20,28]
private noncomputable def box297 : List (Fin 29) := [3,10,13,14,16,20,28]
private noncomputable def box298 : List (Fin 29) := [2,9,12,15,19,23,25]
private noncomputable def box299 : List (Fin 29) := [3,9,13,15,16,22,26]
private noncomputable def box300 : List (Fin 29) := [3,8,9,14,16,23,28]
private noncomputable def box301 : List (Fin 29) := [2,7,12,15,17,23,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(319,box294),(87,box13),(58,box295),(87,box12),(29,box296),(29,box297),(145,box265),(29,box298),(29,box299),(87,box300),(58,box301)] [(116,box3)] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box302 : List (Fin 29) := [1,3,9,12,15,23,27]
private noncomputable def pos53 := box302 :: pos51
private noncomputable def neg53 := box302 :: neg44
private noncomputable def mask53 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,12,18,23,28] [1,7,10,12,15,21,23] [3,6,9,10,16,18,23] [3,6,9,10,12,16,28] [3,5,9,13,15,19,21] [1,5,11,14,16,18,24] [1,4,6,10,18,21,27] [1,3,9,12,15,23,27]
private theorem cached53 : fullMask 1 box302 ||| mask51 = mask53 := by decide +kernel
private theorem eq53 : fullUnion 1 pos53 = mask53 := (congrArg (fun a => fullMask 1 box302 ||| a) eq51).trans cached53
private noncomputable def box303 : List (Fin 29) := [5,6,13,16,18,21,25]
private noncomputable def box304 : List (Fin 29) := [6,11,14,16,18,19,24]
private noncomputable def box305 : List (Fin 29) := [6,8,13,17,18,19,25]
private noncomputable def box306 : List (Fin 29) := [2,7,9,17,18,22,28]
private noncomputable def box307 : List (Fin 29) := [2,7,11,17,19,21,27]
private noncomputable def box308 : List (Fin 29) := [5,8,10,15,18,21,25]
private noncomputable def box309 : List (Fin 29) := [5,7,11,14,19,21,25]
private noncomputable def box310 : List (Fin 29) := [6,7,11,14,18,20,26]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(377,box13),(725,box302),(58,box303),(58,box304),(29,box305),(29,box306),(58,box307),(29,box308),(261,box309),(29,box310),(29,box265)] [] 406
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box311 : List (Fin 29) := [2,5,9,11,15,21,27]
private noncomputable def pos55 := box311 :: pos53
private noncomputable def neg55 := box311 :: neg44
private noncomputable def mask55 := fullMask 1 box311 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box311 ||| a) eq53
private noncomputable def box312 : List (Fin 29) := [3,7,10,16,19,23,25]
private noncomputable def box313 : List (Fin 29) := [3,6,10,14,18,21,28]
private noncomputable def box314 : List (Fin 29) := [6,9,13,14,18,19,25]
private noncomputable def box315 : List (Fin 29) := [3,8,13,16,17,19,28]
private noncomputable def box316 : List (Fin 29) := [3,10,12,17,18,19,27]
private noncomputable def box317 : List (Fin 29) := [3,7,14,16,18,19,28]
private noncomputable def box318 : List (Fin 29) := [1,6,12,16,19,23,28]
private noncomputable def box319 : List (Fin 29) := [5,6,12,16,19,22,24]
private noncomputable def box320 : List (Fin 29) := [4,6,13,16,19,23,24]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(87,box312),(812,box13),(29,box313),(1305,box311),(29,box314),(725,box265),(29,box315),(145,box316),(29,box317),(116,box318),(58,box319),(29,box320)] [(29,box3)] 812
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box321 : List (Fin 29) := [2,4,7,12,17,20,24]
private noncomputable def pos57 := box321 :: pos55
private noncomputable def neg57 := box321 :: neg44
private noncomputable def mask57 := fullMask 1 box321 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box321 ||| a) eq55
private noncomputable def box322 : List (Fin 29) := [1,6,10,16,20,23,28]
private noncomputable def box323 : List (Fin 29) := [3,8,11,14,16,21,28]
private noncomputable def box324 : List (Fin 29) := [1,8,13,15,16,26,28]
private noncomputable def box325 : List (Fin 29) := [1,3,14,15,21,27,28]
private noncomputable def box326 : List (Fin 29) := [3,8,12,13,15,23,28]
private noncomputable def box327 : List (Fin 29) := [1,9,12,15,18,22,28]
private noncomputable def box328 : List (Fin 29) := [1,8,13,16,18,23,27]
private noncomputable def box329 : List (Fin 29) := [1,10,13,16,18,22,27]
private noncomputable def box330 : List (Fin 29) := [1,9,10,15,22,23,27]
private noncomputable def box331 : List (Fin 29) := [1,9,14,15,18,23,27]
private noncomputable def box332 : List (Fin 29) := [6,8,10,14,16,19,28]
private noncomputable def box333 : List (Fin 29) := [3,7,10,13,16,23,28]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(812,box322),(667,box13),(4408,box321),(2175,box12),(667,box323),(203,box324),(58,box325),(145,box326),(87,box327),(87,box328),(203,box329),(957,box330),(435,box331),(464,box332),(406,box333)] [] 2842
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box334 : List (Fin 29) := [1,3,5,7,14,26,28]
private noncomputable def pos59 := box334 :: pos57
private noncomputable def neg59 := box334 :: neg44
private noncomputable def mask59 := fullMask 1 box334 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box334 ||| a) eq57
private noncomputable def box335 : List (Fin 29) := [2,6,13,16,19,24,25]
private noncomputable def box336 : List (Fin 29) := [6,10,11,13,16,21,25]
private noncomputable def box337 : List (Fin 29) := [2,11,12,16,19,23,24]
private noncomputable def box338 : List (Fin 29) := [2,9,12,15,19,22,25]
private noncomputable def box339 : List (Fin 29) := [2,9,13,15,18,22,25]
private noncomputable def box340 : List (Fin 29) := [2,8,11,15,19,21,27]
private noncomputable def box341 : List (Fin 29) := [6,9,11,13,18,21,24]
private noncomputable def box342 : List (Fin 29) := [6,8,10,15,18,21,24]
private noncomputable def box343 : List (Fin 29) := [4,10,12,16,18,21,23]
private noncomputable def box344 : List (Fin 29) := [6,9,12,13,16,19,27]
private noncomputable def box345 : List (Fin 29) := [6,10,12,16,17,20,23]
private noncomputable def box346 : List (Fin 29) := [2,6,11,14,19,23,27]
private noncomputable def box347 : List (Fin 29) := [2,9,11,16,19,22,25]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(29,box335),(609,box13),(841,box334),(87,box336),(145,box337),(261,box338),(87,box339),(116,box340),(348,box341),(58,box342),(232,box265),(203,box343),(29,box344),(203,box345),(29,box346),(116,box347)] [(29,box14)] 812
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box348 : List (Fin 29) := [1,4,8,15,18,21,23]
private noncomputable def pos61 := box348 :: pos59
private noncomputable def neg61 := box348 :: neg44
private noncomputable def mask61 := fullMask 1 box348 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box348 ||| a) eq59
private noncomputable def box349 : List (Fin 29) := [2,6,11,13,17,24,28]
private noncomputable def box350 : List (Fin 29) := [3,8,11,13,17,22,27]
private noncomputable def box351 : List (Fin 29) := [3,7,12,14,19,20,27]
private noncomputable def box352 : List (Fin 29) := [2,9,12,14,17,22,27]
private noncomputable def box353 : List (Fin 29) := [2,7,10,12,20,25,27]
private noncomputable def box354 : List (Fin 29) := [2,6,12,13,16,26,28]
private noncomputable def box355 : List (Fin 29) := [3,9,12,13,16,24,26]
private noncomputable def box356 : List (Fin 29) := [3,7,10,12,16,24,28]
private noncomputable def box357 : List (Fin 29) := [6,7,10,12,17,20,28]
private noncomputable def box358 : List (Fin 29) := [2,6,9,13,17,27,28]
private noncomputable def box359 : List (Fin 29) := [3,7,9,12,16,26,28]
private noncomputable def box360 : List (Fin 29) := [3,9,11,14,16,20,28]
private noncomputable def box361 : List (Fin 29) := [2,6,10,13,17,25,28]
private noncomputable def box362 : List (Fin 29) := [3,6,10,13,20,22,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(1508,box12),(3074,box348),(290,box349),(29,box350),(116,box351),(406,box352),(377,box353),(116,box354),(174,box265),(29,box355),(812,box356),(580,box101),(348,box357),(319,box358),(29,box359),(754,box13),(232,box360),(290,box361),(609,box362)] [] 2436
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box363 : List (Fin 29) := [1,3,7,13,18,23,25]
private noncomputable def pos63 := box363 :: pos61
private noncomputable def neg63 := box363 :: neg44
private noncomputable def mask63 := fullMask 1 box363 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box363 ||| a) eq61
private noncomputable def box364 : List (Fin 29) := [2,6,12,14,16,24,28]
private noncomputable def box365 : List (Fin 29) := [2,6,11,16,18,21,28]
private noncomputable def box366 : List (Fin 29) := [6,10,11,12,17,20,26]
private noncomputable def box367 : List (Fin 29) := [5,6,10,14,16,21,28]
private noncomputable def box368 : List (Fin 29) := [6,8,10,13,16,20,27]
private noncomputable def box369 : List (Fin 29) := [6,10,12,15,16,20,24]
private noncomputable def box370 : List (Fin 29) := [2,10,11,14,18,20,28]
private noncomputable def box371 : List (Fin 29) := [2,9,10,16,17,21,28]
private noncomputable def box372 : List (Fin 29) := [2,8,11,15,17,21,28]
private noncomputable def box373 : List (Fin 29) := [4,8,11,12,16,22,27]
private noncomputable def box374 : List (Fin 29) := [2,5,11,15,19,22,28]
private noncomputable def box375 : List (Fin 29) := [5,9,12,15,16,21,24]
private noncomputable def box376 : List (Fin 29) := [6,8,10,12,15,21,28]
private noncomputable def box377 : List (Fin 29) := [5,6,10,11,17,23,28]
private noncomputable def box378 : List (Fin 29) := [5,8,10,11,15,24,28]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(145,box364),(290,box365),(754,box12),(1885,box13),(3857,box363),(116,box366),(348,box367),(29,box368),(957,box369),(145,box370),(174,box371),(435,box372),(522,box373),(232,box374),(174,box375),(725,box376),(29,box377),(116,box378)] [] 2639
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box379 : List (Fin 29) := [2,3,6,12,16,21,28]
private noncomputable def pos65 := box379 :: pos63
private noncomputable def neg65 := box379 :: neg44
private noncomputable def mask65 := fullMask 1 box379 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box379 ||| a) eq63
private noncomputable def box380 : List (Fin 29) := [6,9,11,13,15,23,25]
private noncomputable def box381 : List (Fin 29) := [5,9,10,14,15,21,27]
private noncomputable def box382 : List (Fin 29) := [5,8,10,13,19,23,24]
private noncomputable def box383 : List (Fin 29) := [7,10,13,15,18,19,23]
private noncomputable def box384 : List (Fin 29) := [8,9,11,15,18,19,24]
private noncomputable def box385 : List (Fin 29) := [1,9,11,14,19,24,27]
private noncomputable def box386 : List (Fin 29) := [5,7,10,11,18,23,27]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(406,box379),(406,box13),(116,box12),(203,box265),(58,box380),(116,box381),(87,box382),(58,box383),(58,box384),(87,box385),(87,box386)] [] 406
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box387 : List (Fin 29) := [0,2,12,17,21,24,25]
private noncomputable def pos67 := box387 :: pos65
private noncomputable def neg67 := box387 :: neg44
private noncomputable def mask67 := fullMask 1 box387 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box387 ||| a) eq65
private noncomputable def box388 : List (Fin 29) := [5,7,9,11,14,18,22]
private noncomputable def pos68 := box388 :: pos65
private noncomputable def neg68 := box388 :: neg67
private noncomputable def mask68 := fullMask 1 box388 ||| mask65
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box388 ||| a) eq65
private noncomputable def box389 : List (Fin 29) := [3,4,9,15,19,24,28]
private noncomputable def box390 : List (Fin 29) := [1,4,14,16,20,26,27]
private noncomputable def box391 : List (Fin 29) := [1,3,11,16,21,27,28]
private noncomputable def box392 : List (Fin 29) := [2,3,10,15,20,27,28]
private noncomputable def box393 : List (Fin 29) := [2,6,10,15,16,25,28]
private noncomputable def box394 : List (Fin 29) := [3,5,10,15,16,24,28]
private noncomputable def box395 : List (Fin 29) := [3,4,12,15,16,27,28]
private noncomputable def box396 : List (Fin 29) := [3,6,11,13,16,26,27]
private noncomputable def box397 : List (Fin 29) := [1,4,9,16,20,27,28]
private noncomputable def box398 : List (Fin 29) := [1,6,10,13,19,27,28]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(493,box387),(783,box388),(29,box389),(58,box390),(116,box391),(435,box13),(87,box392),(116,box393),(87,box394),(58,box395),(145,box396),(29,box397),(87,box398)] [] 609
private theorem checked69 : leaf69.checkCount tally 6 376740 mask65 pos65 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos65 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq65 checked69
private noncomputable def box399 : List (Fin 29) := [1,6,9,13,15,23,25]
private noncomputable def pos70 := box399 :: pos68
private noncomputable def neg70 := box399 :: neg67
private noncomputable def mask70 : Nat := unionDigits% 29 1 1 mask53 [2,5,9,11,15,21,27] [2,4,7,12,17,20,24] [1,3,5,7,14,26,28] [1,4,8,15,18,21,23] [1,3,7,13,18,23,25] [2,3,6,12,16,21,28] [5,7,9,11,14,18,22] [1,6,9,13,15,23,25]
private theorem cached70 : fullMask 1 box399 ||| mask68 = mask70 := by decide +kernel
private theorem eq70 : fullUnion 1 pos70 = mask70 := (congrArg (fun a => fullMask 1 box399 ||| a) eq68).trans cached70
private noncomputable def box400 : List (Fin 29) := [4,8,11,12,18,20,27]
private noncomputable def box401 : List (Fin 29) := [3,7,10,12,19,22,27]
private noncomputable def box402 : List (Fin 29) := [5,7,12,14,18,21,24]
private noncomputable def box403 : List (Fin 29) := [3,5,11,14,18,21,28]
private noncomputable def box404 : List (Fin 29) := [5,9,10,12,18,19,28]
private noncomputable def box405 : List (Fin 29) := [3,5,9,12,19,24,28]
private noncomputable def box406 : List (Fin 29) := [2,5,11,16,19,21,28]
private noncomputable def box407 : List (Fin 29) := [3,7,11,15,18,19,28]
private noncomputable def box408 : List (Fin 29) := [3,5,12,16,18,21,27]
private noncomputable def box409 : List (Fin 29) := [4,7,10,12,18,20,28]
private noncomputable def box410 : List (Fin 29) := [2,5,11,14,19,24,27]
private noncomputable def box411 : List (Fin 29) := [3,8,11,12,19,21,27]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(116,box387),(899,box399),(29,box400),(522,box13),(87,box401),(58,box402),(174,box403),(58,box404),(58,box405),(116,box406),(145,box407),(87,box408),(58,box409),(87,box410),(58,box411)] [(29,box3)] 609
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box412 : List (Fin 29) := [2,4,7,10,13,23,28]
private noncomputable def pos72 := box412 :: pos70
private noncomputable def neg72 := box412 :: neg67
private noncomputable def mask72 := fullMask 1 box412 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box412 ||| a) eq70
private noncomputable def box413 : List (Fin 29) := [6,9,11,16,17,19,24]
private noncomputable def box414 : List (Fin 29) := [6,9,11,15,16,20,24]
private noncomputable def box415 : List (Fin 29) := [1,9,13,16,18,21,27]
private noncomputable def box416 : List (Fin 29) := [1,9,13,15,19,21,27]
private noncomputable def box417 : List (Fin 29) := [1,11,14,15,18,21,27]
private noncomputable def box418 : List (Fin 29) := [1,9,12,16,19,21,27]
private noncomputable def box419 : List (Fin 29) := [1,9,12,15,18,22,27]
private noncomputable def box420 : List (Fin 29) := [3,6,9,15,18,22,27]
private noncomputable def box421 : List (Fin 29) := [3,6,11,16,18,22,25]
private noncomputable def box422 : List (Fin 29) := [3,6,12,15,18,20,27]
private noncomputable def box423 : List (Fin 29) := [1,6,13,16,18,24,27]
private noncomputable def box424 : List (Fin 29) := [3,8,12,14,18,19,27]
private noncomputable def box425 : List (Fin 29) := [6,8,12,14,16,21,24]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(232,box387),(58,box413),(174,box414),(609,box412),(377,box13),(29,box265),(232,box12),(58,box415),(116,box416),(29,box417),(87,box418),(29,box419),(87,box420),(116,box421),(58,box422),(29,box423),(116,box424),(87,box425)] [] 609
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box426 : List (Fin 29) := [1,2,5,12,21,24,27]
private noncomputable def pos74 := box426 :: pos72
private noncomputable def neg74 := box426 :: neg67
private noncomputable def mask74 := fullMask 1 box426 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box426 ||| a) eq72
private noncomputable def box427 : List (Fin 29) := [4,8,12,15,16,19,26]
private noncomputable def box428 : List (Fin 29) := [8,9,12,15,16,20,23]
private noncomputable def box429 : List (Fin 29) := [3,6,10,14,16,22,28]
private noncomputable def box430 : List (Fin 29) := [3,7,9,14,16,22,28]
private noncomputable def box431 : List (Fin 29) := [6,9,11,13,17,19,25]
private noncomputable def box432 : List (Fin 29) := [6,7,10,15,18,19,26]
private noncomputable def box433 : List (Fin 29) := [7,10,11,16,18,19,23]
private noncomputable def box434 : List (Fin 29) := [7,9,11,14,15,19,26]
private noncomputable def box435 : List (Fin 29) := [5,10,11,14,15,18,28]
private noncomputable def box436 : List (Fin 29) := [6,8,11,15,18,20,23]
private noncomputable def box437 : List (Fin 29) := [6,7,11,15,18,22,23]
private noncomputable def box438 : List (Fin 29) := [3,7,10,14,18,23,25]
private noncomputable def box439 : List (Fin 29) := [4,9,10,13,16,19,28]
private noncomputable def box440 : List (Fin 29) := [3,9,14,16,19,20,23]
private noncomputable def box441 : List (Fin 29) := [3,9,12,14,16,20,26]
private noncomputable def box442 : List (Fin 29) := [3,9,11,13,17,19,28]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(203,box427),(29,box428),(2262,box13),(1479,box429),(348,box430),(3248,box426),(609,box431),(29,box432),(232,box433),(986,box265),(696,box434),(58,box435),(783,box436),(290,box437),(667,box438),(783,box439),(116,box440),(58,box441),(580,box442)] [] 3248
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box443 : List (Fin 29) := [3,6,9,13,16,19,24]
private noncomputable def pos76 := box443 :: pos74
private noncomputable def neg76 := box443 :: neg67
private noncomputable def mask76 := fullMask 1 box443 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box443 ||| a) eq74
private noncomputable def box444 : List (Fin 29) := [2,8,11,14,15,23,28]
private noncomputable def box445 : List (Fin 29) := [5,7,9,11,18,22,27]
private noncomputable def box446 : List (Fin 29) := [5,7,10,12,15,21,28]
private noncomputable def box447 : List (Fin 29) := [1,7,11,14,18,23,28]
private noncomputable def box448 : List (Fin 29) := [1,7,10,14,18,24,28]
private noncomputable def box449 : List (Fin 29) := [1,5,10,14,18,27,28]
private noncomputable def box450 : List (Fin 29) := [4,7,10,13,15,23,27]
private noncomputable def box451 : List (Fin 29) := [1,5,12,15,21,23,27]
private noncomputable def box452 : List (Fin 29) := [2,5,10,15,21,23,26]
private noncomputable def box453 : List (Fin 29) := [2,10,11,12,15,25,28]
private noncomputable def box454 : List (Fin 29) := [2,7,11,13,18,23,27]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(116,box387),(406,box443),(29,box444),(377,box13),(29,box445),(116,box446),(87,box447),(58,box12),(29,box448),(58,box449),(29,box450),(87,box451),(58,box452),(87,box453),(116,box454)] [] 406
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box455 : List (Fin 29) := [2,3,10,14,18,19,25]
private noncomputable def pos78 := box455 :: pos76
private noncomputable def neg78 := box455 :: neg67
private noncomputable def mask78 := fullMask 1 box455 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box455 ||| a) eq76
private noncomputable def box456 : List (Fin 29) := [1,5,11,15,21,23,27]
private noncomputable def box457 : List (Fin 29) := [6,7,10,12,15,24,26]
private noncomputable def box458 : List (Fin 29) := [4,7,11,13,16,21,26]
private noncomputable def box459 : List (Fin 29) := [1,6,9,13,20,24,28]
private noncomputable def box460 : List (Fin 29) := [1,6,12,13,18,24,28]
private noncomputable def box461 : List (Fin 29) := [6,9,12,14,16,19,24]
private noncomputable def box462 : List (Fin 29) := [5,7,9,12,15,22,28]
private noncomputable def box463 : List (Fin 29) := [5,7,9,11,16,22,28]
private noncomputable def box464 : List (Fin 29) := [5,7,8,13,16,23,27]
private noncomputable def box465 : List (Fin 29) := [3,6,11,12,16,23,28]
private noncomputable def box466 : List (Fin 29) := [1,9,12,15,16,24,27]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(87,box456),(29,box387),(174,box455),(174,box13),(29,box457),(58,box458),(58,box459),(29,box460),(29,box461),(58,box462),(29,box463),(29,box464),(29,box465),(29,box466)] [] 203
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box467 : List (Fin 29) := [4,6,9,10,15,19,27]
private noncomputable def pos80 := box467 :: pos78
private noncomputable def neg80 := box467 :: neg67
private noncomputable def mask80 := fullMask 1 box467 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box467 ||| a) eq78
private noncomputable def box468 : List (Fin 29) := [1,5,11,13,22,23,28]
private noncomputable def box469 : List (Fin 29) := [1,5,11,16,19,22,28]
private noncomputable def box470 : List (Fin 29) := [3,7,13,16,18,22,23]
private noncomputable def box471 : List (Fin 29) := [3,6,12,14,16,20,28]
private noncomputable def box472 : List (Fin 29) := [3,7,10,14,16,20,28]
private noncomputable def box473 : List (Fin 29) := [3,7,13,14,15,20,28]
private noncomputable def box474 : List (Fin 29) := [3,7,11,13,16,23,26]
private noncomputable def box475 : List (Fin 29) := [2,5,11,13,18,23,28]
private noncomputable def box476 : List (Fin 29) := [1,7,10,14,18,23,28]
private noncomputable def box477 : List (Fin 29) := [1,8,11,15,16,23,28]
private noncomputable def box478 : List (Fin 29) := [1,8,11,14,18,21,28]
private noncomputable def box479 : List (Fin 29) := [3,5,8,13,20,22,28]
private noncomputable def box480 : List (Fin 29) := [3,7,9,14,16,23,27]
private noncomputable def box481 : List (Fin 29) := [5,8,12,14,16,22,23]
private noncomputable def box482 : List (Fin 29) := [3,5,8,14,19,22,28]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(87,box468),(29,box469),(696,box387),(725,box467),(493,box13),(29,box470),(87,box471),(145,box472),(58,box473),(319,box474),(116,box265),(116,box475),(58,box476),(29,box477),(116,box478),(29,box479),(87,box480),(87,box481),(58,box482)] [] 812
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box483 : List (Fin 29) := [4,10,11,13,14,18,19]
private noncomputable def pos82 := box483 :: pos80
private noncomputable def neg82 := box483 :: neg67
private noncomputable def mask82 := fullMask 1 box483 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box483 ||| a) eq80
private noncomputable def box484 : List (Fin 29) := [1,5,8,15,22,25,27]
private noncomputable def box485 : List (Fin 29) := [1,5,8,14,20,24,28]
private noncomputable def box486 : List (Fin 29) := [1,5,8,12,22,25,28]
private noncomputable def box487 : List (Fin 29) := [3,8,9,11,16,26,27]
private noncomputable def box488 : List (Fin 29) := [3,6,9,12,17,24,27]
private noncomputable def box489 : List (Fin 29) := [2,3,9,16,22,24,27]
private noncomputable def box490 : List (Fin 29) := [1,6,7,16,21,23,28]
private noncomputable def box491 : List (Fin 29) := [3,7,9,13,15,23,28]
private noncomputable def box492 : List (Fin 29) := [2,3,6,15,23,26,28]
private noncomputable def box493 : List (Fin 29) := [3,6,9,15,19,21,26]
private noncomputable def box494 : List (Fin 29) := [1,3,8,15,21,26,28]
private noncomputable def box495 : List (Fin 29) := [5,7,9,12,16,24,26]
private noncomputable def box496 : List (Fin 29) := [1,7,9,16,20,24,26]
private noncomputable def box497 : List (Fin 29) := [1,7,9,15,20,23,27]
private noncomputable def box498 : List (Fin 29) := [2,5,7,12,20,25,28]
private noncomputable def box499 : List (Fin 29) := [3,6,9,11,20,23,27]
private noncomputable def box500 : List (Fin 29) := [3,6,10,15,16,22,27]
private noncomputable def box501 : List (Fin 29) := [3,6,8,14,16,23,28]
private noncomputable def box502 : List (Fin 29) := [3,6,12,15,16,24,25]
private noncomputable def box503 : List (Fin 29) := [3,6,8,12,20,23,27]
private noncomputable def box504 : List (Fin 29) := [2,6,9,13,16,25,28]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(18502,box484),(1798,box485),(4263,box486),(2639,box12),(43877,box13),(78880,box483),(3683,box487),(12064,box488),(17400,box489),(31668,box490),(41789,box387),(5974,box491),(10846,box492),(6786,box493),(8062,box494),(11832,box495),(580,box496),(23432,box497),(14819,box498),(3103,box499),(9425,box500),(7424,box501),(2842,box502),(696,box503),(3451,box504)] [] 88305
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box505 : List (Fin 29) := [4,7,9,11,13,18,28]
private noncomputable def pos84 := box505 :: pos82
private noncomputable def neg84 := box505 :: neg67
private noncomputable def mask84 := fullMask 1 box505 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box505 ||| a) eq82
private noncomputable def box506 : List (Fin 29) := [2,9,13,16,19,20,23]
private noncomputable def box507 : List (Fin 29) := [1,6,8,14,20,23,28]
private noncomputable def box508 : List (Fin 29) := [3,9,10,14,18,20,25]
private noncomputable def box509 : List (Fin 29) := [2,5,10,15,20,21,27]
private noncomputable def box510 : List (Fin 29) := [5,9,10,14,15,21,25]
private noncomputable def box511 : List (Fin 29) := [3,6,9,15,16,23,27]
private noncomputable def box512 : List (Fin 29) := [3,6,12,14,16,22,26]
private noncomputable def box513 : List (Fin 29) := [3,6,12,15,16,21,26]
private noncomputable def box514 : List (Fin 29) := [3,5,10,15,16,23,27]
private noncomputable def box515 : List (Fin 29) := [2,7,13,14,16,22,26]
private noncomputable def box516 : List (Fin 29) := [2,6,10,13,19,22,27]
private noncomputable def box517 : List (Fin 29) := [1,6,11,15,19,23,26]
private noncomputable def box518 : List (Fin 29) := [2,6,12,15,19,22,24]
private noncomputable def box519 : List (Fin 29) := [1,6,10,15,19,23,27]
private noncomputable def box520 : List (Fin 29) := [1,8,15,16,19,21,24]
private noncomputable def box521 : List (Fin 29) := [3,8,10,15,16,22,25]
private noncomputable def box522 : List (Fin 29) := [3,7,10,13,21,22,24]
private noncomputable def box523 : List (Fin 29) := [3,7,10,14,19,22,24]
private noncomputable def box524 : List (Fin 29) := [5,8,10,14,16,21,24]
private noncomputable def box525 : List (Fin 29) := [3,5,13,14,19,21,25]
private noncomputable def box526 : List (Fin 29) := [2,6,13,16,19,20,25]
private noncomputable def box527 : List (Fin 29) := [2,8,12,14,16,20,27]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(3480,box506),(21750,box507),(64235,box387),(52461,box13),(21721,box12),(1276,box508),(4727,box509),(725,box510),(74472,box505),(16269,box511),(10614,box512),(10614,box513),(30334,box514),(783,box515),(10121,box516),(29,box517),(348,box518),(24360,box519),(7888,box520),(928,box521),(29,box522),(20938,box523),(2784,box524),(5220,box525),(2117,box526),(10411,box527)] [] 96222
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box528 : List (Fin 29) := [3,5,7,11,19,23,26]
private noncomputable def pos86 := box528 :: pos84
private noncomputable def neg86 := box528 :: neg67
private noncomputable def mask86 : Nat := unionDigits% 29 1 1 mask70 [2,4,7,10,13,23,28] [1,2,5,12,21,24,27] [3,6,9,13,16,19,24] [2,3,10,14,18,19,25] [4,6,9,10,15,19,27] [4,10,11,13,14,18,19] [4,7,9,11,13,18,28] [3,5,7,11,19,23,26]
private theorem cached86 : fullMask 1 box528 ||| mask84 = mask86 := by decide +kernel
private theorem eq86 : fullUnion 1 pos86 = mask86 := (congrArg (fun a => fullMask 1 box528 ||| a) eq84).trans cached86
private noncomputable def box529 : List (Fin 29) := [1,6,10,13,18,23,28]
private noncomputable def box530 : List (Fin 29) := [1,5,12,14,16,24,28]
private noncomputable def box531 : List (Fin 29) := [1,6,12,14,15,25,28]
private noncomputable def box532 : List (Fin 29) := [4,7,10,13,15,20,28]
private noncomputable def box533 : List (Fin 29) := [2,4,10,15,16,24,28]
private noncomputable def box534 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def box535 : List (Fin 29) := [2,8,12,15,18,20,24]
private noncomputable def box536 : List (Fin 29) := [2,6,10,14,18,20,28]
private noncomputable def box537 : List (Fin 29) := [2,6,11,15,18,22,25]
private noncomputable def box538 : List (Fin 29) := [3,6,9,14,17,21,27]
private noncomputable def box539 : List (Fin 29) := [2,6,9,12,18,24,27]
private noncomputable def box540 : List (Fin 29) := [2,6,9,14,18,22,27]
private noncomputable def box541 : List (Fin 29) := [1,6,9,14,19,22,28]
private noncomputable def box542 : List (Fin 29) := [3,9,11,14,16,20,25]
private noncomputable def box543 : List (Fin 29) := [4,6,11,15,18,20,24]
private noncomputable def box544 : List (Fin 29) := [1,6,10,15,19,22,27]
private noncomputable def box545 : List (Fin 29) := [3,6,11,15,18,21,24]
private noncomputable def box546 : List (Fin 29) := [1,9,12,15,16,21,27]
private noncomputable def box547 : List (Fin 29) := [1,5,10,14,17,24,28]
private noncomputable def box548 : List (Fin 29) := [2,6,9,15,16,22,28]
private noncomputable def box549 : List (Fin 29) := [2,9,12,13,15,20,28]
private noncomputable def box550 : List (Fin 29) := [3,8,11,15,17,19,25]
private noncomputable def box551 : List (Fin 29) := [3,9,12,14,15,18,28]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(12325,box13),(17661,box528),(5684,box529),(3103,box530),(116,box531),(261,box532),(2088,box533),(7975,box534),(2001,box535),(2175,box536),(1305,box537),(5597,box387),(5423,box265),(1798,box538),(1102,box539),(4002,box540),(2059,box541),(1885,box542),(696,box543),(2581,box544),(754,box545),(7221,box546),(2581,box547),(1073,box548),(4002,box549),(1044,box550),(203,box551)] [] 23345
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box552 : List (Fin 29) := [1,7,8,16,18,22,27]
private noncomputable def box553 : List (Fin 29) := [1,7,8,14,16,23,28]
private noncomputable def box554 : List (Fin 29) := [1,7,8,11,21,24,27]
private noncomputable def box555 : List (Fin 29) := [1,6,9,12,18,23,28]
private noncomputable def box556 : List (Fin 29) := [3,4,5,15,20,23,28]
private noncomputable def box557 : List (Fin 29) := [3,4,5,13,22,26,27]
private noncomputable def box558 : List (Fin 29) := [3,4,5,10,21,27,28]
private noncomputable def box559 : List (Fin 29) := [2,3,5,13,22,25,28]
private noncomputable def box560 : List (Fin 29) := [3,4,5,17,19,23,28]
private noncomputable def box561 : List (Fin 29) := [5,6,10,13,16,22,24]
private noncomputable def box562 : List (Fin 29) := [2,6,10,11,16,25,27]
private noncomputable def box563 : List (Fin 29) := [6,9,11,14,15,16,26]
private noncomputable def box564 : List (Fin 29) := [5,6,11,14,16,19,25]
private noncomputable def box565 : List (Fin 29) := [0,3,6,15,22,27,28]
private noncomputable def box566 : List (Fin 29) := [3,8,10,13,15,20,26]
private noncomputable def box567 : List (Fin 29) := [3,9,10,13,14,20,27]
private noncomputable def box568 : List (Fin 29) := [1,4,11,15,19,21,27]
private noncomputable def box569 : List (Fin 29) := [1,5,10,14,19,24,26]
private noncomputable def box570 : List (Fin 29) := [2,7,14,15,18,19,23]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(3596,box552),(696,box553),(4959,box554),(15080,box555),(1508,box556),(870,box557),(406,box558),(2059,box559),(7076,box560),(15022,box387),(8497,box561),(1421,box562),(6467,box563),(7540,box564),(1392,box565),(7163,box566),(7743,box567),(11803,box13),(7830,box568),(1914,box569),(3857,box570)] [] 28217
private theorem checked88 : leaf88.checkCount tally 6 376740 mask86 pos86 neg67 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq86 checked88
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg67 := SignCertificate.splitExcludes box528 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg67 := SignCertificate.splitExcludes box505 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg67 := SignCertificate.splitExcludes box483 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg67 := SignCertificate.splitExcludes box467 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg67 := SignCertificate.splitExcludes box455 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg67 := SignCertificate.splitExcludes box443 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg67 := SignCertificate.splitExcludes box426 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg67 := SignCertificate.splitExcludes box412 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg67 := SignCertificate.splitExcludes box399 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.splitExcludes box388 (by decide) ok70 ok69
private noncomputable def box571 : List (Fin 29) := [1,3,5,12,16,25,28]
private noncomputable def pos89 := box571 :: pos67
private noncomputable def neg89 := box571 :: neg44
private noncomputable def mask89 : Nat := unionDigits% 29 1 1 mask53 [2,5,9,11,15,21,27] [2,4,7,12,17,20,24] [1,3,5,7,14,26,28] [1,4,8,15,18,21,23] [1,3,7,13,18,23,25] [2,3,6,12,16,21,28] [0,2,12,17,21,24,25] [1,3,5,12,16,25,28]
private theorem cached89 : fullMask 1 box571 ||| mask67 = mask89 := by decide +kernel
private theorem eq89 : fullUnion 1 pos89 = mask89 := (congrArg (fun a => fullMask 1 box571 ||| a) eq67).trans cached89
private noncomputable def box572 : List (Fin 29) := [6,9,11,14,15,23,24]
private noncomputable def box573 : List (Fin 29) := [6,9,11,14,18,19,24]
private noncomputable def box574 : List (Fin 29) := [7,9,12,14,15,21,24]
private noncomputable def box575 : List (Fin 29) := [5,9,10,15,19,21,23]
private noncomputable def box576 : List (Fin 29) := [2,6,12,15,19,21,27]
private noncomputable def box577 : List (Fin 29) := [2,10,11,13,19,21,27]
private noncomputable def box578 : List (Fin 29) := [2,7,10,14,17,24,27]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(203,box571),(29,box572),(58,box573),(203,box13),(87,box454),(58,box574),(87,box575),(29,box576),(29,box577),(58,box578)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask67 pos67 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos67 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq67 checked90
private noncomputable def box579 : List (Fin 29) := [3,5,11,13,14,18,25]
private noncomputable def pos91 := box579 :: pos89
private noncomputable def neg91 := box579 :: neg44
private noncomputable def mask91 := fullMask 1 box579 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box579 ||| a) eq89
private noncomputable def box580 : List (Fin 29) := [1,10,12,15,17,23,27]
private noncomputable def box581 : List (Fin 29) := [2,7,9,12,19,23,28]
private noncomputable def box582 : List (Fin 29) := [2,7,9,15,16,24,28]
private noncomputable def box583 : List (Fin 29) := [6,9,10,14,16,21,24]
private noncomputable def box584 : List (Fin 29) := [1,6,12,15,20,23,27]
private noncomputable def box585 : List (Fin 29) := [2,6,10,14,19,23,27]
private noncomputable def box586 : List (Fin 29) := [1,6,10,15,21,24,27]
private noncomputable def box587 : List (Fin 29) := [1,7,12,16,19,21,28]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(203,box13),(203,box579),(29,box580),(116,box581),(58,box582),(29,box583),(29,box584),(29,box585),(116,box586),(29,box587)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box588 : List (Fin 29) := [3,7,10,12,13,20,22]
private noncomputable def pos93 := box588 :: pos91
private noncomputable def neg93 := box588 :: neg44
private noncomputable def mask93 := fullMask 1 box588 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box588 ||| a) eq91
private noncomputable def box589 : List (Fin 29) := [2,6,9,15,17,23,28]
private noncomputable def box590 : List (Fin 29) := [2,6,8,13,18,25,28]
private noncomputable def box591 : List (Fin 29) := [6,9,12,15,16,18,25]
private noncomputable def box592 : List (Fin 29) := [4,6,9,15,17,21,27]
private noncomputable def box593 : List (Fin 29) := [1,8,15,16,18,21,27]
private noncomputable def box594 : List (Fin 29) := [2,4,9,16,21,24,27]
private noncomputable def box595 : List (Fin 29) := [2,4,13,16,18,24,27]
private noncomputable def box596 : List (Fin 29) := [2,5,9,16,19,24,27]
private noncomputable def box597 : List (Fin 29) := [1,5,11,15,18,25,28]
private noncomputable def box598 : List (Fin 29) := [1,6,10,15,18,24,28]
private noncomputable def box599 : List (Fin 29) := [1,6,9,14,19,25,28]
private noncomputable def box600 : List (Fin 29) := [1,6,9,16,20,25,27]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(290,box12),(29,box265),(638,box588),(406,box13),(174,box589),(58,box590),(29,box591),(29,box592),(87,box593),(29,box594),(116,box595),(232,box596),(87,box597),(203,box598),(87,box599),(29,box600)] [] 609
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box601 : List (Fin 29) := [1,3,6,11,21,23,27]
private noncomputable def pos95 := box601 :: pos93
private noncomputable def neg95 := box601 :: neg44
private noncomputable def mask95 := fullMask 1 box601 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box601 ||| a) eq93
private noncomputable def box602 : List (Fin 29) := [7,9,12,14,16,18,25]
private noncomputable def box603 : List (Fin 29) := [4,8,10,13,16,19,28]
private noncomputable def box604 : List (Fin 29) := [2,8,10,14,15,24,28]
private noncomputable def box605 : List (Fin 29) := [4,10,12,15,17,19,24]
private noncomputable def box606 : List (Fin 29) := [2,8,10,16,19,22,25]
private noncomputable def box607 : List (Fin 29) := [2,8,12,15,18,19,28]
private noncomputable def box608 : List (Fin 29) := [2,5,9,13,19,24,28]
private noncomputable def box609 : List (Fin 29) := [2,7,9,13,16,25,28]
private noncomputable def box610 : List (Fin 29) := [2,5,13,14,16,24,28]
private noncomputable def box611 : List (Fin 29) := [5,9,12,14,15,19,26]
private noncomputable def box612 : List (Fin 29) := [2,5,13,15,18,24,26]
private noncomputable def box613 : List (Fin 29) := [5,8,10,15,17,20,24]
private noncomputable def box614 : List (Fin 29) := [5,7,10,12,16,20,28]
private noncomputable def box615 : List (Fin 29) := [2,5,10,14,19,22,28]
private noncomputable def box616 : List (Fin 29) := [5,8,12,13,16,20,25]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(406,box13),(609,box601),(203,box602),(203,box265),(87,box603),(29,box604),(116,box605),(58,box606),(87,box607),(29,box608),(116,box609),(29,box610),(87,box611),(116,box612),(87,box613),(87,box614),(145,box615),(29,box616)] [] 609
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box617 : List (Fin 29) := [1,3,11,15,16,19,28]
private noncomputable def pos97 := box617 :: pos95
private noncomputable def neg97 := box617 :: neg44
private noncomputable def mask97 := fullMask 1 box617 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box617 ||| a) eq95
private noncomputable def box618 : List (Fin 29) := [2,5,9,13,21,25,27]
private noncomputable def box619 : List (Fin 29) := [5,6,9,14,20,23,24]
private noncomputable def box620 : List (Fin 29) := [5,6,10,14,18,23,24]
private noncomputable def box621 : List (Fin 29) := [4,7,11,12,20,21,25]
private noncomputable def box622 : List (Fin 29) := [2,6,10,12,20,24,27]
private noncomputable def box623 : List (Fin 29) := [2,9,11,12,18,24,26]
private noncomputable def box624 : List (Fin 29) := [5,8,10,13,14,23,26]
private noncomputable def box625 : List (Fin 29) := [5,7,10,13,14,23,27]
private noncomputable def box626 : List (Fin 29) := [2,7,10,14,21,23,25]
private noncomputable def box627 : List (Fin 29) := [6,7,9,12,18,22,25]
private noncomputable def box628 : List (Fin 29) := [2,6,9,14,18,24,27]
private noncomputable def box629 : List (Fin 29) := [4,9,10,13,18,21,24]
private noncomputable def box630 : List (Fin 29) := [5,8,10,12,17,21,25]
private noncomputable def box631 : List (Fin 29) := [5,7,10,13,17,23,24]
private noncomputable def box632 : List (Fin 29) := [4,6,9,13,18,21,27]
private noncomputable def box633 : List (Fin 29) := [2,5,12,13,20,23,27]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(203,box618),(1218,box617),(58,box12),(174,box265),(986,box13),(116,box619),(58,box620),(58,box621),(261,box622),(58,box623),(116,box624),(174,box625),(232,box626),(377,box627),(290,box628),(58,box629),(116,box630),(203,box631),(116,box632),(174,box633)] [] 1218
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box634 : List (Fin 29) := [3,5,6,10,13,23,28]
private noncomputable def pos99 := box634 :: pos97
private noncomputable def neg99 := box634 :: neg44
private noncomputable def mask99 := fullMask 1 box634 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box634 ||| a) eq97
private noncomputable def box635 : List (Fin 29) := [2,9,12,16,18,21,24]
private noncomputable def box636 : List (Fin 29) := [4,9,11,15,16,19,25]
private noncomputable def box637 : List (Fin 29) := [2,9,12,14,16,22,26]
private noncomputable def box638 : List (Fin 29) := [1,8,12,16,18,21,27]
private noncomputable def box639 : List (Fin 29) := [1,9,11,14,17,24,27]
private noncomputable def box640 : List (Fin 29) := [2,7,11,16,18,20,27]
private noncomputable def box641 : List (Fin 29) := [2,9,11,14,19,21,25]
private noncomputable def box642 : List (Fin 29) := [2,7,11,14,18,21,27]
private noncomputable def box643 : List (Fin 29) := [1,11,12,15,19,21,26]
private noncomputable def box644 : List (Fin 29) := [1,7,11,15,19,24,26]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(87,box265),(174,box13),(203,box634),(29,box635),(29,box636),(29,box637),(29,box638),(29,box639),(29,box640),(87,box641),(29,box642),(29,box643),(58,box644)] [] 203
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box645 : List (Fin 29) := [2,7,9,12,14,23,25]
private noncomputable def pos101 := box645 :: pos99
private noncomputable def neg101 := box645 :: neg44
private noncomputable def mask101 := fullMask 1 box645 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box645 ||| a) eq99
private noncomputable def box646 : List (Fin 29) := [2,5,10,16,18,21,28]
private noncomputable def box647 : List (Fin 29) := [5,6,11,13,15,21,27]
private noncomputable def box648 : List (Fin 29) := [5,6,10,13,16,21,26]
private noncomputable def box649 : List (Fin 29) := [3,6,12,13,16,22,27]
private noncomputable def box650 : List (Fin 29) := [1,3,13,16,20,24,28]
private noncomputable def box651 : List (Fin 29) := [1,6,11,15,18,24,27]
private noncomputable def box652 : List (Fin 29) := [3,6,11,16,19,21,24]
private noncomputable def box653 : List (Fin 29) := [3,5,10,15,17,21,28]
private noncomputable def box654 : List (Fin 29) := [3,10,12,13,16,19,27]
private noncomputable def box655 : List (Fin 29) := [3,5,12,15,18,20,27]
private noncomputable def box656 : List (Fin 29) := [1,5,11,16,19,24,27]
private noncomputable def box657 : List (Fin 29) := [1,5,10,13,18,27,28]
private noncomputable def box658 : List (Fin 29) := [1,6,10,13,19,24,28]
private noncomputable def box659 : List (Fin 29) := [3,7,11,15,16,19,28]
private noncomputable def box660 : List (Fin 29) := [3,8,11,13,16,19,28]
private noncomputable def box661 : List (Fin 29) := [1,5,10,16,19,23,28]
private noncomputable def box662 : List (Fin 29) := [4,6,10,15,16,19,28]
private noncomputable def box663 : List (Fin 29) := [1,9,13,15,18,21,26]
private noncomputable def box664 : List (Fin 29) := [1,6,12,14,18,22,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(3045,box13),(3045,box645),(203,box646),(348,box647),(87,box648),(58,box649),(174,box650),(899,box651),(1073,box652),(87,box12),(116,box265),(1073,box653),(406,box654),(174,box655),(551,box656),(522,box657),(435,box658),(87,box659),(203,box660),(203,box661),(203,box662),(319,box663),(145,box664)] [] 3248
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box665 : List (Fin 29) := [3,7,10,15,16,19,23]
private noncomputable def pos103 := box665 :: pos101
private noncomputable def neg103 := box665 :: neg44
private noncomputable def mask103 := fullMask 1 box665 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box665 ||| a) eq101
private noncomputable def box666 : List (Fin 29) := [2,6,11,14,18,21,27]
private noncomputable def box667 : List (Fin 29) := [2,8,10,13,18,21,27]
private noncomputable def box668 : List (Fin 29) := [2,5,10,12,18,24,28]
private noncomputable def box669 : List (Fin 29) := [1,6,9,13,18,25,28]
private noncomputable def box670 : List (Fin 29) := [1,5,11,12,21,24,28]
private noncomputable def box671 : List (Fin 29) := [1,6,9,11,21,25,28]
private noncomputable def box672 : List (Fin 29) := [2,6,11,12,18,24,27]
private noncomputable def box673 : List (Fin 29) := [5,8,9,13,14,22,27]
private noncomputable def box674 : List (Fin 29) := [1,7,9,13,21,24,27]
private noncomputable def box675 : List (Fin 29) := [2,6,9,14,16,24,28]
private noncomputable def box676 : List (Fin 29) := [5,7,10,12,14,22,27]
private noncomputable def box677 : List (Fin 29) := [5,8,9,12,16,22,25]
private noncomputable def box678 : List (Fin 29) := [1,5,12,13,21,24,27]
private noncomputable def box679 : List (Fin 29) := [2,5,10,13,16,25,28]
private noncomputable def box680 : List (Fin 29) := [5,9,10,12,15,21,25]
private noncomputable def box681 : List (Fin 29) := [2,7,9,13,18,23,27]
private noncomputable def box682 : List (Fin 29) := [2,4,9,12,20,25,28]
private noncomputable def box683 : List (Fin 29) := [2,8,12,14,15,23,27]
private noncomputable def box684 : List (Fin 29) := [4,8,11,12,14,22,27]
private noncomputable def box685 : List (Fin 29) := [3,8,9,12,16,24,27]
private noncomputable def box686 : List (Fin 29) := [2,5,9,14,17,24,28]
private noncomputable def box687 : List (Fin 29) := [2,9,12,14,17,22,24]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(2958,box12),(841,box265),(10643,box13),(12354,box665),(5249,box666),(116,box667),(609,box668),(5800,box669),(2233,box670),(290,box671),(1392,box672),(232,box673),(783,box674),(261,box675),(29,box676),(290,box677),(3886,box678),(899,box679),(435,box680),(435,box681),(1479,box682),(203,box683),(870,box684),(638,box685),(1421,box686),(928,box687)] [(1450,box1)] 12992
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box688 : List (Fin 29) := [5,6,9,13,16,21,24]
private noncomputable def pos105 := box688 :: pos103
private noncomputable def neg105 := box688 :: neg44
private noncomputable def mask105 : Nat := unionDigits% 29 1 1 mask89 [3,5,11,13,14,18,25] [3,7,10,12,13,20,22] [1,3,6,11,21,23,27] [1,3,11,15,16,19,28] [3,5,6,10,13,23,28] [2,7,9,12,14,23,25] [3,7,10,15,16,19,23] [5,6,9,13,16,21,24]
private theorem cached105 : fullMask 1 box688 ||| mask103 = mask105 := by decide +kernel
private theorem eq105 : fullUnion 1 pos105 = mask105 := (congrArg (fun a => fullMask 1 box688 ||| a) eq103).trans cached105
private noncomputable def box689 : List (Fin 29) := [2,6,11,12,16,23,28]
private noncomputable def box690 : List (Fin 29) := [2,5,10,13,18,23,27]
private noncomputable def box691 : List (Fin 29) := [5,7,10,12,15,19,27]
private noncomputable def box692 : List (Fin 29) := [1,3,11,15,19,25,28]
private noncomputable def box693 : List (Fin 29) := [1,7,11,14,16,25,27]
private noncomputable def box694 : List (Fin 29) := [2,7,12,14,18,23,24]
private noncomputable def box695 : List (Fin 29) := [3,6,9,12,16,24,27]
private noncomputable def box696 : List (Fin 29) := [1,7,10,14,18,21,28]
private noncomputable def box697 : List (Fin 29) := [2,3,10,14,18,25,28]
private noncomputable def box698 : List (Fin 29) := [1,7,11,14,19,21,27]
private noncomputable def box699 : List (Fin 29) := [3,7,10,13,15,23,27]
private noncomputable def box700 : List (Fin 29) := [2,9,12,15,16,21,25]
private noncomputable def box701 : List (Fin 29) := [2,6,11,14,18,23,25]
private noncomputable def box702 : List (Fin 29) := [5,9,12,13,15,19,23]
private noncomputable def box703 : List (Fin 29) := [2,7,10,13,19,23,25]
private noncomputable def box704 : List (Fin 29) := [2,7,10,12,15,24,28]
private noncomputable def box705 : List (Fin 29) := [3,9,12,14,16,21,24]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(29,box689),(116,box690),(406,box13),(58,box691),(203,box692),(29,box693),(174,box688),(58,box694),(116,box695),(116,box696),(29,box697),(58,box698),(29,box699),(29,box700),(87,box701),(58,box702),(29,box703),(29,box704),(29,box705)] [] 406
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box706 : List (Fin 29) := [1,5,10,13,18,22,27]
private noncomputable def box707 : List (Fin 29) := [1,5,10,12,21,23,25]
private noncomputable def box708 : List (Fin 29) := [1,5,9,15,19,23,25]
private noncomputable def box709 : List (Fin 29) := [2,5,8,11,19,22,27]
private noncomputable def box710 : List (Fin 29) := [0,6,7,16,21,24,27]
private noncomputable def box711 : List (Fin 29) := [0,6,7,18,20,24,27]
private noncomputable def box712 : List (Fin 29) := [0,4,8,11,22,25,28]
private noncomputable def box713 : List (Fin 29) := [2,4,12,15,16,20,27]
private noncomputable def box714 : List (Fin 29) := [4,8,12,13,15,16,25]
private noncomputable def box715 : List (Fin 29) := [4,9,11,13,14,15,27]
private noncomputable def box716 : List (Fin 29) := [7,9,12,14,15,16,20]
private noncomputable def box717 : List (Fin 29) := [4,10,13,14,16,17,20]
private noncomputable def box718 : List (Fin 29) := [2,3,12,16,18,21,25]
private noncomputable def box719 : List (Fin 29) := [2,3,8,16,18,23,26]
private noncomputable def box720 : List (Fin 29) := [2,3,13,17,18,20,25]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(754,box706),(2233,box707),(1943,box708),(1450,box709),(1972,box710),(1160,box711),(928,box712),(174,box713),(203,box714),(1682,box715),(435,box716),(1073,box717),(1015,box718),(580,box719),(1218,box720)] [] 4060
private theorem checked107 : leaf107.checkCount tally 6 376740 mask105 pos105 neg44 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq105 checked107
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg44 := SignCertificate.splitExcludes box688 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg44 := SignCertificate.splitExcludes box665 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg44 := SignCertificate.splitExcludes box645 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg44 := SignCertificate.splitExcludes box634 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg44 := SignCertificate.splitExcludes box617 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg44 := SignCertificate.splitExcludes box601 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg44 := SignCertificate.splitExcludes box588 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg44 := SignCertificate.splitExcludes box579 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos67 neg44 := SignCertificate.splitExcludes box571 (by decide) ok91 ok90
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg44 := SignCertificate.splitExcludes box387 (by decide) ok89 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg44 := SignCertificate.splitExcludes box379 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg44 := SignCertificate.splitExcludes box363 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg44 := SignCertificate.splitExcludes box348 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg44 := SignCertificate.splitExcludes box334 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg44 := SignCertificate.splitExcludes box321 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg44 := SignCertificate.splitExcludes box311 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg44 := SignCertificate.splitExcludes box302 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg44 := SignCertificate.splitExcludes box294 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg44 := SignCertificate.splitExcludes box285 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg44 := SignCertificate.splitExcludes box273 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.splitExcludes box266 (by decide) ok47 ok46
private noncomputable def box721 : List (Fin 29) := [1,3,7,12,16,23,27]
private noncomputable def pos108 := box721 :: pos44
private noncomputable def neg108 := box721 :: seedNeg
private noncomputable def mask108 := fullMask 1 box721 ||| mask44
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box721 ||| a) eq44
private noncomputable def box722 : List (Fin 29) := [2,7,9,14,19,22,28]
private noncomputable def box723 : List (Fin 29) := [2,8,11,14,18,21,28]
private noncomputable def box724 : List (Fin 29) := [5,10,13,15,18,20,24]
private noncomputable def box725 : List (Fin 29) := [6,9,11,14,19,21,24]
private noncomputable def box726 : List (Fin 29) := [5,6,9,14,15,24,28]
private noncomputable def box727 : List (Fin 29) := [2,6,13,14,19,21,28]
private noncomputable def box728 : List (Fin 29) := [2,6,11,15,19,21,28]
private noncomputable def box729 : List (Fin 29) := [5,9,10,13,18,22,25]
private noncomputable def box730 : List (Fin 29) := [2,9,11,15,20,24,25]
private noncomputable def box731 : List (Fin 29) := [6,9,10,15,17,21,25]
private noncomputable def box732 : List (Fin 29) := [2,10,13,15,20,22,25]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(522,box13),(1131,box721),(29,box722),(87,box723),(232,box724),(174,box725),(58,box726),(87,box727),(232,box728),(290,box12),(232,box729),(29,box730),(232,box731),(29,box732)] [] 812
private theorem checked109 : leaf109.checkCount tally 6 376740 mask44 pos44 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos44 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq44 checked109
private noncomputable def box733 : List (Fin 29) := [2,4,6,9,13,20,27]
private noncomputable def pos110 := box733 :: pos108
private noncomputable def neg110 := box733 :: seedNeg
private noncomputable def mask110 := fullMask 1 box733 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box733 ||| a) eq108
private noncomputable def box734 : List (Fin 29) := [9,11,12,16,18,19,24]
private noncomputable def box735 : List (Fin 29) := [7,10,11,15,18,19,25]
private noncomputable def box736 : List (Fin 29) := [3,8,12,16,18,21,25]
private noncomputable def box737 : List (Fin 29) := [3,8,12,15,18,22,25]
private noncomputable def box738 : List (Fin 29) := [3,8,11,16,18,22,25]
private noncomputable def box739 : List (Fin 29) := [7,10,12,14,16,23,24]
private noncomputable def box740 : List (Fin 29) := [1,10,11,16,18,23,28]
private noncomputable def box741 : List (Fin 29) := [1,11,12,15,17,24,28]
private noncomputable def box742 : List (Fin 29) := [1,7,12,16,19,23,28]
private noncomputable def box743 : List (Fin 29) := [3,10,13,15,18,23,24]
private noncomputable def box744 : List (Fin 29) := [1,10,14,18,21,24,25]
private noncomputable def box745 : List (Fin 29) := [1,10,15,17,21,24,25]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(1653,box733),(899,box13),(29,box734),(87,box735),(58,box736),(145,box737),(377,box738),(87,box739),(87,box740),(319,box741),(783,box742),(522,box12),(609,box743),(29,box744),(203,box745)] [] 1421
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box746 : List (Fin 29) := [1,5,7,12,18,21,25]
private noncomputable def pos112 := box746 :: pos110
private noncomputable def neg112 := box746 :: seedNeg
private noncomputable def mask112 := fullMask 1 box746 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box746 ||| a) eq110
private noncomputable def box747 : List (Fin 29) := [3,9,11,14,18,19,28]
private noncomputable def box748 : List (Fin 29) := [3,8,10,13,15,24,28]
private noncomputable def box749 : List (Fin 29) := [2,6,12,15,16,24,28]
private noncomputable def box750 : List (Fin 29) := [3,8,13,14,15,24,27]
private noncomputable def box751 : List (Fin 29) := [3,6,11,15,16,24,27]
private noncomputable def box752 : List (Fin 29) := [5,10,11,14,16,19,27]
private noncomputable def box753 : List (Fin 29) := [2,10,11,14,16,22,28]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box13),(29,box747),(290,box746),(58,box748),(29,box749),(29,box750),(58,box751),(29,box752),(87,box753),(29,box743)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box754 : List (Fin 29) := [1,2,5,9,13,27,28]
private noncomputable def pos114 := box754 :: pos112
private noncomputable def neg114 := box754 :: seedNeg
private noncomputable def mask114 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,12,18,23,28] [1,7,10,12,15,21,23] [3,6,9,10,16,18,23] [0,7,13,14,18,24,25] [1,3,7,12,16,23,27] [2,4,6,9,13,20,27] [1,5,7,12,18,21,25] [1,2,5,9,13,27,28]
private theorem cached114 : fullMask 1 box754 ||| mask112 = mask114 := by decide +kernel
private theorem eq114 : fullUnion 1 pos114 = mask114 := (congrArg (fun a => fullMask 1 box754 ||| a) eq112).trans cached114
private noncomputable def box755 : List (Fin 29) := [6,9,12,14,19,22,23]
private noncomputable def box756 : List (Fin 29) := [5,9,12,15,18,22,23]
private noncomputable def box757 : List (Fin 29) := [3,10,14,15,19,21,24]
private noncomputable def box758 : List (Fin 29) := [3,10,12,16,19,21,24]
private noncomputable def box759 : List (Fin 29) := [6,9,11,14,16,21,25]
private noncomputable def box760 : List (Fin 29) := [7,10,11,14,16,23,24]
private noncomputable def box761 : List (Fin 29) := [6,10,11,14,17,21,24]
private noncomputable def box762 : List (Fin 29) := [3,9,11,16,18,21,25]
private noncomputable def box763 : List (Fin 29) := [3,7,12,15,18,23,25]
private noncomputable def box764 : List (Fin 29) := [3,6,13,16,18,23,25]
private noncomputable def box765 : List (Fin 29) := [6,8,15,16,19,20,23]
private noncomputable def box766 : List (Fin 29) := [5,7,11,16,19,21,24]
private noncomputable def box767 : List (Fin 29) := [7,11,12,15,18,19,24]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(1218,box754),(1189,box13),(116,box755),(58,box756),(261,box757),(174,box758),(406,box759),(87,box760),(87,box761),(29,box762),(29,box320),(29,box12),(551,box763),(203,box764),(29,box765),(261,box766),(319,box767)] [] 1218
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box768 : List (Fin 29) := [3,5,8,12,15,20,22]
private noncomputable def pos116 := box768 :: pos114
private noncomputable def neg116 := box768 :: seedNeg
private noncomputable def mask116 := fullMask 1 box768 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box768 ||| a) eq114
private noncomputable def box769 : List (Fin 29) := [2,6,10,13,18,24,28]
private noncomputable def box770 : List (Fin 29) := [2,4,10,15,19,24,28]
private noncomputable def box771 : List (Fin 29) := [2,7,11,16,17,21,28]
private noncomputable def box772 : List (Fin 29) := [1,6,13,16,18,24,28]
private noncomputable def box773 : List (Fin 29) := [2,7,10,15,17,25,27]
private noncomputable def box774 : List (Fin 29) := [2,9,10,13,18,24,27]
private noncomputable def box775 : List (Fin 29) := [2,7,9,14,18,23,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(145,box13),(232,box768),(174,box12),(29,box769),(29,box770),(29,box771),(87,box772),(29,box773),(58,box774),(29,box775)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box776 : List (Fin 29) := [2,7,9,13,15,18,25]
private noncomputable def pos118 := box776 :: pos116
private noncomputable def neg118 := box776 :: seedNeg
private noncomputable def mask118 := fullMask 1 box776 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box776 ||| a) eq116
private noncomputable def box777 : List (Fin 29) := [1,6,11,13,23,24,28]
private noncomputable def box778 : List (Fin 29) := [1,6,11,15,23,24,27]
private noncomputable def box779 : List (Fin 29) := [3,5,10,14,16,24,28]
private noncomputable def box780 : List (Fin 29) := [1,6,12,14,21,23,28]
private noncomputable def box781 : List (Fin 29) := [1,5,12,16,19,24,28]
private noncomputable def box782 : List (Fin 29) := [4,6,12,16,19,23,24]
private noncomputable def box783 : List (Fin 29) := [3,5,10,12,22,24,27]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(29,box777),(29,box778),(290,box13),(348,box776),(29,box779),(58,box12),(116,box780),(29,box781),(29,box782),(29,box783)] [(58,box3),(87,box265)] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box784 : List (Fin 29) := [1,3,11,14,18,21,24]
private noncomputable def pos120 := box784 :: pos118
private noncomputable def neg120 := box784 :: seedNeg
private noncomputable def mask120 := fullMask 1 box784 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box784 ||| a) eq118
private noncomputable def box785 : List (Fin 29) := [4,6,10,14,16,23,27]
private noncomputable def box786 : List (Fin 29) := [6,9,10,15,16,19,27]
private noncomputable def box787 : List (Fin 29) := [2,6,10,13,19,25,27]
private noncomputable def box788 : List (Fin 29) := [2,7,10,13,19,24,27]
private noncomputable def box789 : List (Fin 29) := [2,6,12,13,16,25,28]
private noncomputable def box790 : List (Fin 29) := [5,7,9,12,15,23,28]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(203,box13),(232,box784),(29,box785),(58,box786),(58,box787),(58,box788),(58,box789),(145,box790)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box791 : List (Fin 29) := [2,5,7,9,13,18,28]
private noncomputable def pos122 := box791 :: pos120
private noncomputable def neg122 := box791 :: seedNeg
private noncomputable def mask122 := fullMask 1 box791 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box791 ||| a) eq120
private noncomputable def box792 : List (Fin 29) := [3,8,11,12,16,24,27]
private noncomputable def box793 : List (Fin 29) := [1,12,15,16,19,21,27]
private noncomputable def box794 : List (Fin 29) := [1,9,15,16,21,24,25]
private noncomputable def box795 : List (Fin 29) := [3,8,12,13,15,24,27]
private noncomputable def box796 : List (Fin 29) := [1,9,12,15,21,22,27]
private noncomputable def box797 : List (Fin 29) := [3,6,11,14,21,23,25]
private noncomputable def box798 : List (Fin 29) := [3,6,12,16,18,23,25]
private noncomputable def box799 : List (Fin 29) := [3,10,12,14,19,23,24]
private noncomputable def box800 : List (Fin 29) := [3,6,14,15,16,22,27]
private noncomputable def box801 : List (Fin 29) := [1,5,11,16,23,24,27]
private noncomputable def box802 : List (Fin 29) := [6,10,11,15,16,21,24]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(812,box13),(812,box791),(290,box12),(116,box792),(145,box793),(232,box794),(29,box795),(116,box796),(203,box797),(87,box798),(290,box799),(87,box800),(29,box801),(116,box802)] [] 812
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box803 : List (Fin 29) := [1,3,6,12,21,23,24]
private noncomputable def pos124 := box803 :: pos122
private noncomputable def neg124 := box803 :: seedNeg
private noncomputable def mask124 := fullMask 1 box803 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box803 ||| a) eq122
private noncomputable def box804 : List (Fin 29) := [5,9,12,15,16,18,27]
private noncomputable def box805 : List (Fin 29) := [2,8,11,14,16,22,28]
private noncomputable def box806 : List (Fin 29) := [4,7,11,15,16,19,28]
private noncomputable def box807 : List (Fin 29) := [4,7,10,14,17,19,28]
private noncomputable def box808 : List (Fin 29) := [4,9,11,15,16,19,27]
private noncomputable def box809 : List (Fin 29) := [5,9,13,14,15,19,27]
private noncomputable def box810 : List (Fin 29) := [2,8,10,15,18,22,27]
private noncomputable def box811 : List (Fin 29) := [2,8,11,15,18,20,28]
private noncomputable def box812 : List (Fin 29) := [2,8,9,15,17,25,27]
private noncomputable def box813 : List (Fin 29) := [6,9,11,14,18,19,25]
private noncomputable def box814 : List (Fin 29) := [2,9,11,15,17,20,28]
private noncomputable def box815 : List (Fin 29) := [2,5,10,13,18,25,28]
private noncomputable def box816 : List (Fin 29) := [6,9,10,12,16,19,28]
private noncomputable def box817 : List (Fin 29) := [5,7,9,14,16,20,28]
private noncomputable def box818 : List (Fin 29) := [2,7,10,13,18,25,27]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(1624,box803),(493,box12),(1131,box13),(464,box804),(319,box805),(290,box806),(116,box807),(87,box808),(203,box809),(174,box810),(29,box811),(174,box812),(232,box813),(203,box814),(203,box815),(203,box816),(261,box817),(522,box818)] [] 1624
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box819 : List (Fin 29) := [2,3,9,13,14,18,28]
private noncomputable def pos126 := box819 :: pos124
private noncomputable def neg126 := box819 :: seedNeg
private noncomputable def mask126 := fullMask 1 box819 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box819 ||| a) eq124
private noncomputable def box820 : List (Fin 29) := [5,7,12,14,16,22,25]
private noncomputable def box821 : List (Fin 29) := [1,7,12,15,21,23,27]
private noncomputable def box822 : List (Fin 29) := [6,7,9,16,19,22,24]
private noncomputable def box823 : List (Fin 29) := [5,7,10,12,19,23,25]
private noncomputable def box824 : List (Fin 29) := [6,10,11,14,16,21,24]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(203,box819),(58,box12),(203,box13),(29,box820),(116,box75),(29,box821),(29,box822),(116,box823),(58,box824)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box825 : List (Fin 29) := [0,3,9,19,21,23,25]
private noncomputable def pos128 := box825 :: pos126
private noncomputable def neg128 := box825 :: seedNeg
private noncomputable def mask128 := fullMask 1 box825 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box825 ||| a) eq126
private noncomputable def box826 : List (Fin 29) := [5,7,10,13,14,16,24]
private noncomputable def pos129 := box826 :: pos126
private noncomputable def neg129 := box826 :: neg128
private noncomputable def mask129 := fullMask 1 box826 ||| mask126
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box826 ||| a) eq126
private noncomputable def box827 : List (Fin 29) := [2,7,11,12,18,26,27]
private noncomputable def box828 : List (Fin 29) := [2,4,12,13,18,26,28]
private noncomputable def box829 : List (Fin 29) := [2,9,11,13,15,24,28]
private noncomputable def box830 : List (Fin 29) := [2,8,14,15,18,20,27]
private noncomputable def box831 : List (Fin 29) := [1,6,12,14,18,25,28]
private noncomputable def box832 : List (Fin 29) := [1,5,11,15,18,27,28]
private noncomputable def box833 : List (Fin 29) := [2,6,12,13,18,22,28]
private noncomputable def box834 : List (Fin 29) := [2,6,10,15,18,23,27]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(203,box825),(232,box826),(174,box13),(58,box827),(29,box828),(29,box829),(29,box830),(87,box831),(29,box832),(29,box833),(29,box834)] [(87,box265)] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask126 pos126 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos126 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq126 checked130
private noncomputable def box835 : List (Fin 29) := [3,6,9,10,13,21,25]
private noncomputable def pos131 := box835 :: pos129
private noncomputable def neg131 := box835 :: neg128
private noncomputable def mask131 : Nat := unionDigits% 29 1 1 mask114 [3,5,8,12,15,20,22] [2,7,9,13,15,18,25] [1,3,11,14,18,21,24] [2,5,7,9,13,18,28] [1,3,6,12,21,23,24] [2,3,9,13,14,18,28] [5,7,10,13,14,16,24] [3,6,9,10,13,21,25]
private theorem cached131 : fullMask 1 box835 ||| mask129 = mask131 := by decide +kernel
private theorem eq131 : fullUnion 1 pos131 = mask131 := (congrArg (fun a => fullMask 1 box835 ||| a) eq129).trans cached131
private noncomputable def box836 : List (Fin 29) := [1,7,12,16,17,23,28]
private noncomputable def box837 : List (Fin 29) := [1,11,12,15,16,23,28]
private noncomputable def box838 : List (Fin 29) := [2,4,14,15,18,22,28]
private noncomputable def box839 : List (Fin 29) := [1,7,11,16,19,23,27]
private noncomputable def box840 : List (Fin 29) := [2,5,13,15,18,22,27]
private noncomputable def box841 : List (Fin 29) := [1,5,12,14,19,24,28]
private noncomputable def box842 : List (Fin 29) := [5,7,12,14,16,19,27]
private noncomputable def box843 : List (Fin 29) := [1,7,11,15,19,24,27]
private noncomputable def box844 : List (Fin 29) := [2,7,11,14,15,24,28]
private noncomputable def box845 : List (Fin 29) := [2,5,7,16,20,23,28]
private noncomputable def box846 : List (Fin 29) := [1,5,12,16,18,24,28]
private noncomputable def box847 : List (Fin 29) := [2,10,12,16,18,23,24]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(29,box825),(1595,box835),(145,box836),(29,box837),(58,box838),(1566,box13),(232,box607),(493,box839),(609,box840),(319,box841),(261,box842),(261,box843),(29,box12),(406,box844),(58,box845),(377,box846),(261,box847)] [] 1624
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box848 : List (Fin 29) := [1,5,8,14,18,20,26]
private noncomputable def pos133 := box848 :: pos131
private noncomputable def neg133 := box848 :: neg128
private noncomputable def mask133 := fullMask 1 box848 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box848 ||| a) eq131
private noncomputable def box849 : List (Fin 29) := [3,7,11,12,15,23,28]
private noncomputable def box850 : List (Fin 29) := [2,7,10,13,16,23,28]
private noncomputable def box851 : List (Fin 29) := [4,6,13,15,16,24,25]
private noncomputable def box852 : List (Fin 29) := [4,6,11,15,17,22,25]
private noncomputable def box853 : List (Fin 29) := [2,6,11,13,17,24,27]
private noncomputable def box854 : List (Fin 29) := [3,9,12,13,16,19,28]
private noncomputable def box855 : List (Fin 29) := [4,7,12,15,16,22,25]
private noncomputable def box856 : List (Fin 29) := [7,10,12,15,16,19,24]
private noncomputable def box857 : List (Fin 29) := [2,7,11,12,16,24,28]
private noncomputable def box858 : List (Fin 29) := [4,6,10,13,16,22,27]
private noncomputable def box859 : List (Fin 29) := [2,6,11,15,16,24,27]
private noncomputable def box860 : List (Fin 29) := [3,6,9,12,17,22,28]
private noncomputable def box861 : List (Fin 29) := [4,7,10,12,15,22,28]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(290,box825),(116,box13),(406,box848),(29,box849),(87,box850),(29,box851),(58,box852),(203,box853),(58,box854),(29,box855),(58,box856),(58,box857),(29,box858),(58,box859),(29,box860),(145,box861)] [] 406
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box862 : List (Fin 29) := [2,9,12,13,15,18,23]
private noncomputable def pos135 := box862 :: pos133
private noncomputable def neg135 := box862 :: neg128
private noncomputable def mask135 := fullMask 1 box862 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box862 ||| a) eq133
private noncomputable def box863 : List (Fin 29) := [4,6,7,11,17,25,28]
private noncomputable def box864 : List (Fin 29) := [5,7,10,11,16,21,28]
private noncomputable def box865 : List (Fin 29) := [3,6,10,11,16,24,28]
private noncomputable def box866 : List (Fin 29) := [3,5,7,13,18,24,28]
private noncomputable def box867 : List (Fin 29) := [4,6,7,14,16,24,28]
private noncomputable def box868 : List (Fin 29) := [1,6,7,16,22,24,28]
private noncomputable def box869 : List (Fin 29) := [3,6,12,15,16,21,27]
private noncomputable def box870 : List (Fin 29) := [5,6,10,14,16,21,27]
private noncomputable def box871 : List (Fin 29) := [6,7,10,11,15,24,27]
private noncomputable def box872 : List (Fin 29) := [2,6,7,12,21,24,28]
private noncomputable def box873 : List (Fin 29) := [3,6,8,11,19,25,27]
private noncomputable def box874 : List (Fin 29) := [5,6,7,12,19,24,27]
private noncomputable def box875 : List (Fin 29) := [3,5,7,15,17,24,28]
private noncomputable def box876 : List (Fin 29) := [1,7,11,16,19,21,28]
private noncomputable def box877 : List (Fin 29) := [3,6,10,14,16,21,28]
private noncomputable def box878 : List (Fin 29) := [3,7,11,14,17,20,27]
private noncomputable def box879 : List (Fin 29) := [3,7,12,15,16,20,27]
private noncomputable def box880 : List (Fin 29) := [2,7,10,14,16,25,27]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(1653,box825),(3915,box862),(4698,box13),(87,box863),(580,box864),(580,box865),(957,box866),(87,box867),(667,box868),(145,box869),(609,box870),(2378,box12),(667,box871),(377,box872),(174,box873),(319,box874),(29,box875),(348,box876),(1160,box877),(58,box878),(116,box879),(580,box880)] [] 4872
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box881 : List (Fin 29) := [1,3,5,10,19,25,28]
private noncomputable def pos137 := box881 :: pos135
private noncomputable def neg137 := box881 :: neg128
private noncomputable def mask137 := fullMask 1 box881 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box881 ||| a) eq135
private noncomputable def box882 : List (Fin 29) := [2,7,11,12,18,23,27]
private noncomputable def box883 : List (Fin 29) := [2,7,11,13,16,24,27]
private noncomputable def box884 : List (Fin 29) := [2,9,13,15,18,23,24]
private noncomputable def box885 : List (Fin 29) := [5,6,11,14,15,21,27]
private noncomputable def box886 : List (Fin 29) := [6,9,12,14,15,18,27]
private noncomputable def box887 : List (Fin 29) := [2,6,13,14,18,21,27]
private noncomputable def box888 : List (Fin 29) := [6,10,11,13,16,21,24]
private noncomputable def box889 : List (Fin 29) := [7,9,12,14,16,21,23]
private noncomputable def box890 : List (Fin 29) := [6,7,12,15,16,21,24]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(203,box13),(29,box882),(58,box883),(203,box881),(87,box884),(29,box885),(58,box886),(29,box887),(29,box888),(87,box889),(29,box890)] [] 203
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box891 : List (Fin 29) := [2,3,10,13,18,23,25]
private noncomputable def pos139 := box891 :: pos137
private noncomputable def neg139 := box891 :: neg128
private noncomputable def mask139 := fullMask 1 box891 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box891 ||| a) eq137
private noncomputable def box892 : List (Fin 29) := [3,7,9,12,18,21,27]
private noncomputable def box893 : List (Fin 29) := [1,9,10,14,16,24,28]
private noncomputable def box894 : List (Fin 29) := [5,7,12,15,16,21,24]
private noncomputable def box895 : List (Fin 29) := [5,7,9,11,15,23,27]
private noncomputable def box896 : List (Fin 29) := [2,6,11,14,16,21,28]
private noncomputable def box897 : List (Fin 29) := [5,6,10,12,16,21,27]
private noncomputable def box898 : List (Fin 29) := [4,6,11,12,16,21,27]
private noncomputable def box899 : List (Fin 29) := [1,7,11,16,17,24,27]
private noncomputable def box900 : List (Fin 29) := [1,6,13,15,19,22,27]
private noncomputable def box901 : List (Fin 29) := [5,7,12,14,16,18,27]
private noncomputable def box902 : List (Fin 29) := [5,7,11,14,16,19,26]
private noncomputable def box903 : List (Fin 29) := [1,9,13,14,17,21,28]
private noncomputable def box904 : List (Fin 29) := [6,9,11,12,15,19,27]
private noncomputable def box905 : List (Fin 29) := [4,7,9,12,15,21,28]
private noncomputable def box906 : List (Fin 29) := [3,7,12,14,15,21,27]
private noncomputable def box907 : List (Fin 29) := [5,7,9,12,15,20,28]
private noncomputable def box908 : List (Fin 29) := [5,8,11,14,16,21,24]
private noncomputable def box909 : List (Fin 29) := [5,7,9,14,16,21,26]
private noncomputable def box910 : List (Fin 29) := [1,6,9,14,19,24,28]
private noncomputable def box911 : List (Fin 29) := [1,7,9,15,18,23,28]
private noncomputable def box912 : List (Fin 29) := [1,8,11,14,19,21,28]
private noncomputable def box913 : List (Fin 29) := [1,5,12,15,19,22,28]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(174,box825),(2204,box12),(13253,box13),(13253,box891),(1073,box892),(464,box477),(493,box893),(4379,box894),(2233,box895),(2378,box896),(1885,box897),(1566,box898),(2146,box899),(2146,box900),(812,box901),(87,box902),(232,box903),(1363,box904),(812,box905),(1131,box906),(2378,box907),(58,box908),(87,box909),(6293,box910),(493,box911),(1856,box912),(232,box913),(1276,box656)] [] 15631
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box914 : List (Fin 29) := [2,6,9,11,18,24,25]
private noncomputable def pos141 := box914 :: pos139
private noncomputable def neg141 := box914 :: neg128
private noncomputable def mask141 := fullMask 1 box914 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box914 ||| a) eq139
private noncomputable def box915 : List (Fin 29) := [3,6,11,13,16,21,27]
private noncomputable def box916 : List (Fin 29) := [3,6,11,12,15,23,27]
private noncomputable def box917 : List (Fin 29) := [3,5,10,13,15,22,28]
private noncomputable def box918 : List (Fin 29) := [3,5,10,14,15,24,27]
private noncomputable def box919 : List (Fin 29) := [5,7,10,14,15,19,27]
private noncomputable def box920 : List (Fin 29) := [2,7,12,14,16,21,27]
private noncomputable def box921 : List (Fin 29) := [1,5,13,15,18,24,27]
private noncomputable def box922 : List (Fin 29) := [1,5,10,13,19,24,28]
private noncomputable def box923 : List (Fin 29) := [1,10,13,15,18,21,26]
private noncomputable def box924 : List (Fin 29) := [1,7,11,13,16,24,28]
private noncomputable def box925 : List (Fin 29) := [4,7,12,14,18,21,23]
private noncomputable def box926 : List (Fin 29) := [1,8,12,15,18,21,27]
private noncomputable def box927 : List (Fin 29) := [3,6,12,13,16,19,28]
private noncomputable def box928 : List (Fin 29) := [3,6,13,14,15,21,27]
private noncomputable def box929 : List (Fin 29) := [3,5,12,14,17,20,27]
private noncomputable def box930 : List (Fin 29) := [1,5,10,15,17,24,28]
private noncomputable def box931 : List (Fin 29) := [1,6,10,14,18,23,28]
private noncomputable def box932 : List (Fin 29) := [5,7,11,13,15,19,27]
private noncomputable def box933 : List (Fin 29) := [5,10,12,15,16,19,23]
private noncomputable def box934 : List (Fin 29) := [2,5,10,13,16,23,28]
private noncomputable def box935 : List (Fin 29) := [3,5,9,13,15,23,28]
private noncomputable def box936 : List (Fin 29) := [4,7,10,13,15,20,27]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(1798,box13),(725,box825),(116,box12),(87,box915),(145,box916),(1189,box914),(406,box917),(58,box918),(522,box919),(667,box920),(29,box921),(116,box922),(116,box923),(580,box924),(174,box925),(232,box926),(290,box927),(29,box928),(174,box929),(58,box930),(290,box931),(29,box932),(232,box933),(174,box934),(116,box935),(58,box936)] [] 2030
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box937 : List (Fin 29) := [1,8,12,15,18,24,25]
private noncomputable def box938 : List (Fin 29) := [1,8,12,14,20,23,25]
private noncomputable def box939 : List (Fin 29) := [2,8,10,12,15,24,27]
private noncomputable def box940 : List (Fin 29) := [4,5,7,14,17,22,27]
private noncomputable def box941 : List (Fin 29) := [3,6,10,13,16,20,27]
private noncomputable def box942 : List (Fin 29) := [5,7,11,14,16,19,24]
private noncomputable def box943 : List (Fin 29) := [1,7,11,15,18,23,26]
private noncomputable def box944 : List (Fin 29) := [1,5,10,15,18,22,28]
private noncomputable def box945 : List (Fin 29) := [1,7,10,13,17,22,28]
private noncomputable def box946 : List (Fin 29) := [2,4,9,12,18,24,28]
private noncomputable def box947 : List (Fin 29) := [2,6,11,13,15,21,28]
private noncomputable def box948 : List (Fin 29) := [2,6,9,14,17,22,27]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(29,box937),(29,box938),(29,box939),(29,box940),(116,box941),(87,box942),(116,box13),(29,box12),(87,box825),(58,box943),(29,box944),(29,box945),(87,box946),(58,box947),(29,box948)] [] 203
private theorem checked143 : leaf143.checkCount tally 6 376740 mask141 pos141 neg128 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq141 checked143
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg128 := SignCertificate.splitExcludes box914 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg128 := SignCertificate.splitExcludes box891 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg128 := SignCertificate.splitExcludes box881 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg128 := SignCertificate.splitExcludes box862 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg128 := SignCertificate.splitExcludes box848 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg128 := SignCertificate.splitExcludes box835 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.splitExcludes box826 (by decide) ok131 ok130
private noncomputable def box949 : List (Fin 29) := [1,5,11,15,18,20,23]
private noncomputable def pos144 := box949 :: pos128
private noncomputable def neg144 := box949 :: seedNeg
private noncomputable def mask144 : Nat := unionDigits% 29 1 1 mask114 [3,5,8,12,15,20,22] [2,7,9,13,15,18,25] [1,3,11,14,18,21,24] [2,5,7,9,13,18,28] [1,3,6,12,21,23,24] [2,3,9,13,14,18,28] [0,3,9,19,21,23,25] [1,5,11,15,18,20,23]
private theorem cached144 : fullMask 1 box949 ||| mask128 = mask144 := by decide +kernel
private theorem eq144 : fullUnion 1 pos144 = mask144 := (congrArg (fun a => fullMask 1 box949 ||| a) eq128).trans cached144
private noncomputable def box950 : List (Fin 29) := [2,6,9,14,16,25,28]
private noncomputable def box951 : List (Fin 29) := [3,7,9,12,17,24,27]
private noncomputable def box952 : List (Fin 29) := [3,8,10,13,14,24,28]
private noncomputable def box953 : List (Fin 29) := [3,6,9,13,19,22,27]
private noncomputable def box954 : List (Fin 29) := [2,7,10,13,16,24,28]
private noncomputable def box955 : List (Fin 29) := [2,7,10,12,16,25,28]
private noncomputable def box956 : List (Fin 29) := [2,7,10,12,19,24,27]
private noncomputable def box957 : List (Fin 29) := [4,10,12,14,17,19,25]
private noncomputable def box958 : List (Fin 29) := [2,4,12,13,18,25,28]
private noncomputable def box959 : List (Fin 29) := [3,7,10,14,17,21,27]
private noncomputable def box960 : List (Fin 29) := [2,4,10,14,19,24,28]
private noncomputable def box961 : List (Fin 29) := [3,6,9,12,16,24,28]
private noncomputable def box962 : List (Fin 29) := [4,6,9,13,14,25,28]
private noncomputable def box963 : List (Fin 29) := [3,7,9,13,16,25,27]
private noncomputable def box964 : List (Fin 29) := [3,8,10,14,16,21,27]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(145,box950),(145,box12),(464,box13),(667,box949),(58,box951),(116,box952),(145,box953),(116,box954),(58,box955),(174,box956),(29,box957),(29,box958),(58,box959),(29,box960),(58,box961),(58,box962),(145,box963),(29,box964)] [] 609
private theorem checked145 : leaf145.checkCount tally 6 376740 mask128 pos128 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos128 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq128 checked145
private noncomputable def box965 : List (Fin 29) := [1,9,12,14,16,18,22]
private noncomputable def pos146 := box965 :: pos144
private noncomputable def neg146 := box965 :: seedNeg
private noncomputable def mask146 := fullMask 1 box965 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box965 ||| a) eq144
private noncomputable def box966 : List (Fin 29) := [2,6,7,12,21,25,28]
private noncomputable def box967 : List (Fin 29) := [2,4,10,13,19,24,28]
private noncomputable def box968 : List (Fin 29) := [3,6,9,11,19,24,27]
private noncomputable def box969 : List (Fin 29) := [3,7,11,15,20,23,24]
private noncomputable def box970 : List (Fin 29) := [2,5,10,13,20,24,27]
private noncomputable def box971 : List (Fin 29) := [2,6,7,15,21,25,27]
private noncomputable def box972 : List (Fin 29) := [3,5,7,13,18,25,28]
private noncomputable def box973 : List (Fin 29) := [3,5,10,13,17,24,27]
private noncomputable def box974 : List (Fin 29) := [3,6,7,14,19,22,28]
private noncomputable def box975 : List (Fin 29) := [2,3,11,15,21,24,28]
private noncomputable def box976 : List (Fin 29) := [2,4,7,15,20,25,28]
private noncomputable def box977 : List (Fin 29) := [4,6,11,13,15,21,28]
private noncomputable def box978 : List (Fin 29) := [2,6,8,11,21,24,28]
private noncomputable def box979 : List (Fin 29) := [5,7,10,13,15,21,27]
private noncomputable def box980 : List (Fin 29) := [2,6,10,11,21,23,28]
private noncomputable def box981 : List (Fin 29) := [2,6,11,15,21,24,25]
private noncomputable def box982 : List (Fin 29) := [3,6,10,15,19,23,25]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(116,box966),(145,box967),(348,box12),(1682,box13),(2088,box965),(667,box968),(29,box969),(145,box970),(435,box971),(754,box972),(290,box973),(29,box974),(232,box975),(174,box976),(29,box977),(348,box978),(493,box979),(203,box980),(174,box981),(29,box982)] [] 2030
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box983 : List (Fin 29) := [3,5,9,12,14,21,25]
private noncomputable def pos148 := box983 :: pos146
private noncomputable def neg148 := box983 :: seedNeg
private noncomputable def mask148 := fullMask 1 box983 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box983 ||| a) eq146
private noncomputable def box984 : List (Fin 29) := [7,9,10,15,18,19,24]
private noncomputable def box985 : List (Fin 29) := [2,7,11,15,16,23,27]
private noncomputable def box986 : List (Fin 29) := [1,7,10,16,19,22,28]
private noncomputable def box987 : List (Fin 29) := [1,6,11,13,19,24,28]
private noncomputable def box988 : List (Fin 29) := [2,6,10,13,18,24,27]
private noncomputable def box989 : List (Fin 29) := [2,6,11,13,18,23,27]
private noncomputable def box990 : List (Fin 29) := [1,6,12,15,17,24,28]
private noncomputable def box991 : List (Fin 29) := [2,11,13,16,18,19,27]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(29,box984),(203,box13),(203,box983),(87,box985),(87,box986),(58,box987),(58,box988),(29,box989),(58,box990),(29,box991)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box992 : List (Fin 29) := [6,7,10,12,15,16,21]
private noncomputable def pos150 := box992 :: pos148
private noncomputable def neg150 := box992 :: seedNeg
private noncomputable def mask150 := fullMask 1 box992 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box992 ||| a) eq148
private noncomputable def box993 : List (Fin 29) := [2,5,9,13,19,25,27]
private noncomputable def box994 : List (Fin 29) := [1,3,12,16,21,24,28]
private noncomputable def box995 : List (Fin 29) := [1,3,13,18,22,23,28]
private noncomputable def box996 : List (Fin 29) := [2,3,11,15,19,24,28]
private noncomputable def box997 : List (Fin 29) := [2,3,11,13,23,24,28]
private noncomputable def box998 : List (Fin 29) := [1,9,14,16,19,24,25]
private noncomputable def box999 : List (Fin 29) := [1,5,10,14,19,24,28]
private noncomputable def box1000 : List (Fin 29) := [3,5,8,14,18,24,27]
private noncomputable def box1001 : List (Fin 29) := [2,3,9,14,21,25,28]
private noncomputable def box1002 : List (Fin 29) := [1,3,9,18,21,25,28]
private noncomputable def box1003 : List (Fin 29) := [2,3,13,16,18,24,28]
private noncomputable def box1004 : List (Fin 29) := [2,9,14,15,18,23,24]
private noncomputable def box1005 : List (Fin 29) := [1,8,9,14,18,24,28]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(1218,box993),(3625,box992),(3654,box13),(29,box994),(754,box995),(290,box996),(1450,box997),(203,box998),(58,box999),(1885,box12),(551,box1000),(116,box1001),(232,box1002),(232,box1003),(348,box1004),(493,box1005)] [] 3654
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box1006 : List (Fin 29) := [3,7,9,12,13,16,28]
private noncomputable def pos152 := box1006 :: pos150
private noncomputable def neg152 := box1006 :: seedNeg
private noncomputable def mask152 := fullMask 1 box1006 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box1006 ||| a) eq150
private noncomputable def box1007 : List (Fin 29) := [5,6,12,15,17,21,24]
private noncomputable def box1008 : List (Fin 29) := [4,6,11,15,19,21,24]
private noncomputable def box1009 : List (Fin 29) := [1,7,14,16,21,23,25]
private noncomputable def box1010 : List (Fin 29) := [1,10,13,15,19,24,25]
private noncomputable def box1011 : List (Fin 29) := [2,6,10,14,21,24,25]
private noncomputable def box1012 : List (Fin 29) := [1,5,7,14,21,25,28]
private noncomputable def box1013 : List (Fin 29) := [2,7,10,14,18,21,27]
private noncomputable def box1014 : List (Fin 29) := [1,5,11,14,21,24,27]
private noncomputable def box1015 : List (Fin 29) := [1,5,10,17,19,24,27]
private noncomputable def box1016 : List (Fin 29) := [3,6,11,17,18,23,24]
private noncomputable def box1017 : List (Fin 29) := [2,6,13,15,18,23,25]
private noncomputable def box1018 : List (Fin 29) := [2,6,11,15,19,23,25]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(783,box1006),(957,box13),(29,box1007),(87,box1008),(29,box1009),(87,box1010),(58,box1011),(29,box1012),(145,box1013),(290,box1014),(232,box1015),(29,box1016),(203,box1017),(406,box1018)] [] 812
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1019 : List (Fin 29) := [2,5,6,13,16,23,27]
private noncomputable def pos154 := box1019 :: pos152
private noncomputable def neg154 := box1019 :: seedNeg
private noncomputable def mask154 := fullMask 1 box1019 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box1019 ||| a) eq152
private noncomputable def box1020 : List (Fin 29) := [5,9,12,14,16,18,25]
private noncomputable def box1021 : List (Fin 29) := [2,6,9,13,18,21,28]
private noncomputable def box1022 : List (Fin 29) := [2,9,10,15,16,21,27]
private noncomputable def box1023 : List (Fin 29) := [3,9,11,13,17,21,25]
private noncomputable def box1024 : List (Fin 29) := [3,10,11,13,18,20,25]
private noncomputable def box1025 : List (Fin 29) := [2,7,12,15,19,21,25]
private noncomputable def box1026 : List (Fin 29) := [1,4,9,15,19,24,28]
private noncomputable def box1027 : List (Fin 29) := [3,8,11,15,17,21,24]
private noncomputable def box1028 : List (Fin 29) := [1,7,11,14,19,21,28]
private noncomputable def box1029 : List (Fin 29) := [1,7,10,12,18,24,28]
private noncomputable def box1030 : List (Fin 29) := [3,7,10,13,18,22,25]
private noncomputable def box1031 : List (Fin 29) := [3,8,9,12,15,22,28]
private noncomputable def box1032 : List (Fin 29) := [3,8,10,14,19,20,25]
private noncomputable def box1033 : List (Fin 29) := [3,6,10,14,18,22,25]
private noncomputable def box1034 : List (Fin 29) := [1,9,12,15,20,23,25]
private noncomputable def box1035 : List (Fin 29) := [3,8,10,12,15,23,27]
private noncomputable def box1036 : List (Fin 29) := [3,10,12,14,18,21,23]
private noncomputable def box1037 : List (Fin 29) := [7,9,11,12,15,21,25]
private noncomputable def box1038 : List (Fin 29) := [3,9,12,14,15,23,25]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(2639,box12),(8526,box13),(870,box1020),(290,box1021),(1711,box1022),(8584,box1019),(174,box1023),(464,box1024),(580,box1025),(2639,box1026),(3770,box1027),(3451,box1028),(4756,box1029),(1653,box1030),(29,box1031),(1856,box1032),(1363,box1033),(319,box1034),(870,box1035),(464,box1036),(725,box1037),(522,box1038)] [] 11165
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1039 : List (Fin 29) := [1,6,9,12,16,25,28]
private noncomputable def pos156 := box1039 :: pos154
private noncomputable def neg156 := box1039 :: seedNeg
private noncomputable def mask156 := fullMask 1 box1039 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box1039 ||| a) eq154
private noncomputable def box1040 : List (Fin 29) := [5,7,10,13,15,22,25]
private noncomputable def box1041 : List (Fin 29) := [5,7,11,12,15,22,25]
private noncomputable def box1042 : List (Fin 29) := [5,7,11,13,15,23,24]
private noncomputable def box1043 : List (Fin 29) := [1,7,9,13,19,24,27]
private noncomputable def box1044 : List (Fin 29) := [3,7,11,14,16,19,27]
private noncomputable def box1045 : List (Fin 29) := [3,5,9,14,15,23,28]
private noncomputable def box1046 : List (Fin 29) := [3,7,10,14,18,22,24]
private noncomputable def box1047 : List (Fin 29) := [2,6,10,14,18,21,27]
private noncomputable def box1048 : List (Fin 29) := [1,7,12,13,18,21,28]
private noncomputable def box1049 : List (Fin 29) := [2,7,11,15,18,21,25]
private noncomputable def box1050 : List (Fin 29) := [2,7,12,13,18,23,25]
private noncomputable def box1051 : List (Fin 29) := [2,8,12,14,19,21,24]
private noncomputable def box1052 : List (Fin 29) := [2,5,10,12,19,23,27]
private noncomputable def box1053 : List (Fin 29) := [3,9,13,14,17,19,24]
private noncomputable def box1054 : List (Fin 29) := [3,5,12,15,18,21,25]
private noncomputable def box1055 : List (Fin 29) := [1,9,12,13,15,23,28]
private noncomputable def box1056 : List (Fin 29) := [1,3,9,15,20,24,28]
private noncomputable def box1057 : List (Fin 29) := [1,4,10,14,19,23,28]
private noncomputable def box1058 : List (Fin 29) := [5,8,10,13,15,18,27]
private noncomputable def box1059 : List (Fin 29) := [3,8,11,13,15,20,27]
private noncomputable def box1060 : List (Fin 29) := [3,6,9,13,15,24,27]
private noncomputable def box1061 : List (Fin 29) := [1,5,10,14,21,23,27]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(12325,box13),(812,box680),(377,box1040),(319,box1041),(1276,box1042),(3132,box1043),(3712,box1044),(609,box1045),(5829,box1039),(580,box1046),(2494,box1047),(87,box1048),(1885,box1049),(2233,box1050),(841,box1051),(4060,box934),(2088,box1052),(1276,box1053),(5075,box545),(870,box1054),(1276,box12),(522,box1055),(1218,box1056),(1276,box1057),(377,box1058),(58,box1059),(203,box1060),(1537,box1061)] [] 13601
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1062 : List (Fin 29) := [1,4,11,12,18,25,26]
private noncomputable def box1063 : List (Fin 29) := [1,4,10,15,19,22,25]
private noncomputable def box1064 : List (Fin 29) := [1,4,10,14,22,23,24]
private noncomputable def box1065 : List (Fin 29) := [1,4,6,13,19,22,28]
private noncomputable def box1066 : List (Fin 29) := [2,4,8,16,17,18,28]
private noncomputable def box1067 : List (Fin 29) := [0,5,12,17,19,21,26]
private noncomputable def box1068 : List (Fin 29) := [0,5,14,15,20,21,26]
private noncomputable def box1069 : List (Fin 29) := [0,1,4,15,26,27,28]
private noncomputable def box1070 : List (Fin 29) := [7,8,9,12,13,16,25]
private noncomputable def box1071 : List (Fin 29) := [6,10,11,13,15,16,21]
private noncomputable def box1072 : List (Fin 29) := [2,3,8,11,20,21,27]
private noncomputable def leaf158 : SignCertificate.Tree 29 := .leaf [(2349,box1062),(10846,box1063),(11803,box1064),(4292,box1065),(9889,box1066),(9135,box1067),(2465,box1068),(2581,box12),(2668,box1069),(8526,box1070),(870,box1071),(4379,box1072)] [] 16849
private theorem checked158 : leaf158.checkCount tally 6 376740 mask156 pos156 seedNeg := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf158 thresholdOK eq156 checked158
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 seedNeg := SignCertificate.splitExcludes box1039 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 seedNeg := SignCertificate.splitExcludes box1019 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box1006 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box992 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.splitExcludes box983 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box965 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box949 (by decide) ok146 ok145
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box825 (by decide) ok144 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box819 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box803 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box791 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box784 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box776 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box768 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box754 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box746 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box733 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos44 seedNeg := SignCertificate.splitExcludes box721 (by decide) ok110 ok109
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 seedNeg := SignCertificate.splitExcludes box265 (by decide) ok108 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 seedNeg := SignCertificate.splitExcludes box256 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box244 (by decide) ok42 ok41
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box14 (by decide) ok40 ok1

theorem region7 : SignCertificate.Excludes 28 6 [[3,7,10,12,13,16,24],[0,7,10,16,18,19,27],[1,3,6,10,14,19,28],[0,5,7,15,18,25,27],[1,6,9,13,16,19,23],[0,5,9,14,19,22,26],[1,5,7,12,14,19,27],[1,2,6,10,16,23,25],[2,6,10,12,15,18,24],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,11,14,19,25,26],[0,4,8,17,20,22,26]] := ok0

end MMSConjecture.N29K7
