import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00013

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,6,9,11,14,19,23]
private noncomputable def box1 : List (Fin 29) := [0,5,9,14,20,24,27]
private noncomputable def box2 : List (Fin 29) := [1,4,8,12,15,20,27]
private noncomputable def box3 : List (Fin 29) := [1,3,6,9,13,20,28]
private noncomputable def box4 : List (Fin 29) := [0,4,12,14,19,24,26]
private noncomputable def box5 : List (Fin 29) := [1,5,8,12,15,22,24]
private noncomputable def box6 : List (Fin 29) := [1,4,11,12,15,20,23]
private noncomputable def box7 : List (Fin 29) := [2,4,6,12,15,20,26]
private noncomputable def box8 : List (Fin 29) := [2,4,5,12,14,23,27]
private noncomputable def box9 : List (Fin 29) := [3,5,6,12,13,15,24]
private noncomputable def box10 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box11 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box12 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box13 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13]
private noncomputable def box14 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def seedNeg : List (List (Fin 29)) := [box14]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [3,5,6,12,13,15,24] [2,4,5,12,14,23,27] [2,4,6,12,15,20,26] [1,4,11,12,15,20,23] [1,5,8,12,15,22,24] [0,4,12,14,19,24,26] [1,3,6,9,13,20,28] [1,4,8,12,15,20,27] [0,5,9,14,20,24,27] [1,6,9,11,14,19,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box15 : List (Fin 29) := [0,9,11,14,17,20,25]
private noncomputable def pos0 := box15 :: seedPos
private noncomputable def neg0 := box15 :: seedNeg
private noncomputable def mask0 := fullMask 1 box15 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [2,4,5,12,14,23,28]
private noncomputable def pos1 := box16 :: seedPos
private noncomputable def neg1 := box16 :: neg0
private noncomputable def mask1 := fullMask 1 box16 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 29) := [3,6,9,13,21,24,27]
private noncomputable def box18 : List (Fin 29) := [3,6,8,17,20,24,27]
private noncomputable def box19 : List (Fin 29) := [3,6,8,15,21,24,27]
private noncomputable def box20 : List (Fin 29) := [3,6,10,15,19,22,27]
private noncomputable def box21 : List (Fin 29) := [3,7,10,13,19,22,27]
private noncomputable def box22 : List (Fin 29) := [6,8,12,13,19,23,24]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box16),(145,box15),(261,box14),(58,box17),(58,box18),(29,box19),(29,box20),(29,box21),(29,box22)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box23 : List (Fin 29) := [3,5,7,10,14,19,22]
private noncomputable def pos3 := box23 :: pos1
private noncomputable def neg3 := box23 :: neg0
private noncomputable def mask3 := fullMask 1 box23 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box23 ||| a) eq1
private noncomputable def box24 : List (Fin 29) := [1,6,12,16,22,26,27]
private noncomputable def box25 : List (Fin 29) := [1,6,11,13,23,27,28]
private noncomputable def box26 : List (Fin 29) := [1,6,9,15,22,27,28]
private noncomputable def box27 : List (Fin 29) := [1,6,8,18,22,27,28]
private noncomputable def box28 : List (Fin 29) := [2,7,9,13,19,24,28]
private noncomputable def box29 : List (Fin 29) := [2,6,13,16,18,21,28]
private noncomputable def box30 : List (Fin 29) := [1,4,13,17,23,25,28]
private noncomputable def box31 : List (Fin 29) := [1,4,12,18,23,25,28]
private noncomputable def box32 : List (Fin 29) := [2,4,13,18,23,24,27]
private noncomputable def box33 : List (Fin 29) := [2,6,8,13,21,26,28]
private noncomputable def box34 : List (Fin 29) := [2,6,13,15,20,24,26]
private noncomputable def box35 : List (Fin 29) := [1,6,10,16,23,24,28]
private noncomputable def box36 : List (Fin 29) := [1,5,12,17,22,24,28]
private noncomputable def box37 : List (Fin 29) := [1,4,12,16,23,27,28]
private noncomputable def box38 : List (Fin 29) := [2,6,9,16,21,24,27]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(3480,box23),(1392,box14),(2494,box15),(348,box24),(145,box25),(29,box26),(58,box27),(29,box28),(29,box29),(348,box30),(290,box31),(1276,box32),(1131,box33),(87,box34),(87,box35),(203,box36),(696,box37),(493,box38)] [] 3045
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box39 : List (Fin 29) := [2,4,7,14,16,19,22]
private noncomputable def pos5 := box39 :: pos3
private noncomputable def neg5 := box39 :: neg0
private noncomputable def mask5 := fullMask 1 box39 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box39 ||| a) eq3
private noncomputable def box40 : List (Fin 29) := [1,6,11,13,23,26,28]
private noncomputable def box41 : List (Fin 29) := [1,5,12,20,24,25,27]
private noncomputable def box42 : List (Fin 29) := [3,5,9,12,19,27,28]
private noncomputable def box43 : List (Fin 29) := [1,6,10,13,23,27,28]
private noncomputable def box44 : List (Fin 29) := [3,5,11,13,20,25,27]
private noncomputable def box45 : List (Fin 29) := [3,6,10,12,19,26,27]
private noncomputable def box46 : List (Fin 29) := [3,6,12,13,18,23,27]
private noncomputable def box47 : List (Fin 29) := [5,6,9,12,21,23,27]
private noncomputable def box48 : List (Fin 29) := [1,8,11,12,23,26,28]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(1247,box39),(435,box14),(377,box15),(261,box40),(29,box41),(29,box42),(290,box43),(203,box44),(87,box45),(58,box46),(116,box47),(232,box48)] [] 812
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box49 : List (Fin 29) := [2,3,5,8,19,23,28]
private noncomputable def pos7 := box49 :: pos5
private noncomputable def neg7 := box49 :: neg0
private noncomputable def mask7 := fullMask 1 box49 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box49 ||| a) eq5
private noncomputable def box50 : List (Fin 29) := [6,9,11,13,15,21,27]
private noncomputable def box51 : List (Fin 29) := [3,6,11,13,21,24,26]
private noncomputable def box52 : List (Fin 29) := [4,6,10,13,18,22,27]
private noncomputable def box53 : List (Fin 29) := [6,12,13,14,16,22,24]
private noncomputable def box54 : List (Fin 29) := [4,6,11,15,16,23,27]
private noncomputable def box55 : List (Fin 29) := [3,4,14,15,22,24,27]
private noncomputable def box56 : List (Fin 29) := [4,7,11,14,15,24,27]
private noncomputable def box57 : List (Fin 29) := [1,7,13,15,22,24,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(435,box15),(406,box49),(29,box50),(290,box14),(145,box51),(116,box52),(58,box53),(58,box54),(29,box55),(29,box56),(87,box57)] [] 406
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box58 : List (Fin 29) := [2,4,6,12,18,22,26]
private noncomputable def pos9 := box58 :: pos7
private noncomputable def neg9 := box58 :: neg0
private noncomputable def mask9 := fullMask 1 box58 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box58 ||| a) eq7
private noncomputable def box59 : List (Fin 29) := [7,8,13,15,16,22,24]
private noncomputable def box60 : List (Fin 29) := [3,8,10,14,15,23,28]
private noncomputable def box61 : List (Fin 29) := [1,5,13,16,21,24,28]
private noncomputable def box62 : List (Fin 29) := [1,8,10,15,21,23,28]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(348,box58),(203,box15),(58,box14),(29,box59),(58,box60),(58,box61),(87,box62)] [] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box63 : List (Fin 29) := [1,3,5,9,13,27,28]
private noncomputable def pos11 := box63 :: pos9
private noncomputable def neg11 := box63 :: neg0
private noncomputable def mask11 := fullMask 1 box63 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box63 ||| a) eq9
private noncomputable def box64 : List (Fin 29) := [4,8,11,14,19,22,24]
private noncomputable def box65 : List (Fin 29) := [4,6,13,15,21,23,24]
private noncomputable def box66 : List (Fin 29) := [2,6,12,16,20,23,26]
private noncomputable def box67 : List (Fin 29) := [4,8,14,15,19,20,24]
private noncomputable def box68 : List (Fin 29) := [5,6,13,15,19,23,24]
private noncomputable def box69 : List (Fin 29) := [2,6,12,15,20,22,27]
private noncomputable def box70 : List (Fin 29) := [2,8,14,15,17,23,26]
private noncomputable def box71 : List (Fin 29) := [4,7,11,15,19,22,24]
private noncomputable def box72 : List (Fin 29) := [4,8,12,14,18,22,24]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(406,box63),(377,box14),(116,box15),(232,box64),(29,box65),(261,box66),(29,box67),(58,box68),(58,box69),(58,box70),(29,box71),(87,box72)] [(58,box1)] 406
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box73 : List (Fin 29) := [2,4,5,8,22,24,27]
private noncomputable def pos13 := box73 :: pos11
private noncomputable def neg13 := box73 :: neg0
private noncomputable def mask13 := fullMask 1 box73 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box73 ||| a) eq11
private noncomputable def box74 : List (Fin 29) := [3,6,13,14,16,21,28]
private noncomputable def box75 : List (Fin 29) := [4,6,11,13,15,23,28]
private noncomputable def box76 : List (Fin 29) := [1,6,13,15,19,24,28]
private noncomputable def box77 : List (Fin 29) := [3,7,14,15,20,22,24]
private noncomputable def box78 : List (Fin 29) := [1,7,13,15,20,22,28]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(319,box73),(145,box14),(377,box15),(58,box74),(29,box75),(87,box76),(29,box77),(29,box78)] [(232,box1)] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box79 : List (Fin 29) := [3,5,8,12,13,17,24]
private noncomputable def pos15 := box79 :: pos13
private noncomputable def neg15 := box79 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [2,4,5,12,14,23,28] [3,5,7,10,14,19,22] [2,4,7,14,16,19,22] [2,3,5,8,19,23,28] [2,4,6,12,18,22,26] [1,3,5,9,13,27,28] [2,4,5,8,22,24,27] [3,5,8,12,13,17,24]
private theorem cached15 : fullMask 1 box79 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box79 ||| a) eq13).trans cached15
private noncomputable def box80 : List (Fin 29) := [2,6,9,15,20,25,27]
private noncomputable def box81 : List (Fin 29) := [1,4,9,19,23,27,28]
private noncomputable def box82 : List (Fin 29) := [1,4,14,20,23,26,27]
private noncomputable def box83 : List (Fin 29) := [2,6,11,15,20,22,27]
private noncomputable def box84 : List (Fin 29) := [2,4,11,15,19,26,28]
private noncomputable def box85 : List (Fin 29) := [2,4,11,17,22,23,28]
private noncomputable def box86 : List (Fin 29) := [1,6,12,15,21,23,28]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(203,box14),(58,box15),(232,box79),(58,box80),(58,box81),(29,box82),(58,box83),(29,box84),(58,box85),(58,box86)] [] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box87 : List (Fin 29) := [1,4,8,11,13,22,28]
private noncomputable def pos17 := box87 :: pos15
private noncomputable def neg17 := box87 :: neg0
private noncomputable def mask17 := fullMask 1 box87 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box87 ||| a) eq15
private noncomputable def box88 : List (Fin 29) := [3,5,9,17,20,23,27]
private noncomputable def box89 : List (Fin 29) := [3,6,9,14,19,23,27]
private noncomputable def box90 : List (Fin 29) := [4,6,12,15,17,21,26]
private noncomputable def box91 : List (Fin 29) := [3,6,14,17,20,23,24]
private noncomputable def box92 : List (Fin 29) := [2,5,14,15,19,24,27]
private noncomputable def box93 : List (Fin 29) := [2,6,12,15,19,24,26]
private noncomputable def box94 : List (Fin 29) := [3,5,12,15,19,24,26]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(203,box87),(203,box14),(58,box15),(87,box88),(58,box89),(29,box90),(29,box91),(58,box92),(87,box93),(29,box94)] [] 203
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box95 : List (Fin 29) := [0,7,13,15,16,21,24]
private noncomputable def pos19 := box95 :: pos17
private noncomputable def neg19 := box95 :: neg0
private noncomputable def mask19 := fullMask 1 box95 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box95 ||| a) eq17
private noncomputable def box96 : List (Fin 29) := [1,4,8,11,20,22,26]
private noncomputable def pos20 := box96 :: pos17
private noncomputable def neg20 := box96 :: neg19
private noncomputable def mask20 := fullMask 1 box96 ||| mask17
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box96 ||| a) eq17
private noncomputable def box97 : List (Fin 29) := [3,6,10,13,17,24,27]
private noncomputable def box98 : List (Fin 29) := [5,8,10,13,17,19,27]
private noncomputable def box99 : List (Fin 29) := [2,5,13,14,17,25,28]
private noncomputable def box100 : List (Fin 29) := [2,5,12,15,18,23,28]
private noncomputable def box101 : List (Fin 29) := [2,5,12,14,18,24,28]
private noncomputable def box102 : List (Fin 29) := [2,5,10,15,17,26,28]
private noncomputable def box103 : List (Fin 29) := [3,6,9,14,17,22,28]
private noncomputable def box104 : List (Fin 29) := [3,5,9,14,19,23,28]
private noncomputable def box105 : List (Fin 29) := [3,6,12,17,18,19,28]
private noncomputable def box106 : List (Fin 29) := [2,5,9,15,19,25,28]
private noncomputable def box107 : List (Fin 29) := [2,5,12,17,19,23,27]
private noncomputable def box108 : List (Fin 29) := [4,6,12,17,18,19,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(145,box97),(464,box96),(87,box15),(203,box14),(203,box95),(29,box98),(29,box99),(87,box100),(58,box101),(29,box102),(58,box103),(29,box104),(145,box89),(29,box105),(87,box106),(58,box107),(29,box108)] [(87,box10)] 406
private theorem checked21 : leaf21.checkCount tally 6 376740 mask17 pos17 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos17 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq17 checked21
private noncomputable def box109 : List (Fin 29) := [1,3,8,15,19,21,24]
private noncomputable def pos22 := box109 :: pos20
private noncomputable def neg22 := box109 :: neg19
private noncomputable def mask22 := fullMask 1 box109 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box109 ||| a) eq20
private noncomputable def box110 : List (Fin 29) := [3,5,13,14,17,22,28]
private noncomputable def box111 : List (Fin 29) := [5,7,10,12,17,23,26]
private noncomputable def box112 : List (Fin 29) := [5,6,10,12,17,23,27]
private noncomputable def box113 : List (Fin 29) := [4,5,12,13,17,25,27]
private noncomputable def box114 : List (Fin 29) := [2,5,11,13,18,26,28]
private noncomputable def box115 : List (Fin 29) := [3,6,7,12,22,27,28]
private noncomputable def box116 : List (Fin 29) := [2,6,7,14,22,27,28]
private noncomputable def box117 : List (Fin 29) := [4,7,10,12,16,23,27]
private noncomputable def box118 : List (Fin 29) := [4,6,11,13,18,22,26]
private noncomputable def box119 : List (Fin 29) := [4,7,9,13,16,23,27]
private noncomputable def box120 : List (Fin 29) := [4,5,7,13,23,25,28]
private noncomputable def box121 : List (Fin 29) := [4,6,10,13,16,21,28]
private noncomputable def box122 : List (Fin 29) := [3,5,10,13,19,23,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(116,box110),(4756,box15),(8700,box109),(87,box111),(2697,box112),(58,box113),(3074,box114),(232,box115),(2030,box116),(1653,box14),(493,box95),(1537,box117),(1363,box118),(348,box119),(522,box120),(580,box121),(348,box122)] [] 6902
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box123 : List (Fin 29) := [1,2,6,9,17,27,28]
private noncomputable def pos24 := box123 :: pos22
private noncomputable def neg24 := box123 :: neg19
private noncomputable def mask24 := fullMask 1 box123 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box123 ||| a) eq22
private noncomputable def box124 : List (Fin 29) := [4,5,12,14,20,23,26]
private noncomputable def box125 : List (Fin 29) := [3,8,11,14,17,22,25]
private noncomputable def box126 : List (Fin 29) := [3,5,10,16,22,23,26]
private noncomputable def box127 : List (Fin 29) := [3,5,11,17,19,23,26]
private noncomputable def box128 : List (Fin 29) := [3,8,10,12,19,23,26]
private noncomputable def box129 : List (Fin 29) := [4,5,12,18,20,22,25]
private noncomputable def box130 : List (Fin 29) := [4,7,10,13,19,22,25]
private noncomputable def box131 : List (Fin 29) := [4,8,10,14,19,20,25]
private noncomputable def box132 : List (Fin 29) := [4,5,12,13,21,22,27]
private noncomputable def box133 : List (Fin 29) := [3,8,11,15,19,22,24]
private noncomputable def box134 : List (Fin 29) := [5,8,11,14,18,20,24]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(203,box123),(145,box95),(29,box14),(87,box124),(29,box125),(29,box126),(29,box127),(58,box128),(29,box129),(29,box130),(58,box15),(29,box131),(29,box132),(58,box133),(29,box134)] [(29,box1)] 203
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box135 : List (Fin 29) := [1,6,9,12,17,19,23]
private noncomputable def pos26 := box135 :: pos24
private noncomputable def neg26 := box135 :: neg19
private noncomputable def mask26 := fullMask 1 box135 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box135 ||| a) eq24
private noncomputable def box136 : List (Fin 29) := [2,4,8,16,22,27,28]
private noncomputable def box137 : List (Fin 29) := [3,5,8,14,22,26,27]
private noncomputable def box138 : List (Fin 29) := [4,5,11,15,20,22,26]
private noncomputable def box139 : List (Fin 29) := [3,4,10,15,18,25,28]
private noncomputable def box140 : List (Fin 29) := [2,5,10,13,21,24,28]
private noncomputable def box141 : List (Fin 29) := [2,5,11,14,21,25,27]
private noncomputable def box142 : List (Fin 29) := [3,4,8,13,25,27,28]
private noncomputable def box143 : List (Fin 29) := [3,4,11,14,20,24,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(87,box95),(261,box135),(29,box136),(58,box84),(116,box137),(29,box15),(87,box14),(29,box138),(29,box139),(29,box140),(29,box141),(29,box142),(29,box143)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box144 : List (Fin 29) := [1,2,5,14,21,24,28]
private noncomputable def pos28 := box144 :: pos26
private noncomputable def neg28 := box144 :: neg19
private noncomputable def mask28 := fullMask 1 box144 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box144 ||| a) eq26
private noncomputable def box145 : List (Fin 29) := [6,10,12,16,19,20,22]
private noncomputable def box146 : List (Fin 29) := [4,8,12,13,18,19,26]
private noncomputable def box147 : List (Fin 29) := [4,8,11,13,16,19,27]
private noncomputable def box148 : List (Fin 29) := [3,6,12,13,20,22,26]
private noncomputable def box149 : List (Fin 29) := [3,6,9,13,19,23,27]
private noncomputable def box150 : List (Fin 29) := [4,6,11,15,16,22,26]
private noncomputable def box151 : List (Fin 29) := [4,7,11,12,17,22,26]
private noncomputable def box152 : List (Fin 29) := [3,6,10,16,17,23,26]
private noncomputable def box153 : List (Fin 29) := [4,6,8,15,18,23,27]
private noncomputable def box154 : List (Fin 29) := [4,8,10,12,17,20,27]
private noncomputable def box155 : List (Fin 29) := [4,8,9,12,18,23,26]
private noncomputable def box156 : List (Fin 29) := [4,7,9,12,19,23,26]
private noncomputable def box157 : List (Fin 29) := [3,8,11,12,19,22,26]
private noncomputable def box158 : List (Fin 29) := [5,8,10,12,18,20,26]
private noncomputable def box159 : List (Fin 29) := [3,6,12,16,17,20,27]
private noncomputable def box160 : List (Fin 29) := [3,7,11,15,18,20,26]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(49329,box144),(116,box145),(5162,box146),(4118,box147),(12267,box95),(23287,box15),(20706,box14),(2117,box148),(25665,box149),(4756,box150),(2987,box151),(5887,box152),(9309,box153),(15689,box154),(580,box155),(6728,box156),(7540,box157),(6931,box158),(1479,box159),(6641,box160)] [(6931,box1)] 49329
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box161 : List (Fin 29) := [2,5,7,12,16,22,24]
private noncomputable def pos30 := box161 :: pos28
private noncomputable def neg30 := box161 :: neg19
private noncomputable def mask30 := fullMask 1 box161 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box161 ||| a) eq28
private noncomputable def box162 : List (Fin 29) := [4,5,10,15,19,21,27]
private noncomputable def box163 : List (Fin 29) := [3,4,8,14,21,27,28]
private noncomputable def box164 : List (Fin 29) := [1,4,10,18,21,27,28]
private noncomputable def box165 : List (Fin 29) := [1,4,11,15,23,27,28]
private noncomputable def box166 : List (Fin 29) := [3,4,11,15,19,23,28]
private noncomputable def box167 : List (Fin 29) := [1,6,10,15,18,27,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(29,box162),(232,box15),(348,box161),(29,box163),(29,box14),(87,box164),(29,box165),(29,box166),(29,box167)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box168 : List (Fin 29) := [3,5,6,9,12,23,28]
private noncomputable def pos32 := box168 :: pos30
private noncomputable def neg32 := box168 :: neg19
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask15 [1,4,8,11,13,22,28] [1,4,8,11,20,22,26] [1,3,8,15,19,21,24] [1,2,6,9,17,27,28] [1,6,9,12,17,19,23] [1,2,5,14,21,24,28] [2,5,7,12,16,22,24] [3,5,6,9,12,23,28]
private theorem cached32 : fullMask 1 box168 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box168 ||| a) eq30).trans cached32
private noncomputable def box169 : List (Fin 29) := [4,8,11,14,18,19,25]
private noncomputable def box170 : List (Fin 29) := [2,4,12,18,20,24,27]
private noncomputable def box171 : List (Fin 29) := [2,4,11,15,22,26,27]
private noncomputable def box172 : List (Fin 29) := [2,8,12,14,18,20,27]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(203,box168),(29,box169),(145,box95),(203,box14),(58,box15),(116,box170),(58,box171),(29,box172)] [] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box173 : List (Fin 29) := [3,6,8,9,12,20,26]
private noncomputable def pos34 := box173 :: pos32
private noncomputable def neg34 := box173 :: neg19
private noncomputable def mask34 := fullMask 1 box173 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box173 ||| a) eq32
private noncomputable def box174 : List (Fin 29) := [2,4,11,15,22,23,28]
private noncomputable def box175 : List (Fin 29) := [2,4,10,16,22,23,28]
private noncomputable def box176 : List (Fin 29) := [1,5,10,15,21,25,28]
private noncomputable def box177 : List (Fin 29) := [1,5,11,16,19,25,28]
private noncomputable def box178 : List (Fin 29) := [2,4,14,17,19,24,27]
private noncomputable def box179 : List (Fin 29) := [2,5,12,15,19,23,27]
private noncomputable def box180 : List (Fin 29) := [2,5,11,16,18,24,27]
private noncomputable def box181 : List (Fin 29) := [1,4,14,18,22,23,28]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(696,box173),(203,box14),(174,box15),(319,box95),(58,box174),(29,box175),(29,box176),(174,box177),(116,box178),(203,box179),(203,box180),(319,box181)] [] 609
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box182 : List (Fin 29) := [3,5,9,12,14,20,23]
private noncomputable def pos36 := box182 :: pos34
private noncomputable def neg36 := box182 :: neg19
private noncomputable def mask36 := fullMask 1 box182 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box182 ||| a) eq34
private noncomputable def box183 : List (Fin 29) := [1,6,8,19,22,24,28]
private noncomputable def box184 : List (Fin 29) := [2,8,12,13,18,22,26]
private noncomputable def box185 : List (Fin 29) := [2,7,8,13,23,25,27]
private noncomputable def box186 : List (Fin 29) := [1,4,11,17,19,27,28]
private noncomputable def box187 : List (Fin 29) := [2,4,8,17,20,26,28]
private noncomputable def box188 : List (Fin 29) := [2,6,8,15,19,24,28]
private noncomputable def box189 : List (Fin 29) := [2,6,10,13,18,25,27]
private noncomputable def box190 : List (Fin 29) := [2,6,11,13,18,24,27]
private noncomputable def box191 : List (Fin 29) := [2,6,8,17,19,25,27]
private noncomputable def box192 : List (Fin 29) := [1,4,11,15,21,26,28]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(928,box182),(87,box183),(319,box95),(667,box14),(29,box184),(29,box185),(203,box186),(116,box187),(29,box188),(87,box189),(203,box190),(319,box191),(377,box192)] [(29,box1)] 812
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box193 : List (Fin 29) := [2,5,8,9,13,23,27]
private noncomputable def pos38 := box193 :: pos36
private noncomputable def neg38 := box193 :: neg19
private noncomputable def mask38 := fullMask 1 box193 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box193 ||| a) eq36
private noncomputable def box194 : List (Fin 29) := [1,6,12,13,20,24,28]
private noncomputable def box195 : List (Fin 29) := [1,6,12,17,20,21,28]
private noncomputable def box196 : List (Fin 29) := [3,4,11,16,22,24,26]
private noncomputable def box197 : List (Fin 29) := [3,4,11,15,19,22,28]
private noncomputable def box198 : List (Fin 29) := [1,4,15,16,20,24,28]
private noncomputable def box199 : List (Fin 29) := [4,6,11,15,18,22,24]
private noncomputable def box200 : List (Fin 29) := [1,6,11,15,18,24,28]
private noncomputable def box201 : List (Fin 29) := [1,3,13,17,22,25,28]
private noncomputable def box202 : List (Fin 29) := [3,6,11,17,18,20,26]
private noncomputable def box203 : List (Fin 29) := [1,3,11,19,21,26,28]
private noncomputable def box204 : List (Fin 29) := [4,6,10,13,17,22,26]
private noncomputable def box205 : List (Fin 29) := [4,6,11,14,18,20,26]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box194),(87,box195),(551,box14),(261,box95),(232,box15),(812,box193),(203,box196),(232,box197),(58,box198),(58,box199),(203,box200),(29,box201),(174,box202),(174,box203),(29,box204),(232,box205)] [] 812
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box206 : List (Fin 29) := [3,5,8,10,17,22,23]
private noncomputable def pos40 := box206 :: pos38
private noncomputable def neg40 := box206 :: neg19
private noncomputable def mask40 := fullMask 1 box206 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box206 ||| a) eq38
private noncomputable def box207 : List (Fin 29) := [1,6,12,14,20,25,27]
private noncomputable def box208 : List (Fin 29) := [2,4,10,14,20,25,28]
private noncomputable def box209 : List (Fin 29) := [2,4,11,13,20,25,28]
private noncomputable def box210 : List (Fin 29) := [2,6,9,12,19,25,28]
private noncomputable def box211 : List (Fin 29) := [2,4,11,17,19,25,27]
private noncomputable def box212 : List (Fin 29) := [1,6,9,14,19,27,28]
private noncomputable def box213 : List (Fin 29) := [1,4,12,15,20,26,28]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(58,box207),(29,box14),(58,box15),(174,box95),(232,box206),(29,box208),(29,box209),(58,box210),(87,box211),(58,box212),(29,box213)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box214 : List (Fin 29) := [3,5,8,12,15,18,25]
private noncomputable def pos42 := box214 :: pos40
private noncomputable def neg42 := box214 :: neg19
private noncomputable def mask42 := fullMask 1 box214 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box214 ||| a) eq40
private noncomputable def box215 : List (Fin 29) := [1,6,11,16,20,23,27]
private noncomputable def box216 : List (Fin 29) := [2,4,11,14,20,24,28]
private noncomputable def box217 : List (Fin 29) := [2,4,10,19,22,23,27]
private noncomputable def box218 : List (Fin 29) := [2,4,10,14,21,24,28]
private noncomputable def box219 : List (Fin 29) := [1,7,9,13,22,24,28]
private noncomputable def box220 : List (Fin 29) := [1,6,11,14,20,23,28]
private noncomputable def box221 : List (Fin 29) := [2,6,10,14,18,23,27]
private noncomputable def box222 : List (Fin 29) := [2,6,9,13,19,23,28]
private noncomputable def box223 : List (Fin 29) := [2,6,11,14,18,22,27]
private noncomputable def box224 : List (Fin 29) := [1,4,9,19,21,25,28]
private noncomputable def box225 : List (Fin 29) := [1,4,9,16,22,26,28]
private noncomputable def box226 : List (Fin 29) := [1,6,11,13,22,26,27]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(116,box215),(464,box214),(116,box14),(174,box95),(116,box15),(29,box216),(145,box217),(87,box218),(116,box219),(58,box220),(58,box221),(29,box222),(58,box223),(29,box224),(58,box225),(29,box226)] [] 406
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box227 : List (Fin 29) := [1,2,8,14,19,23,28]
private noncomputable def pos44 := box227 :: pos42
private noncomputable def neg44 := box227 :: neg19
private noncomputable def mask44 := fullMask 1 box227 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box227 ||| a) eq42
private noncomputable def box228 : List (Fin 29) := [4,7,9,12,18,21,27]
private noncomputable def box229 : List (Fin 29) := [4,6,9,12,20,24,26]
private noncomputable def box230 : List (Fin 29) := [4,6,9,12,17,24,27]
private noncomputable def box231 : List (Fin 29) := [3,5,12,15,17,25,26]
private noncomputable def box232 : List (Fin 29) := [3,5,11,15,20,22,26]
private noncomputable def box233 : List (Fin 29) := [5,9,11,12,16,20,25]
private noncomputable def box234 : List (Fin 29) := [4,6,12,13,18,20,26]
private noncomputable def box235 : List (Fin 29) := [3,6,10,12,17,25,27]
private noncomputable def box236 : List (Fin 29) := [3,5,9,12,22,26,27]
private noncomputable def box237 : List (Fin 29) := [3,5,11,13,18,24,27]
private noncomputable def box238 : List (Fin 29) := [4,6,10,13,20,22,25]
private noncomputable def box239 : List (Fin 29) := [3,6,9,13,20,22,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(812,box227),(464,box14),(232,box95),(116,box15),(116,box228),(29,box229),(348,box230),(29,box231),(435,box232),(116,box233),(261,box204),(29,box234),(58,box235),(29,box236),(203,box237),(29,box238),(58,box239)] [] 812
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box240 : List (Fin 29) := [1,6,9,13,17,19,24]
private noncomputable def pos46 := box240 :: pos44
private noncomputable def neg46 := box240 :: neg19
private noncomputable def mask46 := fullMask 1 box240 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box240 ||| a) eq44
private noncomputable def box241 : List (Fin 29) := [2,5,11,12,22,26,27]
private noncomputable def box242 : List (Fin 29) := [4,8,11,14,15,20,25]
private noncomputable def box243 : List (Fin 29) := [2,4,8,15,22,25,28]
private noncomputable def box244 : List (Fin 29) := [3,4,11,15,20,23,27]
private noncomputable def box245 : List (Fin 29) := [3,4,12,14,21,23,27]
private noncomputable def box246 : List (Fin 29) := [3,5,8,12,19,26,28]
private noncomputable def box247 : List (Fin 29) := [3,5,8,14,20,23,28]
private noncomputable def box248 : List (Fin 29) := [4,8,11,12,15,20,27]
private noncomputable def box249 : List (Fin 29) := [2,4,12,15,22,23,27]
private noncomputable def box250 : List (Fin 29) := [2,4,10,12,22,26,28]
private noncomputable def box251 : List (Fin 29) := [3,8,11,14,15,20,27]
private noncomputable def box252 : List (Fin 29) := [3,5,11,15,18,23,26]
private noncomputable def box253 : List (Fin 29) := [2,4,11,14,18,25,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(145,box241),(29,box242),(406,box240),(58,box95),(348,box14),(58,box243),(58,box244),(29,box245),(29,box246),(203,box247),(29,box248),(87,box249),(87,box250),(58,box251),(29,box252),(29,box253)] [] 406
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box254 : List (Fin 29) := [2,4,6,12,19,23,28]
private noncomputable def pos48 := box254 :: pos46
private noncomputable def neg48 := box254 :: neg19
private noncomputable def mask48 : Nat := unionDigits% 29 1 1 mask32 [3,6,8,9,12,20,26] [3,5,9,12,14,20,23] [2,5,8,9,13,23,27] [3,5,8,10,17,22,23] [3,5,8,12,15,18,25] [1,2,8,14,19,23,28] [1,6,9,13,17,19,24] [2,4,6,12,19,23,28]
private theorem cached48 : fullMask 1 box254 ||| mask46 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box254 ||| a) eq46).trans cached48
private noncomputable def box255 : List (Fin 29) := [2,5,8,17,22,24,27]
private noncomputable def box256 : List (Fin 29) := [3,5,8,16,21,25,26]
private noncomputable def box257 : List (Fin 29) := [3,7,8,11,20,26,27]
private noncomputable def box258 : List (Fin 29) := [3,5,9,15,21,22,27]
private noncomputable def box259 : List (Fin 29) := [5,8,10,11,18,20,26]
private noncomputable def box260 : List (Fin 29) := [3,5,8,18,20,25,26]
private noncomputable def box261 : List (Fin 29) := [3,5,10,14,17,24,27]
private noncomputable def box262 : List (Fin 29) := [3,5,11,15,17,22,27]
private noncomputable def box263 : List (Fin 29) := [3,8,11,13,18,22,24]
private noncomputable def box264 : List (Fin 29) := [3,5,11,13,20,22,27]
private noncomputable def box265 : List (Fin 29) := [3,7,8,13,18,24,27]
private noncomputable def box266 : List (Fin 29) := [5,8,10,13,14,21,26]
private noncomputable def box267 : List (Fin 29) := [1,5,10,15,22,26,27]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(2436,box254),(1885,box15),(1189,box14),(1218,box95),(29,box255),(145,box256),(58,box257),(551,box258),(116,box259),(261,box260),(319,box261),(87,box262),(174,box263),(116,box264),(696,box265),(232,box266),(580,box267)] [] 2436
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box268 : List (Fin 29) := [1,4,6,12,18,26,28]
private noncomputable def pos50 := box268 :: pos48
private noncomputable def neg50 := box268 :: neg19
private noncomputable def mask50 := fullMask 1 box268 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box268 ||| a) eq48
private noncomputable def box269 : List (Fin 29) := [2,5,10,15,19,23,27]
private noncomputable def box270 : List (Fin 29) := [2,8,9,14,22,23,25]
private noncomputable def box271 : List (Fin 29) := [3,8,10,11,17,22,27]
private noncomputable def box272 : List (Fin 29) := [3,5,8,16,20,23,27]
private noncomputable def box273 : List (Fin 29) := [3,8,10,13,19,20,25]
private noncomputable def box274 : List (Fin 29) := [3,8,9,15,17,22,25]
private noncomputable def box275 : List (Fin 29) := [2,7,9,17,20,22,25]
private noncomputable def box276 : List (Fin 29) := [2,5,11,14,21,22,27]
private noncomputable def box277 : List (Fin 29) := [2,7,11,15,19,22,24]
private noncomputable def box278 : List (Fin 29) := [5,8,10,13,17,21,23]
private noncomputable def box279 : List (Fin 29) := [3,5,10,13,19,23,27]
private noncomputable def box280 : List (Fin 29) := [3,8,10,14,18,21,24]
private noncomputable def box281 : List (Fin 29) := [3,5,9,14,20,23,27]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(87,box15),(116,box95),(203,box268),(58,box269),(29,box270),(29,box271),(29,box272),(29,box273),(29,box274),(29,box275),(29,box276),(58,box277),(29,box278),(29,box279),(29,box280),(29,box281)] [] 203
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box282 : List (Fin 29) := [0,8,11,13,14,20,21]
private noncomputable def pos52 := box282 :: pos50
private noncomputable def neg52 := box282 :: neg19
private noncomputable def mask52 := fullMask 1 box282 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box282 ||| a) eq50
private noncomputable def box283 : List (Fin 29) := [3,5,9,15,19,23,26]
private noncomputable def box284 : List (Fin 29) := [4,6,10,12,17,21,26]
private noncomputable def box285 : List (Fin 29) := [4,6,9,12,19,24,25]
private noncomputable def box286 : List (Fin 29) := [2,6,9,12,22,24,27]
private noncomputable def box287 : List (Fin 29) := [3,5,10,12,17,24,28]
private noncomputable def box288 : List (Fin 29) := [2,5,11,15,17,23,27]
private noncomputable def box289 : List (Fin 29) := [2,5,12,15,17,22,27]
private noncomputable def box290 : List (Fin 29) := [2,5,10,15,17,25,27]
private noncomputable def box291 : List (Fin 29) := [1,5,7,16,23,26,28]
private noncomputable def box292 : List (Fin 29) := [1,4,9,17,23,26,27]
private noncomputable def box293 : List (Fin 29) := [1,4,12,16,19,24,28]
private noncomputable def box294 : List (Fin 29) := [1,4,7,19,23,26,28]
private noncomputable def box295 : List (Fin 29) := [2,6,9,17,19,22,26]
private noncomputable def box296 : List (Fin 29) := [3,4,6,17,24,25,28]
private noncomputable def box297 : List (Fin 29) := [2,4,7,16,22,25,28]
private noncomputable def box298 : List (Fin 29) := [2,6,11,15,17,22,26]
private noncomputable def box299 : List (Fin 29) := [2,6,9,15,17,24,27]
private noncomputable def box300 : List (Fin 29) := [2,6,10,12,18,22,28]
private noncomputable def box301 : List (Fin 29) := [2,4,7,18,23,26,27]
private noncomputable def box302 : List (Fin 29) := [3,6,7,17,18,24,27]
private noncomputable def box303 : List (Fin 29) := [3,6,9,12,18,23,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(3886,box14),(8932,box282),(4785,box283),(812,box284),(464,box285),(899,box286),(464,box287),(203,box288),(406,box289),(2175,box290),(899,box291),(580,box292),(3074,box293),(493,box294),(116,box295),(1334,box296),(1073,box297),(145,box298),(1218,box299),(1595,box300),(1102,box301),(1479,box302),(870,box303)] [] 8932
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box304 : List (Fin 29) := [1,3,11,15,20,23,24]
private noncomputable def pos54 := box304 :: pos52
private noncomputable def neg54 := box304 :: neg19
private noncomputable def mask54 := fullMask 1 box304 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box304 ||| a) eq52
private noncomputable def box305 : List (Fin 29) := [3,6,8,13,18,24,27]
private noncomputable def box306 : List (Fin 29) := [3,6,10,13,17,22,26]
private noncomputable def box307 : List (Fin 29) := [4,6,8,12,18,22,27]
private noncomputable def box308 : List (Fin 29) := [5,8,9,12,16,19,26]
private noncomputable def box309 : List (Fin 29) := [2,5,9,13,17,26,28]
private noncomputable def box310 : List (Fin 29) := [2,5,12,14,18,22,27]
private noncomputable def box311 : List (Fin 29) := [2,7,12,14,17,19,27]
private noncomputable def box312 : List (Fin 29) := [2,5,13,14,19,21,27]
private noncomputable def box313 : List (Fin 29) := [3,5,10,14,19,22,26]
private noncomputable def box314 : List (Fin 29) := [1,5,8,14,23,26,28]
private noncomputable def box315 : List (Fin 29) := [4,6,9,13,14,22,28]
private noncomputable def box316 : List (Fin 29) := [4,6,8,12,14,26,28]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(29,box95),(348,box14),(29,box305),(29,box306),(377,box304),(232,box307),(29,box308),(261,box309),(29,box15),(29,box310),(87,box311),(29,box312),(29,box313),(29,box314),(87,box315),(29,box316)] [] 406
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box317 : List (Fin 29) := [1,3,4,18,22,27,28]
private noncomputable def pos56 := box317 :: pos54
private noncomputable def neg56 := box317 :: neg19
private noncomputable def mask56 := fullMask 1 box317 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box317 ||| a) eq54
private noncomputable def box318 : List (Fin 29) := [2,8,9,14,17,19,28]
private noncomputable def box319 : List (Fin 29) := [2,7,9,13,17,24,26]
private noncomputable def box320 : List (Fin 29) := [4,6,10,12,17,20,26]
private noncomputable def box321 : List (Fin 29) := [5,8,10,12,15,20,24]
private noncomputable def box322 : List (Fin 29) := [2,6,11,12,19,22,27]
private noncomputable def box323 : List (Fin 29) := [2,6,10,14,19,21,26]
private noncomputable def box324 : List (Fin 29) := [2,6,10,13,18,23,26]
private noncomputable def box325 : List (Fin 29) := [3,6,9,13,17,23,26]
private noncomputable def box326 : List (Fin 29) := [3,6,8,14,19,22,26]
private noncomputable def box327 : List (Fin 29) := [5,7,8,12,17,23,25]
private noncomputable def box328 : List (Fin 29) := [2,6,10,12,16,23,28]
private noncomputable def box329 : List (Fin 29) := [5,8,9,11,16,21,25]
private noncomputable def box330 : List (Fin 29) := [2,5,11,16,19,23,25]
private noncomputable def box331 : List (Fin 29) := [5,7,11,12,15,19,25]
private noncomputable def box332 : List (Fin 29) := [2,7,11,16,19,20,24]
private noncomputable def box333 : List (Fin 29) := [4,8,9,11,15,22,26]
private noncomputable def box334 : List (Fin 29) := [4,6,8,12,17,24,26]
private noncomputable def box335 : List (Fin 29) := [5,8,9,12,14,19,27]
private noncomputable def box336 : List (Fin 29) := [5,8,11,12,16,20,23]
private noncomputable def box337 : List (Fin 29) := [5,6,8,11,19,23,26]
private noncomputable def box338 : List (Fin 29) := [2,6,9,15,18,23,26]
private noncomputable def box339 : List (Fin 29) := [2,6,9,12,18,23,28]
private noncomputable def box340 : List (Fin 29) := [4,7,9,12,18,19,26]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(870,box318),(1827,box319),(174,box320),(27898,box317),(8816,box321),(17835,box95),(957,box322),(10933,box323),(8903,box324),(16385,box15),(2494,box325),(667,box326),(7743,box327),(2233,box328),(3422,box329),(1885,box330),(1624,box331),(1015,box332),(406,box333),(1566,box334),(2204,box335),(4669,box336),(696,box337),(2378,box338),(58,box339),(1015,box340)] [] 31059
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box341 : List (Fin 29) := [3,5,7,14,19,24,27]
private noncomputable def box342 : List (Fin 29) := [4,6,9,12,15,21,26]
private noncomputable def box343 : List (Fin 29) := [4,8,9,12,17,19,24]
private noncomputable def box344 : List (Fin 29) := [4,6,9,12,18,20,25]
private noncomputable def box345 : List (Fin 29) := [1,6,8,15,19,23,28]
private noncomputable def box346 : List (Fin 29) := [1,3,10,18,19,26,28]
private noncomputable def box347 : List (Fin 29) := [1,4,8,19,22,25,27]
private noncomputable def box348 : List (Fin 29) := [1,3,8,18,22,26,28]
private noncomputable def box349 : List (Fin 29) := [2,5,9,12,18,24,28]
private noncomputable def box350 : List (Fin 29) := [2,6,10,12,18,23,26]
private noncomputable def box351 : List (Fin 29) := [4,6,8,11,17,23,26]
private noncomputable def box352 : List (Fin 29) := [3,5,8,13,17,22,28]
private noncomputable def box353 : List (Fin 29) := [3,6,10,14,17,21,24]
private noncomputable def box354 : List (Fin 29) := [3,6,9,13,16,20,27]
private noncomputable def box355 : List (Fin 29) := [2,5,11,14,19,23,25]
private noncomputable def box356 : List (Fin 29) := [2,4,10,14,20,23,27]
private noncomputable def box357 : List (Fin 29) := [1,6,11,12,19,22,28]
private noncomputable def box358 : List (Fin 29) := [3,7,10,12,15,20,26]
private noncomputable def box359 : List (Fin 29) := [1,5,11,16,19,22,27]
private noncomputable def box360 : List (Fin 29) := [1,4,11,16,19,25,27]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(58,box341),(203,box15),(116,box342),(29,box343),(29,box344),(58,box345),(29,box346),(348,box95),(116,box347),(116,box14),(145,box348),(145,box349),(145,box350),(87,box351),(174,box352),(29,box353),(87,box354),(116,box355),(203,box356),(58,box357),(87,box358),(116,box359),(29,box360)] [] 609
private theorem checked58 : leaf58.checkCount tally 6 376740 mask56 pos56 neg19 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq56 checked58
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg19 := SignCertificate.splitExcludes box317 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg19 := SignCertificate.splitExcludes box304 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg19 := SignCertificate.splitExcludes box282 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg19 := SignCertificate.splitExcludes box268 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg19 := SignCertificate.splitExcludes box254 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg19 := SignCertificate.splitExcludes box240 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg19 := SignCertificate.splitExcludes box227 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg19 := SignCertificate.splitExcludes box214 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg19 := SignCertificate.splitExcludes box206 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg19 := SignCertificate.splitExcludes box193 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg19 := SignCertificate.splitExcludes box182 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg19 := SignCertificate.splitExcludes box173 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg19 := SignCertificate.splitExcludes box168 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg19 := SignCertificate.splitExcludes box161 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg19 := SignCertificate.splitExcludes box144 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg19 := SignCertificate.splitExcludes box135 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg19 := SignCertificate.splitExcludes box123 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg19 := SignCertificate.splitExcludes box109 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.splitExcludes box96 (by decide) ok22 ok21
private noncomputable def box361 : List (Fin 29) := [1,5,9,12,15,20,26]
private noncomputable def pos59 := box361 :: pos19
private noncomputable def neg59 := box361 :: neg0
private noncomputable def mask59 := fullMask 1 box361 ||| mask19
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box361 ||| a) eq19
private noncomputable def box362 : List (Fin 29) := [2,7,10,14,18,23,27]
private noncomputable def box363 : List (Fin 29) := [3,4,11,16,22,23,27]
private noncomputable def box364 : List (Fin 29) := [2,4,13,17,20,24,27]
private noncomputable def box365 : List (Fin 29) := [3,4,11,14,19,24,28]
private noncomputable def box366 : List (Fin 29) := [3,6,8,14,19,22,28]
private noncomputable def box367 : List (Fin 29) := [3,6,8,13,19,23,28]
private noncomputable def box368 : List (Fin 29) := [2,4,10,19,23,24,27]
private noncomputable def box369 : List (Fin 29) := [4,8,11,14,17,23,24]
private noncomputable def box370 : List (Fin 29) := [2,7,8,14,21,23,28]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(29,box362),(812,box361),(29,box15),(580,box14),(58,box363),(261,box364),(145,box365),(29,box366),(377,box367),(58,box368),(87,box369),(58,box370)] [] 609
private theorem checked60 : leaf60.checkCount tally 6 376740 mask19 pos19 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos19 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq19 checked60
private noncomputable def box371 : List (Fin 29) := [1,4,9,14,18,20,23]
private noncomputable def pos61 := box371 :: pos59
private noncomputable def neg61 := box371 :: neg0
private noncomputable def mask61 := fullMask 1 box371 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box371 ||| a) eq59
private noncomputable def box372 : List (Fin 29) := [2,7,11,13,17,22,28]
private noncomputable def box373 : List (Fin 29) := [3,6,8,12,22,26,27]
private noncomputable def box374 : List (Fin 29) := [2,5,8,13,24,25,28]
private noncomputable def box375 : List (Fin 29) := [2,6,11,13,18,23,28]
private noncomputable def box376 : List (Fin 29) := [3,5,10,12,17,26,28]
private noncomputable def box377 : List (Fin 29) := [3,5,8,15,17,26,28]
private noncomputable def box378 : List (Fin 29) := [2,5,11,13,17,27,28]
private noncomputable def box379 : List (Fin 29) := [3,6,10,13,16,26,27]
private noncomputable def box380 : List (Fin 29) := [3,6,12,13,16,24,27]
private noncomputable def box381 : List (Fin 29) := [3,6,8,12,17,27,28]
private noncomputable def box382 : List (Fin 29) := [2,7,11,14,17,23,27]
private noncomputable def box383 : List (Fin 29) := [5,6,8,14,16,26,27]
private noncomputable def box384 : List (Fin 29) := [6,7,11,12,15,22,27]
private noncomputable def box385 : List (Fin 29) := [2,6,7,15,20,26,28]
private noncomputable def box386 : List (Fin 29) := [5,6,7,13,17,26,28]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(899,box372),(2871,box14),(1595,box15),(5974,box371),(1624,box373),(1450,box374),(87,box375),(87,box376),(754,box377),(348,box378),(116,box379),(1363,box380),(522,box381),(58,box382),(116,box383),(319,box384),(116,box385),(203,box386)] [] 4466
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box387 : List (Fin 29) := [3,4,6,8,16,24,26]
private noncomputable def pos63 := box387 :: pos61
private noncomputable def neg63 := box387 :: neg0
private noncomputable def mask63 := fullMask 1 box387 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box387 ||| a) eq61
private noncomputable def box388 : List (Fin 29) := [2,7,10,14,20,22,27]
private noncomputable def box389 : List (Fin 29) := [2,5,11,13,21,23,28]
private noncomputable def box390 : List (Fin 29) := [5,7,12,15,19,22,23]
private noncomputable def box391 : List (Fin 29) := [2,5,13,15,17,23,28]
private noncomputable def box392 : List (Fin 29) := [1,7,13,15,19,22,28]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(29,box388),(203,box387),(116,box14),(261,box15),(116,box389),(29,box390),(58,box391),(29,box392)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box393 : List (Fin 29) := [1,3,5,16,19,23,26]
private noncomputable def pos65 := box393 :: pos63
private noncomputable def neg65 := box393 :: neg0
private noncomputable def mask65 := fullMask 1 box393 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box393 ||| a) eq63
private noncomputable def box394 : List (Fin 29) := [6,8,10,13,14,22,27]
private noncomputable def box395 : List (Fin 29) := [7,8,10,12,21,22,24]
private noncomputable def box396 : List (Fin 29) := [4,8,9,13,15,21,28]
private noncomputable def box397 : List (Fin 29) := [3,8,10,13,15,22,28]
private noncomputable def box398 : List (Fin 29) := [2,7,10,12,21,22,28]
private noncomputable def box399 : List (Fin 29) := [2,6,10,13,20,22,28]
private noncomputable def box400 : List (Fin 29) := [2,7,10,13,20,21,28]
private noncomputable def box401 : List (Fin 29) := [3,6,8,13,18,24,28]
private noncomputable def box402 : List (Fin 29) := [2,8,10,13,18,23,27]
private noncomputable def box403 : List (Fin 29) := [2,7,8,13,20,24,28]
private noncomputable def box404 : List (Fin 29) := [2,7,8,15,18,24,28]
private noncomputable def box405 : List (Fin 29) := [5,7,11,12,15,22,27]
private noncomputable def box406 : List (Fin 29) := [4,7,11,15,18,21,24]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(1914,box393),(1334,box15),(87,box394),(58,box395),(87,box396),(464,box397),(203,box398),(58,box399),(174,box400),(232,box401),(290,box402),(87,box14),(29,box403),(174,box404),(551,box405),(145,box406)] [] 1421
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box407 : List (Fin 29) := [1,3,5,12,15,26,28]
private noncomputable def pos67 := box407 :: pos65
private noncomputable def neg67 := box407 :: neg0
private noncomputable def mask67 := fullMask 1 box407 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box407 ||| a) eq65
private noncomputable def box408 : List (Fin 29) := [2,7,8,14,19,24,28]
private noncomputable def box409 : List (Fin 29) := [3,5,10,14,18,24,27]
private noncomputable def box410 : List (Fin 29) := [4,8,9,16,19,22,24]
private noncomputable def box411 : List (Fin 29) := [4,8,11,14,21,22,23]
private noncomputable def box412 : List (Fin 29) := [6,8,11,14,17,22,23]
private noncomputable def box413 : List (Fin 29) := [2,11,12,16,19,22,24]
private noncomputable def box414 : List (Fin 29) := [4,8,11,13,18,22,24]
private noncomputable def box415 : List (Fin 29) := [2,8,11,13,18,22,27]
private noncomputable def box416 : List (Fin 29) := [2,8,10,13,19,22,27]
private noncomputable def box417 : List (Fin 29) := [4,8,13,16,19,20,23]
private noncomputable def box418 : List (Fin 29) := [4,6,11,15,20,22,24]
private noncomputable def box419 : List (Fin 29) := [4,6,13,14,19,23,24]
private noncomputable def box420 : List (Fin 29) := [4,6,12,14,20,23,24]
private noncomputable def box421 : List (Fin 29) := [4,6,13,17,18,21,24]
private noncomputable def box422 : List (Fin 29) := [2,6,9,14,21,24,27]
private noncomputable def box423 : List (Fin 29) := [2,7,8,17,21,23,27]
private noncomputable def box424 : List (Fin 29) := [2,6,9,17,19,23,27]
private noncomputable def box425 : List (Fin 29) := [2,7,9,14,20,23,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(174,box408),(203,box409),(5510,box407),(3886,box14),(1972,box15),(377,box410),(174,box411),(638,box412),(29,box413),(1653,box414),(174,box415),(1595,box416),(522,box417),(1044,box418),(812,box419),(145,box420),(928,box421),(319,box422),(377,box423),(1769,box424),(1247,box425)] [] 5684
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box426 : List (Fin 29) := [1,3,6,13,17,24,28]
private noncomputable def pos69 := box426 :: pos67
private noncomputable def neg69 := box426 :: neg0
private noncomputable def mask69 : Nat := unionDigits% 29 1 1 mask15 [1,4,8,11,13,22,28] [0,7,13,15,16,21,24] [1,5,9,12,15,20,26] [1,4,9,14,18,20,23] [3,4,6,8,16,24,26] [1,3,5,16,19,23,26] [1,3,5,12,15,26,28] [1,3,6,13,17,24,28]
private theorem cached69 : fullMask 1 box426 ||| mask67 = mask69 := by decide +kernel
private theorem eq69 : fullUnion 1 pos69 = mask69 := (congrArg (fun a => fullMask 1 box426 ||| a) eq67).trans cached69
private noncomputable def box427 : List (Fin 29) := [4,5,9,15,21,23,26]
private noncomputable def box428 : List (Fin 29) := [2,5,11,15,20,23,27]
private noncomputable def box429 : List (Fin 29) := [4,8,10,12,16,22,26]
private noncomputable def box430 : List (Fin 29) := [4,8,12,14,18,22,23]
private noncomputable def box431 : List (Fin 29) := [2,7,12,14,19,22,26]
private noncomputable def box432 : List (Fin 29) := [5,7,12,14,15,19,27]
private noncomputable def box433 : List (Fin 29) := [4,8,9,12,18,22,26]
private noncomputable def box434 : List (Fin 29) := [2,8,10,14,19,21,27]
private noncomputable def box435 : List (Fin 29) := [4,8,9,14,16,22,26]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(145,box14),(203,box426),(58,box15),(29,box427),(145,box428),(29,box429),(29,box430),(29,box431),(29,box432),(87,box433),(29,box434),(29,box435)] [] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box436 : List (Fin 29) := [4,6,8,11,12,17,19]
private noncomputable def pos71 := box436 :: pos69
private noncomputable def neg71 := box436 :: neg0
private noncomputable def mask71 := fullMask 1 box436 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box436 ||| a) eq69
private noncomputable def box437 : List (Fin 29) := [1,7,9,15,21,24,28]
private noncomputable def box438 : List (Fin 29) := [2,3,10,15,22,27,28]
private noncomputable def box439 : List (Fin 29) := [1,5,13,15,22,23,28]
private noncomputable def box440 : List (Fin 29) := [1,3,10,20,23,26,28]
private noncomputable def box441 : List (Fin 29) := [1,3,15,20,24,26,27]
private noncomputable def box442 : List (Fin 29) := [2,5,9,14,21,26,27]
private noncomputable def box443 : List (Fin 29) := [2,5,9,21,23,24,26]
private noncomputable def box444 : List (Fin 29) := [2,5,13,14,20,23,27]
private noncomputable def box445 : List (Fin 29) := [2,3,14,16,21,24,28]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(29,box437),(145,box14),(58,box15),(232,box436),(29,box438),(58,box439),(29,box440),(87,box441),(58,box442),(29,box443),(29,box444),(58,box445)] [] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box446 : List (Fin 29) := [1,4,8,15,19,22,24]
private noncomputable def pos73 := box446 :: pos71
private noncomputable def neg73 := box446 :: neg0
private noncomputable def mask73 := fullMask 1 box446 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box446 ||| a) eq71
private noncomputable def box447 : List (Fin 29) := [2,6,11,14,16,23,28]
private noncomputable def box448 : List (Fin 29) := [2,6,11,13,20,25,26]
private noncomputable def box449 : List (Fin 29) := [2,6,11,13,16,24,28]
private noncomputable def box450 : List (Fin 29) := [2,6,11,12,16,27,28]
private noncomputable def box451 : List (Fin 29) := [4,5,12,13,21,22,26]
private noncomputable def box452 : List (Fin 29) := [3,7,10,12,18,21,27]
private noncomputable def box453 : List (Fin 29) := [3,6,10,13,17,22,27]
private noncomputable def box454 : List (Fin 29) := [3,5,9,13,18,23,28]
private noncomputable def box455 : List (Fin 29) := [2,5,9,14,18,25,28]
private noncomputable def box456 : List (Fin 29) := [3,5,7,13,20,26,28]
private noncomputable def box457 : List (Fin 29) := [2,5,7,14,21,27,28]
private noncomputable def box458 : List (Fin 29) := [3,6,11,12,17,23,27]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(29,box447),(29,box448),(29,box449),(29,box450),(29,box451),(232,box446),(87,box14),(116,box15),(58,box452),(58,box453),(29,box454),(29,box455),(29,box456),(29,box457),(29,box458)] [] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box459 : List (Fin 29) := [1,6,9,12,14,17,27]
private noncomputable def pos75 := box459 :: pos73
private noncomputable def neg75 := box459 :: neg0
private noncomputable def mask75 := fullMask 1 box459 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box459 ||| a) eq73
private noncomputable def box460 : List (Fin 29) := [4,8,11,13,17,21,24]
private noncomputable def box461 : List (Fin 29) := [3,5,8,13,19,24,28]
private noncomputable def box462 : List (Fin 29) := [2,4,11,17,21,22,28]
private noncomputable def box463 : List (Fin 29) := [2,4,11,15,20,23,28]
private noncomputable def box464 : List (Fin 29) := [3,4,12,19,20,23,26]
private noncomputable def box465 : List (Fin 29) := [2,5,11,15,21,24,26]
private noncomputable def box466 : List (Fin 29) := [2,5,12,15,22,23,26]
private noncomputable def box467 : List (Fin 29) := [3,7,8,15,19,23,26]
private noncomputable def box468 : List (Fin 29) := [3,5,8,19,21,24,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(203,box459),(203,box14),(29,box460),(87,box461),(29,box462),(87,box463),(58,box464),(58,box465),(29,box466),(29,box467),(29,box468)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box469 : List (Fin 29) := [3,6,8,10,13,20,24]
private noncomputable def pos77 := box469 :: pos75
private noncomputable def neg77 := box469 :: neg0
private noncomputable def mask77 := fullMask 1 box469 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box469 ||| a) eq75
private noncomputable def box470 : List (Fin 29) := [1,4,9,17,21,27,28]
private noncomputable def box471 : List (Fin 29) := [1,4,9,18,23,25,28]
private noncomputable def box472 : List (Fin 29) := [1,5,9,15,21,26,28]
private noncomputable def box473 : List (Fin 29) := [2,5,12,15,17,22,28]
private noncomputable def box474 : List (Fin 29) := [2,4,9,17,22,23,28]
private noncomputable def box475 : List (Fin 29) := [2,5,11,15,19,23,27]
private noncomputable def box476 : List (Fin 29) := [1,4,14,16,22,26,27]
private noncomputable def box477 : List (Fin 29) := [1,4,13,17,19,25,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(232,box469),(174,box14),(58,box15),(29,box470),(29,box471),(29,box472),(29,box473),(29,box474),(145,box475),(29,box476),(58,box477)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box478 : List (Fin 29) := [3,5,8,13,15,19,24]
private noncomputable def pos79 := box478 :: pos77
private noncomputable def neg79 := box478 :: neg0
private noncomputable def mask79 := fullMask 1 box478 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box478 ||| a) eq77
private noncomputable def box479 : List (Fin 29) := [2,6,9,12,21,26,27]
private noncomputable def box480 : List (Fin 29) := [1,6,11,14,18,25,28]
private noncomputable def box481 : List (Fin 29) := [2,4,11,17,21,23,27]
private noncomputable def box482 : List (Fin 29) := [2,4,11,14,21,23,28]
private noncomputable def box483 : List (Fin 29) := [1,4,12,17,22,26,27]
private noncomputable def box484 : List (Fin 29) := [4,6,9,12,19,23,26]
private noncomputable def box485 : List (Fin 29) := [2,6,10,12,19,23,28]
private noncomputable def box486 : List (Fin 29) := [1,6,9,12,23,27,28]
private noncomputable def box487 : List (Fin 29) := [2,6,7,13,20,27,28]
private noncomputable def box488 : List (Fin 29) := [2,6,12,13,19,22,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(29,box479),(29,box480),(435,box478),(377,box14),(145,box15),(87,box481),(87,box482),(87,box483),(87,box225),(29,box484),(87,box485),(87,box486),(29,box487),(87,box488)] [] 406
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box489 : List (Fin 29) := [4,5,7,10,13,18,26]
private noncomputable def pos81 := box489 :: pos79
private noncomputable def neg81 := box489 :: neg0
private noncomputable def mask81 := fullMask 1 box489 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box489 ||| a) eq79
private noncomputable def box490 : List (Fin 29) := [1,3,14,17,22,24,28]
private noncomputable def box491 : List (Fin 29) := [3,6,12,15,20,22,24]
private noncomputable def box492 : List (Fin 29) := [2,3,12,15,22,24,28]
private noncomputable def box493 : List (Fin 29) := [2,6,8,16,21,23,27]
private noncomputable def box494 : List (Fin 29) := [2,6,14,16,21,23,24]
private noncomputable def box495 : List (Fin 29) := [1,3,12,18,23,24,28]
private noncomputable def box496 : List (Fin 29) := [3,6,8,15,18,23,27]
private noncomputable def box497 : List (Fin 29) := [1,6,12,15,19,22,28]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(406,box15),(406,box489),(116,box14),(145,box490),(29,box491),(116,box492),(261,box493),(29,box494),(87,box495),(29,box496),(58,box497)] [] 406
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box498 : List (Fin 29) := [3,6,11,12,14,17,20]
private noncomputable def pos83 := box498 :: pos81
private noncomputable def neg83 := box498 :: neg0
private noncomputable def mask83 := fullMask 1 box498 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box498 ||| a) eq81
private noncomputable def box499 : List (Fin 29) := [1,2,13,18,23,27,28]
private noncomputable def box500 : List (Fin 29) := [2,4,9,15,20,24,28]
private noncomputable def box501 : List (Fin 29) := [1,4,7,20,23,26,28]
private noncomputable def box502 : List (Fin 29) := [1,5,9,15,23,24,28]
private noncomputable def box503 : List (Fin 29) := [1,5,8,19,23,26,27]
private noncomputable def box504 : List (Fin 29) := [2,5,9,13,22,25,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(261,box498),(203,box14),(29,box499),(116,box500),(29,box501),(29,box502),(116,box503),(58,box504)] [] 203
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box505 : List (Fin 29) := [3,5,6,8,19,23,27]
private noncomputable def pos85 := box505 :: pos83
private noncomputable def neg85 := box505 :: neg0
private noncomputable def mask85 : Nat := unionDigits% 29 1 1 mask69 [4,6,8,11,12,17,19] [1,4,8,15,19,22,24] [1,6,9,12,14,17,27] [3,6,8,10,13,20,24] [3,5,8,13,15,19,24] [4,5,7,10,13,18,26] [3,6,11,12,14,17,20] [3,5,6,8,19,23,27]
private theorem cached85 : fullMask 1 box505 ||| mask83 = mask85 := by decide +kernel
private theorem eq85 : fullUnion 1 pos85 = mask85 := (congrArg (fun a => fullMask 1 box505 ||| a) eq83).trans cached85
private noncomputable def box506 : List (Fin 29) := [2,7,9,13,16,23,28]
private noncomputable def box507 : List (Fin 29) := [2,4,11,15,22,23,27]
private noncomputable def box508 : List (Fin 29) := [4,7,11,13,15,22,26]
private noncomputable def box509 : List (Fin 29) := [2,8,12,13,18,21,26]
private noncomputable def box510 : List (Fin 29) := [1,4,12,15,21,24,28]
private noncomputable def box511 : List (Fin 29) := [2,5,11,14,16,24,28]
private noncomputable def box512 : List (Fin 29) := [2,10,13,15,17,22,24]
private noncomputable def box513 : List (Fin 29) := [2,4,12,13,21,23,28]
private noncomputable def box514 : List (Fin 29) := [2,4,12,15,19,22,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(203,box15),(145,box14),(29,box506),(203,box505),(29,box507),(29,box508),(29,box509),(87,box510),(29,box511),(29,box512),(29,box513),(29,box514)] [(29,box1)] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box515 : List (Fin 29) := [1,5,11,14,17,20,24]
private noncomputable def pos87 := box515 :: pos85
private noncomputable def neg87 := box515 :: neg0
private noncomputable def mask87 := fullMask 1 box515 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box515 ||| a) eq85
private noncomputable def box516 : List (Fin 29) := [3,6,8,13,19,23,27]
private noncomputable def box517 : List (Fin 29) := [4,7,8,12,19,23,26]
private noncomputable def box518 : List (Fin 29) := [2,3,9,15,22,25,28]
private noncomputable def box519 : List (Fin 29) := [2,3,11,15,19,25,28]
private noncomputable def box520 : List (Fin 29) := [3,6,10,13,15,22,28]
private noncomputable def box521 : List (Fin 29) := [4,6,11,12,15,23,27]
private noncomputable def box522 : List (Fin 29) := [4,8,9,12,15,22,27]
private noncomputable def box523 : List (Fin 29) := [4,6,9,12,14,25,28]
private noncomputable def box524 : List (Fin 29) := [2,4,8,12,22,27,28]
private noncomputable def box525 : List (Fin 29) := [2,4,9,13,20,25,28]
private noncomputable def box526 : List (Fin 29) := [2,4,9,17,19,23,28]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(232,box516),(29,box517),(406,box14),(116,box518),(29,box519),(464,box515),(29,box520),(58,box521),(87,box522),(29,box523),(29,box524),(145,box525),(29,box526)] [] 406
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box527 : List (Fin 29) := [1,2,10,14,16,23,28]
private noncomputable def pos89 := box527 :: pos87
private noncomputable def neg89 := box527 :: neg0
private noncomputable def mask89 := fullMask 1 box527 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box527 ||| a) eq87
private noncomputable def box528 : List (Fin 29) := [3,6,8,15,18,24,26]
private noncomputable def box529 : List (Fin 29) := [3,6,9,13,20,22,26]
private noncomputable def box530 : List (Fin 29) := [3,6,11,12,19,22,26]
private noncomputable def box531 : List (Fin 29) := [4,5,8,15,21,23,26]
private noncomputable def box532 : List (Fin 29) := [3,5,7,15,21,24,27]
private noncomputable def box533 : List (Fin 29) := [4,5,8,13,19,24,27]
private noncomputable def box534 : List (Fin 29) := [4,6,9,12,18,21,27]
private noncomputable def box535 : List (Fin 29) := [4,7,8,11,20,22,27]
private noncomputable def box536 : List (Fin 29) := [4,8,12,15,18,20,22]
private noncomputable def box537 : List (Fin 29) := [4,6,8,13,18,22,27]
private noncomputable def box538 : List (Fin 29) := [3,7,9,12,19,22,26]
private noncomputable def box539 : List (Fin 29) := [5,7,9,15,19,20,24]
private noncomputable def box540 : List (Fin 29) := [5,7,9,12,17,20,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(812,box527),(464,box14),(348,box15),(58,box528),(261,box529),(290,box530),(116,box531),(174,box532),(406,box533),(58,box534),(29,box535),(58,box536),(145,box537),(29,box538),(58,box539),(58,box540)] [] 812
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box541 : List (Fin 29) := [1,3,7,15,21,24,27]
private noncomputable def pos91 := box541 :: pos89
private noncomputable def neg91 := box541 :: neg0
private noncomputable def mask91 := fullMask 1 box541 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box541 ||| a) eq89
private noncomputable def box542 : List (Fin 29) := [5,6,11,15,16,19,26]
private noncomputable def box543 : List (Fin 29) := [4,6,9,13,16,23,26]
private noncomputable def box544 : List (Fin 29) := [2,6,12,13,19,22,26]
private noncomputable def box545 : List (Fin 29) := [2,5,8,14,20,23,28]
private noncomputable def box546 : List (Fin 29) := [2,5,10,13,18,23,28]
private noncomputable def box547 : List (Fin 29) := [4,6,12,17,19,20,23]
private noncomputable def box548 : List (Fin 29) := [4,6,8,12,16,22,28]
private noncomputable def box549 : List (Fin 29) := [4,8,10,12,17,19,26]
private noncomputable def box550 : List (Fin 29) := [4,5,9,14,19,22,26]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(58,box14),(145,box15),(203,box541),(29,box542),(29,box543),(58,box544),(29,box545),(116,box546),(29,box547),(58,box548),(58,box549),(29,box550)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box551 : List (Fin 29) := [2,4,11,13,15,23,27]
private noncomputable def pos93 := box551 :: pos91
private noncomputable def neg93 := box551 :: neg0
private noncomputable def mask93 := fullMask 1 box551 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box551 ||| a) eq91
private noncomputable def box552 : List (Fin 29) := [3,5,8,12,19,22,28]
private noncomputable def box553 : List (Fin 29) := [3,6,10,14,17,20,26]
private noncomputable def box554 : List (Fin 29) := [1,5,10,17,20,24,27]
private noncomputable def box555 : List (Fin 29) := [1,5,6,18,22,26,28]
private noncomputable def box556 : List (Fin 29) := [1,6,8,17,22,24,27]
private noncomputable def box557 : List (Fin 29) := [5,6,9,14,17,22,24]
private noncomputable def box558 : List (Fin 29) := [2,5,9,15,17,22,28]
private noncomputable def box559 : List (Fin 29) := [3,6,9,16,19,22,24]
private noncomputable def box560 : List (Fin 29) := [4,6,9,13,17,20,26]
private noncomputable def box561 : List (Fin 29) := [3,5,8,14,20,24,26]
private noncomputable def box562 : List (Fin 29) := [2,6,12,16,20,21,24]
private noncomputable def box563 : List (Fin 29) := [4,6,9,14,19,21,24]
private noncomputable def box564 : List (Fin 29) := [1,6,9,14,19,24,28]
private noncomputable def box565 : List (Fin 29) := [2,6,8,12,17,24,28]
private noncomputable def box566 : List (Fin 29) := [1,6,7,17,22,24,28]
private noncomputable def box567 : List (Fin 29) := [1,6,12,15,20,23,26]
private noncomputable def box568 : List (Fin 29) := [1,5,13,17,20,23,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(1769,box14),(1595,box551),(957,box552),(754,box15),(29,box553),(29,box554),(174,box555),(203,box556),(29,box557),(58,box558),(319,box559),(174,box560),(522,box561),(29,box562),(58,box563),(435,box564),(145,box565),(58,box566),(174,box567),(58,box568)] [] 1827
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box569 : List (Fin 29) := [1,5,9,17,20,24,27]
private noncomputable def box570 : List (Fin 29) := [2,7,13,16,18,21,22]
private noncomputable def box571 : List (Fin 29) := [3,4,9,15,19,20,28]
private noncomputable def box572 : List (Fin 29) := [3,4,12,17,19,20,26]
private noncomputable def box573 : List (Fin 29) := [2,6,10,13,18,22,26]
private noncomputable def box574 : List (Fin 29) := [3,5,8,11,17,23,28]
private noncomputable def box575 : List (Fin 29) := [3,6,8,12,16,23,27]
private noncomputable def box576 : List (Fin 29) := [3,5,8,12,16,23,28]
private noncomputable def box577 : List (Fin 29) := [3,5,8,14,19,21,27]
private noncomputable def box578 : List (Fin 29) := [2,7,10,13,18,23,24]
private noncomputable def box579 : List (Fin 29) := [4,7,10,12,17,19,24]
private noncomputable def box580 : List (Fin 29) := [1,4,12,15,18,24,28]
private noncomputable def box581 : List (Fin 29) := [4,7,10,12,15,21,24]
private noncomputable def box582 : List (Fin 29) := [2,4,7,19,21,24,27]
private noncomputable def box583 : List (Fin 29) := [1,4,10,15,19,24,28]
private noncomputable def box584 : List (Fin 29) := [1,7,12,13,19,22,26]
private noncomputable def box585 : List (Fin 29) := [1,4,13,16,21,22,27]
private noncomputable def box586 : List (Fin 29) := [1,5,12,16,21,22,26]
private noncomputable def box587 : List (Fin 29) := [1,5,7,15,22,24,28]
private noncomputable def box588 : List (Fin 29) := [2,6,8,13,19,24,26]
private noncomputable def box589 : List (Fin 29) := [2,5,9,15,19,23,26]
private noncomputable def box590 : List (Fin 29) := [2,5,7,13,20,23,28]
private noncomputable def box591 : List (Fin 29) := [1,4,8,13,20,26,28]
private noncomputable def box592 : List (Fin 29) := [2,4,6,13,21,26,28]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(145,box569),(406,box570),(261,box571),(812,box572),(7163,box15),(4263,box573),(928,box574),(4785,box575),(377,box576),(2581,box577),(1015,box578),(377,box579),(1479,box580),(1015,box581),(725,box582),(2146,box583),(493,box584),(1508,box585),(406,box586),(2668,box587),(2581,box14),(174,box588),(2175,box589),(464,box590),(899,box591),(522,box592)] [] 9744
private theorem checked95 : leaf95.checkCount tally 6 376740 mask93 pos93 neg0 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq93 checked95
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box551 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box541 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box527 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box515 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box505 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box498 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box489 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box478 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box469 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box459 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box446 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box436 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box426 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box407 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box393 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box387 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box371 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos19 neg0 := SignCertificate.splitExcludes box361 (by decide) ok61 ok60
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg0 := SignCertificate.splitExcludes box95 (by decide) ok59 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg0 := SignCertificate.splitExcludes box87 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box79 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box73 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box63 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box58 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box49 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box39 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box23 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box16 (by decide) ok3 ok2
private noncomputable def box593 : List (Fin 29) := [1,4,6,13,17,23,26]
private noncomputable def pos96 := box593 :: pos0
private noncomputable def neg96 := box593 :: seedNeg
private noncomputable def mask96 := fullMask 1 box593 ||| mask0
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box593 ||| a) eq0
private noncomputable def box594 : List (Fin 29) := [4,9,11,12,17,20,28]
private noncomputable def box595 : List (Fin 29) := [2,8,12,15,19,20,28]
private noncomputable def box596 : List (Fin 29) := [3,9,11,12,19,22,27]
private noncomputable def box597 : List (Fin 29) := [3,8,12,14,15,22,28]
private noncomputable def box598 : List (Fin 29) := [3,10,12,15,20,22,24]
private noncomputable def box599 : List (Fin 29) := [3,9,10,11,20,22,28]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(377,box593),(203,box14),(29,box594),(29,box595),(29,box596),(87,box597),(29,box598),(58,box599)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask0 pos0 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos0 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq0 checked97
private noncomputable def box600 : List (Fin 29) := [2,5,9,12,14,20,24]
private noncomputable def pos98 := box600 :: pos96
private noncomputable def neg98 := box600 :: seedNeg
private noncomputable def mask98 := fullMask 1 box600 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box600 ||| a) eq96
private noncomputable def box601 : List (Fin 29) := [3,4,12,15,17,26,28]
private noncomputable def box602 : List (Fin 29) := [1,4,11,17,21,27,28]
private noncomputable def box603 : List (Fin 29) := [1,4,13,16,21,26,28]
private noncomputable def box604 : List (Fin 29) := [1,8,12,15,19,23,28]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(406,box600),(29,box601),(377,box14),(116,box602),(29,box603),(29,box604)] [(145,box15)] 203
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box605 : List (Fin 29) := [1,4,5,9,15,24,28]
private noncomputable def pos100 := box605 :: pos98
private noncomputable def neg100 := box605 :: seedNeg
private noncomputable def mask100 := fullMask 1 box605 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box605 ||| a) eq98
private noncomputable def box606 : List (Fin 29) := [3,6,11,14,17,23,27]
private noncomputable def box607 : List (Fin 29) := [3,6,12,13,19,22,27]
private noncomputable def box608 : List (Fin 29) := [2,8,12,14,20,23,26]
private noncomputable def box609 : List (Fin 29) := [6,10,13,16,18,20,23]
private noncomputable def box610 : List (Fin 29) := [3,9,12,14,17,20,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(290,box14),(203,box605),(58,box606),(116,box607),(116,box608),(29,box609),(29,box610)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box611 : List (Fin 29) := [3,4,8,12,15,17,23]
private noncomputable def pos102 := box611 :: pos100
private noncomputable def neg102 := box611 :: seedNeg
private noncomputable def mask102 := fullMask 1 box611 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box611 ||| a) eq100
private noncomputable def box612 : List (Fin 29) := [1,5,11,14,21,27,28]
private noncomputable def box613 : List (Fin 29) := [2,6,12,13,21,24,27]
private noncomputable def box614 : List (Fin 29) := [1,6,12,14,22,24,28]
private noncomputable def box615 : List (Fin 29) := [2,5,9,18,20,26,27]
private noncomputable def box616 : List (Fin 29) := [1,5,10,14,23,26,28]
private noncomputable def box617 : List (Fin 29) := [2,6,9,13,20,24,28]
private noncomputable def box618 : List (Fin 29) := [2,6,11,14,18,26,27]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(261,box14),(232,box611),(58,box612),(29,box613),(58,box614),(58,box615),(29,box616),(58,box617),(58,box618)] [] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box619 : List (Fin 29) := [1,4,8,11,19,22,26]
private noncomputable def pos104 := box619 :: pos102
private noncomputable def neg104 := box619 :: seedNeg
private noncomputable def mask104 := fullMask 1 box619 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box619 ||| a) eq102
private noncomputable def box620 : List (Fin 29) := [2,8,11,14,16,23,28]
private noncomputable def box621 : List (Fin 29) := [3,6,12,15,17,20,28]
private noncomputable def box622 : List (Fin 29) := [3,6,12,14,15,24,28]
private noncomputable def box623 : List (Fin 29) := [2,5,13,15,17,24,28]
private noncomputable def box624 : List (Fin 29) := [2,7,9,15,17,24,28]
private noncomputable def box625 : List (Fin 29) := [7,9,13,14,17,20,24]
private noncomputable def box626 : List (Fin 29) := [3,6,10,15,17,23,27]
private noncomputable def box627 : List (Fin 29) := [4,10,12,14,17,23,24]
private noncomputable def box628 : List (Fin 29) := [3,6,10,14,17,24,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(29,box620),(1044,box619),(609,box14),(145,box621),(261,box622),(116,box623),(29,box624),(29,box103),(29,box625),(58,box626),(58,box627),(116,box628)] [] 609
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box629 : List (Fin 29) := [0,3,9,11,19,25,28]
private noncomputable def pos106 := box629 :: pos104
private noncomputable def neg106 := box629 :: seedNeg
private noncomputable def mask106 := fullMask 1 box629 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box629 ||| a) eq104
private noncomputable def box630 : List (Fin 29) := [4,6,8,12,15,17,23]
private noncomputable def pos107 := box630 :: pos104
private noncomputable def neg107 := box630 :: neg106
private noncomputable def mask107 := fullMask 1 box630 ||| mask104
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box630 ||| a) eq104
private noncomputable def box631 : List (Fin 29) := [2,4,13,16,23,24,27]
private noncomputable def box632 : List (Fin 29) := [2,4,14,18,20,24,27]
private noncomputable def box633 : List (Fin 29) := [2,9,12,14,20,22,26]
private noncomputable def box634 : List (Fin 29) := [2,10,11,13,20,22,27]
private noncomputable def box635 : List (Fin 29) := [3,5,12,14,21,22,27]
private noncomputable def box636 : List (Fin 29) := [1,5,14,19,22,24,27]
private noncomputable def box637 : List (Fin 29) := [2,5,12,14,21,22,28]
private noncomputable def box638 : List (Fin 29) := [2,5,12,18,19,23,27]
private noncomputable def box639 : List (Fin 29) := [2,7,13,14,19,24,26]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(174,box629),(29,box631),(203,box630),(29,box632),(174,box14),(29,box633),(29,box634),(29,box635),(58,box636),(29,box637),(29,box638),(29,box639)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask104 pos104 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos104 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq104 checked108
private noncomputable def box640 : List (Fin 29) := [1,5,10,15,17,20,23]
private noncomputable def pos109 := box640 :: pos107
private noncomputable def neg109 := box640 :: neg106
private noncomputable def mask109 : Nat := unionDigits% 29 1 1 seedMask [0,9,11,14,17,20,25] [1,4,6,13,17,23,26] [2,5,9,12,14,20,24] [1,4,5,9,15,24,28] [3,4,8,12,15,17,23] [1,4,8,11,19,22,26] [4,6,8,12,15,17,23] [1,5,10,15,17,20,23]
private theorem cached109 : fullMask 1 box640 ||| mask107 = mask109 := by decide +kernel
private theorem eq109 : fullUnion 1 pos109 = mask109 := (congrArg (fun a => fullMask 1 box640 ||| a) eq107).trans cached109
private noncomputable def box641 : List (Fin 29) := [6,7,8,14,18,24,26]
private noncomputable def box642 : List (Fin 29) := [4,7,8,13,17,26,27]
private noncomputable def box643 : List (Fin 29) := [5,7,12,13,14,26,27]
private noncomputable def box644 : List (Fin 29) := [3,7,11,14,16,22,27]
private noncomputable def box645 : List (Fin 29) := [2,6,13,14,20,24,26]
private noncomputable def box646 : List (Fin 29) := [4,7,8,13,22,24,26]
private noncomputable def box647 : List (Fin 29) := [2,8,11,14,21,22,26]
private noncomputable def box648 : List (Fin 29) := [5,6,8,14,20,25,26]
private noncomputable def box649 : List (Fin 29) := [4,6,8,14,19,23,27]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(812,box629),(1305,box640),(29,box641),(290,box642),(29,box643),(319,box644),(87,box645),(145,box646),(232,box647),(58,box648),(58,box649)] [] 812
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box650 : List (Fin 29) := [2,6,8,12,16,22,23]
private noncomputable def pos111 := box650 :: pos109
private noncomputable def neg111 := box650 :: neg106
private noncomputable def mask111 := fullMask 1 box650 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box650 ||| a) eq109
private noncomputable def box651 : List (Fin 29) := [4,5,14,15,18,22,26]
private noncomputable def box652 : List (Fin 29) := [4,5,13,14,19,21,27]
private noncomputable def box653 : List (Fin 29) := [4,5,11,15,17,23,27]
private noncomputable def box654 : List (Fin 29) := [1,7,13,15,20,24,27]
private noncomputable def box655 : List (Fin 29) := [4,9,13,14,15,20,27]
private noncomputable def box656 : List (Fin 29) := [5,8,13,14,19,20,24]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(203,box629),(145,box14),(58,box651),(203,box650),(58,box652),(58,box653),(58,box654),(29,box655),(29,box656)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box657 : List (Fin 29) := [0,6,13,17,20,22,24]
private noncomputable def pos113 := box657 :: pos111
private noncomputable def neg113 := box657 :: neg106
private noncomputable def mask113 := fullMask 1 box657 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box657 ||| a) eq111
private noncomputable def box658 : List (Fin 29) := [2,5,8,14,15,23,26]
private noncomputable def pos114 := box658 :: pos111
private noncomputable def neg114 := box658 :: neg113
private noncomputable def mask114 := fullMask 1 box658 ||| mask111
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box658 ||| a) eq111
private noncomputable def box659 : List (Fin 29) := [4,8,12,15,18,21,24]
private noncomputable def box660 : List (Fin 29) := [4,5,12,14,19,21,27]
private noncomputable def box661 : List (Fin 29) := [4,7,11,14,15,20,28]
private noncomputable def box662 : List (Fin 29) := [4,7,11,13,17,20,27]
private noncomputable def box663 : List (Fin 29) := [3,6,11,12,18,24,27]
private noncomputable def box664 : List (Fin 29) := [4,7,10,12,18,21,27]
private noncomputable def box665 : List (Fin 29) := [5,10,12,14,16,22,24]
private noncomputable def box666 : List (Fin 29) := [4,8,10,14,16,20,27]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(145,box14),(377,box629),(29,box659),(29,box660),(435,box658),(29,box661),(377,box657),(29,box662),(29,box663),(203,box664),(29,box665),(58,box666)] [(87,box1)] 406
private theorem checked115 : leaf115.checkCount tally 6 376740 mask111 pos111 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos111 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq111 checked115
private noncomputable def box667 : List (Fin 29) := [2,6,12,13,14,20,24]
private noncomputable def pos116 := box667 :: pos114
private noncomputable def neg116 := box667 :: neg113
private noncomputable def mask116 := fullMask 1 box667 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box667 ||| a) eq114
private noncomputable def box668 : List (Fin 29) := [4,5,8,16,20,23,27]
private noncomputable def box669 : List (Fin 29) := [4,5,11,14,17,23,27]
private noncomputable def box670 : List (Fin 29) := [3,8,9,14,17,22,27]
private noncomputable def box671 : List (Fin 29) := [4,8,13,15,18,22,23]
private noncomputable def box672 : List (Fin 29) := [1,5,8,15,21,26,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(203,box667),(174,box629),(203,box14),(116,box668),(58,box669),(29,box670),(29,box671),(29,box672)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box673 : List (Fin 29) := [1,2,6,12,19,23,28]
private noncomputable def pos118 := box673 :: pos116
private noncomputable def neg118 := box673 :: neg113
private noncomputable def mask118 := fullMask 1 box673 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box673 ||| a) eq116
private noncomputable def box674 : List (Fin 29) := [3,5,12,13,21,24,26]
private noncomputable def box675 : List (Fin 29) := [5,8,13,14,18,21,23]
private noncomputable def box676 : List (Fin 29) := [2,5,14,16,20,23,26]
private noncomputable def box677 : List (Fin 29) := [2,8,13,16,17,22,26]
private noncomputable def box678 : List (Fin 29) := [5,8,11,13,14,22,27]
private noncomputable def box679 : List (Fin 29) := [3,8,12,14,15,22,27]
private noncomputable def box680 : List (Fin 29) := [4,9,11,14,15,22,26]
private noncomputable def box681 : List (Fin 29) := [4,5,9,14,18,24,27]
private noncomputable def box682 : List (Fin 29) := [3,5,9,15,18,24,27]
private noncomputable def box683 : List (Fin 29) := [3,5,8,15,20,24,27]
private noncomputable def box684 : List (Fin 29) := [5,8,9,13,17,24,25]
private noncomputable def box685 : List (Fin 29) := [3,5,11,17,20,23,25]
private noncomputable def box686 : List (Fin 29) := [4,5,11,13,17,24,27]
private noncomputable def box687 : List (Fin 29) := [3,5,12,16,17,22,27]
private noncomputable def box688 : List (Fin 29) := [3,9,11,13,17,20,27]
private noncomputable def box689 : List (Fin 29) := [4,8,10,14,17,20,26]
private noncomputable def box690 : List (Fin 29) := [4,8,11,13,17,20,26]
private noncomputable def box691 : List (Fin 29) := [3,8,11,14,18,20,26]
private noncomputable def box692 : List (Fin 29) := [3,7,9,14,17,22,27]
private noncomputable def box693 : List (Fin 29) := [3,8,14,16,17,22,24]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(870,box629),(2117,box674),(377,box675),(116,box676),(754,box677),(14152,box14),(15776,box673),(754,box678),(522,box679),(8729,box680),(1479,box681),(609,box682),(6786,box683),(1247,box684),(377,box685),(1537,box686),(1247,box687),(1943,box688),(2494,box689),(2407,box690),(29,box691),(1769,box692),(377,box693),(2494,box657)] [] 16646
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def pos120 := box407 :: pos118
private noncomputable def neg120 := box407 :: neg113
private noncomputable def mask120 := fullMask 1 box407 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box407 ||| a) eq118
private noncomputable def box694 : List (Fin 29) := [4,8,10,14,19,21,24]
private noncomputable def box695 : List (Fin 29) := [2,8,9,13,19,24,27]
private noncomputable def box696 : List (Fin 29) := [6,9,11,14,18,20,23]
private noncomputable def box697 : List (Fin 29) := [4,8,11,15,19,22,23]
private noncomputable def box698 : List (Fin 29) := [4,6,11,13,19,23,25]
private noncomputable def box699 : List (Fin 29) := [4,8,9,14,18,22,25]
private noncomputable def box700 : List (Fin 29) := [2,8,11,14,19,22,26]
private noncomputable def box701 : List (Fin 29) := [2,6,9,15,20,23,27]
private noncomputable def box702 : List (Fin 29) := [4,8,9,13,17,20,27]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box414),(58,box694),(145,box14),(203,box407),(29,box695),(29,box696),(87,box657),(29,box697),(29,box698),(29,box699),(29,box700),(58,box382),(58,box701),(29,box702)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box703 : List (Fin 29) := [4,5,8,12,14,20,27]
private noncomputable def pos122 := box703 :: pos120
private noncomputable def neg122 := box703 :: neg113
private noncomputable def mask122 := fullMask 1 box703 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box703 ||| a) eq120
private noncomputable def box704 : List (Fin 29) := [2,5,12,14,17,23,28]
private noncomputable def box705 : List (Fin 29) := [3,6,8,15,16,23,28]
private noncomputable def box706 : List (Fin 29) := [2,8,12,14,17,23,26]
private noncomputable def box707 : List (Fin 29) := [2,7,9,14,16,24,28]
private noncomputable def box708 : List (Fin 29) := [3,7,13,15,17,23,24]
private noncomputable def box709 : List (Fin 29) := [2,6,10,15,18,23,27]
private noncomputable def box710 : List (Fin 29) := [2,4,15,16,22,23,26]
private noncomputable def box711 : List (Fin 29) := [2,6,10,14,16,24,28]
private noncomputable def box712 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def box713 : List (Fin 29) := [2,6,13,15,18,23,26]
private noncomputable def box714 : List (Fin 29) := [3,8,10,15,19,22,24]
private noncomputable def box715 : List (Fin 29) := [2,10,15,16,18,21,24]
private noncomputable def box716 : List (Fin 29) := [2,9,11,15,22,23,24]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(435,box704),(3161,box629),(2465,box657),(3103,box14),(29,box705),(3741,box703),(522,box706),(319,box707),(638,box708),(435,box709),(319,box710),(116,box711),(667,box712),(348,box713),(232,box714),(174,box715),(232,box716)] [(116,box1)] 4060
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box717 : List (Fin 29) := [5,8,10,12,14,17,22]
private noncomputable def pos124 := box717 :: pos122
private noncomputable def neg124 := box717 :: neg113
private noncomputable def mask124 := fullMask 1 box717 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box717 ||| a) eq122
private noncomputable def box718 : List (Fin 29) := [2,4,12,14,21,23,27]
private noncomputable def box719 : List (Fin 29) := [3,5,8,16,19,23,27]
private noncomputable def box720 : List (Fin 29) := [1,5,15,16,20,24,26]
private noncomputable def box721 : List (Fin 29) := [4,6,7,15,19,23,27]
private noncomputable def box722 : List (Fin 29) := [3,6,7,15,20,23,27]
private noncomputable def box723 : List (Fin 29) := [4,5,7,16,21,24,26]
private noncomputable def box724 : List (Fin 29) := [2,5,6,18,22,26,27]
private noncomputable def box725 : List (Fin 29) := [2,6,9,15,18,23,27]
private noncomputable def box726 : List (Fin 29) := [2,6,8,13,20,25,27]
private noncomputable def box727 : List (Fin 29) := [2,4,8,15,19,24,28]
private noncomputable def box728 : List (Fin 29) := [2,4,13,15,20,24,26]
private noncomputable def box729 : List (Fin 29) := [1,4,8,15,20,27,28]
private noncomputable def box730 : List (Fin 29) := [1,4,7,16,21,26,28]
private noncomputable def box731 : List (Fin 29) := [1,5,11,16,20,24,27]
private noncomputable def box732 : List (Fin 29) := [1,4,14,16,20,24,27]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(3335,box718),(841,box719),(928,box720),(13572,box717),(9947,box14),(13601,box629),(6322,box657),(1595,box721),(2001,box722),(783,box723),(203,box724),(5017,box725),(1305,box726),(406,box727),(6177,box728),(319,box729),(2117,box730),(116,box731),(1711,box732)] [(2175,box15)] 16443
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box733 : List (Fin 29) := [2,5,11,13,19,22,24]
private noncomputable def pos126 := box733 :: pos124
private noncomputable def neg126 := box733 :: neg113
private noncomputable def mask126 : Nat := unionDigits% 29 1 1 mask109 [2,6,8,12,16,22,23] [2,5,8,14,15,23,26] [2,6,12,13,14,20,24] [1,2,6,12,19,23,28] [1,3,5,12,15,26,28] [4,5,8,12,14,20,27] [5,8,10,12,14,17,22] [2,5,11,13,19,22,24]
private theorem cached126 : fullMask 1 box733 ||| mask124 = mask126 := by decide +kernel
private theorem eq126 : fullUnion 1 pos126 = mask126 := (congrArg (fun a => fullMask 1 box733 ||| a) eq124).trans cached126
private noncomputable def box734 : List (Fin 29) := [4,6,10,13,16,22,26]
private noncomputable def box735 : List (Fin 29) := [2,6,9,15,17,23,27]
private noncomputable def box736 : List (Fin 29) := [2,4,8,14,20,23,28]
private noncomputable def box737 : List (Fin 29) := [1,4,8,15,21,24,28]
private noncomputable def box738 : List (Fin 29) := [5,6,8,12,17,23,27]
private noncomputable def box739 : List (Fin 29) := [1,5,8,15,21,26,27]
private noncomputable def box740 : List (Fin 29) := [1,8,11,15,17,22,27]
private noncomputable def box741 : List (Fin 29) := [4,6,11,15,16,20,26]
private noncomputable def box742 : List (Fin 29) := [1,4,10,15,20,23,28]
private noncomputable def box743 : List (Fin 29) := [1,7,11,15,17,23,27]
private noncomputable def box744 : List (Fin 29) := [1,4,12,15,18,23,28]
private noncomputable def box745 : List (Fin 29) := [4,6,8,13,18,23,26]
private noncomputable def box746 : List (Fin 29) := [1,8,12,14,18,23,26]
private noncomputable def box747 : List (Fin 29) := [4,8,10,14,15,21,26]
private noncomputable def box748 : List (Fin 29) := [1,6,12,14,16,23,28]
private noncomputable def box749 : List (Fin 29) := [4,6,9,14,17,20,27]
private noncomputable def box750 : List (Fin 29) := [3,6,10,14,17,21,26]
private noncomputable def box751 : List (Fin 29) := [4,6,8,14,17,24,26]
private noncomputable def box752 : List (Fin 29) := [3,7,10,14,17,20,26]
private noncomputable def box753 : List (Fin 29) := [3,7,8,15,16,23,27]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(87,box734),(1218,box629),(1363,box14),(261,box735),(1856,box733),(116,box736),(203,box737),(58,box738),(319,box739),(290,box740),(87,box741),(116,box742),(116,box743),(319,box744),(290,box745),(261,box746),(87,box747),(261,box748),(754,box749),(261,box750),(174,box751),(319,box752),(435,box753)] [] 2233
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box754 : List (Fin 29) := [1,9,10,15,20,22,25]
private noncomputable def box755 : List (Fin 29) := [1,9,11,17,18,21,25]
private noncomputable def box756 : List (Fin 29) := [2,8,12,15,17,22,24]
private noncomputable def box757 : List (Fin 29) := [3,4,5,14,22,24,28]
private noncomputable def box758 : List (Fin 29) := [5,7,12,14,17,19,23]
private noncomputable def box759 : List (Fin 29) := [3,6,8,13,17,22,27]
private noncomputable def box760 : List (Fin 29) := [1,4,11,15,21,23,27]
private noncomputable def box761 : List (Fin 29) := [1,5,10,14,22,23,27]
private noncomputable def box762 : List (Fin 29) := [2,5,10,14,18,23,27]
private noncomputable def box763 : List (Fin 29) := [3,6,9,14,16,23,26]
private noncomputable def box764 : List (Fin 29) := [3,6,13,14,16,21,25]
private noncomputable def box765 : List (Fin 29) := [1,4,7,14,21,24,28]
private noncomputable def box766 : List (Fin 29) := [1,6,9,11,18,24,28]
private noncomputable def box767 : List (Fin 29) := [1,5,8,14,18,24,28]
private noncomputable def box768 : List (Fin 29) := [4,6,9,14,17,20,26]
private noncomputable def box769 : List (Fin 29) := [5,7,9,13,15,20,26]
private noncomputable def box770 : List (Fin 29) := [1,4,12,16,19,23,27]
private noncomputable def box771 : List (Fin 29) := [2,6,9,13,19,24,26]
private noncomputable def box772 : List (Fin 29) := [4,7,11,13,17,20,24]
private noncomputable def box773 : List (Fin 29) := [2,5,8,12,20,22,28]
private noncomputable def box774 : List (Fin 29) := [1,6,10,13,16,23,28]
private noncomputable def box775 : List (Fin 29) := [4,8,11,13,15,22,24]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(1102,box754),(2552,box755),(285679,box756),(45704,box757),(17458,box758),(33495,box657),(146479,box759),(375898,box629),(516693,box14),(361775,box760),(11919,box761),(151931,box762),(100949,box763),(29841,box764),(15225,box765),(6902,box766),(248008,box767),(77836,box768),(241338,box769),(227215,box553),(253982,box770),(159239,box544),(119509,box771),(135372,box772),(209728,box773),(24621,box774),(36192,box775)] [] 926086
private theorem checked128 : leaf128.checkCount tally 6 376740 mask126 pos126 neg113 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 neg113 := SignCertificate.splitExcludes box733 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 neg113 := SignCertificate.splitExcludes box717 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 neg113 := SignCertificate.splitExcludes box703 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 neg113 := SignCertificate.splitExcludes box407 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 neg113 := SignCertificate.splitExcludes box673 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 neg113 := SignCertificate.splitExcludes box667 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.splitExcludes box658 (by decide) ok116 ok115
private noncomputable def box776 : List (Fin 29) := [1,2,5,11,15,27,28]
private noncomputable def pos129 := box776 :: pos113
private noncomputable def neg129 := box776 :: neg106
private noncomputable def mask129 := fullMask 1 box776 ||| mask113
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box776 ||| a) eq113
private noncomputable def box777 : List (Fin 29) := [9,12,13,15,16,20,23]
private noncomputable def box778 : List (Fin 29) := [4,8,10,13,16,20,27]
private noncomputable def box779 : List (Fin 29) := [4,8,12,15,19,20,24]
private noncomputable def box780 : List (Fin 29) := [3,6,11,13,20,22,26]
private noncomputable def box781 : List (Fin 29) := [2,8,12,14,18,22,26]
private noncomputable def box782 : List (Fin 29) := [3,8,12,13,18,22,25]
private noncomputable def box783 : List (Fin 29) := [6,9,12,14,17,22,23]
private noncomputable def box784 : List (Fin 29) := [4,9,13,14,19,22,23]
private noncomputable def box785 : List (Fin 29) := [5,8,9,14,20,23,24]
private noncomputable def box786 : List (Fin 29) := [3,8,12,14,20,22,24]
private noncomputable def box787 : List (Fin 29) := [4,6,9,16,17,23,26]
private noncomputable def box788 : List (Fin 29) := [4,6,9,13,19,23,26]
private noncomputable def box789 : List (Fin 29) := [3,6,9,14,19,24,26]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(174,box152),(29,box629),(29,box777),(29,box778),(348,box779),(1392,box776),(87,box780),(29,box781),(87,box782),(1421,box14),(145,box783),(174,box784),(29,box785),(899,box786),(261,box787),(609,box788),(145,box789)] [] 1421
private theorem checked130 : leaf130.checkCount tally 6 376740 mask113 pos113 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos113 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq113 checked130
private noncomputable def box790 : List (Fin 29) := [1,5,8,12,14,19,28]
private noncomputable def pos131 := box790 :: pos129
private noncomputable def neg131 := box790 :: neg106
private noncomputable def mask131 := fullMask 1 box790 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box790 ||| a) eq129
private noncomputable def box791 : List (Fin 29) := [3,6,13,17,19,23,24]
private noncomputable def box792 : List (Fin 29) := [2,8,12,15,17,22,26]
private noncomputable def box793 : List (Fin 29) := [2,9,11,14,17,23,26]
private noncomputable def box794 : List (Fin 29) := [2,4,13,15,20,24,27]
private noncomputable def box795 : List (Fin 29) := [2,4,12,17,23,24,26]
private noncomputable def box796 : List (Fin 29) := [3,6,9,16,19,22,26]
private noncomputable def box797 : List (Fin 29) := [2,6,9,15,22,24,26]
private noncomputable def box798 : List (Fin 29) := [3,6,11,13,19,22,26]
private noncomputable def box799 : List (Fin 29) := [4,7,9,11,17,24,27]
private noncomputable def box800 : List (Fin 29) := [3,6,9,13,17,24,27]
private noncomputable def box801 : List (Fin 29) := [2,6,9,13,21,24,27]
private noncomputable def box802 : List (Fin 29) := [4,9,11,13,19,21,24]
private noncomputable def box803 : List (Fin 29) := [4,6,11,13,17,22,26]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(2639,box14),(2639,box790),(348,box791),(261,box792),(261,box793),(232,box794),(493,box795),(348,box796),(667,box797),(464,box798),(1218,box244),(203,box799),(261,box800),(406,box801),(29,box802),(145,box803),(319,box481)] [] 2639
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box804 : List (Fin 29) := [4,6,9,13,14,19,22]
private noncomputable def pos133 := box804 :: pos131
private noncomputable def neg133 := box804 :: neg106
private noncomputable def mask133 := fullMask 1 box804 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box804 ||| a) eq131
private noncomputable def box805 : List (Fin 29) := [2,5,13,14,17,26,27]
private noncomputable def box806 : List (Fin 29) := [2,5,8,16,22,24,27]
private noncomputable def box807 : List (Fin 29) := [1,3,15,17,21,24,28]
private noncomputable def box808 : List (Fin 29) := [1,8,12,15,18,24,27]
private noncomputable def box809 : List (Fin 29) := [2,8,11,14,17,23,26]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(174,box629),(29,box805),(232,box804),(174,box14),(145,box806),(29,box807),(29,box808),(29,box809)] [] 203
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box810 : List (Fin 29) := [1,4,7,13,18,23,27]
private noncomputable def pos135 := box810 :: pos133
private noncomputable def neg135 := box810 :: neg106
private noncomputable def mask135 := fullMask 1 box810 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box810 ||| a) eq133
private noncomputable def box811 : List (Fin 29) := [2,5,11,15,17,22,28]
private noncomputable def box812 : List (Fin 29) := [2,10,12,14,17,21,26]
private noncomputable def box813 : List (Fin 29) := [3,6,9,16,20,21,26]
private noncomputable def box814 : List (Fin 29) := [3,6,10,15,17,22,26]
private noncomputable def box815 : List (Fin 29) := [3,6,13,14,17,21,26]
private noncomputable def box816 : List (Fin 29) := [5,8,12,15,16,20,24]
private noncomputable def box817 : List (Fin 29) := [2,6,11,14,16,22,28]
private noncomputable def box818 : List (Fin 29) := [2,6,9,14,22,24,26]
private noncomputable def box819 : List (Fin 29) := [5,6,10,15,20,22,24]
private noncomputable def box820 : List (Fin 29) := [2,5,10,15,21,24,26]
private noncomputable def box821 : List (Fin 29) := [2,8,12,14,18,21,26]
private noncomputable def box822 : List (Fin 29) := [5,8,11,14,17,20,24]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(174,box811),(493,box629),(812,box810),(232,box812),(319,box14),(145,box813),(145,box814),(29,box815),(290,box816),(145,box817),(174,box818),(174,box819),(29,box820),(58,box821),(145,box822)] [] 812
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box823 : List (Fin 29) := [2,5,6,13,15,24,27]
private noncomputable def pos137 := box823 :: pos135
private noncomputable def neg137 := box823 :: neg106
private noncomputable def mask137 := fullMask 1 box823 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box823 ||| a) eq135
private noncomputable def box824 : List (Fin 29) := [1,6,8,17,22,23,28]
private noncomputable def box825 : List (Fin 29) := [4,8,13,18,20,21,22]
private noncomputable def box826 : List (Fin 29) := [4,8,10,13,14,22,27]
private noncomputable def box827 : List (Fin 29) := [1,8,13,17,18,23,26]
private noncomputable def box828 : List (Fin 29) := [5,8,12,14,18,20,23]
private noncomputable def box829 : List (Fin 29) := [2,8,12,14,17,20,27]
private noncomputable def box830 : List (Fin 29) := [3,8,11,14,19,21,24]
private noncomputable def box831 : List (Fin 29) := [4,6,12,14,19,22,24]
private noncomputable def box832 : List (Fin 29) := [4,8,9,14,20,22,24]
private noncomputable def box833 : List (Fin 29) := [4,8,12,14,17,20,24]
private noncomputable def box834 : List (Fin 29) := [4,9,13,14,19,20,23]
private noncomputable def box835 : List (Fin 29) := [4,10,13,14,17,21,23]
private noncomputable def box836 : List (Fin 29) := [4,8,12,15,17,22,23]
private noncomputable def box837 : List (Fin 29) := [1,4,14,20,22,23,27]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(58,box824),(2378,box629),(116,box825),(58,box826),(2204,box823),(58,box827),(2436,box14),(580,box828),(232,box829),(58,box830),(174,box831),(261,box832),(87,box833),(145,box834),(377,box835),(928,box836),(290,box837)] [(348,box1)] 2436
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box838 : List (Fin 29) := [2,4,6,13,20,23,27]
private noncomputable def pos139 := box838 :: pos137
private noncomputable def neg139 := box838 :: neg106
private noncomputable def mask139 : Nat := unionDigits% 29 1 1 mask109 [2,6,8,12,16,22,23] [0,6,13,17,20,22,24] [1,2,5,11,15,27,28] [1,5,8,12,14,19,28] [4,6,9,13,14,19,22] [1,4,7,13,18,23,27] [2,5,6,13,15,24,27] [2,4,6,13,20,23,27]
private theorem cached139 : fullMask 1 box838 ||| mask137 = mask139 := by decide +kernel
private theorem eq139 : fullUnion 1 pos139 = mask139 := (congrArg (fun a => fullMask 1 box838 ||| a) eq137).trans cached139
private noncomputable def box839 : List (Fin 29) := [2,6,12,14,17,22,27]
private noncomputable def box840 : List (Fin 29) := [5,8,12,13,15,23,24]
private noncomputable def box841 : List (Fin 29) := [5,9,11,14,15,21,24]
private noncomputable def box842 : List (Fin 29) := [5,8,13,14,15,21,24]
private noncomputable def box843 : List (Fin 29) := [1,8,12,15,17,21,28]
private noncomputable def box844 : List (Fin 29) := [4,8,12,15,16,20,24]
private noncomputable def box845 : List (Fin 29) := [3,5,9,13,17,22,28]
private noncomputable def box846 : List (Fin 29) := [3,5,12,15,17,22,26]
private noncomputable def box847 : List (Fin 29) := [5,8,11,14,17,19,24]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(145,box629),(232,box14),(29,box839),(174,box838),(58,box840),(29,box841),(29,box842),(29,box843),(29,box844),(29,box845),(29,box846),(29,box847)] [] 203
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box848 : List (Fin 29) := [4,5,8,14,17,23,24]
private noncomputable def pos141 := box848 :: pos139
private noncomputable def neg141 := box848 :: neg106
private noncomputable def mask141 := fullMask 1 box848 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box848 ||| a) eq139
private noncomputable def box849 : List (Fin 29) := [4,6,8,13,17,22,27]
private noncomputable def box850 : List (Fin 29) := [2,7,13,15,19,22,24]
private noncomputable def box851 : List (Fin 29) := [4,6,10,13,15,21,27]
private noncomputable def box852 : List (Fin 29) := [2,5,12,15,20,22,26]
private noncomputable def box853 : List (Fin 29) := [2,6,10,13,16,22,28]
private noncomputable def box854 : List (Fin 29) := [3,6,11,14,16,20,27]
private noncomputable def box855 : List (Fin 29) := [3,6,11,13,17,20,27]
private noncomputable def box856 : List (Fin 29) := [1,6,11,15,20,23,27]
private noncomputable def box857 : List (Fin 29) := [2,6,12,15,16,22,27]
private noncomputable def box858 : List (Fin 29) := [2,8,12,13,17,20,27]
private noncomputable def box859 : List (Fin 29) := [2,6,12,15,18,21,26]
private noncomputable def box860 : List (Fin 29) := [2,6,11,14,19,22,26]
private noncomputable def box861 : List (Fin 29) := [1,7,12,14,20,22,27]
private noncomputable def box862 : List (Fin 29) := [1,9,12,13,20,22,27]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(435,box14),(522,box629),(29,box849),(116,box850),(87,box851),(493,box848),(116,box852),(87,box853),(29,box854),(58,box855),(116,box856),(58,box857),(87,box858),(116,box859),(29,box860),(58,box861),(87,box862)] [] 609
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box863 : List (Fin 29) := [2,4,8,15,20,22,28]
private noncomputable def box864 : List (Fin 29) := [1,4,9,14,20,24,28]
private noncomputable def box865 : List (Fin 29) := [1,6,11,12,17,23,28]
private noncomputable def box866 : List (Fin 29) := [1,6,13,14,17,23,27]
private noncomputable def box867 : List (Fin 29) := [2,6,8,13,16,23,28]
private noncomputable def box868 : List (Fin 29) := [1,4,6,13,23,26,28]
private noncomputable def box869 : List (Fin 29) := [2,6,12,13,17,22,26]
private noncomputable def box870 : List (Fin 29) := [3,5,8,12,22,23,27]
private noncomputable def box871 : List (Fin 29) := [5,7,8,13,15,22,26]
private noncomputable def box872 : List (Fin 29) := [3,5,10,16,18,20,26]
private noncomputable def box873 : List (Fin 29) := [2,5,11,15,19,20,27]
private noncomputable def box874 : List (Fin 29) := [3,5,9,15,18,22,26]
private noncomputable def box875 : List (Fin 29) := [2,5,10,15,18,23,26]
private noncomputable def box876 : List (Fin 29) := [4,8,11,13,17,20,23]
private noncomputable def box877 : List (Fin 29) := [4,8,10,13,14,19,26]
private noncomputable def box878 : List (Fin 29) := [4,8,12,14,16,19,23]
private noncomputable def box879 : List (Fin 29) := [1,4,8,18,23,24,27]
private noncomputable def box880 : List (Fin 29) := [1,5,9,15,21,24,27]
private noncomputable def box881 : List (Fin 29) := [2,5,11,14,17,22,27]
private noncomputable def box882 : List (Fin 29) := [1,3,7,17,22,24,28]
private noncomputable def box883 : List (Fin 29) := [4,7,8,12,17,20,27]
private noncomputable def box884 : List (Fin 29) := [2,6,12,14,18,20,26]
private noncomputable def box885 : List (Fin 29) := [4,6,8,12,18,21,27]
private noncomputable def box886 : List (Fin 29) := [3,7,10,13,15,20,26]
private noncomputable def box887 : List (Fin 29) := [3,6,12,15,19,20,24]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(188181,box14),(232,box863),(93583,box864),(28565,box865),(4060,box866),(33176,box867),(17487,box868),(104835,box869),(20039,box870),(21315,box871),(3248,box872),(31523,box873),(7047,box874),(34423,box875),(100079,box629),(44979,box876),(6351,box877),(63655,box878),(41876,box879),(87551,box880),(83114,box881),(15138,box882),(7569,box883),(957,box884),(12528,box885),(56057,box886),(50112,box887),(36540,box326)] [] 288260
private theorem checked143 : leaf143.checkCount tally 6 376740 mask141 pos141 neg106 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq141 checked143
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg106 := SignCertificate.splitExcludes box848 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg106 := SignCertificate.splitExcludes box838 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg106 := SignCertificate.splitExcludes box823 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg106 := SignCertificate.splitExcludes box810 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg106 := SignCertificate.splitExcludes box804 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg106 := SignCertificate.splitExcludes box790 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos113 neg106 := SignCertificate.splitExcludes box776 (by decide) ok131 ok130
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg106 := SignCertificate.splitExcludes box657 (by decide) ok129 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg106 := SignCertificate.splitExcludes box650 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg106 := SignCertificate.splitExcludes box640 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.splitExcludes box630 (by decide) ok109 ok108
private noncomputable def box888 : List (Fin 29) := [1,4,9,14,17,20,24]
private noncomputable def pos144 := box888 :: pos106
private noncomputable def neg144 := box888 :: seedNeg
private noncomputable def mask144 : Nat := unionDigits% 29 1 1 seedMask [0,9,11,14,17,20,25] [1,4,6,13,17,23,26] [2,5,9,12,14,20,24] [1,4,5,9,15,24,28] [3,4,8,12,15,17,23] [1,4,8,11,19,22,26] [0,3,9,11,19,25,28] [1,4,9,14,17,20,24]
private theorem cached144 : fullMask 1 box888 ||| mask106 = mask144 := by decide +kernel
private theorem eq144 : fullUnion 1 pos144 = mask144 := (congrArg (fun a => fullMask 1 box888 ||| a) eq106).trans cached144
private noncomputable def box889 : List (Fin 29) := [3,5,6,15,23,27,28]
private noncomputable def box890 : List (Fin 29) := [5,8,11,12,13,27,28]
private noncomputable def box891 : List (Fin 29) := [3,6,8,13,18,23,28]
private noncomputable def box892 : List (Fin 29) := [3,7,11,12,15,24,28]
private noncomputable def box893 : List (Fin 29) := [2,6,11,13,22,23,27]
private noncomputable def box894 : List (Fin 29) := [2,5,10,13,23,26,27]
private noncomputable def box895 : List (Fin 29) := [3,6,8,12,21,26,27]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(29,box889),(203,box14),(319,box888),(29,box890),(87,box891),(58,box892),(58,box893),(29,box894),(29,box895)] [] 203
private theorem checked145 : leaf145.checkCount tally 6 376740 mask106 pos106 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos106 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq106 checked145
private noncomputable def box896 : List (Fin 29) := [1,3,6,13,17,20,28]
private noncomputable def pos146 := box896 :: pos144
private noncomputable def neg146 := box896 :: seedNeg
private noncomputable def mask146 := fullMask 1 box896 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box896 ||| a) eq144
private noncomputable def box897 : List (Fin 29) := [2,7,11,15,18,22,27]
private noncomputable def box898 : List (Fin 29) := [5,9,11,14,15,19,27]
private noncomputable def box899 : List (Fin 29) := [4,5,9,15,22,23,26]
private noncomputable def box900 : List (Fin 29) := [2,5,12,15,23,24,26]
private noncomputable def box901 : List (Fin 29) := [4,8,10,12,15,24,27]
private noncomputable def box902 : List (Fin 29) := [4,8,9,14,15,23,27]
private noncomputable def box903 : List (Fin 29) := [4,9,11,14,18,21,24]
private noncomputable def box904 : List (Fin 29) := [2,8,12,14,19,22,26]
private noncomputable def box905 : List (Fin 29) := [2,5,11,14,22,24,27]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(29,box897),(203,box896),(203,box14),(29,box898),(29,box899),(58,box900),(87,box156),(29,box901),(29,box902),(29,box903),(29,box904),(87,box905)] [] 203
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box896 (by decide) region13 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box888 (by decide) ok146 ok145
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box629 (by decide) ok144 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box619 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box611 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box605 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box600 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box593 (by decide) ok98 ok97
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box15 (by decide) ok96 ok1

theorem region14 : SignCertificate.Excludes 28 6 [[1,6,9,11,14,19,23],[0,5,9,14,20,24,27],[1,4,8,12,15,20,27],[1,3,6,9,13,20,28],[0,4,12,14,19,24,26],[1,5,8,12,15,22,24],[1,4,11,12,15,20,23],[2,4,6,12,15,20,26],[2,4,5,12,14,23,27],[3,5,6,12,13,15,24],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,7,10,16,18,21,25]] := ok0

end MMSConjecture.N29K7
