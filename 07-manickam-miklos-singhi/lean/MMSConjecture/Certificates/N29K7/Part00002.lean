import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,3,6,9,16,21,28]
private noncomputable def box1 : List (Fin 29) := [2,4,7,11,16,20,25]
private noncomputable def box2 : List (Fin 29) := [1,9,11,12,14,19,24]
private noncomputable def box3 : List (Fin 29) := [1,4,9,12,17,21,24]
private noncomputable def box4 : List (Fin 29) := [2,3,10,11,13,16,28]
private noncomputable def box5 : List (Fin 29) := [3,6,10,13,14,19,23]
private noncomputable def box6 : List (Fin 29) := [1,6,9,13,16,19,23]
private noncomputable def box7 : List (Fin 29) := [0,5,9,14,19,22,26]
private noncomputable def box8 : List (Fin 29) := [1,5,7,12,14,19,27]
private noncomputable def box9 : List (Fin 29) := [1,2,6,10,16,23,25]
private noncomputable def box10 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def box11 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box12 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box13 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13]
private noncomputable def box14 : List (Fin 29) := [0,8,11,13,19,22,25]
private noncomputable def box15 : List (Fin 29) := [0,6,12,16,19,20,26]
private noncomputable def box16 : List (Fin 29) := [0,5,7,15,18,25,27]
private noncomputable def box17 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box14,box15,box16,box17]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [0,5,9,14,19,22,26] [1,6,9,13,16,19,23] [3,6,10,13,14,19,23] [2,3,10,11,13,16,28] [1,4,9,12,17,21,24] [1,9,11,12,14,19,24] [2,4,7,11,16,20,25] [2,3,6,9,16,21,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box18 : List (Fin 29) := [0,3,11,16,17,23,27]
private noncomputable def pos0 := box18 :: seedPos
private noncomputable def neg0 := box18 :: seedNeg
private noncomputable def mask0 := fullMask 1 box18 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [5,7,9,13,14,16,21]
private noncomputable def pos1 := box19 :: seedPos
private noncomputable def neg1 := box19 :: neg0
private noncomputable def mask1 := fullMask 1 box19 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [2,4,10,14,22,25,28]
private noncomputable def box21 : List (Fin 29) := [2,6,10,12,23,24,28]
private noncomputable def box22 : List (Fin 29) := [2,6,11,12,19,26,28]
private noncomputable def box23 : List (Fin 29) := [2,5,9,15,19,25,28]
private noncomputable def box24 : List (Fin 29) := [3,6,11,14,20,25,26]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(174,box18),(58,box20),(203,box19),(145,box17),(87,box21),(29,box22),(29,box23),(29,box16),(58,box14),(29,box24)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box25 : List (Fin 29) := [2,5,7,12,14,23,25]
private noncomputable def pos3 := box25 :: pos1
private noncomputable def neg3 := box25 :: neg0
private noncomputable def mask3 := fullMask 1 box25 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box25 ||| a) eq1
private noncomputable def box26 : List (Fin 29) := [1,6,10,17,21,23,28]
private noncomputable def box27 : List (Fin 29) := [8,9,10,11,18,22,28]
private noncomputable def box28 : List (Fin 29) := [3,6,10,15,19,21,28]
private noncomputable def box29 : List (Fin 29) := [4,9,10,15,17,21,27]
private noncomputable def box30 : List (Fin 29) := [8,9,13,15,18,21,24]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(116,box18),(232,box25),(87,box15),(29,box26),(29,box27),(58,box14),(116,box17),(58,box28),(87,box29),(29,box30)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box31 : List (Fin 29) := [1,3,5,9,17,24,27]
private noncomputable def pos5 := box31 :: pos3
private noncomputable def neg5 := box31 :: neg0
private noncomputable def mask5 := fullMask 1 box31 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box31 ||| a) eq3
private noncomputable def box32 : List (Fin 29) := [4,7,9,14,21,23,26]
private noncomputable def box33 : List (Fin 29) := [4,7,12,14,16,21,28]
private noncomputable def box34 : List (Fin 29) := [5,7,12,14,18,21,26]
private noncomputable def box35 : List (Fin 29) := [2,6,10,15,18,23,28]
private noncomputable def box36 : List (Fin 29) := [2,9,13,15,18,23,26]
private noncomputable def box37 : List (Fin 29) := [7,10,13,15,20,22,23]
private noncomputable def box38 : List (Fin 29) := [4,9,13,15,18,21,25]
private noncomputable def box39 : List (Fin 29) := [4,7,11,15,16,21,28]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(203,box31),(87,box15),(29,box17),(174,box14),(29,box32),(87,box33),(29,box34),(87,box35),(29,box36),(29,box37),(29,box38),(29,box39)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box40 : List (Fin 29) := [3,5,9,14,16,19,21]
private noncomputable def pos7 := box40 :: pos5
private noncomputable def neg7 := box40 :: neg0
private noncomputable def mask7 := fullMask 1 box40 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box40 ||| a) eq5
private noncomputable def box41 : List (Fin 29) := [2,6,10,12,21,24,28]
private noncomputable def box42 : List (Fin 29) := [4,10,11,12,15,24,28]
private noncomputable def box43 : List (Fin 29) := [2,7,11,13,18,23,28]
private noncomputable def box44 : List (Fin 29) := [2,4,10,14,21,25,28]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(58,box18),(87,box17),(203,box40),(145,box16),(87,box41),(29,box42),(145,box14),(58,box43),(29,box44)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box45 : List (Fin 29) := [4,6,8,10,14,18,25]
private noncomputable def pos9 := box45 :: pos7
private noncomputable def neg9 := box45 :: neg0
private noncomputable def mask9 := fullMask 1 box45 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box45 ||| a) eq7
private noncomputable def box46 : List (Fin 29) := [1,7,12,13,20,24,28]
private noncomputable def box47 : List (Fin 29) := [2,7,12,14,19,21,28]
private noncomputable def box48 : List (Fin 29) := [2,4,12,14,20,24,28]
private noncomputable def box49 : List (Fin 29) := [2,6,13,15,21,23,26]
private noncomputable def box50 : List (Fin 29) := [2,5,9,15,22,23,28]
private noncomputable def box51 : List (Fin 29) := [5,7,12,15,20,23,24]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(203,box18),(203,box45),(116,box17),(58,box14),(58,box46),(87,box47),(29,box48),(29,box49),(29,box50),(29,box51)] [] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box52 : List (Fin 29) := [2,9,11,12,14,20,24]
private noncomputable def pos11 := box52 :: pos9
private noncomputable def neg11 := box52 :: neg0
private noncomputable def mask11 := fullMask 1 box52 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box52 ||| a) eq9
private noncomputable def box53 : List (Fin 29) := [3,5,9,15,19,23,28]
private noncomputable def box54 : List (Fin 29) := [4,6,10,15,17,21,28]
private noncomputable def box55 : List (Fin 29) := [3,6,10,13,19,22,28]
private noncomputable def box56 : List (Fin 29) := [4,6,10,15,19,23,26]
private noncomputable def box57 : List (Fin 29) := [3,7,10,14,16,23,28]
private noncomputable def box58 : List (Fin 29) := [3,6,8,16,18,23,28]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(29,box18),(203,box52),(29,box14),(145,box17),(174,box16),(29,box53),(29,box54),(87,box55),(29,box56),(29,box57),(29,box58),(29,box15)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box59 : List (Fin 29) := [1,4,7,14,18,20,26]
private noncomputable def pos13 := box59 :: pos11
private noncomputable def neg13 := box59 :: neg0
private noncomputable def mask13 := fullMask 1 box59 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box59 ||| a) eq11
private noncomputable def box60 : List (Fin 29) := [5,9,10,13,21,23,25]
private noncomputable def box61 : List (Fin 29) := [2,6,10,12,20,24,28]
private noncomputable def box62 : List (Fin 29) := [5,6,10,12,17,23,28]
private noncomputable def box63 : List (Fin 29) := [5,6,9,12,17,24,28]
private noncomputable def box64 : List (Fin 29) := [6,8,10,15,22,23,24]
private noncomputable def box65 : List (Fin 29) := [3,6,10,14,16,24,28]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(290,box59),(29,box60),(116,box18),(29,box61),(29,box62),(58,box63),(174,box14),(29,box64),(87,box65)] [] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box66 : List (Fin 29) := [2,4,5,10,15,23,28]
private noncomputable def pos15 := box66 :: pos13
private noncomputable def neg15 := box66 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [5,7,9,13,14,16,21] [2,5,7,12,14,23,25] [1,3,5,9,17,24,27] [3,5,9,14,16,19,21] [4,6,8,10,14,18,25] [2,9,11,12,14,20,24] [1,4,7,14,18,20,26] [2,4,5,10,15,23,28]
private theorem cached15 : fullMask 1 box66 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box66 ||| a) eq13).trans cached15
private noncomputable def box67 : List (Fin 29) := [5,9,14,15,18,21,24]
private noncomputable def box68 : List (Fin 29) := [6,9,13,14,20,21,24]
private noncomputable def box69 : List (Fin 29) := [3,9,12,14,17,21,27]
private noncomputable def box70 : List (Fin 29) := [6,9,11,14,18,21,25]
private noncomputable def box71 : List (Fin 29) := [3,7,9,13,20,23,27]
private noncomputable def box72 : List (Fin 29) := [3,6,13,14,18,24,26]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(203,box66),(87,box18),(87,box15),(116,box14),(87,box17),(29,box67),(29,box68),(58,box69),(58,box70),(29,box16),(29,box71),(29,box72)] [] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box73 : List (Fin 29) := [4,7,9,10,15,21,23]
private noncomputable def pos17 := box73 :: pos15
private noncomputable def neg17 := box73 :: neg0
private noncomputable def mask17 := fullMask 1 box73 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box73 ||| a) eq15
private noncomputable def box74 : List (Fin 29) := [2,6,8,14,18,26,28]
private noncomputable def box75 : List (Fin 29) := [2,6,10,13,18,24,28]
private noncomputable def box76 : List (Fin 29) := [2,5,11,13,19,24,28]
private noncomputable def box77 : List (Fin 29) := [2,5,10,14,19,24,28]
private noncomputable def box78 : List (Fin 29) := [2,5,9,14,20,24,28]
private noncomputable def box79 : List (Fin 29) := [2,6,12,14,20,25,26]
private noncomputable def box80 : List (Fin 29) := [2,5,12,14,20,22,28]
private noncomputable def box81 : List (Fin 29) := [3,5,9,14,17,25,28]
private noncomputable def box82 : List (Fin 29) := [3,6,11,14,18,21,28]
private noncomputable def box83 : List (Fin 29) := [3,5,11,14,18,24,27]
private noncomputable def box84 : List (Fin 29) := [3,6,12,14,18,24,26]
private noncomputable def box85 : List (Fin 29) := [2,6,11,14,18,25,27]
private noncomputable def box86 : List (Fin 29) := [2,5,11,14,17,25,28]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(406,box18),(290,box14),(493,box73),(87,box74),(116,box16),(203,box15),(232,box17),(87,box75),(87,box76),(29,box77),(58,box78),(58,box79),(87,box80),(58,box81),(87,box82),(29,box83),(29,box84),(58,box85),(29,box86)] [] 609
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box87 : List (Fin 29) := [0,2,9,14,21,24,27]
private noncomputable def pos19 := box87 :: pos17
private noncomputable def neg19 := box87 :: neg0
private noncomputable def mask19 := fullMask 1 box87 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box87 ||| a) eq17
private noncomputable def box88 : List (Fin 29) := [4,8,11,12,15,17,23]
private noncomputable def pos20 := box88 :: pos17
private noncomputable def neg20 := box88 :: neg19
private noncomputable def mask20 := fullMask 1 box88 ||| mask17
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box88 ||| a) eq17
private noncomputable def box89 : List (Fin 29) := [6,7,10,14,19,21,26]
private noncomputable def box90 : List (Fin 29) := [4,5,7,13,20,25,28]
private noncomputable def box91 : List (Fin 29) := [3,5,7,13,20,26,28]
private noncomputable def box92 : List (Fin 29) := [3,5,12,13,19,22,28]
private noncomputable def box93 : List (Fin 29) := [3,6,10,13,18,22,28]
private noncomputable def box94 : List (Fin 29) := [3,7,10,15,20,24,25]
private noncomputable def box95 : List (Fin 29) := [2,7,10,16,19,24,26]
private noncomputable def box96 : List (Fin 29) := [3,7,12,13,19,23,26]
private noncomputable def box97 : List (Fin 29) := [3,6,11,17,19,24,25]
private noncomputable def box98 : List (Fin 29) := [3,6,10,14,20,24,26]
private noncomputable def box99 : List (Fin 29) := [3,6,7,14,20,24,28]
private noncomputable def box100 : List (Fin 29) := [3,7,11,17,19,22,25]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(2204,box87),(58,box89),(2465,box88),(1363,box16),(58,box90),(87,box91),(870,box15),(1160,box17),(87,box92),(1276,box93),(464,box94),(116,box95),(174,box96),(58,box97),(174,box98),(203,box99),(116,box100)] [] 2639
private theorem checked21 : leaf21.checkCount tally 6 376740 mask17 pos17 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos17 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq17 checked21
private noncomputable def box101 : List (Fin 29) := [3,5,9,12,15,18,28]
private noncomputable def pos22 := box101 :: pos20
private noncomputable def neg22 := box101 :: neg19
private noncomputable def mask22 := fullMask 1 box101 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box101 ||| a) eq20
private noncomputable def box102 : List (Fin 29) := [2,6,10,13,20,24,27]
private noncomputable def box103 : List (Fin 29) := [2,6,11,14,19,23,27]
private noncomputable def box104 : List (Fin 29) := [4,7,10,13,19,23,26]
private noncomputable def box105 : List (Fin 29) := [5,6,7,14,22,24,27]
private noncomputable def box106 : List (Fin 29) := [4,6,7,15,21,24,27]
private noncomputable def box107 : List (Fin 29) := [6,7,13,16,19,21,24]
private noncomputable def box108 : List (Fin 29) := [4,7,12,16,19,23,24]
private noncomputable def box109 : List (Fin 29) := [2,7,11,16,21,23,25]
private noncomputable def box110 : List (Fin 29) := [4,7,11,14,19,23,25]
private noncomputable def box111 : List (Fin 29) := [3,7,12,14,20,23,25]
private noncomputable def box112 : List (Fin 29) := [5,6,12,14,19,23,25]
private noncomputable def box113 : List (Fin 29) := [5,7,10,13,16,23,27]
private noncomputable def box114 : List (Fin 29) := [5,7,11,14,16,24,26]
private noncomputable def box115 : List (Fin 29) := [5,7,11,16,17,23,25]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(174,box102),(116,box103),(2088,box87),(2842,box101),(174,box104),(667,box15),(957,box14),(1972,box17),(58,box105),(87,box106),(232,box107),(174,box108),(464,box109),(406,box110),(29,box111),(116,box112),(319,box113),(29,box114),(870,box115)] [] 2842
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box116 : List (Fin 29) := [4,6,8,12,15,19,26]
private noncomputable def pos24 := box116 :: pos22
private noncomputable def neg24 := box116 :: neg19
private noncomputable def mask24 := fullMask 1 box116 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box116 ||| a) eq22
private noncomputable def box117 : List (Fin 29) := [5,10,13,14,20,22,23]
private noncomputable def box118 : List (Fin 29) := [3,7,13,17,18,23,24]
private noncomputable def box119 : List (Fin 29) := [1,7,13,17,21,23,25]
private noncomputable def box120 : List (Fin 29) := [5,7,15,17,20,21,23]
private noncomputable def box121 : List (Fin 29) := [1,7,11,14,18,23,28]
private noncomputable def box122 : List (Fin 29) := [5,7,10,15,18,22,25]
private noncomputable def box123 : List (Fin 29) := [3,6,7,17,21,22,28]
private noncomputable def box124 : List (Fin 29) := [3,7,10,17,19,22,25]
private noncomputable def box125 : List (Fin 29) := [3,5,10,18,22,23,25]
private noncomputable def box126 : List (Fin 29) := [3,5,13,17,20,22,25]
private noncomputable def box127 : List (Fin 29) := [2,5,13,18,20,23,25]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(2233,box87),(3190,box116),(58,box117),(203,box118),(116,box119),(87,box120),(145,box121),(1566,box18),(812,box122),(87,box123),(145,box124),(58,box125),(377,box126),(203,box127),(87,box17),(725,box14)] [] 2436
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box128 : List (Fin 29) := [3,6,12,14,16,19,23]
private noncomputable def pos26 := box128 :: pos24
private noncomputable def neg26 := box128 :: neg19
private noncomputable def mask26 := fullMask 1 box128 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box128 ||| a) eq24
private noncomputable def box129 : List (Fin 29) := [2,5,11,15,20,24,26]
private noncomputable def box130 : List (Fin 29) := [7,8,10,15,17,20,26]
private noncomputable def box131 : List (Fin 29) := [2,7,9,13,17,24,28]
private noncomputable def box132 : List (Fin 29) := [5,7,10,11,18,22,28]
private noncomputable def box133 : List (Fin 29) := [4,5,10,11,18,25,28]
private noncomputable def box134 : List (Fin 29) := [4,5,9,11,21,26,27]
private noncomputable def box135 : List (Fin 29) := [5,8,10,13,16,21,28]
private noncomputable def box136 : List (Fin 29) := [4,9,10,13,20,21,26]
private noncomputable def box137 : List (Fin 29) := [2,7,10,12,17,25,28]
private noncomputable def box138 : List (Fin 29) := [5,7,10,12,18,24,26]
private noncomputable def box139 : List (Fin 29) := [6,8,11,13,17,21,26]
private noncomputable def box140 : List (Fin 29) := [2,8,11,13,18,21,28]
private noncomputable def box141 : List (Fin 29) := [2,9,11,16,18,21,26]
private noncomputable def box142 : List (Fin 29) := [5,9,10,14,17,21,26]
private noncomputable def box143 : List (Fin 29) := [3,7,10,13,18,21,28]
private noncomputable def box144 : List (Fin 29) := [1,7,10,13,17,26,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(377,box129),(6409,box87),(29,box130),(3364,box14),(9135,box128),(3277,box16),(5278,box17),(2494,box131),(1711,box132),(3277,box133),(58,box134),(319,box135),(1131,box136),(58,box137),(464,box138),(87,box15),(551,box139),(203,box140),(203,box141),(261,box142),(609,box143),(1073,box144)] [] 9744
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box145 : List (Fin 29) := [4,7,9,10,14,18,28]
private noncomputable def pos28 := box145 :: pos26
private noncomputable def neg28 := box145 :: neg19
private noncomputable def mask28 := fullMask 1 box145 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box145 ||| a) eq26
private noncomputable def box146 : List (Fin 29) := [2,5,8,15,20,24,27]
private noncomputable def box147 : List (Fin 29) := [2,5,8,13,22,23,28]
private noncomputable def box148 : List (Fin 29) := [2,5,8,12,21,24,28]
private noncomputable def box149 : List (Fin 29) := [3,6,13,15,21,23,24]
private noncomputable def box150 : List (Fin 29) := [3,6,12,15,19,21,26]
private noncomputable def box151 : List (Fin 29) := [3,6,12,16,20,21,25]
private noncomputable def box152 : List (Fin 29) := [3,5,11,13,20,24,26]
private noncomputable def box153 : List (Fin 29) := [3,5,12,15,20,23,25]
private noncomputable def box154 : List (Fin 29) := [2,6,12,15,18,23,26]
private noncomputable def box155 : List (Fin 29) := [2,7,11,15,17,24,26]
private noncomputable def box156 : List (Fin 29) := [2,5,12,15,21,24,25]
private noncomputable def box157 : List (Fin 29) := [2,6,11,13,20,22,27]
private noncomputable def box158 : List (Fin 29) := [2,6,10,13,19,23,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(116,box146),(580,box147),(58,box148),(812,box87),(2030,box17),(4031,box145),(1218,box149),(2552,box18),(1885,box14),(435,box150),(232,box151),(1885,box15),(145,box152),(87,box153),(551,box16),(87,box154),(87,box155),(1914,box156),(174,box157),(464,box158)] [] 4669
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box159 : List (Fin 29) := [1,4,5,12,20,21,27]
private noncomputable def pos30 := box159 :: pos28
private noncomputable def neg30 := box159 :: neg19
private noncomputable def mask30 := fullMask 1 box159 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box159 ||| a) eq28
private noncomputable def box160 : List (Fin 29) := [7,10,13,15,17,18,26]
private noncomputable def box161 : List (Fin 29) := [3,7,9,15,17,24,26]
private noncomputable def box162 : List (Fin 29) := [2,7,9,14,16,24,28]
private noncomputable def box163 : List (Fin 29) := [2,8,10,16,18,22,26]
private noncomputable def box164 : List (Fin 29) := [3,6,10,16,17,23,26]
private noncomputable def box165 : List (Fin 29) := [2,6,8,15,18,23,28]
private noncomputable def box166 : List (Fin 29) := [2,6,10,13,18,22,28]
private noncomputable def box167 : List (Fin 29) := [3,6,13,15,18,22,25]
private noncomputable def box168 : List (Fin 29) := [6,10,13,15,18,19,24]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(203,box159),(29,box18),(29,box160),(87,box161),(87,box162),(174,box14),(29,box163),(58,box164),(29,box165),(58,box166),(29,box167),(29,box168)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box169 : List (Fin 29) := [4,7,10,13,17,20,22]
private noncomputable def pos32 := box169 :: pos30
private noncomputable def neg32 := box169 :: neg19
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask15 [4,7,9,10,15,21,23] [4,8,11,12,15,17,23] [3,5,9,12,15,18,28] [4,6,8,12,15,19,26] [3,6,12,14,16,19,23] [4,7,9,10,14,18,28] [1,4,5,12,20,21,27] [4,7,10,13,17,20,22]
private theorem cached32 : fullMask 1 box169 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box169 ||| a) eq30).trans cached32
private noncomputable def box170 : List (Fin 29) := [3,5,8,11,19,25,28]
private noncomputable def box171 : List (Fin 29) := [3,5,8,12,18,25,28]
private noncomputable def box172 : List (Fin 29) := [4,6,11,15,16,24,26]
private noncomputable def box173 : List (Fin 29) := [2,6,10,12,18,23,28]
private noncomputable def box174 : List (Fin 29) := [2,6,9,15,16,24,28]
private noncomputable def box175 : List (Fin 29) := [3,6,9,11,19,23,28]
private noncomputable def box176 : List (Fin 29) := [3,8,11,14,16,23,26]
private noncomputable def box177 : List (Fin 29) := [3,5,12,15,18,22,26]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(145,box87),(58,box14),(174,box169),(29,box170),(29,box171),(87,box15),(29,box18),(29,box172),(87,box16),(29,box173),(29,box174),(29,box175),(29,box176),(58,box177)] [] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box178 : List (Fin 29) := [3,5,7,15,18,20,26]
private noncomputable def pos34 := box178 :: pos32
private noncomputable def neg34 := box178 :: neg19
private noncomputable def mask34 := fullMask 1 box178 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box178 ||| a) eq32
private noncomputable def box179 : List (Fin 29) := [8,9,14,16,17,18,25]
private noncomputable def box180 : List (Fin 29) := [2,6,10,14,16,23,28]
private noncomputable def box181 : List (Fin 29) := [3,6,10,16,17,20,28]
private noncomputable def box182 : List (Fin 29) := [8,9,10,11,13,26,28]
private noncomputable def box183 : List (Fin 29) := [1,8,10,13,15,27,28]
private noncomputable def box184 : List (Fin 29) := [7,10,12,15,17,19,24]
private noncomputable def box185 : List (Fin 29) := [7,10,12,13,17,21,24]
private noncomputable def box186 : List (Fin 29) := [2,7,8,12,19,23,28]
private noncomputable def box187 : List (Fin 29) := [3,7,8,12,19,22,28]
private noncomputable def box188 : List (Fin 29) := [2,8,9,12,19,22,28]
private noncomputable def box189 : List (Fin 29) := [5,6,10,13,17,23,26]
private noncomputable def box190 : List (Fin 29) := [1,5,10,12,20,24,28]
private noncomputable def box191 : List (Fin 29) := [4,6,10,12,16,23,28]
private noncomputable def box192 : List (Fin 29) := [5,6,8,12,17,23,28]
private noncomputable def box193 : List (Fin 29) := [6,8,9,15,17,22,25]
private noncomputable def box194 : List (Fin 29) := [4,9,12,16,17,21,24]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(725,box179),(14645,box87),(5539,box180),(2668,box181),(6061,box18),(20184,box178),(290,box182),(29,box183),(290,box184),(203,box185),(116,box186),(116,box187),(19778,box14),(609,box188),(609,box189),(1305,box190),(9976,box191),(261,box192),(406,box193),(2813,box194)] [] 20909
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box195 : List (Fin 29) := [1,6,11,13,19,21,25]
private noncomputable def pos36 := box195 :: pos34
private noncomputable def neg36 := box195 :: neg19
private noncomputable def mask36 := fullMask 1 box195 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box195 ||| a) eq34
private noncomputable def box196 : List (Fin 29) := [1,8,12,15,17,20,28]
private noncomputable def box197 : List (Fin 29) := [1,6,11,14,16,23,28]
private noncomputable def box198 : List (Fin 29) := [3,5,10,15,17,24,26]
private noncomputable def box199 : List (Fin 29) := [3,6,10,14,17,23,26]
private noncomputable def box200 : List (Fin 29) := [2,5,9,14,16,24,28]
private noncomputable def box201 : List (Fin 29) := [4,7,9,12,16,22,28]
private noncomputable def box202 : List (Fin 29) := [2,8,12,15,18,23,24]
private noncomputable def box203 : List (Fin 29) := [3,5,9,12,18,23,28]
private noncomputable def box204 : List (Fin 29) := [3,5,9,15,17,23,27]
private noncomputable def box205 : List (Fin 29) := [3,6,9,12,18,23,27]
private noncomputable def box206 : List (Fin 29) := [4,7,11,15,18,19,27]
private noncomputable def box207 : List (Fin 29) := [2,4,10,15,18,23,27]
private noncomputable def box208 : List (Fin 29) := [2,7,10,13,18,22,27]
private noncomputable def box209 : List (Fin 29) := [3,7,10,15,18,20,27]
private noncomputable def box210 : List (Fin 29) := [5,8,10,14,15,22,26]
private noncomputable def box211 : List (Fin 29) := [5,9,10,12,16,22,26]
private noncomputable def box212 : List (Fin 29) := [4,7,10,12,15,24,27]
private noncomputable def box213 : List (Fin 29) := [2,6,10,14,16,22,28]
private noncomputable def box214 : List (Fin 29) := [2,7,10,14,15,23,28]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(58,box196),(29,box197),(87,box16),(3364,box195),(58,box198),(406,box199),(2523,box17),(812,box18),(2030,box200),(29,box201),(580,box202),(609,box203),(232,box204),(406,box205),(58,box206),(58,box207),(87,box208),(928,box209),(290,box210),(145,box211),(783,box212),(29,box15),(377,box213),(319,box214)] [] 3451
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box215 : List (Fin 29) := [5,7,9,12,18,23,24]
private noncomputable def pos38 := box215 :: pos36
private noncomputable def neg38 := box215 :: neg19
private noncomputable def mask38 := fullMask 1 box215 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box215 ||| a) eq36
private noncomputable def box216 : List (Fin 29) := [1,5,7,12,20,24,28]
private noncomputable def box217 : List (Fin 29) := [4,9,11,14,16,21,25]
private noncomputable def box218 : List (Fin 29) := [4,6,10,14,15,21,28]
private noncomputable def box219 : List (Fin 29) := [2,6,10,14,15,24,27]
private noncomputable def box220 : List (Fin 29) := [3,6,14,16,18,21,24]
private noncomputable def box221 : List (Fin 29) := [2,8,12,16,18,21,24]
private noncomputable def box222 : List (Fin 29) := [3,7,10,14,18,21,26]
private noncomputable def box223 : List (Fin 29) := [3,5,9,12,15,24,28]
private noncomputable def box224 : List (Fin 29) := [2,5,9,13,18,23,27]
private noncomputable def box225 : List (Fin 29) := [2,5,10,15,16,23,27]
private noncomputable def box226 : List (Fin 29) := [2,6,10,13,16,22,28]
private noncomputable def box227 : List (Fin 29) := [1,4,7,12,19,25,28]
private noncomputable def box228 : List (Fin 29) := [1,3,9,14,20,23,28]
private noncomputable def box229 : List (Fin 29) := [2,5,8,11,16,25,28]
private noncomputable def box230 : List (Fin 29) := [2,4,10,15,18,21,28]
private noncomputable def box231 : List (Fin 29) := [3,7,10,13,17,21,27]
private noncomputable def box232 : List (Fin 29) := [1,4,8,13,17,25,28]
private noncomputable def box233 : List (Fin 29) := [5,7,10,15,17,21,25]
private noncomputable def box234 : List (Fin 29) := [3,5,11,15,18,23,25]
private noncomputable def box235 : List (Fin 29) := [2,5,7,13,17,24,28]
private noncomputable def box236 : List (Fin 29) := [3,7,11,15,18,21,25]
private noncomputable def box237 : List (Fin 29) := [5,7,11,14,18,20,25]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(1827,box216),(13630,box217),(79112,box14),(43065,box18),(34307,box218),(43442,box219),(11368,box220),(1450,box221),(25752,box222),(68092,box15),(78097,box17),(49764,box215),(26071,box223),(39585,box224),(12383,box225),(14732,box226),(24737,box227),(23374,box228),(19517,box87),(7221,box229),(15109,box230),(13949,box231),(6061,box232),(12267,box233),(3770,box234),(18502,box235),(24592,box236),(551,box237)] [] 171941
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box238 : List (Fin 29) := [1,5,7,12,19,23,27]
private noncomputable def box239 : List (Fin 29) := [1,5,7,10,19,24,27]
private noncomputable def box240 : List (Fin 29) := [1,4,9,12,19,21,28]
private noncomputable def box241 : List (Fin 29) := [2,5,9,15,19,22,25]
private noncomputable def box242 : List (Fin 29) := [0,5,9,11,22,25,26]
private noncomputable def box243 : List (Fin 29) := [0,5,9,13,18,22,28]
private noncomputable def box244 : List (Fin 29) := [0,5,9,15,18,21,28]
private noncomputable def box245 : List (Fin 29) := [0,5,8,9,21,24,28]
private noncomputable def box246 : List (Fin 29) := [4,6,11,14,16,18,27]
private noncomputable def box247 : List (Fin 29) := [4,8,13,15,16,17,25]
private noncomputable def box248 : List (Fin 29) := [3,10,12,13,17,18,25]
private noncomputable def box249 : List (Fin 29) := [4,8,10,14,16,18,26]
private noncomputable def box250 : List (Fin 29) := [1,3,12,15,21,23,24]
private noncomputable def box251 : List (Fin 29) := [2,3,11,15,20,23,24]
private noncomputable def box252 : List (Fin 29) := [2,3,11,14,16,24,26]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(2610,box238),(406,box239),(957,box240),(3799,box241),(957,box242),(1102,box243),(1740,box244),(1276,box245),(2059,box246),(754,box247),(667,box248),(1305,box249),(1102,box250),(580,box251),(1711,box252)] [] 5075
private theorem checked40 : leaf40.checkCount tally 6 376740 mask38 pos38 neg19 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq38 checked40
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg19 := SignCertificate.splitExcludes box215 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg19 := SignCertificate.splitExcludes box195 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg19 := SignCertificate.splitExcludes box178 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg19 := SignCertificate.splitExcludes box169 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg19 := SignCertificate.splitExcludes box159 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg19 := SignCertificate.splitExcludes box145 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg19 := SignCertificate.splitExcludes box128 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg19 := SignCertificate.splitExcludes box116 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg19 := SignCertificate.splitExcludes box101 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.splitExcludes box88 (by decide) ok22 ok21
private noncomputable def box253 : List (Fin 29) := [3,8,11,13,14,20,23]
private noncomputable def pos41 := box253 :: pos19
private noncomputable def neg41 := box253 :: neg0
private noncomputable def mask41 := fullMask 1 box253 ||| mask19
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box253 ||| a) eq19
private noncomputable def box254 : List (Fin 29) := [2,6,10,15,18,22,28]
private noncomputable def box255 : List (Fin 29) := [2,6,10,12,19,24,28]
private noncomputable def box256 : List (Fin 29) := [2,5,10,15,17,24,28]
private noncomputable def box257 : List (Fin 29) := [2,9,10,16,19,22,26]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(29,box254),(116,box255),(29,box18),(145,box17),(232,box253),(203,box16),(29,box15),(29,box256),(29,box257)] [] 203
private theorem checked42 : leaf42.checkCount tally 6 376740 mask19 pos19 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos19 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq19 checked42
private noncomputable def box258 : List (Fin 29) := [2,5,9,10,13,23,28]
private noncomputable def pos43 := box258 :: pos41
private noncomputable def neg43 := box258 :: neg0
private noncomputable def mask43 := fullMask 1 box258 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box258 ||| a) eq41
private noncomputable def box259 : List (Fin 29) := [4,5,12,14,20,21,27]
private noncomputable def box260 : List (Fin 29) := [4,7,12,18,19,21,24]
private noncomputable def box261 : List (Fin 29) := [5,7,11,16,20,21,24]
private noncomputable def box262 : List (Fin 29) := [4,7,11,16,18,21,25]
private noncomputable def box263 : List (Fin 29) := [4,7,13,14,20,23,24]
private noncomputable def box264 : List (Fin 29) := [4,7,12,15,19,22,24]
private noncomputable def box265 : List (Fin 29) := [3,7,11,15,17,21,27]
private noncomputable def box266 : List (Fin 29) := [4,8,12,14,18,21,25]
private noncomputable def box267 : List (Fin 29) := [3,8,13,15,18,21,25]
private noncomputable def box268 : List (Fin 29) := [3,7,11,14,18,21,27]
private noncomputable def box269 : List (Fin 29) := [3,6,14,15,18,21,26]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(58,box259),(493,box18),(406,box17),(1015,box258),(174,box260),(29,box261),(87,box262),(406,box14),(406,box15),(58,box263),(203,box264),(319,box16),(116,box265),(29,box266),(174,box267),(29,box268),(203,box269)] [] 1015
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box270 : List (Fin 29) := [3,5,10,13,16,19,24]
private noncomputable def pos45 := box270 :: pos43
private noncomputable def neg45 := box270 :: neg0
private noncomputable def mask45 := fullMask 1 box270 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box270 ||| a) eq43
private noncomputable def box271 : List (Fin 29) := [1,8,9,14,21,23,28]
private noncomputable def box272 : List (Fin 29) := [2,7,12,14,18,23,26]
private noncomputable def box273 : List (Fin 29) := [6,9,11,12,15,21,28]
private noncomputable def box274 : List (Fin 29) := [2,9,11,12,19,23,27]
private noncomputable def box275 : List (Fin 29) := [2,8,12,14,15,24,28]
private noncomputable def box276 : List (Fin 29) := [2,4,11,14,20,23,28]
private noncomputable def box277 : List (Fin 29) := [2,6,10,12,20,23,28]
private noncomputable def box278 : List (Fin 29) := [1,9,11,14,17,23,28]
private noncomputable def box279 : List (Fin 29) := [2,9,12,14,17,21,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(203,box270),(29,box271),(29,box14),(29,box272),(174,box17),(145,box16),(29,box273),(29,box274),(29,box275),(29,box276),(58,box277),(29,box278),(29,box279)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box280 : List (Fin 29) := [1,4,7,11,15,23,28]
private noncomputable def pos47 := box280 :: pos45
private noncomputable def neg47 := box280 :: neg0
private noncomputable def mask47 := fullMask 1 box280 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box280 ||| a) eq45
private noncomputable def box281 : List (Fin 29) := [2,5,12,14,21,24,26]
private noncomputable def box282 : List (Fin 29) := [3,9,13,14,18,21,25]
private noncomputable def box283 : List (Fin 29) := [3,6,10,13,20,23,26]
private noncomputable def box284 : List (Fin 29) := [5,6,10,16,18,22,25]
private noncomputable def box285 : List (Fin 29) := [3,6,10,14,18,22,27]
private noncomputable def box286 : List (Fin 29) := [3,6,10,13,17,24,27]
private noncomputable def box287 : List (Fin 29) := [2,9,10,13,17,24,27]
private noncomputable def box288 : List (Fin 29) := [5,8,10,14,18,21,25]
private noncomputable def box289 : List (Fin 29) := [5,10,11,14,18,21,24]
private noncomputable def box290 : List (Fin 29) := [2,8,10,15,18,21,27]
private noncomputable def box291 : List (Fin 29) := [3,6,9,13,19,23,27]
private noncomputable def box292 : List (Fin 29) := [5,9,10,14,19,22,24]
private noncomputable def box293 : List (Fin 29) := [2,6,10,17,20,24,25]
private noncomputable def box294 : List (Fin 29) := [2,6,13,14,21,24,25]
private noncomputable def box295 : List (Fin 29) := [2,6,10,14,19,23,27]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(58,box281),(870,box18),(58,box163),(1508,box17),(2842,box280),(638,box14),(899,box282),(1189,box15),(29,box283),(58,box284),(261,box285),(174,box286),(174,box287),(812,box288),(87,box289),(667,box290),(609,box291),(319,box292),(116,box293),(319,box294),(87,box295)] [] 2842
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box296 : List (Fin 29) := [2,5,7,15,18,21,23]
private noncomputable def pos49 := box296 :: pos47
private noncomputable def neg49 := box296 :: neg0
private noncomputable def mask49 := fullMask 1 box296 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box296 ||| a) eq47
private noncomputable def box297 : List (Fin 29) := [4,8,10,14,19,20,26]
private noncomputable def box298 : List (Fin 29) := [1,6,9,14,20,24,28]
private noncomputable def box299 : List (Fin 29) := [1,6,10,12,19,26,28]
private noncomputable def box300 : List (Fin 29) := [3,9,10,13,14,27,28]
private noncomputable def box301 : List (Fin 29) := [3,8,10,12,16,25,27]
private noncomputable def box302 : List (Fin 29) := [4,6,10,12,17,24,27]
private noncomputable def box303 : List (Fin 29) := [4,6,10,14,17,20,28]
private noncomputable def box304 : List (Fin 29) := [4,6,12,14,16,20,28]
private noncomputable def box305 : List (Fin 29) := [4,6,11,14,16,25,26]
private noncomputable def box306 : List (Fin 29) := [4,6,10,12,20,23,26]
private noncomputable def box307 : List (Fin 29) := [4,6,9,12,16,25,28]
private noncomputable def box308 : List (Fin 29) := [3,9,12,13,16,24,26]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(203,box18),(58,box297),(145,box17),(406,box296),(261,box14),(116,box298),(87,box299),(116,box300),(58,box301),(29,box302),(29,box303),(29,box304),(58,box305),(29,box306),(29,box307),(29,box308)] [] 406
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box309 : List (Fin 29) := [2,9,11,14,16,19,21]
private noncomputable def pos51 := box309 :: pos49
private noncomputable def neg51 := box309 :: neg0
private noncomputable def mask51 : Nat := unionDigits% 29 1 1 mask15 [4,7,9,10,15,21,23] [0,2,9,14,21,24,27] [3,8,11,13,14,20,23] [2,5,9,10,13,23,28] [3,5,10,13,16,19,24] [1,4,7,11,15,23,28] [2,5,7,15,18,21,23] [2,9,11,14,16,19,21]
private theorem cached51 : fullMask 1 box309 ||| mask49 = mask51 := by decide +kernel
private theorem eq51 : fullUnion 1 pos51 = mask51 := (congrArg (fun a => fullMask 1 box309 ||| a) eq49).trans cached51
private noncomputable def box310 : List (Fin 29) := [1,5,11,16,22,24,26]
private noncomputable def box311 : List (Fin 29) := [1,5,12,14,21,24,27]
private noncomputable def box312 : List (Fin 29) := [5,6,10,12,15,24,28]
private noncomputable def box313 : List (Fin 29) := [3,6,7,12,18,26,28]
private noncomputable def box314 : List (Fin 29) := [3,6,7,13,17,26,28]
private noncomputable def box315 : List (Fin 29) := [2,6,7,13,22,24,28]
private noncomputable def box316 : List (Fin 29) := [3,6,7,14,21,24,27]
private noncomputable def box317 : List (Fin 29) := [3,8,11,12,21,24,25]
private noncomputable def box318 : List (Fin 29) := [3,6,12,13,22,23,25]
private noncomputable def box319 : List (Fin 29) := [3,6,9,12,20,23,27]
private noncomputable def box320 : List (Fin 29) := [3,5,10,13,18,24,27]
private noncomputable def box321 : List (Fin 29) := [1,4,11,13,21,25,28]
private noncomputable def box322 : List (Fin 29) := [3,4,10,14,18,24,28]
private noncomputable def box323 : List (Fin 29) := [1,4,9,14,22,25,28]
private noncomputable def box324 : List (Fin 29) := [2,6,10,13,22,24,26]
private noncomputable def box325 : List (Fin 29) := [3,7,10,13,15,24,28]
private noncomputable def box326 : List (Fin 29) := [3,6,10,14,15,24,28]
private noncomputable def box327 : List (Fin 29) := [1,7,10,13,18,24,28]
private noncomputable def box328 : List (Fin 29) := [3,6,10,12,18,22,28]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(1508,box310),(899,box311),(36540,box17),(11049,box312),(35931,box309),(23635,box16),(232,box313),(899,box314),(3248,box315),(1682,box316),(319,box317),(5568,box14),(7801,box318),(5887,box319),(5336,box320),(4988,box18),(3596,box321),(783,box322),(1508,box323),(3248,box324),(6119,box325),(1624,box326),(6612,box327),(6757,box328)] [] 42427
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box329 : List (Fin 29) := [1,2,5,10,16,27,28]
private noncomputable def pos53 := box329 :: pos51
private noncomputable def neg53 := box329 :: neg0
private noncomputable def mask53 := fullMask 1 box329 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box329 ||| a) eq51
private noncomputable def box330 : List (Fin 29) := [2,4,13,15,21,23,26]
private noncomputable def box331 : List (Fin 29) := [5,9,12,14,17,21,24]
private noncomputable def box332 : List (Fin 29) := [6,7,11,15,18,21,24]
private noncomputable def box333 : List (Fin 29) := [4,6,12,14,20,21,25]
private noncomputable def box334 : List (Fin 29) := [4,7,11,14,19,23,24]
private noncomputable def box335 : List (Fin 29) := [4,7,12,14,17,20,26]
private noncomputable def box336 : List (Fin 29) := [3,6,11,14,15,23,28]
private noncomputable def box337 : List (Fin 29) := [3,9,13,18,19,21,23]
private noncomputable def box338 : List (Fin 29) := [3,6,9,15,18,23,26]
private noncomputable def box339 : List (Fin 29) := [3,7,9,14,20,24,25]
private noncomputable def box340 : List (Fin 29) := [3,7,13,14,17,23,25]
private noncomputable def box341 : List (Fin 29) := [3,10,13,14,17,21,25]
private noncomputable def box342 : List (Fin 29) := [3,9,12,15,18,20,25]
private noncomputable def box343 : List (Fin 29) := [3,8,13,15,19,21,24]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(116,box330),(3654,box329),(290,box18),(1450,box17),(2407,box14),(812,box331),(1392,box332),(406,box333),(1073,box334),(812,box335),(116,box336),(580,box337),(1479,box338),(232,box339),(203,box340),(203,box341),(406,box342),(348,box343)] [] 3857
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box344 : List (Fin 29) := [5,6,7,9,15,23,25]
private noncomputable def pos55 := box344 :: pos53
private noncomputable def neg55 := box344 :: neg0
private noncomputable def mask55 := fullMask 1 box344 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box344 ||| a) eq53
private noncomputable def box345 : List (Fin 29) := [2,4,11,16,19,21,28]
private noncomputable def box346 : List (Fin 29) := [3,7,9,15,16,21,28]
private noncomputable def box347 : List (Fin 29) := [3,9,13,15,18,21,24]
private noncomputable def box348 : List (Fin 29) := [1,6,10,13,18,24,28]
private noncomputable def box349 : List (Fin 29) := [2,5,12,14,18,21,28]
private noncomputable def box350 : List (Fin 29) := [3,10,13,14,19,21,24]
private noncomputable def box351 : List (Fin 29) := [2,7,12,14,19,21,26]
private noncomputable def box352 : List (Fin 29) := [3,8,10,14,18,21,26]
private noncomputable def box353 : List (Fin 29) := [4,9,10,14,16,21,26]
private noncomputable def box354 : List (Fin 29) := [4,8,10,14,15,20,28]
private noncomputable def box355 : List (Fin 29) := [4,7,12,13,15,20,28]
private noncomputable def box356 : List (Fin 29) := [2,7,10,15,18,20,28]
private noncomputable def box357 : List (Fin 29) := [2,4,10,14,20,24,27]
private noncomputable def box358 : List (Fin 29) := [3,8,10,12,18,21,27]
private noncomputable def box359 : List (Fin 29) := [3,7,10,12,19,21,27]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(145,box345),(435,box17),(87,box15),(667,box18),(580,box14),(58,box346),(87,box347),(667,box344),(261,box348),(348,box349),(58,box350),(116,box351),(87,box352),(58,box353),(58,box354),(29,box355),(116,box356),(290,box357),(29,box358),(29,box359)] [] 1015
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box360 : List (Fin 29) := [1,4,7,12,17,24,27]
private noncomputable def pos57 := box360 :: pos55
private noncomputable def neg57 := box360 :: neg0
private noncomputable def mask57 := fullMask 1 box360 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box360 ||| a) eq55
private noncomputable def box361 : List (Fin 29) := [3,7,10,15,20,21,25]
private noncomputable def box362 : List (Fin 29) := [6,9,10,14,16,21,25]
private noncomputable def box363 : List (Fin 29) := [3,7,9,14,16,21,28]
private noncomputable def box364 : List (Fin 29) := [2,9,10,14,16,21,28]
private noncomputable def box365 : List (Fin 29) := [3,5,13,15,18,21,26]
private noncomputable def box366 : List (Fin 29) := [2,5,10,15,20,23,26]
private noncomputable def box367 : List (Fin 29) := [3,6,9,15,19,22,26]
private noncomputable def box368 : List (Fin 29) := [3,6,10,15,18,19,28]
private noncomputable def box369 : List (Fin 29) := [2,5,9,15,19,22,28]
private noncomputable def box370 : List (Fin 29) := [2,6,9,14,18,22,28]
private noncomputable def box371 : List (Fin 29) := [3,6,13,14,20,21,25]
private noncomputable def box372 : List (Fin 29) := [5,6,9,11,19,21,28]
private noncomputable def box373 : List (Fin 29) := [5,8,11,16,18,21,23]
private noncomputable def box374 : List (Fin 29) := [5,9,11,15,18,21,23]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(1247,box14),(87,box17),(319,box15),(2030,box360),(435,box18),(116,box361),(377,box362),(522,box363),(58,box364),(319,box365),(1218,box366),(87,box367),(261,box368),(58,box369),(638,box370),(290,box371),(58,box372),(58,box373),(232,box374)] [] 2030
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box375 : List (Fin 29) := [3,5,10,12,16,20,26]
private noncomputable def pos59 := box375 :: pos57
private noncomputable def neg59 := box375 :: neg0
private noncomputable def mask59 := fullMask 1 box375 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box375 ||| a) eq57
private noncomputable def box376 : List (Fin 29) := [2,4,9,15,18,24,28]
private noncomputable def box377 : List (Fin 29) := [2,6,9,14,18,23,27]
private noncomputable def box378 : List (Fin 29) := [2,7,9,11,19,23,28]
private noncomputable def box379 : List (Fin 29) := [2,6,10,14,17,21,28]
private noncomputable def box380 : List (Fin 29) := [2,6,9,13,17,23,28]
private noncomputable def box381 : List (Fin 29) := [4,7,9,15,20,23,24]
private noncomputable def box382 : List (Fin 29) := [1,7,12,17,21,23,24]
private noncomputable def box383 : List (Fin 29) := [1,7,13,16,21,23,24]
private noncomputable def box384 : List (Fin 29) := [3,7,10,14,15,21,28]
private noncomputable def box385 : List (Fin 29) := [1,7,9,14,21,23,27]
private noncomputable def box386 : List (Fin 29) := [4,6,12,15,19,21,24]
private noncomputable def box387 : List (Fin 29) := [1,6,12,14,18,21,28]
private noncomputable def box388 : List (Fin 29) := [4,7,9,13,14,24,28]
private noncomputable def box389 : List (Fin 29) := [1,4,11,14,19,24,28]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(87,box376),(261,box375),(87,box18),(145,box17),(145,box16),(261,box14),(145,box377),(29,box378),(87,box379),(58,box380),(29,box381),(29,box382),(58,box383),(58,box384),(29,box385),(87,box386),(29,box387),(29,box388),(29,box389)] [] 406
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box390 : List (Fin 29) := [4,7,9,12,18,21,24]
private noncomputable def pos61 := box390 :: pos59
private noncomputable def neg61 := box390 :: neg0
private noncomputable def mask61 := fullMask 1 box390 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box390 ||| a) eq59
private noncomputable def box391 : List (Fin 29) := [2,5,10,13,16,25,28]
private noncomputable def box392 : List (Fin 29) := [2,6,10,14,20,23,25]
private noncomputable def box393 : List (Fin 29) := [2,6,10,13,19,23,26]
private noncomputable def box394 : List (Fin 29) := [1,6,10,14,19,21,28]
private noncomputable def box395 : List (Fin 29) := [2,8,9,13,15,24,28]
private noncomputable def box396 : List (Fin 29) := [2,6,12,15,20,22,24]
private noncomputable def box397 : List (Fin 29) := [3,5,10,14,20,22,26]
private noncomputable def box398 : List (Fin 29) := [5,9,12,14,15,19,26]
private noncomputable def box399 : List (Fin 29) := [3,5,12,14,16,21,28]
private noncomputable def box400 : List (Fin 29) := [3,6,11,14,16,20,28]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(58,box14),(116,box390),(87,box17),(87,box16),(29,box391),(116,box18),(29,box392),(58,box393),(58,box394),(58,box395),(29,box396),(29,box397),(29,box398),(29,box399),(29,box400)] [] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box401 : List (Fin 29) := [1,8,10,14,18,19,28]
private noncomputable def box402 : List (Fin 29) := [1,8,10,13,19,22,26]
private noncomputable def box403 : List (Fin 29) := [2,5,6,10,21,25,28]
private noncomputable def box404 : List (Fin 29) := [2,6,7,11,19,24,28]
private noncomputable def box405 : List (Fin 29) := [4,7,11,14,15,23,25]
private noncomputable def box406 : List (Fin 29) := [5,7,12,15,18,19,23]
private noncomputable def box407 : List (Fin 29) := [0,5,11,16,21,24,26]
private noncomputable def box408 : List (Fin 29) := [3,9,12,14,16,22,24]
private noncomputable def box409 : List (Fin 29) := [3,5,9,14,15,25,27]
private noncomputable def box410 : List (Fin 29) := [3,5,10,14,19,20,27]
private noncomputable def box411 : List (Fin 29) := [5,8,10,13,14,19,27]
private noncomputable def box412 : List (Fin 29) := [2,3,9,14,20,24,27]
private noncomputable def box413 : List (Fin 29) := [2,6,12,16,18,21,24]
private noncomputable def box414 : List (Fin 29) := [1,7,10,15,21,23,24]
private noncomputable def box415 : List (Fin 29) := [1,7,12,16,18,20,25]
private noncomputable def box416 : List (Fin 29) := [1,6,12,14,18,23,25]
private noncomputable def box417 : List (Fin 29) := [1,7,12,14,20,21,25]
private noncomputable def box418 : List (Fin 29) := [2,6,9,12,15,24,28]
private noncomputable def box419 : List (Fin 29) := [3,4,9,13,15,25,28]
private noncomputable def box420 : List (Fin 29) := [2,6,11,13,15,21,28]
private noncomputable def box421 : List (Fin 29) := [3,7,11,13,16,18,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(145,box401),(725,box402),(812,box403),(464,box404),(203,box405),(522,box406),(1218,box18),(116,box407),(2204,box17),(116,box408),(406,box409),(29,box410),(1160,box411),(232,box412),(957,box413),(696,box414),(232,box415),(406,box416),(348,box417),(464,box418),(638,box419),(116,box420),(406,box421)] [] 3045
private theorem checked63 : leaf63.checkCount tally 6 376740 mask61 pos61 neg0 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq61 checked63
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box390 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box375 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box360 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box344 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box329 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box309 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box296 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box280 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box270 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box258 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos19 neg0 := SignCertificate.splitExcludes box253 (by decide) ok43 ok42
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg0 := SignCertificate.splitExcludes box87 (by decide) ok41 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg0 := SignCertificate.splitExcludes box73 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box66 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box59 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box52 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box45 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box40 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box31 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box25 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box19 (by decide) ok3 ok2
private noncomputable def box422 : List (Fin 29) := [3,5,7,10,14,17,28]
private noncomputable def pos64 := box422 :: pos0
private noncomputable def neg64 := box422 :: seedNeg
private noncomputable def mask64 := fullMask 1 box422 ||| mask0
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box422 ||| a) eq0
private noncomputable def box423 : List (Fin 29) := [2,10,12,15,22,23,25]
private noncomputable def box424 : List (Fin 29) := [4,11,14,16,18,21,24]
private noncomputable def box425 : List (Fin 29) := [2,12,13,15,16,24,27]
private noncomputable def box426 : List (Fin 29) := [2,6,11,16,18,24,27]
private noncomputable def box427 : List (Fin 29) := [2,6,9,15,21,24,27]
private noncomputable def box428 : List (Fin 29) := [2,4,12,16,23,24,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(203,box422),(145,box17),(29,box423),(87,box15),(174,box14),(29,box424),(29,box425),(29,box426),(87,box427),(29,box428)] [] 203
private theorem checked65 : leaf65.checkCount tally 6 376740 mask0 pos0 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos0 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq0 checked65
private noncomputable def box429 : List (Fin 29) := [2,6,11,14,15,19,23]
private noncomputable def pos66 := box429 :: pos64
private noncomputable def neg66 := box429 :: seedNeg
private noncomputable def mask66 := fullMask 1 box429 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box429 ||| a) eq64
private noncomputable def box430 : List (Fin 29) := [1,7,10,13,21,25,28]
private noncomputable def box431 : List (Fin 29) := [1,8,10,12,21,26,28]
private noncomputable def box432 : List (Fin 29) := [4,7,9,12,17,24,28]
private noncomputable def box433 : List (Fin 29) := [3,5,10,13,18,24,28]
private noncomputable def box434 : List (Fin 29) := [3,5,10,12,20,24,28]
private noncomputable def box435 : List (Fin 29) := [3,9,10,12,18,24,27]
private noncomputable def box436 : List (Fin 29) := [5,9,10,13,17,21,27]
private noncomputable def box437 : List (Fin 29) := [3,8,10,13,19,21,28]
private noncomputable def box438 : List (Fin 29) := [3,7,9,13,16,26,28]
private noncomputable def box439 : List (Fin 29) := [4,8,9,12,16,24,28]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(928,box17),(1131,box429),(116,box430),(116,box431),(29,box432),(580,box16),(232,box433),(174,box434),(203,box435),(319,box14),(58,box436),(116,box437),(174,box438),(58,box439)] [(29,box7)] 1015
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box440 : List (Fin 29) := [1,3,5,9,16,24,28]
private noncomputable def pos68 := box440 :: pos66
private noncomputable def neg68 := box440 :: seedNeg
private noncomputable def mask68 := fullMask 1 box440 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box440 ||| a) eq66
private noncomputable def box441 : List (Fin 29) := [4,7,12,13,18,21,27]
private noncomputable def box442 : List (Fin 29) := [6,7,12,14,17,21,26]
private noncomputable def box443 : List (Fin 29) := [7,12,14,15,18,21,23]
private noncomputable def box444 : List (Fin 29) := [2,6,10,15,20,23,27]
private noncomputable def box445 : List (Fin 29) := [4,7,13,15,17,21,26]
private noncomputable def box446 : List (Fin 29) := [4,7,10,12,18,23,27]
private noncomputable def box447 : List (Fin 29) := [2,8,11,14,18,23,27]
private noncomputable def box448 : List (Fin 29) := [4,9,13,14,18,21,25]
private noncomputable def box449 : List (Fin 29) := [5,7,12,15,18,21,25]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(203,box440),(58,box17),(145,box14),(29,box441),(29,box442),(58,box15),(29,box443),(87,box444),(58,box445),(29,box446),(58,box447),(29,box448),(29,box449)] [] 203
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box450 : List (Fin 29) := [0,4,8,14,18,23,28]
private noncomputable def pos70 := box450 :: pos68
private noncomputable def neg70 := box450 :: seedNeg
private noncomputable def mask70 := fullMask 1 box450 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box450 ||| a) eq68
private noncomputable def box451 : List (Fin 29) := [3,6,9,11,15,18,25]
private noncomputable def pos71 := box451 :: pos68
private noncomputable def neg71 := box451 :: neg70
private noncomputable def mask71 := fullMask 1 box451 ||| mask68
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box451 ||| a) eq68
private noncomputable def box452 : List (Fin 29) := [2,7,12,16,17,23,27]
private noncomputable def box453 : List (Fin 29) := [2,5,12,13,19,24,28]
private noncomputable def box454 : List (Fin 29) := [2,7,10,13,20,24,27]
private noncomputable def box455 : List (Fin 29) := [2,5,11,15,22,23,27]
private noncomputable def box456 : List (Fin 29) := [2,13,14,16,21,23,24]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(58,box452),(174,box450),(29,box14),(232,box451),(145,box17),(29,box453),(58,box454),(58,box15),(29,box455),(29,box456)] [] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask68 pos68 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos68 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq68 checked72
private noncomputable def box457 : List (Fin 29) := [2,5,10,12,13,21,26]
private noncomputable def pos73 := box457 :: pos71
private noncomputable def neg73 := box457 :: neg70
private noncomputable def mask73 := fullMask 1 box457 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box457 ||| a) eq71
private noncomputable def box458 : List (Fin 29) := [3,7,16,17,20,22,24]
private noncomputable def box459 : List (Fin 29) := [3,7,9,15,17,24,27]
private noncomputable def box460 : List (Fin 29) := [3,6,7,15,20,24,28]
private noncomputable def box461 : List (Fin 29) := [3,6,11,17,20,23,25]
private noncomputable def box462 : List (Fin 29) := [5,7,11,16,19,22,24]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(174,box450),(29,box17),(203,box457),(116,box14),(29,box16),(29,box458),(58,box15),(87,box459),(29,box460),(58,box461),(29,box462)] [] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box463 : List (Fin 29) := [2,4,9,14,17,21,24]
private noncomputable def pos75 := box463 :: pos73
private noncomputable def neg75 := box463 :: neg70
private noncomputable def mask75 := fullMask 1 box463 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box463 ||| a) eq73
private noncomputable def box464 : List (Fin 29) := [2,7,10,16,19,22,27]
private noncomputable def box465 : List (Fin 29) := [2,7,11,14,22,23,26]
private noncomputable def box466 : List (Fin 29) := [3,7,11,14,19,21,27]
private noncomputable def box467 : List (Fin 29) := [3,6,9,12,23,24,27]
private noncomputable def box468 : List (Fin 29) := [5,7,11,12,16,22,28]
private noncomputable def box469 : List (Fin 29) := [3,5,8,11,22,26,28]
private noncomputable def box470 : List (Fin 29) := [5,7,10,11,18,24,27]
private noncomputable def box471 : List (Fin 29) := [3,10,11,14,15,23,28]
private noncomputable def box472 : List (Fin 29) := [3,7,11,12,17,23,28]
private noncomputable def box473 : List (Fin 29) := [3,7,10,12,19,22,28]
private noncomputable def box474 : List (Fin 29) := [3,6,11,12,21,22,28]
private noncomputable def box475 : List (Fin 29) := [3,8,10,13,16,23,28]
private noncomputable def box476 : List (Fin 29) := [3,6,10,13,20,23,27]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(58,box464),(29,box465),(29,box466),(435,box467),(986,box450),(3770,box463),(2262,box15),(87,box468),(145,box469),(2204,box14),(464,box470),(2262,box16),(116,box471),(232,box472),(290,box473),(406,box57),(551,box474),(1044,box475),(609,box476)] [] 3857
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box477 : List (Fin 29) := [0,6,13,15,19,20,25]
private noncomputable def pos77 := box477 :: pos75
private noncomputable def neg77 := box477 :: neg70
private noncomputable def mask77 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,16,17,23,27] [3,5,7,10,14,17,28] [2,6,11,14,15,19,23] [1,3,5,9,16,24,28] [3,6,9,11,15,18,25] [2,5,10,12,13,21,26] [2,4,9,14,17,21,24] [0,6,13,15,19,20,25]
private theorem cached77 : fullMask 1 box477 ||| mask75 = mask77 := by decide +kernel
private theorem eq77 : fullUnion 1 pos77 = mask77 := (congrArg (fun a => fullMask 1 box477 ||| a) eq75).trans cached77
private noncomputable def box478 : List (Fin 29) := [3,5,7,9,15,23,27]
private noncomputable def pos78 := box478 :: pos75
private noncomputable def neg78 := box478 :: neg77
private noncomputable def mask78 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,16,17,23,27] [3,5,7,10,14,17,28] [2,6,11,14,15,19,23] [1,3,5,9,16,24,28] [3,6,9,11,15,18,25] [2,5,10,12,13,21,26] [2,4,9,14,17,21,24] [3,5,7,9,15,23,27]
private theorem cached78 : fullMask 1 box478 ||| mask75 = mask78 := by decide +kernel
private theorem eq78 : fullUnion 1 pos78 = mask78 := (congrArg (fun a => fullMask 1 box478 ||| a) eq75).trans cached78
private noncomputable def box479 : List (Fin 29) := [2,10,12,14,17,21,28]
private noncomputable def box480 : List (Fin 29) := [2,10,12,16,18,24,25]
private noncomputable def box481 : List (Fin 29) := [5,10,11,15,18,21,24]
private noncomputable def box482 : List (Fin 29) := [2,6,13,17,18,24,26]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(116,box450),(87,box17),(58,box477),(87,box15),(203,box478),(116,box14),(87,box479),(29,box480),(29,box481),(29,box482)] [] 203
private theorem checked79 : leaf79.checkCount tally 6 376740 mask75 pos75 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos75 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq75 checked79
private noncomputable def box483 : List (Fin 29) := [3,7,10,12,16,21,24]
private noncomputable def pos80 := box483 :: pos78
private noncomputable def neg80 := box483 :: neg77
private noncomputable def mask80 := fullMask 1 box483 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box483 ||| a) eq78
private noncomputable def box484 : List (Fin 29) := [5,6,11,14,16,23,27]
private noncomputable def box485 : List (Fin 29) := [2,6,10,13,17,25,28]
private noncomputable def box486 : List (Fin 29) := [2,5,11,15,21,23,27]
private noncomputable def box487 : List (Fin 29) := [2,6,10,14,19,24,27]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(116,box17),(58,box14),(145,box450),(87,box16),(203,box483),(87,box477),(29,box484),(58,box485),(29,box486),(29,box487)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box488 : List (Fin 29) := [3,6,12,13,16,17,24]
private noncomputable def pos82 := box488 :: pos80
private noncomputable def neg82 := box488 :: neg77
private noncomputable def mask82 := fullMask 1 box488 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box488 ||| a) eq80
private noncomputable def box489 : List (Fin 29) := [6,9,10,11,21,22,26]
private noncomputable def box490 : List (Fin 29) := [8,9,10,11,19,21,27]
private noncomputable def box491 : List (Fin 29) := [2,5,9,11,21,25,28]
private noncomputable def box492 : List (Fin 29) := [4,7,9,11,19,24,27]
private noncomputable def box493 : List (Fin 29) := [3,7,10,11,21,24,27]
private noncomputable def box494 : List (Fin 29) := [2,7,10,16,21,22,26]
private noncomputable def box495 : List (Fin 29) := [2,7,11,15,20,21,27]
private noncomputable def box496 : List (Fin 29) := [3,5,9,14,21,23,27]
private noncomputable def box497 : List (Fin 29) := [2,7,10,15,20,23,26]
private noncomputable def box498 : List (Fin 29) := [2,8,10,15,20,21,27]
private noncomputable def box499 : List (Fin 29) := [2,9,10,12,21,23,27]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(1131,box488),(116,box489),(29,box490),(841,box450),(580,box17),(377,box491),(29,box492),(580,box16),(58,box493),(116,box494),(174,box495),(435,box14),(29,box496),(232,box497),(232,box498),(87,box499)] [] 1218
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box500 : List (Fin 29) := [5,7,9,12,14,17,23]
private noncomputable def pos84 := box500 :: pos82
private noncomputable def neg84 := box500 :: neg77
private noncomputable def mask84 := fullMask 1 box500 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box500 ||| a) eq82
private noncomputable def box501 : List (Fin 29) := [2,6,10,17,18,21,28]
private noncomputable def box502 : List (Fin 29) := [2,3,10,17,21,26,27]
private noncomputable def box503 : List (Fin 29) := [2,3,10,16,21,24,28]
private noncomputable def box504 : List (Fin 29) := [1,6,11,15,21,23,27]
private noncomputable def box505 : List (Fin 29) := [1,6,9,14,21,26,27]
private noncomputable def box506 : List (Fin 29) := [2,6,11,16,20,21,27]
private noncomputable def box507 : List (Fin 29) := [3,6,9,11,20,26,27]
private noncomputable def box508 : List (Fin 29) := [2,4,11,13,21,26,27]
private noncomputable def box509 : List (Fin 29) := [3,4,10,16,18,26,27]
private noncomputable def box510 : List (Fin 29) := [3,6,10,11,22,24,27]
private noncomputable def box511 : List (Fin 29) := [2,3,12,15,22,25,27]
private noncomputable def box512 : List (Fin 29) := [2,6,10,16,17,25,27]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(667,box17),(1653,box500),(87,box501),(29,box502),(1189,box503),(957,box14),(203,box504),(29,box505),(203,box506),(87,box507),(290,box508),(754,box450),(232,box15),(841,box477),(319,box509),(261,box510),(145,box511),(87,box512),(377,box16)] [] 2030
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box513 : List (Fin 29) := [2,5,7,12,18,21,25]
private noncomputable def pos86 := box513 :: pos84
private noncomputable def neg86 := box513 :: neg77
private noncomputable def mask86 := fullMask 1 box513 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box513 ||| a) eq84
private noncomputable def box514 : List (Fin 29) := [3,6,9,12,17,24,28]
private noncomputable def box515 : List (Fin 29) := [3,9,10,14,16,23,27]
private noncomputable def box516 : List (Fin 29) := [3,10,11,15,16,21,27]
private noncomputable def box517 : List (Fin 29) := [1,8,11,13,17,24,28]
private noncomputable def box518 : List (Fin 29) := [6,10,11,14,17,22,24]
private noncomputable def box519 : List (Fin 29) := [4,6,9,15,16,24,27]
private noncomputable def box520 : List (Fin 29) := [1,3,11,15,23,24,28]
private noncomputable def box521 : List (Fin 29) := [1,6,10,16,20,23,27]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(87,box477),(29,box14),(87,box450),(87,box17),(29,box514),(203,box513),(87,box515),(58,box516),(58,box517),(29,box518),(29,box519),(29,box520),(29,box521)] [] 203
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box522 : List (Fin 29) := [2,5,7,12,16,24,27]
private noncomputable def pos88 := box522 :: pos86
private noncomputable def neg88 := box522 :: neg77
private noncomputable def mask88 := fullMask 1 box522 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box522 ||| a) eq86
private noncomputable def box523 : List (Fin 29) := [3,10,11,14,15,21,28]
private noncomputable def box524 : List (Fin 29) := [6,10,11,16,19,20,23]
private noncomputable def box525 : List (Fin 29) := [3,6,10,16,20,23,25]
private noncomputable def box526 : List (Fin 29) := [3,6,10,13,21,23,26]
private noncomputable def box527 : List (Fin 29) := [3,6,11,14,18,20,28]
private noncomputable def box528 : List (Fin 29) := [3,6,9,13,17,23,28]
private noncomputable def box529 : List (Fin 29) := [3,9,10,15,18,21,26]
private noncomputable def box530 : List (Fin 29) := [3,9,11,15,17,21,26]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(203,box17),(87,box523),(174,box477),(406,box522),(232,box450),(203,box14),(58,box524),(29,box525),(29,box526),(29,box527),(58,box528),(145,box529),(29,box530)] [] 406
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box531 : List (Fin 29) := [2,3,7,10,20,24,27]
private noncomputable def pos90 := box531 :: pos88
private noncomputable def neg90 := box531 :: neg77
private noncomputable def mask90 := fullMask 1 box531 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box531 ||| a) eq88
private noncomputable def box532 : List (Fin 29) := [4,11,12,16,17,21,23]
private noncomputable def box533 : List (Fin 29) := [5,9,12,15,16,21,24]
private noncomputable def box534 : List (Fin 29) := [1,6,12,15,17,22,28]
private noncomputable def box535 : List (Fin 29) := [3,5,12,16,18,22,26]
private noncomputable def box536 : List (Fin 29) := [5,7,11,13,17,21,26]
private noncomputable def box537 : List (Fin 29) := [5,10,11,15,17,18,26]
private noncomputable def box538 : List (Fin 29) := [5,9,11,14,16,19,26]
private noncomputable def box539 : List (Fin 29) := [5,9,12,14,16,18,27]
private noncomputable def box540 : List (Fin 29) := [5,6,11,13,17,23,26]
private noncomputable def box541 : List (Fin 29) := [2,9,12,16,17,22,25]
private noncomputable def box542 : List (Fin 29) := [6,9,12,13,16,18,27]
private noncomputable def box543 : List (Fin 29) := [5,6,11,16,17,22,25]
private noncomputable def box544 : List (Fin 29) := [3,9,12,14,16,22,26]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(116,box17),(551,box531),(464,box450),(203,box477),(203,box14),(29,box532),(174,box533),(145,box534),(29,box535),(58,box536),(58,box537),(116,box538),(29,box539),(116,box540),(87,box15),(58,box541),(29,box542),(29,box543),(29,box544)] [] 609
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box545 : List (Fin 29) := [2,6,9,12,14,21,28]
private noncomputable def pos92 := box545 :: pos90
private noncomputable def neg92 := box545 :: neg77
private noncomputable def mask92 := fullMask 1 box545 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box545 ||| a) eq90
private noncomputable def box546 : List (Fin 29) := [3,5,11,14,18,24,26]
private noncomputable def box547 : List (Fin 29) := [3,7,11,15,19,22,24]
private noncomputable def box548 : List (Fin 29) := [3,6,11,16,19,23,24]
private noncomputable def box549 : List (Fin 29) := [3,5,12,16,18,21,26]
private noncomputable def box550 : List (Fin 29) := [3,9,12,13,17,19,27]
private noncomputable def box551 : List (Fin 29) := [5,9,11,15,16,21,24]
private noncomputable def box552 : List (Fin 29) := [1,5,10,16,21,24,26]
private noncomputable def box553 : List (Fin 29) := [5,7,12,15,16,23,24]
private noncomputable def box554 : List (Fin 29) := [3,10,13,16,17,20,24]
private noncomputable def box555 : List (Fin 29) := [3,7,10,13,16,24,27]
private noncomputable def box556 : List (Fin 29) := [2,5,11,16,19,22,26]
private noncomputable def box557 : List (Fin 29) := [2,5,10,15,18,24,27]
private noncomputable def box558 : List (Fin 29) := [3,4,10,16,18,23,27]
private noncomputable def box559 : List (Fin 29) := [5,10,11,13,18,22,23]
private noncomputable def box560 : List (Fin 29) := [3,5,9,13,19,24,27]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(29,box15),(261,box450),(1276,box17),(899,box14),(29,box477),(1566,box545),(29,box546),(1073,box16),(377,box547),(203,box548),(58,box549),(58,box550),(116,box551),(87,box552),(116,box553),(493,box554),(261,box555),(174,box556),(87,box557),(290,box558),(29,box559),(58,box560)] [] 1827
private theorem checked93 : leaf93.checkCount tally 6 376740 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box561 : List (Fin 29) := [1,5,8,10,17,25,28]
private noncomputable def pos94 := box561 :: pos92
private noncomputable def neg94 := box561 :: neg77
private noncomputable def mask94 : Nat := unionDigits% 29 1 1 mask78 [3,7,10,12,16,21,24] [3,6,12,13,16,17,24] [5,7,9,12,14,17,23] [2,5,7,12,18,21,25] [2,5,7,12,16,24,27] [2,3,7,10,20,24,27] [2,6,9,12,14,21,28] [1,5,8,10,17,25,28]
private theorem cached94 : fullMask 1 box561 ||| mask92 = mask94 := by decide +kernel
private theorem eq94 : fullUnion 1 pos94 = mask94 := (congrArg (fun a => fullMask 1 box561 ||| a) eq92).trans cached94
private noncomputable def box562 : List (Fin 29) := [3,6,12,14,19,22,24]
private noncomputable def box563 : List (Fin 29) := [2,6,11,13,18,23,26]
private noncomputable def box564 : List (Fin 29) := [3,7,12,13,16,21,27]
private noncomputable def box565 : List (Fin 29) := [1,3,11,16,21,23,27]
private noncomputable def box566 : List (Fin 29) := [2,9,11,15,18,21,24]
private noncomputable def box567 : List (Fin 29) := [2,5,9,14,19,23,27]
private noncomputable def box568 : List (Fin 29) := [4,7,10,12,16,23,26]
private noncomputable def box569 : List (Fin 29) := [2,7,9,16,20,23,24]
private noncomputable def box570 : List (Fin 29) := [2,6,11,15,21,22,24]
private noncomputable def box571 : List (Fin 29) := [1,5,10,15,20,22,27]
private noncomputable def box572 : List (Fin 29) := [1,6,11,15,19,22,26]
private noncomputable def box573 : List (Fin 29) := [1,5,11,15,19,22,27]
private noncomputable def box574 : List (Fin 29) := [4,6,11,12,16,22,27]
private noncomputable def box575 : List (Fin 29) := [4,7,10,13,16,20,27]
private noncomputable def box576 : List (Fin 29) := [2,7,10,13,19,22,26]
private noncomputable def box577 : List (Fin 29) := [2,7,12,14,18,20,26]
private noncomputable def box578 : List (Fin 29) := [4,7,10,14,16,20,26]
private noncomputable def box579 : List (Fin 29) := [3,7,11,13,16,23,26]
private noncomputable def box580 : List (Fin 29) := [2,4,9,15,20,24,26]
private noncomputable def box581 : List (Fin 29) := [3,6,9,12,19,24,26]
private noncomputable def box582 : List (Fin 29) := [1,6,9,13,20,24,27]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(4350,box562),(1102,box16),(2668,box477),(7801,box561),(1276,box563),(3770,box17),(3770,box450),(4060,box564),(1740,box565),(4408,box566),(1943,box567),(1131,box568),(435,box569),(1363,box570),(87,box571),(667,box572),(638,box573),(203,box574),(1566,box575),(493,box576),(667,box15),(1015,box577),(493,box578),(1276,box579),(638,box580),(145,box581),(232,box582)] [] 11571
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box583 : List (Fin 29) := [1,7,9,15,19,21,26]
private noncomputable def box584 : List (Fin 29) := [1,7,9,13,21,22,26]
private noncomputable def box585 : List (Fin 29) := [1,7,9,13,16,26,27]
private noncomputable def box586 : List (Fin 29) := [2,7,10,14,17,22,25]
private noncomputable def box587 : List (Fin 29) := [3,4,13,14,19,23,24]
private noncomputable def box588 : List (Fin 29) := [3,6,8,16,18,23,24]
private noncomputable def box589 : List (Fin 29) := [5,8,10,13,17,19,23]
private noncomputable def box590 : List (Fin 29) := [3,6,10,13,18,19,27]
private noncomputable def box591 : List (Fin 29) := [3,8,10,12,17,19,27]
private noncomputable def box592 : List (Fin 29) := [0,2,11,16,21,24,28]
private noncomputable def box593 : List (Fin 29) := [5,6,10,12,15,20,27]
private noncomputable def box594 : List (Fin 29) := [1,5,6,16,22,24,26]
private noncomputable def box595 : List (Fin 29) := [1,5,12,16,17,22,26]
private noncomputable def box596 : List (Fin 29) := [5,6,9,12,17,22,25]
private noncomputable def box597 : List (Fin 29) := [1,5,12,13,20,24,25]
private noncomputable def box598 : List (Fin 29) := [2,3,11,15,20,24,25]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(5510,box583),(3828,box584),(1653,box585),(3741,box586),(2842,box587),(87,box588),(464,box589),(2755,box590),(609,box591),(2842,box592),(9338,box450),(6467,box593),(145,box594),(1740,box595),(2726,box596),(638,box597),(5075,box598)] [] 12180
private theorem checked96 : leaf96.checkCount tally 6 376740 mask94 pos94 neg77 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq94 checked96
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg77 := SignCertificate.splitExcludes box561 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg77 := SignCertificate.splitExcludes box545 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg77 := SignCertificate.splitExcludes box531 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg77 := SignCertificate.splitExcludes box522 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg77 := SignCertificate.splitExcludes box513 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg77 := SignCertificate.splitExcludes box500 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg77 := SignCertificate.splitExcludes box488 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg77 := SignCertificate.splitExcludes box483 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.splitExcludes box478 (by decide) ok80 ok79
private noncomputable def box599 : List (Fin 29) := [2,3,10,12,16,22,26]
private noncomputable def pos97 := box599 :: pos77
private noncomputable def neg97 := box599 :: neg70
private noncomputable def mask97 := fullMask 1 box599 ||| mask77
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box599 ||| a) eq77
private noncomputable def box600 : List (Fin 29) := [5,7,11,17,20,21,24]
private noncomputable def box601 : List (Fin 29) := [5,6,9,14,17,23,27]
private noncomputable def box602 : List (Fin 29) := [6,8,13,15,17,21,24]
private noncomputable def box603 : List (Fin 29) := [5,6,10,13,17,21,28]
private noncomputable def box604 : List (Fin 29) := [6,8,11,15,18,21,24]
private noncomputable def box605 : List (Fin 29) := [5,9,11,14,19,20,25]
private noncomputable def box606 : List (Fin 29) := [4,8,9,13,19,21,27]
private noncomputable def box607 : List (Fin 29) := [5,7,9,13,17,21,28]
private noncomputable def box608 : List (Fin 29) := [6,8,11,14,17,21,25]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(1711,box450),(638,box600),(2146,box599),(638,box14),(174,box17),(116,box601),(1189,box16),(348,box602),(116,box603),(522,box15),(493,box604),(58,box605),(87,box606),(203,box607),(145,box608)] [(174,box18)] 2030
private theorem checked98 : leaf98.checkCount tally 6 376740 mask77 pos77 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos77 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq77 checked98
private noncomputable def box609 : List (Fin 29) := [3,9,11,12,16,17,23]
private noncomputable def pos99 := box609 :: pos97
private noncomputable def neg99 := box609 :: neg70
private noncomputable def mask99 := fullMask 1 box609 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box609 ||| a) eq97
private noncomputable def box610 : List (Fin 29) := [2,6,10,14,20,22,28]
private noncomputable def box611 : List (Fin 29) := [2,7,10,12,21,24,27]
private noncomputable def box612 : List (Fin 29) := [2,5,10,13,21,25,27]
private noncomputable def box613 : List (Fin 29) := [2,6,13,14,20,24,26]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(29,box14),(464,box609),(377,box16),(174,box450),(232,box17),(87,box75),(145,box610),(29,box611),(29,box612),(58,box15),(87,box613),(29,box444)] [(58,box18)] 406
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box614 : List (Fin 29) := [3,6,10,13,17,20,22]
private noncomputable def pos101 := box614 :: pos99
private noncomputable def neg101 := box614 :: neg70
private noncomputable def mask101 := fullMask 1 box614 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box614 ||| a) eq99
private noncomputable def box615 : List (Fin 29) := [4,9,11,15,16,24,25]
private noncomputable def box616 : List (Fin 29) := [2,9,11,15,16,24,27]
private noncomputable def box617 : List (Fin 29) := [2,5,9,12,19,25,28]
private noncomputable def box618 : List (Fin 29) := [2,9,11,12,21,25,26]
private noncomputable def box619 : List (Fin 29) := [4,7,9,11,15,26,28]
private noncomputable def box620 : List (Fin 29) := [2,5,12,15,21,24,26]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(406,box16),(29,box615),(29,box17),(522,box450),(261,box14),(638,box614),(348,box15),(232,box616),(58,box617),(58,box618),(29,box619),(145,box620)] [(203,box477),(29,box18)] 609
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box621 : List (Fin 29) := [2,5,9,13,18,21,23]
private noncomputable def pos103 := box621 :: pos101
private noncomputable def neg103 := box621 :: neg70
private noncomputable def mask103 := fullMask 1 box621 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box621 ||| a) eq101
private noncomputable def box622 : List (Fin 29) := [3,6,13,17,19,20,27]
private noncomputable def box623 : List (Fin 29) := [1,8,12,15,17,25,27]
private noncomputable def box624 : List (Fin 29) := [3,8,10,14,15,26,27]
private noncomputable def box625 : List (Fin 29) := [6,7,11,14,16,24,25]
private noncomputable def box626 : List (Fin 29) := [1,7,11,15,16,26,28]
private noncomputable def box627 : List (Fin 29) := [3,6,11,15,16,24,27]
private noncomputable def box628 : List (Fin 29) := [3,6,10,12,16,25,28]
private noncomputable def box629 : List (Fin 29) := [4,7,11,15,17,20,27]
private noncomputable def box630 : List (Fin 29) := [6,7,10,14,15,22,27]
private noncomputable def box631 : List (Fin 29) := [1,6,13,15,17,24,28]
private noncomputable def box632 : List (Fin 29) := [1,7,12,15,16,25,28]
private noncomputable def box633 : List (Fin 29) := [3,7,11,12,17,24,27]
private noncomputable def box634 : List (Fin 29) := [1,7,10,16,17,24,28]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(116,box622),(27956,box450),(40629,box17),(80330,box621),(435,box623),(11629,box624),(58,box625),(15109,box15),(7337,box626),(13659,box627),(20097,box628),(23954,box14),(6119,box629),(4495,box630),(14674,box16),(870,box631),(15486,box632),(23577,box633),(2958,box634)] [] 74704
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box635 : List (Fin 29) := [1,2,7,12,18,21,28]
private noncomputable def pos105 := box635 :: pos103
private noncomputable def neg105 := box635 :: neg70
private noncomputable def mask105 := fullMask 1 box635 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box635 ||| a) eq103
private noncomputable def box636 : List (Fin 29) := [5,9,11,13,16,23,25]
private noncomputable def box637 : List (Fin 29) := [4,8,13,14,16,23,25]
private noncomputable def box638 : List (Fin 29) := [4,6,10,14,15,25,27]
private noncomputable def box639 : List (Fin 29) := [5,10,11,14,15,20,27]
private noncomputable def box640 : List (Fin 29) := [5,8,10,14,19,23,24]
private noncomputable def box641 : List (Fin 29) := [6,8,10,14,17,19,27]
private noncomputable def box642 : List (Fin 29) := [3,6,13,15,16,23,27]
private noncomputable def box643 : List (Fin 29) := [3,6,9,15,17,24,27]
private noncomputable def box644 : List (Fin 29) := [3,6,14,15,19,23,25]
private noncomputable def box645 : List (Fin 29) := [3,6,10,15,18,24,26]
private noncomputable def box646 : List (Fin 29) := [4,5,10,14,19,24,26]
private noncomputable def box647 : List (Fin 29) := [3,6,10,14,19,24,26]
private noncomputable def box648 : List (Fin 29) := [4,9,10,16,18,23,24]
private noncomputable def box649 : List (Fin 29) := [4,10,13,15,16,21,25]
private noncomputable def box650 : List (Fin 29) := [3,6,10,16,20,24,25]
private noncomputable def box651 : List (Fin 29) := [3,5,10,16,19,22,27]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(1769,box17),(2842,box635),(1073,box636),(261,box637),(58,box638),(725,box639),(319,box640),(58,box641),(1044,box14),(841,box642),(1015,box643),(58,box644),(116,box645),(580,box646),(29,box15),(348,box647),(145,box648),(29,box649),(319,box650),(145,box651)] [] 2842
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box652 : List (Fin 29) := [1,3,9,13,20,22,25]
private noncomputable def pos107 := box652 :: pos105
private noncomputable def neg107 := box652 :: neg70
private noncomputable def mask107 := fullMask 1 box652 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box652 ||| a) eq105
private noncomputable def box653 : List (Fin 29) := [4,7,10,15,17,19,28]
private noncomputable def box654 : List (Fin 29) := [5,7,9,14,16,24,26]
private noncomputable def box655 : List (Fin 29) := [5,6,8,15,16,24,27]
private noncomputable def box656 : List (Fin 29) := [5,9,10,12,16,21,27]
private noncomputable def box657 : List (Fin 29) := [5,7,11,15,17,19,27]
private noncomputable def box658 : List (Fin 29) := [2,7,11,15,17,21,28]
private noncomputable def box659 : List (Fin 29) := [2,8,11,12,16,24,28]
private noncomputable def box660 : List (Fin 29) := [2,7,10,16,17,23,27]
private noncomputable def box661 : List (Fin 29) := [2,6,11,15,17,24,27]
private noncomputable def box662 : List (Fin 29) := [5,7,10,12,15,24,27]
private noncomputable def box663 : List (Fin 29) := [5,7,10,12,17,23,26]
private noncomputable def box664 : List (Fin 29) := [5,7,10,11,18,24,26]
private noncomputable def box665 : List (Fin 29) := [5,10,11,15,17,21,24]
private noncomputable def box666 : List (Fin 29) := [6,8,11,15,17,21,24]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(58,box653),(870,box450),(1102,box652),(87,box654),(29,box655),(116,box656),(638,box15),(319,box657),(58,box658),(29,box659),(87,box660),(290,box661),(174,box662),(58,box663),(174,box664),(58,box665),(87,box666)] [(29,box477)] 1015
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box667 : List (Fin 29) := [5,7,9,10,14,18,23]
private noncomputable def pos109 := box667 :: pos107
private noncomputable def neg109 := box667 :: neg70
private noncomputable def mask109 := fullMask 1 box667 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box667 ||| a) eq107
private noncomputable def box668 : List (Fin 29) := [2,5,12,13,22,23,27]
private noncomputable def box669 : List (Fin 29) := [1,4,15,16,20,24,27]
private noncomputable def box670 : List (Fin 29) := [3,7,12,16,19,21,25]
private noncomputable def box671 : List (Fin 29) := [2,3,13,16,21,23,28]
private noncomputable def box672 : List (Fin 29) := [2,3,12,15,23,25,27]
private noncomputable def box673 : List (Fin 29) := [2,3,13,15,20,24,28]
private noncomputable def box674 : List (Fin 29) := [2,3,11,15,21,24,28]
private noncomputable def box675 : List (Fin 29) := [1,6,13,15,16,25,28]
private noncomputable def box676 : List (Fin 29) := [1,6,12,13,20,25,27]
private noncomputable def box677 : List (Fin 29) := [2,6,11,12,17,24,28]
private noncomputable def box678 : List (Fin 29) := [2,4,11,13,21,25,27]
private noncomputable def box679 : List (Fin 29) := [2,6,11,13,17,26,27]
private noncomputable def box680 : List (Fin 29) := [3,4,12,13,16,27,28]
private noncomputable def box681 : List (Fin 29) := [3,5,11,13,17,25,27]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(261,box668),(20271,box667),(1189,box669),(15544,box17),(4060,box450),(1856,box670),(2581,box671),(5162,box672),(1015,box673),(8352,box674),(4205,box675),(11745,box15),(1189,box676),(6322,box14),(1363,box677),(783,box678),(2610,box679),(551,box680),(2610,box681)] [] 22127
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box682 : List (Fin 29) := [2,5,9,13,17,22,25]
private noncomputable def pos111 := box682 :: pos109
private noncomputable def neg111 := box682 :: neg70
private noncomputable def mask111 : Nat := unionDigits% 29 1 1 mask77 [2,3,10,12,16,22,26] [3,9,11,12,16,17,23] [3,6,10,13,17,20,22] [2,5,9,13,18,21,23] [1,2,7,12,18,21,28] [1,3,9,13,20,22,25] [5,7,9,10,14,18,23] [2,5,9,13,17,22,25]
private theorem cached111 : fullMask 1 box682 ||| mask109 = mask111 := by decide +kernel
private theorem eq111 : fullUnion 1 pos111 = mask111 := (congrArg (fun a => fullMask 1 box682 ||| a) eq109).trans cached111
private noncomputable def box683 : List (Fin 29) := [6,10,11,15,16,21,24]
private noncomputable def box684 : List (Fin 29) := [2,7,9,11,21,24,27]
private noncomputable def box685 : List (Fin 29) := [3,7,10,14,15,24,27]
private noncomputable def box686 : List (Fin 29) := [3,7,11,14,19,21,26]
private noncomputable def box687 : List (Fin 29) := [1,9,12,15,20,21,27]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(203,box450),(203,box682),(29,box683),(174,box15),(116,box684),(58,box685),(29,box686),(29,box687)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box688 : List (Fin 29) := [1,2,9,12,16,25,27]
private noncomputable def pos113 := box688 :: pos111
private noncomputable def neg113 := box688 :: neg70
private noncomputable def mask113 := fullMask 1 box688 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box688 ||| a) eq111
private noncomputable def box689 : List (Fin 29) := [3,5,11,13,19,21,28]
private noncomputable def box690 : List (Fin 29) := [1,5,10,15,19,23,28]
private noncomputable def box691 : List (Fin 29) := [3,7,14,15,19,22,24]
private noncomputable def box692 : List (Fin 29) := [2,4,7,15,20,24,28]
private noncomputable def box693 : List (Fin 29) := [3,6,10,14,17,21,28]
private noncomputable def box694 : List (Fin 29) := [3,7,10,14,15,22,28]
private noncomputable def box695 : List (Fin 29) := [6,7,10,13,14,21,28]
private noncomputable def box696 : List (Fin 29) := [5,9,11,13,15,21,26]
private noncomputable def box697 : List (Fin 29) := [5,7,11,13,18,20,26]
private noncomputable def box698 : List (Fin 29) := [3,7,10,13,17,24,26]
private noncomputable def box699 : List (Fin 29) := [5,7,11,14,18,22,24]
private noncomputable def box700 : List (Fin 29) := [3,6,11,15,19,23,25]
private noncomputable def box701 : List (Fin 29) := [3,6,10,14,19,21,27]
private noncomputable def box702 : List (Fin 29) := [3,6,9,15,19,23,26]
private noncomputable def box703 : List (Fin 29) := [6,7,13,15,19,21,23]
private noncomputable def box704 : List (Fin 29) := [6,10,11,15,18,19,24]
private noncomputable def box705 : List (Fin 29) := [3,6,8,11,19,23,28]
private noncomputable def box706 : List (Fin 29) := [3,7,10,17,20,23,24]
private noncomputable def box707 : List (Fin 29) := [3,5,10,15,20,23,26]
private noncomputable def box708 : List (Fin 29) := [5,6,11,15,19,23,24]
private noncomputable def box709 : List (Fin 29) := [5,6,13,15,20,21,24]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(1827,box689),(29,box690),(3335,box17),(29,box15),(5452,box688),(58,box691),(29,box692),(841,box693),(2117,box450),(261,box694),(348,box695),(145,box696),(87,box697),(783,box698),(1827,box699),(29,box700),(29,box701),(348,box702),(1566,box703),(1450,box704),(29,box705),(522,box706),(754,box707),(87,box708),(725,box709)] [] 5481
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box710 : List (Fin 29) := [3,6,7,10,16,21,27]
private noncomputable def pos115 := box710 :: pos113
private noncomputable def neg115 := box710 :: neg70
private noncomputable def mask115 := fullMask 1 box710 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box710 ||| a) eq113
private noncomputable def box711 : List (Fin 29) := [2,4,11,15,17,24,28]
private noncomputable def box712 : List (Fin 29) := [4,9,12,15,17,20,24]
private noncomputable def box713 : List (Fin 29) := [2,3,13,17,22,24,26]
private noncomputable def box714 : List (Fin 29) := [2,8,14,15,17,21,26]
private noncomputable def box715 : List (Fin 29) := [2,5,12,15,20,23,26]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(29,box711),(29,box15),(174,box14),(174,box450),(174,box710),(58,box712),(29,box713),(29,box714),(29,box16),(116,box715)] [] 203
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box716 : List (Fin 29) := [3,6,9,12,14,24,25]
private noncomputable def pos117 := box716 :: pos115
private noncomputable def neg117 := box716 :: neg70
private noncomputable def mask117 := fullMask 1 box716 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box716 ||| a) eq115
private noncomputable def box717 : List (Fin 29) := [1,3,10,15,21,24,28]
private noncomputable def box718 : List (Fin 29) := [5,7,9,13,16,19,28]
private noncomputable def box719 : List (Fin 29) := [5,9,11,13,16,19,26]
private noncomputable def box720 : List (Fin 29) := [5,7,11,15,16,23,24]
private noncomputable def box721 : List (Fin 29) := [4,7,10,15,19,21,24]
private noncomputable def box722 : List (Fin 29) := [2,5,11,15,18,21,28]
private noncomputable def box723 : List (Fin 29) := [2,7,11,14,18,21,27]
private noncomputable def box724 : List (Fin 29) := [2,7,10,15,16,23,27]
private noncomputable def box725 : List (Fin 29) := [1,7,10,13,17,23,28]
private noncomputable def box726 : List (Fin 29) := [2,7,12,13,16,21,28]
private noncomputable def box727 : List (Fin 29) := [1,7,11,16,19,21,27]
private noncomputable def box728 : List (Fin 29) := [1,5,11,13,19,23,28]
private noncomputable def box729 : List (Fin 29) := [2,7,11,13,18,22,27]
private noncomputable def box730 : List (Fin 29) := [3,7,10,13,18,21,27]
private noncomputable def box731 : List (Fin 29) := [2,7,13,15,17,20,27]
private noncomputable def box732 : List (Fin 29) := [3,9,12,16,17,21,24]
private noncomputable def box733 : List (Fin 29) := [5,10,12,15,16,19,24]
private noncomputable def box734 : List (Fin 29) := [2,5,10,15,18,23,27]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(1015,box717),(14819,box716),(3654,box15),(3654,box14),(14732,box17),(3335,box450),(1885,box718),(87,box719),(696,box720),(406,box721),(5423,box722),(319,box723),(2291,box724),(2349,box725),(2291,box726),(6032,box727),(2175,box728),(87,box729),(1682,box730),(435,box731),(957,box732),(580,box733),(7627,box734)] [] 18473
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box735 : List (Fin 29) := [5,7,12,13,16,19,21]
private noncomputable def pos119 := box735 :: pos117
private noncomputable def neg119 := box735 :: neg70
private noncomputable def mask119 := fullMask 1 box735 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box735 ||| a) eq117
private noncomputable def box736 : List (Fin 29) := [2,3,10,13,20,24,28]
private noncomputable def box737 : List (Fin 29) := [2,8,10,15,18,23,25]
private noncomputable def box738 : List (Fin 29) := [2,9,12,15,17,21,25]
private noncomputable def box739 : List (Fin 29) := [2,6,10,11,21,23,27]
private noncomputable def box740 : List (Fin 29) := [3,6,9,14,16,24,27]
private noncomputable def box741 : List (Fin 29) := [3,6,11,14,16,22,27]
private noncomputable def box742 : List (Fin 29) := [1,9,11,15,17,23,26]
private noncomputable def box743 : List (Fin 29) := [3,6,10,14,17,24,26]
private noncomputable def box744 : List (Fin 29) := [3,6,10,12,18,23,27]
private noncomputable def box745 : List (Fin 29) := [3,6,10,15,18,24,25]
private noncomputable def box746 : List (Fin 29) := [1,3,11,17,20,24,27]
private noncomputable def box747 : List (Fin 29) := [3,9,10,15,18,22,24]
private noncomputable def box748 : List (Fin 29) := [3,6,9,11,15,25,28]
private noncomputable def box749 : List (Fin 29) := [1,10,12,15,20,23,24]
private noncomputable def box750 : List (Fin 29) := [1,6,10,12,17,25,28]
private noncomputable def box751 : List (Fin 29) := [1,3,10,16,22,24,27]
private noncomputable def box752 : List (Fin 29) := [2,8,11,14,15,23,27]
private noncomputable def box753 : List (Fin 29) := [2,6,11,12,20,24,26]
private noncomputable def box754 : List (Fin 29) := [2,6,9,14,19,24,26]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(2842,box736),(4901,box17),(551,box737),(1102,box738),(4234,box450),(3045,box16),(1624,box14),(6090,box735),(2001,box739),(783,box740),(783,box741),(1740,box742),(174,box743),(261,box744),(754,box745),(464,box746),(290,box747),(1305,box748),(29,box749),(754,box750),(1479,box751),(319,box752),(899,box753),(1421,box754)] [] 9135
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box755 : List (Fin 29) := [1,9,11,14,16,24,26]
private noncomputable def box756 : List (Fin 29) := [3,6,12,16,18,21,24]
private noncomputable def box757 : List (Fin 29) := [1,6,11,14,16,22,28]
private noncomputable def box758 : List (Fin 29) := [3,5,9,13,15,23,28]
private noncomputable def box759 : List (Fin 29) := [3,7,11,13,18,20,26]
private noncomputable def box760 : List (Fin 29) := [2,5,9,12,20,23,27]
private noncomputable def box761 : List (Fin 29) := [1,6,10,12,17,23,28]
private noncomputable def box762 : List (Fin 29) := [2,10,12,14,18,21,24]
private noncomputable def box763 : List (Fin 29) := [1,7,10,14,16,24,27]
private noncomputable def box764 : List (Fin 29) := [2,7,12,14,17,23,25]
private noncomputable def box765 : List (Fin 29) := [1,4,6,15,21,25,27]
private noncomputable def box766 : List (Fin 29) := [1,4,7,14,18,25,28]
private noncomputable def box767 : List (Fin 29) := [2,5,9,14,18,21,28]
private noncomputable def box768 : List (Fin 29) := [3,8,11,15,16,21,25]
private noncomputable def box769 : List (Fin 29) := [3,7,10,15,19,21,24]
private noncomputable def box770 : List (Fin 29) := [2,6,10,15,19,21,26]
private noncomputable def box771 : List (Fin 29) := [4,7,11,15,16,20,25]
private noncomputable def box772 : List (Fin 29) := [2,10,11,15,16,20,26]
private noncomputable def box773 : List (Fin 29) := [3,5,11,14,19,23,25]
private noncomputable def box774 : List (Fin 29) := [2,4,11,15,19,23,26]
private noncomputable def box775 : List (Fin 29) := [4,7,11,14,16,21,25]
private noncomputable def box776 : List (Fin 29) := [3,7,11,14,16,19,27]
private noncomputable def box777 : List (Fin 29) := [2,5,9,13,18,24,27]
private noncomputable def box778 : List (Fin 29) := [2,5,10,13,19,24,26]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(12702,box755),(57217,box14),(76270,box17),(40803,box756),(1102,box757),(40165,box758),(7830,box759),(28304,box760),(48604,box761),(5365,box762),(30247,box763),(9715,box764),(15863,box765),(19720,box766),(24998,box767),(7453,box16),(1102,box768),(16095,box769),(28217,box770),(17081,box771),(5104,box772),(4292,box773),(3509,box774),(2146,box775),(24302,box776),(28420,box777),(957,box778)] [] 134589
private theorem checked121 : leaf121.checkCount tally 6 376740 mask119 pos119 neg70 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq119 checked121
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg70 := SignCertificate.splitExcludes box735 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg70 := SignCertificate.splitExcludes box716 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg70 := SignCertificate.splitExcludes box710 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg70 := SignCertificate.splitExcludes box688 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg70 := SignCertificate.splitExcludes box682 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg70 := SignCertificate.splitExcludes box667 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg70 := SignCertificate.splitExcludes box652 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg70 := SignCertificate.splitExcludes box635 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg70 := SignCertificate.splitExcludes box621 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg70 := SignCertificate.splitExcludes box614 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg70 := SignCertificate.splitExcludes box609 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos77 neg70 := SignCertificate.splitExcludes box599 (by decide) ok99 ok98
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg70 := SignCertificate.splitExcludes box477 (by decide) ok97 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg70 := SignCertificate.splitExcludes box463 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg70 := SignCertificate.splitExcludes box457 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.splitExcludes box451 (by decide) ok73 ok72
private noncomputable def box779 : List (Fin 29) := [3,4,8,13,17,21,23]
private noncomputable def pos122 := box779 :: pos70
private noncomputable def neg122 := box779 :: seedNeg
private noncomputable def mask122 := fullMask 1 box779 ||| mask70
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box779 ||| a) eq70
private noncomputable def box780 : List (Fin 29) := [2,7,10,12,20,23,28]
private noncomputable def box781 : List (Fin 29) := [5,9,10,12,15,24,27]
private noncomputable def box782 : List (Fin 29) := [2,9,10,14,16,24,28]
private noncomputable def box783 : List (Fin 29) := [2,9,11,12,20,22,28]
private noncomputable def box784 : List (Fin 29) := [6,9,11,12,16,21,27]
private noncomputable def box785 : List (Fin 29) := [2,6,10,11,21,25,28]
private noncomputable def box786 : List (Fin 29) := [2,6,11,14,18,23,28]
private noncomputable def box787 : List (Fin 29) := [1,6,11,15,22,24,27]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(174,box780),(29,box17),(29,box781),(870,box779),(319,box782),(638,box16),(377,box14),(116,box783),(29,box784),(464,box15),(116,box785),(58,box786),(29,box35),(116,box787)] [] 812
private theorem checked123 : leaf123.checkCount tally 6 376740 mask70 pos70 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos70 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq70 checked123
private noncomputable def box788 : List (Fin 29) := [3,6,9,11,13,22,24]
private noncomputable def pos124 := box788 :: pos122
private noncomputable def neg124 := box788 :: seedNeg
private noncomputable def mask124 := fullMask 1 box788 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box788 ||| a) eq122
private noncomputable def box789 : List (Fin 29) := [2,10,14,16,19,21,25]
private noncomputable def box790 : List (Fin 29) := [4,9,10,14,16,21,27]
private noncomputable def box791 : List (Fin 29) := [2,9,12,14,17,21,28]
private noncomputable def box792 : List (Fin 29) := [2,5,12,15,18,23,28]
private noncomputable def box793 : List (Fin 29) := [2,4,10,14,19,26,28]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(145,box17),(145,box16),(203,box788),(116,box15),(58,box789),(29,box790),(58,box791),(58,box792),(29,box793)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box794 : List (Fin 29) := [2,3,5,14,17,21,27]
private noncomputable def pos126 := box794 :: pos124
private noncomputable def neg126 := box794 :: seedNeg
private noncomputable def mask126 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,16,17,23,27] [3,5,7,10,14,17,28] [2,6,11,14,15,19,23] [1,3,5,9,16,24,28] [0,4,8,14,18,23,28] [3,4,8,13,17,21,23] [3,6,9,11,13,22,24] [2,3,5,14,17,21,27]
private theorem cached126 : fullMask 1 box794 ||| mask124 = mask126 := by decide +kernel
private theorem eq126 : fullUnion 1 pos126 = mask126 := (congrArg (fun a => fullMask 1 box794 ||| a) eq124).trans cached126
private noncomputable def box795 : List (Fin 29) := [7,11,13,14,17,20,24]
private noncomputable def box796 : List (Fin 29) := [6,7,9,12,18,24,26]
private noncomputable def box797 : List (Fin 29) := [3,7,11,12,16,24,28]
private noncomputable def box798 : List (Fin 29) := [4,7,10,12,15,24,28]
private noncomputable def box799 : List (Fin 29) := [5,7,9,12,16,23,28]
private noncomputable def box800 : List (Fin 29) := [1,9,14,16,18,24,26]
private noncomputable def box801 : List (Fin 29) := [1,7,10,16,18,24,28]
private noncomputable def box802 : List (Fin 29) := [7,10,12,14,16,23,24]
private noncomputable def box803 : List (Fin 29) := [6,8,10,16,18,22,24]
private noncomputable def box804 : List (Fin 29) := [5,9,10,15,16,21,26]
private noncomputable def box805 : List (Fin 29) := [6,9,10,15,16,23,25]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(1247,box17),(87,box795),(2639,box794),(2320,box14),(29,box796),(609,box15),(29,box797),(1334,box798),(435,box799),(261,box800),(435,box801),(87,box802),(174,box803),(290,box804),(116,box805)] [] 2436
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box806 : List (Fin 29) := [2,7,9,12,16,21,23]
private noncomputable def pos128 := box806 :: pos126
private noncomputable def neg128 := box806 :: seedNeg
private noncomputable def mask128 := fullMask 1 box806 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box806 ||| a) eq126
private noncomputable def box807 : List (Fin 29) := [3,5,10,14,18,23,28]
private noncomputable def box808 : List (Fin 29) := [4,6,11,13,15,24,28]
private noncomputable def box809 : List (Fin 29) := [3,6,10,14,15,27,28]
private noncomputable def box810 : List (Fin 29) := [3,6,11,13,16,24,28]
private noncomputable def box811 : List (Fin 29) := [3,4,11,14,19,24,28]
private noncomputable def box812 : List (Fin 29) := [3,6,13,14,19,22,26]
private noncomputable def box813 : List (Fin 29) := [1,6,10,14,20,24,28]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(116,box17),(203,box806),(29,box807),(29,box83),(145,box16),(58,box14),(58,box15),(29,box808),(29,box809),(29,box810),(58,box811),(29,box812),(29,box813)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box814 : List (Fin 29) := [3,9,10,12,14,19,24]
private noncomputable def pos130 := box814 :: pos128
private noncomputable def neg130 := box814 :: seedNeg
private noncomputable def mask130 := fullMask 1 box814 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box814 ||| a) eq128
private noncomputable def box815 : List (Fin 29) := [2,6,11,15,17,23,28]
private noncomputable def box816 : List (Fin 29) := [2,5,10,13,21,23,28]
private noncomputable def box817 : List (Fin 29) := [2,5,8,16,21,23,28]
private noncomputable def box818 : List (Fin 29) := [2,4,12,16,21,22,28]
private noncomputable def box819 : List (Fin 29) := [4,7,10,13,16,23,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(145,box17),(203,box814),(174,box16),(87,box815),(58,box816),(29,box14),(29,box817),(29,box818),(58,box15),(29,box819)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box820 : List (Fin 29) := [0,8,11,15,16,21,25]
private noncomputable def pos132 := box820 :: pos130
private noncomputable def neg132 := box820 :: seedNeg
private noncomputable def mask132 := fullMask 1 box820 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box820 ||| a) eq130
private noncomputable def box821 : List (Fin 29) := [2,5,9,10,13,23,27]
private noncomputable def pos133 := box821 :: pos130
private noncomputable def neg133 := box821 :: neg132
private noncomputable def mask133 := fullMask 1 box821 ||| mask130
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box821 ||| a) eq130
private noncomputable def box822 : List (Fin 29) := [3,11,14,16,18,21,24]
private noncomputable def box823 : List (Fin 29) := [3,7,13,15,18,19,28]
private noncomputable def box824 : List (Fin 29) := [1,3,12,18,23,24,28]
private noncomputable def box825 : List (Fin 29) := [3,4,10,14,19,24,28]
private noncomputable def box826 : List (Fin 29) := [4,7,13,16,19,21,24]
private noncomputable def box827 : List (Fin 29) := [4,7,12,15,18,23,24]
private noncomputable def box828 : List (Fin 29) := [3,10,12,15,19,22,24]
private noncomputable def box829 : List (Fin 29) := [3,7,13,17,18,21,25]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(290,box820),(87,box14),(1247,box821),(754,box17),(116,box822),(116,box823),(435,box15),(377,box16),(87,box824),(29,box825),(174,box826),(58,box827),(174,box828),(261,box829)] [] 1015
private theorem checked134 : leaf134.checkCount tally 6 376740 mask130 pos130 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos130 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq130 checked134
private noncomputable def box830 : List (Fin 29) := [1,3,6,13,19,23,28]
private noncomputable def pos135 := box830 :: pos133
private noncomputable def neg135 := box830 :: neg132
private noncomputable def mask135 := fullMask 1 box830 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box830 ||| a) eq133
private noncomputable def box831 : List (Fin 29) := [4,7,11,12,17,24,26]
private noncomputable def box832 : List (Fin 29) := [2,8,12,14,18,21,27]
private noncomputable def box833 : List (Fin 29) := [2,5,10,14,20,24,27]
private noncomputable def box834 : List (Fin 29) := [2,7,10,14,18,23,27]
private noncomputable def box835 : List (Fin 29) := [4,9,10,12,18,22,26]
private noncomputable def box836 : List (Fin 29) := [4,7,10,14,18,20,27]
private noncomputable def box837 : List (Fin 29) := [5,7,11,12,16,22,27]
private noncomputable def box838 : List (Fin 29) := [5,10,11,14,17,22,24]
private noncomputable def box839 : List (Fin 29) := [5,7,12,14,17,21,25]
private noncomputable def box840 : List (Fin 29) := [5,6,10,12,17,23,27]
private noncomputable def box841 : List (Fin 29) := [4,7,10,12,16,24,27]
private noncomputable def box842 : List (Fin 29) := [5,8,10,14,17,20,26]
private noncomputable def box843 : List (Fin 29) := [5,8,11,14,18,22,24]
private noncomputable def box844 : List (Fin 29) := [5,8,12,15,18,20,24]
private noncomputable def box845 : List (Fin 29) := [5,7,9,12,18,24,26]
private noncomputable def box846 : List (Fin 29) := [2,7,12,14,18,22,27]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(1218,box830),(928,box820),(696,box17),(29,box831),(174,box832),(174,box833),(174,box834),(174,box16),(145,box835),(87,box836),(29,box837),(203,box838),(116,box839),(29,box840),(261,box841),(145,box842),(29,box843),(116,box844),(203,box845),(116,box846)] [] 1218
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box847 : List (Fin 29) := [2,3,10,13,20,23,24]
private noncomputable def pos137 := box847 :: pos135
private noncomputable def neg137 := box847 :: neg132
private noncomputable def mask137 := fullMask 1 box847 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box847 ||| a) eq135
private noncomputable def box848 : List (Fin 29) := [1,6,8,13,21,26,28]
private noncomputable def box849 : List (Fin 29) := [4,6,9,12,19,21,28]
private noncomputable def box850 : List (Fin 29) := [4,8,9,14,18,19,28]
private noncomputable def box851 : List (Fin 29) := [4,6,12,14,17,19,28]
private noncomputable def box852 : List (Fin 29) := [5,6,9,12,17,22,28]
private noncomputable def box853 : List (Fin 29) := [4,7,9,13,17,22,27]
private noncomputable def box854 : List (Fin 29) := [4,7,9,12,18,22,27]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(29,box848),(58,box17),(406,box847),(261,box820),(319,box16),(58,box849),(29,box850),(174,box851),(116,box852),(145,box14),(29,box853),(58,box854)] [] 406
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box855 : List (Fin 29) := [5,7,9,12,14,18,23]
private noncomputable def pos139 := box855 :: pos137
private noncomputable def neg139 := box855 :: neg132
private noncomputable def mask139 := fullMask 1 box855 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box855 ||| a) eq137
private noncomputable def box856 : List (Fin 29) := [3,4,11,13,19,24,28]
private noncomputable def box857 : List (Fin 29) := [2,3,10,13,22,27,28]
private noncomputable def box858 : List (Fin 29) := [2,3,12,15,21,24,28]
private noncomputable def box859 : List (Fin 29) := [2,3,13,17,21,24,27]
private noncomputable def box860 : List (Fin 29) := [3,6,10,14,16,24,27]
private noncomputable def box861 : List (Fin 29) := [2,6,11,15,19,21,27]
private noncomputable def box862 : List (Fin 29) := [2,6,8,13,19,24,28]
private noncomputable def box863 : List (Fin 29) := [2,6,10,13,18,23,28]
private noncomputable def box864 : List (Fin 29) := [1,3,11,16,21,25,28]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(29,box856),(145,box855),(29,box14),(58,box16),(174,box17),(87,box820),(29,box857),(29,box858),(29,box859),(58,box860),(29,box861),(29,box15),(58,box862),(29,box863),(29,box864)] [] 203
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box865 : List (Fin 29) := [3,6,10,14,17,20,23]
private noncomputable def pos141 := box865 :: pos139
private noncomputable def neg141 := box865 :: neg132
private noncomputable def mask141 := fullMask 1 box865 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box865 ||| a) eq139
private noncomputable def box866 : List (Fin 29) := [2,4,11,12,21,24,28]
private noncomputable def box867 : List (Fin 29) := [2,7,9,14,19,22,27]
private noncomputable def box868 : List (Fin 29) := [2,5,9,13,19,24,28]
private noncomputable def box869 : List (Fin 29) := [4,7,12,13,16,21,26]
private noncomputable def box870 : List (Fin 29) := [1,7,11,13,19,24,27]
private noncomputable def box871 : List (Fin 29) := [4,7,8,13,16,24,27]
private noncomputable def box872 : List (Fin 29) := [3,6,9,13,16,23,28]
private noncomputable def box873 : List (Fin 29) := [2,7,9,12,16,25,28]
private noncomputable def box874 : List (Fin 29) := [2,4,12,13,19,26,27]
private noncomputable def box875 : List (Fin 29) := [1,4,12,15,19,24,28]
private noncomputable def box876 : List (Fin 29) := [1,8,10,12,16,27,28]
private noncomputable def box877 : List (Fin 29) := [4,7,11,12,15,23,27]
private noncomputable def box878 : List (Fin 29) := [3,5,9,12,18,24,28]
private noncomputable def box879 : List (Fin 29) := [4,6,9,12,18,22,27]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(696,box866),(1247,box16),(899,box17),(1247,box820),(2146,box865),(87,box867),(957,box868),(29,box869),(319,box870),(116,box871),(58,box872),(290,box873),(203,box874),(116,box875),(87,box876),(29,box877),(29,box878),(145,box879),(551,box14)] [] 2233
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box880 : List (Fin 29) := [2,5,10,13,14,23,28]
private noncomputable def pos143 := box880 :: pos141
private noncomputable def neg143 := box880 :: neg132
private noncomputable def mask143 : Nat := unionDigits% 29 1 1 mask126 [2,7,9,12,16,21,23] [3,9,10,12,14,19,24] [2,5,9,10,13,23,27] [1,3,6,13,19,23,28] [2,3,10,13,20,23,24] [5,7,9,12,14,18,23] [3,6,10,14,17,20,23] [2,5,10,13,14,23,28]
private theorem cached143 : fullMask 1 box880 ||| mask141 = mask143 := by decide +kernel
private theorem eq143 : fullUnion 1 pos143 = mask143 := (congrArg (fun a => fullMask 1 box880 ||| a) eq141).trans cached143
private noncomputable def box881 : List (Fin 29) := [4,7,12,14,17,19,26]
private noncomputable def box882 : List (Fin 29) := [3,7,10,17,19,23,24]
private noncomputable def box883 : List (Fin 29) := [3,6,7,12,18,24,28]
private noncomputable def box884 : List (Fin 29) := [3,7,11,16,19,22,24]
private noncomputable def box885 : List (Fin 29) := [3,6,12,17,18,23,24]
private noncomputable def box886 : List (Fin 29) := [3,7,12,15,18,22,24]
private noncomputable def box887 : List (Fin 29) := [2,6,8,13,19,24,27]
private noncomputable def box888 : List (Fin 29) := [2,5,9,14,19,24,27]
private noncomputable def box889 : List (Fin 29) := [3,9,10,14,18,19,27]
private noncomputable def box890 : List (Fin 29) := [3,6,9,12,17,24,27]
private noncomputable def box891 : List (Fin 29) := [3,6,9,14,19,21,27]
private noncomputable def box892 : List (Fin 29) := [3,4,11,17,19,21,27]
private noncomputable def box893 : List (Fin 29) := [4,7,10,12,16,21,27]
private noncomputable def box894 : List (Fin 29) := [2,7,11,13,18,21,27]
private noncomputable def box895 : List (Fin 29) := [2,6,11,12,19,23,27]
private noncomputable def box896 : List (Fin 29) := [1,6,11,13,19,24,27]
private noncomputable def box897 : List (Fin 29) := [1,7,10,13,19,24,27]
private noncomputable def box898 : List (Fin 29) := [2,4,10,13,19,24,28]
private noncomputable def box899 : List (Fin 29) := [4,7,12,16,18,20,24]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(87,box881),(377,box15),(522,box16),(1334,box820),(174,box14),(1566,box17),(1450,box880),(290,box882),(435,box883),(116,box884),(87,box885),(174,box886),(29,box887),(58,box888),(29,box889),(464,box890),(406,box891),(29,box892),(58,box893),(145,box894),(203,box895),(29,box896),(58,box897),(145,box898),(145,box899)] [] 2030
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box900 : List (Fin 29) := [4,5,12,14,17,22,25]
private noncomputable def box901 : List (Fin 29) := [3,7,9,14,17,21,26]
private noncomputable def box902 : List (Fin 29) := [4,7,11,14,16,23,24]
private noncomputable def box903 : List (Fin 29) := [3,5,7,13,19,23,28]
private noncomputable def box904 : List (Fin 29) := [3,5,7,14,19,22,28]
private noncomputable def box905 : List (Fin 29) := [2,5,12,13,18,24,26]
private noncomputable def box906 : List (Fin 29) := [2,4,12,14,18,23,27]
private noncomputable def box907 : List (Fin 29) := [2,5,12,15,18,21,26]
private noncomputable def box908 : List (Fin 29) := [2,6,10,12,18,23,27]
private noncomputable def box909 : List (Fin 29) := [2,5,10,14,16,24,28]
private noncomputable def box910 : List (Fin 29) := [2,5,9,12,18,24,28]
private noncomputable def box911 : List (Fin 29) := [4,7,12,13,15,20,26]
private noncomputable def box912 : List (Fin 29) := [3,6,10,12,15,24,27]
private noncomputable def box913 : List (Fin 29) := [1,7,12,14,19,23,25]
private noncomputable def box914 : List (Fin 29) := [1,6,9,13,19,24,27]
private noncomputable def box915 : List (Fin 29) := [3,5,10,14,19,24,25]
private noncomputable def box916 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box917 : List (Fin 29) := [2,6,13,14,17,19,28]
private noncomputable def box918 : List (Fin 29) := [3,6,10,13,18,20,27]
private noncomputable def box919 : List (Fin 29) := [2,7,13,16,18,20,24]
private noncomputable def box920 : List (Fin 29) := [1,4,10,14,20,24,27]
private noncomputable def box921 : List (Fin 29) := [1,7,10,14,17,22,28]
private noncomputable def box922 : List (Fin 29) := [5,7,10,13,18,21,24]
private noncomputable def box923 : List (Fin 29) := [1,4,11,14,18,24,28]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(116,box900),(899,box901),(4988,box17),(5394,box820),(261,box902),(2407,box903),(1015,box904),(667,box905),(783,box906),(174,box907),(2088,box908),(957,box909),(1102,box910),(174,box911),(1160,box912),(638,box913),(1421,box914),(29,box915),(725,box916),(116,box917),(1392,box918),(290,box919),(58,box920),(783,box921),(435,box922),(522,box923)] [] 6902
private theorem checked145 : leaf145.checkCount tally 6 376740 mask143 pos143 neg132 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq143 checked145
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg132 := SignCertificate.splitExcludes box880 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg132 := SignCertificate.splitExcludes box865 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg132 := SignCertificate.splitExcludes box855 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg132 := SignCertificate.splitExcludes box847 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg132 := SignCertificate.splitExcludes box830 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.splitExcludes box821 (by decide) ok135 ok134
private noncomputable def box924 : List (Fin 29) := [2,4,8,10,14,23,28]
private noncomputable def pos146 := box924 :: pos132
private noncomputable def neg146 := box924 :: seedNeg
private noncomputable def mask146 := fullMask 1 box924 ||| mask132
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box924 ||| a) eq132
private noncomputable def box925 : List (Fin 29) := [3,11,13,17,18,21,24]
private noncomputable def box926 : List (Fin 29) := [3,6,13,15,17,21,27]
private noncomputable def box927 : List (Fin 29) := [3,7,11,16,21,23,24]
private noncomputable def box928 : List (Fin 29) := [5,7,11,15,18,22,24]
private noncomputable def box929 : List (Fin 29) := [3,9,12,16,18,23,24]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(87,box17),(232,box924),(145,box15),(87,box14),(116,box16),(58,box925),(58,box926),(29,box927),(29,box928),(29,box929)] [(29,box450)] 203
private theorem checked147 : leaf147.checkCount tally 6 376740 mask132 pos132 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos132 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq132 checked147
private noncomputable def box930 : List (Fin 29) := [5,7,9,10,15,17,22]
private noncomputable def pos148 := box930 :: pos146
private noncomputable def neg148 := box930 :: seedNeg
private noncomputable def mask148 := fullMask 1 box930 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box930 ||| a) eq146
private noncomputable def box931 : List (Fin 29) := [3,6,10,13,18,23,27]
private noncomputable def box932 : List (Fin 29) := [2,3,11,14,21,25,28]
private noncomputable def box933 : List (Fin 29) := [2,3,13,14,19,26,28]
private noncomputable def box934 : List (Fin 29) := [1,4,12,14,21,24,28]
private noncomputable def box935 : List (Fin 29) := [2,6,12,16,18,21,27]
private noncomputable def box936 : List (Fin 29) := [1,3,13,16,23,25,27]
private noncomputable def box937 : List (Fin 29) := [2,4,11,14,21,24,27]
private noncomputable def box938 : List (Fin 29) := [1,6,12,16,18,24,27]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(29,box931),(203,box930),(87,box15),(58,box14),(116,box17),(87,box932),(29,box933),(58,box934),(29,box935),(58,box936),(29,box937),(29,box862),(29,box938)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box939 : List (Fin 29) := [1,3,5,9,15,27,28]
private noncomputable def pos150 := box939 :: pos148
private noncomputable def neg150 := box939 :: seedNeg
private noncomputable def mask150 := fullMask 1 box939 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box939 ||| a) eq148
private noncomputable def box940 : List (Fin 29) := [4,7,12,16,17,23,24]
private noncomputable def box941 : List (Fin 29) := [4,6,11,16,18,21,25]
private noncomputable def box942 : List (Fin 29) := [7,10,11,14,18,21,23]
private noncomputable def box943 : List (Fin 29) := [7,10,12,14,17,21,23]
private noncomputable def box944 : List (Fin 29) := [2,9,13,17,18,23,24]
private noncomputable def box945 : List (Fin 29) := [2,7,13,14,18,22,26]
private noncomputable def box946 : List (Fin 29) := [2,7,12,13,18,24,26]
private noncomputable def box947 : List (Fin 29) := [2,6,12,14,18,24,26]
private noncomputable def box948 : List (Fin 29) := [6,7,12,14,18,21,24]
private noncomputable def box949 : List (Fin 29) := [2,7,10,17,19,23,25]
private noncomputable def box950 : List (Fin 29) := [6,9,10,14,17,23,24]
private noncomputable def box951 : List (Fin 29) := [6,10,13,14,16,21,24]
private noncomputable def box952 : List (Fin 29) := [2,7,13,16,20,23,24]
private noncomputable def box953 : List (Fin 29) := [4,9,12,14,18,21,24]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(812,box939),(232,box15),(435,box14),(377,box17),(58,box940),(232,box941),(145,box942),(145,box943),(29,box944),(29,box945),(29,box946),(145,box947),(58,box948),(145,box949),(58,box950),(87,box951),(203,box952),(145,box953)] [] 812
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box954 : List (Fin 29) := [5,7,9,12,14,16,25]
private noncomputable def pos152 := box954 :: pos150
private noncomputable def neg152 := box954 :: seedNeg
private noncomputable def mask152 := fullMask 1 box954 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box954 ||| a) eq150
private noncomputable def box955 : List (Fin 29) := [1,3,13,15,21,24,28]
private noncomputable def box956 : List (Fin 29) := [2,3,11,16,21,24,27]
private noncomputable def box957 : List (Fin 29) := [1,3,10,17,21,24,28]
private noncomputable def box958 : List (Fin 29) := [2,9,12,15,19,23,24]
private noncomputable def box959 : List (Fin 29) := [2,6,11,13,18,23,27]
private noncomputable def box960 : List (Fin 29) := [3,10,11,14,18,19,27]
private noncomputable def box961 : List (Fin 29) := [3,7,10,15,18,19,28]
private noncomputable def box962 : List (Fin 29) := [2,5,10,15,19,23,27]
private noncomputable def box963 : List (Fin 29) := [1,6,10,14,19,23,28]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(377,box954),(406,box17),(116,box955),(29,box956),(174,box957),(58,box958),(232,box959),(29,box14),(29,box960),(29,box961),(29,box962),(87,box963),(87,box861)] [] 406
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box964 : List (Fin 29) := [1,4,6,16,18,21,26]
private noncomputable def pos154 := box964 :: pos152
private noncomputable def neg154 := box964 :: seedNeg
private noncomputable def mask154 : Nat := unionDigits% 29 1 1 mask126 [2,7,9,12,16,21,23] [3,9,10,12,14,19,24] [0,8,11,15,16,21,25] [2,4,8,10,14,23,28] [5,7,9,10,15,17,22] [1,3,5,9,15,27,28] [5,7,9,12,14,16,25] [1,4,6,16,18,21,26]
private theorem cached154 : fullMask 1 box964 ||| mask152 = mask154 := by decide +kernel
private theorem eq154 : fullUnion 1 pos154 = mask154 := (congrArg (fun a => fullMask 1 box964 ||| a) eq152).trans cached154
private noncomputable def box965 : List (Fin 29) := [4,6,9,14,15,23,28]
private noncomputable def box966 : List (Fin 29) := [2,6,13,14,15,24,28]
private noncomputable def box967 : List (Fin 29) := [2,7,10,15,16,24,27]
private noncomputable def box968 : List (Fin 29) := [2,6,10,15,16,23,28]
private noncomputable def box969 : List (Fin 29) := [5,6,10,14,17,20,27]
private noncomputable def box970 : List (Fin 29) := [3,9,10,14,15,23,27]
private noncomputable def box971 : List (Fin 29) := [3,7,12,14,15,23,27]
private noncomputable def box972 : List (Fin 29) := [3,5,10,12,17,24,28]
private noncomputable def box973 : List (Fin 29) := [2,5,11,15,17,24,27]
private noncomputable def box974 : List (Fin 29) := [3,7,11,14,20,23,24]
private noncomputable def box975 : List (Fin 29) := [2,7,9,12,20,23,27]
private noncomputable def box976 : List (Fin 29) := [2,6,10,15,19,20,28]
private noncomputable def box977 : List (Fin 29) := [2,9,12,14,20,23,24]
private noncomputable def box978 : List (Fin 29) := [2,7,10,14,19,20,28]
private noncomputable def box979 : List (Fin 29) := [2,8,9,14,17,22,28]
private noncomputable def box980 : List (Fin 29) := [2,6,8,15,17,24,28]
private noncomputable def box981 : List (Fin 29) := [3,9,13,15,17,20,25]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(2146,box14),(261,box17),(232,box16),(348,box965),(232,box966),(29,box967),(58,box968),(29,box969),(2755,box964),(754,box970),(174,box971),(1305,box972),(348,box973),(145,box974),(696,box975),(87,box976),(464,box977),(377,box978),(116,box979),(116,box980),(261,box981)] [] 2639
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box982 : List (Fin 29) := [2,6,9,11,15,19,28]
private noncomputable def pos156 := box982 :: pos154
private noncomputable def neg156 := box982 :: seedNeg
private noncomputable def mask156 := fullMask 1 box982 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box982 ||| a) eq154
private noncomputable def box983 : List (Fin 29) := [3,8,12,14,18,23,24]
private noncomputable def box984 : List (Fin 29) := [1,7,10,14,18,24,27]
private noncomputable def box985 : List (Fin 29) := [4,7,13,14,18,21,24]
private noncomputable def box986 : List (Fin 29) := [1,5,11,13,21,24,27]
private noncomputable def box987 : List (Fin 29) := [3,5,13,15,21,23,24]
private noncomputable def box988 : List (Fin 29) := [1,3,13,16,21,24,27]
private noncomputable def box989 : List (Fin 29) := [3,7,12,16,21,22,23]
private noncomputable def box990 : List (Fin 29) := [3,5,10,12,21,22,27]
private noncomputable def box991 : List (Fin 29) := [4,9,10,14,16,23,25]
private noncomputable def box992 : List (Fin 29) := [3,8,10,14,16,21,27]
private noncomputable def box993 : List (Fin 29) := [3,5,13,14,17,23,26]
private noncomputable def box994 : List (Fin 29) := [3,10,12,16,17,21,24]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(406,box16),(609,box17),(812,box982),(145,box983),(116,box984),(87,box985),(116,box986),(290,box14),(87,box987),(87,box988),(116,box974),(29,box989),(58,box990),(116,box991),(29,box992),(145,box993),(58,box222),(58,box994)] [] 812
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box995 : List (Fin 29) := [2,5,12,13,18,21,23]
private noncomputable def pos158 := box995 :: pos156
private noncomputable def neg158 := box995 :: seedNeg
private noncomputable def mask158 := fullMask 1 box995 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box995 ||| a) eq156
private noncomputable def box996 : List (Fin 29) := [2,6,10,11,17,25,28]
private noncomputable def box997 : List (Fin 29) := [2,9,10,15,16,21,28]
private noncomputable def box998 : List (Fin 29) := [3,6,10,14,16,21,28]
private noncomputable def box999 : List (Fin 29) := [6,7,9,11,16,23,27]
private noncomputable def box1000 : List (Fin 29) := [6,9,11,14,16,20,24]
private noncomputable def box1001 : List (Fin 29) := [3,7,9,14,17,20,28]
private noncomputable def box1002 : List (Fin 29) := [3,6,9,11,17,24,28]
private noncomputable def box1003 : List (Fin 29) := [3,7,9,12,16,24,27]
private noncomputable def box1004 : List (Fin 29) := [2,4,10,15,19,23,27]
private noncomputable def box1005 : List (Fin 29) := [2,4,9,11,19,27,28]
private noncomputable def box1006 : List (Fin 29) := [1,4,10,13,20,24,28]
private noncomputable def box1007 : List (Fin 29) := [1,9,10,14,15,26,28]
private noncomputable def box1008 : List (Fin 29) := [1,6,10,15,19,24,26]
private noncomputable def box1009 : List (Fin 29) := [3,9,10,14,15,24,26]
private noncomputable def box1010 : List (Fin 29) := [1,7,11,14,17,24,27]
private noncomputable def box1011 : List (Fin 29) := [1,6,9,16,17,24,28]
private noncomputable def box1012 : List (Fin 29) := [4,7,11,15,16,19,27]
private noncomputable def box1013 : List (Fin 29) := [3,6,11,14,16,23,26]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(6902,box14),(8497,box17),(6264,box16),(1160,box996),(1508,box997),(9599,box995),(3306,box998),(87,box999),(986,box1000),(2146,box1001),(1769,box1002),(4814,box1003),(1740,box1004),(406,box1005),(2784,box1006),(609,box1007),(2929,box1008),(377,box1009),(116,box1010),(725,box1011),(986,box1012),(2001,box1013)] [] 14413
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1014 : List (Fin 29) := [1,3,5,11,23,24,28]
private noncomputable def pos160 := box1014 :: pos158
private noncomputable def neg160 := box1014 :: seedNeg
private noncomputable def mask160 := fullMask 1 box1014 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box1014 ||| a) eq158
private noncomputable def box1015 : List (Fin 29) := [4,7,10,13,16,21,26]
private noncomputable def box1016 : List (Fin 29) := [4,9,12,14,16,18,26]
private noncomputable def box1017 : List (Fin 29) := [4,7,12,14,18,20,24]
private noncomputable def box1018 : List (Fin 29) := [2,9,13,14,16,20,27]
private noncomputable def box1019 : List (Fin 29) := [2,6,10,15,19,23,25]
private noncomputable def box1020 : List (Fin 29) := [3,8,10,14,18,21,25]
private noncomputable def box1021 : List (Fin 29) := [3,6,9,14,18,21,27]
private noncomputable def box1022 : List (Fin 29) := [3,6,10,14,18,20,27]
private noncomputable def box1023 : List (Fin 29) := [3,6,13,15,17,21,25]
private noncomputable def box1024 : List (Fin 29) := [1,7,10,15,18,21,28]
private noncomputable def box1025 : List (Fin 29) := [2,7,9,14,18,22,27]
private noncomputable def box1026 : List (Fin 29) := [2,6,12,15,18,21,26]
private noncomputable def box1027 : List (Fin 29) := [2,6,10,14,18,22,27]
private noncomputable def box1028 : List (Fin 29) := [2,7,10,15,17,21,27]
private noncomputable def box1029 : List (Fin 29) := [5,8,9,14,16,19,27]
private noncomputable def box1030 : List (Fin 29) := [4,7,10,15,17,20,25]
private noncomputable def box1031 : List (Fin 29) := [4,6,9,13,16,21,28]
private noncomputable def box1032 : List (Fin 29) := [2,6,9,15,16,23,28]
private noncomputable def box1033 : List (Fin 29) := [2,6,9,13,17,24,27]
private noncomputable def box1034 : List (Fin 29) := [5,9,10,14,18,21,23]
private noncomputable def box1035 : List (Fin 29) := [6,8,13,14,16,19,24]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(1769,box1014),(1160,box14),(638,box15),(174,box16),(145,box1015),(638,box17),(522,box1016),(87,box1017),(261,box1018),(145,box1019),(145,box1020),(261,box1021),(29,box1022),(29,box1023),(87,box1024),(348,box1025),(290,box1026),(87,box1027),(812,box1028),(87,box1029),(580,box1030),(261,box1031),(116,box1032),(174,box1033),(203,box1034),(203,box1035)] [] 2233
private theorem checked161 : leaf161.checkCount tally 6 376740 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box1036 : List (Fin 29) := [1,9,11,14,18,20,27]
private noncomputable def box1037 : List (Fin 29) := [1,9,11,13,18,21,27]
private noncomputable def box1038 : List (Fin 29) := [1,9,10,15,20,23,24]
private noncomputable def box1039 : List (Fin 29) := [3,4,12,16,19,21,25]
private noncomputable def box1040 : List (Fin 29) := [3,4,14,15,19,21,25]
private noncomputable def box1041 : List (Fin 29) := [5,7,10,13,16,22,24]
private noncomputable def box1042 : List (Fin 29) := [5,8,11,13,15,22,24]
private noncomputable def box1043 : List (Fin 29) := [1,3,10,15,19,24,28]
private noncomputable def box1044 : List (Fin 29) := [3,6,8,12,14,25,28]
private noncomputable def box1045 : List (Fin 29) := [2,7,10,13,18,23,25]
private noncomputable def box1046 : List (Fin 29) := [3,7,11,14,17,18,27]
private noncomputable def box1047 : List (Fin 29) := [3,10,12,15,18,19,23]
private noncomputable def box1048 : List (Fin 29) := [2,6,11,15,17,23,25]
private noncomputable def box1049 : List (Fin 29) := [1,7,11,14,20,21,26]
private noncomputable def box1050 : List (Fin 29) := [4,6,9,14,16,21,26]
private noncomputable def box1051 : List (Fin 29) := [2,6,10,14,16,21,28]
private noncomputable def box1052 : List (Fin 29) := [1,6,12,15,19,21,26]
private noncomputable def box1053 : List (Fin 29) := [2,5,9,14,16,24,27]
private noncomputable def box1054 : List (Fin 29) := [3,5,9,12,17,24,26]
private noncomputable def box1055 : List (Fin 29) := [1,5,9,12,19,24,28]
private noncomputable def box1056 : List (Fin 29) := [1,5,9,13,19,23,28]
private noncomputable def box1057 : List (Fin 29) := [3,6,9,11,16,24,27]
private noncomputable def box1058 : List (Fin 29) := [3,6,9,13,15,23,27]
private noncomputable def box1059 : List (Fin 29) := [3,7,10,12,16,21,27]
private noncomputable def box1060 : List (Fin 29) := [1,6,11,12,19,23,27]
private noncomputable def leaf162 : SignCertificate.Tree 29 := .leaf [(29,box1036),(580,box1037),(667,box1038),(3190,box17),(812,box1039),(203,box1040),(551,box1041),(522,box1042),(522,box1043),(551,box1044),(1682,box1045),(696,box1046),(348,box1047),(87,box1048),(928,box16),(232,box1049),(58,box1050),(1856,box1051),(348,box1052),(145,box15),(638,box1053),(290,box1054),(1044,box1055),(290,box1056),(29,box1057),(638,box1058),(174,box1059),(551,box1060)] [] 4263
private theorem checked162 : leaf162.checkCount tally 6 376740 mask160 pos160 seedNeg := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf162 thresholdOK eq160 checked162
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 seedNeg := SignCertificate.splitExcludes box1014 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 seedNeg := SignCertificate.splitExcludes box995 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 seedNeg := SignCertificate.splitExcludes box982 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 seedNeg := SignCertificate.splitExcludes box964 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box954 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box939 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.splitExcludes box930 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box924 (by decide) ok148 ok147
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box820 (by decide) ok146 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box814 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box806 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box794 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box788 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos70 seedNeg := SignCertificate.splitExcludes box779 (by decide) ok124 ok123
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 seedNeg := SignCertificate.splitExcludes box450 (by decide) ok122 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 seedNeg := SignCertificate.splitExcludes box440 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 seedNeg := SignCertificate.splitExcludes box429 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box422 (by decide) ok66 ok65
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box18 (by decide) ok64 ok1

theorem region2 : SignCertificate.Excludes 28 6 [[2,3,6,9,16,21,28],[2,4,7,11,16,20,25],[1,9,11,12,14,19,24],[1,4,9,12,17,21,24],[2,3,10,11,13,16,28],[3,6,10,13,14,19,23],[1,6,9,13,16,19,23],[0,5,9,14,19,22,26],[1,5,7,12,14,19,27],[1,2,6,10,16,23,25],[2,6,10,12,15,18,24],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,8,11,13,19,22,25],[0,6,12,16,19,20,26],[0,5,7,15,18,25,27],[0,4,8,17,20,22,26]] := ok0

end MMSConjecture.N29K7
