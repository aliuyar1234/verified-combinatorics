import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,5,11,14,19,25,26]
private noncomputable def box1 : List (Fin 29) := [3,7,10,12,13,16,24]
private noncomputable def box2 : List (Fin 29) := [0,7,10,16,18,19,27]
private noncomputable def box3 : List (Fin 29) := [1,3,6,10,14,19,28]
private noncomputable def box4 : List (Fin 29) := [0,5,7,15,18,25,27]
private noncomputable def box5 : List (Fin 29) := [1,6,9,13,16,19,23]
private noncomputable def box6 : List (Fin 29) := [0,5,9,14,19,22,26]
private noncomputable def box7 : List (Fin 29) := [1,5,7,12,14,19,27]
private noncomputable def box8 : List (Fin 29) := [1,2,6,10,16,23,25]
private noncomputable def box9 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def box10 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box11 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box12 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12]
private noncomputable def box13 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box13]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [0,5,9,14,19,22,26] [1,6,9,13,16,19,23] [0,5,7,15,18,25,27] [1,3,6,10,14,19,28] [0,7,10,16,18,19,27] [3,7,10,12,13,16,24] [0,5,11,14,19,25,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box14 : List (Fin 29) := [0,10,11,15,20,21,24]
private noncomputable def pos0 := box14 :: seedPos
private noncomputable def neg0 := box14 :: seedNeg
private noncomputable def mask0 := fullMask 1 box14 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box14 ||| a) seedEq
private noncomputable def box15 : List (Fin 29) := [2,5,7,11,15,21,25]
private noncomputable def pos1 := box15 :: seedPos
private noncomputable def neg1 := box15 :: neg0
private noncomputable def mask1 := fullMask 1 box15 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [1,9,13,14,18,24,28]
private noncomputable def box17 : List (Fin 29) := [3,8,13,16,18,19,28]
private noncomputable def box18 : List (Fin 29) := [5,9,12,14,18,19,27]
private noncomputable def box19 : List (Fin 29) := [1,6,12,16,19,24,28]
private noncomputable def box20 : List (Fin 29) := [1,9,13,17,19,23,27]
private noncomputable def box21 : List (Fin 29) := [3,8,13,17,19,23,24]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box13),(348,box15),(145,box16),(29,box17),(29,box18),(29,box19),(29,box20),(29,box21)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box22 : List (Fin 29) := [1,3,8,11,15,23,26]
private noncomputable def pos3 := box22 :: pos1
private noncomputable def neg3 := box22 :: neg0
private noncomputable def mask3 := fullMask 1 box22 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box22 ||| a) eq1
private noncomputable def box23 : List (Fin 29) := [6,7,12,14,19,21,25]
private noncomputable def box24 : List (Fin 29) := [2,5,12,14,19,23,28]
private noncomputable def box25 : List (Fin 29) := [6,7,11,14,17,19,28]
private noncomputable def box26 : List (Fin 29) := [2,6,13,16,18,21,28]
private noncomputable def box27 : List (Fin 29) := [6,10,14,15,18,19,25]
private noncomputable def box28 : List (Fin 29) := [4,7,12,17,18,21,25]
private noncomputable def box29 : List (Fin 29) := [5,7,10,16,18,22,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(174,box13),(116,box23),(29,box24),(348,box22),(29,box25),(29,box26),(29,box14),(29,box27),(29,box28),(29,box29)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box30 : List (Fin 29) := [1,2,5,12,16,23,28]
private noncomputable def pos5 := box30 :: pos3
private noncomputable def neg5 := box30 :: neg0
private noncomputable def mask5 := fullMask 1 box30 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box30 ||| a) eq3
private noncomputable def box31 : List (Fin 29) := [3,8,10,15,18,21,27]
private noncomputable def box32 : List (Fin 29) := [6,7,10,14,19,22,25]
private noncomputable def box33 : List (Fin 29) := [5,7,9,11,19,25,27]
private noncomputable def box34 : List (Fin 29) := [5,9,11,13,19,21,25]
private noncomputable def box35 : List (Fin 29) := [5,7,12,13,15,24,27]
private noncomputable def box36 : List (Fin 29) := [3,6,9,15,18,24,27]
private noncomputable def box37 : List (Fin 29) := [4,9,12,14,15,22,27]
private noncomputable def box38 : List (Fin 29) := [4,8,11,14,17,24,25]
private noncomputable def box39 : List (Fin 29) := [3,8,11,15,18,24,25]
private noncomputable def box40 : List (Fin 29) := [3,8,11,14,19,24,25]
private noncomputable def box41 : List (Fin 29) := [3,7,10,14,18,25,26]
private noncomputable def box42 : List (Fin 29) := [4,7,11,13,18,21,27]
private noncomputable def box43 : List (Fin 29) := [3,9,11,14,17,21,27]
private noncomputable def box44 : List (Fin 29) := [3,9,10,14,18,21,27]
private noncomputable def box45 : List (Fin 29) := [3,7,9,13,19,24,27]
private noncomputable def box46 : List (Fin 29) := [3,6,10,13,19,24,27]
private noncomputable def box47 : List (Fin 29) := [3,9,12,15,19,21,25]
private noncomputable def box48 : List (Fin 29) := [6,9,13,14,17,19,26]
private noncomputable def box49 : List (Fin 29) := [7,9,13,15,18,19,25]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(870,box31),(5539,box13),(8120,box30),(2436,box32),(58,box33),(2581,box14),(1131,box34),(754,box35),(2233,box36),(145,box37),(580,box38),(116,box39),(1015,box40),(1363,box41),(1856,box42),(783,box43),(580,box44),(551,box45),(290,box46),(319,box47),(1218,box48),(1102,box49)] [] 8120
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box50 : List (Fin 29) := [2,6,7,12,13,16,28]
private noncomputable def pos7 := box50 :: pos5
private noncomputable def neg7 := box50 :: neg0
private noncomputable def mask7 := fullMask 1 box50 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box50 ||| a) eq5
private noncomputable def box51 : List (Fin 29) := [5,10,14,15,18,19,25]
private noncomputable def box52 : List (Fin 29) := [3,9,11,14,18,24,25]
private noncomputable def box53 : List (Fin 29) := [3,8,10,15,19,24,25]
private noncomputable def box54 : List (Fin 29) := [3,5,11,13,19,25,27]
private noncomputable def box55 : List (Fin 29) := [3,11,14,15,18,19,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(203,box50),(319,box13),(29,box51),(58,box52),(58,box53),(87,box14),(58,box54),(29,box55)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box56 : List (Fin 29) := [1,3,7,14,18,21,25]
private noncomputable def pos9 := box56 :: pos7
private noncomputable def neg9 := box56 :: neg0
private noncomputable def mask9 := fullMask 1 box56 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box56 ||| a) eq7
private noncomputable def box57 : List (Fin 29) := [2,7,13,15,16,23,28]
private noncomputable def box58 : List (Fin 29) := [2,8,9,13,19,23,28]
private noncomputable def box59 : List (Fin 29) := [2,7,11,13,16,26,28]
private noncomputable def box60 : List (Fin 29) := [5,6,11,13,15,23,28]
private noncomputable def box61 : List (Fin 29) := [4,6,12,13,16,24,27]
private noncomputable def box62 : List (Fin 29) := [6,10,11,14,16,19,27]
private noncomputable def box63 : List (Fin 29) := [2,10,12,13,17,24,27]
private noncomputable def box64 : List (Fin 29) := [2,8,11,13,17,23,28]
private noncomputable def box65 : List (Fin 29) := [5,10,11,13,16,19,28]
private noncomputable def box66 : List (Fin 29) := [6,9,11,12,16,23,26]
private noncomputable def box67 : List (Fin 29) := [5,6,9,12,16,24,28]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(29,box57),(812,box13),(1421,box56),(116,box58),(58,box59),(232,box60),(29,box61),(203,box14),(145,box62),(377,box63),(29,box64),(145,box65),(203,box66),(406,box67)] [] 1015
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box68 : List (Fin 29) := [3,7,10,12,14,16,25]
private noncomputable def pos11 := box68 :: pos9
private noncomputable def neg11 := box68 :: neg0
private noncomputable def mask11 := fullMask 1 box68 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box68 ||| a) eq9
private noncomputable def box69 : List (Fin 29) := [1,6,11,14,21,24,28]
private noncomputable def box70 : List (Fin 29) := [2,6,9,13,19,24,28]
private noncomputable def box71 : List (Fin 29) := [2,5,12,15,18,23,28]
private noncomputable def box72 : List (Fin 29) := [2,6,10,15,19,24,27]
private noncomputable def box73 : List (Fin 29) := [1,6,12,17,19,23,28]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(319,box13),(232,box68),(29,box69),(87,box70),(29,box14),(58,box71),(58,box72),(29,box73)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box74 : List (Fin 29) := [3,4,7,9,13,19,27]
private noncomputable def pos13 := box74 :: pos11
private noncomputable def neg13 := box74 :: neg0
private noncomputable def mask13 := fullMask 1 box74 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box74 ||| a) eq11
private noncomputable def box75 : List (Fin 29) := [1,6,12,17,18,24,28]
private noncomputable def box76 : List (Fin 29) := [2,8,14,16,18,24,25]
private noncomputable def box77 : List (Fin 29) := [2,5,12,15,17,24,28]
private noncomputable def box78 : List (Fin 29) := [2,6,12,13,18,23,28]
private noncomputable def box79 : List (Fin 29) := [2,6,12,14,17,23,28]
private noncomputable def box80 : List (Fin 29) := [1,6,15,16,23,25,26]
private noncomputable def box81 : List (Fin 29) := [1,8,12,15,18,23,28]
private noncomputable def box82 : List (Fin 29) := [2,6,13,16,18,25,26]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(29,box75),(116,box13),(232,box74),(29,box76),(203,box14),(29,box77),(58,box78),(29,box79),(29,box80),(29,box81),(58,box82)] [] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box83 : List (Fin 29) := [0,8,14,15,17,20,25]
private noncomputable def pos15 := box83 :: pos13
private noncomputable def neg15 := box83 :: neg0
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [2,5,7,11,15,21,25] [1,3,8,11,15,23,26] [1,2,5,12,16,23,28] [2,6,7,12,13,16,28] [1,3,7,14,18,21,25] [3,7,10,12,14,16,25] [3,4,7,9,13,19,27] [0,8,14,15,17,20,25]
private theorem cached15 : fullMask 1 box83 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box83 ||| a) eq13).trans cached15
private noncomputable def box84 : List (Fin 29) := [1,2,9,12,16,21,28]
private noncomputable def pos16 := box84 :: pos13
private noncomputable def neg16 := box84 :: neg15
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,5,7,11,15,21,25] [1,3,8,11,15,23,26] [1,2,5,12,16,23,28] [2,6,7,12,13,16,28] [1,3,7,14,18,21,25] [3,7,10,12,14,16,25] [3,4,7,9,13,19,27] [1,2,9,12,16,21,28]
private theorem cached16 : fullMask 1 box84 ||| mask13 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box84 ||| a) eq13).trans cached16
private noncomputable def box85 : List (Fin 29) := [3,6,10,13,19,23,27]
private noncomputable def box86 : List (Fin 29) := [6,7,11,15,19,21,24]
private noncomputable def box87 : List (Fin 29) := [4,7,11,14,18,22,25]
private noncomputable def box88 : List (Fin 29) := [4,7,10,15,18,23,25]
private noncomputable def box89 : List (Fin 29) := [5,7,11,15,19,22,24]
private noncomputable def box90 : List (Fin 29) := [4,7,11,14,15,24,27]
private noncomputable def box91 : List (Fin 29) := [3,7,13,15,18,22,25]
private noncomputable def box92 : List (Fin 29) := [4,5,11,15,18,24,26]
private noncomputable def box93 : List (Fin 29) := [4,6,10,14,18,23,26]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(290,box13),(406,box84),(348,box85),(29,box86),(203,box87),(29,box88),(29,box89),(58,box90),(58,box91),(116,box83),(87,box92),(29,box93)] [] 406
private theorem checked17 : leaf17.checkCount tally 6 376740 mask13 pos13 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos13 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq13 checked17
private noncomputable def box94 : List (Fin 29) := [2,4,6,9,18,23,26]
private noncomputable def pos18 := box94 :: pos16
private noncomputable def neg18 := box94 :: neg15
private noncomputable def mask18 := fullMask 1 box94 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box94 ||| a) eq16
private noncomputable def box95 : List (Fin 29) := [1,5,13,14,19,27,28]
private noncomputable def box96 : List (Fin 29) := [1,8,12,13,22,25,27]
private noncomputable def box97 : List (Fin 29) := [1,9,12,13,18,25,28]
private noncomputable def box98 : List (Fin 29) := [3,7,11,13,16,22,28]
private noncomputable def box99 : List (Fin 29) := [4,10,12,13,16,19,28]
private noncomputable def box100 : List (Fin 29) := [1,9,12,15,18,22,28]
private noncomputable def box101 : List (Fin 29) := [1,9,13,14,19,22,28]
private noncomputable def box102 : List (Fin 29) := [4,9,11,12,16,22,27]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(609,box94),(87,box13),(319,box83),(58,box95),(29,box96),(58,box97),(203,box98),(203,box14),(29,box99),(29,box100),(29,box101),(29,box102)] [] 406
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box103 : List (Fin 29) := [2,6,9,12,14,21,24]
private noncomputable def pos20 := box103 :: pos18
private noncomputable def neg20 := box103 :: neg15
private noncomputable def mask20 := fullMask 1 box103 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box103 ||| a) eq18
private noncomputable def box104 : List (Fin 29) := [2,7,9,17,18,24,27]
private noncomputable def box105 : List (Fin 29) := [5,8,11,15,16,19,27]
private noncomputable def box106 : List (Fin 29) := [1,5,11,16,19,25,28]
private noncomputable def box107 : List (Fin 29) := [3,9,12,16,18,19,27]
private noncomputable def box108 : List (Fin 29) := [1,7,13,15,18,23,28]
private noncomputable def box109 : List (Fin 29) := [3,5,11,15,18,23,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(29,box104),(203,box13),(319,box103),(29,box105),(145,box106),(29,box107),(58,box108),(29,box109)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box110 : List (Fin 29) := [1,3,4,10,21,23,27]
private noncomputable def pos22 := box110 :: pos20
private noncomputable def neg22 := box110 :: neg15
private noncomputable def mask22 := fullMask 1 box110 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box110 ||| a) eq20
private noncomputable def box111 : List (Fin 29) := [2,7,9,12,19,25,28]
private noncomputable def box112 : List (Fin 29) := [6,9,11,13,18,19,26]
private noncomputable def box113 : List (Fin 29) := [7,9,12,16,17,19,24]
private noncomputable def box114 : List (Fin 29) := [5,9,13,14,16,19,26]
private noncomputable def box115 : List (Fin 29) := [5,7,9,13,16,21,28]
private noncomputable def box116 : List (Fin 29) := [2,6,12,15,17,22,28]
private noncomputable def box117 : List (Fin 29) := [2,7,13,15,17,22,27]
private noncomputable def box118 : List (Fin 29) := [2,7,12,16,18,23,26]
private noncomputable def box119 : List (Fin 29) := [7,11,12,13,16,19,26]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(29,box111),(638,box110),(29,box13),(377,box83),(174,box112),(87,box113),(29,box114),(87,box115),(29,box116),(29,box117),(87,box118),(87,box119)] [] 406
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box120 : List (Fin 29) := [2,4,5,7,12,25,28]
private noncomputable def pos24 := box120 :: pos22
private noncomputable def neg24 := box120 :: neg15
private noncomputable def mask24 := fullMask 1 box120 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box120 ||| a) eq22
private noncomputable def box121 : List (Fin 29) := [3,8,11,15,19,23,24]
private noncomputable def box122 : List (Fin 29) := [2,10,13,16,19,23,24]
private noncomputable def box123 : List (Fin 29) := [1,9,14,16,18,22,27]
private noncomputable def box124 : List (Fin 29) := [3,9,13,15,17,19,27]
private noncomputable def box125 : List (Fin 29) := [3,11,13,14,18,22,24]
private noncomputable def box126 : List (Fin 29) := [5,6,11,16,19,22,24]
private noncomputable def box127 : List (Fin 29) := [1,6,12,15,19,23,28]
private noncomputable def box128 : List (Fin 29) := [6,10,12,15,17,19,24]
private noncomputable def box129 : List (Fin 29) := [1,8,13,16,18,23,27]
private noncomputable def box130 : List (Fin 29) := [3,8,11,17,18,23,24]
private noncomputable def box131 : List (Fin 29) := [7,9,13,17,18,19,23]
private noncomputable def box132 : List (Fin 29) := [1,9,11,16,19,23,27]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(3219,box120),(1682,box13),(522,box121),(29,box122),(435,box123),(290,box124),(1334,box14),(2407,box83),(1508,box85),(812,box125),(58,box126),(29,box127),(377,box128),(203,box129),(116,box130),(29,box131),(812,box132)] [(406,box0)] 3248
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box133 : List (Fin 29) := [3,5,7,11,14,19,27]
private noncomputable def pos26 := box133 :: pos24
private noncomputable def neg26 := box133 :: neg15
private noncomputable def mask26 := fullMask 1 box133 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box133 ||| a) eq24
private noncomputable def box134 : List (Fin 29) := [4,6,10,15,18,24,25]
private noncomputable def box135 : List (Fin 29) := [2,9,10,13,16,24,28]
private noncomputable def box136 : List (Fin 29) := [2,8,12,16,18,23,25]
private noncomputable def box137 : List (Fin 29) := [1,6,10,13,21,25,28]
private noncomputable def box138 : List (Fin 29) := [1,9,10,13,22,23,28]
private noncomputable def box139 : List (Fin 29) := [1,6,9,13,23,25,28]
private noncomputable def box140 : List (Fin 29) := [2,6,12,15,22,24,25]
private noncomputable def box141 : List (Fin 29) := [1,6,13,16,18,23,28]
private noncomputable def box142 : List (Fin 29) := [2,6,11,13,18,23,28]
private noncomputable def box143 : List (Fin 29) := [2,6,13,15,18,24,26]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(1566,box13),(174,box134),(1682,box133),(580,box135),(261,box83),(609,box136),(203,box137),(58,box138),(145,box139),(580,box14),(232,box140),(435,box141),(145,box142),(58,box143)] [] 1624
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box144 : List (Fin 29) := [3,6,10,12,15,18,23]
private noncomputable def pos28 := box144 :: pos26
private noncomputable def neg28 := box144 :: neg15
private noncomputable def mask28 := fullMask 1 box144 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box144 ||| a) eq26
private noncomputable def box145 : List (Fin 29) := [1,6,11,13,19,26,28]
private noncomputable def box146 : List (Fin 29) := [2,6,9,13,22,24,27]
private noncomputable def box147 : List (Fin 29) := [2,7,9,15,16,25,28]
private noncomputable def box148 : List (Fin 29) := [2,5,11,13,18,24,28]
private noncomputable def box149 : List (Fin 29) := [1,5,11,14,21,24,28]
private noncomputable def box150 : List (Fin 29) := [2,5,9,14,21,25,27]
private noncomputable def box151 : List (Fin 29) := [1,7,9,16,21,25,27]
private noncomputable def box152 : List (Fin 29) := [1,7,12,15,19,24,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(58,box145),(232,box144),(58,box83),(174,box13),(29,box146),(29,box147),(58,box148),(58,box149),(87,box150),(29,box151),(29,box152)] [] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box153 : List (Fin 29) := [2,5,9,13,14,18,27]
private noncomputable def pos30 := box153 :: pos28
private noncomputable def neg30 := box153 :: neg15
private noncomputable def mask30 := fullMask 1 box153 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box153 ||| a) eq28
private noncomputable def box154 : List (Fin 29) := [1,6,10,15,19,24,28]
private noncomputable def box155 : List (Fin 29) := [5,7,12,15,16,21,25]
private noncomputable def box156 : List (Fin 29) := [3,6,11,16,19,22,25]
private noncomputable def box157 : List (Fin 29) := [3,7,10,15,20,22,25]
private noncomputable def box158 : List (Fin 29) := [1,7,11,12,22,24,28]
private noncomputable def box159 : List (Fin 29) := [1,7,10,12,21,25,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(29,box154),(203,box13),(29,box155),(261,box153),(116,box156),(29,box157),(87,box158),(29,box159),(58,box14)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box160 : List (Fin 29) := [1,3,7,13,18,23,27]
private noncomputable def pos32 := box160 :: pos30
private noncomputable def neg32 := box160 :: neg15
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [2,4,6,9,18,23,26] [2,6,9,12,14,21,24] [1,3,4,10,21,23,27] [2,4,5,7,12,25,28] [3,5,7,11,14,19,27] [3,6,10,12,15,18,23] [2,5,9,13,14,18,27] [1,3,7,13,18,23,27]
private theorem cached32 : fullMask 1 box160 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box160 ||| a) eq30).trans cached32
private noncomputable def box161 : List (Fin 29) := [2,5,10,14,17,25,28]
private noncomputable def box162 : List (Fin 29) := [5,9,11,14,16,20,25]
private noncomputable def box163 : List (Fin 29) := [5,10,11,12,16,24,25]
private noncomputable def box164 : List (Fin 29) := [5,6,10,12,18,24,26]
private noncomputable def box165 : List (Fin 29) := [5,6,10,12,16,22,28]
private noncomputable def box166 : List (Fin 29) := [2,10,12,15,19,21,25]
private noncomputable def box167 : List (Fin 29) := [2,6,9,12,19,25,28]
private noncomputable def box168 : List (Fin 29) := [2,6,11,15,19,24,26]
private noncomputable def box169 : List (Fin 29) := [5,9,11,15,16,19,26]
private noncomputable def box170 : List (Fin 29) := [5,6,10,16,19,21,25]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(145,box161),(1914,box83),(2813,box13),(7047,box160),(638,box162),(493,box163),(174,box164),(1856,box14),(2059,box165),(174,box166),(1972,box167),(174,box168),(1711,box169),(493,box170)] [(957,box4),(522,box2)] 4872
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box171 : List (Fin 29) := [1,9,11,13,15,18,23]
private noncomputable def pos34 := box171 :: pos32
private noncomputable def neg34 := box171 :: neg15
private noncomputable def mask34 := fullMask 1 box171 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box171 ||| a) eq32
private noncomputable def box172 : List (Fin 29) := [2,6,9,14,19,25,27]
private noncomputable def box173 : List (Fin 29) := [2,6,10,12,19,24,28]
private noncomputable def box174 : List (Fin 29) := [2,5,7,13,21,26,28]
private noncomputable def box175 : List (Fin 29) := [3,6,7,12,20,25,28]
private noncomputable def box176 : List (Fin 29) := [3,5,10,12,18,24,28]
private noncomputable def box177 : List (Fin 29) := [3,5,7,16,21,25,27]
private noncomputable def box178 : List (Fin 29) := [4,6,12,14,16,21,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(29,box172),(87,box173),(203,box13),(261,box171),(29,box174),(58,box175),(29,box176),(116,box177),(29,box178)] [] 203
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box179 : List (Fin 29) := [1,4,7,10,16,23,28]
private noncomputable def pos36 := box179 :: pos34
private noncomputable def neg36 := box179 :: neg15
private noncomputable def mask36 := fullMask 1 box179 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box179 ||| a) eq34
private noncomputable def box180 : List (Fin 29) := [3,9,12,14,17,21,25]
private noncomputable def box181 : List (Fin 29) := [3,9,12,13,18,22,25]
private noncomputable def box182 : List (Fin 29) := [3,8,11,15,18,21,25]
private noncomputable def box183 : List (Fin 29) := [2,6,12,14,19,24,26]
private noncomputable def box184 : List (Fin 29) := [3,6,9,13,19,23,27]
private noncomputable def box185 : List (Fin 29) := [3,6,11,13,18,22,27]
private noncomputable def box186 : List (Fin 29) := [2,9,11,13,21,24,25]
private noncomputable def box187 : List (Fin 29) := [5,6,11,15,19,21,24]
private noncomputable def box188 : List (Fin 29) := [2,9,12,13,19,21,27]
private noncomputable def box189 : List (Fin 29) := [2,5,11,15,18,24,27]
private noncomputable def box190 : List (Fin 29) := [3,6,12,14,19,21,26]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(116,box13),(203,box179),(29,box180),(29,box181),(29,box182),(58,box183),(87,box83),(29,box184),(58,box185),(29,box186),(29,box187),(58,box188),(58,box189),(29,box190)] [] 203
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box191 : List (Fin 29) := [2,5,9,14,16,19,25]
private noncomputable def pos38 := box191 :: pos36
private noncomputable def neg38 := box191 :: neg15
private noncomputable def mask38 := fullMask 1 box191 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box191 ||| a) eq36
private noncomputable def box192 : List (Fin 29) := [1,6,12,13,21,23,28]
private noncomputable def box193 : List (Fin 29) := [1,10,11,13,22,23,27]
private noncomputable def box194 : List (Fin 29) := [3,7,11,13,15,23,28]
private noncomputable def box195 : List (Fin 29) := [1,6,11,15,18,24,28]
private noncomputable def box196 : List (Fin 29) := [1,6,12,15,18,23,28]
private noncomputable def box197 : List (Fin 29) := [3,6,10,12,18,24,27]
private noncomputable def box198 : List (Fin 29) := [5,6,10,12,18,21,27]
private noncomputable def box199 : List (Fin 29) := [4,6,11,13,15,24,27]
private noncomputable def box200 : List (Fin 29) := [1,7,11,13,20,26,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(145,box14),(638,box13),(609,box191),(174,box192),(29,box193),(261,box194),(87,box195),(87,box196),(348,box197),(58,box198),(29,box199),(58,box200)] [] 609
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box201 : List (Fin 29) := [5,7,10,11,14,16,23]
private noncomputable def pos40 := box201 :: pos38
private noncomputable def neg40 := box201 :: neg15
private noncomputable def mask40 := fullMask 1 box201 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box201 ||| a) eq38
private noncomputable def box202 : List (Fin 29) := [2,3,10,13,21,27,28]
private noncomputable def box203 : List (Fin 29) := [2,3,13,15,21,25,27]
private noncomputable def box204 : List (Fin 29) := [1,3,13,18,19,25,28]
private noncomputable def box205 : List (Fin 29) := [1,6,12,15,19,24,27]
private noncomputable def box206 : List (Fin 29) := [2,6,9,15,18,24,27]
private noncomputable def box207 : List (Fin 29) := [2,6,9,13,19,23,28]
private noncomputable def box208 : List (Fin 29) := [2,6,9,12,21,25,27]
private noncomputable def box209 : List (Fin 29) := [1,3,9,20,21,25,28]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(232,box201),(203,box13),(29,box202),(29,box203),(116,box204),(29,box205),(87,box206),(29,box207),(29,box208),(29,box14),(29,box209)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box210 : List (Fin 29) := [3,5,9,11,13,24,25]
private noncomputable def pos42 := box210 :: pos40
private noncomputable def neg42 := box210 :: neg15
private noncomputable def mask42 := fullMask 1 box210 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box210 ||| a) eq40
private noncomputable def box211 : List (Fin 29) := [2,10,15,16,18,22,23]
private noncomputable def box212 : List (Fin 29) := [1,7,10,16,19,23,27]
private noncomputable def box213 : List (Fin 29) := [1,7,10,14,18,23,28]
private noncomputable def box214 : List (Fin 29) := [3,7,12,15,16,21,26]
private noncomputable def box215 : List (Fin 29) := [2,6,12,15,19,21,26]
private noncomputable def box216 : List (Fin 29) := [2,6,11,15,19,21,27]
private noncomputable def box217 : List (Fin 29) := [1,7,12,16,18,22,27]
private noncomputable def box218 : List (Fin 29) := [2,8,10,14,16,22,28]
private noncomputable def box219 : List (Fin 29) := [1,6,15,16,18,22,27]
private noncomputable def box220 : List (Fin 29) := [2,7,15,16,19,21,24]
private noncomputable def box221 : List (Fin 29) := [1,4,10,16,21,23,28]
private noncomputable def box222 : List (Fin 29) := [4,6,12,14,16,19,28]
private noncomputable def box223 : List (Fin 29) := [2,6,12,13,16,23,28]
private noncomputable def box224 : List (Fin 29) := [2,6,11,16,18,21,27]
private noncomputable def box225 : List (Fin 29) := [2,5,14,16,18,21,27]
private noncomputable def box226 : List (Fin 29) := [1,5,10,16,19,23,28]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(3596,box210),(3219,box13),(87,box211),(638,box212),(2407,box213),(261,box214),(203,box215),(2059,box216),(290,box217),(174,box218),(87,box219),(841,box83),(261,box220),(87,box221),(551,box222),(290,box223),(667,box224),(116,box225),(348,box226)] [(203,box0)] 3857
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box227 : List (Fin 29) := [1,2,6,11,22,24,28]
private noncomputable def pos44 := box227 :: pos42
private noncomputable def neg44 := box227 :: neg15
private noncomputable def mask44 := fullMask 1 box227 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box227 ||| a) eq42
private noncomputable def box228 : List (Fin 29) := [5,9,12,15,17,19,23]
private noncomputable def box229 : List (Fin 29) := [5,7,12,13,15,21,26]
private noncomputable def box230 : List (Fin 29) := [3,5,12,15,18,23,25]
private noncomputable def box231 : List (Fin 29) := [3,6,10,15,18,21,26]
private noncomputable def box232 : List (Fin 29) := [3,7,12,13,16,21,27]
private noncomputable def box233 : List (Fin 29) := [3,7,10,13,17,21,27]
private noncomputable def box234 : List (Fin 29) := [5,8,12,14,16,19,25]
private noncomputable def box235 : List (Fin 29) := [4,9,10,14,16,19,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(203,box227),(58,box83),(145,box13),(29,box228),(29,box229),(29,box230),(29,box231),(29,box232),(116,box233),(116,box234),(58,box235)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box236 : List (Fin 29) := [0,1,5,13,23,26,28]
private noncomputable def pos46 := box236 :: pos44
private noncomputable def neg46 := box236 :: neg15
private noncomputable def mask46 := fullMask 1 box236 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box236 ||| a) eq44
private noncomputable def box237 : List (Fin 29) := [3,6,11,15,17,22,25]
private noncomputable def box238 : List (Fin 29) := [2,9,10,14,16,22,27]
private noncomputable def box239 : List (Fin 29) := [2,6,12,15,18,20,27]
private noncomputable def box240 : List (Fin 29) := [4,7,9,14,18,22,24]
private noncomputable def box241 : List (Fin 29) := [4,9,11,12,18,19,26]
private noncomputable def box242 : List (Fin 29) := [6,8,10,12,16,19,27]
private noncomputable def box243 : List (Fin 29) := [5,8,11,14,16,19,25]
private noncomputable def box244 : List (Fin 29) := [2,7,10,15,19,20,27]
private noncomputable def box245 : List (Fin 29) := [4,6,10,12,15,24,27]
private noncomputable def box246 : List (Fin 29) := [2,6,9,12,19,25,27]
private noncomputable def box247 : List (Fin 29) := [3,6,10,15,18,22,25]
private noncomputable def box248 : List (Fin 29) := [3,7,11,14,19,20,25]
private noncomputable def box249 : List (Fin 29) := [4,6,11,14,18,21,24]
private noncomputable def box250 : List (Fin 29) := [3,6,12,15,18,21,24]
private noncomputable def box251 : List (Fin 29) := [3,7,11,15,18,21,24]
private noncomputable def box252 : List (Fin 29) := [3,7,10,16,18,21,24]
private noncomputable def box253 : List (Fin 29) := [2,9,12,14,18,19,27]
private noncomputable def box254 : List (Fin 29) := [2,9,11,14,19,22,24]
private noncomputable def box255 : List (Fin 29) := [4,7,10,15,17,21,24]
private noncomputable def box256 : List (Fin 29) := [4,9,10,12,17,21,25]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(1421,box236),(232,box237),(377,box238),(290,box239),(58,box83),(29,box240),(580,box13),(58,box241),(145,box242),(638,box243),(29,box244),(29,box245),(406,box246),(29,box247),(464,box248),(174,box249),(116,box250),(319,box251),(261,box252),(145,box253),(174,box254),(319,box255),(232,box256)] [(638,box0)] 1421
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box257 : List (Fin 29) := [1,9,10,13,16,19,27]
private noncomputable def pos48 := box257 :: pos46
private noncomputable def neg48 := box257 :: neg15
private noncomputable def mask48 : Nat := unionDigits% 29 1 1 mask32 [1,9,11,13,15,18,23] [1,4,7,10,16,23,28] [2,5,9,14,16,19,25] [5,7,10,11,14,16,23] [3,5,9,11,13,24,25] [1,2,6,11,22,24,28] [0,1,5,13,23,26,28] [1,9,10,13,16,19,27]
private theorem cached48 : fullMask 1 box257 ||| mask46 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box257 ||| a) eq46).trans cached48
private noncomputable def box258 : List (Fin 29) := [5,7,12,14,15,23,24]
private noncomputable def box259 : List (Fin 29) := [2,6,12,13,15,23,28]
private noncomputable def box260 : List (Fin 29) := [2,5,7,13,20,24,28]
private noncomputable def box261 : List (Fin 29) := [3,6,11,14,18,21,25]
private noncomputable def box262 : List (Fin 29) := [5,7,11,14,15,21,25]
private noncomputable def box263 : List (Fin 29) := [3,5,10,15,18,24,25]
private noncomputable def box264 : List (Fin 29) := [2,5,11,14,16,23,28]
private noncomputable def box265 : List (Fin 29) := [2,5,10,11,21,23,28]
private noncomputable def box266 : List (Fin 29) := [3,6,10,11,16,23,28]
private noncomputable def box267 : List (Fin 29) := [1,3,10,15,23,24,28]
private noncomputable def box268 : List (Fin 29) := [1,6,9,15,20,23,27]
private noncomputable def box269 : List (Fin 29) := [2,6,11,12,18,23,27]
private noncomputable def box270 : List (Fin 29) := [1,5,12,15,18,24,27]
private noncomputable def box271 : List (Fin 29) := [2,6,9,11,18,24,28]
private noncomputable def box272 : List (Fin 29) := [3,5,9,12,18,22,28]
private noncomputable def box273 : List (Fin 29) := [3,5,7,12,19,24,28]
private noncomputable def box274 : List (Fin 29) := [2,6,9,14,15,25,28]
private noncomputable def box275 : List (Fin 29) := [3,7,12,15,16,23,24]
private noncomputable def box276 : List (Fin 29) := [2,6,12,14,18,23,25]
private noncomputable def box277 : List (Fin 29) := [2,7,11,15,18,21,25]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(1015,box13),(87,box258),(58,box259),(754,box257),(203,box260),(377,box261),(174,box262),(29,box263),(58,box264),(87,box265),(29,box266),(116,box267),(58,box268),(116,box269),(87,box270),(58,box271),(29,box272),(261,box273),(116,box274),(174,box275),(203,box276),(116,box277)] [] 1015
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box278 : List (Fin 29) := [1,7,9,12,16,24,28]
private noncomputable def pos50 := box278 :: pos48
private noncomputable def neg50 := box278 :: neg15
private noncomputable def mask50 := fullMask 1 box278 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box278 ||| a) eq48
private noncomputable def box279 : List (Fin 29) := [3,5,7,14,19,23,27]
private noncomputable def box280 : List (Fin 29) := [3,5,11,15,18,21,25]
private noncomputable def box281 : List (Fin 29) := [2,4,10,15,18,23,27]
private noncomputable def box282 : List (Fin 29) := [2,6,10,12,18,23,27]
private noncomputable def box283 : List (Fin 29) := [1,5,13,14,19,21,28]
private noncomputable def box284 : List (Fin 29) := [5,8,10,14,15,19,26]
private noncomputable def box285 : List (Fin 29) := [3,6,11,13,16,21,27]
private noncomputable def box286 : List (Fin 29) := [2,6,10,14,20,22,25]
private noncomputable def box287 : List (Fin 29) := [2,5,11,13,19,22,27]
private noncomputable def box288 : List (Fin 29) := [2,6,10,13,19,23,26]
private noncomputable def box289 : List (Fin 29) := [3,6,11,13,18,21,25]
private noncomputable def box290 : List (Fin 29) := [3,5,10,15,19,23,24]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(145,box13),(29,box279),(29,box280),(58,box281),(29,box282),(29,box283),(174,box278),(29,box284),(58,box83),(29,box285),(29,box286),(58,box287),(29,box288),(87,box289),(29,box290)] [] 203
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box291 : List (Fin 29) := [1,6,9,15,17,21,28]
private noncomputable def box292 : List (Fin 29) := [1,5,11,13,15,26,28]
private noncomputable def box293 : List (Fin 29) := [2,6,7,18,19,21,24]
private noncomputable def box294 : List (Fin 29) := [0,6,9,15,22,23,27]
private noncomputable def box295 : List (Fin 29) := [0,5,12,14,18,25,28]
private noncomputable def box296 : List (Fin 29) := [1,4,12,16,17,23,25]
private noncomputable def box297 : List (Fin 29) := [2,4,13,14,17,21,25]
private noncomputable def box298 : List (Fin 29) := [7,9,12,13,15,18,20]
private noncomputable def box299 : List (Fin 29) := [7,8,10,11,12,18,28]
private noncomputable def box300 : List (Fin 29) := [5,7,9,10,16,19,26]
private noncomputable def box301 : List (Fin 29) := [5,7,8,10,17,19,26]
private noncomputable def box302 : List (Fin 29) := [3,5,8,10,19,20,28]
private noncomputable def box303 : List (Fin 29) := [0,3,12,16,20,24,27]
private noncomputable def box304 : List (Fin 29) := [1,3,11,14,21,24,26]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(29,box291),(87,box292),(145,box293),(261,box294),(29,box295),(174,box296),(261,box297),(29,box298),(87,box299),(116,box300),(58,box301),(174,box302),(116,box303),(116,box304)] [] 406
private theorem checked52 : leaf52.checkCount tally 6 376740 mask50 pos50 neg15 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq50 checked52
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg15 := SignCertificate.splitExcludes box278 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg15 := SignCertificate.splitExcludes box257 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg15 := SignCertificate.splitExcludes box236 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg15 := SignCertificate.splitExcludes box227 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg15 := SignCertificate.splitExcludes box210 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg15 := SignCertificate.splitExcludes box201 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg15 := SignCertificate.splitExcludes box191 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg15 := SignCertificate.splitExcludes box179 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg15 := SignCertificate.splitExcludes box171 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg15 := SignCertificate.splitExcludes box160 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg15 := SignCertificate.splitExcludes box153 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg15 := SignCertificate.splitExcludes box144 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg15 := SignCertificate.splitExcludes box133 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg15 := SignCertificate.splitExcludes box120 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg15 := SignCertificate.splitExcludes box110 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg15 := SignCertificate.splitExcludes box103 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg15 := SignCertificate.splitExcludes box94 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.splitExcludes box84 (by decide) ok18 ok17
private noncomputable def box305 : List (Fin 29) := [1,2,9,13,18,19,28]
private noncomputable def pos53 := box305 :: pos15
private noncomputable def neg53 := box305 :: neg0
private noncomputable def mask53 := fullMask 1 box305 ||| mask15
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box305 ||| a) eq15
private noncomputable def box306 : List (Fin 29) := [4,6,10,15,19,21,26]
private noncomputable def box307 : List (Fin 29) := [5,6,11,14,15,24,27]
private noncomputable def box308 : List (Fin 29) := [3,6,12,14,17,24,26]
private noncomputable def box309 : List (Fin 29) := [5,7,11,14,15,24,26]
private noncomputable def box310 : List (Fin 29) := [3,6,11,15,19,24,25]
private noncomputable def box311 : List (Fin 29) := [3,7,10,15,16,23,27]
private noncomputable def box312 : List (Fin 29) := [3,6,11,14,21,24,25]
private noncomputable def box313 : List (Fin 29) := [3,6,10,12,18,25,27]
private noncomputable def box314 : List (Fin 29) := [3,6,8,12,21,25,27]
private noncomputable def box315 : List (Fin 29) := [5,7,12,14,16,23,25]
private noncomputable def box316 : List (Fin 29) := [5,7,12,15,18,21,24]
private noncomputable def box317 : List (Fin 29) := [5,8,11,14,16,22,25]
private noncomputable def box318 : List (Fin 29) := [3,6,10,14,17,23,27]
private noncomputable def box319 : List (Fin 29) := [3,6,10,15,19,21,27]
private noncomputable def box320 : List (Fin 29) := [5,6,11,15,16,21,27]
private noncomputable def box321 : List (Fin 29) := [6,7,12,14,16,22,25]
private noncomputable def box322 : List (Fin 29) := [4,7,11,14,16,22,26]
private noncomputable def box323 : List (Fin 29) := [5,7,10,12,16,23,27]
private noncomputable def box324 : List (Fin 29) := [4,7,10,15,16,21,27]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(29,box306),(2378,box13),(2639,box305),(406,box307),(116,box308),(58,box309),(348,box310),(667,box311),(667,box14),(899,box312),(261,box313),(174,box314),(754,box315),(145,box316),(87,box317),(145,box318),(29,box319),(116,box320),(116,box321),(58,box322),(1073,box323),(174,box324)] [(406,box2)] 2639
private theorem checked54 : leaf54.checkCount tally 6 376740 mask15 pos15 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos15 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq15 checked54
private noncomputable def box325 : List (Fin 29) := [2,5,9,13,16,19,24]
private noncomputable def pos55 := box325 :: pos53
private noncomputable def neg55 := box325 :: neg0
private noncomputable def mask55 := fullMask 1 box325 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box325 ||| a) eq53
private noncomputable def box326 : List (Fin 29) := [1,6,12,14,21,26,27]
private noncomputable def box327 : List (Fin 29) := [1,7,12,14,17,26,28]
private noncomputable def box328 : List (Fin 29) := [3,7,11,12,15,25,28]
private noncomputable def box329 : List (Fin 29) := [1,8,11,15,21,23,27]
private noncomputable def box330 : List (Fin 29) := [4,7,11,13,15,23,27]
private noncomputable def box331 : List (Fin 29) := [1,7,11,15,19,23,28]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(29,box326),(232,box13),(319,box325),(58,box327),(29,box100),(87,box328),(29,box329),(29,box14),(29,box330),(29,box331)] [(29,box83)] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box332 : List (Fin 29) := [0,2,12,15,22,24,26]
private noncomputable def pos57 := box332 :: pos55
private noncomputable def neg57 := box332 :: neg0
private noncomputable def mask57 := fullMask 1 box332 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box332 ||| a) eq55
private noncomputable def box333 : List (Fin 29) := [1,7,11,14,16,19,25]
private noncomputable def pos58 := box333 :: pos55
private noncomputable def neg58 := box333 :: neg57
private noncomputable def mask58 := fullMask 1 box333 ||| mask55
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box333 ||| a) eq55
private noncomputable def box334 : List (Fin 29) := [3,6,9,13,17,23,28]
private noncomputable def box335 : List (Fin 29) := [3,5,10,12,21,24,27]
private noncomputable def box336 : List (Fin 29) := [4,8,9,12,15,23,28]
private noncomputable def box337 : List (Fin 29) := [5,8,10,14,15,21,27]
private noncomputable def box338 : List (Fin 29) := [2,5,10,13,18,25,28]
private noncomputable def box339 : List (Fin 29) := [3,6,9,14,19,21,28]
private noncomputable def box340 : List (Fin 29) := [3,6,10,13,15,25,28]
private noncomputable def box341 : List (Fin 29) := [2,5,9,13,18,26,28]
private noncomputable def box342 : List (Fin 29) := [2,6,9,13,21,24,27]
private noncomputable def box343 : List (Fin 29) := [5,6,10,13,18,21,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(3509,box332),(8526,box333),(2146,box334),(493,box184),(6902,box13),(1798,box176),(1044,box335),(348,box336),(1450,box337),(783,box338),(1189,box339),(29,box340),(174,box14),(406,box341),(174,box342),(2668,box343)] [(2001,box0),(638,box83),(1247,box2)] 6699
private theorem checked59 : leaf59.checkCount tally 6 376740 mask55 pos55 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos55 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq55 checked59
private noncomputable def box344 : List (Fin 29) := [5,7,8,10,13,18,23]
private noncomputable def pos60 := box344 :: pos58
private noncomputable def neg60 := box344 :: neg57
private noncomputable def mask60 := fullMask 1 box344 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box344 ||| a) eq58
private noncomputable def box345 : List (Fin 29) := [2,4,13,14,19,23,28]
private noncomputable def box346 : List (Fin 29) := [1,4,11,15,20,25,28]
private noncomputable def box347 : List (Fin 29) := [1,3,14,17,21,24,28]
private noncomputable def box348 : List (Fin 29) := [3,6,9,16,17,21,28]
private noncomputable def box349 : List (Fin 29) := [3,6,11,13,17,21,28]
private noncomputable def box350 : List (Fin 29) := [3,6,11,16,19,21,26]
private noncomputable def box351 : List (Fin 29) := [3,6,12,16,18,21,26]
private noncomputable def box352 : List (Fin 29) := [1,6,13,16,19,24,27]
private noncomputable def box353 : List (Fin 29) := [2,3,13,16,18,27,28]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(145,box332),(232,box344),(29,box345),(58,box346),(116,box13),(29,box14),(29,box347),(29,box348),(29,box349),(29,box350),(58,box351),(29,box352),(29,box353)] [] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box354 : List (Fin 29) := [1,6,9,11,15,19,28]
private noncomputable def pos62 := box354 :: pos60
private noncomputable def neg62 := box354 :: neg57
private noncomputable def mask62 := fullMask 1 box354 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box354 ||| a) eq60
private noncomputable def box355 : List (Fin 29) := [3,5,10,14,18,23,27]
private noncomputable def box356 : List (Fin 29) := [4,7,12,13,17,23,25]
private noncomputable def box357 : List (Fin 29) := [6,7,12,13,16,23,25]
private noncomputable def box358 : List (Fin 29) := [3,6,10,14,21,23,25]
private noncomputable def box359 : List (Fin 29) := [3,7,13,14,17,24,25]
private noncomputable def box360 : List (Fin 29) := [3,7,12,16,18,21,25]
private noncomputable def box361 : List (Fin 29) := [5,8,12,14,17,20,25]
private noncomputable def box362 : List (Fin 29) := [5,8,13,14,18,20,24]
private noncomputable def box363 : List (Fin 29) := [5,7,10,13,16,21,27]
private noncomputable def box364 : List (Fin 29) := [2,4,10,14,21,25,27]
private noncomputable def box365 : List (Fin 29) := [2,5,10,13,21,24,27]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(290,box332),(609,box354),(232,box355),(435,box13),(116,box356),(29,box357),(116,box358),(29,box359),(232,box360),(29,box361),(145,box362),(58,box363),(58,box364),(145,box365)] [] 609
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box366 : List (Fin 29) := [3,5,7,13,16,18,27]
private noncomputable def pos64 := box366 :: pos62
private noncomputable def neg64 := box366 :: neg57
private noncomputable def mask64 := fullMask 1 box366 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box366 ||| a) eq62
private noncomputable def box367 : List (Fin 29) := [1,6,12,14,19,23,28]
private noncomputable def box368 : List (Fin 29) := [4,6,10,14,19,22,25]
private noncomputable def box369 : List (Fin 29) := [6,7,9,12,19,23,25]
private noncomputable def box370 : List (Fin 29) := [2,8,11,14,20,23,25]
private noncomputable def box371 : List (Fin 29) := [2,8,9,13,17,23,28]
private noncomputable def box372 : List (Fin 29) := [2,6,10,11,19,24,28]
private noncomputable def box373 : List (Fin 29) := [1,8,9,14,18,25,28]
private noncomputable def box374 : List (Fin 29) := [1,4,9,14,23,25,28]
private noncomputable def box375 : List (Fin 29) := [2,6,10,12,17,25,28]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(174,box332),(87,box367),(493,box366),(29,box368),(261,box14),(232,box13),(116,box369),(58,box370),(58,box371),(87,box372),(29,box373),(58,box374),(29,box375)] [(29,box4)] 406
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box376 : List (Fin 29) := [3,9,11,12,15,18,21]
private noncomputable def pos66 := box376 :: pos64
private noncomputable def neg66 := box376 :: neg57
private noncomputable def mask66 := fullMask 1 box376 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box376 ||| a) eq64
private noncomputable def box377 : List (Fin 29) := [2,5,11,13,18,26,27]
private noncomputable def box378 : List (Fin 29) := [1,6,7,14,23,25,28]
private noncomputable def box379 : List (Fin 29) := [5,7,8,13,16,24,27]
private noncomputable def box380 : List (Fin 29) := [2,6,7,14,19,24,28]
private noncomputable def box381 : List (Fin 29) := [2,5,10,14,18,25,27]
private noncomputable def box382 : List (Fin 29) := [4,5,7,13,17,26,28]
private noncomputable def box383 : List (Fin 29) := [1,5,9,16,19,24,28]
private noncomputable def box384 : List (Fin 29) := [1,5,7,16,20,26,28]
private noncomputable def box385 : List (Fin 29) := [6,7,10,13,16,24,25]
private noncomputable def box386 : List (Fin 29) := [5,6,10,13,16,22,27]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(58,box377),(696,box378),(551,box332),(1798,box376),(1653,box13),(58,box379),(435,box380),(580,box381),(58,box382),(377,box383),(58,box384),(319,box385),(174,box386)] [(87,box83)] 1624
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box387 : List (Fin 29) := [3,6,9,12,15,21,23]
private noncomputable def pos68 := box387 :: pos66
private noncomputable def neg68 := box387 :: neg57
private noncomputable def mask68 : Nat := unionDigits% 29 1 1 mask15 [1,2,9,13,18,19,28] [2,5,9,13,16,19,24] [1,7,11,14,16,19,25] [5,7,8,10,13,18,23] [1,6,9,11,15,19,28] [3,5,7,13,16,18,27] [3,9,11,12,15,18,21] [3,6,9,12,15,21,23]
private theorem cached68 : fullMask 1 box387 ||| mask66 = mask68 := by decide +kernel
private theorem eq68 : fullUnion 1 pos68 = mask68 := (congrArg (fun a => fullMask 1 box387 ||| a) eq66).trans cached68
private noncomputable def box388 : List (Fin 29) := [2,5,8,13,18,25,28]
private noncomputable def box389 : List (Fin 29) := [1,5,11,15,19,23,28]
private noncomputable def box390 : List (Fin 29) := [1,7,10,14,19,25,27]
private noncomputable def box391 : List (Fin 29) := [2,7,12,14,18,20,28]
private noncomputable def box392 : List (Fin 29) := [5,7,11,14,17,19,27]
private noncomputable def box393 : List (Fin 29) := [1,7,11,16,18,24,27]
private noncomputable def box394 : List (Fin 29) := [2,5,12,13,18,24,27]
private noncomputable def box395 : List (Fin 29) := [4,10,11,16,18,19,25]
private noncomputable def box396 : List (Fin 29) := [1,7,11,14,18,23,28]
private noncomputable def box397 : List (Fin 29) := [2,9,11,14,18,24,25]
private noncomputable def box398 : List (Fin 29) := [2,5,10,13,17,24,28]
private noncomputable def box399 : List (Fin 29) := [2,5,10,14,18,24,27]
private noncomputable def box400 : List (Fin 29) := [4,8,11,14,16,19,28]
private noncomputable def box401 : List (Fin 29) := [5,11,12,14,16,18,27]
private noncomputable def box402 : List (Fin 29) := [5,7,11,13,16,20,27]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(87,box388),(174,box332),(638,box13),(812,box387),(203,box389),(406,box390),(116,box391),(29,box392),(174,box393),(29,box394),(87,box395),(29,box396),(29,box397),(290,box398),(87,box399),(87,box400),(29,box401),(58,box402)] [] 812
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box403 : List (Fin 29) := [1,7,9,12,19,21,24]
private noncomputable def pos70 := box403 :: pos68
private noncomputable def neg70 := box403 :: neg57
private noncomputable def mask70 := fullMask 1 box403 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box403 ||| a) eq68
private noncomputable def box404 : List (Fin 29) := [5,10,11,15,16,18,27]
private noncomputable def box405 : List (Fin 29) := [5,8,11,14,16,18,28]
private noncomputable def box406 : List (Fin 29) := [3,5,13,15,18,23,25]
private noncomputable def box407 : List (Fin 29) := [2,5,11,16,17,23,27]
private noncomputable def box408 : List (Fin 29) := [3,6,12,14,18,20,27]
private noncomputable def box409 : List (Fin 29) := [3,6,11,14,15,25,27]
private noncomputable def box410 : List (Fin 29) := [3,5,10,13,15,25,28]
private noncomputable def box411 : List (Fin 29) := [2,5,9,14,16,25,28]
private noncomputable def box412 : List (Fin 29) := [2,6,10,14,18,22,27]
private noncomputable def box413 : List (Fin 29) := [3,6,9,13,16,23,28]
private noncomputable def box414 : List (Fin 29) := [2,4,11,15,16,25,28]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(29,box332),(29,box404),(29,box405),(203,box403),(174,box13),(29,box406),(29,box407),(29,box408),(29,box409),(58,box410),(29,box411),(87,box412),(58,box413),(29,box414)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box415 : List (Fin 29) := [1,3,11,14,19,23,25]
private noncomputable def pos72 := box415 :: pos70
private noncomputable def neg72 := box415 :: neg57
private noncomputable def mask72 := fullMask 1 box415 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box415 ||| a) eq70
private noncomputable def box416 : List (Fin 29) := [5,6,9,12,18,20,28]
private noncomputable def box417 : List (Fin 29) := [2,7,9,12,16,24,28]
private noncomputable def box418 : List (Fin 29) := [2,5,10,13,18,22,28]
private noncomputable def box419 : List (Fin 29) := [7,10,12,13,15,18,27]
private noncomputable def box420 : List (Fin 29) := [2,7,10,15,18,21,27]
private noncomputable def box421 : List (Fin 29) := [5,6,10,13,16,21,27]
private noncomputable def box422 : List (Fin 29) := [5,6,12,15,18,21,24]
private noncomputable def box423 : List (Fin 29) := [6,9,12,14,15,18,27]
private noncomputable def box424 : List (Fin 29) := [5,6,9,11,15,23,28]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(29,box416),(203,box415),(203,box13),(116,box417),(29,box418),(29,box419),(58,box420),(87,box421),(29,box422),(29,box423),(29,box424)] [] 203
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box425 : List (Fin 29) := [1,5,7,9,14,27,28]
private noncomputable def pos74 := box425 :: pos72
private noncomputable def neg74 := box425 :: neg57
private noncomputable def mask74 := fullMask 1 box425 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box425 ||| a) eq72
private noncomputable def box426 : List (Fin 29) := [3,11,12,14,16,19,27]
private noncomputable def box427 : List (Fin 29) := [3,9,13,16,19,20,23]
private noncomputable def box428 : List (Fin 29) := [3,6,11,13,19,23,25]
private noncomputable def box429 : List (Fin 29) := [2,6,11,16,17,21,27]
private noncomputable def box430 : List (Fin 29) := [2,8,12,16,18,21,25]
private noncomputable def box431 : List (Fin 29) := [2,5,13,16,19,21,26]
private noncomputable def box432 : List (Fin 29) := [3,6,12,15,18,21,25]
private noncomputable def box433 : List (Fin 29) := [4,10,11,14,17,19,25]
private noncomputable def box434 : List (Fin 29) := [4,9,13,14,18,19,24]
private noncomputable def box435 : List (Fin 29) := [2,6,10,14,19,23,26]
private noncomputable def box436 : List (Fin 29) := [5,10,11,15,18,19,23]
private noncomputable def box437 : List (Fin 29) := [3,10,13,14,17,21,24]
private noncomputable def box438 : List (Fin 29) := [3,8,13,15,19,20,24]
private noncomputable def box439 : List (Fin 29) := [6,8,12,15,16,19,24]
private noncomputable def box440 : List (Fin 29) := [5,8,11,16,17,19,24]
private noncomputable def box441 : List (Fin 29) := [2,7,11,13,18,23,26]
private noncomputable def box442 : List (Fin 29) := [3,6,11,16,18,21,25]
private noncomputable def box443 : List (Fin 29) := [3,10,11,16,17,19,26]
private noncomputable def box444 : List (Fin 29) := [5,10,12,13,16,19,25]
private noncomputable def box445 : List (Fin 29) := [2,6,13,17,19,21,25]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(232,box426),(21576,box332),(26738,box13),(6409,box14),(38367,box425),(3277,box427),(14384,box428),(986,box429),(8004,box430),(1827,box431),(1334,box432),(6032,box433),(5597,box434),(2117,box435),(7424,box436),(1160,box437),(1943,box438),(899,box439),(783,box440),(1218,box441),(16008,box442),(29,box443),(6322,box444),(2639,box445)] [(15138,box0),(1218,box4)] 38367
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box446 : List (Fin 29) := [2,4,7,10,18,25,27]
private noncomputable def pos76 := box446 :: pos74
private noncomputable def neg76 := box446 :: neg57
private noncomputable def mask76 := fullMask 1 box446 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box446 ||| a) eq74
private noncomputable def box447 : List (Fin 29) := [6,7,11,14,17,19,24]
private noncomputable def box448 : List (Fin 29) := [3,6,9,14,18,21,26]
private noncomputable def box449 : List (Fin 29) := [1,6,9,13,18,24,28]
private noncomputable def box450 : List (Fin 29) := [1,6,9,12,19,24,28]
private noncomputable def box451 : List (Fin 29) := [1,6,9,14,19,23,28]
private noncomputable def box452 : List (Fin 29) := [1,6,8,13,19,24,28]
private noncomputable def box453 : List (Fin 29) := [3,6,12,14,18,22,24]
private noncomputable def box454 : List (Fin 29) := [3,6,11,14,17,22,25]
private noncomputable def box455 : List (Fin 29) := [2,6,11,14,17,21,27]
private noncomputable def box456 : List (Fin 29) := [1,7,12,15,17,21,28]
private noncomputable def box457 : List (Fin 29) := [3,7,12,13,16,19,28]
private noncomputable def box458 : List (Fin 29) := [3,7,13,15,18,21,23]
private noncomputable def box459 : List (Fin 29) := [1,3,10,15,21,23,28]
private noncomputable def box460 : List (Fin 29) := [3,6,8,13,15,23,28]
private noncomputable def box461 : List (Fin 29) := [1,5,9,13,20,23,28]
private noncomputable def box462 : List (Fin 29) := [3,5,9,14,16,23,27]
private noncomputable def box463 : List (Fin 29) := [3,5,9,12,16,23,28]
private noncomputable def box464 : List (Fin 29) := [5,8,11,13,16,19,25]
private noncomputable def box465 : List (Fin 29) := [5,9,12,13,16,19,24]
private noncomputable def box466 : List (Fin 29) := [1,7,12,14,18,23,27]
private noncomputable def box467 : List (Fin 29) := [1,6,12,14,19,21,28]
private noncomputable def box468 : List (Fin 29) := [1,6,12,16,17,23,27]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(145,box447),(1856,box13),(957,box332),(1160,box14),(1798,box446),(435,box448),(319,box449),(29,box450),(754,box451),(87,box452),(116,box453),(319,box454),(493,box455),(261,box456),(464,box457),(406,box458),(290,box459),(174,box460),(232,box461),(609,box462),(435,box463),(1131,box464),(435,box465),(174,box466),(203,box467),(174,box468)] [] 3248
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box469 : List (Fin 29) := [1,8,10,13,15,23,28]
private noncomputable def box470 : List (Fin 29) := [2,7,13,17,18,20,23]
private noncomputable def box471 : List (Fin 29) := [0,4,6,19,21,25,28]
private noncomputable def box472 : List (Fin 29) := [5,6,9,11,15,21,27]
private noncomputable def box473 : List (Fin 29) := [3,6,11,15,16,21,25]
private noncomputable def box474 : List (Fin 29) := [5,6,10,13,15,20,26]
private noncomputable def box475 : List (Fin 29) := [4,6,8,14,15,21,27]
private noncomputable def box476 : List (Fin 29) := [3,7,9,11,14,25,27]
private noncomputable def box477 : List (Fin 29) := [2,8,11,15,17,19,26]
private noncomputable def box478 : List (Fin 29) := [2,4,10,13,19,23,27]
private noncomputable def box479 : List (Fin 29) := [2,5,10,15,19,22,25]
private noncomputable def box480 : List (Fin 29) := [6,8,9,13,16,19,24]
private noncomputable def box481 : List (Fin 29) := [1,6,9,12,18,24,28]
private noncomputable def box482 : List (Fin 29) := [3,7,11,16,18,19,24]
private noncomputable def box483 : List (Fin 29) := [3,7,9,14,17,23,24]
private noncomputable def box484 : List (Fin 29) := [5,7,9,14,17,19,24]
private noncomputable def box485 : List (Fin 29) := [1,5,12,14,18,21,28]
private noncomputable def box486 : List (Fin 29) := [1,5,7,14,21,25,27]
private noncomputable def box487 : List (Fin 29) := [1,5,7,13,20,24,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(1131,box469),(870,box470),(145,box471),(464,box472),(1363,box473),(29,box474),(580,box475),(1740,box476),(116,box477),(1334,box478),(870,box479),(3045,box13),(1073,box332),(580,box480),(1102,box481),(957,box482),(203,box483),(29,box484),(1566,box485),(145,box486),(319,box487)] [] 4263
private theorem checked78 : leaf78.checkCount tally 6 376740 mask76 pos76 neg57 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq76 checked78
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg57 := SignCertificate.splitExcludes box446 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg57 := SignCertificate.splitExcludes box425 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg57 := SignCertificate.splitExcludes box415 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg57 := SignCertificate.splitExcludes box403 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg57 := SignCertificate.splitExcludes box387 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg57 := SignCertificate.splitExcludes box376 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg57 := SignCertificate.splitExcludes box366 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg57 := SignCertificate.splitExcludes box354 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg57 := SignCertificate.splitExcludes box344 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.splitExcludes box333 (by decide) ok60 ok59
private noncomputable def box488 : List (Fin 29) := [2,3,6,9,12,25,28]
private noncomputable def pos79 := box488 :: pos57
private noncomputable def neg79 := box488 :: neg0
private noncomputable def mask79 := fullMask 1 box488 ||| mask57
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box488 ||| a) eq57
private noncomputable def box489 : List (Fin 29) := [4,5,13,14,16,23,27]
private noncomputable def box490 : List (Fin 29) := [1,7,13,16,18,24,27]
private noncomputable def box491 : List (Fin 29) := [1,7,14,17,18,23,27]
private noncomputable def box492 : List (Fin 29) := [5,10,11,14,16,19,26]
private noncomputable def box493 : List (Fin 29) := [5,8,12,15,16,19,26]
private noncomputable def box494 : List (Fin 29) := [5,11,14,16,18,19,23]
private noncomputable def box495 : List (Fin 29) := [5,6,12,14,19,22,24]
private noncomputable def box496 : List (Fin 29) := [5,7,10,12,15,23,27]
private noncomputable def box497 : List (Fin 29) := [7,10,13,15,18,19,23]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(174,box13),(29,box489),(203,box488),(116,box14),(58,box490),(58,box491),(29,box492),(29,box493),(58,box494),(29,box495),(29,box496),(29,box497)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask57 pos57 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos57 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq57 checked80
private noncomputable def box498 : List (Fin 29) := [1,2,9,13,16,24,28]
private noncomputable def pos81 := box498 :: pos79
private noncomputable def neg81 := box498 :: neg0
private noncomputable def mask81 := fullMask 1 box498 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box498 ||| a) eq79
private noncomputable def box499 : List (Fin 29) := [3,6,9,12,19,23,27]
private noncomputable def box500 : List (Fin 29) := [3,7,11,15,19,21,25]
private noncomputable def box501 : List (Fin 29) := [4,7,11,14,18,19,27]
private noncomputable def box502 : List (Fin 29) := [5,7,12,14,16,21,25]
private noncomputable def box503 : List (Fin 29) := [4,6,11,15,18,21,25]
private noncomputable def box504 : List (Fin 29) := [6,7,12,15,18,21,23]
private noncomputable def box505 : List (Fin 29) := [3,7,11,14,19,22,25]
private noncomputable def box506 : List (Fin 29) := [6,8,11,14,18,19,25]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(203,box498),(29,box14),(174,box13),(58,box499),(29,box190),(29,box500),(29,box501),(58,box355),(29,box502),(58,box503),(58,box496),(29,box504),(29,box505),(29,box506)] [] 203
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box507 : List (Fin 29) := [2,5,11,14,16,18,25]
private noncomputable def pos83 := box507 :: pos81
private noncomputable def neg83 := box507 :: neg0
private noncomputable def mask83 := fullMask 1 box507 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box507 ||| a) eq81
private noncomputable def box508 : List (Fin 29) := [1,6,10,14,21,23,28]
private noncomputable def box509 : List (Fin 29) := [1,6,10,17,19,25,27]
private noncomputable def box510 : List (Fin 29) := [4,5,8,15,17,22,28]
private noncomputable def box511 : List (Fin 29) := [5,7,10,12,15,22,27]
private noncomputable def box512 : List (Fin 29) := [1,8,9,12,19,27,28]
private noncomputable def box513 : List (Fin 29) := [3,7,9,13,15,24,28]
private noncomputable def box514 : List (Fin 29) := [1,7,11,13,19,24,28]
private noncomputable def box515 : List (Fin 29) := [1,7,9,13,21,24,28]
private noncomputable def box516 : List (Fin 29) := [1,7,10,15,22,23,27]
private noncomputable def box517 : List (Fin 29) := [1,7,10,13,19,25,28]
private noncomputable def box518 : List (Fin 29) := [3,6,10,14,18,21,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(232,box508),(29,box509),(29,box510),(1624,box507),(1566,box13),(435,box14),(174,box511),(29,box512),(493,box513),(261,box514),(435,box515),(116,box516),(145,box517),(1015,box499),(145,box518)] [] 1624
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box519 : List (Fin 29) := [1,2,4,13,18,26,28]
private noncomputable def pos85 := box519 :: pos83
private noncomputable def neg85 := box519 :: neg0
private noncomputable def mask85 := fullMask 1 box519 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box519 ||| a) eq83
private noncomputable def box520 : List (Fin 29) := [6,7,10,15,16,21,25]
private noncomputable def box521 : List (Fin 29) := [3,6,9,12,18,23,27]
private noncomputable def box522 : List (Fin 29) := [3,7,9,12,17,23,27]
private noncomputable def box523 : List (Fin 29) := [3,8,11,14,19,22,24]
private noncomputable def box524 : List (Fin 29) := [3,6,12,14,19,22,25]
private noncomputable def box525 : List (Fin 29) := [5,8,12,14,17,21,23]
private noncomputable def box526 : List (Fin 29) := [6,8,12,15,16,22,23]
private noncomputable def box527 : List (Fin 29) := [5,8,10,14,16,21,25]
private noncomputable def box528 : List (Fin 29) := [5,7,9,14,19,22,24]
private noncomputable def box529 : List (Fin 29) := [3,7,9,14,16,23,27]
private noncomputable def box530 : List (Fin 29) := [6,8,11,14,17,19,25]
private noncomputable def box531 : List (Fin 29) := [5,7,10,14,17,22,24]
private noncomputable def box532 : List (Fin 29) := [3,6,9,16,19,23,25]
private noncomputable def box533 : List (Fin 29) := [6,8,12,14,16,20,24]
private noncomputable def box534 : List (Fin 29) := [5,7,8,12,16,23,27]
private noncomputable def box535 : List (Fin 29) := [6,9,11,15,16,19,25]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(116,box520),(1218,box519),(812,box14),(435,box13),(29,box521),(406,box522),(58,box523),(348,box524),(87,box525),(58,box526),(145,box527),(174,box528),(116,box529),(145,box530),(145,box531),(261,box532),(29,box533),(261,box534),(232,box535)] [(29,box0)] 1218
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box536 : List (Fin 29) := [2,5,9,12,15,18,28]
private noncomputable def pos87 := box536 :: pos85
private noncomputable def neg87 := box536 :: neg0
private noncomputable def mask87 : Nat := unionDigits% 29 1 1 mask15 [1,2,9,13,18,19,28] [2,5,9,13,16,19,24] [0,2,12,15,22,24,26] [2,3,6,9,12,25,28] [1,2,9,13,16,24,28] [2,5,11,14,16,18,25] [1,2,4,13,18,26,28] [2,5,9,12,15,18,28]
private theorem cached87 : fullMask 1 box536 ||| mask85 = mask87 := by decide +kernel
private theorem eq87 : fullUnion 1 pos87 = mask87 := (congrArg (fun a => fullMask 1 box536 ||| a) eq85).trans cached87
private noncomputable def box537 : List (Fin 29) := [3,7,10,14,18,23,25]
private noncomputable def box538 : List (Fin 29) := [3,6,7,14,19,24,27]
private noncomputable def box539 : List (Fin 29) := [1,6,13,14,19,25,27]
private noncomputable def box540 : List (Fin 29) := [3,7,10,13,18,24,25]
private noncomputable def box541 : List (Fin 29) := [1,7,11,14,21,23,27]
private noncomputable def box542 : List (Fin 29) := [5,7,12,13,15,23,25]
private noncomputable def box543 : List (Fin 29) := [1,6,11,16,20,23,27]
private noncomputable def box544 : List (Fin 29) := [3,6,11,14,16,22,27]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(87,box14),(203,box536),(203,box13),(29,box537),(29,box538),(58,box539),(87,box540),(29,box541),(29,box542),(29,box543),(58,box544)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box545 : List (Fin 29) := [5,7,10,12,15,18,19]
private noncomputable def pos89 := box545 :: pos87
private noncomputable def neg89 := box545 :: neg0
private noncomputable def mask89 := fullMask 1 box545 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box545 ||| a) eq87
private noncomputable def box546 : List (Fin 29) := [2,5,9,13,21,24,27]
private noncomputable def box547 : List (Fin 29) := [1,6,7,16,22,24,28]
private noncomputable def box548 : List (Fin 29) := [1,6,8,13,21,25,28]
private noncomputable def box549 : List (Fin 29) := [2,3,9,14,23,25,28]
private noncomputable def box550 : List (Fin 29) := [2,9,11,13,16,23,27]
private noncomputable def box551 : List (Fin 29) := [2,9,11,14,16,24,26]
private noncomputable def box552 : List (Fin 29) := [2,6,11,13,17,24,27]
private noncomputable def box553 : List (Fin 29) := [1,6,11,14,21,23,27]
private noncomputable def box554 : List (Fin 29) := [3,6,11,12,16,24,27]
private noncomputable def box555 : List (Fin 29) := [1,8,13,16,19,24,25]
private noncomputable def box556 : List (Fin 29) := [1,3,13,15,21,25,28]
private noncomputable def box557 : List (Fin 29) := [2,6,12,16,18,24,25]
private noncomputable def box558 : List (Fin 29) := [1,4,9,15,23,24,28]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(58,box546),(29,box547),(29,box548),(377,box545),(29,box14),(377,box13),(203,box549),(58,box550),(29,box551),(29,box552),(174,box553),(87,box554),(29,box555),(116,box556),(29,box557),(29,box558)] [] 406
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box559 : List (Fin 29) := [1,7,9,10,15,24,27]
private noncomputable def pos91 := box559 :: pos89
private noncomputable def neg91 := box559 :: neg0
private noncomputable def mask91 := fullMask 1 box559 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box559 ||| a) eq89
private noncomputable def box560 : List (Fin 29) := [1,5,14,16,19,21,28]
private noncomputable def box561 : List (Fin 29) := [3,7,9,12,15,23,28]
private noncomputable def box562 : List (Fin 29) := [1,10,12,14,16,22,28]
private noncomputable def box563 : List (Fin 29) := [1,9,11,12,19,22,28]
private noncomputable def box564 : List (Fin 29) := [5,6,11,12,19,21,25]
private noncomputable def box565 : List (Fin 29) := [3,6,12,14,18,21,25]
private noncomputable def box566 : List (Fin 29) := [2,5,11,13,17,23,28]
private noncomputable def box567 : List (Fin 29) := [6,10,13,14,16,19,23]
private noncomputable def box568 : List (Fin 29) := [3,7,11,15,16,19,28]
private noncomputable def box569 : List (Fin 29) := [3,11,12,15,16,19,26]
private noncomputable def box570 : List (Fin 29) := [2,6,13,16,19,21,25]
private noncomputable def box571 : List (Fin 29) := [2,7,12,15,19,21,25]
private noncomputable def box572 : List (Fin 29) := [3,5,9,12,16,25,28]
private noncomputable def box573 : List (Fin 29) := [3,6,10,12,15,23,28]
private noncomputable def box574 : List (Fin 29) := [3,5,11,14,16,23,27]
private noncomputable def box575 : List (Fin 29) := [3,5,11,16,19,23,24]
private noncomputable def box576 : List (Fin 29) := [5,9,12,14,16,19,24]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(58,box560),(2639,box13),(29,box561),(319,box562),(29,box563),(2233,box559),(58,box564),(1624,box565),(1740,box566),(29,box567),(348,box568),(87,box569),(870,box570),(29,box571),(58,box572),(58,box573),(319,box574),(116,box575),(290,box576)] [] 2639
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box577 : List (Fin 29) := [3,9,10,12,16,18,25]
private noncomputable def pos93 := box577 :: pos91
private noncomputable def neg93 := box577 :: neg0
private noncomputable def mask93 := fullMask 1 box577 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box577 ||| a) eq91
private noncomputable def box578 : List (Fin 29) := [2,4,6,15,21,24,28]
private noncomputable def box579 : List (Fin 29) := [1,5,13,15,19,23,27]
private noncomputable def box580 : List (Fin 29) := [2,7,11,13,15,23,28]
private noncomputable def box581 : List (Fin 29) := [1,7,11,14,19,23,27]
private noncomputable def box582 : List (Fin 29) := [6,7,12,14,15,21,24]
private noncomputable def box583 : List (Fin 29) := [2,6,11,14,15,24,28]
private noncomputable def box584 : List (Fin 29) := [1,6,11,14,19,24,27]
private noncomputable def box585 : List (Fin 29) := [2,5,7,13,20,23,28]
private noncomputable def box586 : List (Fin 29) := [2,5,7,14,21,24,27]
private noncomputable def box587 : List (Fin 29) := [1,6,11,15,19,21,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(29,box578),(203,box577),(203,box13),(58,box579),(29,box580),(29,box581),(29,box582),(29,box583),(87,box584),(87,box585),(29,box586),(29,box587)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box588 : List (Fin 29) := [2,4,10,14,16,24,28]
private noncomputable def box589 : List (Fin 29) := [2,5,7,12,18,24,28]
private noncomputable def box590 : List (Fin 29) := [2,4,7,12,19,25,28]
private noncomputable def box591 : List (Fin 29) := [2,6,10,12,19,21,27]
private noncomputable def box592 : List (Fin 29) := [6,7,11,12,15,19,27]
private noncomputable def box593 : List (Fin 29) := [2,6,12,13,15,22,28]
private noncomputable def box594 : List (Fin 29) := [1,6,9,15,19,23,27]
private noncomputable def box595 : List (Fin 29) := [3,7,11,14,15,24,25]
private noncomputable def box596 : List (Fin 29) := [6,8,11,13,16,19,24]
private noncomputable def box597 : List (Fin 29) := [3,7,10,14,16,22,25]
private noncomputable def box598 : List (Fin 29) := [1,8,11,12,16,25,28]
private noncomputable def box599 : List (Fin 29) := [1,6,12,14,17,21,28]
private noncomputable def box600 : List (Fin 29) := [1,3,9,16,19,25,28]
private noncomputable def box601 : List (Fin 29) := [1,8,12,14,16,21,28]
private noncomputable def box602 : List (Fin 29) := [3,5,10,13,15,25,27]
private noncomputable def box603 : List (Fin 29) := [3,5,9,13,16,23,27]
private noncomputable def box604 : List (Fin 29) := [1,5,11,13,18,23,28]
private noncomputable def box605 : List (Fin 29) := [1,6,11,14,19,24,26]
private noncomputable def box606 : List (Fin 29) := [4,9,11,15,16,19,24]
private noncomputable def box607 : List (Fin 29) := [7,9,10,13,15,19,25]
private noncomputable def box608 : List (Fin 29) := [3,9,12,14,17,19,25]
private noncomputable def box609 : List (Fin 29) := [2,7,10,15,18,21,25]
private noncomputable def box610 : List (Fin 29) := [2,7,10,13,18,23,25]
private noncomputable def box611 : List (Fin 29) := [2,7,9,14,18,23,25]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(1247,box588),(4060,box14),(19082,box13),(4669,box589),(1102,box590),(6003,box591),(493,box592),(1044,box593),(4002,box594),(4176,box595),(1856,box596),(3016,box597),(957,box598),(5684,box599),(1363,box600),(1247,box601),(899,box602),(11745,box603),(5829,box604),(4060,box605),(1711,box606),(609,box607),(1943,box608),(6148,box609),(1160,box610),(1769,box611)] [] 23142
private theorem checked95 : leaf95.checkCount tally 6 376740 mask93 pos93 neg0 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq93 checked95
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box577 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box559 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box545 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box536 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box519 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box507 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box498 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box488 (by decide) ok81 ok80
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box332 (by decide) ok79 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box325 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos15 neg0 := SignCertificate.splitExcludes box305 (by decide) ok55 ok54
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg0 := SignCertificate.splitExcludes box83 (by decide) ok53 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box74 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box68 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box56 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box50 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box30 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box22 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box15 (by decide) ok3 ok2
private noncomputable def box612 : List (Fin 29) := [2,5,9,13,15,19,25]
private noncomputable def pos96 := box612 :: pos0
private noncomputable def neg96 := box612 :: seedNeg
private noncomputable def mask96 := fullMask 1 box612 ||| mask0
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box612 ||| a) eq0
private noncomputable def box613 : List (Fin 29) := [3,7,11,12,16,23,28]
private noncomputable def box614 : List (Fin 29) := [1,9,12,14,18,24,28]
private noncomputable def box615 : List (Fin 29) := [1,7,12,14,21,23,28]
private noncomputable def box616 : List (Fin 29) := [5,7,10,11,18,24,27]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(319,box13),(319,box612),(87,box613),(58,box614),(58,box615),(29,box616)] [(29,box0)] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask0 pos0 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos0 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq0 checked97
private noncomputable def box617 : List (Fin 29) := [1,5,7,13,18,21,24]
private noncomputable def pos98 := box617 :: pos96
private noncomputable def neg98 := box617 :: seedNeg
private noncomputable def mask98 := fullMask 1 box617 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box617 ||| a) eq96
private noncomputable def box618 : List (Fin 29) := [6,10,12,14,16,19,27]
private noncomputable def box619 : List (Fin 29) := [3,9,10,12,15,25,28]
private noncomputable def box620 : List (Fin 29) := [3,6,10,12,16,25,28]
private noncomputable def box621 : List (Fin 29) := [2,10,11,15,16,26,27]
private noncomputable def box622 : List (Fin 29) := [2,7,12,14,16,23,28]
private noncomputable def box623 : List (Fin 29) := [3,9,12,15,18,19,28]
private noncomputable def box624 : List (Fin 29) := [3,6,10,14,16,23,28]
private noncomputable def box625 : List (Fin 29) := [3,9,10,14,16,23,27]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(203,box13),(29,box618),(87,box619),(29,box620),(319,box617),(58,box621),(29,box622),(29,box623),(29,box624),(29,box625)] [] 203
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box626 : List (Fin 29) := [1,3,6,7,18,23,27]
private noncomputable def pos100 := box626 :: pos98
private noncomputable def neg100 := box626 :: seedNeg
private noncomputable def mask100 := fullMask 1 box626 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box626 ||| a) eq98
private noncomputable def box627 : List (Fin 29) := [2,10,13,15,16,21,28]
private noncomputable def box628 : List (Fin 29) := [2,10,11,13,16,23,28]
private noncomputable def box629 : List (Fin 29) := [5,10,13,14,16,21,25]
private noncomputable def box630 : List (Fin 29) := [5,10,12,15,16,21,25]
private noncomputable def box631 : List (Fin 29) := [2,10,12,14,15,24,28]
private noncomputable def box632 : List (Fin 29) := [8,11,12,15,17,19,25]
private noncomputable def box633 : List (Fin 29) := [8,10,12,13,19,21,24]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(261,box626),(203,box13),(29,box627),(29,box628),(116,box629),(29,box630),(87,box631),(58,box632),(29,box633)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box634 : List (Fin 29) := [1,3,6,10,13,24,28]
private noncomputable def pos102 := box634 :: pos100
private noncomputable def neg102 := box634 :: seedNeg
private noncomputable def mask102 := fullMask 1 box634 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box634 ||| a) eq100
private noncomputable def box635 : List (Fin 29) := [2,5,12,16,19,23,27]
private noncomputable def box636 : List (Fin 29) := [5,11,12,14,16,21,25]
private noncomputable def box637 : List (Fin 29) := [5,7,11,15,18,21,25]
private noncomputable def box638 : List (Fin 29) := [2,7,11,14,19,23,27]
private noncomputable def box639 : List (Fin 29) := [2,8,12,15,19,21,27]
private noncomputable def box640 : List (Fin 29) := [2,7,12,15,18,22,27]
private noncomputable def box641 : List (Fin 29) := [8,9,12,15,16,20,25]
private noncomputable def box642 : List (Fin 29) := [7,9,15,16,18,20,23]
private noncomputable def box643 : List (Fin 29) := [5,9,14,16,18,19,25]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(203,box634),(203,box13),(29,box635),(58,box636),(58,box637),(87,box638),(29,box639),(58,box640),(29,box641),(29,box642),(58,box643)] [] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box644 : List (Fin 29) := [1,2,7,11,16,23,28]
private noncomputable def pos104 := box644 :: pos102
private noncomputable def neg104 := box644 :: seedNeg
private noncomputable def mask104 := fullMask 1 box644 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box644 ||| a) eq102
private noncomputable def box645 : List (Fin 29) := [5,9,14,15,18,19,25]
private noncomputable def box646 : List (Fin 29) := [4,8,12,14,18,21,25]
private noncomputable def box647 : List (Fin 29) := [6,9,10,13,19,21,25]
private noncomputable def box648 : List (Fin 29) := [3,6,12,15,19,24,25]
private noncomputable def box649 : List (Fin 29) := [3,6,11,14,19,21,27]
private noncomputable def box650 : List (Fin 29) := [3,6,10,13,18,24,27]
private noncomputable def box651 : List (Fin 29) := [5,10,13,14,17,21,24]
private noncomputable def box652 : List (Fin 29) := [5,9,11,13,15,21,27]
private noncomputable def box653 : List (Fin 29) := [3,10,13,14,19,21,25]
private noncomputable def box654 : List (Fin 29) := [5,9,10,12,15,23,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(203,box13),(203,box644),(58,box645),(29,box646),(29,box647),(58,box648),(29,box649),(87,box650),(29,box651),(58,box652),(29,box653),(29,box654)] [] 203
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box655 : List (Fin 29) := [2,5,7,11,13,16,28]
private noncomputable def pos106 := box655 :: pos104
private noncomputable def neg106 := box655 :: seedNeg
private noncomputable def mask106 := fullMask 1 box655 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box655 ||| a) eq104
private noncomputable def box656 : List (Fin 29) := [3,9,12,15,19,23,24]
private noncomputable def box657 : List (Fin 29) := [1,9,14,15,19,23,27]
private noncomputable def box658 : List (Fin 29) := [1,7,12,14,21,25,27]
private noncomputable def box659 : List (Fin 29) := [3,8,10,14,19,24,25]
private noncomputable def box660 : List (Fin 29) := [3,9,11,14,18,23,25]
private noncomputable def box661 : List (Fin 29) := [3,6,12,15,19,23,25]
private noncomputable def box662 : List (Fin 29) := [5,10,12,14,17,21,24]
private noncomputable def box663 : List (Fin 29) := [3,11,13,14,18,21,25]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(319,box13),(203,box655),(29,box656),(58,box657),(29,box658),(58,box659),(29,box660),(58,box661),(29,box662),(29,box663)] [] 203
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def pos108 := box68 :: pos106
private noncomputable def neg108 := box68 :: seedNeg
private noncomputable def mask108 : Nat := unionDigits% 29 1 1 seedMask [0,10,11,15,20,21,24] [2,5,9,13,15,19,25] [1,5,7,13,18,21,24] [1,3,6,7,18,23,27] [1,3,6,10,13,24,28] [1,2,7,11,16,23,28] [2,5,7,11,13,16,28] [3,7,10,12,14,16,25]
private theorem cached108 : fullMask 1 box68 ||| mask106 = mask108 := by decide +kernel
private theorem eq108 : fullUnion 1 pos108 = mask108 := (congrArg (fun a => fullMask 1 box68 ||| a) eq106).trans cached108
private noncomputable def box664 : List (Fin 29) := [1,6,13,15,19,23,28]
private noncomputable def box665 : List (Fin 29) := [2,8,11,13,19,21,28]
private noncomputable def box666 : List (Fin 29) := [2,6,11,14,18,24,27]
private noncomputable def box667 : List (Fin 29) := [2,6,11,13,17,24,28]
private noncomputable def box668 : List (Fin 29) := [2,5,11,15,19,22,28]
private noncomputable def box669 : List (Fin 29) := [2,5,13,15,18,24,27]
private noncomputable def box670 : List (Fin 29) := [1,6,10,15,20,24,28]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(58,box664),(348,box13),(232,box68),(29,box665),(58,box666),(58,box667),(29,box668),(29,box669),(29,box670)] [(29,box0)] 203
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box671 : List (Fin 29) := [2,5,7,11,14,23,25]
private noncomputable def pos110 := box671 :: pos108
private noncomputable def neg110 := box671 :: seedNeg
private noncomputable def mask110 := fullMask 1 box671 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box671 ||| a) eq108
private noncomputable def box672 : List (Fin 29) := [3,6,12,15,19,20,27]
private noncomputable def box673 : List (Fin 29) := [3,7,13,16,17,19,28]
private noncomputable def box674 : List (Fin 29) := [1,8,13,16,19,21,28]
private noncomputable def box675 : List (Fin 29) := [1,10,13,16,18,21,28]
private noncomputable def box676 : List (Fin 29) := [1,8,12,15,19,24,27]
private noncomputable def box677 : List (Fin 29) := [6,9,12,17,18,19,24]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(58,box672),(435,box13),(667,box671),(87,box673),(145,box674),(174,box675),(58,box676),(58,box677)] [] 406
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box678 : List (Fin 29) := [3,6,9,12,15,19,23]
private noncomputable def pos112 := box678 :: pos110
private noncomputable def neg112 := box678 :: seedNeg
private noncomputable def mask112 := fullMask 1 box678 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box678 ||| a) eq110
private noncomputable def box679 : List (Fin 29) := [1,7,10,15,18,25,28]
private noncomputable def box680 : List (Fin 29) := [2,7,11,13,18,24,27]
private noncomputable def box681 : List (Fin 29) := [1,5,13,14,20,24,28]
private noncomputable def box682 : List (Fin 29) := [1,5,10,14,21,25,28]
private noncomputable def box683 : List (Fin 29) := [2,7,11,14,18,21,28]
private noncomputable def box684 : List (Fin 29) := [2,9,11,14,16,25,27]
private noncomputable def box685 : List (Fin 29) := [1,5,15,16,18,24,28]
private noncomputable def box686 : List (Fin 29) := [1,5,13,15,21,25,27]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box13),(232,box678),(29,box679),(116,box680),(29,box681),(87,box682),(29,box683),(58,box684),(29,box685),(29,box686)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box687 : List (Fin 29) := [0,5,14,16,20,21,25]
private noncomputable def pos114 := box687 :: pos112
private noncomputable def neg114 := box687 :: seedNeg
private noncomputable def mask114 := fullMask 1 box687 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box687 ||| a) eq112
private noncomputable def box688 : List (Fin 29) := [2,7,10,11,15,19,25]
private noncomputable def pos115 := box688 :: pos112
private noncomputable def neg115 := box688 :: neg114
private noncomputable def mask115 := fullMask 1 box688 ||| mask112
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box688 ||| a) eq112
private noncomputable def box689 : List (Fin 29) := [3,6,12,14,16,23,27]
private noncomputable def box690 : List (Fin 29) := [2,5,14,16,20,21,27]
private noncomputable def box691 : List (Fin 29) := [5,8,12,13,18,22,24]
private noncomputable def box692 : List (Fin 29) := [6,9,11,13,18,21,24]
private noncomputable def box693 : List (Fin 29) := [1,5,13,16,18,24,28]
private noncomputable def box694 : List (Fin 29) := [3,5,9,13,18,23,28]
private noncomputable def box695 : List (Fin 29) := [3,5,11,13,16,24,28]
private noncomputable def box696 : List (Fin 29) := [1,6,9,14,21,24,28]
private noncomputable def box697 : List (Fin 29) := [1,6,13,14,18,24,28]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(174,box689),(29,box690),(464,box688),(551,box13),(29,box691),(29,box692),(58,box693),(58,box694),(87,box695),(87,box696),(116,box697)] [] 406
private theorem checked116 : leaf116.checkCount tally 6 376740 mask112 pos112 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos112 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq112 checked116
private noncomputable def box698 : List (Fin 29) := [1,5,10,11,15,24,25]
private noncomputable def pos117 := box698 :: pos115
private noncomputable def neg117 := box698 :: neg114
private noncomputable def mask117 := fullMask 1 box698 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box698 ||| a) eq115
private noncomputable def box699 : List (Fin 29) := [2,6,11,17,19,21,27]
private noncomputable def box700 : List (Fin 29) := [3,6,9,14,16,23,28]
private noncomputable def box701 : List (Fin 29) := [3,7,9,13,16,23,28]
private noncomputable def box702 : List (Fin 29) := [3,7,13,14,18,19,28]
private noncomputable def box703 : List (Fin 29) := [3,9,12,15,16,19,28]
private noncomputable def box704 : List (Fin 29) := [2,7,11,14,18,22,27]
private noncomputable def box705 : List (Fin 29) := [2,6,12,13,19,23,27]
private noncomputable def box706 : List (Fin 29) := [2,8,11,14,19,21,27]
private noncomputable def box707 : List (Fin 29) := [6,7,11,12,16,21,27]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(116,box699),(696,box698),(116,box687),(725,box13),(116,box700),(145,box701),(290,box702),(58,box703),(87,box704),(145,box705),(174,box706),(87,box707)] [(174,box0),(58,box14)] 609
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box708 : List (Fin 29) := [2,3,9,10,15,19,28]
private noncomputable def pos119 := box708 :: pos117
private noncomputable def neg119 := box708 :: neg114
private noncomputable def mask119 := fullMask 1 box708 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box708 ||| a) eq117
private noncomputable def box709 : List (Fin 29) := [6,10,12,13,16,23,24]
private noncomputable def box710 : List (Fin 29) := [5,7,11,13,18,22,25]
private noncomputable def box711 : List (Fin 29) := [1,10,12,15,18,23,27]
private noncomputable def box712 : List (Fin 29) := [4,6,11,12,16,24,27]
private noncomputable def box713 : List (Fin 29) := [5,6,11,14,18,22,25]
private noncomputable def box714 : List (Fin 29) := [1,7,12,14,20,24,27]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(203,box708),(58,box687),(203,box13),(29,box709),(87,box710),(29,box711),(29,box490),(58,box712),(58,box713),(87,box714)] [] 203
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box715 : List (Fin 29) := [2,7,10,11,13,15,28]
private noncomputable def pos121 := box715 :: pos119
private noncomputable def neg121 := box715 :: neg114
private noncomputable def mask121 := fullMask 1 box715 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box715 ||| a) eq119
private noncomputable def box716 : List (Fin 29) := [3,5,12,16,20,23,25]
private noncomputable def box717 : List (Fin 29) := [3,8,12,14,17,23,25]
private noncomputable def box718 : List (Fin 29) := [3,6,12,15,18,23,25]
private noncomputable def box719 : List (Fin 29) := [5,9,12,15,18,19,24]
private noncomputable def box720 : List (Fin 29) := [1,6,12,17,19,23,27]
private noncomputable def box721 : List (Fin 29) := [3,6,9,14,19,22,27]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(29,box716),(203,box715),(87,box687),(261,box13),(29,box717),(58,box718),(29,box719),(58,box720),(87,box721)] [] 203
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box722 : List (Fin 29) := [1,5,13,14,16,18,24]
private noncomputable def pos123 := box722 :: pos121
private noncomputable def neg123 := box722 :: neg114
private noncomputable def mask123 := fullMask 1 box722 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box722 ||| a) eq121
private noncomputable def box723 : List (Fin 29) := [2,6,9,11,21,24,28]
private noncomputable def box724 : List (Fin 29) := [3,8,10,11,18,25,27]
private noncomputable def box725 : List (Fin 29) := [3,7,10,12,19,22,27]
private noncomputable def box726 : List (Fin 29) := [3,9,11,14,15,21,28]
private noncomputable def box727 : List (Fin 29) := [7,10,11,13,14,23,26]
private noncomputable def box728 : List (Fin 29) := [4,7,11,12,15,25,27]
private noncomputable def box729 : List (Fin 29) := [6,8,10,11,15,22,28]
private noncomputable def box730 : List (Fin 29) := [2,7,12,14,22,23,25]
private noncomputable def box731 : List (Fin 29) := [2,7,10,11,21,23,28]
private noncomputable def box732 : List (Fin 29) := [2,9,12,14,15,23,28]
private noncomputable def box733 : List (Fin 29) := [3,7,10,14,15,23,28]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(609,box208),(2117,box723),(4118,box722),(29,box687),(3625,box13),(116,box724),(2610,box725),(580,box726),(58,box727),(290,box728),(174,box729),(29,box730),(319,box731),(116,box732),(348,box733)] [] 3654
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box734 : List (Fin 29) := [2,6,9,12,16,21,23]
private noncomputable def pos125 := box734 :: pos123
private noncomputable def neg125 := box734 :: neg114
private noncomputable def mask125 : Nat := unionDigits% 29 1 1 mask108 [2,5,7,11,14,23,25] [3,6,9,12,15,19,23] [2,7,10,11,15,19,25] [1,5,10,11,15,24,25] [2,3,9,10,15,19,28] [2,7,10,11,13,15,28] [1,5,13,14,16,18,24] [2,6,9,12,16,21,23]
private theorem cached125 : fullMask 1 box734 ||| mask123 = mask125 := by decide +kernel
private theorem eq125 : fullUnion 1 pos125 = mask125 := (congrArg (fun a => fullMask 1 box734 ||| a) eq123).trans cached125
private noncomputable def box735 : List (Fin 29) := [1,6,10,14,19,24,28]
private noncomputable def box736 : List (Fin 29) := [7,10,11,13,15,19,27]
private noncomputable def box737 : List (Fin 29) := [1,5,11,15,19,24,28]
private noncomputable def box738 : List (Fin 29) := [3,5,12,14,15,25,28]
private noncomputable def box739 : List (Fin 29) := [1,5,11,14,18,27,28]
private noncomputable def box740 : List (Fin 29) := [1,7,11,13,18,25,28]
private noncomputable def box741 : List (Fin 29) := [1,7,11,15,19,25,27]
private noncomputable def box742 : List (Fin 29) := [3,5,9,13,18,25,27]
private noncomputable def box743 : List (Fin 29) := [3,10,13,14,17,19,27]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(29,box735),(203,box13),(261,box734),(29,box736),(58,box737),(58,box738),(29,box739),(29,box740),(58,box741),(58,box742),(29,box743)] [] 203
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box744 : List (Fin 29) := [1,5,7,10,13,24,28]
private noncomputable def pos127 := box744 :: pos125
private noncomputable def neg127 := box744 :: neg114
private noncomputable def mask127 := fullMask 1 box744 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box744 ||| a) eq125
private noncomputable def box745 : List (Fin 29) := [3,9,12,15,17,21,25]
private noncomputable def box746 : List (Fin 29) := [2,9,12,16,18,22,25]
private noncomputable def box747 : List (Fin 29) := [3,8,12,15,16,20,27]
private noncomputable def box748 : List (Fin 29) := [4,9,11,14,16,19,27]
private noncomputable def box749 : List (Fin 29) := [3,11,13,15,19,22,23]
private noncomputable def box750 : List (Fin 29) := [2,6,11,14,18,23,27]
private noncomputable def box751 : List (Fin 29) := [2,6,12,15,18,23,26]
private noncomputable def box752 : List (Fin 29) := [3,6,12,14,19,23,25]
private noncomputable def box753 : List (Fin 29) := [3,9,13,14,17,19,27]
private noncomputable def box754 : List (Fin 29) := [2,6,11,16,19,21,27]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(174,box13),(203,box744),(58,box745),(58,box746),(29,box747),(29,box748),(29,box749),(58,box750),(29,box751),(29,box752),(29,box687),(29,box753),(58,box754),(29,box182)] [] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box755 : List (Fin 29) := [0,2,5,13,21,24,27]
private noncomputable def pos129 := box755 :: pos127
private noncomputable def neg129 := box755 :: neg114
private noncomputable def mask129 := fullMask 1 box755 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box755 ||| a) eq127
private noncomputable def box756 : List (Fin 29) := [6,9,12,15,17,18,25]
private noncomputable def box757 : List (Fin 29) := [3,9,12,15,18,19,26]
private noncomputable def box758 : List (Fin 29) := [3,8,9,12,16,23,28]
private noncomputable def box759 : List (Fin 29) := [7,10,12,15,16,20,23]
private noncomputable def box760 : List (Fin 29) := [7,10,12,14,18,19,23]
private noncomputable def box761 : List (Fin 29) := [4,7,9,12,15,23,28]
private noncomputable def box762 : List (Fin 29) := [6,7,11,12,15,20,28]
private noncomputable def box763 : List (Fin 29) := [3,8,10,14,18,23,25]
private noncomputable def box764 : List (Fin 29) := [3,6,10,11,18,23,28]
private noncomputable def box765 : List (Fin 29) := [3,9,10,14,16,23,26]
private noncomputable def box766 : List (Fin 29) := [6,10,11,14,16,19,25]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(522,box755),(58,box756),(348,box13),(58,box396),(116,box757),(116,box535),(29,box758),(29,box759),(58,box760),(58,box761),(58,box762),(29,box763),(87,box764),(29,box765),(203,box766)] [(87,box0),(29,box14)] 406
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box767 : List (Fin 29) := [1,2,8,12,17,24,28]
private noncomputable def pos131 := box767 :: pos129
private noncomputable def neg131 := box767 :: neg114
private noncomputable def mask131 := fullMask 1 box767 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box767 ||| a) eq129
private noncomputable def box768 : List (Fin 29) := [4,6,9,14,16,22,27]
private noncomputable def box769 : List (Fin 29) := [3,7,10,15,18,21,26]
private noncomputable def box770 : List (Fin 29) := [3,7,11,13,19,21,26]
private noncomputable def box771 : List (Fin 29) := [3,6,10,15,19,21,26]
private noncomputable def box772 : List (Fin 29) := [3,6,11,14,19,21,26]
private noncomputable def box773 : List (Fin 29) := [7,10,11,15,18,19,23]
private noncomputable def box774 : List (Fin 29) := [5,6,11,13,15,22,27]
private noncomputable def box775 : List (Fin 29) := [4,6,11,13,15,23,27]
private noncomputable def box776 : List (Fin 29) := [3,7,10,11,19,23,27]
private noncomputable def box777 : List (Fin 29) := [5,7,10,13,15,23,26]
private noncomputable def box778 : List (Fin 29) := [3,6,12,13,16,23,27]
private noncomputable def box779 : List (Fin 29) := [5,9,13,15,18,19,23]
private noncomputable def box780 : List (Fin 29) := [5,10,11,15,16,19,25]
private noncomputable def box781 : List (Fin 29) := [3,9,11,13,18,22,25]
private noncomputable def box782 : List (Fin 29) := [4,7,11,15,16,22,25]
private noncomputable def box783 : List (Fin 29) := [6,7,11,15,18,19,25]
private noncomputable def box784 : List (Fin 29) := [4,7,10,14,18,21,25]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(3248,box767),(1450,box13),(928,box768),(1798,box687),(87,box769),(174,box770),(754,box771),(58,box772),(29,box773),(261,box774),(406,box775),(1247,box776),(725,box777),(406,box778),(435,box779),(29,box780),(435,box781),(87,box782),(435,box783),(87,box505),(377,box784)] [] 3248
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box785 : List (Fin 29) := [5,7,9,11,13,18,24]
private noncomputable def pos133 := box785 :: pos131
private noncomputable def neg133 := box785 :: neg114
private noncomputable def mask133 := fullMask 1 box785 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box785 ||| a) eq131
private noncomputable def box786 : List (Fin 29) := [2,3,12,15,19,24,28]
private noncomputable def box787 : List (Fin 29) := [2,6,10,14,18,23,27]
private noncomputable def box788 : List (Fin 29) := [2,6,10,15,17,23,27]
private noncomputable def box789 : List (Fin 29) := [2,9,10,15,16,23,27]
private noncomputable def box790 : List (Fin 29) := [1,3,12,16,22,26,27]
private noncomputable def box791 : List (Fin 29) := [1,10,12,16,18,21,27]
private noncomputable def box792 : List (Fin 29) := [1,3,11,15,20,26,28]
private noncomputable def box793 : List (Fin 29) := [1,3,10,14,23,26,28]
private noncomputable def box794 : List (Fin 29) := [1,6,10,15,19,23,28]
private noncomputable def box795 : List (Fin 29) := [1,3,12,14,23,25,28]
private noncomputable def box796 : List (Fin 29) := [2,4,12,15,19,23,27]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(232,box785),(116,box687),(174,box13),(87,box786),(29,box787),(29,box788),(29,box789),(29,box790),(29,box791),(29,box792),(29,box793),(29,box794),(29,box795),(29,box796)] [(29,box14),(29,box0)] 203
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box797 : List (Fin 29) := [3,7,9,12,14,18,27]
private noncomputable def pos135 := box797 :: pos133
private noncomputable def neg135 := box797 :: neg114
private noncomputable def mask135 := fullMask 1 box797 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box797 ||| a) eq133
private noncomputable def box798 : List (Fin 29) := [2,4,10,13,18,24,28]
private noncomputable def box799 : List (Fin 29) := [1,5,9,13,22,24,28]
private noncomputable def box800 : List (Fin 29) := [1,5,10,15,19,23,28]
private noncomputable def box801 : List (Fin 29) := [2,6,11,15,19,23,25]
private noncomputable def box802 : List (Fin 29) := [2,6,11,13,16,23,28]
private noncomputable def box803 : List (Fin 29) := [1,5,13,16,19,21,28]
private noncomputable def box804 : List (Fin 29) := [1,9,12,13,19,21,28]
private noncomputable def box805 : List (Fin 29) := [4,8,10,13,20,21,24]
private noncomputable def box806 : List (Fin 29) := [1,7,10,13,19,23,28]
private noncomputable def box807 : List (Fin 29) := [1,5,11,16,21,24,26]
private noncomputable def box808 : List (Fin 29) := [5,6,11,13,19,23,24]
private noncomputable def box809 : List (Fin 29) := [2,6,10,13,20,23,26]
private noncomputable def box810 : List (Fin 29) := [1,9,10,16,21,24,25]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(58,box798),(1624,box797),(290,box799),(1508,box13),(493,box687),(319,box800),(812,box801),(116,box398),(580,box802),(174,box803),(29,box804),(58,box805),(58,box806),(58,box807),(174,box808),(58,box809),(319,box810)] [] 1624
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box811 : List (Fin 29) := [2,5,10,12,18,19,27]
private noncomputable def pos137 := box811 :: pos135
private noncomputable def neg137 := box811 :: neg114
private noncomputable def mask137 := fullMask 1 box811 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box811 ||| a) eq135
private noncomputable def box812 : List (Fin 29) := [3,6,9,13,15,23,28]
private noncomputable def box813 : List (Fin 29) := [7,9,11,13,15,21,24]
private noncomputable def box814 : List (Fin 29) := [1,4,8,14,20,25,28]
private noncomputable def box815 : List (Fin 29) := [1,6,11,14,17,23,28]
private noncomputable def box816 : List (Fin 29) := [1,7,11,13,17,23,28]
private noncomputable def box817 : List (Fin 29) := [1,7,11,15,21,24,25]
private noncomputable def box818 : List (Fin 29) := [4,8,10,14,16,23,24]
private noncomputable def box819 : List (Fin 29) := [3,7,11,14,16,23,25]
private noncomputable def box820 : List (Fin 29) := [3,9,12,14,16,22,24]
private noncomputable def box821 : List (Fin 29) := [3,8,9,13,16,24,26]
private noncomputable def box822 : List (Fin 29) := [3,7,9,14,16,24,26]
private noncomputable def box823 : List (Fin 29) := [2,8,11,14,16,21,27]
private noncomputable def box824 : List (Fin 29) := [1,7,9,13,21,22,28]
private noncomputable def box825 : List (Fin 29) := [4,6,9,13,16,24,26]
private noncomputable def box826 : List (Fin 29) := [1,6,11,13,19,22,28]
private noncomputable def box827 : List (Fin 29) := [1,6,9,14,20,24,27]
private noncomputable def box828 : List (Fin 29) := [1,4,9,16,19,24,28]
private noncomputable def box829 : List (Fin 29) := [2,6,8,13,16,25,28]
private noncomputable def box830 : List (Fin 29) := [1,8,14,15,19,22,25]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(5249,box13),(2001,box687),(6583,box811),(3422,box812),(58,box813),(551,box814),(928,box815),(1044,box816),(3364,box817),(319,box818),(1189,box819),(899,box820),(406,box821),(986,box822),(232,box823),(261,box824),(609,box825),(435,box826),(87,box827),(174,box828),(87,box829),(58,box830)] [(348,box0)] 6902
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box831 : List (Fin 29) := [2,6,9,12,16,21,28]
private noncomputable def pos139 := box831 :: pos137
private noncomputable def neg139 := box831 :: neg114
private noncomputable def mask139 := fullMask 1 box831 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box831 ||| a) eq137
private noncomputable def box832 : List (Fin 29) := [3,7,8,13,16,23,27]
private noncomputable def box833 : List (Fin 29) := [3,6,10,13,15,24,27]
private noncomputable def box834 : List (Fin 29) := [3,6,9,12,16,24,27]
private noncomputable def box835 : List (Fin 29) := [3,6,7,13,18,24,27]
private noncomputable def box836 : List (Fin 29) := [3,5,10,14,18,23,25]
private noncomputable def box837 : List (Fin 29) := [2,7,11,13,19,23,25]
private noncomputable def box838 : List (Fin 29) := [2,5,9,14,18,23,27]
private noncomputable def box839 : List (Fin 29) := [3,9,11,14,16,19,27]
private noncomputable def box840 : List (Fin 29) := [1,3,11,15,19,24,28]
private noncomputable def box841 : List (Fin 29) := [5,9,12,13,15,19,25]
private noncomputable def box842 : List (Fin 29) := [5,9,11,14,15,19,25]
private noncomputable def box843 : List (Fin 29) := [5,7,11,14,18,19,24]
private noncomputable def box844 : List (Fin 29) := [1,7,13,14,18,23,26]
private noncomputable def box845 : List (Fin 29) := [1,6,12,14,18,23,27]
private noncomputable def box846 : List (Fin 29) := [1,6,10,13,19,22,28]
private noncomputable def box847 : List (Fin 29) := [1,8,11,13,17,24,27]
private noncomputable def box848 : List (Fin 29) := [1,4,10,14,19,24,28]
private noncomputable def box849 : List (Fin 29) := [1,7,10,13,18,25,27]
private noncomputable def box850 : List (Fin 29) := [1,5,11,15,19,23,27]
private noncomputable def box851 : List (Fin 29) := [3,10,11,14,16,21,24]
private noncomputable def box852 : List (Fin 29) := [1,7,13,15,18,24,25]
private noncomputable def box853 : List (Fin 29) := [4,7,11,14,15,22,25]
private noncomputable def box854 : List (Fin 29) := [3,7,12,14,17,21,24]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(899,box687),(17777,box13),(377,box832),(5278,box833),(580,box834),(377,box835),(14326,box831),(5916,box836),(3364,box837),(986,box838),(87,box839),(2610,box840),(1218,box841),(1479,box842),(2552,box843),(899,box844),(1508,box845),(870,box846),(522,box847),(870,box848),(3335,box849),(5626,box850),(2407,box851),(2436,box852),(29,box853),(1044,box854)] [] 18676
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box855 : List (Fin 29) := [1,7,12,13,15,23,28]
private noncomputable def box856 : List (Fin 29) := [1,7,11,14,17,22,26]
private noncomputable def box857 : List (Fin 29) := [1,7,11,13,19,22,26]
private noncomputable def box858 : List (Fin 29) := [2,3,6,16,21,25,26]
private noncomputable def box859 : List (Fin 29) := [2,7,10,12,18,21,28]
private noncomputable def box860 : List (Fin 29) := [0,6,7,15,23,24,28]
private noncomputable def box861 : List (Fin 29) := [4,8,9,15,16,19,24]
private noncomputable def box862 : List (Fin 29) := [5,8,9,12,17,20,24]
private noncomputable def box863 : List (Fin 29) := [2,3,10,13,18,23,28]
private noncomputable def box864 : List (Fin 29) := [1,6,12,15,19,21,25]
private noncomputable def box865 : List (Fin 29) := [2,6,12,14,19,22,23]
private noncomputable def box866 : List (Fin 29) := [1,6,11,12,19,23,27]
private noncomputable def box867 : List (Fin 29) := [2,4,10,13,17,24,27]
private noncomputable def box868 : List (Fin 29) := [5,6,10,13,15,19,27]
private noncomputable def box869 : List (Fin 29) := [2,4,6,10,22,26,27]
private noncomputable def box870 : List (Fin 29) := [2,5,10,13,15,26,27]
private noncomputable def box871 : List (Fin 29) := [3,5,9,11,18,22,27]
private noncomputable def box872 : List (Fin 29) := [1,3,8,11,21,25,28]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(377,box855),(783,box856),(232,box857),(29,box858),(406,box859),(232,box860),(1102,box687),(812,box861),(232,box862),(725,box863),(203,box864),(261,box865),(145,box866),(319,box867),(290,box868),(203,box869),(87,box870),(986,box871),(290,box872),(696,box13)] [] 2030
private theorem checked141 : leaf141.checkCount tally 6 376740 mask139 pos139 neg114 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq139 checked141
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg114 := SignCertificate.splitExcludes box831 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg114 := SignCertificate.splitExcludes box811 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg114 := SignCertificate.splitExcludes box797 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg114 := SignCertificate.splitExcludes box785 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg114 := SignCertificate.splitExcludes box767 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg114 := SignCertificate.splitExcludes box755 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg114 := SignCertificate.splitExcludes box744 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg114 := SignCertificate.splitExcludes box734 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg114 := SignCertificate.splitExcludes box722 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg114 := SignCertificate.splitExcludes box715 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg114 := SignCertificate.splitExcludes box708 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg114 := SignCertificate.splitExcludes box698 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.splitExcludes box688 (by decide) ok117 ok116
private noncomputable def box873 : List (Fin 29) := [2,3,12,14,16,19,24]
private noncomputable def pos142 := box873 :: pos114
private noncomputable def neg142 := box873 :: seedNeg
private noncomputable def mask142 := fullMask 1 box873 ||| mask114
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box873 ||| a) eq114
private noncomputable def box874 : List (Fin 29) := [1,6,9,15,23,25,27]
private noncomputable def box875 : List (Fin 29) := [1,6,9,16,23,24,27]
private noncomputable def box876 : List (Fin 29) := [1,6,10,15,18,25,28]
private noncomputable def box877 : List (Fin 29) := [1,7,9,14,22,26,27]
private noncomputable def box878 : List (Fin 29) := [6,7,9,12,21,23,25]
private noncomputable def box879 : List (Fin 29) := [5,8,9,13,18,23,25]
private noncomputable def box880 : List (Fin 29) := [5,6,10,11,18,21,28]
private noncomputable def box881 : List (Fin 29) := [5,8,10,11,18,21,27]
private noncomputable def box882 : List (Fin 29) := [6,7,9,11,15,23,28]
private noncomputable def box883 : List (Fin 29) := [1,6,9,12,23,25,28]
private noncomputable def box884 : List (Fin 29) := [5,7,11,13,15,21,27]
private noncomputable def box885 : List (Fin 29) := [1,7,11,13,21,25,27]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(29,box874),(29,box875),(203,box876),(29,box877),(638,box873),(754,box13),(29,box878),(116,box879),(87,box880),(58,box881),(174,box882),(58,box883),(203,box884),(87,box515),(87,box885)] [(58,box687)] 609
private theorem checked143 : leaf143.checkCount tally 6 376740 mask114 pos114 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos114 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq114 checked143
private noncomputable def box886 : List (Fin 29) := [1,3,7,13,15,23,28]
private noncomputable def pos144 := box886 :: pos142
private noncomputable def neg144 := box886 :: seedNeg
private noncomputable def mask144 := fullMask 1 box886 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box886 ||| a) eq142
private noncomputable def box887 : List (Fin 29) := [2,6,9,14,19,24,27]
private noncomputable def box888 : List (Fin 29) := [5,10,11,15,16,21,24]
private noncomputable def box889 : List (Fin 29) := [5,10,12,15,18,19,24]
private noncomputable def box890 : List (Fin 29) := [5,9,11,15,16,18,27]
private noncomputable def box891 : List (Fin 29) := [2,9,10,14,21,24,25]
private noncomputable def box892 : List (Fin 29) := [5,9,11,12,18,21,25]
private noncomputable def box893 : List (Fin 29) := [2,5,11,12,21,25,27]
private noncomputable def box894 : List (Fin 29) := [2,10,12,14,18,24,25]
private noncomputable def box895 : List (Fin 29) := [4,6,11,14,18,22,25]
private noncomputable def box896 : List (Fin 29) := [6,11,12,14,16,19,25]
private noncomputable def box897 : List (Fin 29) := [2,6,11,14,19,22,27]
private noncomputable def box898 : List (Fin 29) := [6,9,10,12,18,21,25]
private noncomputable def box899 : List (Fin 29) := [2,10,12,16,19,21,25]
private noncomputable def box900 : List (Fin 29) := [5,6,10,14,16,21,27]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(667,box887),(1421,box886),(1421,box13),(87,box888),(145,box889),(290,box890),(58,box891),(609,box892),(29,box893),(116,box894),(87,box895),(58,box896),(261,box897),(174,box898),(290,box899),(174,box900)] [] 1421
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box901 : List (Fin 29) := [1,3,9,13,19,23,25]
private noncomputable def pos146 := box901 :: pos144
private noncomputable def neg146 := box901 :: seedNeg
private noncomputable def mask146 := fullMask 1 box901 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box901 ||| a) eq144
private noncomputable def box902 : List (Fin 29) := [4,7,10,13,16,21,27]
private noncomputable def box903 : List (Fin 29) := [2,5,10,15,17,23,28]
private noncomputable def box904 : List (Fin 29) := [6,7,11,15,18,20,24]
private noncomputable def box905 : List (Fin 29) := [6,9,11,13,17,18,27]
private noncomputable def box906 : List (Fin 29) := [5,10,12,15,16,18,26]
private noncomputable def box907 : List (Fin 29) := [2,6,10,12,17,24,28]
private noncomputable def box908 : List (Fin 29) := [2,7,11,12,16,24,28]
private noncomputable def box909 : List (Fin 29) := [2,6,10,15,18,21,28]
private noncomputable def box910 : List (Fin 29) := [5,6,11,13,16,21,27]
private noncomputable def box911 : List (Fin 29) := [2,6,10,14,16,24,28]
private noncomputable def box912 : List (Fin 29) := [5,7,12,14,15,21,26]
private noncomputable def box913 : List (Fin 29) := [5,7,11,14,15,20,27]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(812,box901),(58,box902),(87,box903),(812,box13),(116,box904),(87,box905),(145,box906),(174,box907),(290,box908),(116,box909),(174,box910),(145,box911),(203,box912),(145,box913)] [] 812
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box914 : List (Fin 29) := [0,5,9,15,18,21,28]
private noncomputable def pos148 := box914 :: pos146
private noncomputable def neg148 := box914 :: seedNeg
private noncomputable def mask148 := fullMask 1 box914 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box914 ||| a) eq146
private noncomputable def box915 : List (Fin 29) := [1,3,9,11,19,24,27]
private noncomputable def pos149 := box915 :: pos146
private noncomputable def neg149 := box915 :: neg148
private noncomputable def mask149 := fullMask 1 box915 ||| mask146
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box915 ||| a) eq146
private noncomputable def box916 : List (Fin 29) := [5,7,10,14,16,22,25]
private noncomputable def box917 : List (Fin 29) := [2,6,10,13,17,23,28]
private noncomputable def box918 : List (Fin 29) := [6,7,12,13,16,21,25]
private noncomputable def box919 : List (Fin 29) := [2,6,14,15,20,23,25]
private noncomputable def box920 : List (Fin 29) := [2,8,12,14,17,23,26]
private noncomputable def box921 : List (Fin 29) := [2,8,13,15,18,22,25]
private noncomputable def box922 : List (Fin 29) := [2,7,11,15,18,22,26]
private noncomputable def box923 : List (Fin 29) := [4,7,12,14,16,20,26]
private noncomputable def box924 : List (Fin 29) := [2,6,11,14,16,23,28]
private noncomputable def box925 : List (Fin 29) := [6,8,12,14,18,20,23]
private noncomputable def box926 : List (Fin 29) := [2,7,12,15,19,23,25]
private noncomputable def box927 : List (Fin 29) := [5,6,13,14,16,23,25]
private noncomputable def box928 : List (Fin 29) := [5,8,12,13,15,23,25]
private noncomputable def box929 : List (Fin 29) := [4,7,12,14,18,21,24]
private noncomputable def box930 : List (Fin 29) := [2,7,12,14,21,23,25]
private noncomputable def leaf150 : SignCertificate.Tree 29 := .leaf [(406,box915),(261,box914),(261,box13),(58,box916),(116,box917),(116,box918),(29,box919),(29,box920),(58,box921),(29,box922),(116,box923),(29,box924),(29,box925),(29,box926),(87,box927),(29,box928),(29,box929),(29,box930)] [(29,box0),(29,box14)] 406
private theorem checked150 : leaf150.checkCount tally 6 376740 mask146 pos146 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 28 6 pos146 neg149 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf150 thresholdOK eq146 checked150
private noncomputable def box931 : List (Fin 29) := [1,5,10,14,19,23,25]
private noncomputable def pos151 := box931 :: pos149
private noncomputable def neg151 := box931 :: neg148
private noncomputable def mask151 : Nat := unionDigits% 29 1 1 mask108 [2,5,7,11,14,23,25] [3,6,9,12,15,19,23] [0,5,14,16,20,21,25] [2,3,12,14,16,19,24] [1,3,7,13,15,23,28] [1,3,9,13,19,23,25] [1,3,9,11,19,24,27] [1,5,10,14,19,23,25]
private theorem cached151 : fullMask 1 box931 ||| mask149 = mask151 := by decide +kernel
private theorem eq151 : fullUnion 1 pos151 = mask151 := (congrArg (fun a => fullMask 1 box931 ||| a) eq149).trans cached151
private noncomputable def box932 : List (Fin 29) := [2,7,11,12,18,24,27]
private noncomputable def box933 : List (Fin 29) := [2,7,12,13,18,24,26]
private noncomputable def box934 : List (Fin 29) := [2,7,11,13,20,21,27]
private noncomputable def box935 : List (Fin 29) := [3,8,12,13,16,20,27]
private noncomputable def box936 : List (Fin 29) := [4,7,11,15,16,21,25]
private noncomputable def box937 : List (Fin 29) := [3,6,11,15,16,23,26]
private noncomputable def box938 : List (Fin 29) := [3,6,12,14,16,21,27]
private noncomputable def box939 : List (Fin 29) := [2,7,12,15,16,22,27]
private noncomputable def box940 : List (Fin 29) := [2,7,11,13,17,23,27]
private noncomputable def box941 : List (Fin 29) := [3,7,11,13,17,22,26]
private noncomputable def box942 : List (Fin 29) := [3,6,11,12,16,25,27]
private noncomputable def box943 : List (Fin 29) := [3,7,9,13,16,21,28]
private noncomputable def box944 : List (Fin 29) := [2,6,10,13,16,24,28]
private noncomputable def leaf152 : SignCertificate.Tree 29 := .leaf [(261,box914),(348,box13),(87,box932),(58,box933),(29,box934),(522,box931),(116,box935),(58,box936),(58,box937),(87,box938),(29,box939),(29,box940),(29,box941),(29,box942),(87,box943),(58,box944)] [(87,box0),(116,box687)] 406
private theorem checked152 : leaf152.checkCount tally 6 376740 mask149 pos149 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 28 6 pos149 neg151 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf152 thresholdOK eq149 checked152
private noncomputable def box945 : List (Fin 29) := [3,6,7,11,16,19,27]
private noncomputable def pos153 := box945 :: pos151
private noncomputable def neg153 := box945 :: neg148
private noncomputable def mask153 := fullMask 1 box945 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box945 ||| a) eq151
private noncomputable def box946 : List (Fin 29) := [5,9,11,13,17,19,24]
private noncomputable def box947 : List (Fin 29) := [2,10,12,13,15,23,27]
private noncomputable def box948 : List (Fin 29) := [2,9,10,13,21,24,25]
private noncomputable def box949 : List (Fin 29) := [2,10,13,14,19,23,24]
private noncomputable def box950 : List (Fin 29) := [1,5,12,14,22,25,27]
private noncomputable def box951 : List (Fin 29) := [1,10,12,15,21,24,25]
private noncomputable def box952 : List (Fin 29) := [1,7,13,14,16,24,28]
private noncomputable def box953 : List (Fin 29) := [2,8,12,14,18,23,25]
private noncomputable def leaf154 : SignCertificate.Tree 29 := .leaf [(29,box946),(203,box945),(145,box914),(203,box13),(29,box947),(58,box948),(29,box949),(29,box950),(29,box951),(58,box952),(87,box953)] [(58,box2)] 203
private theorem checked154 : leaf154.checkCount tally 6 376740 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 28 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box954 : List (Fin 29) := [5,6,9,10,13,17,26]
private noncomputable def pos155 := box954 :: pos153
private noncomputable def neg155 := box954 :: neg148
private noncomputable def mask155 := fullMask 1 box954 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box954 ||| a) eq153
private noncomputable def box955 : List (Fin 29) := [3,7,13,15,16,21,25]
private noncomputable def box956 : List (Fin 29) := [4,7,11,14,16,21,24]
private noncomputable def box957 : List (Fin 29) := [1,7,11,14,19,24,27]
private noncomputable def box958 : List (Fin 29) := [1,3,12,16,20,24,28]
private noncomputable def box959 : List (Fin 29) := [2,6,13,15,19,22,25]
private noncomputable def box960 : List (Fin 29) := [2,7,11,14,19,23,25]
private noncomputable def box961 : List (Fin 29) := [2,4,11,16,18,23,27]
private noncomputable def box962 : List (Fin 29) := [1,4,12,15,22,24,27]
private noncomputable def box963 : List (Fin 29) := [2,3,12,15,18,24,28]
private noncomputable def box964 : List (Fin 29) := [1,8,12,15,19,21,27]
private noncomputable def box965 : List (Fin 29) := [3,8,12,14,16,23,24]
private noncomputable def box966 : List (Fin 29) := [1,3,10,15,21,25,28]
private noncomputable def box967 : List (Fin 29) := [2,3,11,16,22,23,27]
private noncomputable def leaf156 : SignCertificate.Tree 29 := .leaf [(145,box914),(290,box13),(319,box954),(58,box955),(29,box956),(29,box957),(203,box958),(29,box959),(290,box960),(29,box961),(58,box962),(29,box963),(58,box964),(58,box965),(29,box966),(29,box967)] [] 406
private theorem checked156 : leaf156.checkCount tally 6 376740 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 28 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box968 : List (Fin 29) := [3,5,10,14,19,23,24]
private noncomputable def pos157 := box968 :: pos155
private noncomputable def neg157 := box968 :: neg148
private noncomputable def mask157 := fullMask 1 box968 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box968 ||| a) eq155
private noncomputable def box969 : List (Fin 29) := [1,6,12,14,19,24,27]
private noncomputable def box970 : List (Fin 29) := [6,9,10,13,16,19,24]
private noncomputable def box971 : List (Fin 29) := [3,6,11,13,18,22,25]
private noncomputable def box972 : List (Fin 29) := [2,6,11,12,16,25,27]
private noncomputable def box973 : List (Fin 29) := [2,7,11,12,16,23,27]
private noncomputable def box974 : List (Fin 29) := [4,6,9,13,19,21,25]
private noncomputable def box975 : List (Fin 29) := [2,7,12,15,19,21,24]
private noncomputable def box976 : List (Fin 29) := [2,7,11,13,18,21,26]
private noncomputable def box977 : List (Fin 29) := [1,7,10,12,16,25,28]
private noncomputable def box978 : List (Fin 29) := [1,6,9,13,17,25,28]
private noncomputable def box979 : List (Fin 29) := [1,7,9,13,16,25,28]
private noncomputable def box980 : List (Fin 29) := [3,9,11,14,16,20,25]
private noncomputable def box981 : List (Fin 29) := [3,8,11,13,16,21,25]
private noncomputable def box982 : List (Fin 29) := [4,7,13,14,17,19,24]
private noncomputable def box983 : List (Fin 29) := [3,6,10,13,15,23,27]
private noncomputable def box984 : List (Fin 29) := [2,4,11,13,19,24,27]
private noncomputable def box985 : List (Fin 29) := [4,6,11,13,18,20,25]
private noncomputable def box986 : List (Fin 29) := [3,7,12,14,18,20,24]
private noncomputable def box987 : List (Fin 29) := [2,7,10,13,15,25,27]
private noncomputable def box988 : List (Fin 29) := [1,6,10,14,16,25,28]
private noncomputable def box989 : List (Fin 29) := [2,7,12,13,18,23,25]
private noncomputable def box990 : List (Fin 29) := [2,6,11,14,19,20,27]
private noncomputable def leaf158 : SignCertificate.Tree 29 := .leaf [(1537,box914),(2204,box13),(464,box969),(145,box970),(232,box971),(377,box972),(841,box973),(87,box974),(319,box975),(232,box976),(1160,box968),(29,box977),(145,box978),(203,box979),(58,box980),(493,box981),(87,box982),(261,box983),(29,box984),(29,box985),(232,box986),(319,box987),(522,box988),(174,box989),(145,box990)] [(232,box687)] 2436
private theorem checked158 : leaf158.checkCount tally 6 376740 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 28 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box991 : List (Fin 29) := [1,6,7,15,22,24,25]
private noncomputable def box992 : List (Fin 29) := [1,6,7,13,20,23,27]
private noncomputable def box993 : List (Fin 29) := [1,6,7,12,21,25,26]
private noncomputable def box994 : List (Fin 29) := [1,3,8,15,18,24,28]
private noncomputable def box995 : List (Fin 29) := [2,5,10,16,19,22,25]
private noncomputable def box996 : List (Fin 29) := [7,8,10,13,14,19,21]
private noncomputable def box997 : List (Fin 29) := [7,8,10,11,17,19,21]
private noncomputable def box998 : List (Fin 29) := [4,7,10,14,18,20,21]
private noncomputable def box999 : List (Fin 29) := [0,5,13,17,19,20,28]
private noncomputable def box1000 : List (Fin 29) := [0,5,14,17,22,23,25]
private noncomputable def box1001 : List (Fin 29) := [0,5,16,17,21,23,25]
private noncomputable def box1002 : List (Fin 29) := [0,6,7,13,21,23,28]
private noncomputable def box1003 : List (Fin 29) := [0,5,9,13,18,25,28]
private noncomputable def box1004 : List (Fin 29) := [2,3,4,17,21,25,27]
private noncomputable def box1005 : List (Fin 29) := [2,4,10,12,15,25,27]
private noncomputable def box1006 : List (Fin 29) := [3,4,11,12,16,22,27]
private noncomputable def box1007 : List (Fin 29) := [2,3,6,17,20,24,26]
private noncomputable def box1008 : List (Fin 29) := [2,10,12,14,17,18,23]
private noncomputable def box1009 : List (Fin 29) := [2,9,12,13,16,20,23]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(37236,box991),(10730,box992),(8004,box993),(18125,box994),(11600,box995),(13282,box996),(28014,box997),(5916,box998),(21199,box999),(8381,box1000),(4930,box1001),(6786,box1002),(27985,box1003),(7163,box1004),(18734,box1005),(37468,box1006),(11339,box1007),(4814,box13),(5162,box1008),(20097,box1009)] [] 74095
private theorem checked159 : leaf159.checkCount tally 6 376740 mask157 pos157 neg148 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos157 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq157 checked159
private theorem ok157 : SignCertificate.Excludes 28 6 pos155 neg148 := SignCertificate.splitExcludes box968 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 28 6 pos153 neg148 := SignCertificate.splitExcludes box954 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 28 6 pos151 neg148 := SignCertificate.splitExcludes box945 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 28 6 pos149 neg148 := SignCertificate.splitExcludes box931 (by decide) ok153 ok152
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.splitExcludes box915 (by decide) ok151 ok150
private noncomputable def box1010 : List (Fin 29) := [1,3,6,14,19,23,27]
private noncomputable def pos160 := box1010 :: pos148
private noncomputable def neg160 := box1010 :: seedNeg
private noncomputable def mask160 : Nat := unionDigits% 29 1 1 mask108 [2,5,7,11,14,23,25] [3,6,9,12,15,19,23] [0,5,14,16,20,21,25] [2,3,12,14,16,19,24] [1,3,7,13,15,23,28] [1,3,9,13,19,23,25] [0,5,9,15,18,21,28] [1,3,6,14,19,23,27]
private theorem cached160 : fullMask 1 box1010 ||| mask148 = mask160 := by decide +kernel
private theorem eq160 : fullUnion 1 pos160 = mask160 := (congrArg (fun a => fullMask 1 box1010 ||| a) eq148).trans cached160
private noncomputable def box1011 : List (Fin 29) := [1,4,10,15,21,24,28]
private noncomputable def box1012 : List (Fin 29) := [3,4,12,16,21,24,25]
private noncomputable def box1013 : List (Fin 29) := [2,8,13,16,18,21,25]
private noncomputable def box1014 : List (Fin 29) := [2,7,11,12,15,25,28]
private noncomputable def box1015 : List (Fin 29) := [2,8,10,11,16,25,28]
private noncomputable def box1016 : List (Fin 29) := [2,8,10,15,16,21,28]
private noncomputable def box1017 : List (Fin 29) := [6,7,11,13,17,21,24]
private noncomputable def box1018 : List (Fin 29) := [7,9,12,14,16,18,25]
private noncomputable def box1019 : List (Fin 29) := [7,10,13,15,16,18,24]
private noncomputable def box1020 : List (Fin 29) := [7,9,12,13,16,21,23]
private noncomputable def box1021 : List (Fin 29) := [5,9,11,13,15,21,25]
private noncomputable def box1022 : List (Fin 29) := [2,5,10,12,18,24,28]
private noncomputable def box1023 : List (Fin 29) := [5,7,10,12,16,19,28]
private noncomputable def box1024 : List (Fin 29) := [5,6,10,12,16,21,27]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(29,box1011),(29,box1012),(609,box13),(580,box1010),(58,box1013),(116,box1014),(116,box1015),(58,box1016),(87,box1017),(58,box1018),(145,box1019),(87,box1020),(232,box1021),(261,box1022),(29,box1023),(29,box1024)] [] 609
private theorem checked161 : leaf161.checkCount tally 6 376740 mask148 pos148 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos148 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq148 checked161
private noncomputable def box1025 : List (Fin 29) := [1,7,11,14,18,19,25]
private noncomputable def pos162 := box1025 :: pos160
private noncomputable def neg162 := box1025 :: seedNeg
private noncomputable def mask162 := fullMask 1 box1025 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1025 ||| a) eq160
private noncomputable def box1026 : List (Fin 29) := [3,5,9,13,19,21,28]
private noncomputable def box1027 : List (Fin 29) := [2,3,12,15,21,23,28]
private noncomputable def box1028 : List (Fin 29) := [4,6,10,12,15,23,27]
private noncomputable def box1029 : List (Fin 29) := [3,9,10,12,15,23,27]
private noncomputable def box1030 : List (Fin 29) := [6,9,12,13,16,21,23]
private noncomputable def box1031 : List (Fin 29) := [3,6,9,14,16,23,27]
private noncomputable def box1032 : List (Fin 29) := [3,5,11,13,15,24,28]
private noncomputable def box1033 : List (Fin 29) := [3,5,9,14,16,23,28]
private noncomputable def box1034 : List (Fin 29) := [2,5,12,15,16,23,28]
private noncomputable def box1035 : List (Fin 29) := [3,5,10,13,16,23,28]
private noncomputable def box1036 : List (Fin 29) := [2,5,10,12,21,24,27]
private noncomputable def box1037 : List (Fin 29) := [2,6,9,13,20,23,27]
private noncomputable def box1038 : List (Fin 29) := [6,8,12,14,15,21,24]
private noncomputable def leaf163 : SignCertificate.Tree 29 := .leaf [(87,box1026),(609,box13),(29,box1027),(29,box1028),(232,box944),(609,box1025),(87,box1029),(58,box1030),(174,box1031),(116,box1032),(87,box1033),(29,box1034),(29,box1035),(232,box1036),(87,box1037),(29,box1038)] [] 609
private theorem checked163 : leaf163.checkCount tally 6 376740 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 28 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box1039 : List (Fin 29) := [1,2,6,12,18,27,28]
private noncomputable def pos164 := box1039 :: pos162
private noncomputable def neg164 := box1039 :: seedNeg
private noncomputable def mask164 := fullMask 1 box1039 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1039 ||| a) eq162
private noncomputable def box1040 : List (Fin 29) := [2,4,12,19,21,23,25]
private noncomputable def box1041 : List (Fin 29) := [5,8,9,13,16,21,25]
private noncomputable def box1042 : List (Fin 29) := [5,10,11,14,18,19,23]
private noncomputable def box1043 : List (Fin 29) := [3,5,11,15,19,23,25]
private noncomputable def box1044 : List (Fin 29) := [3,7,13,14,16,23,25]
private noncomputable def box1045 : List (Fin 29) := [3,7,10,12,14,23,28]
private noncomputable def box1046 : List (Fin 29) := [5,9,10,14,15,22,24]
private noncomputable def box1047 : List (Fin 29) := [6,8,11,13,15,21,24]
private noncomputable def box1048 : List (Fin 29) := [6,7,11,14,15,23,24]
private noncomputable def box1049 : List (Fin 29) := [3,8,10,15,19,21,24]
private noncomputable def box1050 : List (Fin 29) := [5,8,10,13,16,21,24]
private noncomputable def box1051 : List (Fin 29) := [5,8,11,14,16,21,23]
private noncomputable def box1052 : List (Fin 29) := [5,7,13,14,16,20,24]
private noncomputable def box1053 : List (Fin 29) := [5,7,11,14,16,21,24]
private noncomputable def box1054 : List (Fin 29) := [2,7,10,11,16,24,28]
private noncomputable def box1055 : List (Fin 29) := [7,10,11,13,15,19,25]
private noncomputable def box1056 : List (Fin 29) := [3,8,10,14,16,24,25]
private noncomputable def leaf165 : SignCertificate.Tree 29 := .leaf [(58,box1040),(3161,box13),(2929,box1039),(174,box1041),(319,box1042),(725,box1043),(1073,box1044),(58,box1045),(203,box1046),(348,box1047),(145,box1048),(899,box1049),(493,box1050),(348,box1051),(232,box1052),(377,box1053),(58,box1054),(725,box1055),(290,box1056)] [] 3045
private theorem checked165 : leaf165.checkCount tally 6 376740 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 28 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1057 : List (Fin 29) := [3,7,9,13,15,21,25]
private noncomputable def pos166 := box1057 :: pos164
private noncomputable def neg166 := box1057 :: seedNeg
private noncomputable def mask166 := fullMask 1 box1057 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1057 ||| a) eq164
private noncomputable def box1058 : List (Fin 29) := [1,5,10,16,18,24,28]
private noncomputable def box1059 : List (Fin 29) := [2,10,12,14,17,19,27]
private noncomputable def box1060 : List (Fin 29) := [2,6,10,12,16,23,28]
private noncomputable def box1061 : List (Fin 29) := [1,6,11,15,18,24,27]
private noncomputable def box1062 : List (Fin 29) := [1,6,11,12,19,24,28]
private noncomputable def box1063 : List (Fin 29) := [2,5,11,14,19,21,27]
private noncomputable def box1064 : List (Fin 29) := [5,9,12,14,18,19,22]
private noncomputable def box1065 : List (Fin 29) := [2,6,10,14,16,23,27]
private noncomputable def box1066 : List (Fin 29) := [1,5,12,14,18,24,28]
private noncomputable def leaf167 : SignCertificate.Tree 29 := .leaf [(58,box1058),(203,box13),(203,box1057),(29,box1059),(58,box1060),(58,box1061),(58,box1062),(87,box1063),(29,box1064),(29,box1065),(29,box1066)] [] 203
private theorem checked167 : leaf167.checkCount tally 6 376740 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 28 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1067 : List (Fin 29) := [7,9,10,13,15,18,24]
private noncomputable def box1068 : List (Fin 29) := [1,5,10,14,16,25,28]
private noncomputable def box1069 : List (Fin 29) := [1,7,9,14,18,22,28]
private noncomputable def box1070 : List (Fin 29) := [2,7,13,14,18,21,25]
private noncomputable def box1071 : List (Fin 29) := [2,7,11,13,16,21,27]
private noncomputable def box1072 : List (Fin 29) := [2,7,10,14,16,21,27]
private noncomputable def box1073 : List (Fin 29) := [2,7,11,12,18,19,28]
private noncomputable def box1074 : List (Fin 29) := [3,5,9,12,16,23,27]
private noncomputable def box1075 : List (Fin 29) := [6,9,11,12,15,18,25]
private noncomputable def box1076 : List (Fin 29) := [3,6,10,15,18,21,25]
private noncomputable def box1077 : List (Fin 29) := [3,6,12,15,19,21,23]
private noncomputable def box1078 : List (Fin 29) := [2,6,13,15,18,22,24]
private noncomputable def box1079 : List (Fin 29) := [1,6,11,13,19,23,27]
private noncomputable def box1080 : List (Fin 29) := [2,6,11,16,18,23,24]
private noncomputable def box1081 : List (Fin 29) := [2,5,8,12,18,24,27]
private noncomputable def box1082 : List (Fin 29) := [1,3,11,13,21,24,28]
private noncomputable def box1083 : List (Fin 29) := [3,6,8,11,14,24,28]
private noncomputable def box1084 : List (Fin 29) := [2,7,9,12,14,24,28]
private noncomputable def leaf168 : SignCertificate.Tree 29 := .leaf [(1131,box1067),(2320,box1068),(609,box1069),(5887,box13),(1305,box1070),(725,box1071),(377,box1072),(841,box1073),(2030,box1074),(551,box1075),(1711,box1076),(928,box1077),(667,box1078),(1218,box1079),(435,box1080),(899,box850),(638,box1081),(841,box1082),(377,box1083),(899,box1084)] [] 5887
private theorem checked168 : leaf168.checkCount tally 6 376740 mask166 pos166 seedNeg := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 28 6 pos166 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf168 thresholdOK eq166 checked168
private theorem ok166 : SignCertificate.Excludes 28 6 pos164 seedNeg := SignCertificate.splitExcludes box1057 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 28 6 pos162 seedNeg := SignCertificate.splitExcludes box1039 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 seedNeg := SignCertificate.splitExcludes box1025 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box1010 (by decide) ok162 ok161
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.splitExcludes box914 (by decide) ok160 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box901 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.splitExcludes box886 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box873 (by decide) ok144 ok143
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box687 (by decide) ok142 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box678 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box671 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box68 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box655 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box644 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box634 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box626 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box617 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box612 (by decide) ok98 ok97
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box14 (by decide) ok96 ok1

theorem region8 : SignCertificate.Excludes 28 6 [[0,5,11,14,19,25,26],[3,7,10,12,13,16,24],[0,7,10,16,18,19,27],[1,3,6,10,14,19,28],[0,5,7,15,18,25,27],[1,6,9,13,16,19,23],[0,5,9,14,19,22,26],[1,5,7,12,14,19,27],[1,2,6,10,16,23,25],[2,6,10,12,15,18,24],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,8,17,20,22,26]] := ok0

end MMSConjecture.N29K7
