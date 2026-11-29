import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N31K7.Part00004
import MMSConjecture.Certificates.N31K7.Part00008
import MMSConjecture.Certificates.N31K7.Part00013

namespace MMSConjecture.N31K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 31) := [0,6,11,16,19,24,28]
private noncomputable def box1 : List (Fin 31) := [0,5,12,14,17,25,28]
private noncomputable def box2 : List (Fin 31) := [0,3,6,10,15,23,29]
private noncomputable def box3 : List (Fin 31) := [0,4,7,15,18,23,26]
private noncomputable def box4 : List (Fin 31) := [1,4,7,11,14,18,21]
private noncomputable def box5 : List (Fin 31) := [0,6,8,12,16,20,27]
private noncomputable def seedPos : List (List (Fin 31)) := [box0,box1,box2,box3,box4,box5]
private noncomputable def seedNeg : List (List (Fin 31)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 31 1 1 zeroMask [0,6,8,12,16,20,27] [1,4,7,11,14,18,21] [0,4,7,15,18,23,26] [0,3,6,10,15,23,29] [0,5,12,14,17,25,28] [0,6,11,16,19,24,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 30 6 ≤ 593775 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1314788 5
private noncomputable def box6 : List (Fin 31) := [0,6,13,17,22,25,27]
private noncomputable def pos0 := box6 :: seedPos
private noncomputable def neg0 := box6 :: seedNeg
private noncomputable def mask0 := fullMask 1 box6 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box6 ||| a) seedEq
private noncomputable def box7 : List (Fin 31) := [2,4,9,11,15,19,26]
private noncomputable def pos1 := box7 :: seedPos
private noncomputable def neg1 := box7 :: neg0
private noncomputable def mask1 := fullMask 1 box7 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box7 ||| a) seedEq
private noncomputable def box8 : List (Fin 31) := [1,10,15,18,21,24,30]
private noncomputable def box9 : List (Fin 31) := [3,7,8,18,23,24,30]
private noncomputable def box10 : List (Fin 31) := [5,6,8,17,21,24,30]
private noncomputable def box11 : List (Fin 31) := [6,7,8,14,23,24,30]
private noncomputable def leaf2 : SignCertificate.Tree 31 := .leaf [(341,box6),(403,box7),(93,box8),(31,box9),(31,box10),(62,box11)] [] 217
private theorem checked2 : leaf2.checkCount tally 6 593775 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 30 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box12 : List (Fin 31) := [2,4,7,11,14,21,28]
private noncomputable def pos3 := box12 :: pos1
private noncomputable def neg3 := box12 :: neg0
private noncomputable def mask3 := fullMask 1 box12 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box12 ||| a) eq1
private noncomputable def box13 : List (Fin 31) := [5,10,14,16,19,24,26]
private noncomputable def box14 : List (Fin 31) := [1,8,15,18,20,25,30]
private noncomputable def box15 : List (Fin 31) := [1,10,15,19,20,24,30]
private noncomputable def box16 : List (Fin 31) := [6,9,10,19,23,25,26]
private noncomputable def leaf4 : SignCertificate.Tree 31 := .leaf [(217,box6),(62,box13),(434,box12),(93,box14),(124,box15),(31,box16)] [] 217
private theorem checked4 : leaf4.checkCount tally 6 593775 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 30 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box17 : List (Fin 31) := [0,3,8,19,21,25,29]
private noncomputable def pos5 := box17 :: pos3
private noncomputable def neg5 := box17 :: neg0
private noncomputable def mask5 := fullMask 1 box17 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box17 ||| a) eq3
private noncomputable def box18 : List (Fin 31) := [1,6,9,13,17,22,27]
private noncomputable def pos6 := box18 :: pos3
private noncomputable def neg6 := box18 :: neg5
private noncomputable def mask6 := fullMask 1 box18 ||| mask3
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box18 ||| a) eq3
private noncomputable def box19 : List (Fin 31) := [3,5,12,15,19,26,30]
private noncomputable def box20 : List (Fin 31) := [5,8,13,16,21,24,26]
private noncomputable def box21 : List (Fin 31) := [4,12,13,16,21,23,26]
private noncomputable def box22 : List (Fin 31) := [5,10,13,15,20,24,26]
private noncomputable def box23 : List (Fin 31) := [4,9,11,15,16,24,30]
private noncomputable def box24 : List (Fin 31) := [5,8,12,15,16,23,30]
private noncomputable def box25 : List (Fin 31) := [4,11,12,17,20,24,26]
private noncomputable def leaf7 : SignCertificate.Tree 31 := .leaf [(248,box19),(434,box17),(868,box18),(31,box20),(31,box21),(62,box22),(93,box23),(93,box24),(62,box25)] [] 434
private theorem checked7 : leaf7.checkCount tally 6 593775 mask3 pos3 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 30 6 pos3 neg6 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf7 thresholdOK eq3 checked7
private noncomputable def box26 : List (Fin 31) := [4,7,10,12,15,18,23]
private noncomputable def pos8 := box26 :: pos6
private noncomputable def neg8 := box26 :: neg5
private noncomputable def mask8 := fullMask 1 box26 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box26 ||| a) eq6
private noncomputable def box27 : List (Fin 31) := [2,6,11,14,20,28,30]
private noncomputable def box28 : List (Fin 31) := [2,6,11,16,23,26,29]
private noncomputable def box29 : List (Fin 31) := [2,11,13,14,24,27,28]
private noncomputable def box30 : List (Fin 31) := [2,6,15,17,23,27,28]
private noncomputable def box31 : List (Fin 31) := [1,5,13,16,24,28,30]
private noncomputable def box32 : List (Fin 31) := [2,5,9,17,22,27,30]
private noncomputable def box33 : List (Fin 31) := [2,5,13,16,19,28,30]
private noncomputable def leaf9 : SignCertificate.Tree 31 := .leaf [(62,box27),(31,box28),(248,box17),(310,box26),(31,box29),(31,box30),(155,box6),(31,box31),(31,box32),(31,box33)] [] 217
private theorem checked9 : leaf9.checkCount tally 6 593775 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 30 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box34 : List (Fin 31) := [1,3,5,9,14,21,30]
private noncomputable def pos10 := box34 :: pos8
private noncomputable def neg10 := box34 :: neg5
private noncomputable def mask10 := fullMask 1 box34 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box34 ||| a) eq8
private noncomputable def box35 : List (Fin 31) := [5,7,12,17,18,24,28]
private noncomputable def box36 : List (Fin 31) := [2,10,11,15,19,26,29]
private noncomputable def box37 : List (Fin 31) := [2,10,12,16,20,26,28]
private noncomputable def box38 : List (Fin 31) := [6,10,11,18,20,23,26]
private noncomputable def box39 : List (Fin 31) := [4,8,12,15,19,24,28]
private noncomputable def box40 : List (Fin 31) := [4,9,12,15,19,23,28]
private noncomputable def box41 : List (Fin 31) := [4,8,11,17,20,24,27]
private noncomputable def box42 : List (Fin 31) := [2,8,12,15,21,24,29]
private noncomputable def box43 : List (Fin 31) := [6,8,15,16,18,23,27]
private noncomputable def box44 : List (Fin 31) := [2,7,14,16,20,24,29]
private noncomputable def box45 : List (Fin 31) := [2,7,12,16,21,24,29]
private noncomputable def box46 : List (Fin 31) := [6,8,11,15,18,24,28]
private noncomputable def box47 : List (Fin 31) := [4,8,12,16,19,23,28]
private noncomputable def box48 : List (Fin 31) := [4,7,11,15,18,24,29]
private noncomputable def box49 : List (Fin 31) := [2,7,11,17,23,26,28]
private noncomputable def box50 : List (Fin 31) := [8,10,12,17,18,24,26]
private noncomputable def box51 : List (Fin 31) := [2,8,13,17,19,24,29]
private noncomputable def leaf11 : SignCertificate.Tree 31 := .leaf [(1953,box34),(279,box17),(31,box35),(1674,box6),(341,box36),(651,box37),(775,box38),(310,box39),(124,box40),(124,box41),(31,box42),(155,box43),(403,box44),(124,box45),(93,box46),(620,box47),(496,box48),(124,box49),(62,box50),(279,box51)] [] 1953
private theorem checked11 : leaf11.checkCount tally 6 593775 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 30 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box52 : List (Fin 31) := [0,5,9,12,22,24,29]
private noncomputable def pos12 := box52 :: pos10
private noncomputable def neg12 := box52 :: neg5
private noncomputable def mask12 := fullMask 1 box52 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box52 ||| a) eq10
private noncomputable def box53 : List (Fin 31) := [2,6,11,14,16,19,28]
private noncomputable def pos13 := box53 :: pos10
private noncomputable def neg13 := box53 :: neg12
private noncomputable def mask13 := fullMask 1 box53 ||| mask10
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box53 ||| a) eq10
private noncomputable def box54 : List (Fin 31) := [4,10,14,17,18,23,27]
private noncomputable def box55 : List (Fin 31) := [6,9,13,17,18,24,26]
private noncomputable def box56 : List (Fin 31) := [7,9,10,17,21,25,26]
private noncomputable def box57 : List (Fin 31) := [4,8,13,18,20,24,26]
private noncomputable def leaf14 : SignCertificate.Tree 31 := .leaf [(186,box17),(341,box53),(93,box54),(124,box6),(248,box52),(31,box55),(31,box56),(31,box57)] [(124,box0)] 217
private theorem checked14 : leaf14.checkCount tally 6 593775 mask10 pos10 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 30 6 pos10 neg13 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf14 thresholdOK eq10 checked14
private noncomputable def box58 : List (Fin 31) := [1,4,7,13,18,25,27]
private noncomputable def pos15 := box58 :: pos13
private noncomputable def neg15 := box58 :: neg12
private noncomputable def mask15 := fullMask 1 box58 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box58 ||| a) eq13
private noncomputable def box59 : List (Fin 31) := [3,6,10,16,20,23,30]
private noncomputable def box60 : List (Fin 31) := [2,11,15,17,20,23,28]
private noncomputable def box61 : List (Fin 31) := [8,11,15,16,19,21,26]
private noncomputable def box62 : List (Fin 31) := [3,9,11,16,17,23,30]
private noncomputable def box63 : List (Fin 31) := [3,9,12,15,20,21,30]
private noncomputable def box64 : List (Fin 31) := [6,10,14,17,20,21,26]
private noncomputable def box65 : List (Fin 31) := [2,9,15,17,21,23,28]
private noncomputable def box66 : List (Fin 31) := [3,8,12,17,19,21,30]
private noncomputable def leaf16 : SignCertificate.Tree 31 := .leaf [(341,box58),(62,box59),(217,box52),(62,box60),(62,box61),(62,box62),(62,box63),(31,box64),(31,box65),(31,box66)] [] 217
private theorem checked16 : leaf16.checkCount tally 6 593775 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 30 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box67 : List (Fin 31) := [0,5,7,15,22,27,28]
private noncomputable def pos17 := box67 :: pos15
private noncomputable def neg17 := box67 :: neg12
private noncomputable def mask17 : Nat := unionDigits% 31 1 1 seedMask [2,4,9,11,15,19,26] [2,4,7,11,14,21,28] [1,6,9,13,17,22,27] [4,7,10,12,15,18,23] [1,3,5,9,14,21,30] [2,6,11,14,16,19,28] [1,4,7,13,18,25,27] [0,5,7,15,22,27,28]
private theorem cached17 : fullMask 1 box67 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box67 ||| a) eq15).trans cached17
private noncomputable def box68 : List (Fin 31) := [2,10,11,14,17,20,25]
private noncomputable def pos18 := box68 :: pos15
private noncomputable def neg18 := box68 :: neg17
private noncomputable def mask18 : Nat := unionDigits% 31 1 1 seedMask [2,4,9,11,15,19,26] [2,4,7,11,14,21,28] [1,6,9,13,17,22,27] [4,7,10,12,15,18,23] [1,3,5,9,14,21,30] [2,6,11,14,16,19,28] [1,4,7,13,18,25,27] [2,10,11,14,17,20,25]
private theorem cached18 : fullMask 1 box68 ||| mask15 = mask18 := by decide +kernel
private theorem eq18 : fullUnion 1 pos18 = mask18 := (congrArg (fun a => fullMask 1 box68 ||| a) eq15).trans cached18
private noncomputable def box69 : List (Fin 31) := [4,5,13,16,19,23,30]
private noncomputable def box70 : List (Fin 31) := [4,8,9,14,19,23,30]
private noncomputable def box71 : List (Fin 31) := [4,8,13,16,18,23,28]
private noncomputable def box72 : List (Fin 31) := [4,7,8,17,19,24,30]
private noncomputable def box73 : List (Fin 31) := [3,4,9,18,21,26,30]
private noncomputable def box74 : List (Fin 31) := [4,6,11,14,18,24,30]
private noncomputable def box75 : List (Fin 31) := [4,5,8,16,19,27,30]
private noncomputable def leaf19 : SignCertificate.Tree 31 := .leaf [(310,box68),(93,box17),(186,box67),(31,box69),(155,box52),(31,box70),(31,box71),(31,box72),(31,box73),(31,box74),(31,box75)] [] 217
private theorem checked19 : leaf19.checkCount tally 6 593775 mask15 pos15 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 30 6 pos15 neg18 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf19 thresholdOK eq15 checked19
private noncomputable def box76 : List (Fin 31) := [4,8,10,13,16,18,26]
private noncomputable def pos20 := box76 :: pos18
private noncomputable def neg20 := box76 :: neg17
private noncomputable def mask20 := fullMask 1 box76 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box76 ||| a) eq18
private noncomputable def box77 : List (Fin 31) := [2,6,11,17,21,23,30]
private noncomputable def box78 : List (Fin 31) := [2,7,15,20,22,23,28]
private noncomputable def box79 : List (Fin 31) := [3,7,13,17,20,23,28]
private noncomputable def box80 : List (Fin 31) := [2,7,13,17,20,22,30]
private noncomputable def box81 : List (Fin 31) := [2,11,13,15,22,24,28]
private noncomputable def box82 : List (Fin 31) := [2,6,12,15,20,24,30]
private noncomputable def box83 : List (Fin 31) := [2,7,15,17,21,24,28]
private noncomputable def box84 : List (Fin 31) := [2,11,14,17,20,23,28]
private noncomputable def box85 : List (Fin 31) := [2,12,14,18,20,24,27]
private noncomputable def leaf21 : SignCertificate.Tree 31 := .leaf [(1426,box17),(992,box67),(2170,box76),(930,box52),(279,box77),(93,box78),(310,box79),(310,box80),(93,box81),(527,box82),(31,box83),(62,box84),(155,box85),(310,box6)] [] 1736
private theorem checked21 : leaf21.checkCount tally 6 593775 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 30 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box86 : List (Fin 31) := [2,4,8,11,15,20,30]
private noncomputable def pos22 := box86 :: pos20
private noncomputable def neg22 := box86 :: neg17
private noncomputable def mask22 := fullMask 1 box86 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box86 ||| a) eq20
private noncomputable def box87 : List (Fin 31) := [5,10,12,17,18,25,26]
private noncomputable def box88 : List (Fin 31) := [6,12,14,16,18,22,26]
private noncomputable def box89 : List (Fin 31) := [6,9,12,17,18,24,26]
private noncomputable def box90 : List (Fin 31) := [3,9,14,17,18,23,28]
private noncomputable def box91 : List (Fin 31) := [3,11,12,14,19,25,28]
private noncomputable def box92 : List (Fin 31) := [3,7,13,16,19,24,28]
private noncomputable def box93 : List (Fin 31) := [3,12,14,17,18,24,27]
private noncomputable def box94 : List (Fin 31) := [7,10,14,16,20,21,26]
private noncomputable def box95 : List (Fin 31) := [6,10,14,18,19,21,26]
private noncomputable def box96 : List (Fin 31) := [1,12,14,19,21,24,28]
private noncomputable def box97 : List (Fin 31) := [9,10,14,16,19,21,26]
private noncomputable def box98 : List (Fin 31) := [6,7,11,14,18,26,28]
private noncomputable def box99 : List (Fin 31) := [3,8,13,16,18,25,28]
private noncomputable def leaf23 : SignCertificate.Tree 31 := .leaf [(1519,box17),(4340,box86),(2945,box6),(1364,box67),(2821,box52),(155,box87),(558,box88),(341,box89),(992,box90),(124,box91),(1116,box92),(31,box93),(620,box94),(1426,box95),(31,box96),(124,box97),(155,box98),(558,box99)] [] 4340
private theorem checked23 : leaf23.checkCount tally 6 593775 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 30 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box100 : List (Fin 31) := [0,2,8,16,22,25,29]
private noncomputable def pos24 := box100 :: pos22
private noncomputable def neg24 := box100 :: neg17
private noncomputable def mask24 := fullMask 1 box100 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box100 ||| a) eq22
private noncomputable def box101 : List (Fin 31) := [1,3,6,9,17,26,30]
private noncomputable def pos25 := box101 :: pos22
private noncomputable def neg25 := box101 :: neg24
private noncomputable def mask25 := fullMask 1 box101 ||| mask22
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box101 ||| a) eq22
private noncomputable def box102 : List (Fin 31) := [5,7,14,16,20,21,28]
private noncomputable def box103 : List (Fin 31) := [7,11,14,18,19,23,24]
private noncomputable def box104 : List (Fin 31) := [4,10,13,17,20,21,27]
private noncomputable def box105 : List (Fin 31) := [4,10,12,15,19,23,27]
private noncomputable def box106 : List (Fin 31) := [7,11,13,15,18,21,27]
private noncomputable def box107 : List (Fin 31) := [5,12,14,15,19,21,27]
private noncomputable def box108 : List (Fin 31) := [5,11,13,16,19,24,25]
private noncomputable def box109 : List (Fin 31) := [4,8,13,17,20,21,28]
private noncomputable def box110 : List (Fin 31) := [5,8,14,17,18,21,28]
private noncomputable def box111 : List (Fin 31) := [4,7,13,15,19,23,28]
private noncomputable def box112 : List (Fin 31) := [4,7,11,15,20,23,28]
private noncomputable def box113 : List (Fin 31) := [5,8,13,15,20,21,28]
private noncomputable def box114 : List (Fin 31) := [4,7,13,14,20,23,28]
private noncomputable def box115 : List (Fin 31) := [4,7,11,14,20,24,28]
private noncomputable def box116 : List (Fin 31) := [2,9,14,17,20,24,27]
private noncomputable def box117 : List (Fin 31) := [5,10,12,14,19,23,27]
private noncomputable def box118 : List (Fin 31) := [4,12,13,17,20,23,25]
private noncomputable def box119 : List (Fin 31) := [4,10,14,17,20,23,25]
private noncomputable def box120 : List (Fin 31) := [4,9,12,14,19,23,28]
private noncomputable def box121 : List (Fin 31) := [2,9,12,18,21,24,27]
private noncomputable def leaf26 : SignCertificate.Tree 31 := .leaf [(1953,box101),(124,box102),(1426,box100),(310,box103),(155,box104),(124,box105),(527,box52),(527,box106),(341,box107),(403,box108),(248,box109),(31,box110),(186,box111),(527,box112),(248,box113),(93,box114),(186,box115),(248,box116),(279,box117),(93,box118),(31,box119),(310,box120),(279,box121)] [] 1953
private theorem checked26 : leaf26.checkCount tally 6 593775 mask22 pos22 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 30 6 pos22 neg25 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf26 thresholdOK eq22 checked26
private noncomputable def box122 : List (Fin 31) := [6,9,11,13,17,19,24]
private noncomputable def pos27 := box122 :: pos25
private noncomputable def neg27 := box122 :: neg24
private noncomputable def mask27 := fullMask 1 box122 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box122 ||| a) eq25
private noncomputable def box123 : List (Fin 31) := [3,4,11,14,20,26,30]
private noncomputable def box124 : List (Fin 31) := [4,7,12,16,18,23,28]
private noncomputable def box125 : List (Fin 31) := [1,4,12,16,21,28,30]
private noncomputable def box126 : List (Fin 31) := [1,4,11,18,21,27,30]
private noncomputable def box127 : List (Fin 31) := [4,10,13,17,19,21,27]
private noncomputable def box128 : List (Fin 31) := [3,5,13,15,20,26,28]
private noncomputable def box129 : List (Fin 31) := [3,5,12,15,21,26,28]
private noncomputable def leaf28 : SignCertificate.Tree 31 := .leaf [(217,box100),(310,box122),(62,box123),(62,box124),(31,box125),(31,box126),(155,box67),(31,box127),(93,box17),(31,box128),(31,box129)] [(93,box0)] 217
private theorem checked28 : leaf28.checkCount tally 6 593775 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 30 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box130 : List (Fin 31) := [3,5,12,13,18,21,26]
private noncomputable def pos29 := box130 :: pos27
private noncomputable def neg29 := box130 :: neg24
private noncomputable def mask29 := fullMask 1 box130 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box130 ||| a) eq27
private noncomputable def box131 : List (Fin 31) := [4,9,11,17,19,22,27]
private noncomputable def box132 : List (Fin 31) := [4,7,10,15,20,24,27]
private noncomputable def box133 : List (Fin 31) := [1,11,14,16,19,27,28]
private noncomputable def box134 : List (Fin 31) := [1,8,13,17,19,23,30]
private noncomputable def box135 : List (Fin 31) := [1,7,9,16,19,28,30]
private noncomputable def box136 : List (Fin 31) := [1,7,11,17,19,25,30]
private noncomputable def box137 : List (Fin 31) := [4,8,10,15,19,23,28]
private noncomputable def box138 : List (Fin 31) := [4,7,11,16,20,23,27]
private noncomputable def box139 : List (Fin 31) := [2,7,10,14,20,23,30]
private noncomputable def box140 : List (Fin 31) := [5,6,11,16,19,23,28]
private noncomputable def box141 : List (Fin 31) := [4,6,11,15,20,23,28]
private noncomputable def box142 : List (Fin 31) := [4,6,10,14,17,24,30]
private noncomputable def box143 : List (Fin 31) := [2,8,11,16,17,24,30]
private noncomputable def box144 : List (Fin 31) := [2,9,10,17,20,24,28]
private noncomputable def box145 : List (Fin 31) := [4,8,10,11,19,24,30]
private noncomputable def box146 : List (Fin 31) := [6,11,14,16,19,20,27]
private noncomputable def box147 : List (Fin 31) := [1,10,11,14,20,27,29]
private noncomputable def box148 : List (Fin 31) := [1,8,9,14,20,27,30]
private noncomputable def leaf30 : SignCertificate.Tree 31 := .leaf [(12369,box100),(18879,box130),(5177,box52),(1054,box131),(5239,box132),(1550,box133),(2914,box134),(93,box135),(6510,box136),(5115,box137),(5022,box67),(899,box138),(1116,box139),(589,box140),(3503,box141),(3007,box142),(2387,box143),(3007,box144),(62,box145),(992,box146),(1333,box147),(2790,box148)] [] 18879
private theorem checked30 : leaf30.checkCount tally 6 593775 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 30 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box149 : List (Fin 31) := [1,3,7,17,19,21,30]
private noncomputable def pos31 := box149 :: pos29
private noncomputable def neg31 := box149 :: neg24
private noncomputable def mask31 := fullMask 1 box149 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box149 ||| a) eq29
private noncomputable def box150 : List (Fin 31) := [2,6,9,13,20,25,30]
private noncomputable def box151 : List (Fin 31) := [6,8,10,12,19,25,28]
private noncomputable def box152 : List (Fin 31) := [5,10,13,15,18,23,26]
private noncomputable def box153 : List (Fin 31) := [5,10,11,14,18,24,27]
private noncomputable def box154 : List (Fin 31) := [4,8,11,13,20,23,28]
private noncomputable def box155 : List (Fin 31) := [4,7,11,14,20,25,27]
private noncomputable def box156 : List (Fin 31) := [4,8,10,15,19,25,27]
private noncomputable def box157 : List (Fin 31) := [6,8,12,15,17,24,27]
private noncomputable def box158 : List (Fin 31) := [5,6,11,14,21,25,27]
private noncomputable def box159 : List (Fin 31) := [5,6,13,15,21,24,26]
private noncomputable def box160 : List (Fin 31) := [4,9,12,15,20,23,26]
private noncomputable def box161 : List (Fin 31) := [4,9,12,15,16,25,28]
private noncomputable def box162 : List (Fin 31) := [2,9,12,15,20,23,28]
private noncomputable def box163 : List (Fin 31) := [2,6,12,15,20,26,28]
private noncomputable def box164 : List (Fin 31) := [4,6,13,14,18,26,28]
private noncomputable def box165 : List (Fin 31) := [3,6,12,16,20,23,28]
private noncomputable def box166 : List (Fin 31) := [3,8,12,16,19,23,27]
private noncomputable def box167 : List (Fin 31) := [6,10,13,14,16,26,27]
private noncomputable def leaf32 : SignCertificate.Tree 31 := .leaf [(217,box150),(3224,box149),(2480,box100),(31,box151),(217,box67),(682,box152),(2046,box153),(1209,box154),(124,box155),(248,box156),(248,box157),(93,box158),(155,box159),(1023,box52),(868,box160),(279,box161),(217,box162),(558,box163),(744,box164),(217,box165),(31,box166),(465,box167)] [] 3472
private theorem checked32 : leaf32.checkCount tally 6 593775 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 30 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box168 : List (Fin 31) := [4,6,10,12,17,21,28]
private noncomputable def pos33 := box168 :: pos31
private noncomputable def neg33 := box168 :: neg24
private noncomputable def mask33 := fullMask 1 box168 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box168 ||| a) eq31
private noncomputable def box169 : List (Fin 31) := [3,9,14,16,18,24,26]
private noncomputable def box170 : List (Fin 31) := [6,9,13,14,17,23,27]
private noncomputable def box171 : List (Fin 31) := [4,7,14,15,19,24,26]
private noncomputable def box172 : List (Fin 31) := [1,8,11,14,20,24,30]
private noncomputable def box173 : List (Fin 31) := [1,7,11,13,19,27,30]
private noncomputable def box174 : List (Fin 31) := [3,9,12,15,18,24,27]
private noncomputable def box175 : List (Fin 31) := [1,10,15,18,20,23,27]
private noncomputable def box176 : List (Fin 31) := [3,11,13,15,19,23,26]
private noncomputable def box177 : List (Fin 31) := [1,5,9,15,20,27,30]
private noncomputable def box178 : List (Fin 31) := [3,7,15,18,19,23,26]
private noncomputable def box179 : List (Fin 31) := [3,5,9,14,18,26,30]
private noncomputable def box180 : List (Fin 31) := [5,10,11,14,20,23,26]
private noncomputable def box181 : List (Fin 31) := [3,7,13,17,18,24,27]
private noncomputable def box182 : List (Fin 31) := [3,7,14,16,20,23,26]
private noncomputable def box183 : List (Fin 31) := [3,7,14,18,20,24,25]
private noncomputable def box184 : List (Fin 31) := [2,9,13,18,19,25,26]
private noncomputable def box185 : List (Fin 31) := [1,8,13,19,20,25,27]
private noncomputable def box186 : List (Fin 31) := [2,7,14,17,19,24,27]
private noncomputable def leaf34 : SignCertificate.Tree 31 := .leaf [(3689,box100),(465,box169),(248,box170),(4557,box168),(186,box171),(682,box172),(1023,box173),(62,box174),(310,box175),(1240,box176),(1705,box177),(1054,box178),(496,box179),(651,box180),(1519,box52),(217,box181),(403,box182),(620,box183),(62,box184),(186,box185),(806,box186)] [] 4557
private theorem checked34 : leaf34.checkCount tally 6 593775 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 30 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box187 : List (Fin 31) := [5,7,9,15,18,21,26]
private noncomputable def pos35 := box187 :: pos33
private noncomputable def neg35 := box187 :: neg24
private noncomputable def mask35 : Nat := unionDigits% 31 1 1 mask18 [4,8,10,13,16,18,26] [2,4,8,11,15,20,30] [1,3,6,9,17,26,30] [6,9,11,13,17,19,24] [3,5,12,13,18,21,26] [1,3,7,17,19,21,30] [4,6,10,12,17,21,28] [5,7,9,15,18,21,26]
private theorem cached35 : fullMask 1 box187 ||| mask33 = mask35 := by decide +kernel
private theorem eq35 : fullUnion 1 pos35 = mask35 := (congrArg (fun a => fullMask 1 box187 ||| a) eq33).trans cached35
private noncomputable def box188 : List (Fin 31) := [1,3,12,15,20,28,30]
private noncomputable def box189 : List (Fin 31) := [1,9,13,15,19,26,28]
private noncomputable def box190 : List (Fin 31) := [4,9,11,13,19,23,28]
private noncomputable def box191 : List (Fin 31) := [4,10,11,13,19,24,27]
private noncomputable def box192 : List (Fin 31) := [3,6,11,14,20,24,28]
private noncomputable def box193 : List (Fin 31) := [3,6,12,13,18,23,30]
private noncomputable def box194 : List (Fin 31) := [4,6,12,16,19,23,27]
private noncomputable def box195 : List (Fin 31) := [1,6,12,14,17,28,30]
private noncomputable def box196 : List (Fin 31) := [1,6,12,18,19,23,30]
private noncomputable def box197 : List (Fin 31) := [3,10,12,14,19,23,27]
private noncomputable def box198 : List (Fin 31) := [1,4,13,17,20,24,30]
private noncomputable def box199 : List (Fin 31) := [1,4,11,13,21,27,30]
private noncomputable def box200 : List (Fin 31) := [1,8,13,17,20,23,28]
private noncomputable def box201 : List (Fin 31) := [1,6,13,17,20,25,28]
private noncomputable def box202 : List (Fin 31) := [1,4,11,17,20,25,30]
private noncomputable def box203 : List (Fin 31) := [1,3,11,17,20,27,30]
private noncomputable def box204 : List (Fin 31) := [4,6,9,15,17,23,30]
private noncomputable def box205 : List (Fin 31) := [4,7,10,13,17,23,30]
private noncomputable def box206 : List (Fin 31) := [3,6,10,13,20,26,28]
private noncomputable def box207 : List (Fin 31) := [2,6,13,17,20,23,27]
private noncomputable def leaf36 : SignCertificate.Tree 31 := .leaf [(5766,box100),(5456,box187),(248,box188),(31,box189),(899,box190),(1488,box191),(2263,box192),(93,box193),(992,box194),(1550,box195),(310,box196),(2139,box197),(527,box52),(1581,box198),(403,box199),(465,box200),(31,box201),(62,box202),(744,box203),(31,box204),(403,box205),(372,box206),(93,box207)] [] 5859
private theorem checked36 : leaf36.checkCount tally 6 593775 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 30 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box208 : List (Fin 31) := [3,9,10,16,17,24,26]
private noncomputable def pos37 := box208 :: pos35
private noncomputable def neg37 := box208 :: neg24
private noncomputable def mask37 := fullMask 1 box208 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box208 ||| a) eq35
private noncomputable def box209 : List (Fin 31) := [2,5,8,13,18,26,30]
private noncomputable def box210 : List (Fin 31) := [4,11,14,15,19,21,26]
private noncomputable def box211 : List (Fin 31) := [6,10,14,16,18,20,26]
private noncomputable def box212 : List (Fin 31) := [2,7,14,18,20,23,25]
private noncomputable def box213 : List (Fin 31) := [1,6,14,17,20,23,28]
private noncomputable def box214 : List (Fin 31) := [2,7,11,16,19,23,28]
private noncomputable def box215 : List (Fin 31) := [1,7,13,16,20,23,28]
private noncomputable def box216 : List (Fin 31) := [1,6,10,15,21,26,28]
private noncomputable def box217 : List (Fin 31) := [1,4,9,14,20,26,30]
private noncomputable def box218 : List (Fin 31) := [1,7,10,15,18,24,30]
private noncomputable def box219 : List (Fin 31) := [4,6,11,15,18,21,30]
private noncomputable def box220 : List (Fin 31) := [3,5,11,17,20,23,27]
private noncomputable def box221 : List (Fin 31) := [3,10,13,15,19,23,25]
private noncomputable def box222 : List (Fin 31) := [3,10,12,14,18,23,27]
private noncomputable def box223 : List (Fin 31) := [5,7,11,14,19,23,27]
private noncomputable def box224 : List (Fin 31) := [4,8,14,17,18,20,28]
private noncomputable def box225 : List (Fin 31) := [3,8,13,17,19,21,27]
private noncomputable def box226 : List (Fin 31) := [1,8,10,13,18,25,30]
private noncomputable def box227 : List (Fin 31) := [1,6,13,18,19,25,28]
private noncomputable def box228 : List (Fin 31) := [1,5,10,13,20,25,30]
private noncomputable def box229 : List (Fin 31) := [3,6,11,13,19,25,28]
private noncomputable def box230 : List (Fin 31) := [4,7,12,14,19,23,27]
private noncomputable def box231 : List (Fin 31) := [2,7,11,14,20,25,27]
private noncomputable def box232 : List (Fin 31) := [3,10,13,17,18,21,27]
private noncomputable def box233 : List (Fin 31) := [2,7,12,15,19,23,28]
private noncomputable def box234 : List (Fin 31) := [1,9,12,15,20,23,28]
private noncomputable def leaf38 : SignCertificate.Tree 31 := .leaf [(52359,box52),(19592,box209),(5580,box210),(2759,box211),(1581,box212),(13082,box213),(2852,box214),(15283,box215),(25947,box216),(31465,box208),(14694,box217),(47678,box100),(16213,box218),(37541,box219),(15624,box220),(1488,box221),(1085,box222),(2449,box223),(8897,box224),(21886,box225),(1984,box226),(1302,box227),(10013,box228),(19406,box229),(33325,box230),(16585,box231),(9083,box232),(11749,box233),(1519,box234)] [] 100037
private theorem checked38 : leaf38.checkCount tally 6 593775 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 30 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box235 : List (Fin 31) := [1,7,11,13,19,21,30]
private noncomputable def box236 : List (Fin 31) := [1,7,10,17,20,23,27]
private noncomputable def box237 : List (Fin 31) := [1,7,10,16,18,21,30]
private noncomputable def box238 : List (Fin 31) := [1,7,10,14,20,26,27]
private noncomputable def box239 : List (Fin 31) := [1,6,11,13,20,25,28]
private noncomputable def box240 : List (Fin 31) := [2,8,11,14,22,24,25]
private noncomputable def box241 : List (Fin 31) := [2,4,5,17,22,26,28]
private noncomputable def box242 : List (Fin 31) := [2,4,5,15,21,24,30]
private noncomputable def box243 : List (Fin 31) := [8,12,14,16,17,18,25]
private noncomputable def box244 : List (Fin 31) := [0,12,14,16,17,23,29]
private noncomputable def box245 : List (Fin 31) := [0,8,11,15,18,26,29]
private noncomputable def box246 : List (Fin 31) := [0,7,12,17,18,25,29]
private noncomputable def box247 : List (Fin 31) := [0,9,14,16,21,22,28]
private noncomputable def box248 : List (Fin 31) := [0,9,12,16,21,23,28]
private noncomputable def box249 : List (Fin 31) := [0,7,9,14,21,23,30]
private noncomputable def box250 : List (Fin 31) := [3,5,9,11,16,26,29]
private noncomputable def box251 : List (Fin 31) := [3,8,9,14,19,24,27]
private noncomputable def box252 : List (Fin 31) := [3,5,7,9,19,26,30]
private noncomputable def box253 : List (Fin 31) := [2,6,9,12,19,23,29]
private noncomputable def box254 : List (Fin 31) := [3,6,9,12,20,25,27]
private noncomputable def box255 : List (Fin 31) := [3,6,8,16,19,25,27]
private noncomputable def leaf39 : SignCertificate.Tree 31 := .leaf [(1178,box235),(1581,box236),(403,box237),(310,box238),(1519,box239),(682,box240),(1364,box241),(2945,box242),(1457,box243),(589,box244),(1333,box245),(899,box246),(1240,box247),(868,box248),(62,box249),(279,box250),(1364,box251),(403,box252),(1891,box253),(1581,box254),(155,box255)] [] 4991
private theorem checked39 : leaf39.checkCount tally 6 593775 mask37 pos37 neg24 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 30 6 pos37 neg24 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf39 thresholdOK eq37 checked39
private theorem ok37 : SignCertificate.Excludes 30 6 pos35 neg24 := SignCertificate.splitExcludes box208 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 30 6 pos33 neg24 := SignCertificate.splitExcludes box187 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 30 6 pos31 neg24 := SignCertificate.splitExcludes box168 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 30 6 pos29 neg24 := SignCertificate.splitExcludes box149 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 30 6 pos27 neg24 := SignCertificate.splitExcludes box130 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 30 6 pos25 neg24 := SignCertificate.splitExcludes box122 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 30 6 pos22 neg24 := SignCertificate.splitExcludes box101 (by decide) ok27 ok26
private noncomputable def box256 : List (Fin 31) := [1,3,6,11,16,26,30]
private noncomputable def pos40 := box256 :: pos24
private noncomputable def neg40 := box256 :: neg17
private noncomputable def mask40 := fullMask 1 box256 ||| mask24
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box256 ||| a) eq24
private noncomputable def box257 : List (Fin 31) := [7,8,14,15,20,23,25]
private noncomputable def box258 : List (Fin 31) := [7,9,13,15,20,22,25]
private noncomputable def box259 : List (Fin 31) := [2,7,14,18,20,23,28]
private noncomputable def box260 : List (Fin 31) := [2,7,13,17,20,24,28]
private noncomputable def box261 : List (Fin 31) := [4,9,13,15,18,23,27]
private noncomputable def box262 : List (Fin 31) := [4,10,12,15,18,23,27]
private noncomputable def box263 : List (Fin 31) := [7,8,12,15,18,21,28]
private noncomputable def box264 : List (Fin 31) := [2,8,14,15,20,24,28]
private noncomputable def box265 : List (Fin 31) := [2,8,13,15,21,24,28]
private noncomputable def box266 : List (Fin 31) := [2,7,13,18,20,25,27]
private noncomputable def box267 : List (Fin 31) := [5,9,14,17,19,22,25]
private noncomputable def box268 : List (Fin 31) := [8,10,14,16,19,21,25]
private noncomputable def box269 : List (Fin 31) := [2,10,14,17,20,23,27]
private noncomputable def box270 : List (Fin 31) := [5,8,10,17,19,23,27]
private noncomputable def leaf41 : SignCertificate.Tree 31 := .leaf [(434,box256),(124,box17),(31,box257),(31,box258),(155,box259),(93,box260),(310,box52),(124,box127),(124,box261),(62,box262),(62,box263),(31,box67),(62,box264),(31,box265),(31,box266),(62,box267),(93,box268),(31,box269),(31,box270)] [] 434
private theorem checked41 : leaf41.checkCount tally 6 593775 mask24 pos24 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 30 6 pos24 neg40 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf41 thresholdOK eq24 checked41
private noncomputable def box271 : List (Fin 31) := [6,10,12,13,16,18,23]
private noncomputable def pos42 := box271 :: pos40
private noncomputable def neg42 := box271 :: neg17
private noncomputable def mask42 := fullMask 1 box271 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box271 ||| a) eq40
private noncomputable def box272 : List (Fin 31) := [4,8,11,14,17,26,28]
private noncomputable def box273 : List (Fin 31) := [2,4,12,14,20,27,30]
private noncomputable def box274 : List (Fin 31) := [2,4,11,16,20,26,30]
private noncomputable def box275 : List (Fin 31) := [2,4,11,14,22,26,30]
private noncomputable def box276 : List (Fin 31) := [4,9,11,15,20,24,26]
private noncomputable def box277 : List (Fin 31) := [2,8,11,17,23,24,27]
private noncomputable def box278 : List (Fin 31) := [2,7,14,17,20,24,27]
private noncomputable def box279 : List (Fin 31) := [2,4,9,15,23,26,30]
private noncomputable def box280 : List (Fin 31) := [2,7,9,15,20,24,30]
private noncomputable def box281 : List (Fin 31) := [2,9,11,15,20,25,28]
private noncomputable def leaf43 : SignCertificate.Tree 31 := .leaf [(651,box17),(651,box271),(186,box272),(434,box67),(31,box273),(279,box274),(31,box275),(217,box52),(93,box276),(31,box277),(155,box278),(31,box279),(62,box280),(31,box281)] [] 651
private theorem checked43 : leaf43.checkCount tally 6 593775 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 30 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box282 : List (Fin 31) := [2,6,9,13,17,19,30]
private noncomputable def pos44 := box282 :: pos42
private noncomputable def neg44 := box282 :: neg17
private noncomputable def mask44 := fullMask 1 box282 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box282 ||| a) eq42
private noncomputable def box283 : List (Fin 31) := [3,8,11,14,20,23,28]
private noncomputable def box284 : List (Fin 31) := [4,10,12,16,18,23,26]
private noncomputable def box285 : List (Fin 31) := [3,10,11,16,21,23,26]
private noncomputable def box286 : List (Fin 31) := [1,10,14,15,21,25,28]
private noncomputable def box287 : List (Fin 31) := [4,8,14,15,20,24,25]
private noncomputable def box288 : List (Fin 31) := [4,8,11,16,18,23,27]
private noncomputable def box289 : List (Fin 31) := [4,7,11,14,21,23,27]
private noncomputable def box290 : List (Fin 31) := [7,10,11,14,18,24,26]
private noncomputable def box291 : List (Fin 31) := [4,10,12,14,19,24,26]
private noncomputable def box292 : List (Fin 31) := [1,8,14,16,20,26,28]
private noncomputable def box293 : List (Fin 31) := [1,7,11,18,24,25,28]
private noncomputable def box294 : List (Fin 31) := [1,10,12,17,20,25,28]
private noncomputable def box295 : List (Fin 31) := [1,11,14,17,21,24,27]
private noncomputable def leaf45 : SignCertificate.Tree 31 := .leaf [(651,box17),(744,box67),(62,box283),(1085,box282),(527,box284),(434,box52),(31,box6),(93,box285),(155,box286),(279,box169),(186,box287),(124,box288),(155,box289),(31,box290),(93,box291),(62,box292),(31,box293),(31,box294),(31,box295)] [] 1085
private theorem checked45 : leaf45.checkCount tally 6 593775 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 30 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box296 : List (Fin 31) := [1,4,13,16,20,23,26]
private noncomputable def pos46 := box296 :: pos44
private noncomputable def neg46 := box296 :: neg17
private noncomputable def mask46 := fullMask 1 box296 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box296 ||| a) eq44
private noncomputable def box297 : List (Fin 31) := [2,6,9,13,21,25,30]
private noncomputable def box298 : List (Fin 31) := [3,9,11,14,17,22,30]
private noncomputable def box299 : List (Fin 31) := [2,7,10,14,18,27,29]
private noncomputable def box300 : List (Fin 31) := [5,7,10,15,18,24,27]
private noncomputable def box301 : List (Fin 31) := [5,8,10,14,18,24,27]
private noncomputable def box302 : List (Fin 31) := [5,9,12,15,17,21,28]
private noncomputable def box303 : List (Fin 31) := [2,8,11,14,17,25,30]
private noncomputable def box304 : List (Fin 31) := [5,8,10,15,19,21,28]
private noncomputable def box305 : List (Fin 31) := [5,8,11,15,18,21,28]
private noncomputable def box306 : List (Fin 31) := [6,8,12,15,17,21,28]
private noncomputable def box307 : List (Fin 31) := [2,6,10,14,19,25,30]
private noncomputable def box308 : List (Fin 31) := [3,6,10,15,18,27,28]
private noncomputable def box309 : List (Fin 31) := [3,6,11,14,19,25,28]
private noncomputable def box310 : List (Fin 31) := [3,7,11,15,19,21,30]
private noncomputable def box311 : List (Fin 31) := [3,7,9,12,17,27,30]
private noncomputable def box312 : List (Fin 31) := [2,7,10,17,20,24,28]
private noncomputable def box313 : List (Fin 31) := [2,8,11,17,18,22,30]
private noncomputable def box314 : List (Fin 31) := [3,10,12,17,19,21,27]
private noncomputable def box315 : List (Fin 31) := [2,7,9,14,19,25,30]
private noncomputable def box316 : List (Fin 31) := [2,7,9,15,17,27,30]
private noncomputable def leaf47 : SignCertificate.Tree 31 := .leaf [(124,box297),(1023,box17),(3906,box296),(155,box298),(620,box299),(961,box300),(248,box301),(2263,box52),(465,box302),(744,box303),(31,box304),(806,box305),(186,box306),(744,box307),(403,box308),(961,box309),(372,box310),(527,box311),(434,box312),(868,box313),(465,box314),(310,box315),(62,box316),(620,box67)] [] 3906
private theorem checked47 : leaf47.checkCount tally 6 593775 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 30 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box317 : List (Fin 31) := [2,4,8,14,18,26,28]
private noncomputable def pos48 := box317 :: pos46
private noncomputable def neg48 := box317 :: neg17
private noncomputable def mask48 : Nat := unionDigits% 31 1 1 mask18 [4,8,10,13,16,18,26] [2,4,8,11,15,20,30] [0,2,8,16,22,25,29] [1,3,6,11,16,26,30] [6,10,12,13,16,18,23] [2,6,9,13,17,19,30] [1,4,13,16,20,23,26] [2,4,8,14,18,26,28]
private theorem cached48 : fullMask 1 box317 ||| mask46 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box317 ||| a) eq46).trans cached48
private noncomputable def box318 : List (Fin 31) := [1,5,15,16,19,25,30]
private noncomputable def box319 : List (Fin 31) := [3,7,13,17,20,21,27]
private noncomputable def box320 : List (Fin 31) := [3,6,11,16,20,23,27]
private noncomputable def box321 : List (Fin 31) := [1,10,13,17,20,21,30]
private noncomputable def box322 : List (Fin 31) := [1,9,11,16,19,23,30]
private noncomputable def box323 : List (Fin 31) := [6,7,14,17,19,21,25]
private noncomputable def box324 : List (Fin 31) := [6,10,12,15,19,21,25]
private noncomputable def box325 : List (Fin 31) := [1,7,11,13,21,25,30]
private noncomputable def box326 : List (Fin 31) := [3,7,13,15,17,25,27]
private noncomputable def box327 : List (Fin 31) := [3,7,10,15,20,23,27]
private noncomputable def leaf49 : SignCertificate.Tree 31 := .leaf [(31,box318),(217,box317),(217,box52),(31,box319),(93,box320),(62,box321),(93,box322),(62,box323),(31,box324),(31,box325),(62,box326),(31,box327)] [] 217
private theorem checked49 : leaf49.checkCount tally 6 593775 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 30 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box328 : List (Fin 31) := [4,7,11,13,19,21,28]
private noncomputable def box329 : List (Fin 31) := [3,7,13,16,19,20,28]
private noncomputable def box330 : List (Fin 31) := [3,7,11,16,18,24,26]
private noncomputable def box331 : List (Fin 31) := [2,11,13,17,18,23,26]
private noncomputable def box332 : List (Fin 31) := [3,8,11,14,20,23,26]
private noncomputable def box333 : List (Fin 31) := [1,7,12,17,20,24,28]
private noncomputable def box334 : List (Fin 31) := [1,4,12,18,20,24,30]
private noncomputable def box335 : List (Fin 31) := [4,6,10,15,17,23,28]
private noncomputable def box336 : List (Fin 31) := [2,7,10,14,18,23,30]
private noncomputable def box337 : List (Fin 31) := [4,6,10,14,18,23,28]
private noncomputable def box338 : List (Fin 31) := [2,6,12,14,16,26,30]
private noncomputable def box339 : List (Fin 31) := [2,6,10,14,17,26,30]
private noncomputable def box340 : List (Fin 31) := [4,6,11,16,20,22,26]
private noncomputable def box341 : List (Fin 31) := [4,8,13,16,19,20,26]
private noncomputable def box342 : List (Fin 31) := [2,6,12,16,19,21,30]
private noncomputable def box343 : List (Fin 31) := [2,10,14,16,19,22,26]
private noncomputable def box344 : List (Fin 31) := [3,9,11,16,18,21,27]
private noncomputable def box345 : List (Fin 31) := [4,7,11,14,17,23,27]
private noncomputable def box346 : List (Fin 31) := [1,8,11,13,18,25,30]
private noncomputable def box347 : List (Fin 31) := [2,6,12,15,20,24,28]
private noncomputable def box348 : List (Fin 31) := [3,6,13,15,20,23,26]
private noncomputable def box349 : List (Fin 31) := [1,5,10,15,20,25,30]
private noncomputable def box350 : List (Fin 31) := [2,10,12,16,18,23,27]
private noncomputable def box351 : List (Fin 31) := [4,9,13,16,17,21,26]
private noncomputable def box352 : List (Fin 31) := [2,7,13,16,19,23,27]
private noncomputable def leaf50 : SignCertificate.Tree 31 := .leaf [(2883,box52),(1581,box67),(93,box328),(155,box329),(93,box330),(186,box331),(93,box332),(620,box333),(2759,box17),(341,box334),(651,box335),(651,box336),(837,box337),(31,box338),(1488,box339),(155,box340),(868,box341),(31,box342),(806,box343),(1581,box344),(1519,box345),(1705,box346),(1488,box347),(744,box348),(961,box349),(31,box350),(961,box351),(713,box352)] [] 5425
private theorem checked50 : leaf50.checkCount tally 6 593775 mask48 pos48 neg17 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 30 6 pos48 neg17 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf50 thresholdOK eq48 checked50
private theorem ok48 : SignCertificate.Excludes 30 6 pos46 neg17 := SignCertificate.splitExcludes box317 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 30 6 pos44 neg17 := SignCertificate.splitExcludes box296 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 30 6 pos42 neg17 := SignCertificate.splitExcludes box282 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 30 6 pos40 neg17 := SignCertificate.splitExcludes box271 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 30 6 pos24 neg17 := SignCertificate.splitExcludes box256 (by decide) ok42 ok41
private theorem ok24 : SignCertificate.Excludes 30 6 pos22 neg17 := SignCertificate.splitExcludes box100 (by decide) ok40 ok25
private theorem ok22 : SignCertificate.Excludes 30 6 pos20 neg17 := SignCertificate.splitExcludes box86 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 30 6 pos18 neg17 := SignCertificate.splitExcludes box76 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 30 6 pos15 neg17 := SignCertificate.splitExcludes box68 (by decide) ok20 ok19
private noncomputable def box353 : List (Fin 31) := [1,2,6,11,17,26,30]
private noncomputable def pos51 := box353 :: pos17
private noncomputable def neg51 := box353 :: neg12
private noncomputable def mask51 := fullMask 1 box353 ||| mask17
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box353 ||| a) eq17
private noncomputable def box354 : List (Fin 31) := [4,8,10,14,21,24,28]
private noncomputable def box355 : List (Fin 31) := [4,9,10,14,20,24,28]
private noncomputable def box356 : List (Fin 31) := [3,9,13,14,21,23,28]
private noncomputable def box357 : List (Fin 31) := [4,8,14,15,19,23,27]
private noncomputable def box358 : List (Fin 31) := [5,7,13,15,20,23,27]
private noncomputable def box359 : List (Fin 31) := [5,7,12,15,21,23,27]
private noncomputable def box360 : List (Fin 31) := [4,8,13,15,18,23,28]
private noncomputable def box361 : List (Fin 31) := [4,10,15,16,18,21,28]
private noncomputable def box362 : List (Fin 31) := [6,8,14,16,19,21,27]
private noncomputable def box363 : List (Fin 31) := [3,8,12,15,21,25,27]
private noncomputable def box364 : List (Fin 31) := [6,10,13,16,20,22,25]
private noncomputable def box365 : List (Fin 31) := [3,10,14,16,20,22,27]
private noncomputable def box366 : List (Fin 31) := [5,9,13,16,20,24,25]
private noncomputable def box367 : List (Fin 31) := [3,7,13,15,20,24,28]
private noncomputable def box368 : List (Fin 31) := [4,7,13,18,19,23,27]
private noncomputable def box369 : List (Fin 31) := [3,7,12,16,20,24,28]
private noncomputable def box370 : List (Fin 31) := [4,10,12,16,18,23,27]
private noncomputable def box371 : List (Fin 31) := [5,9,14,18,19,23,25]
private noncomputable def box372 : List (Fin 31) := [4,7,12,15,18,25,28]
private noncomputable def box373 : List (Fin 31) := [5,10,13,15,18,21,28]
private noncomputable def leaf52 : SignCertificate.Tree 31 := .leaf [(1736,box17),(4123,box353),(62,box354),(527,box355),(2387,box52),(372,box356),(744,box357),(310,box358),(31,box359),(620,box360),(403,box361),(837,box362),(124,box363),(930,box364),(806,box365),(62,box366),(837,box367),(434,box368),(248,box369),(837,box370),(775,box371),(496,box372),(558,box373)] [] 4123
private theorem checked52 : leaf52.checkCount tally 6 593775 mask17 pos17 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 30 6 pos17 neg51 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf52 thresholdOK eq17 checked52
private noncomputable def box374 : List (Fin 31) := [1,5,7,11,14,21,30]
private noncomputable def pos53 := box374 :: pos51
private noncomputable def neg53 := box374 :: neg12
private noncomputable def mask53 := fullMask 1 box374 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box374 ||| a) eq51
private noncomputable def box375 : List (Fin 31) := [4,10,14,15,18,25,26]
private noncomputable def box376 : List (Fin 31) := [2,8,15,17,20,23,28]
private noncomputable def box377 : List (Fin 31) := [3,10,14,17,19,23,26]
private noncomputable def box378 : List (Fin 31) := [3,6,13,17,20,24,28]
private noncomputable def box379 : List (Fin 31) := [2,9,13,18,20,24,27]
private noncomputable def box380 : List (Fin 31) := [4,6,12,17,20,25,27]
private noncomputable def box381 : List (Fin 31) := [4,6,15,16,18,25,28]
private noncomputable def box382 : List (Fin 31) := [2,9,14,16,20,26,27]
private noncomputable def box383 : List (Fin 31) := [3,10,12,16,18,26,27]
private noncomputable def box384 : List (Fin 31) := [4,10,12,15,19,24,26]
private noncomputable def box385 : List (Fin 31) := [4,9,10,16,18,24,28]
private noncomputable def box386 : List (Fin 31) := [4,8,13,16,18,23,27]
private noncomputable def box387 : List (Fin 31) := [4,10,12,16,19,23,26]
private noncomputable def box388 : List (Fin 31) := [4,8,10,16,19,23,28]
private noncomputable def box389 : List (Fin 31) := [4,6,12,15,19,26,28]
private noncomputable def box390 : List (Fin 31) := [3,10,13,15,17,25,28]
private noncomputable def box391 : List (Fin 31) := [2,10,13,17,18,26,28]
private noncomputable def leaf54 : SignCertificate.Tree 31 := .leaf [(620,box17),(1085,box374),(124,box375),(465,box52),(341,box376),(31,box377),(248,box378),(186,box379),(93,box380),(62,box381),(217,box382),(155,box383),(155,box6),(93,box384),(93,box385),(279,box386),(217,box387),(62,box388),(62,box389),(31,box390),(186,box391)] [] 1085
private theorem checked54 : leaf54.checkCount tally 6 593775 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 30 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box392 : List (Fin 31) := [1,2,9,14,16,23,30]
private noncomputable def pos55 := box392 :: pos53
private noncomputable def neg55 := box392 :: neg12
private noncomputable def mask55 := fullMask 1 box392 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box392 ||| a) eq53
private noncomputable def box393 : List (Fin 31) := [6,7,13,15,18,22,28]
private noncomputable def box394 : List (Fin 31) := [5,7,11,15,20,22,28]
private noncomputable def box395 : List (Fin 31) := [4,8,12,13,18,26,28]
private noncomputable def box396 : List (Fin 31) := [4,10,11,16,18,22,28]
private noncomputable def box397 : List (Fin 31) := [4,8,12,15,18,24,27]
private noncomputable def box398 : List (Fin 31) := [6,10,13,15,19,21,26]
private noncomputable def box399 : List (Fin 31) := [5,10,12,18,19,21,26]
private noncomputable def box400 : List (Fin 31) := [3,6,13,18,21,24,27]
private noncomputable def box401 : List (Fin 31) := [3,7,11,17,20,25,27]
private noncomputable def box402 : List (Fin 31) := [5,6,13,15,18,25,28]
private noncomputable def box403 : List (Fin 31) := [4,6,10,17,19,26,28]
private noncomputable def box404 : List (Fin 31) := [5,7,11,13,20,24,28]
private noncomputable def box405 : List (Fin 31) := [5,11,12,16,18,21,27]
private noncomputable def box406 : List (Fin 31) := [6,11,13,17,18,20,27]
private noncomputable def box407 : List (Fin 31) := [4,6,12,17,20,24,27]
private noncomputable def box408 : List (Fin 31) := [4,6,13,18,21,25,26]
private noncomputable def box409 : List (Fin 31) := [6,8,13,17,18,22,26]
private noncomputable def leaf56 : SignCertificate.Tree 31 := .leaf [(899,box17),(1736,box392),(248,box393),(527,box394),(837,box52),(248,box395),(62,box396),(527,box397),(372,box398),(31,box399),(31,box400),(806,box401),(62,box402),(434,box403),(155,box404),(124,box405),(62,box406),(186,box407),(279,box408),(62,box409)] [] 1736
private theorem checked56 : leaf56.checkCount tally 6 593775 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 30 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box410 : List (Fin 31) := [4,7,10,13,15,18,27]
private noncomputable def pos57 := box410 :: pos55
private noncomputable def neg57 := box410 :: neg12
private noncomputable def mask57 := fullMask 1 box410 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box410 ||| a) eq55
private noncomputable def box411 : List (Fin 31) := [2,5,15,17,22,26,28]
private noncomputable def box412 : List (Fin 31) := [2,6,14,17,23,24,28]
private noncomputable def box413 : List (Fin 31) := [2,6,11,16,22,23,30]
private noncomputable def box414 : List (Fin 31) := [2,12,15,17,22,23,26]
private noncomputable def box415 : List (Fin 31) := [2,12,16,19,20,23,26]
private noncomputable def box416 : List (Fin 31) := [2,5,11,16,20,25,30]
private noncomputable def box417 : List (Fin 31) := [2,10,11,17,20,24,28]
private noncomputable def leaf58 : SignCertificate.Tree 31 := .leaf [(217,box17),(310,box410),(93,box6),(31,box411),(31,box412),(31,box413),(155,box52),(31,box414),(31,box415),(31,box416),(31,box417)] [(31,box67)] 217
private theorem checked58 : leaf58.checkCount tally 6 593775 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 30 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box418 : List (Fin 31) := [1,5,10,15,20,21,25]
private noncomputable def pos59 := box418 :: pos57
private noncomputable def neg59 := box418 :: neg12
private noncomputable def mask59 := fullMask 1 box418 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box418 ||| a) eq57
private noncomputable def box419 : List (Fin 31) := [3,7,9,14,17,27,30]
private noncomputable def box420 : List (Fin 31) := [3,6,11,14,18,24,30]
private noncomputable def box421 : List (Fin 31) := [2,7,13,16,19,26,28]
private noncomputable def box422 : List (Fin 31) := [4,8,13,15,17,23,28]
private noncomputable def box423 : List (Fin 31) := [4,8,11,13,18,27,28]
private noncomputable def box424 : List (Fin 31) := [4,8,12,16,18,23,27]
private noncomputable def box425 : List (Fin 31) := [4,10,13,14,18,23,27]
private noncomputable def box426 : List (Fin 31) := [2,7,11,14,18,26,30]
private noncomputable def box427 : List (Fin 31) := [2,4,12,17,19,27,30]
private noncomputable def box428 : List (Fin 31) := [3,8,11,16,18,24,28]
private noncomputable def box429 : List (Fin 31) := [3,7,14,17,19,22,28]
private noncomputable def leaf60 : SignCertificate.Tree 31 := .leaf [(62,box17),(248,box418),(62,box419),(31,box420),(155,box52),(62,box421),(62,box422),(31,box423),(31,box424),(31,box425),(62,box426),(62,box427),(31,box428),(31,box429)] [] 217
private theorem checked60 : leaf60.checkCount tally 6 593775 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 30 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box430 : List (Fin 31) := [2,5,7,14,17,23,27]
private noncomputable def pos61 := box430 :: pos59
private noncomputable def neg61 := box430 :: neg12
private noncomputable def mask61 := fullMask 1 box430 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box430 ||| a) eq59
private noncomputable def box431 : List (Fin 31) := [4,10,14,16,20,21,26]
private noncomputable def box432 : List (Fin 31) := [9,11,13,16,18,20,26]
private noncomputable def box433 : List (Fin 31) := [4,8,12,15,18,20,30]
private noncomputable def box434 : List (Fin 31) := [4,10,11,14,19,22,28]
private noncomputable def box435 : List (Fin 31) := [4,9,13,14,16,26,28]
private noncomputable def box436 : List (Fin 31) := [1,11,13,18,20,25,28]
private noncomputable def box437 : List (Fin 31) := [4,9,11,16,18,20,30]
private noncomputable def leaf62 : SignCertificate.Tree 31 := .leaf [(186,box17),(248,box430),(186,box52),(31,box431),(62,box432),(31,box433),(31,box434),(93,box435),(62,box436),(31,box437)] [] 217
private theorem checked62 : leaf62.checkCount tally 6 593775 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 30 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box438 : List (Fin 31) := [1,3,7,16,20,25,27]
private noncomputable def pos63 := box438 :: pos61
private noncomputable def neg63 := box438 :: neg12
private noncomputable def mask63 := fullMask 1 box438 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box438 ||| a) eq61
private noncomputable def box439 : List (Fin 31) := [2,9,12,15,18,22,30]
private noncomputable def box440 : List (Fin 31) := [3,4,13,16,21,23,30]
private noncomputable def box441 : List (Fin 31) := [5,10,11,14,18,23,27]
private noncomputable def box442 : List (Fin 31) := [5,6,11,15,19,21,30]
private noncomputable def box443 : List (Fin 31) := [6,10,12,14,17,21,28]
private noncomputable def box444 : List (Fin 31) := [2,8,11,14,18,24,30]
private noncomputable def box445 : List (Fin 31) := [5,11,13,14,18,19,30]
private noncomputable def box446 : List (Fin 31) := [6,9,13,14,18,19,30]
private noncomputable def box447 : List (Fin 31) := [4,9,12,14,19,23,27]
private noncomputable def box448 : List (Fin 31) := [4,9,11,15,18,22,28]
private noncomputable def box449 : List (Fin 31) := [4,8,14,15,19,23,26]
private noncomputable def box450 : List (Fin 31) := [3,11,14,15,19,23,26]
private noncomputable def box451 : List (Fin 31) := [2,11,13,16,17,22,30]
private noncomputable def box452 : List (Fin 31) := [6,8,11,15,19,23,26]
private noncomputable def box453 : List (Fin 31) := [2,9,14,16,19,23,28]
private noncomputable def leaf64 : SignCertificate.Tree 31 := .leaf [(806,box17),(2077,box439),(155,box440),(9486,box438),(310,box441),(5766,box52),(589,box442),(1984,box443),(744,box444),(682,box445),(1519,box446),(155,box447),(1178,box448),(403,box449),(682,box450),(682,box451),(1643,box452),(31,box453)] [(62,box67)] 6510
private theorem checked64 : leaf64.checkCount tally 6 593775 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 30 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box454 : List (Fin 31) := [1,7,11,16,18,21,25]
private noncomputable def pos65 := box454 :: pos63
private noncomputable def neg65 := box454 :: neg12
private noncomputable def mask65 : Nat := unionDigits% 31 1 1 mask17 [1,2,6,11,17,26,30] [1,5,7,11,14,21,30] [1,2,9,14,16,23,30] [4,7,10,13,15,18,27] [1,5,10,15,20,21,25] [2,5,7,14,17,23,27] [1,3,7,16,20,25,27] [1,7,11,16,18,21,25]
private theorem cached65 : fullMask 1 box454 ||| mask63 = mask65 := by decide +kernel
private theorem eq65 : fullUnion 1 pos65 = mask65 := (congrArg (fun a => fullMask 1 box454 ||| a) eq63).trans cached65
private noncomputable def box455 : List (Fin 31) := [2,4,10,14,21,28,30]
private noncomputable def box456 : List (Fin 31) := [3,4,10,15,20,26,30]
private noncomputable def box457 : List (Fin 31) := [2,6,8,14,20,28,30]
private noncomputable def box458 : List (Fin 31) := [3,6,10,14,17,26,30]
private noncomputable def box459 : List (Fin 31) := [3,6,10,14,22,27,28]
private noncomputable def box460 : List (Fin 31) := [5,6,10,14,19,27,28]
private noncomputable def box461 : List (Fin 31) := [2,8,13,14,20,26,28]
private noncomputable def box462 : List (Fin 31) := [4,6,12,15,20,23,28]
private noncomputable def box463 : List (Fin 31) := [3,9,12,15,17,24,28]
private noncomputable def box464 : List (Fin 31) := [4,6,13,15,18,25,28]
private noncomputable def leaf66 : SignCertificate.Tree 31 := .leaf [(31,box17),(713,box454),(31,box455),(403,box52),(217,box456),(62,box457),(124,box458),(31,box459),(31,box460),(62,box461),(93,box462),(31,box463),(93,box464)] [] 434
private theorem checked66 : leaf66.checkCount tally 6 593775 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 30 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box465 : List (Fin 31) := [2,8,13,16,17,18,23]
private noncomputable def pos67 := box465 :: pos65
private noncomputable def neg67 := box465 :: neg12
private noncomputable def mask67 := fullMask 1 box465 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box465 ||| a) eq65
private noncomputable def box466 : List (Fin 31) := [1,6,10,15,20,28,30]
private noncomputable def box467 : List (Fin 31) := [3,6,11,15,19,27,28]
private noncomputable def box468 : List (Fin 31) := [4,7,11,15,20,24,27]
private noncomputable def box469 : List (Fin 31) := [3,5,7,16,21,26,30]
private noncomputable def box470 : List (Fin 31) := [3,7,10,14,20,26,28]
private noncomputable def box471 : List (Fin 31) := [4,6,10,13,21,26,28]
private noncomputable def box472 : List (Fin 31) := [2,6,11,14,19,25,30]
private noncomputable def box473 : List (Fin 31) := [4,7,9,14,19,27,28]
private noncomputable def box474 : List (Fin 31) := [1,5,12,15,21,27,30]
private noncomputable def box475 : List (Fin 31) := [1,7,12,15,19,26,30]
private noncomputable def box476 : List (Fin 31) := [4,7,13,14,19,25,27]
private noncomputable def leaf68 : SignCertificate.Tree 31 := .leaf [(248,box466),(496,box17),(806,box465),(806,box52),(124,box467),(434,box468),(62,box469),(186,box470),(124,box6),(279,box471),(62,box472),(31,box473),(31,box474),(31,box475),(124,box476)] [] 868
private theorem checked68 : leaf68.checkCount tally 6 593775 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 30 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box477 : List (Fin 31) := [3,6,7,14,16,20,28]
private noncomputable def pos69 := box477 :: pos67
private noncomputable def neg69 := box477 :: neg12
private noncomputable def mask69 := fullMask 1 box477 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box477 ||| a) eq67
private noncomputable def box478 : List (Fin 31) := [1,11,13,15,18,24,30]
private noncomputable def box479 : List (Fin 31) := [2,10,11,13,17,25,30]
private noncomputable def box480 : List (Fin 31) := [2,11,13,18,19,23,27]
private noncomputable def box481 : List (Fin 31) := [4,10,14,15,18,22,26]
private noncomputable def box482 : List (Fin 31) := [2,11,14,15,21,23,27]
private noncomputable def box483 : List (Fin 31) := [1,8,17,18,21,26,27]
private noncomputable def box484 : List (Fin 31) := [2,9,15,17,18,26,27]
private noncomputable def box485 : List (Fin 31) := [2,9,11,16,21,26,27]
private noncomputable def box486 : List (Fin 31) := [4,10,11,17,19,22,26]
private noncomputable def box487 : List (Fin 31) := [7,9,11,15,17,23,26]
private noncomputable def leaf70 : SignCertificate.Tree 31 := .leaf [(651,box17),(124,box478),(1178,box477),(217,box479),(1178,box52),(403,box480),(310,box481),(62,box482),(62,box483),(186,box484),(248,box6),(217,box485),(31,box486),(31,box487)] [(93,box67)] 1085
private theorem checked70 : leaf70.checkCount tally 6 593775 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 30 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box488 : List (Fin 31) := [4,7,10,15,17,20,23]
private noncomputable def pos71 := box488 :: pos69
private noncomputable def neg71 := box488 :: neg12
private noncomputable def mask71 := fullMask 1 box488 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box488 ||| a) eq69
private noncomputable def box489 : List (Fin 31) := [2,5,11,16,23,27,28]
private noncomputable def box490 : List (Fin 31) := [2,8,12,16,18,26,28]
private noncomputable def box491 : List (Fin 31) := [2,9,12,15,18,26,28]
private noncomputable def box492 : List (Fin 31) := [3,6,11,14,16,26,30]
private noncomputable def box493 : List (Fin 31) := [3,6,13,14,19,26,28]
private noncomputable def box494 : List (Fin 31) := [1,6,12,14,19,28,30]
private noncomputable def box495 : List (Fin 31) := [2,11,14,16,19,23,27]
private noncomputable def box496 : List (Fin 31) := [2,10,13,14,18,27,28]
private noncomputable def box497 : List (Fin 31) := [2,6,10,14,18,26,30]
private noncomputable def box498 : List (Fin 31) := [1,7,11,14,19,27,30]
private noncomputable def box499 : List (Fin 31) := [3,6,12,16,20,25,27]
private noncomputable def box500 : List (Fin 31) := [3,5,13,16,21,26,27]
private noncomputable def box501 : List (Fin 31) := [2,6,11,16,21,26,28]
private noncomputable def leaf72 : SignCertificate.Tree 31 := .leaf [(7409,box17),(12896,box488),(558,box489),(2511,box490),(2325,box491),(1581,box492),(930,box493),(10850,box52),(1240,box494),(434,box495),(2821,box496),(1736,box497),(2790,box498),(1581,box499),(1302,box500),(2418,box501),(3317,box6)] [] 12803
private theorem checked72 : leaf72.checkCount tally 6 593775 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 30 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box502 : List (Fin 31) := [2,4,8,11,19,23,28]
private noncomputable def pos73 := box502 :: pos71
private noncomputable def neg73 := box502 :: neg12
private noncomputable def mask73 := fullMask 1 box502 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box502 ||| a) eq71
private noncomputable def box503 : List (Fin 31) := [1,7,10,15,19,26,30]
private noncomputable def box504 : List (Fin 31) := [1,9,12,15,17,26,30]
private noncomputable def box505 : List (Fin 31) := [1,5,12,16,19,26,30]
private noncomputable def box506 : List (Fin 31) := [1,7,15,16,18,24,30]
private noncomputable def box507 : List (Fin 31) := [6,7,14,17,18,21,27]
private noncomputable def box508 : List (Fin 31) := [6,7,10,14,17,21,30]
private noncomputable def box509 : List (Fin 31) := [5,9,13,16,17,21,27]
private noncomputable def box510 : List (Fin 31) := [3,10,12,16,17,25,27]
private noncomputable def box511 : List (Fin 31) := [3,10,14,15,18,24,26]
private noncomputable def box512 : List (Fin 31) := [3,6,11,15,18,22,30]
private noncomputable def box513 : List (Fin 31) := [5,12,14,16,18,20,26]
private noncomputable def box514 : List (Fin 31) := [3,10,15,17,18,22,26]
private noncomputable def box515 : List (Fin 31) := [5,7,13,14,16,21,30]
private noncomputable def box516 : List (Fin 31) := [1,7,12,15,20,26,29]
private noncomputable def box517 : List (Fin 31) := [5,10,13,16,18,20,27]
private noncomputable def box518 : List (Fin 31) := [3,6,10,14,18,25,29]
private noncomputable def leaf74 : SignCertificate.Tree 31 := .leaf [(465,box17),(1302,box502),(310,box503),(93,box504),(217,box505),(186,box506),(248,box507),(31,box508),(620,box52),(589,box6),(155,box509),(155,box510),(496,box511),(62,box512),(31,box513),(31,box514),(403,box515),(124,box516),(155,box517),(93,box518)] [] 1302
private theorem checked74 : leaf74.checkCount tally 6 593775 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 30 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box519 : List (Fin 31) := [2,6,9,13,15,18,30]
private noncomputable def pos75 := box519 :: pos73
private noncomputable def neg75 := box519 :: neg12
private noncomputable def mask75 := fullMask 1 box519 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box519 ||| a) eq73
private noncomputable def box520 : List (Fin 31) := [4,5,10,14,21,26,28]
private noncomputable def box521 : List (Fin 31) := [1,10,12,17,21,25,27]
private noncomputable def box522 : List (Fin 31) := [3,7,11,17,20,25,26]
private noncomputable def box523 : List (Fin 31) := [4,7,10,14,19,24,28]
private noncomputable def box524 : List (Fin 31) := [4,8,12,14,20,23,26]
private noncomputable def box525 : List (Fin 31) := [1,8,15,16,20,25,28]
private noncomputable def box526 : List (Fin 31) := [4,7,10,17,20,23,27]
private noncomputable def box527 : List (Fin 31) := [4,7,10,16,21,23,27]
private noncomputable def box528 : List (Fin 31) := [3,7,11,15,20,23,28]
private noncomputable def box529 : List (Fin 31) := [1,5,12,19,23,26,28]
private noncomputable def box530 : List (Fin 31) := [4,11,12,16,19,21,26]
private noncomputable def box531 : List (Fin 31) := [1,11,14,17,19,26,27]
private noncomputable def box532 : List (Fin 31) := [4,5,14,17,20,23,27]
private noncomputable def box533 : List (Fin 31) := [1,10,13,17,21,24,27]
private noncomputable def box534 : List (Fin 31) := [4,5,14,16,20,24,27]
private noncomputable def box535 : List (Fin 31) := [3,4,11,16,23,26,28]
private noncomputable def box536 : List (Fin 31) := [1,8,11,17,22,25,28]
private noncomputable def leaf76 : SignCertificate.Tree 31 := .leaf [(992,box17),(31,box520),(1953,box519),(434,box6),(961,box52),(31,box521),(279,box522),(186,box523),(310,box524),(93,box525),(155,box526),(341,box527),(558,box528),(403,box529),(248,box530),(124,box531),(62,box532),(310,box533),(496,box534),(124,box535),(558,box536)] [] 1953
private theorem checked76 : leaf76.checkCount tally 6 593775 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 30 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box537 : List (Fin 31) := [2,4,7,10,17,26,30]
private noncomputable def pos77 := box537 :: pos75
private noncomputable def neg77 := box537 :: neg12
private noncomputable def mask77 := fullMask 1 box537 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box537 ||| a) eq75
private noncomputable def box538 : List (Fin 31) := [6,9,12,15,18,20,27]
private noncomputable def box539 : List (Fin 31) := [3,6,13,14,21,23,28]
private noncomputable def box540 : List (Fin 31) := [1,9,14,18,21,22,28]
private noncomputable def box541 : List (Fin 31) := [1,11,13,16,20,23,28]
private noncomputable def box542 : List (Fin 31) := [5,10,13,15,18,21,25]
private noncomputable def box543 : List (Fin 31) := [6,8,14,15,19,23,24]
private noncomputable def box544 : List (Fin 31) := [3,8,12,15,20,22,27]
private noncomputable def box545 : List (Fin 31) := [3,6,14,18,19,24,26]
private noncomputable def box546 : List (Fin 31) := [3,6,13,15,19,25,27]
private noncomputable def box547 : List (Fin 31) := [3,6,14,16,18,25,27]
private noncomputable def box548 : List (Fin 31) := [6,7,11,15,18,22,27]
private noncomputable def box549 : List (Fin 31) := [6,8,12,15,18,21,26]
private noncomputable def box550 : List (Fin 31) := [3,8,11,15,19,22,28]
private noncomputable def box551 : List (Fin 31) := [6,10,11,15,18,20,27]
private noncomputable def box552 : List (Fin 31) := [6,10,11,14,17,21,27]
private noncomputable def box553 : List (Fin 31) := [4,9,13,14,19,21,27]
private noncomputable def box554 : List (Fin 31) := [5,9,14,16,20,21,24]
private noncomputable def box555 : List (Fin 31) := [2,6,14,16,21,24,27]
private noncomputable def box556 : List (Fin 31) := [1,8,14,19,21,23,27]
private noncomputable def box557 : List (Fin 31) := [3,6,12,15,20,23,28]
private noncomputable def box558 : List (Fin 31) := [5,8,14,16,18,20,27]
private noncomputable def box559 : List (Fin 31) := [5,8,12,15,18,20,28]
private noncomputable def box560 : List (Fin 31) := [3,7,12,14,18,24,28]
private noncomputable def box561 : List (Fin 31) := [3,7,14,15,18,24,27]
private noncomputable def leaf78 : SignCertificate.Tree 31 := .leaf [(5115,box538),(53010,box537),(2077,box6),(19995,box17),(38099,box52),(465,box539),(8122,box540),(33821,box541),(8711,box542),(10881,box543),(1860,box544),(496,box545),(7936,box546),(16833,box547),(682,box548),(2046,box549),(4712,box550),(4619,box551),(465,box552),(2542,box553),(1674,box554),(2542,box555),(8990,box556),(1395,box557),(682,box558),(6386,box559),(651,box560),(1209,box561)] [] 55552
private theorem checked78 : leaf78.checkCount tally 6 593775 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 30 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box562 : List (Fin 31) := [2,7,13,15,18,22,26]
private noncomputable def pos79 := box562 :: pos77
private noncomputable def neg79 := box562 :: neg12
private noncomputable def mask79 := fullMask 1 box562 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box562 ||| a) eq77
private noncomputable def box563 : List (Fin 31) := [1,5,10,15,18,28,30]
private noncomputable def box564 : List (Fin 31) := [1,5,10,16,21,24,30]
private noncomputable def box565 : List (Fin 31) := [4,9,10,16,17,23,27]
private noncomputable def box566 : List (Fin 31) := [6,7,10,12,17,24,28]
private noncomputable def box567 : List (Fin 31) := [4,6,11,14,19,24,27]
private noncomputable def box568 : List (Fin 31) := [4,6,10,14,20,23,28]
private noncomputable def box569 : List (Fin 31) := [6,9,11,14,17,20,28]
private noncomputable def box570 : List (Fin 31) := [3,9,10,14,16,27,28]
private noncomputable def box571 : List (Fin 31) := [1,4,12,14,20,27,30]
private noncomputable def box572 : List (Fin 31) := [4,10,12,15,16,21,28]
private noncomputable def box573 : List (Fin 31) := [2,8,11,16,20,23,27]
private noncomputable def box574 : List (Fin 31) := [3,6,11,15,20,24,27]
private noncomputable def box575 : List (Fin 31) := [3,6,10,15,20,25,27]
private noncomputable def box576 : List (Fin 31) := [2,6,11,16,19,26,28]
private noncomputable def box577 : List (Fin 31) := [2,6,11,15,19,27,28]
private noncomputable def box578 : List (Fin 31) := [5,8,12,16,17,21,26]
private noncomputable def box579 : List (Fin 31) := [5,7,10,14,17,23,28]
private noncomputable def box580 : List (Fin 31) := [5,8,10,14,17,23,27]
private noncomputable def box581 : List (Fin 31) := [1,6,8,14,21,27,30]
private noncomputable def box582 : List (Fin 31) := [1,6,11,14,19,26,30]
private noncomputable def box583 : List (Fin 31) := [1,6,10,13,19,28,30]
private noncomputable def leaf80 : SignCertificate.Tree 31 := .leaf [(527,box563),(93,box564),(3968,box17),(3596,box52),(5549,box562),(713,box565),(217,box566),(992,box567),(744,box568),(2046,box202),(1240,box569),(527,box570),(434,box571),(341,box188),(1147,box572),(31,box573),(1178,box574),(62,box575),(93,box576),(403,box577),(341,box578),(310,box579),(1209,box580),(527,box581),(93,box582),(527,box583)] [] 6076
private theorem checked80 : leaf80.checkCount tally 6 593775 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 30 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box584 : List (Fin 31) := [1,10,13,16,20,21,28]
private noncomputable def box585 : List (Fin 31) := [1,10,13,15,18,23,28]
private noncomputable def box586 : List (Fin 31) := [3,7,8,16,17,22,30]
private noncomputable def box587 : List (Fin 31) := [5,8,9,15,16,20,29]
private noncomputable def box588 : List (Fin 31) := [0,6,12,17,20,24,30]
private noncomputable def box589 : List (Fin 31) := [2,4,9,18,20,26,28]
private noncomputable def box590 : List (Fin 31) := [1,2,12,17,19,28,30]
private noncomputable def box591 : List (Fin 31) := [2,5,11,15,19,27,28]
private noncomputable def box592 : List (Fin 31) := [2,5,12,16,19,25,28]
private noncomputable def box593 : List (Fin 31) := [2,8,11,14,16,24,29]
private noncomputable def box594 : List (Fin 31) := [2,4,9,14,20,24,30]
private noncomputable def box595 : List (Fin 31) := [3,6,11,13,19,25,27]
private noncomputable def box596 : List (Fin 31) := [3,6,10,17,19,25,26]
private noncomputable def box597 : List (Fin 31) := [3,6,10,15,20,25,26]
private noncomputable def box598 : List (Fin 31) := [3,11,14,15,18,21,25]
private noncomputable def box599 : List (Fin 31) := [3,8,11,14,19,23,26]
private noncomputable def box600 : List (Fin 31) := [6,10,13,14,16,19,25]
private noncomputable def box601 : List (Fin 31) := [6,7,12,13,17,21,27]
private noncomputable def box602 : List (Fin 31) := [1,7,14,18,21,23,26]
private noncomputable def box603 : List (Fin 31) := [1,4,7,14,21,28,30]
private noncomputable def box604 : List (Fin 31) := [1,5,7,16,21,25,30]
private noncomputable def box605 : List (Fin 31) := [2,5,11,18,21,23,27]
private noncomputable def box606 : List (Fin 31) := [2,8,11,15,20,23,27]
private noncomputable def box607 : List (Fin 31) := [4,8,11,14,16,23,27]
private noncomputable def box608 : List (Fin 31) := [4,6,11,17,18,22,27]
private noncomputable def box609 : List (Fin 31) := [2,6,11,15,17,23,30]
private noncomputable def leaf81 : SignCertificate.Tree 31 := .leaf [(372,box584),(15438,box585),(5704,box586),(1333,box587),(4340,box588),(6014,box589),(5518,box590),(558,box591),(4464,box592),(3007,box593),(8153,box594),(22475,box52),(3503,box595),(5239,box596),(9920,box597),(1922,box598),(527,box599),(11160,box17),(7006,box600),(6417,box601),(3348,box602),(5611,box603),(7688,box604),(1457,box605),(7843,box606),(8401,box607),(9796,box608),(961,box609)] [] 37975
private theorem checked81 : leaf81.checkCount tally 6 593775 mask79 pos79 neg12 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 30 6 pos79 neg12 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf81 thresholdOK eq79 checked81
private theorem ok79 : SignCertificate.Excludes 30 6 pos77 neg12 := SignCertificate.splitExcludes box562 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 30 6 pos75 neg12 := SignCertificate.splitExcludes box537 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 30 6 pos73 neg12 := SignCertificate.splitExcludes box519 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 30 6 pos71 neg12 := SignCertificate.splitExcludes box502 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 30 6 pos69 neg12 := SignCertificate.splitExcludes box488 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 30 6 pos67 neg12 := SignCertificate.splitExcludes box477 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 30 6 pos65 neg12 := SignCertificate.splitExcludes box465 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 30 6 pos63 neg12 := SignCertificate.splitExcludes box454 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 30 6 pos61 neg12 := SignCertificate.splitExcludes box438 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 30 6 pos59 neg12 := SignCertificate.splitExcludes box430 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 30 6 pos57 neg12 := SignCertificate.splitExcludes box418 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 30 6 pos55 neg12 := SignCertificate.splitExcludes box410 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 30 6 pos53 neg12 := SignCertificate.splitExcludes box392 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 30 6 pos51 neg12 := SignCertificate.splitExcludes box374 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 30 6 pos17 neg12 := SignCertificate.splitExcludes box353 (by decide) ok53 ok52
private theorem ok17 : SignCertificate.Excludes 30 6 pos15 neg12 := SignCertificate.splitExcludes box67 (by decide) ok51 ok18
private theorem ok15 : SignCertificate.Excludes 30 6 pos13 neg12 := SignCertificate.splitExcludes box58 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 30 6 pos10 neg12 := SignCertificate.splitExcludes box53 (by decide) ok15 ok14
private noncomputable def box610 : List (Fin 31) := [2,5,10,14,17,20,24]
private noncomputable def pos82 := box610 :: pos12
private noncomputable def neg82 := box610 :: neg5
private noncomputable def mask82 := fullMask 1 box610 ||| mask12
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box610 ||| a) eq12
private noncomputable def box611 : List (Fin 31) := [5,7,11,13,16,26,30]
private noncomputable def box612 : List (Fin 31) := [3,7,9,16,23,26,28]
private noncomputable def box613 : List (Fin 31) := [1,9,12,13,23,28,30]
private noncomputable def box614 : List (Fin 31) := [1,6,12,16,23,26,30]
private noncomputable def box615 : List (Fin 31) := [7,9,13,15,16,24,28]
private noncomputable def box616 : List (Fin 31) := [7,9,11,15,16,26,28]
private noncomputable def leaf83 : SignCertificate.Tree 31 := .leaf [(217,box17),(403,box610),(31,box611),(31,box612),(124,box613),(31,box6),(62,box614),(31,box615),(31,box616)] [] 217
private theorem checked83 : leaf83.checkCount tally 6 593775 mask12 pos12 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 30 6 pos12 neg82 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf83 thresholdOK eq12 checked83
private noncomputable def box617 : List (Fin 31) := [2,4,7,10,18,23,26]
private noncomputable def pos84 := box617 :: pos82
private noncomputable def neg84 := box617 :: neg5
private noncomputable def mask84 : Nat := unionDigits% 31 1 1 seedMask [2,4,9,11,15,19,26] [2,4,7,11,14,21,28] [1,6,9,13,17,22,27] [4,7,10,12,15,18,23] [1,3,5,9,14,21,30] [0,5,9,12,22,24,29] [2,5,10,14,17,20,24] [2,4,7,10,18,23,26]
private theorem cached84 : fullMask 1 box617 ||| mask82 = mask84 := by decide +kernel
private theorem eq84 : fullUnion 1 pos84 = mask84 := (congrArg (fun a => fullMask 1 box617 ||| a) eq82).trans cached84
private noncomputable def box618 : List (Fin 31) := [6,10,13,15,16,22,29]
private noncomputable def box619 : List (Fin 31) := [5,11,13,15,17,22,28]
private noncomputable def box620 : List (Fin 31) := [6,9,12,16,17,21,29]
private noncomputable def box621 : List (Fin 31) := [1,9,14,16,20,24,30]
private noncomputable def box622 : List (Fin 31) := [1,6,14,16,21,26,30]
private noncomputable def box623 : List (Fin 31) := [5,8,13,14,20,21,29]
private noncomputable def box624 : List (Fin 31) := [9,12,14,15,16,21,29]
private noncomputable def box625 : List (Fin 31) := [1,8,12,15,20,26,30]
private noncomputable def leaf85 : SignCertificate.Tree 31 := .leaf [(341,box617),(93,box17),(31,box618),(62,box619),(31,box620),(93,box621),(31,box622),(124,box6),(31,box623),(31,box624),(93,box625)] [] 217
private theorem checked85 : leaf85.checkCount tally 6 593775 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 30 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box626 : List (Fin 31) := [1,5,7,11,15,18,30]
private noncomputable def pos86 := box626 :: pos84
private noncomputable def neg86 := box626 :: neg5
private noncomputable def mask86 := fullMask 1 box626 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box626 ||| a) eq84
private noncomputable def box627 : List (Fin 31) := [2,10,14,17,20,23,28]
private noncomputable def box628 : List (Fin 31) := [2,11,14,16,22,24,27]
private noncomputable def box629 : List (Fin 31) := [4,8,12,16,19,24,27]
private noncomputable def box630 : List (Fin 31) := [6,9,10,14,20,23,28]
private noncomputable def box631 : List (Fin 31) := [4,8,14,17,20,23,26]
private noncomputable def box632 : List (Fin 31) := [3,11,12,17,21,24,26]
private noncomputable def box633 : List (Fin 31) := [4,10,13,16,19,24,26]
private noncomputable def box634 : List (Fin 31) := [4,9,13,16,20,23,26]
private noncomputable def box635 : List (Fin 31) := [4,9,11,14,20,23,28]
private noncomputable def box636 : List (Fin 31) := [4,10,13,14,18,23,28]
private noncomputable def box637 : List (Fin 31) := [4,10,12,14,22,23,27]
private noncomputable def box638 : List (Fin 31) := [2,9,12,16,22,24,28]
private noncomputable def box639 : List (Fin 31) := [4,9,12,16,17,24,28]
private noncomputable def leaf87 : SignCertificate.Tree 31 := .leaf [(62,box627),(155,box628),(31,box629),(868,box626),(527,box6),(837,box17),(341,box630),(31,box631),(31,box632),(279,box633),(31,box634),(93,box635),(31,box636),(155,box637),(155,box638),(217,box639)] [] 868
private theorem checked87 : leaf87.checkCount tally 6 593775 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 30 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf87 thresholdOK eq84 checked87
private theorem ok86 : SignCertificate.Excludes 30 6 pos84 neg5 := SignCertificate.splitExcludes box626 (by decide) region4 ok87
private theorem ok84 : SignCertificate.Excludes 30 6 pos82 neg5 := SignCertificate.splitExcludes box617 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 30 6 pos12 neg5 := SignCertificate.splitExcludes box610 (by decide) ok84 ok83
private theorem ok12 : SignCertificate.Excludes 30 6 pos10 neg5 := SignCertificate.splitExcludes box52 (by decide) ok82 ok13
private theorem ok10 : SignCertificate.Excludes 30 6 pos8 neg5 := SignCertificate.splitExcludes box34 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 30 6 pos6 neg5 := SignCertificate.splitExcludes box26 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 30 6 pos3 neg5 := SignCertificate.splitExcludes box18 (by decide) ok8 ok7
private noncomputable def box640 : List (Fin 31) := [2,4,9,12,16,21,24]
private noncomputable def pos89 := box640 :: pos5
private noncomputable def neg89 := box640 :: neg0
private noncomputable def mask89 := fullMask 1 box640 ||| mask5
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box640 ||| a) eq5
private noncomputable def box641 : List (Fin 31) := [1,8,12,15,20,29,30]
private noncomputable def box642 : List (Fin 31) := [1,7,10,15,25,28,30]
private noncomputable def box643 : List (Fin 31) := [1,8,11,17,20,28,30]
private noncomputable def box644 : List (Fin 31) := [5,7,8,17,19,27,29]
private noncomputable def leaf90 : SignCertificate.Tree 31 := .leaf [(217,box6),(496,box640),(62,box641),(31,box642),(124,box643),(31,box644)] [] 217
private theorem checked90 : leaf90.checkCount tally 6 593775 mask5 pos5 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 30 6 pos5 neg89 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf90 thresholdOK eq5 checked90
private noncomputable def box645 : List (Fin 31) := [3,5,8,11,15,18,23]
private noncomputable def pos91 := box645 :: pos89
private noncomputable def neg91 := box645 :: neg0
private noncomputable def mask91 := fullMask 1 box645 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box645 ||| a) eq89
private noncomputable def box646 : List (Fin 31) := [1,10,12,18,20,25,30]
private noncomputable def box647 : List (Fin 31) := [1,9,14,16,20,25,30]
private noncomputable def box648 : List (Fin 31) := [1,7,11,20,21,26,30]
private noncomputable def box649 : List (Fin 31) := [2,7,10,17,21,26,29]
private noncomputable def box650 : List (Fin 31) := [2,9,10,14,21,28,29]
private noncomputable def box651 : List (Fin 31) := [2,4,11,16,24,28,30]
private noncomputable def box652 : List (Fin 31) := [2,9,12,16,20,24,29]
private noncomputable def box653 : List (Fin 31) := [1,10,13,16,21,28,29]
private noncomputable def box654 : List (Fin 31) := [1,4,14,20,24,28,30]
private noncomputable def leaf92 : SignCertificate.Tree 31 := .leaf [(217,box6),(310,box645),(31,box646),(31,box647),(31,box648),(93,box649),(62,box650),(31,box651),(31,box652),(31,box653),(93,box654)] [] 217
private theorem checked92 : leaf92.checkCount tally 6 593775 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 30 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf92 thresholdOK eq89 checked92
private theorem ok91 : SignCertificate.Excludes 30 6 pos89 neg0 := SignCertificate.splitExcludes box645 (by decide) region8 ok92
private theorem ok89 : SignCertificate.Excludes 30 6 pos5 neg0 := SignCertificate.splitExcludes box640 (by decide) ok91 ok90
private theorem ok5 : SignCertificate.Excludes 30 6 pos3 neg0 := SignCertificate.splitExcludes box17 (by decide) ok89 ok6
private theorem ok3 : SignCertificate.Excludes 30 6 pos1 neg0 := SignCertificate.splitExcludes box12 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 30 6 seedPos neg0 := SignCertificate.splitExcludes box7 (by decide) ok3 ok2
private noncomputable def box655 : List (Fin 31) := [2,5,8,13,14,20,23]
private noncomputable def pos94 := box655 :: pos0
private noncomputable def neg94 := box655 :: seedNeg
private noncomputable def mask94 := fullMask 1 box655 ||| mask0
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box655 ||| a) eq0
private noncomputable def box656 : List (Fin 31) := [0,4,11,18,26,28,30]
private noncomputable def pos95 := box656 :: pos0
private noncomputable def neg95 := box656 :: neg94
private noncomputable def mask95 := fullMask 1 box656 ||| mask0
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box656 ||| a) eq0
private noncomputable def box657 : List (Fin 31) := [1,10,12,19,23,26,29]
private noncomputable def box658 : List (Fin 31) := [1,9,12,19,22,27,29]
private noncomputable def box659 : List (Fin 31) := [1,7,12,20,25,27,29]
private noncomputable def leaf96 : SignCertificate.Tree 31 := .leaf [(217,box656),(527,box655),(93,box657),(93,box658),(31,box659)] [] 217
private theorem checked96 : leaf96.checkCount tally 6 593775 mask0 pos0 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 30 6 pos0 neg95 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf96 thresholdOK eq0 checked96
private noncomputable def box660 : List (Fin 31) := [0,7,11,16,21,25,30]
private noncomputable def pos97 := box660 :: pos95
private noncomputable def neg97 := box660 :: neg94
private noncomputable def mask97 := fullMask 1 box660 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box660 ||| a) eq95
private noncomputable def box661 : List (Fin 31) := [1,8,12,19,25,26,28]
private noncomputable def box662 : List (Fin 31) := [3,4,10,17,22,26,29]
private noncomputable def box663 : List (Fin 31) := [1,10,13,17,19,26,29]
private noncomputable def box664 : List (Fin 31) := [4,6,9,12,18,26,29]
private noncomputable def box665 : List (Fin 31) := [1,6,12,19,24,27,29]
private noncomputable def box666 : List (Fin 31) := [3,4,12,18,23,26,28]
private noncomputable def leaf98 : SignCertificate.Tree 31 := .leaf [(93,box661),(217,box660),(372,box655),(62,box662),(93,box663),(31,box664),(31,box665),(62,box666)] [] 217
private theorem checked98 : leaf98.checkCount tally 6 593775 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 30 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box667 : List (Fin 31) := [0,7,11,22,25,27,28]
private noncomputable def pos99 := box667 :: pos97
private noncomputable def neg99 := box667 :: neg94
private noncomputable def mask99 := fullMask 1 box667 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box667 ||| a) eq97
private noncomputable def box668 : List (Fin 31) := [2,6,15,17,18,21,30]
private noncomputable def box669 : List (Fin 31) := [1,9,11,16,18,29,30]
private noncomputable def box670 : List (Fin 31) := [1,4,14,18,26,28,30]
private noncomputable def box671 : List (Fin 31) := [3,4,11,14,18,26,30]
private noncomputable def box672 : List (Fin 31) := [3,4,8,16,19,29,30]
private noncomputable def box673 : List (Fin 31) := [1,10,12,17,19,26,29]
private noncomputable def box674 : List (Fin 31) := [1,10,14,17,18,24,30]
private noncomputable def leaf100 : SignCertificate.Tree 31 := .leaf [(31,box668),(434,box667),(837,box655),(31,box669),(62,box670),(62,box671),(124,box672),(310,box673),(31,box674)] [] 434
private theorem checked100 : leaf100.checkCount tally 6 593775 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 30 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box675 : List (Fin 31) := [1,4,7,11,18,19,28]
private noncomputable def pos101 := box675 :: pos99
private noncomputable def neg101 := box675 :: neg94
private noncomputable def mask101 := fullMask 1 box675 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box675 ||| a) eq99
private noncomputable def box676 : List (Fin 31) := [0,16,22,25,26,29,30]
private noncomputable def box677 : List (Fin 31) := [0,15,20,24,27,29,30]
private noncomputable def box678 : List (Fin 31) := [3,10,11,12,21,22,27]
private noncomputable def box679 : List (Fin 31) := [5,7,10,12,17,23,27]
private noncomputable def box680 : List (Fin 31) := [3,9,11,12,17,26,27]
private noncomputable def leaf102 : SignCertificate.Tree 31 := .leaf [(372,box655),(217,box675),(155,box676),(62,box677),(31,box678),(93,box679),(31,box680)] [] 217
private theorem checked102 : leaf102.checkCount tally 6 593775 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 30 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box681 : List (Fin 31) := [0,11,17,18,22,25,28]
private noncomputable def pos103 := box681 :: pos101
private noncomputable def neg103 := box681 :: neg94
private noncomputable def mask103 := fullMask 1 box681 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box681 ||| a) eq101
private noncomputable def box682 : List (Fin 31) := [3,7,10,12,19,25,27]
private noncomputable def box683 : List (Fin 31) := [1,4,12,19,24,28,30]
private noncomputable def box684 : List (Fin 31) := [1,6,10,16,23,26,30]
private noncomputable def box685 : List (Fin 31) := [4,7,9,12,16,23,29]
private noncomputable def box686 : List (Fin 31) := [4,6,7,12,21,26,29]
private noncomputable def box687 : List (Fin 31) := [1,9,10,15,19,27,30]
private noncomputable def box688 : List (Fin 31) := [1,7,10,16,20,27,30]
private noncomputable def box689 : List (Fin 31) := [3,4,9,16,19,26,29]
private noncomputable def leaf104 : SignCertificate.Tree 31 := .leaf [(62,box682),(310,box655),(217,box681),(62,box683),(62,box684),(31,box685),(62,box686),(31,box687),(62,box688),(62,box689)] [] 217
private theorem checked104 : leaf104.checkCount tally 6 593775 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 30 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box690 : List (Fin 31) := [0,4,17,22,27,29,30]
private noncomputable def pos105 := box690 :: pos103
private noncomputable def neg105 := box690 :: neg94
private noncomputable def mask105 := fullMask 1 box690 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box690 ||| a) eq103
private noncomputable def box691 : List (Fin 31) := [1,9,11,17,19,25,28]
private noncomputable def box692 : List (Fin 31) := [5,9,11,12,16,20,26]
private noncomputable def box693 : List (Fin 31) := [5,6,10,12,16,24,26]
private noncomputable def box694 : List (Fin 31) := [3,6,10,12,18,24,26]
private noncomputable def box695 : List (Fin 31) := [3,7,9,12,19,23,26]
private noncomputable def box696 : List (Fin 31) := [1,6,12,16,21,26,28]
private noncomputable def box697 : List (Fin 31) := [1,7,12,16,21,24,28]
private noncomputable def box698 : List (Fin 31) := [6,7,11,15,16,19,26]
private noncomputable def leaf106 : SignCertificate.Tree 31 := .leaf [(217,box690),(341,box655),(155,box691),(31,box692),(31,box693),(62,box694),(31,box695),(31,box696),(31,box697),(31,box698)] [] 217
private theorem checked106 : leaf106.checkCount tally 6 593775 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 30 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box699 : List (Fin 31) := [4,7,10,12,15,18,28]
private noncomputable def box700 : List (Fin 31) := [0,12,20,22,25,29,30]
private noncomputable def box701 : List (Fin 31) := [4,6,9,11,17,21,26]
private noncomputable def box702 : List (Fin 31) := [3,6,8,11,17,22,27]
private noncomputable def box703 : List (Fin 31) := [3,7,9,11,15,22,27]
private noncomputable def box704 : List (Fin 31) := [4,7,8,10,17,22,27]
private noncomputable def box705 : List (Fin 31) := [1,7,10,12,18,26,29]
private noncomputable def box706 : List (Fin 31) := [1,6,11,16,19,25,27]
private noncomputable def box707 : List (Fin 31) := [1,7,10,17,19,24,27]
private noncomputable def box708 : List (Fin 31) := [1,4,11,16,19,26,29]
private noncomputable def box709 : List (Fin 31) := [3,4,9,12,17,24,28]
private noncomputable def box710 : List (Fin 31) := [3,4,10,11,17,23,29]
private noncomputable def box711 : List (Fin 31) := [3,4,7,14,16,25,29]
private noncomputable def box712 : List (Fin 31) := [0,15,18,21,27,28,30]
private noncomputable def box713 : List (Fin 31) := [0,12,18,24,26,28,30]
private noncomputable def box714 : List (Fin 31) := [0,15,18,21,25,29,30]
private noncomputable def box715 : List (Fin 31) := [0,16,19,21,25,28,30]
private noncomputable def leaf107 : SignCertificate.Tree 31 := .leaf [(31,box699),(837,box655),(124,box700),(217,box701),(124,box702),(62,box703),(31,box704),(248,box705),(124,box706),(186,box707),(93,box708),(155,box709),(31,box710),(93,box711),(124,box712),(93,box713),(62,box714),(248,box715)] [] 651
private theorem checked107 : leaf107.checkCount tally 6 593775 mask105 pos105 neg94 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 30 6 pos105 neg94 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf107 thresholdOK eq105 checked107
private theorem ok105 : SignCertificate.Excludes 30 6 pos103 neg94 := SignCertificate.splitExcludes box690 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 30 6 pos101 neg94 := SignCertificate.splitExcludes box681 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 30 6 pos99 neg94 := SignCertificate.splitExcludes box675 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 30 6 pos97 neg94 := SignCertificate.splitExcludes box667 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 30 6 pos95 neg94 := SignCertificate.splitExcludes box660 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 30 6 pos0 neg94 := SignCertificate.splitExcludes box656 (by decide) ok97 ok96
private noncomputable def box716 : List (Fin 31) := [0,3,8,14,17,27,30]
private noncomputable def pos108 := box716 :: pos94
private noncomputable def neg108 := box716 :: seedNeg
private noncomputable def mask108 := fullMask 1 box716 ||| mask94
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box716 ||| a) eq94
private noncomputable def box717 : List (Fin 31) := [1,5,10,15,19,22,26]
private noncomputable def pos109 := box717 :: pos94
private noncomputable def neg109 := box717 :: neg108
private noncomputable def mask109 := fullMask 1 box717 ||| mask94
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box717 ||| a) eq94
private noncomputable def box718 : List (Fin 31) := [4,7,9,13,22,25,29]
private noncomputable def box719 : List (Fin 31) := [3,9,12,13,18,25,29]
private noncomputable def box720 : List (Fin 31) := [4,7,12,14,18,23,29]
private noncomputable def box721 : List (Fin 31) := [4,7,13,17,20,21,29]
private noncomputable def box722 : List (Fin 31) := [7,9,13,17,21,24,25]
private noncomputable def box723 : List (Fin 31) := [3,8,11,13,21,24,29]
private noncomputable def box724 : List (Fin 31) := [4,7,10,13,19,25,29]
private noncomputable def box725 : List (Fin 31) := [4,9,11,12,19,25,29]
private noncomputable def leaf110 : SignCertificate.Tree 31 := .leaf [(434,box716),(868,box717),(93,box718),(31,box719),(93,box720),(31,box721),(186,box722),(62,box723),(31,box724),(93,box725)] [] 434
private theorem checked110 : leaf110.checkCount tally 6 593775 mask94 pos94 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 30 6 pos94 neg109 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf110 thresholdOK eq94 checked110
private noncomputable def box726 : List (Fin 31) := [1,5,9,11,15,23,28]
private noncomputable def pos111 := box726 :: pos109
private noncomputable def neg111 := box726 :: neg108
private noncomputable def mask111 := fullMask 1 box726 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box726 ||| a) eq109
private noncomputable def box727 : List (Fin 31) := [4,11,14,18,20,22,26]
private noncomputable def box728 : List (Fin 31) := [4,7,17,18,21,24,26]
private noncomputable def box729 : List (Fin 31) := [7,11,13,19,20,22,25]
private noncomputable def box730 : List (Fin 31) := [7,11,15,18,19,22,25]
private noncomputable def leaf112 : SignCertificate.Tree 31 := .leaf [(217,box716),(434,box726),(93,box727),(124,box728),(31,box729),(62,box730)] [] 217
private theorem checked112 : leaf112.checkCount tally 6 593775 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 30 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box731 : List (Fin 31) := [0,5,10,14,17,23,30]
private noncomputable def pos113 := box731 :: pos111
private noncomputable def neg113 := box731 :: neg108
private noncomputable def mask113 := fullMask 1 box731 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box731 ||| a) eq111
private noncomputable def box732 : List (Fin 31) := [1,7,11,13,18,22,25]
private noncomputable def pos114 := box732 :: pos111
private noncomputable def neg114 := box732 :: neg113
private noncomputable def mask114 := fullMask 1 box732 ||| mask111
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box732 ||| a) eq111
private noncomputable def box733 : List (Fin 31) := [4,6,9,15,19,26,29]
private noncomputable def box734 : List (Fin 31) := [4,6,10,16,20,27,28]
private noncomputable def box735 : List (Fin 31) := [4,5,9,17,20,28,29]
private noncomputable def box736 : List (Fin 31) := [3,5,10,16,21,27,29]
private noncomputable def box737 : List (Fin 31) := [2,5,9,21,24,28,29]
private noncomputable def box738 : List (Fin 31) := [4,6,15,16,21,23,28]
private noncomputable def box739 : List (Fin 31) := [4,6,11,19,20,24,28]
private noncomputable def box740 : List (Fin 31) := [2,9,10,18,21,24,29]
private noncomputable def box741 : List (Fin 31) := [3,6,9,16,20,26,29]
private noncomputable def leaf115 : SignCertificate.Tree 31 := .leaf [(124,box716),(372,box732),(31,box733),(31,box734),(93,box731),(31,box735),(62,box736),(31,box737),(62,box738),(62,box739),(31,box740),(31,box741)] [] 217
private theorem checked115 : leaf115.checkCount tally 6 593775 mask111 pos111 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 30 6 pos111 neg114 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf115 thresholdOK eq111 checked115
private noncomputable def box742 : List (Fin 31) := [1,2,7,15,19,22,29]
private noncomputable def pos116 := box742 :: pos114
private noncomputable def neg116 := box742 :: neg113
private noncomputable def mask116 := fullMask 1 box742 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box742 ||| a) eq114
private noncomputable def box743 : List (Fin 31) := [4,10,12,13,18,25,28]
private noncomputable def box744 : List (Fin 31) := [5,10,11,13,18,24,28]
private noncomputable def box745 : List (Fin 31) := [4,9,12,16,19,23,27]
private noncomputable def box746 : List (Fin 31) := [4,10,12,16,21,23,26]
private noncomputable def box747 : List (Fin 31) := [3,6,12,18,24,26,27]
private noncomputable def box748 : List (Fin 31) := [6,9,11,13,20,25,27]
private noncomputable def box749 : List (Fin 31) := [5,6,13,17,21,24,27]
private noncomputable def box750 : List (Fin 31) := [5,9,11,16,20,24,26]
private noncomputable def box751 : List (Fin 31) := [4,8,12,13,20,24,28]
private noncomputable def box752 : List (Fin 31) := [4,6,11,16,20,25,28]
private noncomputable def box753 : List (Fin 31) := [6,9,12,16,23,24,25]
private noncomputable def box754 : List (Fin 31) := [3,6,12,17,21,25,28]
private noncomputable def box755 : List (Fin 31) := [4,8,13,18,21,23,26]
private noncomputable def box756 : List (Fin 31) := [4,8,10,13,21,25,28]
private noncomputable def leaf117 : SignCertificate.Tree 31 := .leaf [(248,box716),(434,box742),(62,box743),(62,box744),(62,box745),(186,box731),(62,box746),(31,box747),(62,box748),(31,box749),(248,box750),(31,box751),(31,box752),(31,box753),(155,box754),(93,box755),(93,box756)] [] 434
private theorem checked117 : leaf117.checkCount tally 6 593775 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 30 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box757 : List (Fin 31) := [3,5,7,11,13,20,26]
private noncomputable def pos118 := box757 :: pos116
private noncomputable def neg118 := box757 :: neg113
private noncomputable def mask118 := fullMask 1 box757 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box757 ||| a) eq116
private noncomputable def box758 : List (Fin 31) := [1,12,14,19,23,24,29]
private noncomputable def box759 : List (Fin 31) := [1,15,18,21,22,25,28]
private noncomputable def box760 : List (Fin 31) := [1,9,14,19,22,25,29]
private noncomputable def box761 : List (Fin 31) := [2,10,15,18,21,24,27]
private noncomputable def box762 : List (Fin 31) := [2,10,11,19,22,24,28]
private noncomputable def box763 : List (Fin 31) := [2,10,14,15,23,24,28]
private noncomputable def box764 : List (Fin 31) := [2,9,14,16,21,24,28]
private noncomputable def box765 : List (Fin 31) := [2,6,12,18,23,24,29]
private noncomputable def box766 : List (Fin 31) := [2,7,12,18,23,25,28]
private noncomputable def leaf119 : SignCertificate.Tree 31 := .leaf [(124,box716),(310,box757),(93,box731),(31,box758),(31,box759),(155,box760),(62,box761),(31,box762),(31,box763),(31,box764),(31,box765),(31,box766)] [] 217
private theorem checked119 : leaf119.checkCount tally 6 593775 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 30 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box767 : List (Fin 31) := [0,3,6,14,19,25,30]
private noncomputable def pos120 := box767 :: pos118
private noncomputable def neg120 := box767 :: neg113
private noncomputable def mask120 : Nat := unionDigits% 31 1 1 seedMask [0,6,13,17,22,25,27] [2,5,8,13,14,20,23] [1,5,10,15,19,22,26] [1,5,9,11,15,23,28] [1,7,11,13,18,22,25] [1,2,7,15,19,22,29] [3,5,7,11,13,20,26] [0,3,6,14,19,25,30]
private theorem cached120 : fullMask 1 box767 ||| mask118 = mask120 := by decide +kernel
private theorem eq120 : fullUnion 1 pos120 = mask120 := (congrArg (fun a => fullMask 1 box767 ||| a) eq118).trans cached120
private noncomputable def box768 : List (Fin 31) := [4,5,8,10,16,20,26]
private noncomputable def pos121 := box768 :: pos118
private noncomputable def neg121 := box768 :: neg120
private noncomputable def mask121 : Nat := unionDigits% 31 1 1 seedMask [0,6,13,17,22,25,27] [2,5,8,13,14,20,23] [1,5,10,15,19,22,26] [1,5,9,11,15,23,28] [1,7,11,13,18,22,25] [1,2,7,15,19,22,29] [3,5,7,11,13,20,26] [4,5,8,10,16,20,26]
private theorem cached121 : fullMask 1 box768 ||| mask118 = mask121 := by decide +kernel
private theorem eq121 : fullUnion 1 pos121 = mask121 := (congrArg (fun a => fullMask 1 box768 ||| a) eq118).trans cached121
private noncomputable def box769 : List (Fin 31) := [2,11,14,15,21,24,28]
private noncomputable def box770 : List (Fin 31) := [1,9,13,17,21,27,29]
private noncomputable def box771 : List (Fin 31) := [1,11,14,18,23,24,29]
private noncomputable def box772 : List (Fin 31) := [2,9,13,18,22,23,28]
private noncomputable def box773 : List (Fin 31) := [2,10,12,16,22,24,28]
private noncomputable def box774 : List (Fin 31) := [2,12,13,18,20,23,28]
private noncomputable def box775 : List (Fin 31) := [1,7,12,20,24,26,29]
private noncomputable def leaf122 : SignCertificate.Tree 31 := .leaf [(217,box767),(310,box768),(62,box769),(93,box770),(93,box771),(31,box772),(31,box773),(93,box774),(31,box775)] [] 217
private theorem checked122 : leaf122.checkCount tally 6 593775 mask118 pos118 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 30 6 pos118 neg121 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf122 thresholdOK eq118 checked122
private noncomputable def box776 : List (Fin 31) := [1,4,7,9,13,27,29]
private noncomputable def pos123 := box776 :: pos121
private noncomputable def neg123 := box776 :: neg120
private noncomputable def mask123 := fullMask 1 box776 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box776 ||| a) eq121
private noncomputable def box777 : List (Fin 31) := [2,10,13,17,21,23,28]
private noncomputable def box778 : List (Fin 31) := [3,11,14,16,18,22,28]
private noncomputable def box779 : List (Fin 31) := [6,12,16,17,20,23,24]
private noncomputable def box780 : List (Fin 31) := [5,10,15,17,20,22,25]
private noncomputable def box781 : List (Fin 31) := [2,10,12,16,21,24,28]
private noncomputable def box782 : List (Fin 31) := [5,8,12,16,20,23,26]
private noncomputable def box783 : List (Fin 31) := [5,10,12,18,19,22,26]
private noncomputable def box784 : List (Fin 31) := [3,8,16,19,20,24,26]
private noncomputable def box785 : List (Fin 31) := [3,8,15,17,22,24,26]
private noncomputable def box786 : List (Fin 31) := [6,8,12,18,20,22,26]
private noncomputable def box787 : List (Fin 31) := [8,11,15,18,20,22,24]
private noncomputable def box788 : List (Fin 31) := [2,8,17,19,20,23,28]
private noncomputable def box789 : List (Fin 31) := [2,14,17,18,21,25,26]
private noncomputable def box790 : List (Fin 31) := [2,10,11,18,21,24,28]
private noncomputable def box791 : List (Fin 31) := [5,11,15,16,18,22,26]
private noncomputable def leaf124 : SignCertificate.Tree 31 := .leaf [(186,box777),(31,box778),(496,box767),(651,box776),(31,box779),(124,box780),(217,box781),(217,box782),(62,box783),(155,box731),(31,box784),(93,box785),(124,box786),(124,box787),(62,box788),(31,box789),(155,box790),(93,box791)] [] 651
private theorem checked124 : leaf124.checkCount tally 6 593775 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 30 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box792 : List (Fin 31) := [2,7,9,13,17,22,24]
private noncomputable def pos125 := box792 :: pos123
private noncomputable def neg125 := box792 :: neg120
private noncomputable def mask125 := fullMask 1 box792 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box792 ||| a) eq123
private noncomputable def box793 : List (Fin 31) := [4,5,12,16,21,26,28]
private noncomputable def box794 : List (Fin 31) := [1,9,12,17,21,27,29]
private noncomputable def box795 : List (Fin 31) := [4,5,11,18,20,27,28]
private noncomputable def box796 : List (Fin 31) := [1,8,11,19,21,28,29]
private noncomputable def box797 : List (Fin 31) := [1,12,14,16,20,26,29]
private noncomputable def box798 : List (Fin 31) := [1,10,12,15,23,27,29]
private noncomputable def leaf126 : SignCertificate.Tree 31 := .leaf [(217,box767),(403,box792),(93,box793),(31,box794),(31,box795),(93,box796),(62,box797),(31,box798)] [] 217
private theorem checked126 : leaf126.checkCount tally 6 593775 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 30 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box799 : List (Fin 31) := [1,5,12,16,18,21,27]
private noncomputable def pos127 := box799 :: pos125
private noncomputable def neg127 := box799 :: neg120
private noncomputable def mask127 := fullMask 1 box799 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box799 ||| a) eq125
private noncomputable def box800 : List (Fin 31) := [2,8,9,15,22,26,29]
private noncomputable def box801 : List (Fin 31) := [2,7,11,15,23,24,29]
private noncomputable def box802 : List (Fin 31) := [2,9,11,15,20,24,29]
private noncomputable def box803 : List (Fin 31) := [4,9,13,17,19,23,26]
private noncomputable def box804 : List (Fin 31) := [4,9,11,15,22,25,26]
private noncomputable def box805 : List (Fin 31) := [4,10,11,15,21,25,26]
private noncomputable def box806 : List (Fin 31) := [2,9,10,17,23,25,28]
private noncomputable def box807 : List (Fin 31) := [3,8,10,16,20,24,28]
private noncomputable def box808 : List (Fin 31) := [4,8,11,13,20,24,28]
private noncomputable def box809 : List (Fin 31) := [5,8,10,13,17,24,29]
private noncomputable def box810 : List (Fin 31) := [3,9,10,15,20,24,28]
private noncomputable def box811 : List (Fin 31) := [4,7,10,13,22,23,29]
private noncomputable def box812 : List (Fin 31) := [4,7,10,15,20,24,28]
private noncomputable def box813 : List (Fin 31) := [6,9,11,16,19,23,26]
private noncomputable def leaf128 : SignCertificate.Tree 31 := .leaf [(372,box767),(527,box799),(155,box800),(93,box801),(31,box802),(31,box803),(62,box731),(62,box804),(31,box805),(62,box806),(31,box807),(155,box808),(62,box809),(31,box388),(31,box810),(93,box811),(31,box812),(62,box813)] [] 434
private theorem checked128 : leaf128.checkCount tally 6 593775 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 30 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box814 : List (Fin 31) := [1,8,9,11,15,20,29]
private noncomputable def pos129 := box814 :: pos127
private noncomputable def neg129 := box814 :: neg120
private noncomputable def mask129 := fullMask 1 box814 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box814 ||| a) eq127
private noncomputable def box815 : List (Fin 31) := [5,7,12,16,18,24,27]
private noncomputable def box816 : List (Fin 31) := [4,7,13,18,20,24,26]
private noncomputable def box817 : List (Fin 31) := [2,5,16,19,23,25,28]
private noncomputable def box818 : List (Fin 31) := [2,7,13,17,21,25,28]
private noncomputable def box819 : List (Fin 31) := [2,5,13,18,23,27,28]
private noncomputable def box820 : List (Fin 31) := [4,7,10,15,21,23,28]
private noncomputable def box821 : List (Fin 31) := [4,5,12,17,23,24,28]
private noncomputable def box822 : List (Fin 31) := [2,10,13,17,22,24,27]
private noncomputable def box823 : List (Fin 31) := [5,7,12,17,20,22,27]
private noncomputable def box824 : List (Fin 31) := [4,10,12,17,21,22,26]
private noncomputable def leaf130 : SignCertificate.Tree 31 := .leaf [(434,box767),(434,box814),(124,box815),(93,box816),(124,box817),(31,box818),(31,box152),(93,box819),(62,box820),(31,box821),(186,box822),(93,box124),(31,box823),(155,box824)] [] 434
private theorem checked130 : leaf130.checkCount tally 6 593775 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 30 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box825 : List (Fin 31) := [1,8,10,13,17,23,27]
private noncomputable def pos131 := box825 :: pos129
private noncomputable def neg131 := box825 :: neg120
private noncomputable def mask131 := fullMask 1 box825 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box825 ||| a) eq129
private noncomputable def box826 : List (Fin 31) := [5,8,11,19,21,22,26]
private noncomputable def box827 : List (Fin 31) := [5,11,12,18,19,21,26]
private noncomputable def box828 : List (Fin 31) := [4,7,11,16,18,22,29]
private noncomputable def box829 : List (Fin 31) := [4,7,11,15,19,22,29]
private noncomputable def box830 : List (Fin 31) := [4,5,12,16,19,24,29]
private noncomputable def box831 : List (Fin 31) := [4,5,14,15,21,23,29]
private noncomputable def box832 : List (Fin 31) := [4,9,14,16,20,24,25]
private noncomputable def box833 : List (Fin 31) := [4,5,15,18,21,23,28]
private noncomputable def box834 : List (Fin 31) := [5,7,14,15,20,21,28]
private noncomputable def box835 : List (Fin 31) := [2,7,12,19,21,24,28]
private noncomputable def box836 : List (Fin 31) := [4,6,9,16,21,25,28]
private noncomputable def box837 : List (Fin 31) := [5,7,9,15,19,25,28]
private noncomputable def box838 : List (Fin 31) := [2,7,9,16,21,26,29]
private noncomputable def box839 : List (Fin 31) := [2,5,11,16,22,26,29]
private noncomputable def leaf132 : SignCertificate.Tree 31 := .leaf [(8463,box767),(11904,box825),(1798,box826),(1147,box827),(2759,box828),(1426,box829),(744,box830),(496,box831),(682,box832),(1116,box833),(124,box834),(1984,box835),(1240,box836),(558,box837),(558,box838),(2480,box839)] [] 8463
private theorem checked132 : leaf132.checkCount tally 6 593775 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 30 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box840 : List (Fin 31) := [1,5,9,13,17,24,29]
private noncomputable def pos133 := box840 :: pos131
private noncomputable def neg133 := box840 :: neg120
private noncomputable def mask133 := fullMask 1 box840 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box840 ||| a) eq131
private noncomputable def box841 : List (Fin 31) := [2,8,16,21,22,23,27]
private noncomputable def box842 : List (Fin 31) := [2,8,14,17,21,23,28]
private noncomputable def box843 : List (Fin 31) := [4,8,12,15,18,22,28]
private noncomputable def box844 : List (Fin 31) := [8,11,12,15,18,21,26]
private noncomputable def box845 : List (Fin 31) := [4,10,11,16,20,23,26]
private noncomputable def box846 : List (Fin 31) := [2,7,11,18,21,25,28]
private noncomputable def box847 : List (Fin 31) := [2,8,12,19,22,23,28]
private noncomputable def box848 : List (Fin 31) := [4,7,12,16,20,23,27]
private noncomputable def box849 : List (Fin 31) := [5,7,11,15,20,23,27]
private noncomputable def box850 : List (Fin 31) := [5,8,10,15,20,23,27]
private noncomputable def box851 : List (Fin 31) := [2,8,11,15,21,26,28]
private noncomputable def box852 : List (Fin 31) := [4,8,11,17,20,22,27]
private noncomputable def box853 : List (Fin 31) := [7,8,10,15,21,22,27]
private noncomputable def box854 : List (Fin 31) := [7,9,12,15,18,22,26]
private noncomputable def box855 : List (Fin 31) := [4,10,12,16,18,22,27]
private noncomputable def box856 : List (Fin 31) := [2,9,15,18,21,22,28]
private noncomputable def box857 : List (Fin 31) := [7,8,13,16,18,22,26]
private noncomputable def leaf134 : SignCertificate.Tree 31 := .leaf [(31,box841),(155,box842),(3255,box767),(31,box843),(3255,box840),(217,box844),(837,box845),(744,box846),(651,box847),(1178,box848),(155,box849),(248,box850),(1116,box851),(186,box852),(434,box853),(155,box854),(1023,box855),(558,box856),(186,box857)] [] 3255
private theorem checked134 : leaf134.checkCount tally 6 593775 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 30 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box858 : List (Fin 31) := [2,5,8,13,18,23,27]
private noncomputable def pos135 := box858 :: pos133
private noncomputable def neg135 := box858 :: neg120
private noncomputable def mask135 := fullMask 1 box858 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box858 ||| a) eq133
private noncomputable def box859 : List (Fin 31) := [8,10,11,15,17,21,27]
private noncomputable def box860 : List (Fin 31) := [9,11,12,15,17,20,27]
private noncomputable def box861 : List (Fin 31) := [8,11,12,16,17,21,26]
private noncomputable def box862 : List (Fin 31) := [6,10,12,16,17,22,26]
private noncomputable def box863 : List (Fin 31) := [1,9,11,16,23,26,29]
private noncomputable def box864 : List (Fin 31) := [4,9,12,16,20,22,26]
private noncomputable def box865 : List (Fin 31) := [4,7,11,16,19,22,28]
private noncomputable def box866 : List (Fin 31) := [1,10,15,17,21,24,29]
private noncomputable def box867 : List (Fin 31) := [4,10,11,17,20,22,26]
private noncomputable def box868 : List (Fin 31) := [1,7,12,17,21,28,29]
private noncomputable def box869 : List (Fin 31) := [7,9,11,12,20,22,28]
private noncomputable def box870 : List (Fin 31) := [4,9,12,15,21,22,26]
private noncomputable def box871 : List (Fin 31) := [7,9,11,14,17,21,28]
private noncomputable def leaf136 : SignCertificate.Tree 31 := .leaf [(1519,box767),(62,box859),(62,box860),(62,box861),(124,box862),(1860,box858),(527,box863),(434,box864),(372,box865),(651,box866),(93,box867),(341,box868),(217,box869),(279,box870),(124,box871)] [] 1519
private theorem checked136 : leaf136.checkCount tally 6 593775 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 30 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box872 : List (Fin 31) := [2,8,11,15,17,20,24]
private noncomputable def pos137 := box872 :: pos135
private noncomputable def neg137 := box872 :: neg120
private noncomputable def mask137 : Nat := unionDigits% 31 1 1 mask121 [1,4,7,9,13,27,29] [2,7,9,13,17,22,24] [1,5,12,16,18,21,27] [1,8,9,11,15,20,29] [1,8,10,13,17,23,27] [1,5,9,13,17,24,29] [2,5,8,13,18,23,27] [2,8,11,15,17,20,24]
private theorem cached137 : fullMask 1 box872 ||| mask135 = mask137 := by decide +kernel
private theorem eq137 : fullUnion 1 pos137 = mask137 := (congrArg (fun a => fullMask 1 box872 ||| a) eq135).trans cached137
private noncomputable def box873 : List (Fin 31) := [1,9,10,18,22,26,29]
private noncomputable def box874 : List (Fin 31) := [1,7,10,17,23,27,29]
private noncomputable def box875 : List (Fin 31) := [5,7,11,13,20,23,28]
private noncomputable def box876 : List (Fin 31) := [5,10,12,13,19,22,27]
private noncomputable def box877 : List (Fin 31) := [3,5,10,16,22,26,28]
private noncomputable def box878 : List (Fin 31) := [1,8,12,16,22,26,29]
private noncomputable def box879 : List (Fin 31) := [1,9,13,16,23,27,28]
private noncomputable def box880 : List (Fin 31) := [1,4,13,22,23,27,29]
private noncomputable def box881 : List (Fin 31) := [4,5,9,13,22,27,29]
private noncomputable def box882 : List (Fin 31) := [4,7,9,13,21,26,28]
private noncomputable def box883 : List (Fin 31) := [5,7,12,14,21,22,27]
private noncomputable def box884 : List (Fin 31) := [5,7,12,16,17,22,28]
private noncomputable def box885 : List (Fin 31) := [1,6,13,16,22,28,29]
private noncomputable def box886 : List (Fin 31) := [5,7,10,12,20,25,28]
private noncomputable def box887 : List (Fin 31) := [1,5,13,19,23,26,29]
private noncomputable def box888 : List (Fin 31) := [1,9,11,20,22,27,28]
private noncomputable def leaf138 : SignCertificate.Tree 31 := .leaf [(1209,box872),(775,box767),(62,box873),(341,box874),(155,box875),(62,box876),(93,box731),(186,box877),(62,box878),(93,box879),(155,box880),(124,box881),(155,box882),(62,box883),(31,box884),(93,box885),(124,box886),(31,box887),(31,box888)] [] 868
private theorem checked138 : leaf138.checkCount tally 6 593775 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 30 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box889 : List (Fin 31) := [1,4,6,12,21,26,29]
private noncomputable def pos139 := box889 :: pos137
private noncomputable def neg139 := box889 :: neg120
private noncomputable def mask139 := fullMask 1 box889 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box889 ||| a) eq137
private noncomputable def box890 : List (Fin 31) := [2,7,13,16,22,24,28]
private noncomputable def box891 : List (Fin 31) := [8,10,13,16,18,22,24]
private noncomputable def box892 : List (Fin 31) := [5,9,13,16,20,23,24]
private noncomputable def box893 : List (Fin 31) := [2,9,16,18,20,23,27]
private noncomputable def box894 : List (Fin 31) := [2,9,11,16,20,25,28]
private noncomputable def box895 : List (Fin 31) := [7,9,10,15,17,23,27]
private noncomputable def box896 : List (Fin 31) := [3,8,13,16,19,23,27]
private noncomputable def box897 : List (Fin 31) := [2,8,13,15,22,24,28]
private noncomputable def box898 : List (Fin 31) := [3,8,11,16,20,24,27]
private noncomputable def box899 : List (Fin 31) := [3,9,10,17,20,24,27]
private noncomputable def box900 : List (Fin 31) := [2,8,11,17,21,24,28]
private noncomputable def box901 : List (Fin 31) := [2,8,14,17,20,23,28]
private noncomputable def box902 : List (Fin 31) := [2,10,13,17,18,25,28]
private noncomputable def box903 : List (Fin 31) := [5,8,10,13,18,24,28]
private noncomputable def box904 : List (Fin 31) := [3,9,13,15,18,22,28]
private noncomputable def box905 : List (Fin 31) := [7,10,12,13,17,22,27]
private noncomputable def box906 : List (Fin 31) := [5,9,11,13,18,24,27]
private noncomputable def box907 : List (Fin 31) := [5,9,11,14,18,22,27]
private noncomputable def box908 : List (Fin 31) := [6,10,13,16,19,22,24]
private noncomputable def box909 : List (Fin 31) := [7,10,13,15,19,22,24]
private noncomputable def leaf140 : SignCertificate.Tree 31 := .leaf [(775,box890),(7812,box889),(5146,box767),(1457,box891),(155,box892),(2666,box731),(589,box893),(1953,box894),(31,box895),(930,box896),(62,box897),(1116,box898),(558,box899),(279,box900),(3441,box901),(713,box902),(527,box903),(62,box904),(124,box905),(1147,box906),(3317,box907),(837,box908),(899,box909)] [] 7812
private theorem checked140 : leaf140.checkCount tally 6 593775 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 30 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box910 : List (Fin 31) := [5,7,9,12,15,17,27]
private noncomputable def pos141 := box910 :: pos139
private noncomputable def neg141 := box910 :: neg120
private noncomputable def mask141 := fullMask 1 box910 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box910 ||| a) eq139
private noncomputable def box911 : List (Fin 31) := [2,8,11,19,21,23,28]
private noncomputable def box912 : List (Fin 31) := [1,7,13,18,23,24,29]
private noncomputable def box913 : List (Fin 31) := [1,10,11,20,21,24,29]
private noncomputable def box914 : List (Fin 31) := [4,8,13,15,18,23,26]
private noncomputable def box915 : List (Fin 31) := [2,4,11,17,22,26,29]
private noncomputable def box916 : List (Fin 31) := [2,8,12,16,22,23,28]
private noncomputable def box917 : List (Fin 31) := [1,9,16,19,22,23,28]
private noncomputable def box918 : List (Fin 31) := [1,10,13,19,21,24,28]
private noncomputable def box919 : List (Fin 31) := [4,8,11,15,19,24,26]
private noncomputable def box920 : List (Fin 31) := [2,7,10,16,21,24,29]
private noncomputable def leaf142 : SignCertificate.Tree 31 := .leaf [(217,box767),(217,box910),(31,box911),(31,box912),(31,box913),(62,box914),(124,box915),(31,box916),(62,box917),(93,box918),(31,box919),(31,box920)] [] 217
private theorem checked142 : leaf142.checkCount tally 6 593775 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 30 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box921 : List (Fin 31) := [5,7,10,13,16,21,26]
private noncomputable def pos143 := box921 :: pos141
private noncomputable def neg143 := box921 :: neg120
private noncomputable def mask143 := fullMask 1 box921 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box921 ||| a) eq141
private noncomputable def box922 : List (Fin 31) := [1,5,15,18,23,26,28]
private noncomputable def box923 : List (Fin 31) := [1,9,12,17,20,24,29]
private noncomputable def box924 : List (Fin 31) := [1,4,12,18,22,28,29]
private noncomputable def box925 : List (Fin 31) := [4,8,12,14,20,22,26]
private noncomputable def box926 : List (Fin 31) := [4,9,10,15,18,23,27]
private noncomputable def box927 : List (Fin 31) := [2,8,12,15,21,23,28]
private noncomputable def box928 : List (Fin 31) := [1,8,11,17,23,24,29]
private noncomputable def box929 : List (Fin 31) := [2,9,11,15,20,22,29]
private noncomputable def box930 : List (Fin 31) := [2,5,11,15,19,27,29]
private noncomputable def box931 : List (Fin 31) := [2,8,14,17,20,23,27]
private noncomputable def box932 : List (Fin 31) := [2,4,11,18,22,27,28]
private noncomputable def box933 : List (Fin 31) := [2,9,13,18,19,23,27]
private noncomputable def box934 : List (Fin 31) := [4,8,9,13,18,23,29]
private noncomputable def box935 : List (Fin 31) := [4,8,13,15,17,22,27]
private noncomputable def box936 : List (Fin 31) := [4,7,11,15,18,24,27]
private noncomputable def box937 : List (Fin 31) := [4,8,11,16,18,22,27]
private noncomputable def box938 : List (Fin 31) := [4,8,9,15,20,22,28]
private noncomputable def leaf144 : SignCertificate.Tree 31 := .leaf [(124,box922),(1302,box767),(1147,box921),(806,box923),(31,box924),(31,box925),(155,box926),(434,box927),(341,box928),(62,box929),(31,box930),(124,box931),(558,box932),(93,box933),(31,box934),(31,box935),(155,box936),(155,box937),(155,box938)] [] 1302
private theorem checked144 : leaf144.checkCount tally 6 593775 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 30 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box939 : List (Fin 31) := [3,6,11,15,21,23,27]
private noncomputable def box940 : List (Fin 31) := [1,8,11,16,22,23,29]
private noncomputable def box941 : List (Fin 31) := [1,6,12,16,22,24,29]
private noncomputable def box942 : List (Fin 31) := [2,7,12,16,18,22,29]
private noncomputable def box943 : List (Fin 31) := [2,5,10,16,18,26,29]
private noncomputable def box944 : List (Fin 31) := [2,7,9,15,20,25,28]
private noncomputable def box945 : List (Fin 31) := [2,9,13,15,21,23,26]
private noncomputable def box946 : List (Fin 31) := [4,7,9,12,20,24,28]
private noncomputable def box947 : List (Fin 31) := [4,8,10,13,19,24,27]
private noncomputable def box948 : List (Fin 31) := [4,9,11,15,18,21,27]
private noncomputable def box949 : List (Fin 31) := [4,7,11,14,20,22,27]
private noncomputable def box950 : List (Fin 31) := [1,8,12,15,22,23,29]
private noncomputable def box951 : List (Fin 31) := [2,5,10,12,22,26,29]
private noncomputable def box952 : List (Fin 31) := [4,5,11,15,20,24,27]
private noncomputable def box953 : List (Fin 31) := [1,5,12,17,20,26,29]
private noncomputable def box954 : List (Fin 31) := [3,7,13,15,18,23,27]
private noncomputable def box955 : List (Fin 31) := [4,7,12,16,17,23,27]
private noncomputable def box956 : List (Fin 31) := [2,7,13,17,20,24,26]
private noncomputable def box957 : List (Fin 31) := [5,9,11,16,17,22,26]
private noncomputable def box958 : List (Fin 31) := [1,7,10,17,21,27,28]
private noncomputable def box959 : List (Fin 31) := [4,6,10,13,18,25,28]
private noncomputable def box960 : List (Fin 31) := [4,8,11,13,18,22,28]
private noncomputable def box961 : List (Fin 31) := [2,7,10,17,20,23,28]
private noncomputable def box962 : List (Fin 31) := [5,8,10,13,17,23,28]
private noncomputable def box963 : List (Fin 31) := [1,7,15,18,21,24,27]
private noncomputable def box964 : List (Fin 31) := [1,10,13,15,20,24,28]
private noncomputable def box965 : List (Fin 31) := [2,8,10,16,21,24,27]
private noncomputable def leaf145 : SignCertificate.Tree 31 := .leaf [(372,box939),(18941,box767),(5487,box940),(403,box941),(3906,box942),(1333,box943),(1674,box731),(775,box944),(5704,box945),(5952,box946),(1674,box947),(4650,box948),(868,box949),(31,box950),(1674,box951),(992,box952),(7781,box953),(1302,box954),(868,box955),(589,box956),(3534,box957),(992,box958),(899,box959),(4712,box960),(1550,box961),(3627,box962),(3813,box963),(2108,box964),(5084,box965)] [] 20615
private theorem checked145 : leaf145.checkCount tally 6 593775 mask143 pos143 neg120 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 30 6 pos143 neg120 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf145 thresholdOK eq143 checked145
private theorem ok143 : SignCertificate.Excludes 30 6 pos141 neg120 := SignCertificate.splitExcludes box921 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 30 6 pos139 neg120 := SignCertificate.splitExcludes box910 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 30 6 pos137 neg120 := SignCertificate.splitExcludes box889 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 30 6 pos135 neg120 := SignCertificate.splitExcludes box872 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 30 6 pos133 neg120 := SignCertificate.splitExcludes box858 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 30 6 pos131 neg120 := SignCertificate.splitExcludes box840 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 30 6 pos129 neg120 := SignCertificate.splitExcludes box825 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 30 6 pos127 neg120 := SignCertificate.splitExcludes box814 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 30 6 pos125 neg120 := SignCertificate.splitExcludes box799 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 30 6 pos123 neg120 := SignCertificate.splitExcludes box792 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 30 6 pos121 neg120 := SignCertificate.splitExcludes box776 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 30 6 pos118 neg120 := SignCertificate.splitExcludes box768 (by decide) ok123 ok122
private noncomputable def box966 : List (Fin 31) := [1,2,6,11,16,28,29]
private noncomputable def pos146 := box966 :: pos120
private noncomputable def neg146 := box966 :: neg113
private noncomputable def mask146 := fullMask 1 box966 ||| mask120
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box966 ||| a) eq120
private noncomputable def box967 : List (Fin 31) := [6,9,14,17,19,22,25]
private noncomputable def box968 : List (Fin 31) := [5,9,11,15,21,23,26]
private noncomputable def box969 : List (Fin 31) := [4,8,13,18,21,22,26]
private noncomputable def box970 : List (Fin 31) := [3,9,12,19,21,22,27]
private noncomputable def box971 : List (Fin 31) := [7,8,12,15,21,22,26]
private noncomputable def box972 : List (Fin 31) := [3,8,12,15,20,25,27]
private noncomputable def box973 : List (Fin 31) := [3,8,10,18,22,24,27]
private noncomputable def box974 : List (Fin 31) := [4,9,13,17,21,24,25]
private noncomputable def leaf147 : SignCertificate.Tree 31 := .leaf [(31,box716),(217,box966),(62,box967),(31,box968),(186,box731),(124,box816),(31,box969),(62,box970),(31,box971),(93,box972),(31,box973),(62,box974)] [] 217
private theorem checked147 : leaf147.checkCount tally 6 593775 mask120 pos120 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 30 6 pos120 neg146 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf147 thresholdOK eq120 checked147
private noncomputable def box975 : List (Fin 31) := [1,6,9,10,13,22,29]
private noncomputable def pos148 := box975 :: pos146
private noncomputable def neg148 := box975 :: neg113
private noncomputable def mask148 := fullMask 1 box975 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box975 ||| a) eq146
private noncomputable def box976 : List (Fin 31) := [2,11,14,16,21,24,27]
private noncomputable def box977 : List (Fin 31) := [2,5,15,20,23,25,28]
private noncomputable def box978 : List (Fin 31) := [2,7,11,19,21,25,28]
private noncomputable def box979 : List (Fin 31) := [4,7,12,18,20,24,26]
private noncomputable def box980 : List (Fin 31) := [3,5,12,19,21,25,28]
private noncomputable def box981 : List (Fin 31) := [2,8,15,18,21,24,27]
private noncomputable def box982 : List (Fin 31) := [4,8,14,16,19,23,26]
private noncomputable def box983 : List (Fin 31) := [2,7,13,18,20,25,28]
private noncomputable def leaf149 : SignCertificate.Tree 31 := .leaf [(62,box976),(124,box716),(217,box975),(93,box731),(31,box977),(31,box978),(124,box979),(93,box980),(31,box981),(93,box982),(62,box983)] [] 217
private theorem checked149 : leaf149.checkCount tally 6 593775 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 30 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box984 : List (Fin 31) := [2,4,6,12,18,23,27]
private noncomputable def pos150 := box984 :: pos148
private noncomputable def neg150 := box984 :: neg113
private noncomputable def mask150 := fullMask 1 box984 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box984 ||| a) eq148
private noncomputable def box985 : List (Fin 31) := [1,9,14,20,22,26,28]
private noncomputable def box986 : List (Fin 31) := [8,11,14,16,18,21,25]
private noncomputable def box987 : List (Fin 31) := [7,11,13,16,19,21,25]
private noncomputable def box988 : List (Fin 31) := [3,8,13,15,20,21,29]
private noncomputable def box989 : List (Fin 31) := [3,7,11,16,20,22,29]
private noncomputable def box990 : List (Fin 31) := [9,10,11,14,20,22,26]
private noncomputable def box991 : List (Fin 31) := [1,9,13,16,22,26,29]
private noncomputable def box992 : List (Fin 31) := [1,8,16,18,21,25,29]
private noncomputable def box993 : List (Fin 31) := [1,7,15,19,21,26,29]
private noncomputable def box994 : List (Fin 31) := [1,9,15,20,21,24,29]
private noncomputable def leaf151 : SignCertificate.Tree 31 := .leaf [(186,box716),(465,box731),(1023,box984),(93,box985),(93,box986),(31,box987),(62,box988),(31,box989),(341,box990),(186,box991),(310,box992),(31,box993),(31,box994)] [] 651
private theorem checked151 : leaf151.checkCount tally 6 593775 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 30 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box995 : List (Fin 31) := [2,5,7,12,16,20,28]
private noncomputable def pos152 := box995 :: pos150
private noncomputable def neg152 := box995 :: neg113
private noncomputable def mask152 := fullMask 1 box995 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box995 ||| a) eq150
private noncomputable def box996 : List (Fin 31) := [4,9,11,18,21,22,26]
private noncomputable def box997 : List (Fin 31) := [1,6,18,19,24,25,29]
private noncomputable def box998 : List (Fin 31) := [4,6,13,18,23,24,26]
private noncomputable def box999 : List (Fin 31) := [1,6,15,19,22,26,29]
private noncomputable def box1000 : List (Fin 31) := [1,14,17,20,23,25,27]
private noncomputable def box1001 : List (Fin 31) := [1,13,15,19,24,26,27]
private noncomputable def box1002 : List (Fin 31) := [1,9,11,19,23,25,29]
private noncomputable def box1003 : List (Fin 31) := [4,8,11,15,21,24,26]
private noncomputable def box1004 : List (Fin 31) := [3,8,10,18,21,24,27]
private noncomputable def box1005 : List (Fin 31) := [4,9,10,15,19,24,27]
private noncomputable def box1006 : List (Fin 31) := [4,10,13,17,21,22,25]
private noncomputable def box1007 : List (Fin 31) := [3,10,13,18,22,24,25]
private noncomputable def leaf153 : SignCertificate.Tree 31 := .leaf [(372,box716),(837,box995),(279,box731),(31,box996),(31,box997),(31,box998),(124,box999),(31,box1000),(155,box1001),(310,box1002),(310,box1003),(62,box1004),(31,box1005),(248,box1006),(31,box1007)] [] 651
private theorem checked153 : leaf153.checkCount tally 6 593775 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 30 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1008 : List (Fin 31) := [3,5,9,12,16,20,26]
private noncomputable def pos154 := box1008 :: pos152
private noncomputable def neg154 := box1008 :: neg113
private noncomputable def mask154 := fullMask 1 box1008 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box1008 ||| a) eq152
private noncomputable def box1009 : List (Fin 31) := [2,6,11,18,22,24,29]
private noncomputable def box1010 : List (Fin 31) := [1,8,15,18,22,24,29]
private noncomputable def box1011 : List (Fin 31) := [1,7,15,20,21,25,29]
private noncomputable def box1012 : List (Fin 31) := [2,8,10,15,23,24,29]
private noncomputable def box1013 : List (Fin 31) := [2,7,13,15,19,25,29]
private noncomputable def box1014 : List (Fin 31) := [2,7,11,19,23,24,28]
private noncomputable def box1015 : List (Fin 31) := [2,6,13,18,22,25,28]
private noncomputable def box1016 : List (Fin 31) := [1,11,13,18,21,24,29]
private noncomputable def box1017 : List (Fin 31) := [1,8,13,18,22,25,29]
private noncomputable def box1018 : List (Fin 31) := [2,8,11,17,22,24,28]
private noncomputable def box1019 : List (Fin 31) := [1,11,15,20,22,24,28]
private noncomputable def box1020 : List (Fin 31) := [1,10,15,19,21,25,28]
private noncomputable def leaf155 : SignCertificate.Tree 31 := .leaf [(372,box716),(62,box1009),(930,box1008),(62,box1010),(155,box1011),(31,box1012),(279,box731),(155,box1013),(341,box1014),(31,box1015),(31,box1016),(155,box1017),(31,box1018),(93,box1019),(155,box1020)] [] 651
private theorem checked155 : leaf155.checkCount tally 6 593775 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 30 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1021 : List (Fin 31) := [1,9,12,15,16,20,23]
private noncomputable def pos156 := box1021 :: pos154
private noncomputable def neg156 := box1021 :: neg113
private noncomputable def mask156 := fullMask 1 box1021 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box1021 ||| a) eq154
private noncomputable def box1022 : List (Fin 31) := [5,6,10,13,22,25,28]
private noncomputable def box1023 : List (Fin 31) := [3,6,11,17,21,24,28]
private noncomputable def box1024 : List (Fin 31) := [4,5,7,19,25,26,29]
private noncomputable def box1025 : List (Fin 31) := [4,6,7,18,22,26,29]
private noncomputable def box1026 : List (Fin 31) := [4,7,11,13,17,25,29]
private noncomputable def box1027 : List (Fin 31) := [4,7,11,17,21,24,26]
private noncomputable def box1028 : List (Fin 31) := [4,6,8,13,22,26,29]
private noncomputable def box1029 : List (Fin 31) := [4,6,10,13,21,27,28]
private noncomputable def box1030 : List (Fin 31) := [2,5,11,20,24,26,28]
private noncomputable def box1031 : List (Fin 31) := [2,5,10,19,23,25,29]
private noncomputable def leaf157 : SignCertificate.Tree 31 := .leaf [(186,box716),(279,box1021),(62,box1022),(62,box846),(31,box1023),(31,box839),(31,box1024),(31,box731),(62,box1025),(31,box1026),(31,box1027),(31,box1028),(31,box1029),(31,box1030),(31,box1031)] [] 217
private theorem checked157 : leaf157.checkCount tally 6 593775 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 30 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1032 : List (Fin 31) := [1,4,6,8,21,26,29]
private noncomputable def pos158 := box1032 :: pos156
private noncomputable def neg158 := box1032 :: neg113
private noncomputable def mask158 := fullMask 1 box1032 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box1032 ||| a) eq156
private noncomputable def box1033 : List (Fin 31) := [2,7,12,17,20,25,28]
private noncomputable def box1034 : List (Fin 31) := [6,11,13,16,20,22,24]
private noncomputable def box1035 : List (Fin 31) := [3,9,12,15,18,23,28]
private noncomputable def box1036 : List (Fin 31) := [2,9,13,18,22,23,27]
private noncomputable def box1037 : List (Fin 31) := [2,10,13,17,19,23,28]
private noncomputable def box1038 : List (Fin 31) := [3,9,11,16,19,24,27]
private noncomputable def box1039 : List (Fin 31) := [3,7,12,16,20,24,27]
private noncomputable def box1040 : List (Fin 31) := [2,11,14,15,20,25,27]
private noncomputable def box1041 : List (Fin 31) := [6,11,13,15,18,22,25]
private noncomputable def box1042 : List (Fin 31) := [5,9,13,16,19,22,25]
private noncomputable def box1043 : List (Fin 31) := [3,9,12,16,19,22,28]
private noncomputable def leaf159 : SignCertificate.Tree 31 := .leaf [(31,box716),(217,box1032),(62,box1033),(31,box1034),(31,box1035),(186,box731),(31,box1036),(62,box1037),(31,box1038),(62,box1039),(62,box1040),(62,box1041),(31,box1042),(62,box1043)] [] 217
private theorem checked159 : leaf159.checkCount tally 6 593775 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 30 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1044 : List (Fin 31) := [4,6,9,12,15,22,24]
private noncomputable def pos160 := box1044 :: pos158
private noncomputable def neg160 := box1044 :: neg113
private noncomputable def mask160 : Nat := unionDigits% 31 1 1 mask120 [1,2,6,11,16,28,29] [1,6,9,10,13,22,29] [2,4,6,12,18,23,27] [2,5,7,12,16,20,28] [3,5,9,12,16,20,26] [1,9,12,15,16,20,23] [1,4,6,8,21,26,29] [4,6,9,12,15,22,24]
private theorem cached160 : fullMask 1 box1044 ||| mask158 = mask160 := by decide +kernel
private theorem eq160 : fullUnion 1 pos160 = mask160 := (congrArg (fun a => fullMask 1 box1044 ||| a) eq158).trans cached160
private noncomputable def box1045 : List (Fin 31) := [2,8,15,18,19,25,27]
private noncomputable def box1046 : List (Fin 31) := [2,10,16,18,19,23,27]
private noncomputable def box1047 : List (Fin 31) := [2,8,11,20,21,23,28]
private noncomputable def box1048 : List (Fin 31) := [2,10,11,19,20,23,28]
private noncomputable def box1049 : List (Fin 31) := [2,5,12,17,21,25,29]
private noncomputable def box1050 : List (Fin 31) := [1,10,15,18,20,26,28]
private noncomputable def box1051 : List (Fin 31) := [1,7,11,18,21,27,29]
private noncomputable def box1052 : List (Fin 31) := [1,7,13,19,21,25,29]
private noncomputable def box1053 : List (Fin 31) := [2,7,11,16,20,26,28]
private noncomputable def box1054 : List (Fin 31) := [1,9,11,17,21,26,29]
private noncomputable def box1055 : List (Fin 31) := [1,5,14,19,23,26,29]
private noncomputable def box1056 : List (Fin 31) := [2,9,13,19,21,25,26]
private noncomputable def box1057 : List (Fin 31) := [3,5,11,18,20,26,28]
private noncomputable def box1058 : List (Fin 31) := [5,10,11,17,19,21,26]
private noncomputable def leaf161 : SignCertificate.Tree 31 := .leaf [(31,box1045),(1116,box716),(1643,box1044),(124,box1046),(155,box1047),(279,box1048),(341,box1049),(341,box1050),(31,box1051),(589,box1052),(341,box1053),(186,box731),(124,box1054),(217,box1055),(31,box1056),(186,box1057),(31,box1058)] [] 1302
private theorem checked161 : leaf161.checkCount tally 6 593775 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 30 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box1059 : List (Fin 31) := [1,4,13,15,19,24,26]
private noncomputable def pos162 := box1059 :: pos160
private noncomputable def neg162 := box1059 :: neg113
private noncomputable def mask162 := fullMask 1 box1059 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1059 ||| a) eq160
private noncomputable def box1060 : List (Fin 31) := [5,7,10,11,20,25,29]
private noncomputable def box1061 : List (Fin 31) := [3,7,11,18,20,23,27]
private noncomputable def box1062 : List (Fin 31) := [6,9,11,12,21,22,28]
private noncomputable def box1063 : List (Fin 31) := [6,8,11,12,19,23,28]
private noncomputable def box1064 : List (Fin 31) := [2,7,12,18,21,23,28]
private noncomputable def box1065 : List (Fin 31) := [2,8,11,16,21,22,29]
private noncomputable def box1066 : List (Fin 31) := [5,7,10,17,20,22,27]
private noncomputable def box1067 : List (Fin 31) := [3,7,9,18,21,22,29]
private noncomputable def box1068 : List (Fin 31) := [6,8,12,16,20,22,25]
private noncomputable def box1069 : List (Fin 31) := [2,6,11,18,21,25,28]
private noncomputable def box1070 : List (Fin 31) := [2,6,9,16,22,25,29]
private noncomputable def box1071 : List (Fin 31) := [5,8,10,12,18,23,29]
private noncomputable def box1072 : List (Fin 31) := [5,9,10,16,20,21,27]
private noncomputable def box1073 : List (Fin 31) := [6,7,11,18,19,21,27]
private noncomputable def box1074 : List (Fin 31) := [2,7,11,16,20,25,28]
private noncomputable def leaf163 : SignCertificate.Tree 31 := .leaf [(1426,box716),(2387,box1059),(279,box1060),(279,box1061),(155,box165),(651,box1062),(93,box1063),(217,box1064),(124,box1065),(961,box731),(31,box1066),(527,box1067),(62,box1068),(434,box1069),(775,box1070),(682,box1071),(434,box1072),(217,box1073),(837,box1074)] [] 2387
private theorem checked163 : leaf163.checkCount tally 6 593775 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 30 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box1075 : List (Fin 31) := [2,5,9,13,21,23,25]
private noncomputable def pos164 := box1075 :: pos162
private noncomputable def neg164 := box1075 :: neg113
private noncomputable def mask164 := fullMask 1 box1075 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1075 ||| a) eq162
private noncomputable def box1076 : List (Fin 31) := [1,6,12,19,20,28,29]
private noncomputable def box1077 : List (Fin 31) := [4,7,11,14,18,26,27]
private noncomputable def box1078 : List (Fin 31) := [4,6,10,16,19,22,29]
private noncomputable def box1079 : List (Fin 31) := [4,7,12,16,18,20,29]
private noncomputable def box1080 : List (Fin 31) := [4,10,11,16,19,20,28]
private noncomputable def box1081 : List (Fin 31) := [1,8,12,16,20,26,29]
private noncomputable def box1082 : List (Fin 31) := [1,9,12,16,19,27,29]
private noncomputable def box1083 : List (Fin 31) := [4,7,12,15,18,22,28]
private noncomputable def box1084 : List (Fin 31) := [1,11,15,18,20,24,28]
private noncomputable def box1085 : List (Fin 31) := [1,7,11,18,21,26,29]
private noncomputable def box1086 : List (Fin 31) := [5,7,12,17,19,22,26]
private noncomputable def box1087 : List (Fin 31) := [3,6,12,16,19,24,28]
private noncomputable def box1088 : List (Fin 31) := [5,6,11,16,19,24,27]
private noncomputable def box1089 : List (Fin 31) := [4,7,10,15,19,23,28]
private noncomputable def leaf165 : SignCertificate.Tree 31 := .leaf [(31,box1076),(310,box716),(527,box1075),(124,box731),(62,box1077),(62,box1078),(62,box1079),(93,box1080),(124,box1081),(31,box1082),(124,box1083),(124,box1084),(124,box1085),(31,box1086),(31,box1087),(31,box1088),(31,box1089)] [] 434
private theorem checked165 : leaf165.checkCount tally 6 593775 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 30 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1090 : List (Fin 31) := [1,2,7,18,21,26,29]
private noncomputable def pos166 := box1090 :: pos164
private noncomputable def neg166 := box1090 :: neg113
private noncomputable def mask166 := fullMask 1 box1090 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1090 ||| a) eq164
private noncomputable def box1091 : List (Fin 31) := [6,8,11,15,20,23,25]
private noncomputable def box1092 : List (Fin 31) := [5,8,9,12,20,25,28]
private noncomputable def box1093 : List (Fin 31) := [4,8,12,13,19,24,27]
private noncomputable def box1094 : List (Fin 31) := [4,6,12,13,21,24,28]
private noncomputable def box1095 : List (Fin 31) := [4,9,12,15,20,24,25]
private noncomputable def box1096 : List (Fin 31) := [4,9,13,16,19,23,25]
private noncomputable def box1097 : List (Fin 31) := [4,6,11,16,20,22,28]
private noncomputable def box1098 : List (Fin 31) := [3,8,10,16,20,24,27]
private noncomputable def box1099 : List (Fin 31) := [3,9,11,16,20,22,27]
private noncomputable def box1100 : List (Fin 31) := [3,8,12,13,18,25,28]
private noncomputable def box1101 : List (Fin 31) := [3,6,11,15,19,25,28]
private noncomputable def box1102 : List (Fin 31) := [6,8,11,14,16,22,28]
private noncomputable def box1103 : List (Fin 31) := [6,9,12,13,17,22,27]
private noncomputable def leaf167 : SignCertificate.Tree 31 := .leaf [(31,box716),(434,box1090),(31,box1091),(31,box1092),(155,box1093),(62,box1094),(124,box1095),(62,box1096),(403,box731),(31,box1097),(31,box1098),(186,box1099),(31,box1100),(155,box1101),(124,box1102),(31,box1103)] [] 434
private theorem checked167 : leaf167.checkCount tally 6 593775 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 30 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1104 : List (Fin 31) := [3,4,6,9,16,25,29]
private noncomputable def pos168 := box1104 :: pos166
private noncomputable def neg168 := box1104 :: neg113
private noncomputable def mask168 := fullMask 1 box1104 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1104 ||| a) eq166
private noncomputable def box1105 : List (Fin 31) := [5,8,11,15,19,21,26]
private noncomputable def box1106 : List (Fin 31) := [1,12,13,20,22,24,27]
private noncomputable def box1107 : List (Fin 31) := [2,12,13,20,21,22,26]
private noncomputable def box1108 : List (Fin 31) := [2,10,13,17,20,22,27]
private noncomputable def box1109 : List (Fin 31) := [2,10,13,15,19,22,28]
private noncomputable def box1110 : List (Fin 31) := [2,7,11,16,20,24,28]
private noncomputable def box1111 : List (Fin 31) := [1,7,15,19,20,26,28]
private noncomputable def box1112 : List (Fin 31) := [2,7,11,15,20,25,28]
private noncomputable def box1113 : List (Fin 31) := [1,7,12,19,21,27,28]
private noncomputable def box1114 : List (Fin 31) := [1,8,13,17,21,26,28]
private noncomputable def box1115 : List (Fin 31) := [1,8,12,17,22,26,28]
private noncomputable def box1116 : List (Fin 31) := [2,7,15,18,20,23,27]
private noncomputable def box1117 : List (Fin 31) := [1,7,13,18,21,24,29]
private noncomputable def box1118 : List (Fin 31) := [2,8,13,15,21,24,27]
private noncomputable def box1119 : List (Fin 31) := [2,7,12,17,19,24,28]
private noncomputable def box1120 : List (Fin 31) := [1,9,12,17,21,26,28]
private noncomputable def box1121 : List (Fin 31) := [4,8,13,15,20,21,26]
private noncomputable def box1122 : List (Fin 31) := [1,10,15,19,21,24,27]
private noncomputable def leaf169 : SignCertificate.Tree 31 := .leaf [(31,box716),(372,box1105),(837,box1104),(279,box1106),(62,box1107),(837,box731),(217,box1108),(62,box1109),(124,box1110),(93,box1111),(31,box1112),(62,box1113),(31,box1114),(248,box1115),(31,box1116),(31,box1117),(155,box1118),(186,box1119),(31,box1120),(31,box1121),(93,box1122)] [] 868
private theorem checked169 : leaf169.checkCount tally 6 593775 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 30 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1123 : List (Fin 31) := [2,6,9,13,18,23,28]
private noncomputable def pos170 := box1123 :: pos168
private noncomputable def neg170 := box1123 :: neg113
private noncomputable def mask170 := fullMask 1 box1123 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1123 ||| a) eq168
private noncomputable def box1124 : List (Fin 31) := [5,7,12,15,18,22,26]
private noncomputable def box1125 : List (Fin 31) := [4,7,12,16,19,22,26]
private noncomputable def box1126 : List (Fin 31) := [5,7,12,16,19,21,26]
private noncomputable def box1127 : List (Fin 31) := [1,7,12,18,21,24,29]
private noncomputable def box1128 : List (Fin 31) := [1,4,14,20,24,25,29]
private noncomputable def box1129 : List (Fin 31) := [5,10,11,15,19,21,25]
private noncomputable def box1130 : List (Fin 31) := [1,9,15,19,21,24,27]
private noncomputable def box1131 : List (Fin 31) := [3,5,12,18,22,24,27]
private noncomputable def box1132 : List (Fin 31) := [1,4,12,21,23,26,29]
private noncomputable def box1133 : List (Fin 31) := [1,10,11,15,20,25,29]
private noncomputable def box1134 : List (Fin 31) := [3,8,11,16,19,24,26]
private noncomputable def box1135 : List (Fin 31) := [1,8,10,16,22,25,29]
private noncomputable def box1136 : List (Fin 31) := [1,8,11,16,22,24,29]
private noncomputable def box1137 : List (Fin 31) := [1,5,10,19,22,27,29]
private noncomputable def box1138 : List (Fin 31) := [3,5,11,14,20,24,29]
private noncomputable def box1139 : List (Fin 31) := [3,7,11,16,21,24,26]
private noncomputable def leaf171 : SignCertificate.Tree 31 := .leaf [(2635,box716),(3255,box1123),(155,box1124),(2015,box1125),(186,box1126),(465,box1127),(620,box731),(837,box1128),(1674,box1129),(93,box1130),(31,box1131),(403,box1132),(403,box1133),(62,box1134),(341,box1135),(217,box1136),(496,box1137),(93,box1138),(434,box1139)] [] 3255
private theorem checked171 : leaf171.checkCount tally 6 593775 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 30 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1140 : List (Fin 31) := [4,9,10,13,18,21,23]
private noncomputable def pos172 := box1140 :: pos170
private noncomputable def neg172 := box1140 :: neg113
private noncomputable def mask172 := fullMask 1 box1140 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box1140 ||| a) eq170
private noncomputable def box1141 : List (Fin 31) := [2,5,11,16,19,25,29]
private noncomputable def box1142 : List (Fin 31) := [4,7,12,16,20,22,25]
private noncomputable def box1143 : List (Fin 31) := [6,7,10,15,19,24,25]
private noncomputable def box1144 : List (Fin 31) := [4,7,11,16,19,24,25]
private noncomputable def box1145 : List (Fin 31) := [1,6,9,17,23,26,29]
private noncomputable def box1146 : List (Fin 31) := [5,6,12,15,21,22,26]
private noncomputable def box1147 : List (Fin 31) := [2,5,12,15,22,26,28]
private noncomputable def box1148 : List (Fin 31) := [1,6,11,18,24,26,28]
private noncomputable def box1149 : List (Fin 31) := [2,6,12,15,21,25,28]
private noncomputable def box1150 : List (Fin 31) := [1,5,12,19,20,26,29]
private noncomputable def box1151 : List (Fin 31) := [1,6,13,17,20,25,29]
private noncomputable def box1152 : List (Fin 31) := [2,6,14,15,20,25,28]
private noncomputable def box1153 : List (Fin 31) := [1,7,11,16,22,24,29]
private noncomputable def leaf173 : SignCertificate.Tree 31 := .leaf [(31,box1141),(217,box716),(186,box1140),(31,box1142),(31,box1143),(31,box1144),(31,box1145),(31,box1146),(62,box1147),(31,box1148),(31,box1149),(62,box1150),(31,box1151),(31,box1152),(62,box1110),(62,box1153)] [] 217
private theorem checked173 : leaf173.checkCount tally 6 593775 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 30 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1154 : List (Fin 31) := [1,8,13,19,21,25,26]
private noncomputable def box1155 : List (Fin 31) := [6,7,11,16,18,21,25]
private noncomputable def box1156 : List (Fin 31) := [5,7,11,16,19,21,25]
private noncomputable def box1157 : List (Fin 31) := [6,7,12,15,18,21,25]
private noncomputable def box1158 : List (Fin 31) := [4,6,10,12,18,26,28]
private noncomputable def box1159 : List (Fin 31) := [3,4,12,15,20,25,28]
private noncomputable def box1160 : List (Fin 31) := [1,7,9,16,22,24,29]
private noncomputable def box1161 : List (Fin 31) := [1,6,9,13,23,27,29]
private noncomputable def box1162 : List (Fin 31) := [1,5,9,13,23,28,29]
private noncomputable def box1163 : List (Fin 31) := [4,6,10,13,22,24,27]
private noncomputable def box1164 : List (Fin 31) := [2,8,13,15,19,22,27]
private noncomputable def box1165 : List (Fin 31) := [2,6,11,16,20,24,28]
private noncomputable def box1166 : List (Fin 31) := [4,9,11,15,19,20,26]
private noncomputable def box1167 : List (Fin 31) := [3,6,11,17,20,23,26]
private noncomputable def box1168 : List (Fin 31) := [2,6,10,13,20,25,29]
private noncomputable def box1169 : List (Fin 31) := [2,7,12,18,20,23,26]
private noncomputable def box1170 : List (Fin 31) := [1,7,13,19,20,23,28]
private noncomputable def box1171 : List (Fin 31) := [3,7,13,15,18,21,27]
private noncomputable def box1172 : List (Fin 31) := [1,4,11,18,22,25,29]
private noncomputable def box1173 : List (Fin 31) := [3,5,9,12,21,25,29]
private noncomputable def box1174 : List (Fin 31) := [1,4,12,18,21,25,29]
private noncomputable def box1175 : List (Fin 31) := [5,8,12,13,18,24,25]
private noncomputable def leaf174 : SignCertificate.Tree 31 := .leaf [(248,box1154),(31,box1155),(186,box1156),(62,box1157),(434,box1158),(279,box1159),(899,box731),(620,box716),(713,box1160),(31,box1161),(124,box1162),(93,box1163),(589,box1164),(589,box1165),(403,box1166),(186,box1167),(93,box1168),(248,box1169),(93,box1170),(186,box1171),(124,box1172),(248,box1173),(186,box1174),(62,box1175)] [] 1519
private theorem checked174 : leaf174.checkCount tally 6 593775 mask172 pos172 neg113 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 30 6 pos172 neg113 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf174 thresholdOK eq172 checked174
private theorem ok172 : SignCertificate.Excludes 30 6 pos170 neg113 := SignCertificate.splitExcludes box1140 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 30 6 pos168 neg113 := SignCertificate.splitExcludes box1123 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 30 6 pos166 neg113 := SignCertificate.splitExcludes box1104 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 30 6 pos164 neg113 := SignCertificate.splitExcludes box1090 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 30 6 pos162 neg113 := SignCertificate.splitExcludes box1075 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 30 6 pos160 neg113 := SignCertificate.splitExcludes box1059 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 30 6 pos158 neg113 := SignCertificate.splitExcludes box1044 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 30 6 pos156 neg113 := SignCertificate.splitExcludes box1032 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 30 6 pos154 neg113 := SignCertificate.splitExcludes box1021 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 30 6 pos152 neg113 := SignCertificate.splitExcludes box1008 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 30 6 pos150 neg113 := SignCertificate.splitExcludes box995 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 30 6 pos148 neg113 := SignCertificate.splitExcludes box984 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 30 6 pos146 neg113 := SignCertificate.splitExcludes box975 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 30 6 pos120 neg113 := SignCertificate.splitExcludes box966 (by decide) ok148 ok147
private theorem ok120 : SignCertificate.Excludes 30 6 pos118 neg113 := SignCertificate.splitExcludes box767 (by decide) ok146 ok121
private theorem ok118 : SignCertificate.Excludes 30 6 pos116 neg113 := SignCertificate.splitExcludes box757 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 30 6 pos114 neg113 := SignCertificate.splitExcludes box742 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 30 6 pos111 neg113 := SignCertificate.splitExcludes box732 (by decide) ok116 ok115
private noncomputable def box1176 : List (Fin 31) := [2,6,9,12,16,21,25]
private noncomputable def pos175 := box1176 :: pos113
private noncomputable def neg175 := box1176 :: neg108
private noncomputable def mask175 := fullMask 1 box1176 ||| mask113
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1176 ||| a) eq113
private noncomputable def box1177 : List (Fin 31) := [1,5,18,21,24,27,29]
private noncomputable def leaf176 : SignCertificate.Tree 31 := .leaf [(217,box716),(434,box1176),(31,box1177),(186,box771),(93,box795)] [] 217
private theorem checked176 : leaf176.checkCount tally 6 593775 mask113 pos113 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 30 6 pos113 neg175 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf176 thresholdOK eq113 checked176
private noncomputable def box1178 : List (Fin 31) := [1,4,7,12,16,21,29]
private noncomputable def pos177 := box1178 :: pos175
private noncomputable def neg177 := box1178 :: neg108
private noncomputable def mask177 := fullMask 1 box1178 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1178 ||| a) eq175
private noncomputable def box1179 : List (Fin 31) := [6,10,11,17,19,22,26]
private noncomputable def box1180 : List (Fin 31) := [6,10,11,14,19,24,26]
private noncomputable def box1181 : List (Fin 31) := [5,9,10,17,20,24,26]
private noncomputable def box1182 : List (Fin 31) := [2,10,17,20,23,24,26]
private noncomputable def box1183 : List (Fin 31) := [5,6,13,15,20,23,28]
private noncomputable def box1184 : List (Fin 31) := [2,6,13,19,23,25,28]
private noncomputable def box1185 : List (Fin 31) := [5,10,13,17,20,22,25]
private noncomputable def box1186 : List (Fin 31) := [5,6,10,15,22,24,28]
private noncomputable def box1187 : List (Fin 31) := [6,9,15,19,21,23,24]
private noncomputable def box1188 : List (Fin 31) := [2,9,15,17,19,24,28]
private noncomputable def box1189 : List (Fin 31) := [2,9,13,17,20,24,28]
private noncomputable def box1190 : List (Fin 31) := [2,9,11,18,20,25,28]
private noncomputable def leaf178 : SignCertificate.Tree 31 := .leaf [(434,box716),(434,box1178),(31,box1179),(124,box1180),(31,box1181),(62,box1182),(186,box968),(31,box1183),(186,box1184),(155,box1185),(31,box1186),(31,box1187),(31,box1188),(62,box1189),(93,box1190)] [] 434
private theorem checked178 : leaf178.checkCount tally 6 593775 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 30 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1191 : List (Fin 31) := [4,6,9,12,16,19,23]
private noncomputable def pos179 := box1191 :: pos177
private noncomputable def neg179 := box1191 :: neg108
private noncomputable def mask179 : Nat := unionDigits% 31 1 1 seedMask [0,6,13,17,22,25,27] [2,5,8,13,14,20,23] [1,5,10,15,19,22,26] [1,5,9,11,15,23,28] [0,5,10,14,17,23,30] [2,6,9,12,16,21,25] [1,4,7,12,16,21,29] [4,6,9,12,16,19,23]
private theorem cached179 : fullMask 1 box1191 ||| mask177 = mask179 := by decide +kernel
private theorem eq179 : fullUnion 1 pos179 = mask179 := (congrArg (fun a => fullMask 1 box1191 ||| a) eq177).trans cached179
private noncomputable def box1192 : List (Fin 31) := [1,10,12,17,21,26,29]
private noncomputable def box1193 : List (Fin 31) := [1,10,12,20,21,25,29]
private noncomputable def box1194 : List (Fin 31) := [2,5,13,22,23,26,28]
private noncomputable def box1195 : List (Fin 31) := [2,5,12,18,23,25,29]
private noncomputable def box1196 : List (Fin 31) := [2,5,16,19,22,24,29]
private noncomputable def box1197 : List (Fin 31) := [2,10,11,15,22,25,28]
private noncomputable def box1198 : List (Fin 31) := [2,5,15,20,22,26,28]
private noncomputable def box1199 : List (Fin 31) := [1,7,11,20,24,26,29]
private noncomputable def box1200 : List (Fin 31) := [1,7,15,20,22,25,29]
private noncomputable def box1201 : List (Fin 31) := [1,10,15,18,24,25,28]
private noncomputable def box1202 : List (Fin 31) := [1,11,13,17,21,25,29]
private noncomputable def leaf180 : SignCertificate.Tree 31 := .leaf [(1953,box716),(2790,box1191),(341,box1192),(248,box1193),(93,box1194),(93,box1195),(124,box1196),(682,box1197),(806,box1198),(713,box1199),(248,box1200),(217,box1201),(186,box1202),(155,box818)] [] 1953
private theorem checked180 : leaf180.checkCount tally 6 593775 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 30 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1203 : List (Fin 31) := [1,9,11,13,18,20,24]
private noncomputable def pos181 := box1203 :: pos179
private noncomputable def neg181 := box1203 :: neg108
private noncomputable def mask181 := fullMask 1 box1203 ||| mask179
private theorem eq181 : fullUnion 1 pos181 = mask181 := congrArg (fun a => fullMask 1 box1203 ||| a) eq179
private noncomputable def box1204 : List (Fin 31) := [6,7,10,18,21,25,26]
private noncomputable def box1205 : List (Fin 31) := [4,5,14,18,22,23,28]
private noncomputable def box1206 : List (Fin 31) := [5,6,7,20,23,25,29]
private noncomputable def box1207 : List (Fin 31) := [4,6,10,16,21,24,28]
private noncomputable def box1208 : List (Fin 31) := [2,6,15,16,21,26,28]
private noncomputable def box1209 : List (Fin 31) := [4,6,7,17,23,26,29]
private noncomputable def box1210 : List (Fin 31) := [4,5,7,16,25,28,29]
private noncomputable def box1211 : List (Fin 31) := [2,5,12,15,22,26,29]
private noncomputable def box1212 : List (Fin 31) := [4,7,10,20,21,23,27]
private noncomputable def box1213 : List (Fin 31) := [5,7,10,14,20,23,28]
private noncomputable def box1214 : List (Fin 31) := [4,7,15,16,22,23,26]
private noncomputable def leaf182 : SignCertificate.Tree 31 := .leaf [(1085,box716),(31,box1204),(1581,box1203),(124,box1205),(124,box1206),(341,box1207),(155,box1208),(434,box1209),(93,box1210),(434,box1211),(62,box1212),(155,box1213),(31,box1214),(155,box849)] [] 1085
private theorem checked182 : leaf182.checkCount tally 6 593775 mask179 pos179 neg181 := by decide +kernel
private theorem ok182 : SignCertificate.Excludes 30 6 pos179 neg181 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf182 thresholdOK eq179 checked182
private noncomputable def box1215 : List (Fin 31) := [2,5,6,12,13,20,28]
private noncomputable def pos183 := box1215 :: pos181
private noncomputable def neg183 := box1215 :: neg108
private noncomputable def mask183 := fullMask 1 box1215 ||| mask181
private theorem eq183 : fullUnion 1 pos183 = mask183 := congrArg (fun a => fullMask 1 box1215 ||| a) eq181
private noncomputable def box1216 : List (Fin 31) := [5,7,10,19,21,24,26]
private noncomputable def box1217 : List (Fin 31) := [1,10,11,17,24,25,29]
private noncomputable def box1218 : List (Fin 31) := [7,9,11,18,19,24,25]
private noncomputable def box1219 : List (Fin 31) := [1,7,16,17,22,25,29]
private noncomputable def box1220 : List (Fin 31) := [4,9,11,17,20,23,26]
private noncomputable def box1221 : List (Fin 31) := [4,9,15,16,18,23,26]
private noncomputable def box1222 : List (Fin 31) := [4,8,11,15,23,24,26]
private noncomputable def box1223 : List (Fin 31) := [4,9,14,16,21,24,25]
private noncomputable def box1224 : List (Fin 31) := [1,10,15,19,22,23,29]
private noncomputable def box1225 : List (Fin 31) := [6,10,11,15,20,22,26]
private noncomputable def leaf184 : SignCertificate.Tree 31 := .leaf [(217,box716),(31,box1216),(217,box1215),(31,box1217),(31,box1218),(93,box1219),(93,box1220),(31,box1221),(31,box1222),(62,box1223),(93,box1224),(31,box1225)] [] 217
private theorem checked184 : leaf184.checkCount tally 6 593775 mask181 pos181 neg183 := by decide +kernel
private theorem ok184 : SignCertificate.Excludes 30 6 pos181 neg183 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf184 thresholdOK eq181 checked184
private noncomputable def box1226 : List (Fin 31) := [1,2,6,12,21,26,29]
private noncomputable def pos185 := box1226 :: pos183
private noncomputable def neg185 := box1226 :: neg108
private noncomputable def mask185 := fullMask 1 box1226 ||| mask183
private theorem eq185 : fullUnion 1 pos185 = mask185 := congrArg (fun a => fullMask 1 box1226 ||| a) eq183
private noncomputable def box1227 : List (Fin 31) := [5,9,12,17,19,24,25]
private noncomputable def box1228 : List (Fin 31) := [4,9,10,14,19,23,28]
private noncomputable def box1229 : List (Fin 31) := [4,10,11,13,19,23,28]
private noncomputable def box1230 : List (Fin 31) := [4,7,11,16,18,23,28]
private noncomputable def box1231 : List (Fin 31) := [5,9,11,18,21,23,25]
private noncomputable def box1232 : List (Fin 31) := [5,10,13,16,19,23,25]
private noncomputable def box1233 : List (Fin 31) := [5,9,15,16,20,22,25]
private noncomputable def box1234 : List (Fin 31) := [4,7,10,15,19,24,28]
private noncomputable def box1235 : List (Fin 31) := [4,7,10,14,20,24,28]
private noncomputable def box1236 : List (Fin 31) := [7,11,13,18,20,22,24]
private noncomputable def leaf186 : SignCertificate.Tree 31 := .leaf [(217,box716),(31,box1227),(217,box1226),(62,box1228),(31,box1229),(62,box1230),(31,box1231),(62,box1232),(93,box1233),(31,box1234),(31,box1235),(93,box1236)] [] 217
private theorem checked186 : leaf186.checkCount tally 6 593775 mask183 pos183 neg185 := by decide +kernel
private theorem ok186 : SignCertificate.Excludes 30 6 pos183 neg185 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf186 thresholdOK eq183 checked186
private noncomputable def box1237 : List (Fin 31) := [4,6,9,11,18,21,24]
private noncomputable def pos187 := box1237 :: pos185
private noncomputable def neg187 := box1237 :: neg108
private noncomputable def mask187 := fullMask 1 box1237 ||| mask185
private theorem eq187 : fullUnion 1 pos187 = mask187 := congrArg (fun a => fullMask 1 box1237 ||| a) eq185
private noncomputable def box1238 : List (Fin 31) := [1,8,13,16,23,25,29]
private noncomputable def box1239 : List (Fin 31) := [2,5,13,19,22,25,28]
private noncomputable def box1240 : List (Fin 31) := [2,5,14,16,23,26,28]
private noncomputable def box1241 : List (Fin 31) := [2,7,12,16,20,25,28]
private noncomputable def box1242 : List (Fin 31) := [1,9,13,15,21,26,29]
private noncomputable def box1243 : List (Fin 31) := [1,13,15,18,20,23,29]
private noncomputable def box1244 : List (Fin 31) := [2,10,11,16,22,23,28]
private noncomputable def leaf188 : SignCertificate.Tree 31 := .leaf [(217,box716),(310,box1237),(31,box1238),(31,box1239),(62,box1055),(31,box1240),(124,box1241),(62,box1242),(62,box1243),(31,box1244)] [] 217
private theorem checked188 : leaf188.checkCount tally 6 593775 mask185 pos185 neg187 := by decide +kernel
private theorem ok188 : SignCertificate.Excludes 30 6 pos185 neg187 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf188 thresholdOK eq185 checked188
private noncomputable def box1245 : List (Fin 31) := [1,4,7,13,20,24,29]
private noncomputable def pos189 := box1245 :: pos187
private noncomputable def neg189 := box1245 :: neg108
private noncomputable def mask189 := fullMask 1 box1245 ||| mask187
private theorem eq189 : fullUnion 1 pos189 = mask189 := congrArg (fun a => fullMask 1 box1245 ||| a) eq187
private noncomputable def box1246 : List (Fin 31) := [2,8,10,16,21,25,28]
private noncomputable def box1247 : List (Fin 31) := [6,9,12,17,18,23,25]
private noncomputable def box1248 : List (Fin 31) := [5,6,12,16,18,23,28]
private noncomputable def box1249 : List (Fin 31) := [6,9,11,15,19,22,26]
private noncomputable def box1250 : List (Fin 31) := [5,10,12,15,18,22,26]
private noncomputable def box1251 : List (Fin 31) := [2,10,11,16,21,23,28]
private noncomputable def box1252 : List (Fin 31) := [2,9,15,19,22,23,26]
private noncomputable def box1253 : List (Fin 31) := [5,9,14,15,19,23,25]
private noncomputable def box1254 : List (Fin 31) := [5,8,12,16,21,23,25]
private noncomputable def leaf190 : SignCertificate.Tree 31 := .leaf [(31,box1246),(217,box716),(217,box1245),(31,box1247),(31,box1248),(62,box1249),(124,box1250),(62,box1251),(31,box1252),(93,box1069),(31,box1253),(31,box1254)] [] 217
private theorem checked190 : leaf190.checkCount tally 6 593775 mask187 pos187 neg189 := by decide +kernel
private theorem ok190 : SignCertificate.Excludes 30 6 pos187 neg189 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf190 thresholdOK eq187 checked190
private noncomputable def box1255 : List (Fin 31) := [2,5,6,11,16,24,28]
private noncomputable def pos191 := box1255 :: pos189
private noncomputable def neg191 := box1255 :: neg108
private noncomputable def mask191 := fullMask 1 box1255 ||| mask189
private theorem eq191 : fullUnion 1 pos191 = mask191 := congrArg (fun a => fullMask 1 box1255 ||| a) eq189
private noncomputable def box1256 : List (Fin 31) := [6,8,12,15,18,22,26]
private noncomputable def box1257 : List (Fin 31) := [1,9,13,19,22,23,29]
private noncomputable def box1258 : List (Fin 31) := [4,9,12,14,20,23,26]
private noncomputable def box1259 : List (Fin 31) := [1,7,12,20,21,25,29]
private noncomputable def box1260 : List (Fin 31) := [4,7,10,18,20,25,26]
private noncomputable def box1261 : List (Fin 31) := [4,10,13,17,19,22,25]
private noncomputable def box1262 : List (Fin 31) := [9,10,13,15,18,21,25]
private noncomputable def box1263 : List (Fin 31) := [5,7,14,18,20,21,26]
private noncomputable def box1264 : List (Fin 31) := [1,10,14,19,20,23,29]
private noncomputable def leaf192 : SignCertificate.Tree 31 := .leaf [(217,box716),(217,box1255),(31,box1256),(93,box1257),(93,box1258),(93,box1259),(31,box1260),(93,box1261),(31,box1262),(31,box1263),(31,box1264)] [] 217
private theorem checked192 : leaf192.checkCount tally 6 593775 mask189 pos189 neg191 := by decide +kernel
private theorem ok192 : SignCertificate.Excludes 30 6 pos189 neg191 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf192 thresholdOK eq189 checked192
private noncomputable def box1265 : List (Fin 31) := [1,5,12,13,16,20,29]
private noncomputable def pos193 := box1265 :: pos191
private noncomputable def neg193 := box1265 :: neg108
private noncomputable def mask193 := fullMask 1 box1265 ||| mask191
private theorem eq193 : fullUnion 1 pos193 = mask193 := congrArg (fun a => fullMask 1 box1265 ||| a) eq191
private noncomputable def box1266 : List (Fin 31) := [2,7,11,19,21,23,28]
private noncomputable def box1267 : List (Fin 31) := [4,8,11,17,21,24,25]
private noncomputable def box1268 : List (Fin 31) := [4,6,11,18,22,24,26]
private noncomputable def box1269 : List (Fin 31) := [5,9,10,18,21,23,25]
private noncomputable def box1270 : List (Fin 31) := [2,9,10,18,22,23,28]
private noncomputable def box1271 : List (Fin 31) := [5,7,10,15,21,24,26]
private noncomputable def box1272 : List (Fin 31) := [4,6,9,15,23,24,28]
private noncomputable def box1273 : List (Fin 31) := [2,7,15,18,22,25,26]
private noncomputable def box1274 : List (Fin 31) := [4,7,10,19,20,24,26]
private noncomputable def box1275 : List (Fin 31) := [2,8,10,15,22,25,28]
private noncomputable def box1276 : List (Fin 31) := [4,6,10,18,19,23,28]
private noncomputable def box1277 : List (Fin 31) := [6,7,11,15,19,23,26]
private noncomputable def leaf194 : SignCertificate.Tree 31 := .leaf [(217,box716),(217,box1265),(62,box1266),(62,box1267),(62,box1268),(31,box1269),(31,box1270),(31,box1271),(31,box1272),(62,box1273),(31,box1274),(62,box1275),(31,box1276),(31,box1277)] [] 217
private theorem checked194 : leaf194.checkCount tally 6 593775 mask191 pos191 neg193 := by decide +kernel
private theorem ok194 : SignCertificate.Excludes 30 6 pos191 neg193 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf194 thresholdOK eq191 checked194
private noncomputable def box1278 : List (Fin 31) := [1,6,7,15,20,22,28]
private noncomputable def pos195 := box1278 :: pos193
private noncomputable def neg195 := box1278 :: neg108
private noncomputable def mask195 : Nat := unionDigits% 31 1 1 mask179 [1,9,11,13,18,20,24] [2,5,6,12,13,20,28] [1,2,6,12,21,26,29] [4,6,9,11,18,21,24] [1,4,7,13,20,24,29] [2,5,6,11,16,24,28] [1,5,12,13,16,20,29] [1,6,7,15,20,22,28]
private theorem cached195 : fullMask 1 box1278 ||| mask193 = mask195 := by decide +kernel
private theorem eq195 : fullUnion 1 pos195 = mask195 := (congrArg (fun a => fullMask 1 box1278 ||| a) eq193).trans cached195
private noncomputable def box1279 : List (Fin 31) := [4,10,11,17,19,24,25]
private noncomputable def box1280 : List (Fin 31) := [4,8,11,18,21,23,25]
private noncomputable def box1281 : List (Fin 31) := [5,9,12,15,18,21,26]
private noncomputable def box1282 : List (Fin 31) := [2,10,13,18,19,25,26]
private noncomputable def box1283 : List (Fin 31) := [2,9,13,19,21,23,26]
private noncomputable def box1284 : List (Fin 31) := [2,10,12,17,21,24,26]
private noncomputable def box1285 : List (Fin 31) := [2,5,12,16,21,25,29]
private noncomputable def box1286 : List (Fin 31) := [4,9,11,12,19,22,29]
private noncomputable def box1287 : List (Fin 31) := [4,9,11,13,16,23,29]
private noncomputable def box1288 : List (Fin 31) := [5,8,10,15,19,24,26]
private noncomputable def box1289 : List (Fin 31) := [2,5,9,18,24,25,29]
private noncomputable def box1290 : List (Fin 31) := [4,5,12,16,18,24,29]
private noncomputable def box1291 : List (Fin 31) := [4,11,12,16,18,24,25]
private noncomputable def box1292 : List (Fin 31) := [2,5,11,20,21,24,29]
private noncomputable def box1293 : List (Fin 31) := [5,10,12,16,19,21,25]
private noncomputable def box1294 : List (Fin 31) := [5,10,11,16,19,22,25]
private noncomputable def box1295 : List (Fin 31) := [4,10,11,13,22,24,26]
private noncomputable def leaf196 : SignCertificate.Tree 31 := .leaf [(3255,box716),(62,box1279),(62,box1280),(372,box1281),(3255,box1278),(868,box1282),(682,box1283),(372,box1284),(279,box1285),(620,box1286),(775,box1287),(31,box1288),(713,box1289),(527,box1290),(279,box1291),(341,box1292),(806,box1293),(186,box1294),(930,box1295)] [] 3255
private theorem checked196 : leaf196.checkCount tally 6 593775 mask193 pos193 neg195 := by decide +kernel
private theorem ok196 : SignCertificate.Excludes 30 6 pos193 neg195 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf196 thresholdOK eq193 checked196
private noncomputable def box1296 : List (Fin 31) := [0,1,5,10,19,29,30]
private noncomputable def pos197 := box1296 :: pos195
private noncomputable def neg197 := box1296 :: neg108
private noncomputable def mask197 := fullMask 1 box1296 ||| mask195
private theorem eq197 : fullUnion 1 pos197 = mask197 := congrArg (fun a => fullMask 1 box1296 ||| a) eq195
private noncomputable def box1297 : List (Fin 31) := [2,7,12,15,20,25,28]
private noncomputable def box1298 : List (Fin 31) := [2,9,13,14,21,23,28]
private noncomputable def box1299 : List (Fin 31) := [3,9,12,14,21,22,27]
private noncomputable def box1300 : List (Fin 31) := [3,8,13,15,20,23,26]
private noncomputable def box1301 : List (Fin 31) := [4,8,13,16,18,22,26]
private noncomputable def box1302 : List (Fin 31) := [3,9,11,14,21,25,26]
private noncomputable def box1303 : List (Fin 31) := [6,7,11,17,20,23,25]
private noncomputable def box1304 : List (Fin 31) := [3,9,12,17,20,24,25]
private noncomputable def box1305 : List (Fin 31) := [6,8,11,14,17,24,26]
private noncomputable def box1306 : List (Fin 31) := [4,8,11,17,21,23,25]
private noncomputable def box1307 : List (Fin 31) := [3,7,9,15,21,24,28]
private noncomputable def box1308 : List (Fin 31) := [4,6,9,16,21,24,28]
private noncomputable def box1309 : List (Fin 31) := [2,8,12,16,21,24,27]
private noncomputable def box1310 : List (Fin 31) := [3,6,11,16,22,24,27]
private noncomputable def box1311 : List (Fin 31) := [2,9,14,17,21,23,26]
private noncomputable def box1312 : List (Fin 31) := [2,7,14,16,21,24,27]
private noncomputable def box1313 : List (Fin 31) := [6,8,12,15,18,23,25]
private noncomputable def box1314 : List (Fin 31) := [4,7,11,15,18,23,27]
private noncomputable def box1315 : List (Fin 31) := [3,9,12,14,17,23,28]
private noncomputable def box1316 : List (Fin 31) := [2,6,13,17,20,25,28]
private noncomputable def box1317 : List (Fin 31) := [3,6,13,17,20,22,28]
private noncomputable def box1318 : List (Fin 31) := [6,9,11,14,17,21,27]
private noncomputable def leaf198 : SignCertificate.Tree 31 := .leaf [(961,box1297),(2604,box1296),(434,box1298),(403,box1299),(186,box1300),(1240,box1301),(279,box1302),(124,box1303),(589,box1304),(558,box1305),(62,box1306),(93,box1307),(279,box1308),(217,box1309),(465,box1310),(341,box1311),(403,box1312),(341,box1313),(1023,box1314),(93,box1315),(248,box1316),(496,box1317),(93,box1318)] [] 2604
private theorem checked198 : leaf198.checkCount tally 6 593775 mask195 pos195 neg197 := by decide +kernel
private theorem ok198 : SignCertificate.Excludes 30 6 pos195 neg197 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf198 thresholdOK eq195 checked198
private noncomputable def box1319 : List (Fin 31) := [2,6,10,13,15,19,28]
private noncomputable def pos199 := box1319 :: pos197
private noncomputable def neg199 := box1319 :: neg108
private noncomputable def mask199 := fullMask 1 box1319 ||| mask197
private theorem eq199 : fullUnion 1 pos199 = mask199 := congrArg (fun a => fullMask 1 box1319 ||| a) eq197
private noncomputable def box1320 : List (Fin 31) := [5,7,9,16,22,24,26]
private noncomputable def box1321 : List (Fin 31) := [4,8,12,17,20,22,25]
private noncomputable def box1322 : List (Fin 31) := [4,7,12,19,20,23,25]
private noncomputable def box1323 : List (Fin 31) := [1,5,11,20,24,26,29]
private noncomputable def box1324 : List (Fin 31) := [1,7,12,19,23,24,29]
private noncomputable def box1325 : List (Fin 31) := [4,7,11,15,21,23,26]
private noncomputable def box1326 : List (Fin 31) := [1,7,15,17,22,24,29]
private noncomputable def box1327 : List (Fin 31) := [1,5,15,17,23,26,29]
private noncomputable def box1328 : List (Fin 31) := [5,8,11,16,21,22,25]
private noncomputable def box1329 : List (Fin 31) := [5,9,11,16,18,23,25]
private noncomputable def leaf200 : SignCertificate.Tree 31 := .leaf [(217,box716),(217,box1319),(31,box1320),(124,box1321),(31,box1322),(93,box1323),(62,box1324),(62,box1325),(31,box1326),(31,box1327),(31,box1328),(31,box1329)] [] 217
private theorem checked200 : leaf200.checkCount tally 6 593775 mask197 pos197 neg199 := by decide +kernel
private theorem ok200 : SignCertificate.Excludes 30 6 pos197 neg199 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf200 thresholdOK eq197 checked200
private noncomputable def box1330 : List (Fin 31) := [2,5,7,10,18,23,29]
private noncomputable def pos201 := box1330 :: pos199
private noncomputable def neg201 := box1330 :: neg108
private noncomputable def mask201 := fullMask 1 box1330 ||| mask199
private theorem eq201 : fullUnion 1 pos201 = mask201 := congrArg (fun a => fullMask 1 box1330 ||| a) eq199
private noncomputable def box1331 : List (Fin 31) := [6,11,13,15,19,21,24]
private noncomputable def box1332 : List (Fin 31) := [1,10,13,16,20,26,28]
private noncomputable def box1333 : List (Fin 31) := [1,11,15,20,22,25,26]
private noncomputable def box1334 : List (Fin 31) := [1,12,15,19,22,25,26]
private noncomputable def box1335 : List (Fin 31) := [4,6,12,13,20,24,28]
private noncomputable def box1336 : List (Fin 31) := [4,6,13,17,19,24,26]
private noncomputable def box1337 : List (Fin 31) := [4,10,12,18,19,21,25]
private noncomputable def box1338 : List (Fin 31) := [4,8,12,16,20,22,25]
private noncomputable def box1339 : List (Fin 31) := [1,11,14,17,20,24,28]
private noncomputable def box1340 : List (Fin 31) := [5,6,12,15,20,24,26]
private noncomputable def box1341 : List (Fin 31) := [6,8,11,15,19,22,25]
private noncomputable def box1342 : List (Fin 31) := [6,9,11,13,19,22,26]
private noncomputable def box1343 : List (Fin 31) := [4,6,11,14,19,24,28]
private noncomputable def box1344 : List (Fin 31) := [5,6,12,16,19,24,26]
private noncomputable def box1345 : List (Fin 31) := [1,9,13,16,21,26,28]
private noncomputable def leaf202 : SignCertificate.Tree 31 := .leaf [(1085,box716),(1085,box1330),(217,box1331),(31,box1332),(341,box1333),(62,box1334),(310,box1335),(93,box1336),(31,box1337),(558,box1338),(248,box1339),(31,box1340),(93,box1341),(31,box1342),(93,box1343),(93,box1344),(403,box1345)] [] 1085
private theorem checked202 : leaf202.checkCount tally 6 593775 mask199 pos199 neg201 := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 30 6 pos199 neg201 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf202 thresholdOK eq199 checked202
private noncomputable def box1346 : List (Fin 31) := [1,5,9,15,21,24,28]
private noncomputable def pos203 := box1346 :: pos201
private noncomputable def neg203 := box1346 :: neg108
private noncomputable def mask203 := fullMask 1 box1346 ||| mask201
private theorem eq203 : fullUnion 1 pos203 = mask203 := congrArg (fun a => fullMask 1 box1346 ||| a) eq201
private noncomputable def box1347 : List (Fin 31) := [4,7,12,18,20,21,26]
private noncomputable def box1348 : List (Fin 31) := [4,9,12,15,19,22,25]
private noncomputable def box1349 : List (Fin 31) := [2,9,11,13,19,25,29]
private noncomputable def box1350 : List (Fin 31) := [2,5,13,18,21,23,29]
private noncomputable def box1351 : List (Fin 31) := [6,7,13,16,18,22,25]
private noncomputable def box1352 : List (Fin 31) := [2,7,10,17,20,23,29]
private noncomputable def box1353 : List (Fin 31) := [4,6,10,12,20,25,29]
private noncomputable def box1354 : List (Fin 31) := [2,6,10,16,20,25,29]
private noncomputable def box1355 : List (Fin 31) := [4,10,11,13,20,23,26]
private noncomputable def box1356 : List (Fin 31) := [2,11,12,17,20,23,26]
private noncomputable def box1357 : List (Fin 31) := [2,7,12,19,21,25,26]
private noncomputable def box1358 : List (Fin 31) := [4,7,13,17,19,23,25]
private noncomputable def box1359 : List (Fin 31) := [4,6,11,18,19,25,26]
private noncomputable def box1360 : List (Fin 31) := [6,10,11,13,18,22,26]
private noncomputable def box1361 : List (Fin 31) := [2,7,12,16,19,23,29]
private noncomputable def leaf204 : SignCertificate.Tree 31 := .leaf [(1085,box716),(279,box1347),(186,box1348),(93,box1349),(124,box1350),(1085,box1346),(186,box1351),(62,box1352),(93,box1353),(279,box1354),(310,box1355),(62,box1356),(31,box1357),(93,box1358),(124,box1359),(279,box1360),(434,box1361)] [] 1085
private theorem checked204 : leaf204.checkCount tally 6 593775 mask201 pos201 neg203 := by decide +kernel
private theorem ok204 : SignCertificate.Excludes 30 6 pos201 neg203 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf204 thresholdOK eq201 checked204
private noncomputable def box1362 : List (Fin 31) := [4,5,6,10,21,23,28]
private noncomputable def pos205 := box1362 :: pos203
private noncomputable def neg205 := box1362 :: neg108
private noncomputable def mask205 := fullMask 1 box1362 ||| mask203
private theorem eq205 : fullUnion 1 pos205 = mask205 := congrArg (fun a => fullMask 1 box1362 ||| a) eq203
private noncomputable def box1363 : List (Fin 31) := [2,7,14,16,21,25,26]
private noncomputable def box1364 : List (Fin 31) := [1,9,11,16,20,25,29]
private noncomputable def box1365 : List (Fin 31) := [2,7,12,18,22,24,26]
private noncomputable def box1366 : List (Fin 31) := [2,10,13,18,19,22,26]
private noncomputable def box1367 : List (Fin 31) := [2,10,13,16,19,23,26]
private noncomputable def box1368 : List (Fin 31) := [4,7,12,15,19,24,25]
private noncomputable def box1369 : List (Fin 31) := [6,9,13,15,18,21,24]
private noncomputable def box1370 : List (Fin 31) := [5,9,13,15,18,22,24]
private noncomputable def box1371 : List (Fin 31) := [1,11,14,16,18,24,29]
private noncomputable def box1372 : List (Fin 31) := [1,7,13,16,21,25,29]
private noncomputable def box1373 : List (Fin 31) := [2,7,12,15,20,24,28]
private noncomputable def box1374 : List (Fin 31) := [5,7,12,15,17,22,26]
private noncomputable def box1375 : List (Fin 31) := [1,6,12,19,20,26,29]
private noncomputable def box1376 : List (Fin 31) := [1,7,12,16,20,26,29]
private noncomputable def box1377 : List (Fin 31) := [1,8,12,15,20,26,29]
private noncomputable def box1378 : List (Fin 31) := [1,9,12,18,20,23,29]
private noncomputable def box1379 : List (Fin 31) := [6,9,11,15,19,22,24]
private noncomputable def leaf206 : SignCertificate.Tree 31 := .leaf [(1953,box716),(31,box1363),(1054,box1364),(1488,box1362),(310,box1365),(837,box1366),(310,box1367),(465,box1368),(31,box1369),(372,box1370),(62,box1371),(403,box1372),(465,box1373),(186,box1374),(93,box1375),(93,box1376),(93,box1377),(155,box1378),(248,box1379)] [] 1953
private theorem checked206 : leaf206.checkCount tally 6 593775 mask203 pos203 neg205 := by decide +kernel
private theorem ok206 : SignCertificate.Excludes 30 6 pos203 neg205 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf206 thresholdOK eq203 checked206
private noncomputable def box1380 : List (Fin 31) := [2,7,10,15,18,22,26]
private noncomputable def pos207 := box1380 :: pos205
private noncomputable def neg207 := box1380 :: neg108
private noncomputable def mask207 := fullMask 1 box1380 ||| mask205
private theorem eq207 : fullUnion 1 pos207 = mask207 := congrArg (fun a => fullMask 1 box1380 ||| a) eq205
private noncomputable def box1381 : List (Fin 31) := [4,5,12,16,18,24,28]
private noncomputable def box1382 : List (Fin 31) := [4,6,13,16,20,24,25]
private noncomputable def box1383 : List (Fin 31) := [1,6,12,21,23,25,28]
private noncomputable def box1384 : List (Fin 31) := [1,8,13,16,20,24,29]
private noncomputable def box1385 : List (Fin 31) := [1,9,13,16,19,24,29]
private noncomputable def box1386 : List (Fin 31) := [1,5,11,20,23,25,29]
private noncomputable def box1387 : List (Fin 31) := [4,8,9,13,20,23,28]
private noncomputable def box1388 : List (Fin 31) := [4,6,10,13,19,25,28]
private noncomputable def box1389 : List (Fin 31) := [4,6,12,15,20,21,28]
private noncomputable def box1390 : List (Fin 31) := [5,6,10,13,21,23,28]
private noncomputable def box1391 : List (Fin 31) := [5,6,9,16,20,21,29]
private noncomputable def box1392 : List (Fin 31) := [5,8,12,13,16,21,28]
private noncomputable def box1393 : List (Fin 31) := [5,8,9,12,18,24,28]
private noncomputable def box1394 : List (Fin 31) := [4,6,12,13,19,22,29]
private noncomputable def box1395 : List (Fin 31) := [4,8,12,16,19,23,24]
private noncomputable def box1396 : List (Fin 31) := [1,9,12,15,21,24,29]
private noncomputable def box1397 : List (Fin 31) := [4,9,12,18,19,21,24]
private noncomputable def leaf208 : SignCertificate.Tree 31 := .leaf [(4774,box716),(4774,box1380),(496,box1381),(589,box1382),(558,box1383),(992,box1384),(31,box1385),(2232,box1386),(93,box1387),(1395,box1388),(527,box1389),(1147,box1390),(341,box1391),(310,box1392),(248,box1393),(217,box1394),(527,box1395),(961,box1396),(930,box1397)] [] 4774
private theorem checked208 : leaf208.checkCount tally 6 593775 mask205 pos205 neg207 := by decide +kernel
private theorem ok208 : SignCertificate.Excludes 30 6 pos205 neg207 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf208 thresholdOK eq205 checked208
private noncomputable def box1398 : List (Fin 31) := [5,7,10,16,18,21,25]
private noncomputable def pos209 := box1398 :: pos207
private noncomputable def neg209 := box1398 :: neg108
private noncomputable def mask209 := fullMask 1 box1398 ||| mask207
private theorem eq209 : fullUnion 1 pos209 = mask209 := congrArg (fun a => fullMask 1 box1398 ||| a) eq207
private noncomputable def box1399 : List (Fin 31) := [4,9,12,13,19,22,25]
private noncomputable def box1400 : List (Fin 31) := [2,6,10,13,19,26,29]
private noncomputable def box1401 : List (Fin 31) := [2,10,13,16,19,22,26]
private noncomputable def box1402 : List (Fin 31) := [2,5,10,19,21,23,29]
private noncomputable def box1403 : List (Fin 31) := [4,6,10,16,21,23,26]
private noncomputable def box1404 : List (Fin 31) := [1,10,12,15,19,23,29]
private noncomputable def box1405 : List (Fin 31) := [1,9,12,15,22,24,28]
private noncomputable def box1406 : List (Fin 31) := [6,9,11,15,18,20,24]
private noncomputable def box1407 : List (Fin 31) := [5,9,11,13,20,23,24]
private noncomputable def box1408 : List (Fin 31) := [2,4,11,19,23,24,28]
private noncomputable def box1409 : List (Fin 31) := [2,7,11,15,20,24,28]
private noncomputable def box1410 : List (Fin 31) := [2,6,13,15,20,24,28]
private noncomputable def box1411 : List (Fin 31) := [1,4,9,21,22,26,29]
private noncomputable def box1412 : List (Fin 31) := [1,8,12,16,19,23,29]
private noncomputable def box1413 : List (Fin 31) := [5,6,9,13,20,23,28]
private noncomputable def box1414 : List (Fin 31) := [1,5,12,18,22,26,28]
private noncomputable def box1415 : List (Fin 31) := [1,6,11,15,21,26,29]
private noncomputable def box1416 : List (Fin 31) := [4,6,13,15,18,23,26]
private noncomputable def box1417 : List (Fin 31) := [1,4,11,19,22,25,29]
private noncomputable def box1418 : List (Fin 31) := [1,4,12,16,22,26,29]
private noncomputable def box1419 : List (Fin 31) := [2,6,12,18,21,23,27]
private noncomputable def box1420 : List (Fin 31) := [1,9,12,19,22,24,26]
private noncomputable def box1421 : List (Fin 31) := [2,9,12,17,19,23,26]
private noncomputable def leaf210 : SignCertificate.Tree 31 := .leaf [(15841,box716),(3007,box1399),(2573,box1400),(465,box1401),(744,box1402),(1550,box1403),(1550,box1404),(1085,box1405),(8959,box1398),(1271,box1406),(2697,box1407),(124,box1408),(6882,box1409),(1953,box1410),(1240,box1411),(930,box1412),(3038,box1413),(403,box1414),(992,box1415),(2108,box1416),(3875,box1417),(3937,box1418),(2356,box1419),(1829,box1420),(744,box1421)] [] 15841
private theorem checked210 : leaf210.checkCount tally 6 593775 mask207 pos207 neg209 := by decide +kernel
private theorem ok210 : SignCertificate.Excludes 30 6 pos207 neg209 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf210 thresholdOK eq207 checked210
private noncomputable def box1422 : List (Fin 31) := [1,5,13,18,20,21,28]
private noncomputable def box1423 : List (Fin 31) := [1,5,13,16,21,23,27]
private noncomputable def box1424 : List (Fin 31) := [1,5,13,15,22,24,27]
private noncomputable def box1425 : List (Fin 31) := [1,5,12,18,19,22,28]
private noncomputable def box1426 : List (Fin 31) := [1,5,12,16,19,24,28]
private noncomputable def box1427 : List (Fin 31) := [2,5,10,13,18,26,27]
private noncomputable def box1428 : List (Fin 31) := [0,6,8,15,18,28,29]
private noncomputable def box1429 : List (Fin 31) := [0,6,8,17,24,26,28]
private noncomputable def box1430 : List (Fin 31) := [0,6,9,14,19,25,30]
private noncomputable def box1431 : List (Fin 31) := [3,9,11,15,18,21,23]
private noncomputable def box1432 : List (Fin 31) := [4,10,11,15,17,20,22]
private noncomputable def box1433 : List (Fin 31) := [4,9,10,15,19,22,23]
private noncomputable def box1434 : List (Fin 31) := [7,8,10,11,20,22,24]
private noncomputable def box1435 : List (Fin 31) := [2,3,4,14,17,29,30]
private noncomputable def box1436 : List (Fin 31) := [3,4,7,8,17,25,30]
private noncomputable def leaf211 : SignCertificate.Tree 31 := .leaf [(1240,box1422),(3937,box1423),(1147,box1424),(806,box1425),(11129,box1426),(6851,box1427),(1519,box1428),(3348,box1429),(7068,box1430),(1519,box1431),(589,box1432),(6479,box1433),(2356,box1434),(4309,box1435),(558,box1436)] [] 11935
private theorem checked211 : leaf211.checkCount tally 6 593775 mask209 pos209 neg108 := by decide +kernel
private theorem ok211 : SignCertificate.Excludes 30 6 pos209 neg108 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf211 thresholdOK eq209 checked211
private theorem ok209 : SignCertificate.Excludes 30 6 pos207 neg108 := SignCertificate.splitExcludes box1398 (by decide) ok211 ok210
private theorem ok207 : SignCertificate.Excludes 30 6 pos205 neg108 := SignCertificate.splitExcludes box1380 (by decide) ok209 ok208
private theorem ok205 : SignCertificate.Excludes 30 6 pos203 neg108 := SignCertificate.splitExcludes box1362 (by decide) ok207 ok206
private theorem ok203 : SignCertificate.Excludes 30 6 pos201 neg108 := SignCertificate.splitExcludes box1346 (by decide) ok205 ok204
private theorem ok201 : SignCertificate.Excludes 30 6 pos199 neg108 := SignCertificate.splitExcludes box1330 (by decide) ok203 ok202
private theorem ok199 : SignCertificate.Excludes 30 6 pos197 neg108 := SignCertificate.splitExcludes box1319 (by decide) ok201 ok200
private theorem ok197 : SignCertificate.Excludes 30 6 pos195 neg108 := SignCertificate.splitExcludes box1296 (by decide) ok199 ok198
private theorem ok195 : SignCertificate.Excludes 30 6 pos193 neg108 := SignCertificate.splitExcludes box1278 (by decide) ok197 ok196
private theorem ok193 : SignCertificate.Excludes 30 6 pos191 neg108 := SignCertificate.splitExcludes box1265 (by decide) ok195 ok194
private theorem ok191 : SignCertificate.Excludes 30 6 pos189 neg108 := SignCertificate.splitExcludes box1255 (by decide) ok193 ok192
private theorem ok189 : SignCertificate.Excludes 30 6 pos187 neg108 := SignCertificate.splitExcludes box1245 (by decide) ok191 ok190
private theorem ok187 : SignCertificate.Excludes 30 6 pos185 neg108 := SignCertificate.splitExcludes box1237 (by decide) ok189 ok188
private theorem ok185 : SignCertificate.Excludes 30 6 pos183 neg108 := SignCertificate.splitExcludes box1226 (by decide) ok187 ok186
private theorem ok183 : SignCertificate.Excludes 30 6 pos181 neg108 := SignCertificate.splitExcludes box1215 (by decide) ok185 ok184
private theorem ok181 : SignCertificate.Excludes 30 6 pos179 neg108 := SignCertificate.splitExcludes box1203 (by decide) ok183 ok182
private theorem ok179 : SignCertificate.Excludes 30 6 pos177 neg108 := SignCertificate.splitExcludes box1191 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 30 6 pos175 neg108 := SignCertificate.splitExcludes box1178 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 30 6 pos113 neg108 := SignCertificate.splitExcludes box1176 (by decide) ok177 ok176
private theorem ok113 : SignCertificate.Excludes 30 6 pos111 neg108 := SignCertificate.splitExcludes box731 (by decide) ok175 ok114
private theorem ok111 : SignCertificate.Excludes 30 6 pos109 neg108 := SignCertificate.splitExcludes box726 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 30 6 pos94 neg108 := SignCertificate.splitExcludes box717 (by decide) ok111 ok110
private noncomputable def box1437 : List (Fin 31) := [1,4,7,10,15,19,26]
private noncomputable def pos212 := box1437 :: pos108
private noncomputable def neg212 := box1437 :: seedNeg
private noncomputable def mask212 := fullMask 1 box1437 ||| mask108
private theorem eq212 : fullUnion 1 pos212 = mask212 := congrArg (fun a => fullMask 1 box1437 ||| a) eq108
private noncomputable def box1438 : List (Fin 31) := [0,13,18,23,25,29,30]
private noncomputable def box1439 : List (Fin 31) := [0,16,19,21,25,29,30]
private noncomputable def box1440 : List (Fin 31) := [0,14,17,24,25,29,30]
private noncomputable def box1441 : List (Fin 31) := [9,11,14,20,22,23,24]
private noncomputable def leaf213 : SignCertificate.Tree 31 := .leaf [(651,box1437),(31,box1438),(62,box1439),(124,box1440),(93,box1441)] [] 217
private theorem checked213 : leaf213.checkCount tally 6 593775 mask108 pos108 neg212 := by decide +kernel
private theorem ok213 : SignCertificate.Excludes 30 6 pos108 neg212 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf213 thresholdOK eq108 checked213
private theorem ok212 : SignCertificate.Excludes 30 6 pos108 seedNeg := SignCertificate.splitExcludes box1437 (by decide) region13 ok213
private theorem ok108 : SignCertificate.Excludes 30 6 pos94 seedNeg := SignCertificate.splitExcludes box716 (by decide) ok212 ok109
private theorem ok94 : SignCertificate.Excludes 30 6 pos0 seedNeg := SignCertificate.splitExcludes box655 (by decide) ok108 ok95
private theorem ok0 : SignCertificate.Excludes 30 6 seedPos seedNeg := SignCertificate.splitExcludes box6 (by decide) ok94 ok1

theorem region14 : SignCertificate.Excludes 30 6 [[0,6,11,16,19,24,28],[0,5,12,14,17,25,28],[0,3,6,10,15,23,29],[0,4,7,15,18,23,26],[1,4,7,11,14,18,21],[0,6,8,12,16,20,27]] [] := ok0

end MMSConjecture.N31K7
