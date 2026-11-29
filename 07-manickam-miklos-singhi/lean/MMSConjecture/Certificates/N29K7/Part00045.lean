import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,4,7,12,15,22,26]
private noncomputable def box1 : List (Fin 29) := [1,4,12,15,17,19,23]
private noncomputable def box2 : List (Fin 29) := [0,4,8,10,19,23,28]
private noncomputable def box3 : List (Fin 29) := [1,6,9,12,15,17,25]
private noncomputable def box4 : List (Fin 29) := [1,4,6,12,16,21,26]
private noncomputable def box5 : List (Fin 29) := [2,4,11,13,15,18,19]
private noncomputable def box6 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def box7 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box8 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box9 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box10 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box11 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box12 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box13 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13]
private noncomputable def box14 : List (Fin 29) := [0,5,8,10,20,24,28]
private noncomputable def seedNeg : List (List (Fin 29)) := [box14]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,5,13,17,21,23,26] [2,4,11,13,15,18,19] [1,4,6,12,16,21,26] [1,6,9,12,15,17,25] [0,4,8,10,19,23,28] [1,4,12,15,17,19,23] [1,4,7,12,15,22,26]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box15 : List (Fin 29) := [0,9,12,14,17,21,27]
private noncomputable def pos0 := box15 :: seedPos
private noncomputable def neg0 := box15 :: seedNeg
private noncomputable def mask0 := fullMask 1 box15 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [3,4,7,11,15,21,23]
private noncomputable def pos1 := box16 :: seedPos
private noncomputable def neg1 := box16 :: neg0
private noncomputable def mask1 := fullMask 1 box16 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 29) := [2,6,10,14,19,24,27]
private noncomputable def box18 : List (Fin 29) := [2,6,15,18,19,20,28]
private noncomputable def box19 : List (Fin 29) := [1,12,16,18,19,25,26]
private noncomputable def box20 : List (Fin 29) := [2,6,13,16,19,24,26]
private noncomputable def box21 : List (Fin 29) := [2,6,14,17,18,25,26]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(377,box14),(464,box16),(435,box15),(29,box17),(29,box18),(87,box19),(261,box20),(87,box21)] [(58,box8),(29,box6)] 406
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box22 : List (Fin 29) := [1,2,7,11,18,23,27]
private noncomputable def pos3 := box22 :: pos1
private noncomputable def neg3 := box22 :: neg0
private noncomputable def mask3 := fullMask 1 box22 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box22 ||| a) eq1
private noncomputable def box23 : List (Fin 29) := [4,6,15,17,18,21,25]
private noncomputable def box24 : List (Fin 29) := [3,8,13,15,16,22,26]
private noncomputable def box25 : List (Fin 29) := [3,10,13,16,17,21,25]
private noncomputable def box26 : List (Fin 29) := [3,9,12,15,17,22,25]
private noncomputable def box27 : List (Fin 29) := [4,10,13,15,19,20,24]
private noncomputable def box28 : List (Fin 29) := [4,9,13,15,16,21,25]
private noncomputable def box29 : List (Fin 29) := [3,6,12,14,19,22,26]
private noncomputable def box30 : List (Fin 29) := [3,6,15,16,18,21,26]
private noncomputable def box31 : List (Fin 29) := [4,6,11,15,17,22,26]
private noncomputable def box32 : List (Fin 29) := [3,9,13,17,19,21,24]
private noncomputable def box33 : List (Fin 29) := [4,8,13,16,17,20,25]
private noncomputable def box34 : List (Fin 29) := [5,9,13,16,17,19,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(1044,box14),(29,box23),(1218,box22),(29,box24),(145,box25),(58,box26),(174,box15),(29,box27),(667,box28),(783,box29),(58,box30),(348,box31),(145,box32),(145,box33),(174,box34)] [] 1218
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box35 : List (Fin 29) := [0,4,9,18,22,24,27]
private noncomputable def pos5 := box35 :: pos3
private noncomputable def neg5 := box35 :: neg0
private noncomputable def mask5 := fullMask 1 box35 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box35 ||| a) eq3
private noncomputable def box36 : List (Fin 29) := [1,4,7,16,18,21,25]
private noncomputable def pos6 := box36 :: pos3
private noncomputable def neg6 := box36 :: neg5
private noncomputable def mask6 := fullMask 1 box36 ||| mask3
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box36 ||| a) eq3
private noncomputable def box37 : List (Fin 29) := [3,9,11,15,19,23,24]
private noncomputable def box38 : List (Fin 29) := [3,6,12,13,15,23,28]
private noncomputable def box39 : List (Fin 29) := [2,6,11,13,19,24,27]
private noncomputable def box40 : List (Fin 29) := [3,9,11,13,15,23,27]
private noncomputable def box41 : List (Fin 29) := [6,9,10,13,15,22,26]
private noncomputable def box42 : List (Fin 29) := [2,8,11,14,19,23,26]
private noncomputable def box43 : List (Fin 29) := [2,10,11,13,20,23,26]
private noncomputable def box44 : List (Fin 29) := [3,9,11,14,19,20,26]
private noncomputable def box45 : List (Fin 29) := [3,6,12,15,17,23,26]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(319,box36),(29,box37),(145,box14),(58,box38),(145,box15),(29,box39),(29,box40),(29,box41),(29,box42),(29,box43),(29,box44),(58,box45)] [(58,box9),(29,box6)] 203
private theorem checked7 : leaf7.checkCount tally 6 376740 mask3 pos3 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos3 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq3 checked7
private noncomputable def box46 : List (Fin 29) := [3,6,7,13,15,16,23]
private noncomputable def pos8 := box46 :: pos6
private noncomputable def neg8 := box46 :: neg5
private noncomputable def mask8 := fullMask 1 box46 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box46 ||| a) eq6
private noncomputable def box47 : List (Fin 29) := [2,5,12,18,20,25,26]
private noncomputable def box48 : List (Fin 29) := [2,10,11,14,19,22,26]
private noncomputable def box49 : List (Fin 29) := [2,9,13,16,18,21,26]
private noncomputable def box50 : List (Fin 29) := [2,8,12,17,19,21,26]
private noncomputable def box51 : List (Fin 29) := [1,4,13,18,21,25,28]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(290,box35),(145,box15),(464,box46),(319,box14),(87,box47),(116,box48),(29,box49),(174,box50),(58,box51)] [] 406
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box52 : List (Fin 29) := [2,4,11,14,16,19,23]
private noncomputable def pos10 := box52 :: pos8
private noncomputable def neg10 := box52 :: neg5
private noncomputable def mask10 := fullMask 1 box52 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box52 ||| a) eq8
private noncomputable def box53 : List (Fin 29) := [3,7,9,13,18,22,27]
private noncomputable def box54 : List (Fin 29) := [6,7,9,13,18,21,26]
private noncomputable def box55 : List (Fin 29) := [1,7,13,18,22,25,26]
private noncomputable def box56 : List (Fin 29) := [1,7,13,15,21,24,27]
private noncomputable def box57 : List (Fin 29) := [3,7,10,13,17,25,26]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(58,box35),(319,box52),(203,box14),(58,box53),(58,box15),(29,box54),(58,box55),(29,box56),(29,box57)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box58 : List (Fin 29) := [1,3,9,12,16,19,27]
private noncomputable def pos12 := box58 :: pos10
private noncomputable def neg12 := box58 :: neg5
private noncomputable def mask12 := fullMask 1 box58 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box58 ||| a) eq10
private noncomputable def box59 : List (Fin 29) := [2,7,11,17,19,22,26]
private noncomputable def box60 : List (Fin 29) := [4,11,13,15,18,22,23]
private noncomputable def box61 : List (Fin 29) := [2,8,14,15,21,22,25]
private noncomputable def box62 : List (Fin 29) := [4,7,10,14,16,22,26]
private noncomputable def box63 : List (Fin 29) := [2,6,13,15,20,23,26]
private noncomputable def box64 : List (Fin 29) := [4,6,11,15,18,23,25]
private noncomputable def box65 : List (Fin 29) := [4,6,12,14,19,22,25]
private noncomputable def box66 : List (Fin 29) := [4,6,13,15,17,23,25]
private noncomputable def box67 : List (Fin 29) := [2,6,15,17,22,23,25]
private noncomputable def box68 : List (Fin 29) := [2,7,14,16,18,22,26]
private noncomputable def box69 : List (Fin 29) := [2,9,13,14,18,22,26]
private noncomputable def box70 : List (Fin 29) := [5,7,10,14,18,21,25]
private noncomputable def box71 : List (Fin 29) := [4,7,11,14,20,23,24]
private noncomputable def box72 : List (Fin 29) := [6,7,11,13,18,21,25]
private noncomputable def box73 : List (Fin 29) := [4,7,12,14,18,21,25]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(87,box59),(29,box60),(406,box58),(29,box61),(377,box14),(58,box62),(116,box63),(116,box64),(29,box65),(87,box66),(29,box67),(29,box15),(116,box68),(29,box69),(29,box70),(29,box71),(29,box72),(58,box73)] [] 406
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box74 : List (Fin 29) := [2,4,7,13,15,19,26]
private noncomputable def pos14 := box74 :: pos12
private noncomputable def neg14 := box74 :: neg5
private noncomputable def mask14 := fullMask 1 box74 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box74 ||| a) eq12
private noncomputable def box75 : List (Fin 29) := [1,10,11,16,20,23,27]
private noncomputable def box76 : List (Fin 29) := [3,8,11,16,18,21,25]
private noncomputable def box77 : List (Fin 29) := [1,13,15,18,22,23,25]
private noncomputable def box78 : List (Fin 29) := [3,5,15,16,22,23,25]
private noncomputable def box79 : List (Fin 29) := [3,6,11,17,20,22,25]
private noncomputable def box80 : List (Fin 29) := [3,6,10,17,20,23,25]
private noncomputable def box81 : List (Fin 29) := [3,6,12,17,18,23,25]
private noncomputable def box82 : List (Fin 29) := [6,10,11,16,17,22,23]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(232,box74),(29,box75),(145,box15),(203,box14),(29,box76),(29,box77),(29,box78),(29,box79),(29,box80),(58,box81),(29,box82)] [] 203
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box83 : List (Fin 29) := [1,4,12,14,16,21,25]
private noncomputable def pos16 := box83 :: pos14
private noncomputable def neg16 := box83 :: neg5
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [3,4,7,11,15,21,23] [1,2,7,11,18,23,27] [1,4,7,16,18,21,25] [3,6,7,13,15,16,23] [2,4,11,14,16,19,23] [1,3,9,12,16,19,27] [2,4,7,13,15,19,26] [1,4,12,14,16,21,25]
private theorem cached16 : fullMask 1 box83 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box83 ||| a) eq14).trans cached16
private noncomputable def box84 : List (Fin 29) := [7,10,13,16,18,19,23]
private noncomputable def box85 : List (Fin 29) := [3,6,9,15,18,22,27]
private noncomputable def box86 : List (Fin 29) := [2,6,11,15,18,23,27]
private noncomputable def box87 : List (Fin 29) := [3,7,9,14,19,23,26]
private noncomputable def box88 : List (Fin 29) := [3,6,9,13,18,23,27]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(261,box83),(203,box14),(29,box84),(29,box85),(29,box86),(116,box59),(29,box15),(58,box87),(116,box88)] [(29,box6)] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box89 : List (Fin 29) := [2,4,6,11,19,22,24]
private noncomputable def pos18 := box89 :: pos16
private noncomputable def neg18 := box89 :: neg5
private noncomputable def mask18 := fullMask 1 box89 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box89 ||| a) eq16
private noncomputable def box90 : List (Fin 29) := [1,6,15,17,18,23,28]
private noncomputable def box91 : List (Fin 29) := [1,7,13,15,16,26,28]
private noncomputable def box92 : List (Fin 29) := [7,9,12,15,16,18,26]
private noncomputable def box93 : List (Fin 29) := [3,8,13,15,17,18,28]
private noncomputable def box94 : List (Fin 29) := [3,8,10,15,16,23,26]
private noncomputable def box95 : List (Fin 29) := [1,12,16,17,18,24,26]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(58,box90),(609,box89),(87,box91),(406,box15),(203,box14),(58,box92),(58,box93),(145,box94),(58,box95)] [] 406
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box96 : List (Fin 29) := [2,6,11,13,16,18,22]
private noncomputable def pos20 := box96 :: pos18
private noncomputable def neg20 := box96 :: neg5
private noncomputable def mask20 := fullMask 1 box96 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box96 ||| a) eq18
private noncomputable def box97 : List (Fin 29) := [4,7,11,13,15,24,26]
private noncomputable def box98 : List (Fin 29) := [1,9,13,15,20,25,26]
private noncomputable def box99 : List (Fin 29) := [3,4,12,14,19,26,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(145,box35),(377,box96),(29,box15),(203,box14),(29,box97),(29,box98),(29,box99)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box100 : List (Fin 29) := [0,1,9,16,21,25,28]
private noncomputable def pos22 := box100 :: pos20
private noncomputable def neg22 := box100 :: neg5
private noncomputable def mask22 := fullMask 1 box100 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box100 ||| a) eq20
private noncomputable def box101 : List (Fin 29) := [4,6,8,11,15,19,23]
private noncomputable def pos23 := box101 :: pos20
private noncomputable def neg23 := box101 :: neg22
private noncomputable def mask23 := fullMask 1 box101 ||| mask20
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box101 ||| a) eq20
private noncomputable def box102 : List (Fin 29) := [3,5,12,14,18,22,27]
private noncomputable def box103 : List (Fin 29) := [2,7,13,16,18,22,26]
private noncomputable def box104 : List (Fin 29) := [2,8,12,13,18,24,26]
private noncomputable def box105 : List (Fin 29) := [2,7,11,14,20,23,26]
private noncomputable def box106 : List (Fin 29) := [2,8,12,14,19,22,26]
private noncomputable def box107 : List (Fin 29) := [2,5,9,16,20,24,27]
private noncomputable def box108 : List (Fin 29) := [3,5,10,12,20,24,27]
private noncomputable def box109 : List (Fin 29) := [3,7,10,14,17,23,26]
private noncomputable def box110 : List (Fin 29) := [3,7,11,14,17,20,27]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(203,box100),(232,box101),(87,box102),(87,box103),(29,box104),(29,box105),(29,box106),(29,box107),(58,box108),(29,box109),(29,box110)] [] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask20 pos20 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos20 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq20 checked24
private noncomputable def box111 : List (Fin 29) := [1,2,4,11,23,25,26]
private noncomputable def pos25 := box111 :: pos23
private noncomputable def neg25 := box111 :: neg22
private noncomputable def mask25 := fullMask 1 box111 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box111 ||| a) eq23
private noncomputable def box112 : List (Fin 29) := [3,6,8,13,17,22,28]
private noncomputable def box113 : List (Fin 29) := [6,8,13,16,17,19,24]
private noncomputable def box114 : List (Fin 29) := [5,8,14,15,18,19,24]
private noncomputable def box115 : List (Fin 29) := [5,10,13,16,18,21,22]
private noncomputable def box116 : List (Fin 29) := [6,10,13,16,18,19,23]
private noncomputable def box117 : List (Fin 29) := [5,7,13,16,19,21,23]
private noncomputable def box118 : List (Fin 29) := [3,7,13,15,17,20,26]
private noncomputable def box119 : List (Fin 29) := [3,6,10,13,17,22,27]
private noncomputable def box120 : List (Fin 29) := [3,6,7,16,18,22,28]
private noncomputable def box121 : List (Fin 29) := [5,6,11,16,19,22,24]
private noncomputable def box122 : List (Fin 29) := [3,7,13,17,19,21,24]
private noncomputable def box123 : List (Fin 29) := [6,7,13,15,19,21,23]
private noncomputable def box124 : List (Fin 29) := [3,6,9,13,19,20,28]
private noncomputable def box125 : List (Fin 29) := [3,6,12,14,19,21,26]
private noncomputable def box126 : List (Fin 29) := [3,6,13,16,18,22,25]
private noncomputable def box127 : List (Fin 29) := [3,9,13,16,19,22,23]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(116,box112),(2436,box111),(2204,box15),(1508,box14),(29,box113),(783,box114),(580,box115),(116,box116),(522,box117),(754,box118),(377,box119),(638,box120),(174,box121),(87,box122),(435,box123),(174,box124),(58,box125),(319,box126),(58,box127)] [(1131,box6),(145,box8)] 2436
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box128 : List (Fin 29) := [2,5,7,13,18,22,26]
private noncomputable def pos27 := box128 :: pos25
private noncomputable def neg27 := box128 :: neg22
private noncomputable def mask27 := fullMask 1 box128 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box128 ||| a) eq25
private noncomputable def box129 : List (Fin 29) := [3,10,11,16,17,22,24]
private noncomputable def box130 : List (Fin 29) := [4,8,14,15,17,20,24]
private noncomputable def box131 : List (Fin 29) := [4,6,12,13,17,20,27]
private noncomputable def box132 : List (Fin 29) := [4,6,11,15,20,23,24]
private noncomputable def box133 : List (Fin 29) := [6,10,14,16,17,19,23]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(203,box100),(377,box128),(29,box129),(29,box130),(29,box131),(145,box132),(174,box15),(29,box133)] [(174,box6)] 203
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box134 : List (Fin 29) := [3,5,8,11,14,18,27]
private noncomputable def pos29 := box134 :: pos27
private noncomputable def neg29 := box134 :: neg22
private noncomputable def mask29 := fullMask 1 box134 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box134 ||| a) eq27
private noncomputable def box135 : List (Fin 29) := [2,7,13,17,20,23,24]
private noncomputable def box136 : List (Fin 29) := [4,7,12,15,18,20,24]
private noncomputable def box137 : List (Fin 29) := [4,10,12,15,17,20,23]
private noncomputable def box138 : List (Fin 29) := [2,6,10,14,20,24,26]
private noncomputable def box139 : List (Fin 29) := [2,6,10,15,21,23,26]
private noncomputable def box140 : List (Fin 29) := [2,7,12,16,19,22,25]
private noncomputable def box141 : List (Fin 29) := [2,6,13,16,19,22,26]
private noncomputable def box142 : List (Fin 29) := [3,6,12,13,17,23,26]
private noncomputable def box143 : List (Fin 29) := [4,6,10,13,19,21,26]
private noncomputable def box144 : List (Fin 29) := [2,9,12,15,19,23,24]
private noncomputable def box145 : List (Fin 29) := [5,7,11,13,17,22,24]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(406,box100),(406,box134),(145,box135),(145,box136),(87,box137),(29,box138),(116,box139),(58,box140),(29,box141),(29,box142),(145,box143),(29,box144),(58,box145)] [] 406
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box146 : List (Fin 29) := [2,4,6,12,14,26,27]
private noncomputable def pos31 := box146 :: pos29
private noncomputable def neg31 := box146 :: neg22
private noncomputable def mask31 := fullMask 1 box146 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box146 ||| a) eq29
private noncomputable def box147 : List (Fin 29) := [5,8,11,13,19,20,23]
private noncomputable def box148 : List (Fin 29) := [3,7,10,17,18,22,24]
private noncomputable def box149 : List (Fin 29) := [5,8,12,15,18,20,22]
private noncomputable def box150 : List (Fin 29) := [3,11,13,15,17,19,24]
private noncomputable def box151 : List (Fin 29) := [5,8,10,15,18,20,23]
private noncomputable def box152 : List (Fin 29) := [3,7,10,15,18,23,24]
private noncomputable def box153 : List (Fin 29) := [7,10,13,15,16,19,22]
private noncomputable def box154 : List (Fin 29) := [3,7,11,15,19,21,24]
private noncomputable def box155 : List (Fin 29) := [5,8,11,14,17,20,23]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(116,box147),(203,box100),(116,box148),(203,box146),(29,box149),(29,box150),(29,box151),(29,box152),(29,box153),(29,box154),(29,box155)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box156 : List (Fin 29) := [2,5,10,14,19,22,24]
private noncomputable def pos33 := box156 :: pos31
private noncomputable def neg33 := box156 :: neg22
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask16 [2,4,6,11,19,22,24] [2,6,11,13,16,18,22] [4,6,8,11,15,19,23] [1,2,4,11,23,25,26] [2,5,7,13,18,22,26] [3,5,8,11,14,18,27] [2,4,6,12,14,26,27] [2,5,10,14,19,22,24]
private theorem cached33 : fullMask 1 box156 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box156 ||| a) eq31).trans cached33
private noncomputable def box157 : List (Fin 29) := [4,7,10,13,17,20,25]
private noncomputable def box158 : List (Fin 29) := [4,7,11,13,15,19,27]
private noncomputable def box159 : List (Fin 29) := [3,7,8,15,17,23,26]
private noncomputable def box160 : List (Fin 29) := [4,6,9,15,18,20,26]
private noncomputable def box161 : List (Fin 29) := [3,6,11,13,18,21,26]
private noncomputable def box162 : List (Fin 29) := [4,6,8,12,17,23,27]
private noncomputable def box163 : List (Fin 29) := [3,8,10,12,18,20,26]
private noncomputable def box164 : List (Fin 29) := [3,8,11,14,17,18,27]
private noncomputable def box165 : List (Fin 29) := [3,5,9,13,18,23,27]
private noncomputable def box166 : List (Fin 29) := [4,7,13,14,18,20,23]
private noncomputable def box167 : List (Fin 29) := [2,7,12,15,18,20,26]
private noncomputable def box168 : List (Fin 29) := [1,6,12,15,18,23,27]
private noncomputable def box169 : List (Fin 29) := [3,7,10,14,17,20,26]
private noncomputable def box170 : List (Fin 29) := [3,7,12,13,15,22,26]
private noncomputable def box171 : List (Fin 29) := [3,7,10,13,15,23,26]
private noncomputable def box172 : List (Fin 29) := [3,6,11,16,17,20,26]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(2755,box100),(2726,box156),(493,box157),(580,box158),(435,box159),(116,box160),(609,box161),(1537,box162),(145,box15),(493,box14),(522,box163),(261,box164),(203,box165),(493,box166),(522,box167),(493,box168),(58,box169),(406,box170),(261,box171),(29,box35),(493,box172)] [(174,box6)] 3248
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box173 : List (Fin 29) := [3,5,10,12,18,22,26]
private noncomputable def pos35 := box173 :: pos33
private noncomputable def neg35 := box173 :: neg22
private noncomputable def mask35 := fullMask 1 box173 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box173 ||| a) eq33
private noncomputable def box174 : List (Fin 29) := [6,7,12,13,15,19,24]
private noncomputable def box175 : List (Fin 29) := [5,7,11,13,15,20,24]
private noncomputable def box176 : List (Fin 29) := [2,6,8,13,20,23,27]
private noncomputable def box177 : List (Fin 29) := [4,6,8,13,17,23,26]
private noncomputable def box178 : List (Fin 29) := [2,4,6,15,19,24,28]
private noncomputable def box179 : List (Fin 29) := [3,6,11,14,19,23,24]
private noncomputable def box180 : List (Fin 29) := [2,4,11,14,19,24,27]
private noncomputable def box181 : List (Fin 29) := [4,8,11,14,17,19,23]
private noncomputable def box182 : List (Fin 29) := [1,7,13,15,18,20,27]
private noncomputable def box183 : List (Fin 29) := [1,7,8,17,19,23,27]
private noncomputable def box184 : List (Fin 29) := [3,7,12,14,17,20,24]
private noncomputable def box185 : List (Fin 29) := [2,6,9,15,18,24,26]
private noncomputable def box186 : List (Fin 29) := [2,7,14,15,18,19,26]
private noncomputable def box187 : List (Fin 29) := [2,7,11,15,17,21,26]
private noncomputable def box188 : List (Fin 29) := [2,6,10,13,18,22,27]
private noncomputable def box189 : List (Fin 29) := [4,7,10,14,15,20,25]
private noncomputable def box190 : List (Fin 29) := [4,6,7,15,17,22,27]
private noncomputable def box191 : List (Fin 29) := [3,6,8,15,17,21,27]
private noncomputable def box192 : List (Fin 29) := [4,7,12,15,17,19,23]
private noncomputable def box193 : List (Fin 29) := [3,8,11,15,17,19,24]
private noncomputable def box194 : List (Fin 29) := [4,7,11,15,16,19,24]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(2088,box100),(58,box174),(667,box175),(783,box176),(377,box177),(1450,box173),(29,box178),(87,box179),(493,box180),(638,box181),(116,box182),(29,box183),(406,box184),(116,box185),(174,box186),(116,box187),(522,box188),(145,box189),(29,box35),(58,box190),(203,box191),(319,box192),(87,box193),(116,box14),(145,box194)] [] 2233
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box195 : List (Fin 29) := [1,6,10,13,17,22,27]
private noncomputable def box196 : List (Fin 29) := [0,2,5,19,23,26,28]
private noncomputable def box197 : List (Fin 29) := [1,3,5,17,24,25,27]
private noncomputable def box198 : List (Fin 29) := [3,10,12,13,17,18,21]
private noncomputable def box199 : List (Fin 29) := [6,10,12,13,14,16,21]
private noncomputable def box200 : List (Fin 29) := [7,8,10,12,14,18,21]
private noncomputable def box201 : List (Fin 29) := [4,8,9,11,16,19,24]
private noncomputable def box202 : List (Fin 29) := [4,7,9,11,15,22,24]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(203,box195),(406,box196),(203,box197),(203,box198),(116,box199),(145,box200),(261,box201),(145,box202)] [] 406
private theorem checked37 : leaf37.checkCount tally 6 376740 mask35 pos35 neg22 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq35 checked37
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg22 := SignCertificate.splitExcludes box173 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg22 := SignCertificate.splitExcludes box156 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg22 := SignCertificate.splitExcludes box146 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg22 := SignCertificate.splitExcludes box134 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg22 := SignCertificate.splitExcludes box128 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg22 := SignCertificate.splitExcludes box111 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.splitExcludes box101 (by decide) ok25 ok24
private noncomputable def box203 : List (Fin 29) := [1,3,5,10,12,24,28]
private noncomputable def pos38 := box203 :: pos22
private noncomputable def neg38 := box203 :: neg5
private noncomputable def mask38 := fullMask 1 box203 ||| mask22
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box203 ||| a) eq22
private noncomputable def box204 : List (Fin 29) := [4,6,8,14,20,22,26]
private noncomputable def box205 : List (Fin 29) := [4,6,8,17,20,23,25]
private noncomputable def box206 : List (Fin 29) := [6,7,11,16,19,21,23]
private noncomputable def box207 : List (Fin 29) := [6,7,15,16,18,20,23]
private noncomputable def box208 : List (Fin 29) := [2,7,14,15,19,23,25]
private noncomputable def box209 : List (Fin 29) := [2,6,16,18,19,23,25]
private noncomputable def box210 : List (Fin 29) := [2,7,13,15,18,22,26]
private noncomputable def box211 : List (Fin 29) := [2,8,11,14,19,22,26]
private noncomputable def box212 : List (Fin 29) := [4,7,11,16,17,20,25]
private noncomputable def box213 : List (Fin 29) := [2,8,11,16,19,21,26]
private noncomputable def box214 : List (Fin 29) := [2,8,11,13,19,23,26]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(58,box35),(203,box203),(58,box204),(29,box205),(145,box15),(29,box206),(58,box207),(29,box208),(29,box209),(29,box210),(58,box211),(58,box212),(29,box213),(29,box214)] [] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask22 pos22 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos22 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq22 checked39
private noncomputable def box215 : List (Fin 29) := [2,5,7,11,15,21,25]
private noncomputable def pos40 := box215 :: pos38
private noncomputable def neg40 := box215 :: neg5
private noncomputable def mask40 := fullMask 1 box215 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box215 ||| a) eq38
private noncomputable def box216 : List (Fin 29) := [3,4,11,14,18,23,28]
private noncomputable def box217 : List (Fin 29) := [3,6,13,17,19,23,24]
private noncomputable def box218 : List (Fin 29) := [1,9,13,16,19,23,26]
private noncomputable def box219 : List (Fin 29) := [4,10,12,13,18,20,24]
private noncomputable def box220 : List (Fin 29) := [4,6,13,14,17,20,26]
private noncomputable def box221 : List (Fin 29) := [1,8,13,14,19,23,27]
private noncomputable def box222 : List (Fin 29) := [1,6,11,17,18,23,28]
private noncomputable def box223 : List (Fin 29) := [3,10,16,17,19,20,23]
private noncomputable def box224 : List (Fin 29) := [1,3,14,18,20,26,28]
private noncomputable def box225 : List (Fin 29) := [1,4,13,15,19,26,28]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(290,box35),(232,box15),(870,box215),(116,box216),(29,box217),(261,box14),(290,box218),(29,box219),(116,box220),(87,box221),(116,box222),(145,box223),(58,box224),(58,box225)] [(174,box6)] 609
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box226 : List (Fin 29) := [2,7,9,12,15,19,22]
private noncomputable def pos42 := box226 :: pos40
private noncomputable def neg42 := box226 :: neg5
private noncomputable def mask42 := fullMask 1 box226 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box226 ||| a) eq40
private noncomputable def box227 : List (Fin 29) := [3,6,11,15,18,21,26]
private noncomputable def box228 : List (Fin 29) := [3,6,13,14,18,21,26]
private noncomputable def box229 : List (Fin 29) := [1,4,11,17,21,24,28]
private noncomputable def box230 : List (Fin 29) := [4,5,12,15,16,25,26]
private noncomputable def box231 : List (Fin 29) := [4,5,11,15,17,23,26]
private noncomputable def box232 : List (Fin 29) := [1,4,13,17,23,25,27]
private noncomputable def box233 : List (Fin 29) := [1,6,13,16,18,25,27]
private noncomputable def box234 : List (Fin 29) := [3,6,11,14,16,25,26]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(58,box35),(464,box226),(348,box14),(174,box227),(116,box228),(58,box229),(58,box15),(29,box230),(29,box231),(232,box232),(29,box142),(58,box233),(29,box234)] [] 406
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box235 : List (Fin 29) := [1,3,6,16,21,23,26]
private noncomputable def pos44 := box235 :: pos42
private noncomputable def neg44 := box235 :: neg5
private noncomputable def mask44 := fullMask 1 box235 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box235 ||| a) eq42
private noncomputable def box236 : List (Fin 29) := [4,8,11,14,18,19,25]
private noncomputable def box237 : List (Fin 29) := [2,7,13,15,19,23,25]
private noncomputable def box238 : List (Fin 29) := [5,7,12,15,17,19,25]
private noncomputable def box239 : List (Fin 29) := [4,9,12,13,18,20,24]
private noncomputable def box240 : List (Fin 29) := [2,10,12,13,18,22,26]
private noncomputable def box241 : List (Fin 29) := [2,5,11,15,17,22,28]
private noncomputable def box242 : List (Fin 29) := [5,11,13,14,18,19,23]
private noncomputable def box243 : List (Fin 29) := [4,11,13,15,17,18,25]
private noncomputable def box244 : List (Fin 29) := [4,5,9,13,18,22,27]
private noncomputable def box245 : List (Fin 29) := [4,8,11,13,15,19,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(754,box14),(609,box15),(1073,box235),(174,box236),(232,box237),(319,box238),(58,box239),(261,box240),(87,box241),(29,box242),(116,box243),(145,box244),(58,box245)] [(522,box6),(29,box100)] 812
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box246 : List (Fin 29) := [1,2,5,8,20,26,28]
private noncomputable def pos46 := box246 :: pos44
private noncomputable def neg46 := box246 :: neg5
private noncomputable def mask46 : Nat := unionDigits% 29 1 1 mask16 [2,4,6,11,19,22,24] [2,6,11,13,16,18,22] [0,1,9,16,21,25,28] [1,3,5,10,12,24,28] [2,5,7,11,15,21,25] [2,7,9,12,15,19,22] [1,3,6,16,21,23,26] [1,2,5,8,20,26,28]
private theorem cached46 : fullMask 1 box246 ||| mask44 = mask46 := by decide +kernel
private theorem eq46 : fullUnion 1 pos46 = mask46 := (congrArg (fun a => fullMask 1 box246 ||| a) eq44).trans cached46
private noncomputable def box247 : List (Fin 29) := [4,7,11,13,18,22,24]
private noncomputable def box248 : List (Fin 29) := [4,6,11,14,18,23,24]
private noncomputable def box249 : List (Fin 29) := [3,6,10,15,19,22,25]
private noncomputable def box250 : List (Fin 29) := [3,6,14,16,18,23,24]
private noncomputable def box251 : List (Fin 29) := [4,11,12,16,18,19,23]
private noncomputable def box252 : List (Fin 29) := [3,5,11,17,19,23,25]
private noncomputable def box253 : List (Fin 29) := [4,10,11,14,16,19,25]
private noncomputable def box254 : List (Fin 29) := [4,7,11,16,19,21,23]
private noncomputable def box255 : List (Fin 29) := [3,7,11,14,19,23,24]
private noncomputable def box256 : List (Fin 29) := [7,10,11,13,16,19,24]
private noncomputable def box257 : List (Fin 29) := [4,7,10,13,16,23,25]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(609,box15),(609,box246),(261,box247),(29,box248),(319,box249),(203,box250),(58,box251),(58,box252),(29,box253),(29,box254),(29,box255),(87,box256),(203,box257)] [] 609
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box258 : List (Fin 29) := [2,4,7,15,18,23,25]
private noncomputable def pos48 := box258 :: pos46
private noncomputable def neg48 := box258 :: neg5
private noncomputable def mask48 := fullMask 1 box258 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box258 ||| a) eq46
private noncomputable def box259 : List (Fin 29) := [3,6,11,13,19,21,26]
private noncomputable def box260 : List (Fin 29) := [3,10,11,13,18,19,26]
private noncomputable def box261 : List (Fin 29) := [5,9,11,14,16,19,24]
private noncomputable def box262 : List (Fin 29) := [1,9,13,15,20,22,26]
private noncomputable def box263 : List (Fin 29) := [1,6,10,14,19,23,28]
private noncomputable def box264 : List (Fin 29) := [3,6,12,15,16,22,26]
private noncomputable def box265 : List (Fin 29) := [5,10,11,15,17,19,23]
private noncomputable def box266 : List (Fin 29) := [5,10,14,16,17,19,22]
private noncomputable def box267 : List (Fin 29) := [1,11,13,17,19,21,26]
private noncomputable def box268 : List (Fin 29) := [1,7,13,15,19,22,27]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(609,box258),(580,box14),(580,box15),(377,box259),(29,box260),(29,box261),(29,box262),(29,box263),(203,box264),(29,box265),(29,box266),(29,box267),(29,box268)] [(58,box6)] 609
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box269 : List (Fin 29) := [3,5,8,11,13,16,26]
private noncomputable def pos50 := box269 :: pos48
private noncomputable def neg50 := box269 :: neg5
private noncomputable def mask50 := fullMask 1 box269 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box269 ||| a) eq48
private noncomputable def box270 : List (Fin 29) := [2,5,7,15,19,24,28]
private noncomputable def box271 : List (Fin 29) := [2,7,13,17,20,22,24]
private noncomputable def box272 : List (Fin 29) := [1,4,10,15,20,25,28]
private noncomputable def box273 : List (Fin 29) := [1,4,14,18,19,23,28]
private noncomputable def box274 : List (Fin 29) := [2,9,11,15,19,21,25]
private noncomputable def box275 : List (Fin 29) := [2,6,11,14,19,21,27]
private noncomputable def box276 : List (Fin 29) := [1,7,11,14,19,23,27]
private noncomputable def box277 : List (Fin 29) := [1,6,10,15,18,23,28]
private noncomputable def box278 : List (Fin 29) := [2,6,14,17,19,22,25]
private noncomputable def box279 : List (Fin 29) := [1,10,15,18,20,21,25]
private noncomputable def box280 : List (Fin 29) := [2,6,13,15,20,23,25]
private noncomputable def box281 : List (Fin 29) := [1,7,10,14,18,22,28]
private noncomputable def box282 : List (Fin 29) := [4,7,12,14,18,21,23]
private noncomputable def box283 : List (Fin 29) := [2,7,12,17,20,21,25]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(406,box270),(899,box271),(899,box272),(551,box14),(5887,box269),(4031,box35),(116,box273),(261,box274),(116,box275),(1305,box15),(696,box276),(3277,box277),(1015,box278),(522,box279),(522,box280),(377,box281),(841,box282),(2668,box283)] [] 5887
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box284 : List (Fin 29) := [3,5,8,10,15,19,25]
private noncomputable def pos52 := box284 :: pos50
private noncomputable def neg52 := box284 :: neg5
private noncomputable def mask52 := fullMask 1 box284 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box284 ||| a) eq50
private noncomputable def box285 : List (Fin 29) := [2,4,14,16,21,24,26]
private noncomputable def box286 : List (Fin 29) := [1,6,7,17,21,24,28]
private noncomputable def box287 : List (Fin 29) := [1,7,12,16,20,23,26]
private noncomputable def box288 : List (Fin 29) := [2,4,11,14,18,23,28]
private noncomputable def box289 : List (Fin 29) := [1,7,11,13,18,22,28]
private noncomputable def box290 : List (Fin 29) := [4,6,13,16,18,21,23]
private noncomputable def box291 : List (Fin 29) := [2,6,10,17,19,22,26]
private noncomputable def box292 : List (Fin 29) := [2,6,12,13,17,22,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(58,box285),(29,box286),(203,box284),(87,box15),(58,box35),(116,box287),(58,box14),(58,box288),(58,box289),(29,box290),(29,box291),(58,box292)] [] 203
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box293 : List (Fin 29) := [1,4,11,13,19,23,26]
private noncomputable def pos54 := box293 :: pos52
private noncomputable def neg54 := box293 :: neg5
private noncomputable def mask54 := fullMask 1 box293 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box293 ||| a) eq52
private noncomputable def box294 : List (Fin 29) := [3,6,10,14,18,23,25]
private noncomputable def box295 : List (Fin 29) := [2,8,12,15,18,21,25]
private noncomputable def box296 : List (Fin 29) := [2,7,12,14,17,22,26]
private noncomputable def box297 : List (Fin 29) := [2,6,13,16,18,21,26]
private noncomputable def box298 : List (Fin 29) := [2,7,14,16,18,21,25]
private noncomputable def box299 : List (Fin 29) := [3,6,7,13,17,22,28]
private noncomputable def box300 : List (Fin 29) := [3,6,9,13,16,22,27]
private noncomputable def box301 : List (Fin 29) := [3,7,11,15,17,22,24]
private noncomputable def box302 : List (Fin 29) := [2,6,9,14,18,22,27]
private noncomputable def box303 : List (Fin 29) := [2,6,12,15,16,22,27]
private noncomputable def box304 : List (Fin 29) := [2,6,10,14,17,22,27]
private noncomputable def box305 : List (Fin 29) := [4,6,9,14,17,22,25]
private noncomputable def box306 : List (Fin 29) := [5,9,12,15,17,18,23]
private noncomputable def box307 : List (Fin 29) := [3,7,12,15,17,20,25]
private noncomputable def box308 : List (Fin 29) := [3,5,12,16,18,21,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(290,box15),(1624,box14),(29,box294),(203,box295),(29,box296),(29,box297),(638,box298),(1827,box293),(203,box299),(609,box300),(29,box301),(667,box302),(87,box303),(174,box304),(29,box305),(232,box306),(928,box307),(29,box308)] [(87,box6)] 1827
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box309 : List (Fin 29) := [4,7,9,11,14,17,22]
private noncomputable def pos56 := box309 :: pos54
private noncomputable def neg56 := box309 :: neg5
private noncomputable def mask56 := fullMask 1 box309 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box309 ||| a) eq54
private noncomputable def box310 : List (Fin 29) := [2,6,13,15,17,22,26]
private noncomputable def box311 : List (Fin 29) := [1,3,15,16,18,26,28]
private noncomputable def box312 : List (Fin 29) := [1,3,12,18,23,25,27]
private noncomputable def box313 : List (Fin 29) := [1,3,13,19,21,26,27]
private noncomputable def box314 : List (Fin 29) := [3,8,12,14,16,21,24]
private noncomputable def box315 : List (Fin 29) := [2,6,14,16,20,21,25]
private noncomputable def box316 : List (Fin 29) := [1,6,15,16,19,21,27]
private noncomputable def box317 : List (Fin 29) := [2,6,11,16,19,23,25]
private noncomputable def box318 : List (Fin 29) := [1,10,13,16,19,21,25]
private noncomputable def box319 : List (Fin 29) := [2,6,12,15,16,25,26]
private noncomputable def box320 : List (Fin 29) := [2,8,12,16,18,21,24]
private noncomputable def box321 : List (Fin 29) := [2,5,12,15,18,21,27]
private noncomputable def box322 : List (Fin 29) := [3,5,12,16,20,21,25]
private noncomputable def box323 : List (Fin 29) := [2,3,15,19,21,25,26]
private noncomputable def box324 : List (Fin 29) := [3,6,13,15,18,19,26]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(116,box15),(899,box14),(1015,box309),(319,box310),(116,box311),(319,box312),(406,box313),(58,box314),(58,box315),(116,box316),(377,box317),(58,box318),(116,box319),(58,box320),(58,box321),(58,box322),(29,box323),(29,box324)] [] 1015
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box325 : List (Fin 29) := [2,4,12,14,15,21,27]
private noncomputable def pos58 := box325 :: pos56
private noncomputable def neg58 := box325 :: neg5
private noncomputable def mask58 := fullMask 1 box325 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box325 ||| a) eq56
private noncomputable def box326 : List (Fin 29) := [1,7,11,18,19,22,26]
private noncomputable def box327 : List (Fin 29) := [1,7,11,16,19,23,26]
private noncomputable def box328 : List (Fin 29) := [3,6,11,13,17,20,26]
private noncomputable def box329 : List (Fin 29) := [4,6,11,13,16,21,25]
private noncomputable def box330 : List (Fin 29) := [3,6,12,16,18,22,23]
private noncomputable def box331 : List (Fin 29) := [1,6,9,15,18,21,28]
private noncomputable def box332 : List (Fin 29) := [1,8,13,16,18,22,25]
private noncomputable def box333 : List (Fin 29) := [3,7,9,13,17,23,25]
private noncomputable def box334 : List (Fin 29) := [3,6,10,14,17,22,25]
private noncomputable def box335 : List (Fin 29) := [4,6,9,13,16,21,26]
private noncomputable def box336 : List (Fin 29) := [3,5,9,13,19,23,26]
private noncomputable def box337 : List (Fin 29) := [3,6,12,15,17,19,26]
private noncomputable def box338 : List (Fin 29) := [2,6,11,17,18,22,25]
private noncomputable def box339 : List (Fin 29) := [3,6,9,14,17,19,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(87,box326),(174,box327),(29,box328),(29,box329),(29,box35),(377,box14),(319,box325),(58,box330),(29,box331),(116,box332),(145,box333),(29,box334),(29,box335),(29,box336),(58,box337),(87,box338),(58,box339)] [] 406
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box340 : List (Fin 29) := [1,8,13,15,16,21,26]
private noncomputable def box341 : List (Fin 29) := [1,8,12,15,18,21,25]
private noncomputable def box342 : List (Fin 29) := [1,8,12,14,19,21,25]
private noncomputable def box343 : List (Fin 29) := [1,8,12,14,16,20,27]
private noncomputable def box344 : List (Fin 29) := [2,8,9,13,16,22,26]
private noncomputable def box345 : List (Fin 29) := [4,5,7,13,16,23,27]
private noncomputable def box346 : List (Fin 29) := [1,4,6,14,19,27,28]
private noncomputable def box347 : List (Fin 29) := [3,6,11,15,19,20,23]
private noncomputable def box348 : List (Fin 29) := [3,7,11,14,20,21,22]
private noncomputable def box349 : List (Fin 29) := [3,7,11,13,17,21,23]
private noncomputable def box350 : List (Fin 29) := [2,8,12,14,17,18,26]
private noncomputable def box351 : List (Fin 29) := [3,6,10,14,17,19,26]
private noncomputable def box352 : List (Fin 29) := [3,5,12,15,18,19,26]
private noncomputable def box353 : List (Fin 29) := [2,6,10,14,17,22,26]
private noncomputable def box354 : List (Fin 29) := [2,6,11,13,17,22,26]
private noncomputable def box355 : List (Fin 29) := [2,7,11,15,17,20,25]
private noncomputable def box356 : List (Fin 29) := [2,6,13,14,17,22,25]
private noncomputable def box357 : List (Fin 29) := [2,4,9,11,16,25,28]
private noncomputable def box358 : List (Fin 29) := [3,6,10,12,16,21,26]
private noncomputable def box359 : List (Fin 29) := [1,7,12,15,16,21,27]
private noncomputable def box360 : List (Fin 29) := [1,6,10,12,16,22,28]
private noncomputable def box361 : List (Fin 29) := [2,7,11,14,16,23,25]
private noncomputable def box362 : List (Fin 29) := [1,5,7,15,16,25,28]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(87,box340),(348,box341),(1653,box342),(261,box343),(986,box344),(696,box345),(899,box346),(580,box347),(406,box348),(1508,box349),(2784,box35),(2088,box14),(58,box350),(58,box351),(1682,box352),(1102,box353),(261,box354),(1537,box355),(348,box356),(493,box357),(638,box358),(232,box359),(986,box360),(87,box361),(406,box362)] [] 4872
private theorem checked60 : leaf60.checkCount tally 6 376740 mask58 pos58 neg5 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq58 checked60
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg5 := SignCertificate.splitExcludes box325 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg5 := SignCertificate.splitExcludes box309 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg5 := SignCertificate.splitExcludes box293 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg5 := SignCertificate.splitExcludes box284 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg5 := SignCertificate.splitExcludes box269 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg5 := SignCertificate.splitExcludes box258 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg5 := SignCertificate.splitExcludes box246 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg5 := SignCertificate.splitExcludes box235 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg5 := SignCertificate.splitExcludes box226 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg5 := SignCertificate.splitExcludes box215 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos22 neg5 := SignCertificate.splitExcludes box203 (by decide) ok40 ok39
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg5 := SignCertificate.splitExcludes box100 (by decide) ok38 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg5 := SignCertificate.splitExcludes box96 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg5 := SignCertificate.splitExcludes box89 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg5 := SignCertificate.splitExcludes box83 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg5 := SignCertificate.splitExcludes box74 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg5 := SignCertificate.splitExcludes box58 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg5 := SignCertificate.splitExcludes box52 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg5 := SignCertificate.splitExcludes box46 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.splitExcludes box36 (by decide) ok8 ok7
private noncomputable def box363 : List (Fin 29) := [2,4,7,15,18,22,25]
private noncomputable def pos61 := box363 :: pos5
private noncomputable def neg61 := box363 :: neg0
private noncomputable def mask61 := fullMask 1 box363 ||| mask5
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box363 ||| a) eq5
private noncomputable def box364 : List (Fin 29) := [4,6,12,15,19,23,24]
private noncomputable def box365 : List (Fin 29) := [1,10,11,16,19,24,27]
private noncomputable def box366 : List (Fin 29) := [3,6,10,13,19,23,26]
private noncomputable def box367 : List (Fin 29) := [1,6,14,16,23,24,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(203,box14),(261,box363),(232,box15),(29,box364),(29,box365),(145,box366),(29,box367)] [(87,box35)] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask5 pos5 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos5 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq5 checked62
private noncomputable def box368 : List (Fin 29) := [1,4,9,15,17,21,26]
private noncomputable def pos63 := box368 :: pos61
private noncomputable def neg63 := box368 :: neg0
private noncomputable def mask63 := fullMask 1 box368 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box368 ||| a) eq61
private noncomputable def box369 : List (Fin 29) := [3,7,9,12,18,22,27]
private noncomputable def box370 : List (Fin 29) := [3,6,12,15,19,22,25]
private noncomputable def box371 : List (Fin 29) := [2,6,11,14,18,23,27]
private noncomputable def box372 : List (Fin 29) := [3,7,11,13,19,23,25]
private noncomputable def box373 : List (Fin 29) := [6,7,11,13,16,21,25]
private noncomputable def box374 : List (Fin 29) := [3,7,13,15,19,22,24]
private noncomputable def box375 : List (Fin 29) := [2,7,14,15,19,24,25]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(29,box369),(203,box14),(58,box370),(261,box368),(116,box371),(87,box372),(29,box373),(58,box15),(29,box374),(29,box375)] [(58,box35)] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box376 : List (Fin 29) := [1,3,9,12,18,21,27]
private noncomputable def pos65 := box376 :: pos63
private noncomputable def neg65 := box376 :: neg0
private noncomputable def mask65 := fullMask 1 box376 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box376 ||| a) eq63
private noncomputable def box377 : List (Fin 29) := [6,7,12,16,17,22,23]
private noncomputable def box378 : List (Fin 29) := [4,7,13,15,16,19,26]
private noncomputable def box379 : List (Fin 29) := [2,10,14,15,17,23,25]
private noncomputable def box380 : List (Fin 29) := [2,7,13,16,17,23,26]
private noncomputable def box381 : List (Fin 29) := [2,6,14,16,19,22,26]
private noncomputable def box382 : List (Fin 29) := [4,6,11,14,17,23,25]
private noncomputable def box383 : List (Fin 29) := [4,7,11,13,17,22,25]
private noncomputable def box384 : List (Fin 29) := [4,7,11,14,16,22,25]
private noncomputable def box385 : List (Fin 29) := [4,7,14,15,18,19,25]
private noncomputable def box386 : List (Fin 29) := [2,7,13,14,18,23,26]
private noncomputable def box387 : List (Fin 29) := [4,10,12,13,16,22,24]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(406,box14),(406,box376),(29,box377),(58,box378),(58,box379),(29,box380),(203,box381),(174,box382),(87,box383),(58,box384),(29,box385),(116,box386),(29,box387),(29,box15)] [(29,box35)] 406
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box388 : List (Fin 29) := [3,5,6,9,15,18,24]
private noncomputable def pos67 := box388 :: pos65
private noncomputable def neg67 := box388 :: neg0
private noncomputable def mask67 := fullMask 1 box388 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box388 ||| a) eq65
private noncomputable def box389 : List (Fin 29) := [1,4,11,17,21,25,28]
private noncomputable def box390 : List (Fin 29) := [1,4,12,16,21,25,28]
private noncomputable def box391 : List (Fin 29) := [1,8,13,19,20,23,26]
private noncomputable def box392 : List (Fin 29) := [1,9,13,16,21,23,26]
private noncomputable def box393 : List (Fin 29) := [2,8,11,13,16,23,27]
private noncomputable def box394 : List (Fin 29) := [2,4,12,16,19,23,28]
private noncomputable def box395 : List (Fin 29) := [2,8,11,16,20,22,25]
private noncomputable def box396 : List (Fin 29) := [2,4,8,13,22,26,28]
private noncomputable def box397 : List (Fin 29) := [2,7,11,13,20,23,26]
private noncomputable def box398 : List (Fin 29) := [2,7,12,16,18,22,26]
private noncomputable def box399 : List (Fin 29) := [2,7,11,14,21,22,26]
private noncomputable def box400 : List (Fin 29) := [1,8,11,15,22,23,27]
private noncomputable def box401 : List (Fin 29) := [2,4,13,16,20,25,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(696,box388),(174,box14),(174,box389),(58,box390),(435,box15),(290,box391),(29,box392),(29,box393),(174,box394),(29,box395),(29,box396),(29,box397),(58,box398),(174,box399),(58,box400),(87,box401)] [] 609
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box402 : List (Fin 29) := [2,4,9,12,15,21,25]
private noncomputable def pos69 := box402 :: pos67
private noncomputable def neg69 := box402 :: neg0
private noncomputable def mask69 : Nat := unionDigits% 29 1 1 seedMask [3,4,7,11,15,21,23] [1,2,7,11,18,23,27] [0,4,9,18,22,24,27] [2,4,7,15,18,22,25] [1,4,9,15,17,21,26] [1,3,9,12,18,21,27] [3,5,6,9,15,18,24] [2,4,9,12,15,21,25]
private theorem cached69 : fullMask 1 box402 ||| mask67 = mask69 := by decide +kernel
private theorem eq69 : fullUnion 1 pos69 = mask69 := (congrArg (fun a => fullMask 1 box402 ||| a) eq67).trans cached69
private noncomputable def box403 : List (Fin 29) := [1,6,14,18,20,23,27]
private noncomputable def box404 : List (Fin 29) := [6,7,13,15,18,19,24]
private noncomputable def box405 : List (Fin 29) := [1,7,13,17,19,23,27]
private noncomputable def box406 : List (Fin 29) := [1,7,11,15,18,23,28]
private noncomputable def box407 : List (Fin 29) := [3,8,15,17,18,19,25]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(29,box403),(377,box402),(174,box14),(29,box15),(29,box404),(145,box405),(29,box406),(29,box407)] [] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box408 : List (Fin 29) := [2,7,9,11,14,18,22]
private noncomputable def pos71 := box408 :: pos69
private noncomputable def neg71 := box408 :: neg0
private noncomputable def mask71 := fullMask 1 box408 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box408 ||| a) eq69
private noncomputable def box409 : List (Fin 29) := [1,4,15,17,23,26,27]
private noncomputable def box410 : List (Fin 29) := [1,4,11,16,21,25,28]
private noncomputable def box411 : List (Fin 29) := [3,6,12,16,19,21,25]
private noncomputable def box412 : List (Fin 29) := [3,6,11,13,17,23,26]
private noncomputable def box413 : List (Fin 29) := [1,6,11,16,20,25,27]
private noncomputable def box414 : List (Fin 29) := [4,5,11,13,19,23,26]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(232,box408),(29,box15),(174,box14),(145,box409),(29,box410),(145,box411),(29,box412),(29,box413),(29,box414)] [] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box415 : List (Fin 29) := [1,2,6,7,15,26,28]
private noncomputable def pos73 := box415 :: pos71
private noncomputable def neg73 := box415 :: neg0
private noncomputable def mask73 := fullMask 1 box415 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box415 ||| a) eq71
private noncomputable def box416 : List (Fin 29) := [4,8,10,13,19,20,25]
private noncomputable def box417 : List (Fin 29) := [4,8,10,15,19,20,24]
private noncomputable def box418 : List (Fin 29) := [4,8,11,14,18,20,24]
private noncomputable def box419 : List (Fin 29) := [3,10,13,15,18,22,23]
private noncomputable def box420 : List (Fin 29) := [3,8,11,13,17,23,25]
private noncomputable def box421 : List (Fin 29) := [5,8,10,13,17,21,24]
private noncomputable def box422 : List (Fin 29) := [3,8,11,13,20,23,24]
private noncomputable def box423 : List (Fin 29) := [4,5,10,18,19,23,25]
private noncomputable def box424 : List (Fin 29) := [4,8,10,16,20,21,23]
private noncomputable def box425 : List (Fin 29) := [4,5,11,16,19,23,25]
private noncomputable def box426 : List (Fin 29) := [3,9,11,16,19,20,24]
private noncomputable def box427 : List (Fin 29) := [3,5,13,17,21,22,25]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(406,box415),(406,box15),(29,box416),(87,box417),(58,box418),(29,box419),(29,box420),(58,box421),(116,box422),(87,box423),(29,box424),(116,box425),(87,box426),(145,box427)] [] 406
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box428 : List (Fin 29) := [3,4,6,13,16,23,25]
private noncomputable def pos75 := box428 :: pos73
private noncomputable def neg75 := box428 :: neg0
private noncomputable def mask75 := fullMask 1 box428 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box428 ||| a) eq73
private noncomputable def box429 : List (Fin 29) := [2,7,11,17,19,21,26]
private noncomputable def box430 : List (Fin 29) := [2,9,14,15,19,22,24]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(232,box428),(261,box15),(203,box14),(174,box429),(29,box430)] [(58,box35)] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box431 : List (Fin 29) := [1,2,13,16,18,22,27]
private noncomputable def pos77 := box431 :: pos75
private noncomputable def neg77 := box431 :: neg0
private noncomputable def mask77 := fullMask 1 box431 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box431 ||| a) eq75
private noncomputable def box432 : List (Fin 29) := [5,6,11,14,18,22,24]
private noncomputable def box433 : List (Fin 29) := [3,7,11,14,18,21,25]
private noncomputable def box434 : List (Fin 29) := [4,6,11,15,19,21,24]
private noncomputable def box435 : List (Fin 29) := [4,7,11,15,19,21,23]
private noncomputable def box436 : List (Fin 29) := [3,6,12,14,17,21,26]
private noncomputable def box437 : List (Fin 29) := [4,7,9,14,15,23,26]
private noncomputable def box438 : List (Fin 29) := [4,7,11,12,17,22,25]
private noncomputable def box439 : List (Fin 29) := [3,7,9,12,19,23,26]
private noncomputable def box440 : List (Fin 29) := [4,6,11,15,17,21,25]
private noncomputable def box441 : List (Fin 29) := [3,6,12,15,19,21,25]
private noncomputable def box442 : List (Fin 29) := [4,6,10,11,19,23,26]
private noncomputable def box443 : List (Fin 29) := [4,9,11,14,16,19,25]
private noncomputable def box444 : List (Fin 29) := [4,9,11,15,17,19,24]
private noncomputable def box445 : List (Fin 29) := [4,6,10,14,17,23,25]
private noncomputable def box446 : List (Fin 29) := [4,6,11,14,17,22,25]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(2842,box431),(348,box15),(2842,box14),(58,box432),(377,box433),(58,box434),(58,box435),(377,box436),(870,box437),(29,box438),(1508,box439),(1044,box440),(580,box441),(87,box442),(232,box443),(232,box444),(319,box445),(261,box446)] [(348,box35)] 2842
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box447 : List (Fin 29) := [3,7,9,12,14,17,21]
private noncomputable def pos79 := box447 :: pos77
private noncomputable def neg79 := box447 :: neg0
private noncomputable def mask79 := fullMask 1 box447 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box447 ||| a) eq77
private noncomputable def box448 : List (Fin 29) := [1,6,14,18,22,23,26]
private noncomputable def box449 : List (Fin 29) := [1,4,14,16,23,26,27]
private noncomputable def box450 : List (Fin 29) := [2,4,13,16,23,25,26]
private noncomputable def box451 : List (Fin 29) := [2,6,11,16,19,22,26]
private noncomputable def box452 : List (Fin 29) := [1,4,10,16,20,25,28]
private noncomputable def box453 : List (Fin 29) := [1,4,13,18,23,25,27]
private noncomputable def box454 : List (Fin 29) := [1,6,13,15,19,24,27]
private noncomputable def box455 : List (Fin 29) := [2,5,9,15,19,24,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(29,box448),(29,box15),(232,box447),(174,box14),(29,box449),(29,box450),(29,box278),(116,box451),(29,box452),(87,box453),(29,box454),(29,box455)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box456 : List (Fin 29) := [2,4,6,11,18,24,26]
private noncomputable def pos81 := box456 :: pos79
private noncomputable def neg81 := box456 :: neg0
private noncomputable def mask81 := fullMask 1 box456 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box456 ||| a) eq79
private noncomputable def box457 : List (Fin 29) := [4,8,12,14,16,22,23]
private noncomputable def box458 : List (Fin 29) := [1,7,12,16,19,22,27]
private noncomputable def box459 : List (Fin 29) := [3,7,15,16,18,22,23]
private noncomputable def box460 : List (Fin 29) := [3,9,13,15,17,21,23]
private noncomputable def box461 : List (Fin 29) := [3,10,13,14,17,22,23]
private noncomputable def box462 : List (Fin 29) := [1,5,13,15,21,22,28]
private noncomputable def box463 : List (Fin 29) := [4,5,13,15,19,21,25]
private noncomputable def box464 : List (Fin 29) := [1,5,9,14,19,25,28]
private noncomputable def box465 : List (Fin 29) := [1,9,14,15,20,23,25]
private noncomputable def box466 : List (Fin 29) := [3,8,12,15,19,21,23]
private noncomputable def box467 : List (Fin 29) := [3,5,10,13,18,22,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(58,box457),(522,box14),(667,box456),(435,box458),(116,box459),(319,box460),(58,box461),(290,box15),(29,box462),(29,box463),(58,box464),(87,box465),(29,box466),(29,box467)] [(58,box6),(145,box35)] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box468 : List (Fin 29) := [3,4,7,13,16,19,27]
private noncomputable def pos83 := box468 :: pos81
private noncomputable def neg83 := box468 :: neg0
private noncomputable def mask83 := fullMask 1 box468 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box468 ||| a) eq81
private noncomputable def box469 : List (Fin 29) := [1,6,9,15,20,22,28]
private noncomputable def box470 : List (Fin 29) := [1,9,12,15,18,23,26]
private noncomputable def box471 : List (Fin 29) := [2,8,12,15,16,21,26]
private noncomputable def box472 : List (Fin 29) := [1,7,15,17,20,23,25]
private noncomputable def box473 : List (Fin 29) := [2,5,12,17,22,23,25]
private noncomputable def box474 : List (Fin 29) := [4,6,12,15,18,22,23]
private noncomputable def box475 : List (Fin 29) := [4,6,12,16,18,21,23]
private noncomputable def box476 : List (Fin 29) := [2,6,11,16,17,23,26]
private noncomputable def box477 : List (Fin 29) := [1,10,13,15,20,22,25]
private noncomputable def box478 : List (Fin 29) := [2,10,13,14,18,20,25]
private noncomputable def box479 : List (Fin 29) := [1,9,14,15,18,22,26]
private noncomputable def box480 : List (Fin 29) := [2,9,11,14,17,22,25]
private noncomputable def box481 : List (Fin 29) := [3,6,11,15,18,21,25]
private noncomputable def box482 : List (Fin 29) := [2,6,13,15,18,24,25]
private noncomputable def box483 : List (Fin 29) := [2,6,10,15,20,22,26]
private noncomputable def box484 : List (Fin 29) := [1,6,12,18,21,23,26]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(145,box469),(3915,box468),(464,box15),(1044,box470),(145,box471),(145,box472),(3915,box14),(29,box473),(377,box474),(203,box475),(145,box317),(319,box476),(638,box477),(58,box478),(290,box479),(2436,box480),(145,box481),(464,box482),(464,box483),(1798,box484)] [(319,box35)] 4060
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box485 : List (Fin 29) := [0,3,5,11,20,26,28]
private noncomputable def pos85 := box485 :: pos83
private noncomputable def neg85 := box485 :: neg0
private noncomputable def mask85 : Nat := unionDigits% 29 1 1 mask69 [2,7,9,11,14,18,22] [1,2,6,7,15,26,28] [3,4,6,13,16,23,25] [1,2,13,16,18,22,27] [3,7,9,12,14,17,21] [2,4,6,11,18,24,26] [3,4,7,13,16,19,27] [0,3,5,11,20,26,28]
private theorem cached85 : fullMask 1 box485 ||| mask83 = mask85 := by decide +kernel
private theorem eq85 : fullUnion 1 pos85 = mask85 := (congrArg (fun a => fullMask 1 box485 ||| a) eq83).trans cached85
private noncomputable def box486 : List (Fin 29) := [4,8,9,15,16,21,24]
private noncomputable def box487 : List (Fin 29) := [4,8,10,15,16,21,23]
private noncomputable def box488 : List (Fin 29) := [2,6,12,15,18,23,25]
private noncomputable def box489 : List (Fin 29) := [2,7,12,16,18,23,24]
private noncomputable def box490 : List (Fin 29) := [5,8,10,14,17,19,23]
private noncomputable def box491 : List (Fin 29) := [2,7,10,13,16,22,27]
private noncomputable def box492 : List (Fin 29) := [6,7,9,13,17,19,25]
private noncomputable def box493 : List (Fin 29) := [4,6,9,13,17,22,25]
private noncomputable def box494 : List (Fin 29) := [2,8,10,16,19,22,24]
private noncomputable def box495 : List (Fin 29) := [1,8,14,16,19,22,25]
private noncomputable def box496 : List (Fin 29) := [4,7,10,15,18,19,24]
private noncomputable def box497 : List (Fin 29) := [1,8,13,16,19,21,26]
private noncomputable def box498 : List (Fin 29) := [1,6,10,15,21,23,27]
private noncomputable def box499 : List (Fin 29) := [2,7,8,14,18,23,27]
private noncomputable def box500 : List (Fin 29) := [5,8,9,13,16,21,24]
private noncomputable def box501 : List (Fin 29) := [1,7,10,13,21,23,27]
private noncomputable def box502 : List (Fin 29) := [2,9,13,15,17,21,24]
private noncomputable def box503 : List (Fin 29) := [2,8,12,16,17,22,24]
private noncomputable def box504 : List (Fin 29) := [2,8,12,14,18,22,24]
private noncomputable def box505 : List (Fin 29) := [1,8,10,15,17,24,27]
private noncomputable def box506 : List (Fin 29) := [2,6,13,16,19,23,24]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(8120,box485),(464,box486),(638,box487),(2204,box488),(464,box489),(3654,box15),(145,box490),(696,box491),(29,box492),(3741,box493),(174,box494),(2146,box495),(3712,box496),(696,box497),(928,box498),(1450,box499),(551,box500),(1769,box501),(116,box502),(1073,box503),(725,box504),(58,box505),(1218,box506)] [(696,box6),(435,box35)] 8120
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box507 : List (Fin 29) := [2,6,8,14,16,18,26]
private noncomputable def pos87 := box507 :: pos85
private noncomputable def neg87 := box507 :: neg0
private noncomputable def mask87 := fullMask 1 box507 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box507 ||| a) eq85
private noncomputable def box508 : List (Fin 29) := [1,3,13,19,21,23,28]
private noncomputable def box509 : List (Fin 29) := [3,6,10,13,19,21,25]
private noncomputable def box510 : List (Fin 29) := [4,7,10,13,17,22,23]
private noncomputable def box511 : List (Fin 29) := [4,7,12,13,17,20,23]
private noncomputable def box512 : List (Fin 29) := [1,4,12,16,21,25,27]
private noncomputable def box513 : List (Fin 29) := [4,7,11,15,17,19,23]
private noncomputable def box514 : List (Fin 29) := [3,5,11,14,19,22,25]
private noncomputable def box515 : List (Fin 29) := [3,7,10,13,18,22,24]
private noncomputable def box516 : List (Fin 29) := [2,4,11,15,21,23,27]
private noncomputable def box517 : List (Fin 29) := [1,3,12,19,23,25,27]
private noncomputable def box518 : List (Fin 29) := [1,7,11,15,17,23,27]
private noncomputable def box519 : List (Fin 29) := [1,4,9,13,22,25,28]
private noncomputable def box520 : List (Fin 29) := [1,7,12,15,20,22,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(58,box15),(145,box14),(174,box507),(29,box508),(29,box509),(29,box510),(29,box511),(58,box512),(29,box513),(58,box514),(58,box515),(29,box516),(29,box517),(29,box518),(29,box519),(29,box520)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box521 : List (Fin 29) := [4,7,9,13,16,19,23]
private noncomputable def pos89 := box521 :: pos87
private noncomputable def neg89 := box521 :: neg0
private noncomputable def mask89 := fullMask 1 box521 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box521 ||| a) eq87
private noncomputable def box522 : List (Fin 29) := [2,6,11,14,18,23,25]
private noncomputable def box523 : List (Fin 29) := [1,4,11,14,21,26,27]
private noncomputable def box524 : List (Fin 29) := [1,3,8,16,21,25,28]
private noncomputable def box525 : List (Fin 29) := [2,6,10,15,18,22,26]
private noncomputable def box526 : List (Fin 29) := [2,6,12,15,17,21,26]
private noncomputable def box527 : List (Fin 29) := [2,5,11,15,17,22,27]
private noncomputable def box528 : List (Fin 29) := [1,6,11,15,19,22,27]
private noncomputable def box529 : List (Fin 29) := [1,3,11,14,19,26,28]
private noncomputable def box530 : List (Fin 29) := [1,3,12,18,22,25,27]
private noncomputable def box531 : List (Fin 29) := [3,5,10,13,18,22,26]
private noncomputable def box532 : List (Fin 29) := [1,8,13,15,18,22,25]
private noncomputable def box533 : List (Fin 29) := [2,7,11,15,18,22,24]
private noncomputable def box534 : List (Fin 29) := [3,6,11,14,17,20,25]
private noncomputable def box535 : List (Fin 29) := [1,3,14,16,22,25,27]
private noncomputable def box536 : List (Fin 29) := [3,6,11,15,17,19,26]
private noncomputable def box537 : List (Fin 29) := [3,6,10,15,18,21,24]
private noncomputable def box538 : List (Fin 29) := [2,7,11,14,18,20,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(116,box15),(116,box522),(493,box14),(493,box521),(116,box523),(58,box524),(29,box525),(290,box526),(58,box527),(29,box528),(58,box529),(203,box530),(58,box531),(58,box532),(87,box533),(87,box534),(87,box535),(29,box536),(29,box537),(29,box538)] [] 609
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box539 : List (Fin 29) := [1,7,12,16,19,20,24]
private noncomputable def box540 : List (Fin 29) := [1,7,12,15,16,19,27]
private noncomputable def box541 : List (Fin 29) := [1,7,12,14,17,21,25]
private noncomputable def box542 : List (Fin 29) := [1,7,12,13,17,22,25]
private noncomputable def box543 : List (Fin 29) := [1,7,11,15,17,23,24]
private noncomputable def box544 : List (Fin 29) := [1,8,9,11,19,23,26]
private noncomputable def box545 : List (Fin 29) := [2,3,5,19,21,25,27]
private noncomputable def box546 : List (Fin 29) := [2,3,6,14,21,22,28]
private noncomputable def box547 : List (Fin 29) := [6,9,10,13,16,17,22]
private noncomputable def box548 : List (Fin 29) := [0,9,10,15,17,24,27]
private noncomputable def box549 : List (Fin 29) := [5,9,10,14,15,18,22]
private noncomputable def box550 : List (Fin 29) := [4,6,8,11,14,23,26]
private noncomputable def box551 : List (Fin 29) := [2,4,8,16,20,23,26]
private noncomputable def box552 : List (Fin 29) := [3,4,13,16,18,20,25]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(145,box539),(232,box540),(58,box541),(116,box542),(58,box543),(87,box544),(145,box545),(232,box546),(145,box547),(377,box14),(232,box548),(87,box549),(232,box550),(145,box551),(232,box552)] [] 609
private theorem checked91 : leaf91.checkCount tally 6 376740 mask89 pos89 neg0 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq89 checked91
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box521 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box507 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box485 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box468 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box456 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box447 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box431 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box428 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box415 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box408 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box402 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box388 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box376 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box368 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box363 (by decide) ok63 ok62
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box35 (by decide) ok61 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box22 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box16 (by decide) ok3 ok2
private noncomputable def box553 : List (Fin 29) := [1,4,7,11,17,19,27]
private noncomputable def pos92 := box553 :: pos0
private noncomputable def neg92 := box553 :: seedNeg
private noncomputable def mask92 := fullMask 1 box553 ||| mask0
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box553 ||| a) eq0
private noncomputable def box554 : List (Fin 29) := [2,9,12,15,18,22,26]
private noncomputable def box555 : List (Fin 29) := [3,8,11,14,18,22,25]
private noncomputable def box556 : List (Fin 29) := [2,10,13,16,18,23,25]
private noncomputable def box557 : List (Fin 29) := [3,6,14,16,18,22,25]
private noncomputable def box558 : List (Fin 29) := [3,8,12,13,16,23,26]
private noncomputable def box559 : List (Fin 29) := [6,9,13,14,18,21,23]
private noncomputable def box560 : List (Fin 29) := [3,9,12,15,16,21,26]
private noncomputable def box561 : List (Fin 29) := [2,9,14,15,20,22,25]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(203,box14),(203,box553),(29,box554),(29,box555),(29,box556),(87,box557),(87,box63),(58,box558),(29,box559),(29,box560),(58,box561)] [] 203
private theorem checked93 : leaf93.checkCount tally 6 376740 mask0 pos0 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos0 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq0 checked93
private noncomputable def box562 : List (Fin 29) := [2,4,7,13,17,18,23]
private noncomputable def pos94 := box562 :: pos92
private noncomputable def neg94 := box562 :: seedNeg
private noncomputable def mask94 := fullMask 1 box562 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box562 ||| a) eq92
private noncomputable def box563 : List (Fin 29) := [1,7,11,15,22,26,27]
private noncomputable def box564 : List (Fin 29) := [1,7,11,16,21,25,27]
private noncomputable def box565 : List (Fin 29) := [6,10,11,13,15,20,26]
private noncomputable def box566 : List (Fin 29) := [3,8,11,14,16,22,26]
private noncomputable def box567 : List (Fin 29) := [1,10,14,19,20,22,27]
private noncomputable def box568 : List (Fin 29) := [8,11,13,16,18,21,22]
private noncomputable def box569 : List (Fin 29) := [1,6,14,16,21,25,27]
private noncomputable def box570 : List (Fin 29) := [1,6,11,16,22,26,27]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(232,box563),(116,box564),(609,box14),(957,box562),(58,box565),(261,box566),(58,box567),(29,box568),(174,box569),(29,box570)] [] 609
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box571 : List (Fin 29) := [1,7,12,13,16,18,22]
private noncomputable def pos96 := box571 :: pos94
private noncomputable def neg96 := box571 :: seedNeg
private noncomputable def mask96 := fullMask 1 box571 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box571 ||| a) eq94
private noncomputable def box572 : List (Fin 29) := [3,6,9,17,21,23,25]
private noncomputable def box573 : List (Fin 29) := [3,4,11,15,20,24,27]
private noncomputable def box574 : List (Fin 29) := [3,4,11,14,20,25,27]
private noncomputable def box575 : List (Fin 29) := [2,4,11,16,20,26,27]
private noncomputable def box576 : List (Fin 29) := [3,6,10,15,17,23,26]
private noncomputable def box577 : List (Fin 29) := [2,4,9,19,21,26,27]
private noncomputable def box578 : List (Fin 29) := [2,6,12,15,18,25,26]
private noncomputable def box579 : List (Fin 29) := [4,6,9,15,19,23,25]
private noncomputable def box580 : List (Fin 29) := [2,6,9,15,19,24,27]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(203,box14),(29,box572),(261,box571),(29,box573),(58,box574),(29,box575),(87,box576),(58,box577),(29,box578),(29,box579),(29,box580)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box581 : List (Fin 29) := [0,3,9,14,17,25,28]
private noncomputable def pos98 := box581 :: pos96
private noncomputable def neg98 := box581 :: seedNeg
private noncomputable def mask98 := fullMask 1 box581 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box581 ||| a) eq96
private noncomputable def box582 : List (Fin 29) := [1,2,10,16,19,21,26]
private noncomputable def pos99 := box582 :: pos96
private noncomputable def neg99 := box582 :: neg98
private noncomputable def mask99 := fullMask 1 box582 ||| mask96
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box582 ||| a) eq96
private noncomputable def box583 : List (Fin 29) := [4,6,12,15,20,22,24]
private noncomputable def box584 : List (Fin 29) := [5,7,11,12,18,22,25]
private noncomputable def box585 : List (Fin 29) := [4,7,9,13,19,23,25]
private noncomputable def box586 : List (Fin 29) := [4,7,9,15,18,22,25]
private noncomputable def box587 : List (Fin 29) := [3,7,8,13,18,23,27]
private noncomputable def box588 : List (Fin 29) := [4,6,9,13,17,22,27]
private noncomputable def box589 : List (Fin 29) := [4,6,11,13,15,23,27]
private noncomputable def box590 : List (Fin 29) := [6,8,12,14,18,22,23]
private noncomputable def box591 : List (Fin 29) := [6,9,12,15,17,22,23]
private noncomputable def box592 : List (Fin 29) := [5,9,11,14,18,20,24]
private noncomputable def box593 : List (Fin 29) := [5,7,12,14,17,22,24]
private noncomputable def box594 : List (Fin 29) := [4,8,12,14,17,20,25]
private noncomputable def box595 : List (Fin 29) := [3,6,11,15,18,20,27]
private noncomputable def box596 : List (Fin 29) := [5,6,11,13,18,22,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(203,box581),(58,box583),(406,box582),(203,box14),(29,box584),(29,box585),(87,box586),(145,box587),(29,box588),(174,box589),(29,box590),(29,box591),(29,box592),(116,box593),(29,box594),(58,box595),(29,box596)] [] 406
private theorem checked100 : leaf100.checkCount tally 6 376740 mask96 pos96 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos96 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq96 checked100
private noncomputable def box597 : List (Fin 29) := [4,6,8,11,13,15,20]
private noncomputable def pos101 := box597 :: pos99
private noncomputable def neg101 := box597 :: neg98
private noncomputable def mask101 := fullMask 1 box597 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box597 ||| a) eq99
private noncomputable def box598 : List (Fin 29) := [1,9,15,19,21,23,26]
private noncomputable def box599 : List (Fin 29) := [1,7,16,17,19,24,27]
private noncomputable def box600 : List (Fin 29) := [1,7,12,16,22,24,27]
private noncomputable def box601 : List (Fin 29) := [1,7,10,19,23,24,27]
private noncomputable def box602 : List (Fin 29) := [2,5,10,18,22,24,26]
private noncomputable def box603 : List (Fin 29) := [2,5,11,20,22,23,26]
private noncomputable def box604 : List (Fin 29) := [2,5,12,16,21,22,27]
private noncomputable def box605 : List (Fin 29) := [2,7,12,14,19,23,26]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(203,box581),(232,box597),(58,box598),(58,box599),(29,box600),(58,box601),(58,box602),(58,box603),(58,box604),(29,box605)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box606 : List (Fin 29) := [1,2,8,12,20,23,27]
private noncomputable def pos103 := box606 :: pos101
private noncomputable def neg103 := box606 :: neg98
private noncomputable def mask103 := fullMask 1 box606 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box606 ||| a) eq101
private noncomputable def box607 : List (Fin 29) := [4,6,11,16,19,22,24]
private noncomputable def box608 : List (Fin 29) := [5,6,11,12,19,21,26]
private noncomputable def box609 : List (Fin 29) := [4,7,9,13,18,21,26]
private noncomputable def box610 : List (Fin 29) := [4,7,10,13,16,22,26]
private noncomputable def box611 : List (Fin 29) := [5,9,13,15,18,19,24]
private noncomputable def box612 : List (Fin 29) := [7,10,13,16,18,21,22]
private noncomputable def box613 : List (Fin 29) := [5,7,9,15,16,21,26]
private noncomputable def box614 : List (Fin 29) := [5,9,11,15,16,21,24]
private noncomputable def box615 : List (Fin 29) := [5,7,11,13,18,22,24]
private noncomputable def box616 : List (Fin 29) := [4,6,10,14,18,21,26]
private noncomputable def box617 : List (Fin 29) := [5,7,11,15,17,19,26]
private noncomputable def box618 : List (Fin 29) := [5,6,13,15,19,21,24]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(406,box581),(174,box607),(29,box608),(406,box606),(29,box609),(87,box610),(29,box611),(58,box612),(58,box613),(29,box614),(87,box615),(116,box616),(87,box617),(87,box618)] [] 406
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box619 : List (Fin 29) := [1,5,7,12,18,22,26]
private noncomputable def pos105 := box619 :: pos103
private noncomputable def neg105 := box619 :: neg98
private noncomputable def mask105 : Nat := unionDigits% 29 1 1 seedMask [0,9,12,14,17,21,27] [1,4,7,11,17,19,27] [2,4,7,13,17,18,23] [1,7,12,13,16,18,22] [1,2,10,16,19,21,26] [4,6,8,11,13,15,20] [1,2,8,12,20,23,27] [1,5,7,12,18,22,26]
private theorem cached105 : fullMask 1 box619 ||| mask103 = mask105 := by decide +kernel
private theorem eq105 : fullUnion 1 pos105 = mask105 := (congrArg (fun a => fullMask 1 box619 ||| a) eq103).trans cached105
private noncomputable def box620 : List (Fin 29) := [2,6,12,16,19,21,27]
private noncomputable def box621 : List (Fin 29) := [6,9,10,15,16,21,24]
private noncomputable def box622 : List (Fin 29) := [2,4,13,15,21,24,27]
private noncomputable def box623 : List (Fin 29) := [2,10,13,15,21,23,24]
private noncomputable def box624 : List (Fin 29) := [4,8,11,16,20,21,23]
private noncomputable def box625 : List (Fin 29) := [4,8,10,14,15,20,27]
private noncomputable def box626 : List (Fin 29) := [4,8,11,15,19,20,24]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(203,box581),(29,box620),(319,box619),(58,box621),(29,box622),(29,box623),(58,box624),(29,box625),(87,box626)] [] 203
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box627 : List (Fin 29) := [2,6,8,12,16,20,23]
private noncomputable def pos107 := box627 :: pos105
private noncomputable def neg107 := box627 :: neg98
private noncomputable def mask107 := fullMask 1 box627 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box627 ||| a) eq105
private noncomputable def box628 : List (Fin 29) := [1,5,10,19,22,26,27]
private noncomputable def box629 : List (Fin 29) := [1,11,14,17,19,22,27]
private noncomputable def box630 : List (Fin 29) := [4,5,11,14,18,22,26]
private noncomputable def box631 : List (Fin 29) := [3,5,11,15,19,22,26]
private noncomputable def box632 : List (Fin 29) := [1,7,13,15,19,26,27]
private noncomputable def box633 : List (Fin 29) := [1,8,11,15,22,24,27]
private noncomputable def box634 : List (Fin 29) := [1,5,13,18,21,25,27]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(174,box581),(29,box14),(348,box627),(58,box628),(29,box629),(29,box630),(58,box631),(58,box632),(29,box633),(29,box634)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box635 : List (Fin 29) := [2,5,7,11,13,20,26]
private noncomputable def pos109 := box635 :: pos107
private noncomputable def neg109 := box635 :: neg98
private noncomputable def mask109 := fullMask 1 box635 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box635 ||| a) eq107
private noncomputable def box636 : List (Fin 29) := [1,6,12,19,22,23,27]
private noncomputable def box637 : List (Fin 29) := [1,9,14,15,19,23,27]
private noncomputable def box638 : List (Fin 29) := [1,9,13,16,18,24,27]
private noncomputable def box639 : List (Fin 29) := [1,8,15,18,19,22,27]
private noncomputable def box640 : List (Fin 29) := [1,10,14,19,22,23,25]
private noncomputable def box641 : List (Fin 29) := [4,6,10,16,19,22,24]
private noncomputable def box642 : List (Fin 29) := [4,7,11,15,18,21,24]
private noncomputable def box643 : List (Fin 29) := [4,8,12,16,18,21,23]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(58,box636),(174,box581),(232,box635),(29,box637),(58,box638),(29,box639),(29,box640),(87,box641),(29,box642),(87,box643),(29,box14)] [] 203
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box644 : List (Fin 29) := [1,4,7,13,16,23,27]
private noncomputable def pos111 := box644 :: pos109
private noncomputable def neg111 := box644 :: neg98
private noncomputable def mask111 := fullMask 1 box644 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box644 ||| a) eq109
private noncomputable def box645 : List (Fin 29) := [3,8,12,15,17,20,25]
private noncomputable def box646 : List (Fin 29) := [2,6,14,15,19,22,26]
private noncomputable def box647 : List (Fin 29) := [6,9,11,16,18,21,22]
private noncomputable def box648 : List (Fin 29) := [3,8,11,14,17,21,25]
private noncomputable def box649 : List (Fin 29) := [3,6,11,14,18,21,26]
private noncomputable def box650 : List (Fin 29) := [5,7,12,17,18,19,24]
private noncomputable def box651 : List (Fin 29) := [2,9,12,16,18,22,25]
private noncomputable def box652 : List (Fin 29) := [2,8,12,15,19,21,26]
private noncomputable def box653 : List (Fin 29) := [2,10,11,15,19,22,25]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(29,box581),(203,box644),(29,box645),(58,box646),(174,box14),(29,box647),(29,box648),(116,box649),(29,box650),(58,box651),(29,box652),(58,box653)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box654 : List (Fin 29) := [0,1,5,11,18,27,28]
private noncomputable def pos113 := box654 :: pos111
private noncomputable def neg113 := box654 :: neg98
private noncomputable def mask113 := fullMask 1 box654 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box654 ||| a) eq111
private noncomputable def box655 : List (Fin 29) := [3,8,12,16,17,21,24]
private noncomputable def box656 : List (Fin 29) := [5,7,9,13,16,21,26]
private noncomputable def box657 : List (Fin 29) := [4,8,13,15,17,21,23]
private noncomputable def box658 : List (Fin 29) := [3,7,11,14,19,22,24]
private noncomputable def box659 : List (Fin 29) := [2,9,13,14,17,22,26]
private noncomputable def box660 : List (Fin 29) := [2,6,10,15,20,23,26]
private noncomputable def box661 : List (Fin 29) := [4,6,9,15,19,21,25]
private noncomputable def box662 : List (Fin 29) := [4,8,10,13,16,20,26]
private noncomputable def box663 : List (Fin 29) := [3,8,10,14,19,22,24]
private noncomputable def box664 : List (Fin 29) := [4,9,11,13,16,20,25]
private noncomputable def box665 : List (Fin 29) := [2,8,13,16,19,21,25]
private noncomputable def box666 : List (Fin 29) := [4,7,9,14,17,22,25]
private noncomputable def box667 : List (Fin 29) := [4,7,9,13,17,23,25]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(145,box655),(406,box654),(58,box656),(58,box657),(174,box658),(29,box659),(290,box660),(58,box661),(29,box662),(87,box663),(87,box664),(87,box665),(116,box666),(58,box667)] [] 406
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box668 : List (Fin 29) := [4,5,7,10,15,19,24]
private noncomputable def pos115 := box668 :: pos113
private noncomputable def neg115 := box668 :: neg98
private noncomputable def mask115 := fullMask 1 box668 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box668 ||| a) eq113
private noncomputable def box669 : List (Fin 29) := [1,8,11,18,21,22,27]
private noncomputable def box670 : List (Fin 29) := [1,8,13,16,20,22,27]
private noncomputable def box671 : List (Fin 29) := [2,8,12,18,19,20,26]
private noncomputable def box672 : List (Fin 29) := [2,6,11,16,18,23,26]
private noncomputable def box673 : List (Fin 29) := [6,8,12,13,18,20,23]
private noncomputable def box674 : List (Fin 29) := [2,6,11,13,21,22,27]
private noncomputable def box675 : List (Fin 29) := [1,8,13,18,20,23,26]
private noncomputable def box676 : List (Fin 29) := [1,10,12,16,21,23,26]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(203,box581),(203,box668),(58,box669),(58,box670),(29,box671),(87,box672),(29,box673),(87,box674),(29,box675),(58,box676)] [] 203
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box677 : List (Fin 29) := [1,4,11,15,16,21,27]
private noncomputable def pos117 := box677 :: pos115
private noncomputable def neg117 := box677 :: neg98
private noncomputable def mask117 := fullMask 1 box677 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box677 ||| a) eq115
private noncomputable def box678 : List (Fin 29) := [6,7,12,14,18,19,24]
private noncomputable def box679 : List (Fin 29) := [5,9,11,13,19,20,23]
private noncomputable def box680 : List (Fin 29) := [3,7,9,12,18,23,26]
private noncomputable def box681 : List (Fin 29) := [6,8,11,13,19,20,23]
private noncomputable def box682 : List (Fin 29) := [5,6,9,13,18,22,25]
private noncomputable def box683 : List (Fin 29) := [2,6,12,17,19,22,25]
private noncomputable def box684 : List (Fin 29) := [3,7,9,14,18,22,25]
private noncomputable def box685 : List (Fin 29) := [2,7,11,14,17,23,26]
private noncomputable def box686 : List (Fin 29) := [2,6,10,14,20,23,26]
private noncomputable def box687 : List (Fin 29) := [2,8,13,17,18,22,24]
private noncomputable def box688 : List (Fin 29) := [6,8,12,13,17,19,24]
private noncomputable def box689 : List (Fin 29) := [3,6,10,13,19,21,26]
private noncomputable def box690 : List (Fin 29) := [3,5,9,14,19,23,26]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(87,box581),(406,box677),(319,box14),(29,box678),(29,box679),(145,box680),(29,box681),(29,box682),(203,box683),(87,box684),(145,box685),(29,box686),(29,box687),(29,box688),(58,box689),(29,box690)] [] 406
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box691 : List (Fin 29) := [2,4,6,13,17,21,27]
private noncomputable def pos119 := box691 :: pos117
private noncomputable def neg119 := box691 :: neg98
private noncomputable def mask119 := fullMask 1 box691 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box691 ||| a) eq117
private noncomputable def box692 : List (Fin 29) := [1,10,12,16,20,24,25]
private noncomputable def box693 : List (Fin 29) := [1,10,11,16,20,23,26]
private noncomputable def box694 : List (Fin 29) := [1,7,12,15,22,24,26]
private noncomputable def box695 : List (Fin 29) := [5,7,9,12,16,23,25]
private noncomputable def box696 : List (Fin 29) := [5,7,11,12,15,22,25]
private noncomputable def box697 : List (Fin 29) := [5,8,11,14,16,19,24]
private noncomputable def box698 : List (Fin 29) := [3,7,10,15,18,20,25]
private noncomputable def box699 : List (Fin 29) := [3,7,10,12,19,22,25]
private noncomputable def box700 : List (Fin 29) := [6,9,11,15,16,19,23]
private noncomputable def box701 : List (Fin 29) := [1,8,14,16,19,23,26]
private noncomputable def box702 : List (Fin 29) := [5,9,11,14,16,20,23]
private noncomputable def box703 : List (Fin 29) := [3,9,11,15,18,21,23]
private noncomputable def box704 : List (Fin 29) := [1,11,12,18,19,22,26]
private noncomputable def box705 : List (Fin 29) := [3,8,11,15,18,22,23]
private noncomputable def box706 : List (Fin 29) := [3,7,10,12,16,23,26]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(290,box581),(609,box691),(29,box692),(29,box693),(203,box694),(29,box695),(58,box696),(319,box14),(58,box697),(87,box698),(116,box699),(87,box700),(203,box701),(145,box702),(58,box703),(145,box704),(29,box705),(29,box706)] [] 609
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box707 : List (Fin 29) := [4,6,8,12,16,19,23]
private noncomputable def pos121 := box707 :: pos119
private noncomputable def neg121 := box707 :: neg98
private noncomputable def mask121 : Nat := unionDigits% 29 1 1 mask105 [2,6,8,12,16,20,23] [2,5,7,11,13,20,26] [1,4,7,13,16,23,27] [0,1,5,11,18,27,28] [4,5,7,10,15,19,24] [1,4,11,15,16,21,27] [2,4,6,13,17,21,27] [4,6,8,12,16,19,23]
private theorem cached121 : fullMask 1 box707 ||| mask119 = mask121 := by decide +kernel
private theorem eq121 : fullUnion 1 pos121 = mask121 := (congrArg (fun a => fullMask 1 box707 ||| a) eq119).trans cached121
private noncomputable def box708 : List (Fin 29) := [2,4,13,17,20,22,27]
private noncomputable def box709 : List (Fin 29) := [1,8,10,17,20,22,27]
private noncomputable def box710 : List (Fin 29) := [1,7,11,13,21,24,27]
private noncomputable def box711 : List (Fin 29) := [2,10,11,15,20,21,24]
private noncomputable def box712 : List (Fin 29) := [1,10,12,15,20,22,26]
private noncomputable def box713 : List (Fin 29) := [1,5,14,18,21,24,26]
private noncomputable def box714 : List (Fin 29) := [2,7,10,18,20,21,25]
private noncomputable def box715 : List (Fin 29) := [2,10,11,13,18,20,27]
private noncomputable def box716 : List (Fin 29) := [2,5,11,15,19,22,27]
private noncomputable def box717 : List (Fin 29) := [3,5,10,14,18,22,26]
private noncomputable def box718 : List (Fin 29) := [2,5,10,15,20,22,27]
private noncomputable def box719 : List (Fin 29) := [2,5,13,18,20,22,25]
private noncomputable def box720 : List (Fin 29) := [3,7,11,13,18,20,25]
private noncomputable def box721 : List (Fin 29) := [2,5,12,13,20,24,26]
private noncomputable def box722 : List (Fin 29) := [1,7,10,16,21,24,26]
private noncomputable def box723 : List (Fin 29) := [2,6,11,15,18,22,26]
private noncomputable def box724 : List (Fin 29) := [1,10,13,17,20,21,26]
private noncomputable def box725 : List (Fin 29) := [2,7,10,13,18,23,26]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(203,box708),(1711,box14),(8845,box581),(261,box709),(10295,box707),(5481,box710),(58,box711),(638,box712),(2668,box713),(841,box714),(812,box715),(783,box716),(1450,box717),(3016,box718),(551,box719),(319,box720),(377,box721),(261,box722),(3654,box723),(1247,box724),(261,box725)] [] 10556
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box726 : List (Fin 29) := [4,5,8,12,15,21,26]
private noncomputable def pos123 := box726 :: pos121
private noncomputable def neg123 := box726 :: neg98
private noncomputable def mask123 := fullMask 1 box726 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box726 ||| a) eq121
private noncomputable def box727 : List (Fin 29) := [1,7,11,13,19,24,27]
private noncomputable def box728 : List (Fin 29) := [2,7,11,16,18,22,24]
private noncomputable def box729 : List (Fin 29) := [2,6,10,13,20,22,26]
private noncomputable def box730 : List (Fin 29) := [4,8,12,13,18,20,23]
private noncomputable def box731 : List (Fin 29) := [3,7,10,13,20,21,24]
private noncomputable def box732 : List (Fin 29) := [3,8,11,15,19,20,23]
private noncomputable def box733 : List (Fin 29) := [2,6,10,14,19,23,25]
private noncomputable def box734 : List (Fin 29) := [1,6,10,16,20,23,27]
private noncomputable def box735 : List (Fin 29) := [2,7,11,13,19,21,26]
private noncomputable def box736 : List (Fin 29) := [2,10,13,17,19,20,23]
private noncomputable def box737 : List (Fin 29) := [1,6,12,18,19,22,27]
private noncomputable def box738 : List (Fin 29) := [1,6,13,15,19,23,27]
private noncomputable def box739 : List (Fin 29) := [4,7,11,13,18,22,23]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(348,box581),(58,box14),(87,box727),(232,box728),(29,box729),(29,box730),(348,box726),(29,box731),(29,box732),(58,box733),(174,box734),(29,box735),(58,box736),(116,box737),(29,box738),(29,box739)] [] 406
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box740 : List (Fin 29) := [1,5,10,11,22,26,27]
private noncomputable def box741 : List (Fin 29) := [3,8,9,10,17,24,26]
private noncomputable def box742 : List (Fin 29) := [2,4,9,16,18,25,26]
private noncomputable def box743 : List (Fin 29) := [2,7,12,15,17,19,26]
private noncomputable def box744 : List (Fin 29) := [3,6,9,11,16,23,27]
private noncomputable def box745 : List (Fin 29) := [1,6,12,15,20,24,25]
private noncomputable def box746 : List (Fin 29) := [1,6,11,13,21,24,26]
private noncomputable def box747 : List (Fin 29) := [1,4,10,16,19,25,27]
private noncomputable def box748 : List (Fin 29) := [1,4,7,19,21,25,27]
private noncomputable def box749 : List (Fin 29) := [1,4,7,16,23,25,27]
private noncomputable def box750 : List (Fin 29) := [4,7,10,13,16,19,25]
private noncomputable def box751 : List (Fin 29) := [3,8,11,14,18,19,23]
private noncomputable def box752 : List (Fin 29) := [2,5,11,15,18,23,25]
private noncomputable def box753 : List (Fin 29) := [3,6,13,15,18,20,23]
private noncomputable def box754 : List (Fin 29) := [5,8,11,13,17,18,23]
private noncomputable def box755 : List (Fin 29) := [2,7,12,14,17,22,24]
private noncomputable def box756 : List (Fin 29) := [1,5,12,16,21,22,27]
private noncomputable def box757 : List (Fin 29) := [1,7,12,16,18,21,27]
private noncomputable def box758 : List (Fin 29) := [2,4,12,15,20,22,26]
private noncomputable def box759 : List (Fin 29) := [4,6,11,15,17,21,23]
private noncomputable def box760 : List (Fin 29) := [2,6,9,13,19,22,26]
private noncomputable def box761 : List (Fin 29) := [1,4,8,15,21,26,27]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(10846,box740),(71427,box14),(2784,box741),(319,box742),(56666,box581),(12093,box743),(18299,box744),(696,box745),(17603,box746),(7511,box747),(1740,box748),(1102,box749),(38338,box750),(35844,box751),(21721,box752),(30160,box753),(812,box754),(35583,box755),(23287,box756),(39237,box757),(17197,box758),(20155,box759),(41180,box760),(26071,box761)] [] 128093
private theorem checked125 : leaf125.checkCount tally 6 376740 mask123 pos123 neg98 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq123 checked125
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg98 := SignCertificate.splitExcludes box726 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg98 := SignCertificate.splitExcludes box707 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg98 := SignCertificate.splitExcludes box691 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg98 := SignCertificate.splitExcludes box677 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg98 := SignCertificate.splitExcludes box668 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg98 := SignCertificate.splitExcludes box654 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg98 := SignCertificate.splitExcludes box644 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg98 := SignCertificate.splitExcludes box635 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg98 := SignCertificate.splitExcludes box627 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg98 := SignCertificate.splitExcludes box619 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg98 := SignCertificate.splitExcludes box606 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg98 := SignCertificate.splitExcludes box597 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.splitExcludes box582 (by decide) ok101 ok100
private noncomputable def box762 : List (Fin 29) := [1,2,12,17,18,22,25]
private noncomputable def pos126 := box762 :: pos98
private noncomputable def neg126 := box762 :: seedNeg
private noncomputable def mask126 := fullMask 1 box762 ||| mask98
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box762 ||| a) eq98
private noncomputable def box763 : List (Fin 29) := [3,7,10,14,17,20,27]
private noncomputable def box764 : List (Fin 29) := [3,6,11,13,16,22,27]
private noncomputable def box765 : List (Fin 29) := [4,6,11,15,16,21,26]
private noncomputable def box766 : List (Fin 29) := [4,7,11,13,16,21,26]
private noncomputable def box767 : List (Fin 29) := [4,7,11,15,16,19,27]
private noncomputable def box768 : List (Fin 29) := [4,7,11,14,15,22,26]
private noncomputable def box769 : List (Fin 29) := [3,6,7,15,21,23,27]
private noncomputable def box770 : List (Fin 29) := [3,8,12,14,15,21,27]
private noncomputable def box771 : List (Fin 29) := [7,9,13,15,16,21,23]
private noncomputable def box772 : List (Fin 29) := [6,7,9,13,15,21,27]
private noncomputable def box773 : List (Fin 29) := [3,6,12,14,15,23,27]
private noncomputable def box774 : List (Fin 29) := [3,6,9,14,19,22,26]
private noncomputable def box775 : List (Fin 29) := [4,6,9,12,16,23,27]
private noncomputable def box776 : List (Fin 29) := [4,9,13,14,20,21,23]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(1624,box14),(29,box763),(174,box764),(1624,box762),(116,box765),(551,box766),(696,box767),(58,box768),(58,box769),(290,box770),(58,box771),(174,box772),(174,box773),(899,box774),(29,box775),(174,box776)] [] 1624
private theorem checked127 : leaf127.checkCount tally 6 376740 mask98 pos98 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos98 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq98 checked127
private noncomputable def box777 : List (Fin 29) := [3,6,7,12,15,17,19]
private noncomputable def pos128 := box777 :: pos126
private noncomputable def neg128 := box777 :: seedNeg
private noncomputable def mask128 := fullMask 1 box777 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box777 ||| a) eq126
private noncomputable def box778 : List (Fin 29) := [2,7,11,14,19,23,26]
private noncomputable def box779 : List (Fin 29) := [1,10,13,18,21,23,26]
private noncomputable def box780 : List (Fin 29) := [1,4,14,18,23,26,27]
private noncomputable def box781 : List (Fin 29) := [1,9,13,18,20,22,27]
private noncomputable def box782 : List (Fin 29) := [2,9,11,17,18,23,25]
private noncomputable def box783 : List (Fin 29) := [2,4,11,14,22,25,27]
private noncomputable def box784 : List (Fin 29) := [1,9,13,16,20,25,26]
private noncomputable def box785 : List (Fin 29) := [1,11,15,16,21,23,26]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(29,box778),(203,box14),(232,box777),(29,box779),(58,box780),(29,box781),(29,box782),(29,box395),(116,box783),(29,box784),(58,box785)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box786 : List (Fin 29) := [3,4,9,13,16,17,23]
private noncomputable def pos130 := box786 :: pos128
private noncomputable def neg130 := box786 :: seedNeg
private noncomputable def mask130 : Nat := unionDigits% 29 1 1 seedMask [0,9,12,14,17,21,27] [1,4,7,11,17,19,27] [2,4,7,13,17,18,23] [1,7,12,13,16,18,22] [0,3,9,14,17,25,28] [1,2,12,17,18,22,25] [3,6,7,12,15,17,19] [3,4,9,13,16,17,23]
private theorem cached130 : fullMask 1 box786 ||| mask128 = mask130 := by decide +kernel
private theorem eq130 : fullUnion 1 pos130 = mask130 := (congrArg (fun a => fullMask 1 box786 ||| a) eq128).trans cached130
private noncomputable def box787 : List (Fin 29) := [2,10,11,15,17,22,26]
private noncomputable def box788 : List (Fin 29) := [2,7,12,14,19,22,26]
private noncomputable def box789 : List (Fin 29) := [1,10,15,18,21,22,26]
private noncomputable def box790 : List (Fin 29) := [1,6,15,18,21,25,26]
private noncomputable def box791 : List (Fin 29) := [1,6,14,16,19,25,27]
private noncomputable def box792 : List (Fin 29) := [1,7,11,15,20,25,27]
private noncomputable def box793 : List (Fin 29) := [1,7,12,14,21,25,27]
private noncomputable def box794 : List (Fin 29) := [2,6,12,15,19,21,27]
private noncomputable def box795 : List (Fin 29) := [1,6,11,15,22,25,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(203,box14),(232,box786),(29,box787),(116,box788),(29,box789),(29,box790),(29,box791),(58,box792),(29,box793),(58,box794),(29,box795)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box796 : List (Fin 29) := [1,6,9,13,16,21,25]
private noncomputable def pos132 := box796 :: pos130
private noncomputable def neg132 := box796 :: seedNeg
private noncomputable def mask132 := fullMask 1 box796 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box796 ||| a) eq130
private noncomputable def box797 : List (Fin 29) := [2,4,14,17,19,23,27]
private noncomputable def box798 : List (Fin 29) := [3,4,11,15,19,23,27]
private noncomputable def box799 : List (Fin 29) := [4,10,12,15,17,18,26]
private noncomputable def box800 : List (Fin 29) := [3,9,14,17,18,22,23]
private noncomputable def box801 : List (Fin 29) := [3,6,14,16,18,19,27]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(203,box14),(29,box797),(145,box798),(377,box796),(29,box799),(29,box800),(29,box801)] [] 203
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box802 : List (Fin 29) := [1,2,9,15,19,22,27]
private noncomputable def pos134 := box802 :: pos132
private noncomputable def neg134 := box802 :: seedNeg
private noncomputable def mask134 := fullMask 1 box802 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box802 ||| a) eq132
private noncomputable def box803 : List (Fin 29) := [3,7,12,13,17,23,25]
private noncomputable def box804 : List (Fin 29) := [4,6,11,14,16,21,26]
private noncomputable def box805 : List (Fin 29) := [4,8,14,16,18,20,23]
private noncomputable def box806 : List (Fin 29) := [3,11,13,17,18,21,23]
private noncomputable def box807 : List (Fin 29) := [4,9,12,15,17,18,26]
private noncomputable def box808 : List (Fin 29) := [5,7,13,16,17,18,26]
private noncomputable def box809 : List (Fin 29) := [3,5,13,17,18,23,25]
private noncomputable def box810 : List (Fin 29) := [3,7,12,14,18,21,25]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(406,box14),(406,box802),(261,box803),(261,box804),(29,box805),(29,box806),(58,box807),(58,box808),(29,box446),(58,box809),(87,box810)] [] 406
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box811 : List (Fin 29) := [1,4,13,15,18,21,25]
private noncomputable def pos136 := box811 :: pos134
private noncomputable def neg136 := box811 :: seedNeg
private noncomputable def mask136 := fullMask 1 box811 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box811 ||| a) eq134
private noncomputable def box812 : List (Fin 29) := [2,6,9,14,18,23,27]
private noncomputable def box813 : List (Fin 29) := [3,7,11,12,16,23,26]
private noncomputable def box814 : List (Fin 29) := [3,7,10,12,16,22,27]
private noncomputable def box815 : List (Fin 29) := [3,7,9,14,17,22,26]
private noncomputable def box816 : List (Fin 29) := [2,6,11,15,19,22,26]
private noncomputable def box817 : List (Fin 29) := [3,8,11,16,17,19,26]
private noncomputable def box818 : List (Fin 29) := [2,6,11,15,17,22,27]
private noncomputable def box819 : List (Fin 29) := [2,6,11,12,19,23,27]
private noncomputable def box820 : List (Fin 29) := [7,10,12,14,17,19,23]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(87,box812),(203,box14),(203,box811),(58,box813),(29,box814),(87,box815),(29,box816),(29,box817),(58,box818),(29,box819),(29,box820)] [] 203
private theorem checked137 : leaf137.checkCount tally 6 376740 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box821 : List (Fin 29) := [1,4,9,13,18,23,26]
private noncomputable def pos138 := box821 :: pos136
private noncomputable def neg138 := box821 :: seedNeg
private noncomputable def mask138 := fullMask 1 box821 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box821 ||| a) eq136
private noncomputable def box822 : List (Fin 29) := [2,7,11,15,17,21,27]
private noncomputable def box823 : List (Fin 29) := [2,6,12,14,17,22,27]
private noncomputable def box824 : List (Fin 29) := [3,7,11,15,16,19,27]
private noncomputable def box825 : List (Fin 29) := [3,10,12,15,17,19,25]
private noncomputable def box826 : List (Fin 29) := [2,6,13,16,21,22,25]
private noncomputable def box827 : List (Fin 29) := [7,10,12,15,16,21,22]
private noncomputable def box828 : List (Fin 29) := [3,7,12,14,17,21,25]
private noncomputable def box829 : List (Fin 29) := [3,5,12,16,19,22,25]
private noncomputable def box830 : List (Fin 29) := [2,6,11,15,19,21,27]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(203,box821),(203,box14),(29,box278),(29,box822),(58,box823),(87,box824),(29,box825),(58,box826),(29,box827),(58,box828),(29,box829),(29,box830)] [] 203
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box831 : List (Fin 29) := [3,4,7,9,14,17,27]
private noncomputable def pos140 := box831 :: pos138
private noncomputable def neg140 := box831 :: seedNeg
private noncomputable def mask140 := fullMask 1 box831 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box831 ||| a) eq138
private noncomputable def box832 : List (Fin 29) := [2,6,12,15,18,22,26]
private noncomputable def box833 : List (Fin 29) := [1,12,16,18,21,22,25]
private noncomputable def box834 : List (Fin 29) := [1,12,13,18,21,23,25]
private noncomputable def box835 : List (Fin 29) := [6,9,12,13,16,20,23]
private noncomputable def box836 : List (Fin 29) := [1,11,15,16,19,23,26]
private noncomputable def box837 : List (Fin 29) := [2,10,12,14,19,21,25]
private noncomputable def box838 : List (Fin 29) := [2,6,13,15,19,23,25]
private noncomputable def box839 : List (Fin 29) := [1,11,16,19,21,22,25]
private noncomputable def box840 : List (Fin 29) := [2,6,10,16,19,22,26]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(203,box831),(203,box14),(87,box832),(29,box833),(87,box834),(29,box835),(58,box836),(29,box837),(29,box838),(29,box839),(58,box840)] [] 203
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box841 : List (Fin 29) := [3,6,9,12,13,18,23]
private noncomputable def pos142 := box841 :: pos140
private noncomputable def neg142 := box841 :: seedNeg
private noncomputable def mask142 := fullMask 1 box841 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box841 ||| a) eq140
private noncomputable def box842 : List (Fin 29) := [1,4,14,17,21,26,27]
private noncomputable def box843 : List (Fin 29) := [2,7,13,15,17,21,26]
private noncomputable def box844 : List (Fin 29) := [1,10,14,16,21,22,26]
private noncomputable def box845 : List (Fin 29) := [2,7,11,16,18,22,25]
private noncomputable def box846 : List (Fin 29) := [2,7,15,16,17,22,25]
private noncomputable def box847 : List (Fin 29) := [1,9,13,16,19,22,27]
private noncomputable def box848 : List (Fin 29) := [2,4,12,15,19,24,27]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(232,box841),(203,box14),(145,box842),(29,box843),(29,box844),(116,box845),(29,box846),(29,box847),(29,box848)] [] 203
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box849 : List (Fin 29) := [2,4,9,14,16,19,26]
private noncomputable def pos144 := box849 :: pos142
private noncomputable def neg144 := box849 :: seedNeg
private noncomputable def mask144 := fullMask 1 box849 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box849 ||| a) eq142
private noncomputable def box850 : List (Fin 29) := [5,6,12,15,17,22,23]
private noncomputable def box851 : List (Fin 29) := [1,6,11,16,22,23,27]
private noncomputable def box852 : List (Fin 29) := [1,6,12,17,18,25,27]
private noncomputable def box853 : List (Fin 29) := [1,7,11,15,21,23,27]
private noncomputable def box854 : List (Fin 29) := [3,10,12,15,17,21,23]
private noncomputable def box855 : List (Fin 29) := [3,7,11,13,17,21,25]
private noncomputable def box856 : List (Fin 29) := [3,7,10,13,18,21,25]
private noncomputable def box857 : List (Fin 29) := [3,6,11,14,18,21,25]
private noncomputable def box858 : List (Fin 29) := [1,11,14,15,18,22,27]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(203,box849),(203,box14),(29,box850),(87,box851),(29,box852),(58,box853),(29,box854),(29,box855),(116,box856),(29,box857),(29,box858)] [] 203
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box859 : List (Fin 29) := [2,4,7,14,18,22,25]
private noncomputable def pos146 := box859 :: pos144
private noncomputable def neg146 := box859 :: seedNeg
private noncomputable def mask146 : Nat := unionDigits% 29 1 1 mask130 [1,6,9,13,16,21,25] [1,2,9,15,19,22,27] [1,4,13,15,18,21,25] [1,4,9,13,18,23,26] [3,4,7,9,14,17,27] [3,6,9,12,13,18,23] [2,4,9,14,16,19,26] [2,4,7,14,18,22,25]
private theorem cached146 : fullMask 1 box859 ||| mask144 = mask146 := by decide +kernel
private theorem eq146 : fullUnion 1 pos146 = mask146 := (congrArg (fun a => fullMask 1 box859 ||| a) eq144).trans cached146
private noncomputable def box860 : List (Fin 29) := [1,8,13,16,18,22,27]
private noncomputable def box861 : List (Fin 29) := [1,9,13,17,18,23,26]
private noncomputable def box862 : List (Fin 29) := [3,6,11,12,18,21,26]
private noncomputable def box863 : List (Fin 29) := [3,6,10,13,17,21,26]
private noncomputable def box864 : List (Fin 29) := [3,6,9,14,16,21,27]
private noncomputable def box865 : List (Fin 29) := [3,10,12,13,16,19,26]
private noncomputable def box866 : List (Fin 29) := [1,11,15,16,19,21,26]
private noncomputable def box867 : List (Fin 29) := [6,8,12,13,16,19,23]
private noncomputable def box868 : List (Fin 29) := [1,11,12,15,17,23,27]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(203,box14),(203,box859),(29,box860),(58,box861),(29,box862),(58,box863),(87,box864),(29,box865),(29,box866),(29,box867),(87,box868)] [] 203
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box869 : List (Fin 29) := [1,4,7,14,21,23,27]
private noncomputable def pos148 := box869 :: pos146
private noncomputable def neg148 := box869 :: seedNeg
private noncomputable def mask148 := fullMask 1 box869 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box869 ||| a) eq146
private noncomputable def box870 : List (Fin 29) := [2,9,12,16,17,19,26]
private noncomputable def box871 : List (Fin 29) := [3,6,10,12,17,22,26]
private noncomputable def box872 : List (Fin 29) := [2,6,12,17,18,22,25]
private noncomputable def box873 : List (Fin 29) := [2,11,13,15,18,19,25]
private noncomputable def box874 : List (Fin 29) := [6,8,13,15,16,18,22]
private noncomputable def box875 : List (Fin 29) := [3,6,9,15,16,22,26]
private noncomputable def box876 : List (Fin 29) := [3,10,13,15,16,18,25]
private noncomputable def box877 : List (Fin 29) := [3,8,12,13,17,19,25]
private noncomputable def box878 : List (Fin 29) := [2,6,10,16,18,22,26]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(203,box14),(203,box869),(58,box870),(58,box871),(29,box872),(87,box873),(29,box874),(58,box875),(29,box876),(58,box877),(29,box878)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box879 : List (Fin 29) := [1,3,12,16,19,25,27]
private noncomputable def pos150 := box879 :: pos148
private noncomputable def neg150 := box879 :: seedNeg
private noncomputable def mask150 := fullMask 1 box879 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box879 ||| a) eq148
private noncomputable def box880 : List (Fin 29) := [0,7,9,17,23,26,27]
private noncomputable def box881 : List (Fin 29) := [4,5,11,13,16,21,25]
private noncomputable def box882 : List (Fin 29) := [2,7,13,16,18,22,23]
private noncomputable def box883 : List (Fin 29) := [4,7,11,14,15,20,23]
private noncomputable def box884 : List (Fin 29) := [4,8,9,12,17,21,23]
private noncomputable def box885 : List (Fin 29) := [4,7,9,14,15,19,25]
private noncomputable def box886 : List (Fin 29) := [3,6,9,13,15,23,26]
private noncomputable def box887 : List (Fin 29) := [3,6,11,13,15,23,25]
private noncomputable def box888 : List (Fin 29) := [2,6,10,15,18,21,26]
private noncomputable def box889 : List (Fin 29) := [2,6,9,14,18,23,26]
private noncomputable def box890 : List (Fin 29) := [3,9,11,14,17,21,22]
private noncomputable def box891 : List (Fin 29) := [2,6,10,13,17,21,27]
private noncomputable def box892 : List (Fin 29) := [2,6,12,13,17,22,26]
private noncomputable def box893 : List (Fin 29) := [1,4,9,16,22,26,27]
private noncomputable def box894 : List (Fin 29) := [4,6,9,13,17,21,24]
private noncomputable def box895 : List (Fin 29) := [4,7,11,16,17,18,23]
private noncomputable def box896 : List (Fin 29) := [1,6,14,18,19,22,26]
private noncomputable def box897 : List (Fin 29) := [1,4,6,17,21,25,28]
private noncomputable def box898 : List (Fin 29) := [4,9,11,15,17,18,22]
private noncomputable def box899 : List (Fin 29) := [4,6,7,13,18,21,26]
private noncomputable def box900 : List (Fin 29) := [1,7,9,17,21,22,27]
private noncomputable def box901 : List (Fin 29) := [1,7,12,15,18,22,27]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(348,box880),(59334,box14),(348,box881),(8961,box882),(23722,box883),(4669,box884),(9831,box885),(1276,box886),(609,box887),(48546,box879),(11716,box888),(15573,box889),(9251,box890),(1305,box891),(22127,box892),(2262,box893),(348,box894),(4524,box895),(1305,box896),(348,box897),(8555,box898),(5075,box899),(3248,box900),(3973,box901)] [] 59682
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box902 : List (Fin 29) := [1,6,10,15,19,22,26]
private noncomputable def box903 : List (Fin 29) := [1,6,10,14,21,24,25]
private noncomputable def box904 : List (Fin 29) := [1,6,11,16,18,24,25]
private noncomputable def box905 : List (Fin 29) := [2,5,9,10,13,21,28]
private noncomputable def box906 : List (Fin 29) := [0,6,14,17,21,23,27]
private noncomputable def box907 : List (Fin 29) := [0,6,15,18,20,22,27]
private noncomputable def box908 : List (Fin 29) := [0,6,16,18,21,23,26]
private noncomputable def box909 : List (Fin 29) := [0,7,8,12,23,24,28]
private noncomputable def box910 : List (Fin 29) := [0,7,8,14,23,25,27]
private noncomputable def box911 : List (Fin 29) := [0,6,10,12,22,26,27]
private noncomputable def box912 : List (Fin 29) := [2,4,11,16,19,20,27]
private noncomputable def box913 : List (Fin 29) := [2,4,9,14,17,19,28]
private noncomputable def box914 : List (Fin 29) := [3,4,12,13,18,20,26]
private noncomputable def box915 : List (Fin 29) := [1,3,4,16,22,26,28]
private noncomputable def box916 : List (Fin 29) := [1,2,4,19,23,26,28]
private noncomputable def box917 : List (Fin 29) := [4,5,8,13,17,20,23]
private noncomputable def box918 : List (Fin 29) := [3,7,10,15,16,17,24]
private noncomputable def box919 : List (Fin 29) := [3,7,9,15,17,19,22]
private noncomputable def leaf152 : SignCertificate.Tree 29 := .leaf [(2117,box902),(1218,box903),(5075,box904),(7047,box905),(1972,box906),(2436,box907),(203,box908),(1276,box909),(1914,box910),(1740,box911),(1479,box912),(87,box913),(4350,box914),(203,box915),(928,box916),(2494,box917),(2581,box918),(2407,box919)] [] 9541
private theorem checked152 : leaf152.checkCount tally 6 376740 mask150 pos150 seedNeg := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf152 thresholdOK eq150 checked152
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box879 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.splitExcludes box869 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box859 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.splitExcludes box849 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box841 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box831 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box821 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos134 seedNeg := SignCertificate.splitExcludes box811 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box802 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box796 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box786 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box777 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box762 (by decide) ok128 ok127
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box581 (by decide) ok126 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 seedNeg := SignCertificate.splitExcludes box571 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 seedNeg := SignCertificate.splitExcludes box562 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box553 (by decide) ok94 ok93
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box15 (by decide) ok92 ok1

theorem region45 : SignCertificate.Excludes 28 6 [[1,4,7,12,15,22,26],[1,4,12,15,17,19,23],[0,4,8,10,19,23,28],[1,6,9,12,15,17,25],[1,4,6,12,16,21,26],[2,4,11,13,15,18,19],[0,5,13,17,21,23,26],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,8,10,20,24,28]] := ok0

end MMSConjecture.N29K7
