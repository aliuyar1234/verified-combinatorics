import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,7,8,11,18,24,27]
private noncomputable def box1 : List (Fin 29) := [2,3,5,10,13,21,28]
private noncomputable def box2 : List (Fin 29) := [0,8,11,13,19,22,25]
private noncomputable def box3 : List (Fin 29) := [1,9,11,12,14,19,24]
private noncomputable def box4 : List (Fin 29) := [1,4,9,12,17,21,24]
private noncomputable def box5 : List (Fin 29) := [2,3,10,11,13,16,28]
private noncomputable def box6 : List (Fin 29) := [3,6,10,13,14,19,23]
private noncomputable def box7 : List (Fin 29) := [1,6,9,13,16,19,23]
private noncomputable def box8 : List (Fin 29) := [0,5,9,14,19,22,26]
private noncomputable def box9 : List (Fin 29) := [1,5,7,12,14,19,27]
private noncomputable def box10 : List (Fin 29) := [1,2,6,10,16,23,25]
private noncomputable def box11 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def box12 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box13 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box14 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 29) := [0,6,12,16,19,20,26]
private noncomputable def box16 : List (Fin 29) := [0,5,7,15,18,25,27]
private noncomputable def box17 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box15,box16,box17]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [0,5,9,14,19,22,26] [1,6,9,13,16,19,23] [3,6,10,13,14,19,23] [2,3,10,11,13,16,28] [1,4,9,12,17,21,24] [1,9,11,12,14,19,24] [0,8,11,13,19,22,25] [2,3,5,10,13,21,28] [0,7,8,11,18,24,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box18 : List (Fin 29) := [2,3,7,9,12,23,28]
private noncomputable def pos0 := box18 :: seedPos
private noncomputable def neg0 := box18 :: seedNeg
private noncomputable def mask0 := fullMask 1 box18 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [6,10,13,14,16,22,25]
private noncomputable def box20 : List (Fin 29) := [5,10,13,15,18,21,24]
private noncomputable def box21 : List (Fin 29) := [4,9,11,14,19,22,25]
private noncomputable def box22 : List (Fin 29) := [9,10,11,15,17,23,24]
private noncomputable def box23 : List (Fin 29) := [5,8,11,14,17,24,25]
private noncomputable def box24 : List (Fin 29) := [4,8,11,14,18,24,25]
private noncomputable def leaf1 : SignCertificate.Tree 29 := .leaf [(145,box17),(29,box19),(203,box18),(87,box20),(174,box15),(87,box16),(29,box21),(29,box22),(29,box23),(29,box24)] [] 203
private theorem checked1 : leaf1.checkCount tally 6 376740 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box25 : List (Fin 29) := [0,9,12,16,18,22,24]
private noncomputable def pos2 := box25 :: pos0
private noncomputable def neg2 := box25 :: seedNeg
private noncomputable def mask2 := fullMask 1 box25 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box25 ||| a) eq0
private noncomputable def box26 : List (Fin 29) := [2,5,7,10,15,21,27]
private noncomputable def pos3 := box26 :: pos0
private noncomputable def neg3 := box26 :: neg2
private noncomputable def mask3 := fullMask 1 box26 ||| mask0
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box26 ||| a) eq0
private noncomputable def box27 : List (Fin 29) := [1,6,12,14,19,25,28]
private noncomputable def box28 : List (Fin 29) := [3,9,13,14,18,24,25]
private noncomputable def box29 : List (Fin 29) := [3,11,13,14,18,23,25]
private noncomputable def box30 : List (Fin 29) := [4,9,12,13,14,25,28]
private noncomputable def box31 : List (Fin 29) := [3,4,11,14,18,25,28]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(58,box27),(145,box17),(290,box26),(58,box28),(29,box29),(145,box25),(58,box15),(29,box30),(29,box31)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask0 pos0 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos0 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq0 checked4
private noncomputable def box32 : List (Fin 29) := [3,6,10,11,13,14,28]
private noncomputable def pos5 := box32 :: pos3
private noncomputable def neg5 := box32 :: neg2
private noncomputable def mask5 := fullMask 1 box32 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box32 ||| a) eq3
private noncomputable def box33 : List (Fin 29) := [2,7,12,17,19,21,27]
private noncomputable def box34 : List (Fin 29) := [2,7,15,18,19,23,25]
private noncomputable def box35 : List (Fin 29) := [2,8,14,16,19,23,25]
private noncomputable def box36 : List (Fin 29) := [4,5,14,16,19,24,25]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(58,box33),(232,box17),(203,box32),(29,box34),(29,box35),(29,box36),(145,box25),(116,box16)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box37 : List (Fin 29) := [3,8,10,12,14,19,24]
private noncomputable def pos7 := box37 :: pos5
private noncomputable def neg7 := box37 :: neg2
private noncomputable def mask7 := fullMask 1 box37 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box37 ||| a) eq5
private noncomputable def box38 : List (Fin 29) := [2,7,11,13,22,23,27]
private noncomputable def box39 : List (Fin 29) := [2,5,11,13,21,23,28]
private noncomputable def box40 : List (Fin 29) := [2,6,11,15,17,23,28]
private noncomputable def box41 : List (Fin 29) := [2,8,11,15,16,23,28]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(174,box17),(232,box37),(203,box16),(58,box15),(29,box38),(87,box39),(58,box40),(29,box41)] [(29,box0)] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box42 : List (Fin 29) := [0,4,11,15,20,24,25]
private noncomputable def pos9 := box42 :: pos7
private noncomputable def neg9 := box42 :: neg2
private noncomputable def mask9 := fullMask 1 box42 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box42 ||| a) eq7
private noncomputable def box43 : List (Fin 29) := [2,6,9,12,17,20,23]
private noncomputable def pos10 := box43 :: pos7
private noncomputable def neg10 := box43 :: neg9
private noncomputable def mask10 := fullMask 1 box43 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box43 ||| a) eq7
private noncomputable def box44 : List (Fin 29) := [1,6,11,14,19,25,28]
private noncomputable def box45 : List (Fin 29) := [4,7,11,14,16,22,27]
private noncomputable def box46 : List (Fin 29) := [1,3,11,16,22,26,28]
private noncomputable def box47 : List (Fin 29) := [3,4,11,14,18,24,28]
private noncomputable def box48 : List (Fin 29) := [4,10,13,14,16,19,28]
private noncomputable def box49 : List (Fin 29) := [5,8,11,14,16,22,26]
private noncomputable def box50 : List (Fin 29) := [1,5,11,14,22,24,28]
private noncomputable def box51 : List (Fin 29) := [1,4,10,14,22,26,28]
private noncomputable def box52 : List (Fin 29) := [3,5,11,14,18,22,28]
private noncomputable def box53 : List (Fin 29) := [3,9,11,14,16,21,28]
private noncomputable def box54 : List (Fin 29) := [3,8,12,13,16,22,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(58,box44),(29,box17),(1189,box43),(87,box45),(261,box42),(725,box16),(29,box46),(145,box47),(29,box48),(29,box49),(29,box50),(261,box51),(29,box52),(145,box53),(232,box15),(87,box54)] [] 812
private theorem checked11 : leaf11.checkCount tally 6 376740 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box55 : List (Fin 29) := [2,5,11,14,16,18,23]
private noncomputable def pos12 := box55 :: pos10
private noncomputable def neg12 := box55 :: neg9
private noncomputable def mask12 := fullMask 1 box55 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box55 ||| a) eq10
private noncomputable def box56 : List (Fin 29) := [1,6,10,12,22,26,28]
private noncomputable def box57 : List (Fin 29) := [1,7,9,13,21,25,28]
private noncomputable def box58 : List (Fin 29) := [3,8,10,12,20,23,27]
private noncomputable def box59 : List (Fin 29) := [3,4,9,13,21,24,28]
private noncomputable def box60 : List (Fin 29) := [1,7,10,13,19,26,28]
private noncomputable def box61 : List (Fin 29) := [3,8,10,13,19,22,27]
private noncomputable def box62 : List (Fin 29) := [6,9,10,13,15,21,28]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(29,box56),(145,box17),(261,box55),(87,box16),(87,box57),(87,box58),(29,box42),(29,box59),(29,box60),(29,box61),(29,box62)] [] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box63 : List (Fin 29) := [1,3,7,9,17,20,28]
private noncomputable def pos14 := box63 :: pos12
private noncomputable def neg14 := box63 :: neg9
private noncomputable def mask14 := fullMask 1 box63 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box63 ||| a) eq12
private noncomputable def box64 : List (Fin 29) := [4,6,12,14,16,23,27]
private noncomputable def box65 : List (Fin 29) := [2,5,13,14,18,26,27]
private noncomputable def box66 : List (Fin 29) := [5,7,11,14,18,22,25]
private noncomputable def box67 : List (Fin 29) := [5,8,12,14,18,21,25]
private noncomputable def box68 : List (Fin 29) := [2,9,11,14,19,22,27]
private noncomputable def box69 : List (Fin 29) := [2,6,12,15,18,23,27]
private noncomputable def box70 : List (Fin 29) := [5,8,10,13,19,23,25]
private noncomputable def box71 : List (Fin 29) := [5,6,10,13,19,23,26]
private noncomputable def box72 : List (Fin 29) := [2,6,11,14,19,24,27]
private noncomputable def box73 : List (Fin 29) := [5,6,12,14,16,22,27]
private noncomputable def box74 : List (Fin 29) := [4,8,13,14,16,22,26]
private noncomputable def box75 : List (Fin 29) := [5,8,11,13,16,21,27]
private noncomputable def box76 : List (Fin 29) := [2,5,11,14,20,24,27]
private noncomputable def box77 : List (Fin 29) := [2,9,12,14,19,23,26]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(58,box64),(261,box15),(609,box42),(348,box25),(87,box17),(1218,box63),(29,box65),(116,box66),(29,box67),(174,box68),(464,box69),(319,box70),(145,box16),(319,box71),(87,box72),(29,box73),(464,box74),(58,box75),(174,box76),(58,box77)] [] 1218
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box78 : List (Fin 29) := [2,3,9,12,14,22,26]
private noncomputable def pos16 := box78 :: pos14
private noncomputable def neg16 := box78 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,3,7,9,12,23,28] [2,5,7,10,15,21,27] [3,6,10,11,13,14,28] [3,8,10,12,14,19,24] [2,6,9,12,17,20,23] [2,5,11,14,16,18,23] [1,3,7,9,17,20,28] [2,3,9,12,14,22,26]
private theorem cached16 : fullMask 1 box78 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box78 ||| a) eq14).trans cached16
private noncomputable def box79 : List (Fin 29) := [6,8,11,13,17,19,28]
private noncomputable def box80 : List (Fin 29) := [8,10,13,16,18,19,24]
private noncomputable def box81 : List (Fin 29) := [7,8,10,17,19,21,24]
private noncomputable def box82 : List (Fin 29) := [6,7,10,16,18,21,25]
private noncomputable def box83 : List (Fin 29) := [6,8,11,15,19,21,24]
private noncomputable def box84 : List (Fin 29) := [5,6,9,13,18,21,28]
private noncomputable def box85 : List (Fin 29) := [4,10,11,16,19,21,24]
private noncomputable def box86 : List (Fin 29) := [6,8,11,16,18,21,24]
private noncomputable def box87 : List (Fin 29) := [4,6,11,13,17,21,28]
private noncomputable def box88 : List (Fin 29) := [1,5,11,17,19,23,28]
private noncomputable def box89 : List (Fin 29) := [5,7,10,13,16,21,28]
private noncomputable def box90 : List (Fin 29) := [1,6,10,17,18,24,28]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(725,box42),(2436,box78),(319,box79),(348,box15),(29,box80),(87,box81),(667,box25),(522,box82),(1363,box17),(1189,box16),(522,box83),(203,box84),(116,box85),(116,box86),(232,box87),(406,box88),(638,box89),(174,box90)] [] 2436
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box91 : List (Fin 29) := [1,2,6,8,15,25,28]
private noncomputable def pos18 := box91 :: pos16
private noncomputable def neg18 := box91 :: neg9
private noncomputable def mask18 := fullMask 1 box91 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box91 ||| a) eq16
private noncomputable def box92 : List (Fin 29) := [7,10,13,14,19,21,23]
private noncomputable def box93 : List (Fin 29) := [5,10,13,14,17,19,26]
private noncomputable def box94 : List (Fin 29) := [3,5,11,13,19,24,27]
private noncomputable def box95 : List (Fin 29) := [5,10,12,15,17,21,24]
private noncomputable def box96 : List (Fin 29) := [4,7,11,13,18,21,27]
private noncomputable def box97 : List (Fin 29) := [3,5,10,14,20,23,27]
private noncomputable def box98 : List (Fin 29) := [3,7,11,14,18,23,26]
private noncomputable def box99 : List (Fin 29) := [4,10,13,17,19,21,23]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(87,box17),(203,box91),(29,box92),(29,box93),(29,box94),(116,box25),(58,box95),(87,box96),(87,box97),(58,box98),(29,box15),(29,box99)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box100 : List (Fin 29) := [2,5,9,12,14,19,28]
private noncomputable def pos20 := box100 :: pos18
private noncomputable def neg20 := box100 :: neg9
private noncomputable def mask20 := fullMask 1 box100 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box100 ||| a) eq18
private noncomputable def box101 : List (Fin 29) := [3,6,10,13,19,23,27]
private noncomputable def box102 : List (Fin 29) := [3,7,11,16,17,21,27]
private noncomputable def box103 : List (Fin 29) := [3,7,11,13,18,22,27]
private noncomputable def box104 : List (Fin 29) := [3,6,10,16,18,23,26]
private noncomputable def box105 : List (Fin 29) := [3,7,10,15,20,23,25]
private noncomputable def box106 : List (Fin 29) := [3,8,11,13,16,24,27]
private noncomputable def box107 : List (Fin 29) := [6,7,11,13,16,21,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(87,box25),(58,box16),(174,box17),(87,box42),(203,box100),(29,box101),(29,box102),(29,box103),(29,box104),(58,box105),(29,box106),(29,box107)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box108 : List (Fin 29) := [1,3,6,13,16,21,28]
private noncomputable def pos22 := box108 :: pos20
private noncomputable def neg22 := box108 :: neg9
private noncomputable def mask22 := fullMask 1 box108 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box108 ||| a) eq20
private noncomputable def box109 : List (Fin 29) := [2,6,10,15,18,24,27]
private noncomputable def box110 : List (Fin 29) := [5,8,9,15,17,20,27]
private noncomputable def box111 : List (Fin 29) := [5,7,9,12,18,22,27]
private noncomputable def box112 : List (Fin 29) := [5,9,10,12,19,23,25]
private noncomputable def box113 : List (Fin 29) := [2,9,11,14,18,22,27]
private noncomputable def box114 : List (Fin 29) := [2,9,12,14,18,23,26]
private noncomputable def box115 : List (Fin 29) := [2,9,12,13,17,24,27]
private noncomputable def box116 : List (Fin 29) := [5,8,10,13,17,22,26]
private noncomputable def box117 : List (Fin 29) := [4,8,11,14,19,23,24]
private noncomputable def box118 : List (Fin 29) := [5,7,11,14,19,23,24]
private noncomputable def box119 : List (Fin 29) := [5,11,12,15,17,19,25]
private noncomputable def box120 : List (Fin 29) := [2,8,11,15,18,23,26]
private noncomputable def box121 : List (Fin 29) := [7,10,12,14,17,19,25]
private noncomputable def box122 : List (Fin 29) := [2,7,10,14,19,23,27]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(87,box109),(145,box42),(406,box108),(29,box110),(87,box111),(145,box112),(58,box113),(58,box114),(29,box115),(29,box116),(232,box17),(29,box117),(58,box118),(29,box119),(87,box120),(29,box16),(58,box121),(87,box122)] [] 406
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box123 : List (Fin 29) := [0,9,11,15,18,19,26]
private noncomputable def pos24 := box123 :: pos22
private noncomputable def neg24 := box123 :: neg9
private noncomputable def mask24 := fullMask 1 box123 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box123 ||| a) eq22
private noncomputable def box124 : List (Fin 29) := [3,6,9,12,14,16,27]
private noncomputable def pos25 := box124 :: pos22
private noncomputable def neg25 := box124 :: neg24
private noncomputable def mask25 := fullMask 1 box124 ||| mask22
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box124 ||| a) eq22
private noncomputable def box125 : List (Fin 29) := [5,7,12,13,19,21,25]
private noncomputable def box126 : List (Fin 29) := [2,10,11,13,19,21,28]
private noncomputable def box127 : List (Fin 29) := [2,7,10,13,17,24,28]
private noncomputable def box128 : List (Fin 29) := [2,5,7,17,22,23,28]
private noncomputable def box129 : List (Fin 29) := [2,7,11,15,21,23,25]
private noncomputable def box130 : List (Fin 29) := [2,7,13,17,21,23,24]
private noncomputable def box131 : List (Fin 29) := [4,8,10,13,19,23,25]
private noncomputable def box132 : List (Fin 29) := [2,4,10,16,19,23,28]
private noncomputable def box133 : List (Fin 29) := [2,7,9,17,19,21,28]
private noncomputable def box134 : List (Fin 29) := [2,8,11,13,18,22,28]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(754,box17),(58,box123),(377,box42),(58,box125),(841,box124),(174,box126),(145,box127),(145,box128),(174,box129),(29,box130),(29,box131),(174,box16),(58,box132),(58,box133),(261,box25),(29,box134)] [] 812
private theorem checked26 : leaf26.checkCount tally 6 376740 mask22 pos22 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos22 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq22 checked26
private noncomputable def box135 : List (Fin 29) := [2,6,8,9,14,22,27]
private noncomputable def pos27 := box135 :: pos25
private noncomputable def neg27 := box135 :: neg24
private noncomputable def mask27 := fullMask 1 box135 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box135 ||| a) eq25
private noncomputable def box136 : List (Fin 29) := [1,5,13,17,19,23,27]
private noncomputable def box137 : List (Fin 29) := [3,5,13,14,18,21,28]
private noncomputable def box138 : List (Fin 29) := [3,5,13,18,19,22,25]
private noncomputable def box139 : List (Fin 29) := [5,7,12,17,19,21,23]
private noncomputable def box140 : List (Fin 29) := [3,5,10,13,17,24,28]
private noncomputable def box141 : List (Fin 29) := [3,7,13,15,17,23,25]
private noncomputable def box142 : List (Fin 29) := [3,7,10,13,18,21,28]
private noncomputable def box143 : List (Fin 29) := [1,5,12,15,19,23,28]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(58,box136),(2697,box135),(609,box25),(899,box17),(1740,box42),(986,box15),(754,box123),(116,box137),(116,box138),(377,box139),(1015,box140),(174,box141),(1160,box142),(348,box143),(609,box16)] [(725,box0)] 2639
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box144 : List (Fin 29) := [6,8,10,12,13,16,23]
private noncomputable def pos29 := box144 :: pos27
private noncomputable def neg29 := box144 :: neg24
private noncomputable def mask29 := fullMask 1 box144 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box144 ||| a) eq27
private noncomputable def box145 : List (Fin 29) := [2,3,11,17,19,24,28]
private noncomputable def box146 : List (Fin 29) := [1,3,12,14,21,27,28]
private noncomputable def box147 : List (Fin 29) := [2,7,12,14,20,21,27]
private noncomputable def box148 : List (Fin 29) := [2,5,11,14,20,22,28]
private noncomputable def box149 : List (Fin 29) := [3,7,12,14,19,21,26]
private noncomputable def box150 : List (Fin 29) := [2,3,9,17,21,24,28]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(174,box17),(203,box144),(116,box145),(145,box16),(29,box146),(29,box147),(58,box42),(29,box148),(29,box149),(29,box150)] [] 203
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box151 : List (Fin 29) := [2,7,10,11,13,19,28]
private noncomputable def pos31 := box151 :: pos29
private noncomputable def neg31 := box151 :: neg24
private noncomputable def mask31 := fullMask 1 box151 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box151 ||| a) eq29
private noncomputable def box152 : List (Fin 29) := [3,6,9,16,20,23,25]
private noncomputable def box153 : List (Fin 29) := [3,6,14,15,19,23,24]
private noncomputable def box154 : List (Fin 29) := [3,6,12,14,16,23,27]
private noncomputable def box155 : List (Fin 29) := [5,6,12,14,17,21,26]
private noncomputable def box156 : List (Fin 29) := [3,5,8,14,20,23,27]
private noncomputable def box157 : List (Fin 29) := [3,6,11,14,18,21,27]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(203,box151),(87,box16),(87,box25),(87,box42),(174,box17),(58,box152),(29,box153),(58,box154),(29,box155),(29,box156),(29,box157)] [(29,box2)] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box158 : List (Fin 29) := [1,3,5,12,16,25,28]
private noncomputable def pos33 := box158 :: pos31
private noncomputable def neg33 := box158 :: neg24
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask16 [1,2,6,8,15,25,28] [2,5,9,12,14,19,28] [1,3,6,13,16,21,28] [3,6,9,12,14,16,27] [2,6,8,9,14,22,27] [6,8,10,12,13,16,23] [2,7,10,11,13,19,28] [1,3,5,12,16,25,28]
private theorem cached33 : fullMask 1 box158 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box158 ||| a) eq31).trans cached33
private noncomputable def box159 : List (Fin 29) := [6,8,11,13,18,22,24]
private noncomputable def box160 : List (Fin 29) := [2,6,10,15,19,22,27]
private noncomputable def box161 : List (Fin 29) := [4,7,13,14,19,21,24]
private noncomputable def box162 : List (Fin 29) := [4,7,10,14,20,23,24]
private noncomputable def box163 : List (Fin 29) := [7,10,11,14,18,21,23]
private noncomputable def box164 : List (Fin 29) := [7,10,12,14,17,21,23]
private noncomputable def box165 : List (Fin 29) := [6,8,13,15,17,21,23]
private noncomputable def box166 : List (Fin 29) := [2,7,9,13,20,23,27]
private noncomputable def box167 : List (Fin 29) := [4,9,11,14,19,21,24]
private noncomputable def box168 : List (Fin 29) := [5,8,11,15,17,21,24]
private noncomputable def box169 : List (Fin 29) := [2,6,10,14,18,24,27]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(203,box158),(29,box159),(58,box160),(87,box123),(116,box17),(29,box161),(29,box162),(29,box163),(29,box164),(29,box165),(87,box166),(29,box167),(29,box168),(58,box169)] [] 203
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box170 : List (Fin 29) := [1,3,12,14,18,21,24]
private noncomputable def pos35 := box170 :: pos33
private noncomputable def neg35 := box170 :: neg24
private noncomputable def mask35 := fullMask 1 box170 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box170 ||| a) eq33
private noncomputable def box171 : List (Fin 29) := [2,5,8,15,21,23,27]
private noncomputable def box172 : List (Fin 29) := [2,5,9,15,19,22,28]
private noncomputable def box173 : List (Fin 29) := [5,7,9,14,17,23,25]
private noncomputable def box174 : List (Fin 29) := [5,7,9,13,16,22,27]
private noncomputable def box175 : List (Fin 29) := [2,6,9,11,20,25,28]
private noncomputable def box176 : List (Fin 29) := [2,7,9,11,19,25,28]
private noncomputable def box177 : List (Fin 29) := [2,8,10,13,16,24,28]
private noncomputable def box178 : List (Fin 29) := [4,6,10,11,16,25,28]
private noncomputable def box179 : List (Fin 29) := [5,6,11,13,15,22,28]
private noncomputable def box180 : List (Fin 29) := [4,6,10,13,16,23,27]
private noncomputable def box181 : List (Fin 29) := [5,6,8,13,19,23,26]
private noncomputable def box182 : List (Fin 29) := [5,7,9,15,16,20,28]
private noncomputable def box183 : List (Fin 29) := [5,7,10,13,16,20,28]
private noncomputable def box184 : List (Fin 29) := [2,7,10,15,17,23,27]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(29,box171),(29,box172),(406,box170),(29,box173),(58,box174),(29,box42),(261,box17),(87,box123),(58,box175),(116,box176),(58,box177),(58,box178),(29,box179),(174,box180),(58,box181),(29,box16),(29,box182),(29,box183),(116,box184)] [] 406
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box185 : List (Fin 29) := [1,3,9,12,20,23,25]
private noncomputable def pos37 := box185 :: pos35
private noncomputable def neg37 := box185 :: neg24
private noncomputable def mask37 := fullMask 1 box185 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box185 ||| a) eq35
private noncomputable def box186 : List (Fin 29) := [4,7,11,13,17,19,28]
private noncomputable def box187 : List (Fin 29) := [5,7,11,15,17,21,24]
private noncomputable def box188 : List (Fin 29) := [2,6,10,13,18,24,27]
private noncomputable def box189 : List (Fin 29) := [2,6,8,15,17,24,28]
private noncomputable def box190 : List (Fin 29) := [2,5,8,13,19,24,28]
private noncomputable def box191 : List (Fin 29) := [2,6,11,14,18,21,28]
private noncomputable def box192 : List (Fin 29) := [5,7,11,15,16,19,27]
private noncomputable def box193 : List (Fin 29) := [4,7,10,14,16,22,26]
private noncomputable def box194 : List (Fin 29) := [4,6,8,14,19,21,27]
private noncomputable def box195 : List (Fin 29) := [4,7,11,14,16,20,27]
private noncomputable def box196 : List (Fin 29) := [2,4,10,14,18,24,28]
private noncomputable def box197 : List (Fin 29) := [4,7,12,16,17,21,24]
private noncomputable def box198 : List (Fin 29) := [5,6,10,13,17,21,27]
private noncomputable def box199 : List (Fin 29) := [2,6,12,13,16,24,28]
private noncomputable def box200 : List (Fin 29) := [2,7,12,14,17,22,27]
private noncomputable def box201 : List (Fin 29) := [5,6,8,14,16,22,28]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(203,box186),(290,box15),(319,box16),(3045,box185),(1247,box123),(1247,box17),(551,box187),(638,box188),(261,box189),(493,box190),(290,box191),(667,box192),(493,box193),(203,box194),(145,box195),(551,box196),(203,box197),(116,box198),(348,box199),(464,box200),(899,box201)] [(58,box2)] 3045
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box202 : List (Fin 29) := [2,8,11,14,17,19,21]
private noncomputable def pos39 := box202 :: pos37
private noncomputable def neg39 := box202 :: neg24
private noncomputable def mask39 := fullMask 1 box202 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box202 ||| a) eq37
private noncomputable def box203 : List (Fin 29) := [2,4,10,16,20,22,27]
private noncomputable def box204 : List (Fin 29) := [3,4,9,13,18,24,28]
private noncomputable def box205 : List (Fin 29) := [1,6,9,13,20,24,28]
private noncomputable def box206 : List (Fin 29) := [1,4,10,12,22,26,28]
private noncomputable def box207 : List (Fin 29) := [4,5,9,13,16,23,28]
private noncomputable def box208 : List (Fin 29) := [3,6,11,12,16,23,28]
private noncomputable def box209 : List (Fin 29) := [5,6,10,13,16,23,26]
private noncomputable def box210 : List (Fin 29) := [1,6,10,14,22,23,27]
private noncomputable def box211 : List (Fin 29) := [1,7,10,13,21,24,27]
private noncomputable def box212 : List (Fin 29) := [1,9,10,13,22,23,27]
private noncomputable def box213 : List (Fin 29) := [1,3,10,16,21,24,28]
private noncomputable def box214 : List (Fin 29) := [3,6,7,13,21,22,28]
private noncomputable def box215 : List (Fin 29) := [3,6,8,13,22,23,26]
private noncomputable def box216 : List (Fin 29) := [3,6,9,13,19,23,26]
private noncomputable def box217 : List (Fin 29) := [3,7,10,12,16,23,28]
private noncomputable def box218 : List (Fin 29) := [3,6,9,12,16,24,28]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(145,box203),(2291,box202),(1624,box16),(145,box204),(203,box205),(319,box206),(812,box42),(232,box207),(377,box208),(551,box209),(145,box210),(464,box211),(58,box212),(435,box213),(29,box214),(812,box17),(145,box215),(609,box216),(319,box217),(377,box218)] [] 2436
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box219 : List (Fin 29) := [3,5,7,14,18,21,24]
private noncomputable def pos41 := box219 :: pos39
private noncomputable def neg41 := box219 :: neg24
private noncomputable def mask41 := fullMask 1 box219 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box219 ||| a) eq39
private noncomputable def box220 : List (Fin 29) := [2,4,10,13,20,23,28]
private noncomputable def box221 : List (Fin 29) := [2,6,12,15,16,23,27]
private noncomputable def box222 : List (Fin 29) := [2,8,12,14,16,22,27]
private noncomputable def box223 : List (Fin 29) := [5,8,9,13,15,23,26]
private noncomputable def box224 : List (Fin 29) := [6,8,10,13,16,21,25]
private noncomputable def box225 : List (Fin 29) := [1,9,12,14,17,23,27]
private noncomputable def box226 : List (Fin 29) := [2,6,9,12,17,25,28]
private noncomputable def box227 : List (Fin 29) := [2,6,9,13,17,24,28]
private noncomputable def box228 : List (Fin 29) := [1,6,12,15,17,22,28]
private noncomputable def box229 : List (Fin 29) := [1,8,10,13,21,23,27]
private noncomputable def box230 : List (Fin 29) := [3,6,10,13,16,23,27]
private noncomputable def box231 : List (Fin 29) := [3,6,10,12,16,23,28]
private noncomputable def box232 : List (Fin 29) := [1,6,10,12,19,25,28]
private noncomputable def box233 : List (Fin 29) := [2,7,10,13,16,23,28]
private noncomputable def box234 : List (Fin 29) := [2,5,10,13,19,22,28]
private noncomputable def box235 : List (Fin 29) := [1,5,10,15,20,23,27]
private noncomputable def box236 : List (Fin 29) := [4,8,9,13,16,21,27]
private noncomputable def box237 : List (Fin 29) := [4,8,10,12,16,21,27]
private noncomputable def box238 : List (Fin 29) := [2,9,11,13,16,23,27]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(145,box220),(5858,box219),(145,box15),(2552,box123),(406,box221),(1073,box222),(435,box223),(116,box224),(174,box225),(2146,box42),(4350,box17),(1160,box226),(174,box227),(1247,box228),(667,box229),(1218,box230),(29,box231),(2610,box232),(1247,box233),(493,box234),(319,box235),(203,box236),(261,box237),(2407,box238)] [] 7105
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box239 : List (Fin 29) := [3,6,8,13,17,21,25]
private noncomputable def pos43 := box239 :: pos41
private noncomputable def neg43 := box239 :: neg24
private noncomputable def mask43 := fullMask 1 box239 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box239 ||| a) eq41
private noncomputable def box240 : List (Fin 29) := [2,3,10,13,20,24,28]
private noncomputable def box241 : List (Fin 29) := [4,5,11,12,15,23,28]
private noncomputable def box242 : List (Fin 29) := [2,5,11,12,19,22,28]
private noncomputable def box243 : List (Fin 29) := [2,7,11,12,19,21,28]
private noncomputable def box244 : List (Fin 29) := [1,6,9,14,20,22,28]
private noncomputable def box245 : List (Fin 29) := [2,5,7,14,21,24,27]
private noncomputable def box246 : List (Fin 29) := [2,7,10,14,16,23,27]
private noncomputable def box247 : List (Fin 29) := [2,7,10,13,16,24,27]
private noncomputable def box248 : List (Fin 29) := [1,5,10,15,19,22,28]
private noncomputable def box249 : List (Fin 29) := [1,5,10,12,22,23,28]
private noncomputable def box250 : List (Fin 29) := [1,5,10,13,21,24,27]
private noncomputable def box251 : List (Fin 29) := [1,5,7,16,19,24,28]
private noncomputable def box252 : List (Fin 29) := [5,7,12,15,18,19,24]
private noncomputable def box253 : List (Fin 29) := [2,7,12,14,18,20,27]
private noncomputable def box254 : List (Fin 29) := [1,4,11,14,18,24,28]
private noncomputable def box255 : List (Fin 29) := [2,4,12,14,18,23,27]
private noncomputable def box256 : List (Fin 29) := [1,5,9,14,20,23,28]
private noncomputable def box257 : List (Fin 29) := [3,7,9,12,16,24,27]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(29,box240),(261,box241),(812,box42),(1102,box123),(377,box242),(116,box243),(58,box244),(1189,box17),(2552,box239),(319,box245),(1363,box246),(406,box247),(667,box248),(232,box25),(522,box249),(58,box250),(435,box15),(145,box251),(203,box252),(29,box253),(377,box254),(406,box255),(493,box256),(464,box257)] [] 3045
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box258 : List (Fin 29) := [5,9,10,12,16,21,23]
private noncomputable def pos45 := box258 :: pos43
private noncomputable def neg45 := box258 :: neg24
private noncomputable def mask45 := fullMask 1 box258 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box258 ||| a) eq43
private noncomputable def box259 : List (Fin 29) := [3,6,13,15,18,20,25]
private noncomputable def box260 : List (Fin 29) := [1,3,8,15,21,25,27]
private noncomputable def box261 : List (Fin 29) := [2,5,7,14,19,24,27]
private noncomputable def box262 : List (Fin 29) := [2,4,7,12,19,25,28]
private noncomputable def box263 : List (Fin 29) := [2,6,8,13,18,24,27]
private noncomputable def box264 : List (Fin 29) := [2,6,11,13,15,23,28]
private noncomputable def box265 : List (Fin 29) := [2,6,10,13,16,24,27]
private noncomputable def box266 : List (Fin 29) := [2,7,11,14,17,22,26]
private noncomputable def box267 : List (Fin 29) := [2,3,10,14,17,25,28]
private noncomputable def box268 : List (Fin 29) := [3,6,11,14,17,24,25]
private noncomputable def box269 : List (Fin 29) := [3,7,9,14,16,22,27]
private noncomputable def box270 : List (Fin 29) := [3,7,8,12,15,24,28]
private noncomputable def box271 : List (Fin 29) := [1,6,12,14,17,23,27]
private noncomputable def box272 : List (Fin 29) := [3,6,10,14,15,23,27]
private noncomputable def box273 : List (Fin 29) := [4,7,11,13,17,21,25]
private noncomputable def box274 : List (Fin 29) := [2,6,11,13,19,21,27]
private noncomputable def box275 : List (Fin 29) := [3,7,11,13,16,21,27]
private noncomputable def box276 : List (Fin 29) := [1,6,10,14,19,21,28]
private noncomputable def box277 : List (Fin 29) := [1,3,11,14,19,24,28]
private noncomputable def box278 : List (Fin 29) := [1,6,9,13,18,23,28]
private noncomputable def box279 : List (Fin 29) := [2,7,12,15,18,21,25]
private noncomputable def box280 : List (Fin 29) := [1,4,9,13,19,24,28]
private noncomputable def box281 : List (Fin 29) := [3,7,13,14,19,20,25]
private noncomputable def box282 : List (Fin 29) := [2,7,12,14,19,22,25]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(1769,box259),(551,box260),(1595,box123),(8091,box258),(522,box261),(1595,box262),(10034,box17),(1943,box263),(2001,box264),(2755,box265),(957,box266),(174,box267),(783,box268),(870,box269),(58,box270),(261,box271),(3973,box16),(783,box272),(377,box273),(58,box274),(870,box275),(783,box276),(5945,box277),(1450,box278),(1856,box279),(580,box280),(783,box281),(725,box282)] [] 12586
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box283 : List (Fin 29) := [1,5,13,14,17,22,26]
private noncomputable def box284 : List (Fin 29) := [1,5,12,16,19,20,25]
private noncomputable def box285 : List (Fin 29) := [1,5,12,15,17,19,27]
private noncomputable def box286 : List (Fin 29) := [1,5,12,14,17,19,28]
private noncomputable def box287 : List (Fin 29) := [1,5,12,13,15,22,28]
private noncomputable def box288 : List (Fin 29) := [1,6,9,16,17,19,28]
private noncomputable def box289 : List (Fin 29) := [2,6,8,13,15,24,27]
private noncomputable def box290 : List (Fin 29) := [0,5,10,14,19,22,28]
private noncomputable def box291 : List (Fin 29) := [0,5,10,20,21,22,25]
private noncomputable def box292 : List (Fin 29) := [0,3,4,18,21,26,28]
private noncomputable def box293 : List (Fin 29) := [8,10,11,14,16,18,22]
private noncomputable def box294 : List (Fin 29) := [6,8,11,12,18,22,23]
private noncomputable def box295 : List (Fin 29) := [4,7,9,10,18,23,25]
private noncomputable def box296 : List (Fin 29) := [4,7,10,11,16,23,25]
private noncomputable def box297 : List (Fin 29) := [2,3,9,17,20,22,25]
private noncomputable def box298 : List (Fin 29) := [3,9,11,14,18,20,23]
private noncomputable def box299 : List (Fin 29) := [0,3,9,17,21,24,26]
private noncomputable def box300 : List (Fin 29) := [3,8,9,14,20,21,24]
private noncomputable def box301 : List (Fin 29) := [2,3,9,11,19,23,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(3886,box283),(5539,box284),(6786,box285),(4437,box286),(4466,box287),(2001,box288),(15544,box289),(2494,box290),(7685,box291),(7859,box292),(1769,box293),(1102,box294),(5916,box295),(8555,box296),(928,box297),(5684,box298),(4292,box299),(2494,box300),(1073,box301)] [] 22330
private theorem checked47 : leaf47.checkCount tally 6 376740 mask45 pos45 neg24 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq45 checked47
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg24 := SignCertificate.splitExcludes box258 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg24 := SignCertificate.splitExcludes box239 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg24 := SignCertificate.splitExcludes box219 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg24 := SignCertificate.splitExcludes box202 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg24 := SignCertificate.splitExcludes box185 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg24 := SignCertificate.splitExcludes box170 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg24 := SignCertificate.splitExcludes box158 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg24 := SignCertificate.splitExcludes box151 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg24 := SignCertificate.splitExcludes box144 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg24 := SignCertificate.splitExcludes box135 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.splitExcludes box124 (by decide) ok27 ok26
private noncomputable def box302 : List (Fin 29) := [2,9,12,14,16,17,21]
private noncomputable def pos48 := box302 :: pos24
private noncomputable def neg48 := box302 :: neg9
private noncomputable def mask48 := fullMask 1 box302 ||| mask24
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box302 ||| a) eq24
private noncomputable def box303 : List (Fin 29) := [6,8,9,10,19,24,27]
private noncomputable def box304 : List (Fin 29) := [1,6,9,13,22,24,28]
private noncomputable def box305 : List (Fin 29) := [3,7,9,11,19,23,28]
private noncomputable def box306 : List (Fin 29) := [3,6,11,13,19,23,26]
private noncomputable def box307 : List (Fin 29) := [3,5,9,13,19,23,28]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(203,box302),(87,box42),(174,box16),(116,box17),(29,box303),(87,box304),(87,box305),(87,box306),(29,box307)] [(58,box123)] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask24 pos24 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos24 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq24 checked49
private noncomputable def box308 : List (Fin 29) := [5,7,9,11,13,19,23]
private noncomputable def pos50 := box308 :: pos48
private noncomputable def neg50 := box308 :: neg9
private noncomputable def mask50 := fullMask 1 box308 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box308 ||| a) eq48
private noncomputable def box309 : List (Fin 29) := [1,3,10,16,21,25,28]
private noncomputable def box310 : List (Fin 29) := [2,3,10,15,20,25,28]
private noncomputable def box311 : List (Fin 29) := [2,6,14,16,17,22,27]
private noncomputable def box312 : List (Fin 29) := [2,8,13,14,17,22,27]
private noncomputable def box313 : List (Fin 29) := [2,6,12,14,17,24,27]
private noncomputable def box314 : List (Fin 29) := [1,3,12,14,21,26,28]
private noncomputable def box315 : List (Fin 29) := [2,3,14,18,20,22,28]
private noncomputable def box316 : List (Fin 29) := [2,3,11,16,18,26,28]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(464,box308),(58,box15),(116,box25),(145,box16),(261,box17),(145,box42),(116,box309),(116,box310),(58,box311),(58,box312),(87,box313),(87,box314),(29,box315),(58,box316)] [(116,box2)] 406
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box317 : List (Fin 29) := [3,5,9,12,15,21,25]
private noncomputable def pos52 := box317 :: pos50
private noncomputable def neg52 := box317 :: neg9
private noncomputable def mask52 := fullMask 1 box317 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box317 ||| a) eq50
private noncomputable def box318 : List (Fin 29) := [2,5,10,14,17,24,28]
private noncomputable def box319 : List (Fin 29) := [1,7,11,14,18,23,28]
private noncomputable def box320 : List (Fin 29) := [1,7,11,13,19,23,28]
private noncomputable def box321 : List (Fin 29) := [2,7,10,14,17,24,27]
private noncomputable def box322 : List (Fin 29) := [2,5,11,15,18,23,27]
private noncomputable def box323 : List (Fin 29) := [2,6,8,16,18,24,27]
private noncomputable def box324 : List (Fin 29) := [2,4,11,16,19,23,27]
private noncomputable def box325 : List (Fin 29) := [1,8,10,14,19,24,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(58,box318),(232,box317),(145,box17),(58,box15),(58,box319),(87,box320),(58,box321),(29,box322),(29,box25),(29,box323),(29,box324),(29,box325)] [] 203
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box326 : List (Fin 29) := [2,3,6,12,18,23,26]
private noncomputable def pos54 := box326 :: pos52
private noncomputable def neg54 := box326 :: neg9
private noncomputable def mask54 : Nat := unionDigits% 29 1 1 mask16 [1,2,6,8,15,25,28] [2,5,9,12,14,19,28] [1,3,6,13,16,21,28] [0,9,11,15,18,19,26] [2,9,12,14,16,17,21] [5,7,9,11,13,19,23] [3,5,9,12,15,21,25] [2,3,6,12,18,23,26]
private theorem cached54 : fullMask 1 box326 ||| mask52 = mask54 := by decide +kernel
private theorem eq54 : fullUnion 1 pos54 = mask54 := (congrArg (fun a => fullMask 1 box326 ||| a) eq52).trans cached54
private noncomputable def box327 : List (Fin 29) := [5,7,9,14,16,20,28]
private noncomputable def box328 : List (Fin 29) := [8,9,13,14,16,19,25]
private noncomputable def box329 : List (Fin 29) := [5,7,11,14,17,21,25]
private noncomputable def box330 : List (Fin 29) := [1,9,13,15,17,21,28]
private noncomputable def box331 : List (Fin 29) := [4,8,10,13,16,21,27]
private noncomputable def box332 : List (Fin 29) := [1,7,10,14,17,24,28]
private noncomputable def box333 : List (Fin 29) := [1,8,10,15,20,22,27]
private noncomputable def box334 : List (Fin 29) := [1,10,11,14,19,21,28]
private noncomputable def box335 : List (Fin 29) := [5,7,9,11,17,22,28]
private noncomputable def box336 : List (Fin 29) := [4,9,10,13,15,21,28]
private noncomputable def box337 : List (Fin 29) := [5,7,10,13,15,21,28]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(116,box16),(406,box326),(145,box42),(116,box17),(87,box327),(29,box328),(174,box25),(116,box329),(29,box330),(116,box331),(87,box332),(58,box333),(87,box334),(58,box335),(29,box336),(29,box337)] [] 406
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box338 : List (Fin 29) := [1,8,11,14,16,20,24]
private noncomputable def pos56 := box338 :: pos54
private noncomputable def neg56 := box338 :: neg9
private noncomputable def mask56 := fullMask 1 box338 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box338 ||| a) eq54
private noncomputable def box339 : List (Fin 29) := [2,4,12,13,21,22,28]
private noncomputable def box340 : List (Fin 29) := [1,5,10,12,19,26,28]
private noncomputable def box341 : List (Fin 29) := [2,3,9,13,21,25,28]
private noncomputable def box342 : List (Fin 29) := [4,5,10,13,19,23,26]
private noncomputable def box343 : List (Fin 29) := [4,6,10,12,19,23,26]
private noncomputable def box344 : List (Fin 29) := [3,4,9,13,19,23,28]
private noncomputable def box345 : List (Fin 29) := [3,6,9,12,19,23,27]
private noncomputable def box346 : List (Fin 29) := [3,6,11,13,19,22,26]
private noncomputable def box347 : List (Fin 29) := [2,6,10,15,18,22,27]
private noncomputable def box348 : List (Fin 29) := [3,7,10,12,18,21,28]
private noncomputable def box349 : List (Fin 29) := [2,6,10,13,17,23,28]
private noncomputable def box350 : List (Fin 29) := [2,7,10,15,19,22,26]
private noncomputable def box351 : List (Fin 29) := [2,5,10,15,22,24,25]
private noncomputable def box352 : List (Fin 29) := [3,5,11,17,19,22,25]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(116,box339),(29,box340),(609,box17),(957,box16),(116,box341),(1305,box338),(87,box342),(203,box343),(232,box344),(261,box345),(232,box346),(87,box347),(290,box348),(435,box349),(58,box350),(29,box351),(87,box352)] [(87,box0)] 1218
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box353 : List (Fin 29) := [1,3,6,15,20,22,25]
private noncomputable def pos58 := box353 :: pos56
private noncomputable def neg58 := box353 :: neg9
private noncomputable def mask58 := fullMask 1 box353 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box353 ||| a) eq56
private noncomputable def box354 : List (Fin 29) := [5,9,10,13,14,21,28]
private noncomputable def box355 : List (Fin 29) := [4,8,10,12,14,23,28]
private noncomputable def box356 : List (Fin 29) := [2,8,11,12,18,23,27]
private noncomputable def box357 : List (Fin 29) := [2,6,11,13,17,24,27]
private noncomputable def box358 : List (Fin 29) := [2,4,10,13,18,24,28]
private noncomputable def box359 : List (Fin 29) := [2,7,9,12,17,24,28]
private noncomputable def box360 : List (Fin 29) := [5,8,10,14,16,19,27]
private noncomputable def box361 : List (Fin 29) := [2,5,11,13,19,23,27]
private noncomputable def box362 : List (Fin 29) := [2,5,11,14,19,21,28]
private noncomputable def box363 : List (Fin 29) := [5,9,11,13,17,19,26]
private noncomputable def box364 : List (Fin 29) := [1,7,11,13,17,24,28]
private noncomputable def box365 : List (Fin 29) := [4,9,11,12,14,24,27]
private noncomputable def box366 : List (Fin 29) := [5,8,10,11,16,21,28]
private noncomputable def box367 : List (Fin 29) := [6,8,9,11,14,24,28]
private noncomputable def box368 : List (Fin 29) := [3,8,10,11,17,24,27]
private noncomputable def box369 : List (Fin 29) := [2,7,10,14,17,23,27]
private noncomputable def box370 : List (Fin 29) := [2,7,9,14,18,23,27]
private noncomputable def box371 : List (Fin 29) := [5,9,11,14,16,18,27]
private noncomputable def box372 : List (Fin 29) := [4,7,10,14,18,19,27]
private noncomputable def box373 : List (Fin 29) := [5,7,11,13,14,23,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(1914,box354),(2030,box355),(2784,box25),(15312,box353),(522,box16),(1711,box356),(2146,box357),(5916,box358),(6467,box17),(2842,box359),(3567,box360),(812,box361),(1073,box362),(3306,box363),(6061,box15),(522,box364),(406,box365),(841,box366),(696,box367),(522,box368),(29,box369),(1305,box370),(2581,box371),(1015,box372),(1218,box373)] [] 15834
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box374 : List (Fin 29) := [3,7,10,13,17,21,22]
private noncomputable def pos60 := box374 :: pos58
private noncomputable def neg60 := box374 :: neg9
private noncomputable def mask60 := fullMask 1 box374 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box374 ||| a) eq58
private noncomputable def box375 : List (Fin 29) := [1,4,12,16,19,23,27]
private noncomputable def box376 : List (Fin 29) := [1,6,9,12,18,26,28]
private noncomputable def box377 : List (Fin 29) := [2,8,9,12,16,24,28]
private noncomputable def box378 : List (Fin 29) := [2,6,11,14,16,24,27]
private noncomputable def box379 : List (Fin 29) := [1,4,9,15,20,23,28]
private noncomputable def box380 : List (Fin 29) := [2,5,12,14,19,23,26]
private noncomputable def box381 : List (Fin 29) := [4,9,12,14,16,19,26]
private noncomputable def box382 : List (Fin 29) := [1,6,10,14,16,25,28]
private noncomputable def box383 : List (Fin 29) := [2,6,9,11,19,24,28]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(29,box375),(58,box42),(203,box374),(29,box376),(29,box377),(58,box378),(29,box256),(29,box379),(58,box17),(58,box380),(29,box381),(116,box16),(29,box382),(29,box15),(58,box383)] [] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box384 : List (Fin 29) := [1,2,12,15,18,24,25]
private noncomputable def pos62 := box384 :: pos60
private noncomputable def neg62 := box384 :: neg9
private noncomputable def mask62 := fullMask 1 box384 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box384 ||| a) eq60
private noncomputable def box385 : List (Fin 29) := [1,6,8,13,19,24,28]
private noncomputable def box386 : List (Fin 29) := [3,5,10,13,18,21,28]
private noncomputable def box387 : List (Fin 29) := [3,8,9,11,19,22,27]
private noncomputable def box388 : List (Fin 29) := [3,6,8,14,17,23,27]
private noncomputable def box389 : List (Fin 29) := [2,7,9,14,17,23,27]
private noncomputable def box390 : List (Fin 29) := [3,7,9,13,16,23,27]
private noncomputable def box391 : List (Fin 29) := [4,7,9,10,16,23,28]
private noncomputable def box392 : List (Fin 29) := [5,6,9,11,15,23,28]
private noncomputable def box393 : List (Fin 29) := [2,6,9,10,21,23,28]
private noncomputable def box394 : List (Fin 29) := [2,5,7,11,21,24,28]
private noncomputable def box395 : List (Fin 29) := [6,7,10,11,14,22,28]
private noncomputable def box396 : List (Fin 29) := [5,11,13,14,16,21,23]
private noncomputable def box397 : List (Fin 29) := [3,5,10,14,19,21,27]
private noncomputable def box398 : List (Fin 29) := [2,6,10,14,19,21,27]
private noncomputable def box399 : List (Fin 29) := [5,10,11,14,16,19,25]
private noncomputable def box400 : List (Fin 29) := [1,7,10,14,19,21,28]
private noncomputable def box401 : List (Fin 29) := [5,7,11,14,18,21,24]
private noncomputable def box402 : List (Fin 29) := [4,7,11,13,14,21,28]
private noncomputable def box403 : List (Fin 29) := [4,6,9,13,17,21,27]
private noncomputable def box404 : List (Fin 29) := [7,9,11,13,16,21,24]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(348,box385),(6032,box384),(1711,box386),(1276,box15),(6032,box17),(580,box387),(348,box388),(29,box389),(3509,box390),(58,box391),(1943,box392),(174,box393),(290,box394),(1537,box395),(406,box396),(1160,box397),(783,box398),(1276,box399),(928,box400),(522,box401),(319,box402),(899,box403),(116,box404)] [] 7308
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box405 : List (Fin 29) := [1,4,9,11,21,22,27]
private noncomputable def pos64 := box405 :: pos62
private noncomputable def neg64 := box405 :: neg9
private noncomputable def mask64 := fullMask 1 box405 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box405 ||| a) eq62
private noncomputable def box406 : List (Fin 29) := [2,3,8,13,19,25,28]
private noncomputable def box407 : List (Fin 29) := [1,6,8,14,17,24,28]
private noncomputable def box408 : List (Fin 29) := [1,7,10,14,16,23,28]
private noncomputable def box409 : List (Fin 29) := [3,5,8,13,16,23,28]
private noncomputable def box410 : List (Fin 29) := [2,7,12,13,19,23,25]
private noncomputable def box411 : List (Fin 29) := [2,5,12,14,18,23,26]
private noncomputable def box412 : List (Fin 29) := [2,8,12,14,19,23,24]
private noncomputable def box413 : List (Fin 29) := [2,6,13,16,18,23,24]
private noncomputable def box414 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box415 : List (Fin 29) := [3,7,10,15,18,20,26]
private noncomputable def box416 : List (Fin 29) := [5,8,12,14,17,19,24]
private noncomputable def box417 : List (Fin 29) := [5,8,10,13,16,19,26]
private noncomputable def box418 : List (Fin 29) := [2,6,9,13,15,24,28]
private noncomputable def box419 : List (Fin 29) := [2,5,10,15,20,23,25]
private noncomputable def box420 : List (Fin 29) := [2,7,10,14,17,20,28]
private noncomputable def box421 : List (Fin 29) := [2,7,12,15,17,21,26]
private noncomputable def box422 : List (Fin 29) := [3,5,10,15,17,23,26]
private noncomputable def box423 : List (Fin 29) := [2,6,11,15,18,23,25]
private noncomputable def box424 : List (Fin 29) := [3,6,10,13,17,23,26]
private noncomputable def box425 : List (Fin 29) := [3,6,10,14,18,23,25]
private noncomputable def box426 : List (Fin 29) := [2,5,12,13,18,24,26]
private noncomputable def box427 : List (Fin 29) := [3,7,13,15,18,21,24]
private noncomputable def box428 : List (Fin 29) := [2,8,13,15,18,22,24]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(9628,box406),(3393,box17),(9338,box42),(41064,box405),(9889,box407),(12731,box16),(2842,box408),(11832,box409),(5655,box410),(2900,box411),(1450,box412),(2697,box413),(464,box414),(9048,box25),(3915,box415),(9222,box416),(19285,box15),(8091,box417),(3683,box418),(1943,box419),(15921,box420),(5394,box421),(6235,box422),(2929,box423),(3741,box424),(11107,box425),(841,box426),(7337,box427),(290,box428)] [] 53795
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box429 : List (Fin 29) := [2,9,12,15,17,20,25]
private noncomputable def box430 : List (Fin 29) := [2,6,8,12,19,25,26]
private noncomputable def box431 : List (Fin 29) := [2,5,8,15,22,23,25]
private noncomputable def box432 : List (Fin 29) := [2,5,7,16,18,25,26]
private noncomputable def box433 : List (Fin 29) := [5,7,8,10,14,23,28]
private noncomputable def box434 : List (Fin 29) := [6,9,10,14,18,19,23]
private noncomputable def box435 : List (Fin 29) := [0,3,9,16,21,24,28]
private noncomputable def box436 : List (Fin 29) := [3,5,9,12,18,24,26]
private noncomputable def box437 : List (Fin 29) := [3,5,8,13,18,21,28]
private noncomputable def box438 : List (Fin 29) := [3,5,7,13,18,23,27]
private noncomputable def box439 : List (Fin 29) := [2,5,8,13,18,24,27]
private noncomputable def box440 : List (Fin 29) := [2,7,9,15,16,22,27]
private noncomputable def box441 : List (Fin 29) := [5,6,8,14,15,21,27]
private noncomputable def box442 : List (Fin 29) := [1,6,10,13,16,23,28]
private noncomputable def box443 : List (Fin 29) := [2,6,10,14,16,22,27]
private noncomputable def box444 : List (Fin 29) := [2,6,8,14,16,22,28]
private noncomputable def box445 : List (Fin 29) := [1,5,11,14,19,21,28]
private noncomputable def box446 : List (Fin 29) := [1,7,11,14,19,21,27]
private noncomputable def box447 : List (Fin 29) := [2,5,7,11,19,24,28]
private noncomputable def box448 : List (Fin 29) := [2,7,12,17,19,21,23]
private noncomputable def box449 : List (Fin 29) := [4,8,11,13,17,19,25]
private noncomputable def box450 : List (Fin 29) := [2,3,8,15,19,23,28]
private noncomputable def box451 : List (Fin 29) := [5,9,11,13,15,19,25]
private noncomputable def box452 : List (Fin 29) := [3,7,12,15,18,19,25]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(43036,box429),(4234,box430),(7337,box431),(1044,box432),(17545,box433),(7569,box434),(74936,box42),(95526,box17),(12035,box435),(81693,box436),(30653,box437),(18763,box438),(13021,box439),(7279,box440),(435,box441),(97904,box442),(59479,box443),(12876,box444),(1073,box445),(83520,box446),(812,box447),(23780,box448),(12035,box449),(9599,box450),(10121,box451),(29754,box452)] [] 182497
private theorem checked66 : leaf66.checkCount tally 6 376740 mask64 pos64 neg9 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq64 checked66
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg9 := SignCertificate.splitExcludes box405 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg9 := SignCertificate.splitExcludes box384 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg9 := SignCertificate.splitExcludes box374 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg9 := SignCertificate.splitExcludes box353 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg9 := SignCertificate.splitExcludes box338 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg9 := SignCertificate.splitExcludes box326 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg9 := SignCertificate.splitExcludes box317 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg9 := SignCertificate.splitExcludes box308 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos24 neg9 := SignCertificate.splitExcludes box302 (by decide) ok50 ok49
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg9 := SignCertificate.splitExcludes box123 (by decide) ok48 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg9 := SignCertificate.splitExcludes box108 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg9 := SignCertificate.splitExcludes box100 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg9 := SignCertificate.splitExcludes box91 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg9 := SignCertificate.splitExcludes box78 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg9 := SignCertificate.splitExcludes box63 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box55 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box43 (by decide) ok12 ok11
private noncomputable def box453 : List (Fin 29) := [2,3,10,13,15,23,25]
private noncomputable def pos67 := box453 :: pos9
private noncomputable def neg67 := box453 :: neg2
private noncomputable def mask67 := fullMask 1 box453 ||| mask9
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box453 ||| a) eq9
private noncomputable def box454 : List (Fin 29) := [4,7,11,15,17,19,28]
private noncomputable def box455 : List (Fin 29) := [4,7,9,12,19,21,28]
private noncomputable def box456 : List (Fin 29) := [6,7,9,14,17,21,27]
private noncomputable def box457 : List (Fin 29) := [5,7,9,14,16,21,28]
private noncomputable def box458 : List (Fin 29) := [5,7,11,13,18,19,28]
private noncomputable def box459 : List (Fin 29) := [1,6,11,14,19,24,28]
private noncomputable def box460 : List (Fin 29) := [5,7,11,12,18,21,27]
private noncomputable def box461 : List (Fin 29) := [5,8,9,11,18,24,27]
private noncomputable def box462 : List (Fin 29) := [5,6,9,11,18,23,28]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(29,box454),(580,box17),(638,box453),(29,box455),(58,box456),(203,box457),(145,box25),(29,box458),(290,box459),(203,box460),(232,box15),(58,box16),(87,box461),(29,box462)] [(87,box42)] 609
private theorem checked68 : leaf68.checkCount tally 6 376740 mask9 pos9 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos9 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq9 checked68
private noncomputable def box463 : List (Fin 29) := [1,3,7,11,15,23,28]
private noncomputable def pos69 := box463 :: pos67
private noncomputable def neg69 := box463 :: neg2
private noncomputable def mask69 := fullMask 1 box463 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box463 ||| a) eq67
private noncomputable def box464 : List (Fin 29) := [5,8,13,15,17,21,24]
private noncomputable def box465 : List (Fin 29) := [2,6,12,13,18,25,27]
private noncomputable def box466 : List (Fin 29) := [5,9,10,13,16,21,27]
private noncomputable def box467 : List (Fin 29) := [6,9,10,14,17,19,27]
private noncomputable def box468 : List (Fin 29) := [5,6,9,14,19,21,27]
private noncomputable def box469 : List (Fin 29) := [4,9,12,14,16,24,25]
private noncomputable def box470 : List (Fin 29) := [5,9,10,14,18,21,25]
private noncomputable def box471 : List (Fin 29) := [4,9,12,14,19,20,25]
private noncomputable def box472 : List (Fin 29) := [5,9,12,14,17,19,26]
private noncomputable def box473 : List (Fin 29) := [2,6,10,13,21,24,27]
private noncomputable def box474 : List (Fin 29) := [2,5,10,14,21,24,27]
private noncomputable def box475 : List (Fin 29) := [2,4,13,16,19,24,27]
private noncomputable def box476 : List (Fin 29) := [2,5,13,16,17,25,27]
private noncomputable def box477 : List (Fin 29) := [5,8,10,14,19,21,25]
private noncomputable def box478 : List (Fin 29) := [4,6,10,13,17,23,27]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(232,box464),(2233,box463),(1392,box17),(725,box465),(58,box466),(116,box467),(203,box468),(58,box469),(841,box25),(667,box470),(145,box471),(145,box472),(696,box15),(174,box473),(290,box474),(319,box475),(29,box476),(609,box477),(319,box478)] [] 2233
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box479 : List (Fin 29) := [1,4,8,11,19,21,26]
private noncomputable def pos71 := box479 :: pos69
private noncomputable def neg71 := box479 :: neg2
private noncomputable def mask71 : Nat := unionDigits% 29 1 1 seedMask [2,3,7,9,12,23,28] [2,5,7,10,15,21,27] [3,6,10,11,13,14,28] [3,8,10,12,14,19,24] [0,4,11,15,20,24,25] [2,3,10,13,15,23,25] [1,3,7,11,15,23,28] [1,4,8,11,19,21,26]
private theorem cached71 : fullMask 1 box479 ||| mask69 = mask71 := by decide +kernel
private theorem eq71 : fullUnion 1 pos71 = mask71 := (congrArg (fun a => fullMask 1 box479 ||| a) eq69).trans cached71
private noncomputable def box480 : List (Fin 29) := [3,6,9,13,17,23,28]
private noncomputable def box481 : List (Fin 29) := [3,6,10,14,16,23,28]
private noncomputable def box482 : List (Fin 29) := [3,9,13,14,17,23,25]
private noncomputable def box483 : List (Fin 29) := [3,7,13,15,17,20,27]
private noncomputable def box484 : List (Fin 29) := [2,7,12,15,20,24,25]
private noncomputable def box485 : List (Fin 29) := [2,6,11,14,17,23,28]
private noncomputable def box486 : List (Fin 29) := [2,6,10,14,17,24,28]
private noncomputable def box487 : List (Fin 29) := [7,10,12,14,17,20,24]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(116,box25),(290,box479),(58,box480),(87,box481),(29,box482),(29,box483),(116,box16),(58,box484),(29,box485),(29,box486),(29,box487)] [(29,box0)] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box488 : List (Fin 29) := [1,2,5,9,19,24,28]
private noncomputable def pos73 := box488 :: pos71
private noncomputable def neg73 := box488 :: neg2
private noncomputable def mask73 := fullMask 1 box488 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box488 ||| a) eq71
private noncomputable def box489 : List (Fin 29) := [8,9,13,15,17,20,23]
private noncomputable def box490 : List (Fin 29) := [6,8,11,13,15,23,26]
private noncomputable def box491 : List (Fin 29) := [7,11,12,14,17,21,23]
private noncomputable def box492 : List (Fin 29) := [7,10,13,14,18,20,23]
private noncomputable def box493 : List (Fin 29) := [3,7,11,14,17,21,27]
private noncomputable def box494 : List (Fin 29) := [3,7,13,14,18,21,26]
private noncomputable def box495 : List (Fin 29) := [4,8,11,13,16,21,27]
private noncomputable def box496 : List (Fin 29) := [4,9,11,15,16,23,25]
private noncomputable def box497 : List (Fin 29) := [3,10,13,14,15,23,27]
private noncomputable def box498 : List (Fin 29) := [3,9,12,15,17,22,25]
private noncomputable def box499 : List (Fin 29) := [3,7,11,15,18,20,27]
private noncomputable def box500 : List (Fin 29) := [3,6,11,15,18,22,26]
private noncomputable def box501 : List (Fin 29) := [3,6,10,13,18,23,27]
private noncomputable def box502 : List (Fin 29) := [3,7,10,13,18,22,27]
private noncomputable def box503 : List (Fin 29) := [4,7,12,15,17,21,25]
private noncomputable def box504 : List (Fin 29) := [6,8,11,15,20,21,23]
private noncomputable def box505 : List (Fin 29) := [6,8,12,14,16,21,25]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(87,box489),(7511,box488),(870,box25),(1508,box15),(1392,box16),(3741,box17),(319,box490),(1769,box491),(493,box492),(580,box493),(1131,box494),(1218,box495),(1885,box496),(1508,box497),(667,box498),(58,box499),(812,box500),(1334,box501),(1421,box502),(667,box503),(116,box504),(2030,box505)] [] 7511
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box506 : List (Fin 29) := [1,3,6,10,13,26,28]
private noncomputable def pos75 := box506 :: pos73
private noncomputable def neg75 := box506 :: neg2
private noncomputable def mask75 := fullMask 1 box506 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box506 ||| a) eq73
private noncomputable def box507 : List (Fin 29) := [5,8,12,14,17,21,24]
private noncomputable def box508 : List (Fin 29) := [2,7,14,15,19,23,25]
private noncomputable def box509 : List (Fin 29) := [4,7,9,14,19,23,25]
private noncomputable def box510 : List (Fin 29) := [4,7,11,15,18,21,25]
private noncomputable def box511 : List (Fin 29) := [2,11,14,15,19,21,25]
private noncomputable def box512 : List (Fin 29) := [2,5,11,15,19,23,27]
private noncomputable def box513 : List (Fin 29) := [5,9,11,15,19,21,23]
private noncomputable def box514 : List (Fin 29) := [5,7,13,15,19,20,24]
private noncomputable def box515 : List (Fin 29) := [5,8,11,15,16,21,25]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(203,box506),(145,box25),(29,box507),(145,box17),(29,box508),(29,box509),(29,box510),(29,box511),(29,box512),(29,box513),(29,box514),(29,box15),(29,box515),(58,box329)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box516 : List (Fin 29) := [3,6,10,12,16,21,23]
private noncomputable def pos77 := box516 :: pos75
private noncomputable def neg77 := box516 :: neg2
private noncomputable def mask77 := fullMask 1 box516 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box516 ||| a) eq75
private noncomputable def box517 : List (Fin 29) := [2,6,9,13,18,24,28]
private noncomputable def box518 : List (Fin 29) := [2,9,11,14,15,24,28]
private noncomputable def box519 : List (Fin 29) := [1,5,11,14,19,25,28]
private noncomputable def box520 : List (Fin 29) := [5,9,12,13,18,19,26]
private noncomputable def box521 : List (Fin 29) := [2,9,13,14,19,20,27]
private noncomputable def box522 : List (Fin 29) := [2,4,10,14,19,24,28]
private noncomputable def box523 : List (Fin 29) := [2,8,13,14,19,24,25]
private noncomputable def box524 : List (Fin 29) := [1,9,11,14,19,24,27]
private noncomputable def box525 : List (Fin 29) := [1,9,10,13,19,24,28]
private noncomputable def box526 : List (Fin 29) := [2,7,11,13,17,22,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(29,box517),(145,box16),(174,box17),(203,box516),(58,box518),(29,box519),(29,box520),(29,box521),(29,box522),(29,box523),(29,box524),(29,box525),(29,box526)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box527 : List (Fin 29) := [5,7,9,11,14,17,23]
private noncomputable def pos79 := box527 :: pos77
private noncomputable def neg79 := box527 :: neg2
private noncomputable def mask79 := fullMask 1 box527 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box527 ||| a) eq77
private noncomputable def box528 : List (Fin 29) := [2,3,13,16,20,25,27]
private noncomputable def box529 : List (Fin 29) := [1,3,12,15,21,25,28]
private noncomputable def box530 : List (Fin 29) := [2,9,10,12,19,24,27]
private noncomputable def box531 : List (Fin 29) := [2,3,12,16,19,24,28]
private noncomputable def box532 : List (Fin 29) := [2,4,9,13,21,24,28]
private noncomputable def box533 : List (Fin 29) := [2,6,13,15,16,24,27]
private noncomputable def box534 : List (Fin 29) := [3,6,9,13,21,22,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(203,box527),(29,box25),(58,box15),(145,box17),(29,box528),(87,box529),(29,box530),(87,box16),(58,box531),(58,box532),(29,box533),(29,box534)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box535 : List (Fin 29) := [2,4,8,14,17,22,24]
private noncomputable def pos81 := box535 :: pos79
private noncomputable def neg81 := box535 :: neg2
private noncomputable def mask81 := fullMask 1 box535 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box535 ||| a) eq79
private noncomputable def box536 : List (Fin 29) := [3,5,10,11,20,23,28]
private noncomputable def box537 : List (Fin 29) := [1,9,11,12,20,23,28]
private noncomputable def box538 : List (Fin 29) := [1,8,10,13,19,23,28]
private noncomputable def box539 : List (Fin 29) := [3,8,10,13,16,23,27]
private noncomputable def box540 : List (Fin 29) := [3,6,11,13,18,23,26]
private noncomputable def box541 : List (Fin 29) := [3,6,9,13,16,23,28]
private noncomputable def box542 : List (Fin 29) := [3,9,10,13,17,21,27]
private noncomputable def box543 : List (Fin 29) := [3,7,11,15,19,21,25]
private noncomputable def box544 : List (Fin 29) := [1,5,10,12,21,25,28]
private noncomputable def box545 : List (Fin 29) := [6,9,11,13,15,21,26]
private noncomputable def box546 : List (Fin 29) := [5,9,10,13,16,21,26]
private noncomputable def box547 : List (Fin 29) := [1,8,11,15,21,23,26]
private noncomputable def box548 : List (Fin 29) := [1,8,9,11,21,26,28]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(1015,box535),(638,box15),(638,box16),(145,box536),(203,box537),(174,box320),(29,box538),(58,box539),(58,box540),(232,box541),(319,box542),(203,box543),(174,box544),(58,box545),(87,box546),(116,box547),(58,box548)] [] 1015
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box549 : List (Fin 29) := [3,5,10,11,15,23,25]
private noncomputable def pos83 := box549 :: pos81
private noncomputable def neg83 := box549 :: neg2
private noncomputable def mask83 := fullMask 1 box549 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box549 ||| a) eq81
private noncomputable def box550 : List (Fin 29) := [2,7,9,14,18,21,28]
private noncomputable def box551 : List (Fin 29) := [2,7,12,14,17,21,27]
private noncomputable def box552 : List (Fin 29) := [6,7,11,13,16,19,27]
private noncomputable def box553 : List (Fin 29) := [2,8,10,13,15,24,28]
private noncomputable def box554 : List (Fin 29) := [1,7,9,13,19,24,28]
private noncomputable def box555 : List (Fin 29) := [2,6,9,13,19,24,27]
private noncomputable def box556 : List (Fin 29) := [1,4,12,14,19,24,28]
private noncomputable def box557 : List (Fin 29) := [1,6,13,14,18,24,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(29,box25),(174,box17),(203,box549),(116,box550),(29,box551),(29,box552),(87,box15),(29,box553),(29,box554),(29,box555),(29,box556),(58,box557)] [] 203
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box558 : List (Fin 29) := [1,7,9,12,14,19,28]
private noncomputable def pos85 := box558 :: pos83
private noncomputable def neg85 := box558 :: neg2
private noncomputable def mask85 := fullMask 1 box558 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box558 ||| a) eq83
private noncomputable def box559 : List (Fin 29) := [1,5,10,13,21,23,28]
private noncomputable def box560 : List (Fin 29) := [6,8,11,13,16,21,25]
private noncomputable def box561 : List (Fin 29) := [5,8,11,14,16,21,25]
private noncomputable def box562 : List (Fin 29) := [4,6,13,15,16,24,25]
private noncomputable def box563 : List (Fin 29) := [5,6,11,15,17,21,25]
private noncomputable def box564 : List (Fin 29) := [2,3,14,16,21,24,26]
private noncomputable def box565 : List (Fin 29) := [3,6,11,15,16,24,26]
private noncomputable def box566 : List (Fin 29) := [2,3,11,16,21,23,27]
private noncomputable def box567 : List (Fin 29) := [2,3,10,16,21,24,27]
private noncomputable def box568 : List (Fin 29) := [3,5,13,15,18,24,25]
private noncomputable def box569 : List (Fin 29) := [3,5,11,13,17,24,27]
private noncomputable def box570 : List (Fin 29) := [3,5,10,16,18,23,26]
private noncomputable def box571 : List (Fin 29) := [3,6,10,13,18,22,27]
private noncomputable def box572 : List (Fin 29) := [2,6,10,15,21,24,25]
private noncomputable def box573 : List (Fin 29) := [4,6,10,15,18,22,25]
private noncomputable def box574 : List (Fin 29) := [4,8,11,14,18,21,24]
private noncomputable def box575 : List (Fin 29) := [2,6,8,15,18,24,27]
private noncomputable def box576 : List (Fin 29) := [2,5,9,16,18,23,27]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(261,box559),(261,box16),(870,box25),(3944,box17),(667,box560),(58,box561),(4814,box558),(116,box562),(870,box563),(87,box564),(464,box565),(1247,box566),(667,box567),(1102,box568),(261,box569),(580,box570),(667,box571),(1392,box361),(1102,box572),(899,box573),(116,box574),(290,box575),(290,box576)] [] 5075
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box577 : List (Fin 29) := [2,4,12,13,18,20,24]
private noncomputable def pos87 := box577 :: pos85
private noncomputable def neg87 := box577 :: neg2
private noncomputable def mask87 : Nat := unionDigits% 29 1 1 mask71 [1,2,5,9,19,24,28] [1,3,6,10,13,26,28] [3,6,10,12,16,21,23] [5,7,9,11,14,17,23] [2,4,8,14,17,22,24] [3,5,10,11,15,23,25] [1,7,9,12,14,19,28] [2,4,12,13,18,20,24]
private theorem cached87 : fullMask 1 box577 ||| mask85 = mask87 := by decide +kernel
private theorem eq87 : fullUnion 1 pos87 = mask87 := (congrArg (fun a => fullMask 1 box577 ||| a) eq85).trans cached87
private noncomputable def box578 : List (Fin 29) := [3,9,10,14,15,22,27]
private noncomputable def box579 : List (Fin 29) := [3,8,10,11,16,23,28]
private noncomputable def box580 : List (Fin 29) := [3,6,9,15,16,21,28]
private noncomputable def box581 : List (Fin 29) := [1,6,10,15,17,23,28]
private noncomputable def box582 : List (Fin 29) := [1,6,9,14,19,23,28]
private noncomputable def box583 : List (Fin 29) := [3,6,10,14,17,23,26]
private noncomputable def box584 : List (Fin 29) := [1,7,10,14,21,24,26]
private noncomputable def box585 : List (Fin 29) := [3,9,11,13,16,22,26]
private noncomputable def box586 : List (Fin 29) := [2,9,11,14,16,21,27]
private noncomputable def box587 : List (Fin 29) := [6,9,10,12,15,22,26]
private noncomputable def box588 : List (Fin 29) := [6,7,10,12,16,22,26]
private noncomputable def box589 : List (Fin 29) := [3,9,11,14,17,21,25]
private noncomputable def box590 : List (Fin 29) := [1,7,9,15,16,25,28]
private noncomputable def box591 : List (Fin 29) := [3,6,11,14,16,24,26]
private noncomputable def box592 : List (Fin 29) := [1,7,10,16,19,23,26]
private noncomputable def box593 : List (Fin 29) := [1,6,11,14,21,22,27]
private noncomputable def box594 : List (Fin 29) := [6,7,10,11,16,22,27]
private noncomputable def box595 : List (Fin 29) := [1,6,10,16,19,22,27]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(1102,box577),(696,box17),(812,box16),(87,box578),(522,box579),(58,box580),(116,box581),(406,box582),(116,box583),(87,box584),(116,box585),(116,box586),(29,box587),(87,box588),(290,box589),(116,box590),(29,box591),(58,box592),(87,box593),(58,box594),(58,box595)] [] 1218
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box596 : List (Fin 29) := [1,6,7,12,16,24,27]
private noncomputable def pos89 := box596 :: pos87
private noncomputable def neg89 := box596 :: neg2
private noncomputable def mask89 := fullMask 1 box596 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box596 ||| a) eq87
private noncomputable def box597 : List (Fin 29) := [2,9,11,15,18,21,25]
private noncomputable def box598 : List (Fin 29) := [2,5,10,15,17,21,28]
private noncomputable def box599 : List (Fin 29) := [2,6,13,15,20,21,25]
private noncomputable def box600 : List (Fin 29) := [2,5,12,13,18,21,28]
private noncomputable def box601 : List (Fin 29) := [3,8,10,14,18,22,25]
private noncomputable def box602 : List (Fin 29) := [3,9,10,13,18,23,25]
private noncomputable def box603 : List (Fin 29) := [3,9,11,14,15,19,28]
private noncomputable def box604 : List (Fin 29) := [1,3,11,14,19,25,28]
private noncomputable def box605 : List (Fin 29) := [3,8,10,14,16,19,28]
private noncomputable def box606 : List (Fin 29) := [3,10,12,14,16,19,26]
private noncomputable def box607 : List (Fin 29) := [3,9,13,14,19,21,23]
private noncomputable def box608 : List (Fin 29) := [4,5,11,15,16,23,26]
private noncomputable def box609 : List (Fin 29) := [4,5,10,15,19,22,25]
private noncomputable def box610 : List (Fin 29) := [2,6,11,14,21,23,25]
private noncomputable def box611 : List (Fin 29) := [2,5,10,15,19,23,26]
private noncomputable def box612 : List (Fin 29) := [2,5,10,11,19,24,28]
private noncomputable def box613 : List (Fin 29) := [5,9,12,14,16,21,23]
private noncomputable def box614 : List (Fin 29) := [2,5,10,13,17,23,28]
private noncomputable def box615 : List (Fin 29) := [5,9,11,13,18,21,23]
private noncomputable def box616 : List (Fin 29) := [1,5,11,14,19,22,28]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(2639,box17),(2639,box596),(841,box597),(203,box598),(87,box599),(609,box600),(261,box601),(638,box602),(899,box603),(145,box604),(145,box605),(145,box606),(812,box607),(58,box608),(406,box16),(348,box609),(319,box610),(203,box611),(406,box612),(58,box613),(377,box614),(116,box615),(261,box616)] [] 3045
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box617 : List (Fin 29) := [1,3,6,10,22,25,28]
private noncomputable def pos91 := box617 :: pos89
private noncomputable def neg91 := box617 :: neg2
private noncomputable def mask91 := fullMask 1 box617 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box617 ||| a) eq89
private noncomputable def box618 : List (Fin 29) := [2,8,12,15,19,21,24]
private noncomputable def box619 : List (Fin 29) := [2,9,13,14,16,19,27]
private noncomputable def box620 : List (Fin 29) := [4,7,10,13,16,21,26]
private noncomputable def box621 : List (Fin 29) := [5,9,11,13,15,20,25]
private noncomputable def box622 : List (Fin 29) := [5,7,11,13,16,19,26]
private noncomputable def box623 : List (Fin 29) := [5,7,11,14,15,18,27]
private noncomputable def box624 : List (Fin 29) := [2,7,10,14,18,20,27]
private noncomputable def box625 : List (Fin 29) := [1,5,10,15,19,23,27]
private noncomputable def box626 : List (Fin 29) := [2,5,10,13,18,24,27]
private noncomputable def box627 : List (Fin 29) := [4,9,12,14,16,21,23]
private noncomputable def box628 : List (Fin 29) := [3,7,13,15,18,21,23]
private noncomputable def box629 : List (Fin 29) := [2,9,11,15,16,21,26]
private noncomputable def box630 : List (Fin 29) := [2,9,11,13,18,21,26]
private noncomputable def box631 : List (Fin 29) := [4,9,12,15,16,19,24]
private noncomputable def box632 : List (Fin 29) := [2,9,11,16,18,21,24]
private noncomputable def box633 : List (Fin 29) := [3,7,11,15,18,21,24]
private noncomputable def box634 : List (Fin 29) := [2,6,11,14,17,21,27]
private noncomputable def box635 : List (Fin 29) := [2,6,12,13,16,21,28]
private noncomputable def box636 : List (Fin 29) := [5,7,12,14,17,19,24]
private noncomputable def box637 : List (Fin 29) := [1,5,9,13,20,23,28]
private noncomputable def box638 : List (Fin 29) := [2,8,12,14,16,20,27]
private noncomputable def box639 : List (Fin 29) := [4,8,11,13,15,19,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(1334,box25),(3016,box17),(261,box15),(4350,box617),(870,box618),(928,box619),(522,box411),(580,box620),(261,box621),(522,box622),(87,box623),(464,box624),(29,box625),(261,box626),(1073,box16),(638,box627),(174,box628),(580,box629),(203,box630),(29,box631),(406,box632),(1160,box633),(1044,box634),(29,box635),(1624,box636),(1305,box637),(377,box638),(1421,box639)] [] 5684
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box640 : List (Fin 29) := [1,8,11,13,17,22,27]
private noncomputable def box641 : List (Fin 29) := [1,8,10,16,18,22,25]
private noncomputable def box642 : List (Fin 29) := [1,8,10,15,17,19,28]
private noncomputable def box643 : List (Fin 29) := [1,4,13,15,19,21,27]
private noncomputable def box644 : List (Fin 29) := [2,8,9,16,19,21,24]
private noncomputable def box645 : List (Fin 29) := [3,5,7,10,20,26,27]
private noncomputable def box646 : List (Fin 29) := [3,5,7,11,20,24,27]
private noncomputable def box647 : List (Fin 29) := [5,6,7,9,18,23,28]
private noncomputable def box648 : List (Fin 29) := [4,5,7,11,22,24,26]
private noncomputable def box649 : List (Fin 29) := [3,6,10,12,16,25,26]
private noncomputable def box650 : List (Fin 29) := [3,5,12,14,17,20,26]
private noncomputable def box651 : List (Fin 29) := [2,6,12,14,17,20,26]
private noncomputable def box652 : List (Fin 29) := [3,6,10,14,16,21,26]
private noncomputable def box653 : List (Fin 29) := [2,6,10,12,22,24,25]
private noncomputable def box654 : List (Fin 29) := [1,3,11,13,21,23,28]
private noncomputable def box655 : List (Fin 29) := [2,3,11,13,19,22,28]
private noncomputable def box656 : List (Fin 29) := [7,9,10,13,15,21,23]
private noncomputable def box657 : List (Fin 29) := [4,10,11,13,18,20,22]
private noncomputable def box658 : List (Fin 29) := [5,9,12,13,15,20,23]
private noncomputable def box659 : List (Fin 29) := [4,7,9,12,19,22,24]
private noncomputable def box660 : List (Fin 29) := [4,6,10,12,14,20,28]
private noncomputable def box661 : List (Fin 29) := [4,6,9,11,14,22,28]
private noncomputable def box662 : List (Fin 29) := [1,4,10,14,17,24,28]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(11339,box640),(25781,box641),(6670,box642),(16385,box643),(31552,box644),(986,box645),(13398,box646),(5510,box647),(2871,box648),(60610,box16),(6960,box649),(5336,box650),(35496,box651),(23693,box652),(9367,box653),(26042,box654),(26303,box655),(5046,box656),(3596,box657),(14007,box658),(14297,box659),(2523,box660),(19169,box661),(16501,box662),(14732,box25),(27376,box17)] [] 102718
private theorem checked93 : leaf93.checkCount tally 6 376740 mask91 pos91 neg2 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq91 checked93
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg2 := SignCertificate.splitExcludes box617 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg2 := SignCertificate.splitExcludes box596 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg2 := SignCertificate.splitExcludes box577 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg2 := SignCertificate.splitExcludes box558 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg2 := SignCertificate.splitExcludes box549 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg2 := SignCertificate.splitExcludes box535 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg2 := SignCertificate.splitExcludes box527 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg2 := SignCertificate.splitExcludes box516 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg2 := SignCertificate.splitExcludes box506 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg2 := SignCertificate.splitExcludes box488 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg2 := SignCertificate.splitExcludes box479 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg2 := SignCertificate.splitExcludes box463 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos9 neg2 := SignCertificate.splitExcludes box453 (by decide) ok69 ok68
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg2 := SignCertificate.splitExcludes box42 (by decide) ok67 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg2 := SignCertificate.splitExcludes box37 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg2 := SignCertificate.splitExcludes box32 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos0 neg2 := SignCertificate.splitExcludes box26 (by decide) ok5 ok4
private noncomputable def box663 : List (Fin 29) := [2,9,10,12,14,22,24]
private noncomputable def pos94 := box663 :: pos2
private noncomputable def neg94 := box663 :: seedNeg
private noncomputable def mask94 := fullMask 1 box663 ||| mask2
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box663 ||| a) eq2
private noncomputable def box664 : List (Fin 29) := [4,7,10,17,18,19,28]
private noncomputable def box665 : List (Fin 29) := [3,5,11,15,18,21,28]
private noncomputable def box666 : List (Fin 29) := [3,6,8,13,19,23,28]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(174,box17),(290,box663),(145,box15),(29,box664),(174,box16),(87,box665),(29,box666)] [(58,box25),(29,box8)] 203
private theorem checked95 : leaf95.checkCount tally 6 376740 mask2 pos2 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos2 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq2 checked95
private noncomputable def box667 : List (Fin 29) := [1,4,7,10,18,23,25]
private noncomputable def pos96 := box667 :: pos94
private noncomputable def neg96 := box667 :: seedNeg
private noncomputable def mask96 := fullMask 1 box667 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box667 ||| a) eq94
private noncomputable def box668 : List (Fin 29) := [3,6,13,15,16,21,28]
private noncomputable def box669 : List (Fin 29) := [3,8,12,13,15,23,28]
private noncomputable def box670 : List (Fin 29) := [3,10,11,14,16,22,27]
private noncomputable def box671 : List (Fin 29) := [3,8,12,14,16,22,27]
private noncomputable def box672 : List (Fin 29) := [2,9,14,15,17,20,28]
private noncomputable def box673 : List (Fin 29) := [6,8,11,13,15,22,27]
private noncomputable def box674 : List (Fin 29) := [5,8,12,13,15,22,27]
private noncomputable def box675 : List (Fin 29) := [3,12,13,15,21,22,24]
private noncomputable def box676 : List (Fin 29) := [2,9,12,13,17,22,28]
private noncomputable def box677 : List (Fin 29) := [3,6,11,14,17,21,28]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(145,box17),(29,box668),(116,box669),(638,box667),(29,box670),(87,box671),(145,box672),(261,box15),(29,box673),(29,box674),(58,box675),(29,box676),(87,box677)] [] 406
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box678 : List (Fin 29) := [1,5,7,14,18,20,24]
private noncomputable def pos98 := box678 :: pos96
private noncomputable def neg98 := box678 :: seedNeg
private noncomputable def mask98 := fullMask 1 box678 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box678 ||| a) eq96
private noncomputable def box679 : List (Fin 29) := [3,6,11,12,17,23,28]
private noncomputable def box680 : List (Fin 29) := [4,8,11,13,15,21,28]
private noncomputable def box681 : List (Fin 29) := [2,8,11,13,19,23,27]
private noncomputable def box682 : List (Fin 29) := [4,9,10,13,16,22,27]
private noncomputable def box683 : List (Fin 29) := [3,9,12,13,16,23,27]
private noncomputable def box684 : List (Fin 29) := [2,9,11,12,16,26,28]
private noncomputable def box685 : List (Fin 29) := [2,8,11,13,16,24,28]
private noncomputable def box686 : List (Fin 29) := [3,4,10,15,19,25,27]
private noncomputable def box687 : List (Fin 29) := [3,7,10,13,15,25,28]
private noncomputable def box688 : List (Fin 29) := [3,9,11,13,16,21,28]
private noncomputable def box689 : List (Fin 29) := [3,4,10,14,19,23,28]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(290,box17),(580,box678),(116,box679),(29,box680),(116,box16),(58,box681),(29,box682),(174,box683),(116,box684),(58,box685),(29,box686),(29,box687),(29,box688),(29,box689)] [] 406
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box690 : List (Fin 29) := [3,9,10,12,15,19,21]
private noncomputable def pos100 := box690 :: pos98
private noncomputable def neg100 := box690 :: seedNeg
private noncomputable def mask100 := fullMask 1 box690 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box690 ||| a) eq98
private noncomputable def box691 : List (Fin 29) := [2,7,12,13,16,24,28]
private noncomputable def box692 : List (Fin 29) := [2,6,7,14,22,24,28]
private noncomputable def box693 : List (Fin 29) := [2,6,12,14,18,24,27]
private noncomputable def box694 : List (Fin 29) := [2,6,10,14,22,25,26]
private noncomputable def box695 : List (Fin 29) := [1,6,11,14,22,23,28]
private noncomputable def box696 : List (Fin 29) := [2,5,11,13,17,25,28]
private noncomputable def box697 : List (Fin 29) := [2,5,8,13,22,24,28]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(174,box17),(232,box690),(29,box691),(29,box692),(145,box16),(58,box693),(29,box694),(87,box695),(29,box696),(29,box697)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box698 : List (Fin 29) := [3,7,10,12,15,16,25]
private noncomputable def pos102 := box698 :: pos100
private noncomputable def neg102 := box698 :: seedNeg
private noncomputable def mask102 := fullMask 1 box698 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box698 ||| a) eq100
private noncomputable def box699 : List (Fin 29) := [2,5,12,14,19,24,27]
private noncomputable def box700 : List (Fin 29) := [2,6,13,14,18,23,27]
private noncomputable def box701 : List (Fin 29) := [2,5,11,13,18,24,28]
private noncomputable def box702 : List (Fin 29) := [2,6,9,13,19,23,28]
private noncomputable def box703 : List (Fin 29) := [2,10,11,14,20,21,27]
private noncomputable def box704 : List (Fin 29) := [2,8,11,14,17,24,27]
private noncomputable def box705 : List (Fin 29) := [5,8,11,14,19,23,24]
private noncomputable def box706 : List (Fin 29) := [2,6,9,14,20,24,27]
private noncomputable def box707 : List (Fin 29) := [5,8,13,14,20,21,24]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(1508,box17),(1015,box698),(116,box699),(145,box700),(435,box459),(87,box15),(261,box701),(319,box702),(116,box703),(29,box704),(58,box705),(29,box706),(87,box707)] [] 1015
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box708 : List (Fin 29) := [1,3,5,8,14,25,28]
private noncomputable def pos104 := box708 :: pos102
private noncomputable def neg104 := box708 :: seedNeg
private noncomputable def mask104 : Nat := unionDigits% 29 1 1 seedMask [2,3,7,9,12,23,28] [0,9,12,16,18,22,24] [2,9,10,12,14,22,24] [1,4,7,10,18,23,25] [1,5,7,14,18,20,24] [3,9,10,12,15,19,21] [3,7,10,12,15,16,25] [1,3,5,8,14,25,28]
private theorem cached104 : fullMask 1 box708 ||| mask102 = mask104 := by decide +kernel
private theorem eq104 : fullUnion 1 pos104 = mask104 := (congrArg (fun a => fullMask 1 box708 ||| a) eq102).trans cached104
private noncomputable def box709 : List (Fin 29) := [6,11,13,15,16,22,24]
private noncomputable def box710 : List (Fin 29) := [2,7,10,13,19,24,27]
private noncomputable def box711 : List (Fin 29) := [2,7,11,13,18,24,27]
private noncomputable def box712 : List (Fin 29) := [6,10,13,15,18,21,23]
private noncomputable def box713 : List (Fin 29) := [6,9,12,16,19,21,23]
private noncomputable def box714 : List (Fin 29) := [7,9,12,15,19,21,23]
private noncomputable def box715 : List (Fin 29) := [2,8,11,15,19,21,27]
private noncomputable def box716 : List (Fin 29) := [7,10,13,16,17,21,23]
private noncomputable def box717 : List (Fin 29) := [2,7,11,15,18,22,27]
private noncomputable def box718 : List (Fin 29) := [7,10,11,15,17,21,24]
private noncomputable def box719 : List (Fin 29) := [4,10,11,17,18,22,24]
private noncomputable def box720 : List (Fin 29) := [4,10,12,15,18,22,24]
private noncomputable def box721 : List (Fin 29) := [2,9,11,14,17,23,27]
private noncomputable def box722 : List (Fin 29) := [2,4,11,16,21,23,27]
private noncomputable def box723 : List (Fin 29) := [2,6,11,15,18,23,27]
private noncomputable def box724 : List (Fin 29) := [2,6,11,13,21,23,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(348,box17),(609,box708),(29,box709),(116,box710),(203,box711),(87,box712),(116,box713),(58,box714),(261,box15),(58,box715),(145,box716),(29,box717),(58,box718),(29,box719),(174,box720),(29,box721),(58,box722),(87,box723),(29,box724)] [] 609
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box725 : List (Fin 29) := [5,6,9,12,14,16,22]
private noncomputable def pos106 := box725 :: pos104
private noncomputable def neg106 := box725 :: seedNeg
private noncomputable def mask106 := fullMask 1 box725 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box725 ||| a) eq104
private noncomputable def box726 : List (Fin 29) := [1,3,11,17,21,25,28]
private noncomputable def box727 : List (Fin 29) := [2,3,13,17,20,25,27]
private noncomputable def box728 : List (Fin 29) := [2,3,11,15,21,24,28]
private noncomputable def box729 : List (Fin 29) := [2,4,10,15,18,24,28]
private noncomputable def box730 : List (Fin 29) := [1,8,13,15,19,23,27]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(232,box725),(174,box17),(116,box726),(29,box727),(87,box710),(58,box728),(29,box729),(58,box16),(29,box730),(29,box15)] [] 203
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box731 : List (Fin 29) := [2,4,9,13,17,22,24]
private noncomputable def pos108 := box731 :: pos106
private noncomputable def neg108 := box731 :: seedNeg
private noncomputable def mask108 := fullMask 1 box731 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box731 ||| a) eq106
private noncomputable def box732 : List (Fin 29) := [1,8,10,14,19,23,28]
private noncomputable def box733 : List (Fin 29) := [1,9,11,14,16,26,28]
private noncomputable def box734 : List (Fin 29) := [3,6,11,12,19,21,28]
private noncomputable def box735 : List (Fin 29) := [3,8,11,14,15,25,27]
private noncomputable def box736 : List (Fin 29) := [3,6,10,11,21,22,28]
private noncomputable def box737 : List (Fin 29) := [3,7,8,11,20,23,28]
private noncomputable def box738 : List (Fin 29) := [8,9,11,14,16,21,25]
private noncomputable def box739 : List (Fin 29) := [1,7,11,15,21,23,27]
private noncomputable def box740 : List (Fin 29) := [3,9,11,14,18,21,26]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(1247,box731),(377,box732),(58,box733),(203,box734),(783,box15),(29,box735),(783,box16),(203,box217),(29,box736),(145,box737),(145,box738),(203,box739),(174,box740)] [(174,box25)] 1015
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box741 : List (Fin 29) := [1,3,7,12,17,20,27]
private noncomputable def pos110 := box741 :: pos108
private noncomputable def neg110 := box741 :: seedNeg
private noncomputable def mask110 := fullMask 1 box741 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box741 ||| a) eq108
private noncomputable def box742 : List (Fin 29) := [2,9,10,15,22,24,25]
private noncomputable def box743 : List (Fin 29) := [2,8,11,15,22,23,25]
private noncomputable def box744 : List (Fin 29) := [2,5,11,15,22,23,26]
private noncomputable def box745 : List (Fin 29) := [2,6,11,13,16,24,28]
private noncomputable def box746 : List (Fin 29) := [5,9,10,15,19,22,24]
private noncomputable def box747 : List (Fin 29) := [4,9,11,14,19,23,24]
private noncomputable def box748 : List (Fin 29) := [5,7,11,14,15,24,26]
private noncomputable def box749 : List (Fin 29) := [5,6,9,13,15,23,28]
private noncomputable def box750 : List (Fin 29) := [5,8,10,14,18,22,25]
private noncomputable def box751 : List (Fin 29) := [4,8,10,14,18,23,25]
private noncomputable def box752 : List (Fin 29) := [5,8,10,13,16,23,26]
private noncomputable def box753 : List (Fin 29) := [4,6,10,14,20,23,25]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(116,box17),(493,box741),(29,box742),(87,box743),(29,box744),(174,box745),(116,box16),(87,box746),(87,box747),(29,box748),(174,box15),(29,box749),(58,box750),(87,box751),(58,box752),(29,box753)] [] 406
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box754 : List (Fin 29) := [3,5,9,10,13,15,28]
private noncomputable def pos112 := box754 :: pos110
private noncomputable def neg112 := box754 :: seedNeg
private noncomputable def mask112 := fullMask 1 box754 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box754 ||| a) eq110
private noncomputable def box755 : List (Fin 29) := [2,11,12,18,20,23,24]
private noncomputable def box756 : List (Fin 29) := [2,11,13,15,18,23,25]
private noncomputable def box757 : List (Fin 29) := [1,5,12,17,18,23,28]
private noncomputable def box758 : List (Fin 29) := [1,5,12,17,22,24,26]
private noncomputable def box759 : List (Fin 29) := [4,10,11,12,19,24,25]
private noncomputable def box760 : List (Fin 29) := [1,8,11,14,21,23,27]
private noncomputable def box761 : List (Fin 29) := [1,7,14,17,22,24,25]
private noncomputable def box762 : List (Fin 29) := [1,9,13,18,21,23,25]
private noncomputable def box763 : List (Fin 29) := [1,10,14,16,22,23,25]
private noncomputable def box764 : List (Fin 29) := [1,11,14,16,21,23,25]
private noncomputable def box765 : List (Fin 29) := [6,8,12,14,17,23,24]
private noncomputable def box766 : List (Fin 29) := [6,7,11,14,19,23,24]
private noncomputable def box767 : List (Fin 29) := [2,7,12,16,19,24,25]
private noncomputable def box768 : List (Fin 29) := [2,6,11,18,21,23,25]
private noncomputable def box769 : List (Fin 29) := [2,7,11,14,17,23,27]
private noncomputable def box770 : List (Fin 29) := [2,6,12,13,19,23,27]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(406,box755),(145,box756),(145,box757),(58,box758),(406,box759),(11977,box17),(7134,box15),(12238,box754),(29,box760),(3248,box761),(145,box762),(145,box763),(1885,box764),(377,box765),(986,box766),(3219,box767),(3190,box768),(4930,box769),(638,box770)] [] 12383
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box771 : List (Fin 29) := [1,2,4,11,20,23,28]
private noncomputable def pos114 := box771 :: pos112
private noncomputable def neg114 := box771 :: seedNeg
private noncomputable def mask114 := fullMask 1 box771 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box771 ||| a) eq112
private noncomputable def box772 : List (Fin 29) := [3,7,9,14,16,24,27]
private noncomputable def box773 : List (Fin 29) := [3,8,10,14,18,22,26]
private noncomputable def box774 : List (Fin 29) := [3,9,13,15,17,22,25]
private noncomputable def box775 : List (Fin 29) := [5,8,12,14,18,21,24]
private noncomputable def box776 : List (Fin 29) := [7,9,10,13,17,22,25]
private noncomputable def box777 : List (Fin 29) := [3,8,10,13,17,22,27]
private noncomputable def box778 : List (Fin 29) := [6,8,13,14,17,21,24]
private noncomputable def box779 : List (Fin 29) := [4,9,10,15,17,22,25]
private noncomputable def box780 : List (Fin 29) := [5,8,9,15,18,22,25]
private noncomputable def box781 : List (Fin 29) := [3,6,10,13,19,24,26]
private noncomputable def box782 : List (Fin 29) := [6,9,12,14,16,19,26]
private noncomputable def box783 : List (Fin 29) := [7,10,13,15,17,19,24]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(203,box771),(116,box15),(58,box772),(87,box16),(29,box773),(29,box774),(58,box775),(29,box776),(58,box777),(29,box778),(29,box779),(29,box780),(29,box781),(29,box782),(29,box783)] [] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box784 : List (Fin 29) := [2,4,6,11,15,18,28]
private noncomputable def pos116 := box784 :: pos114
private noncomputable def neg116 := box784 :: seedNeg
private noncomputable def mask116 := fullMask 1 box784 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box784 ||| a) eq114
private noncomputable def box785 : List (Fin 29) := [3,7,10,13,16,24,27]
private noncomputable def box786 : List (Fin 29) := [3,7,9,16,19,24,25]
private noncomputable def box787 : List (Fin 29) := [1,9,13,16,22,23,25]
private noncomputable def box788 : List (Fin 29) := [1,6,12,14,21,23,27]
private noncomputable def box789 : List (Fin 29) := [3,10,13,14,19,23,24]
private noncomputable def box790 : List (Fin 29) := [3,9,11,14,17,24,25]
private noncomputable def box791 : List (Fin 29) := [5,9,10,14,17,21,25]
private noncomputable def box792 : List (Fin 29) := [5,8,10,14,17,22,25]
private noncomputable def box793 : List (Fin 29) := [1,8,12,14,18,24,27]
private noncomputable def box794 : List (Fin 29) := [7,9,10,14,17,23,24]
private noncomputable def box795 : List (Fin 29) := [1,7,10,15,21,23,27]
private noncomputable def box796 : List (Fin 29) := [3,8,10,13,20,24,25]
private noncomputable def box797 : List (Fin 29) := [3,8,10,14,21,22,25]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(2639,box784),(2001,box17),(1044,box15),(464,box539),(29,box785),(203,box786),(493,box787),(899,box788),(638,box789),(261,box790),(203,box791),(116,box792),(319,box16),(435,box793),(58,box794),(87,box795),(1015,box796),(29,box797)] [] 2639
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box798 : List (Fin 29) := [1,3,10,13,19,23,25]
private noncomputable def pos118 := box798 :: pos116
private noncomputable def neg118 := box798 :: seedNeg
private noncomputable def mask118 := fullMask 1 box798 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box798 ||| a) eq116
private noncomputable def box799 : List (Fin 29) := [2,5,11,14,18,24,27]
private noncomputable def box800 : List (Fin 29) := [4,7,12,14,15,21,27]
private noncomputable def box801 : List (Fin 29) := [2,6,9,15,16,24,28]
private noncomputable def box802 : List (Fin 29) := [5,8,11,16,18,20,24]
private noncomputable def box803 : List (Fin 29) := [5,9,12,14,17,21,24]
private noncomputable def box804 : List (Fin 29) := [6,7,11,15,18,21,24]
private noncomputable def box805 : List (Fin 29) := [5,6,10,12,16,21,28]
private noncomputable def box806 : List (Fin 29) := [5,7,9,12,15,22,28]
private noncomputable def box807 : List (Fin 29) := [2,7,12,14,18,21,27]
private noncomputable def box808 : List (Fin 29) := [6,7,11,14,16,18,28]
private noncomputable def box809 : List (Fin 29) := [2,6,9,12,18,24,28]
private noncomputable def box810 : List (Fin 29) := [2,8,11,14,18,21,27]
private noncomputable def box811 : List (Fin 29) := [6,9,11,12,16,21,26]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(145,box799),(812,box17),(1015,box798),(174,box195),(58,box800),(435,box801),(29,box802),(203,box803),(116,box804),(203,box805),(203,box806),(174,box807),(87,box808),(87,box809),(203,box16),(174,box810),(87,box811)] [] 1015
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box812 : List (Fin 29) := [3,8,11,13,16,19,23]
private noncomputable def pos120 := box812 :: pos118
private noncomputable def neg120 := box812 :: seedNeg
private noncomputable def mask120 : Nat := unionDigits% 29 1 1 mask104 [5,6,9,12,14,16,22] [2,4,9,13,17,22,24] [1,3,7,12,17,20,27] [3,5,9,10,13,15,28] [1,2,4,11,20,23,28] [2,4,6,11,15,18,28] [1,3,10,13,19,23,25] [3,8,11,13,16,19,23]
private theorem cached120 : fullMask 1 box812 ||| mask118 = mask120 := by decide +kernel
private theorem eq120 : fullUnion 1 pos120 = mask120 := (congrArg (fun a => fullMask 1 box812 ||| a) eq118).trans cached120
private noncomputable def box813 : List (Fin 29) := [1,6,10,14,21,24,27]
private noncomputable def box814 : List (Fin 29) := [2,6,12,14,21,22,26]
private noncomputable def box815 : List (Fin 29) := [2,6,10,12,17,24,28]
private noncomputable def box816 : List (Fin 29) := [1,4,10,14,21,24,28]
private noncomputable def box817 : List (Fin 29) := [2,7,11,14,21,24,25]
private noncomputable def box818 : List (Fin 29) := [2,6,10,13,20,21,28]
private noncomputable def box819 : List (Fin 29) := [5,8,10,12,15,20,28]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(203,box812),(145,box17),(174,box16),(29,box813),(58,box814),(58,box815),(29,box809),(58,box816),(29,box817),(29,box818),(29,box819)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box820 : List (Fin 29) := [1,2,10,14,16,23,28]
private noncomputable def pos122 := box820 :: pos120
private noncomputable def neg122 := box820 :: seedNeg
private noncomputable def mask122 := fullMask 1 box820 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box820 ||| a) eq120
private noncomputable def box821 : List (Fin 29) := [5,7,9,13,15,24,26]
private noncomputable def box822 : List (Fin 29) := [5,6,9,14,18,21,26]
private noncomputable def box823 : List (Fin 29) := [3,8,9,13,18,21,27]
private noncomputable def box824 : List (Fin 29) := [3,6,9,15,19,24,25]
private noncomputable def box825 : List (Fin 29) := [6,8,11,13,19,21,24]
private noncomputable def box826 : List (Fin 29) := [3,6,11,12,20,21,27]
private noncomputable def box827 : List (Fin 29) := [5,8,9,12,17,20,27]
private noncomputable def box828 : List (Fin 29) := [5,8,12,15,17,20,24]
private noncomputable def box829 : List (Fin 29) := [3,7,9,12,19,22,27]
private noncomputable def box830 : List (Fin 29) := [5,9,11,12,18,21,25]
private noncomputable def box831 : List (Fin 29) := [5,7,12,13,17,21,25]
private noncomputable def box832 : List (Fin 29) := [3,5,9,12,19,24,27]
private noncomputable def box833 : List (Fin 29) := [4,6,11,13,18,21,26]
private noncomputable def box834 : List (Fin 29) := [7,10,11,13,18,20,24]
private noncomputable def box835 : List (Fin 29) := [4,8,11,15,18,21,24]
private noncomputable def box836 : List (Fin 29) := [4,9,12,15,18,20,24]
private noncomputable def box837 : List (Fin 29) := [3,7,11,12,18,23,26]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(58,box15),(6525,box16),(9657,box17),(16240,box820),(435,box821),(580,box822),(754,box823),(4350,box824),(3016,box825),(1943,box826),(464,box827),(638,box828),(3161,box829),(1102,box830),(4263,box831),(1160,box403),(3422,box346),(2233,box832),(1711,box833),(1479,box834),(1711,box835),(2001,box836),(377,box837)] [] 16240
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box838 : List (Fin 29) := [1,7,10,14,15,19,27]
private noncomputable def pos124 := box838 :: pos122
private noncomputable def neg124 := box838 :: seedNeg
private noncomputable def mask124 := fullMask 1 box838 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box838 ||| a) eq122
private noncomputable def box839 : List (Fin 29) := [1,3,13,16,20,23,28]
private noncomputable def box840 : List (Fin 29) := [5,9,11,12,16,22,25]
private noncomputable def box841 : List (Fin 29) := [2,6,9,12,18,23,28]
private noncomputable def box842 : List (Fin 29) := [3,6,11,12,21,24,25]
private noncomputable def box843 : List (Fin 29) := [2,5,12,14,17,21,28]
private noncomputable def box844 : List (Fin 29) := [3,9,13,16,18,19,25]
private noncomputable def box845 : List (Fin 29) := [3,5,13,15,18,22,25]
private noncomputable def box846 : List (Fin 29) := [1,3,9,16,21,24,28]
private noncomputable def box847 : List (Fin 29) := [2,7,8,13,16,24,28]
private noncomputable def box848 : List (Fin 29) := [3,5,11,16,21,23,24]
private noncomputable def box849 : List (Fin 29) := [2,4,11,16,18,25,26]
private noncomputable def box850 : List (Fin 29) := [2,6,11,14,16,21,28]
private noncomputable def box851 : List (Fin 29) := [2,5,10,12,16,25,28]
private noncomputable def box852 : List (Fin 29) := [2,6,10,11,16,25,28]
private noncomputable def box853 : List (Fin 29) := [6,9,12,13,16,21,24]
private noncomputable def box854 : List (Fin 29) := [2,5,9,13,18,23,28]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(29,box839),(29,box16),(580,box17),(551,box838),(29,box840),(116,box841),(290,box842),(29,box843),(29,box626),(58,box844),(87,box845),(29,box846),(29,box847),(116,box848),(29,box849),(29,box850),(29,box851),(58,box852),(116,box853),(261,box854)] [] 609
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box855 : List (Fin 29) := [1,10,12,14,16,21,25]
private noncomputable def pos126 := box855 :: pos124
private noncomputable def neg126 := box855 :: seedNeg
private noncomputable def mask126 := fullMask 1 box855 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box855 ||| a) eq124
private noncomputable def box856 : List (Fin 29) := [2,5,11,13,18,23,27]
private noncomputable def box857 : List (Fin 29) := [3,7,9,11,19,23,26]
private noncomputable def box858 : List (Fin 29) := [1,6,9,13,18,24,28]
private noncomputable def box859 : List (Fin 29) := [3,6,13,15,19,21,24]
private noncomputable def box860 : List (Fin 29) := [3,6,11,13,18,19,28]
private noncomputable def box861 : List (Fin 29) := [2,6,11,15,18,20,27]
private noncomputable def box862 : List (Fin 29) := [2,5,8,14,18,24,27]
private noncomputable def box863 : List (Fin 29) := [5,7,13,15,17,19,24]
private noncomputable def box864 : List (Fin 29) := [2,6,9,11,17,24,28]
private noncomputable def box865 : List (Fin 29) := [2,5,7,13,18,24,28]
private noncomputable def box866 : List (Fin 29) := [3,5,7,11,19,23,28]
private noncomputable def box867 : List (Fin 29) := [2,6,9,13,16,23,28]
private noncomputable def box868 : List (Fin 29) := [2,4,9,14,19,24,27]
private noncomputable def box869 : List (Fin 29) := [3,7,10,13,15,23,27]
private noncomputable def box870 : List (Fin 29) := [2,6,9,12,18,24,27]
private noncomputable def box871 : List (Fin 29) := [3,8,9,12,15,24,27]
private noncomputable def box872 : List (Fin 29) := [4,7,11,15,18,20,24]
private noncomputable def box873 : List (Fin 29) := [2,6,9,15,19,22,26]
private noncomputable def box874 : List (Fin 29) := [2,5,9,15,19,22,27]
private noncomputable def box875 : List (Fin 29) := [3,5,9,11,17,23,28]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(667,box855),(145,box16),(116,box856),(58,box857),(667,box17),(145,box858),(145,box859),(58,box860),(58,box861),(87,box862),(29,box863),(87,box864),(29,box865),(319,box866),(145,box867),(58,box868),(145,box869),(87,box870),(58,box871),(87,box872),(87,box873),(58,box874),(29,box875)] [] 812
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box876 : List (Fin 29) := [1,3,10,14,20,24,28]
private noncomputable def box877 : List (Fin 29) := [1,3,12,14,19,24,28]
private noncomputable def box878 : List (Fin 29) := [5,8,11,15,16,18,25]
private noncomputable def box879 : List (Fin 29) := [2,5,11,13,16,22,28]
private noncomputable def box880 : List (Fin 29) := [1,6,11,13,16,24,28]
private noncomputable def box881 : List (Fin 29) := [3,7,9,15,17,22,25]
private noncomputable def box882 : List (Fin 29) := [3,6,9,12,15,23,27]
private noncomputable def box883 : List (Fin 29) := [5,7,10,13,17,21,24]
private noncomputable def box884 : List (Fin 29) := [5,8,10,14,18,19,24]
private noncomputable def box885 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def box886 : List (Fin 29) := [2,7,11,14,18,23,25]
private noncomputable def box887 : List (Fin 29) := [1,3,10,15,21,24,27]
private noncomputable def box888 : List (Fin 29) := [2,6,9,12,19,22,27]
private noncomputable def box889 : List (Fin 29) := [2,6,9,14,17,22,27]
private noncomputable def box890 : List (Fin 29) := [2,5,9,13,19,22,27]
private noncomputable def box891 : List (Fin 29) := [3,7,9,11,14,23,28]
private noncomputable def box892 : List (Fin 29) := [3,8,10,12,17,21,26]
private noncomputable def box893 : List (Fin 29) := [3,5,9,13,16,21,28]
private noncomputable def box894 : List (Fin 29) := [3,5,10,11,17,21,28]
private noncomputable def box895 : List (Fin 29) := [3,5,8,11,18,21,28]
private noncomputable def box896 : List (Fin 29) := [1,6,12,14,18,21,28]
private noncomputable def box897 : List (Fin 29) := [1,7,9,14,17,23,28]
private noncomputable def box898 : List (Fin 29) := [2,5,10,15,16,21,28]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(8961,box17),(377,box876),(1305,box877),(290,box878),(3219,box879),(6293,box15),(1218,box880),(725,box881),(5800,box882),(2465,box883),(2610,box16),(2378,box884),(3393,box280),(3277,box885),(754,box597),(7975,box886),(4495,box887),(580,box888),(464,box889),(1682,box890),(522,box891),(377,box892),(377,box893),(1305,box894),(348,box895),(1276,box896),(1334,box897),(957,box898)] [] 15631
private theorem checked128 : leaf128.checkCount tally 6 376740 mask126 pos126 seedNeg := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box855 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box838 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box820 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box812 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box798 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box784 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box771 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box754 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box741 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box731 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box725 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box708 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box698 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box690 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box678 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 seedNeg := SignCertificate.splitExcludes box667 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos2 seedNeg := SignCertificate.splitExcludes box663 (by decide) ok96 ok95
private theorem ok2 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box25 (by decide) ok94 ok3
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box18 (by decide) ok2 ok1

theorem region3 : SignCertificate.Excludes 28 6 [[0,7,8,11,18,24,27],[2,3,5,10,13,21,28],[0,8,11,13,19,22,25],[1,9,11,12,14,19,24],[1,4,9,12,17,21,24],[2,3,10,11,13,16,28],[3,6,10,13,14,19,23],[1,6,9,13,16,19,23],[0,5,9,14,19,22,26],[1,5,7,12,14,19,27],[1,2,6,10,16,23,25],[2,6,10,12,15,18,24],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,6,12,16,19,20,26],[0,5,7,15,18,25,27],[0,4,8,17,20,22,26]] := ok0

end MMSConjecture.N29K7
