import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,8,9,12,13,19,23]
private noncomputable def box1 : List (Fin 29) := [1,4,5,8,16,19,28]
private noncomputable def box2 : List (Fin 29) := [2,4,10,12,16,21,24]
private noncomputable def box3 : List (Fin 29) := [1,6,9,12,15,20,25]
private noncomputable def box4 : List (Fin 29) := [1,4,6,12,16,23,26]
private noncomputable def box5 : List (Fin 29) := [2,4,6,11,17,21,24]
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
private noncomputable def box17 : List (Fin 29) := [0,5,7,15,17,25,28]
private noncomputable def box18 : List (Fin 29) := [0,7,9,14,18,22,27]
private noncomputable def box19 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box17,box18,box19]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [0,4,12,14,20,24,26] [4,6,8,9,12,17,20] [1,4,11,15,16,19,22] [2,4,6,11,17,21,24] [1,4,6,12,16,23,26] [1,6,9,12,15,20,25] [2,4,10,12,16,21,24] [1,4,5,8,16,19,28] [2,8,9,12,13,19,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box20 : List (Fin 29) := [0,4,9,14,16,24,28]
private noncomputable def pos0 := box20 :: seedPos
private noncomputable def neg0 := box20 :: seedNeg
private noncomputable def mask0 := fullMask 1 box20 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 29) := [5,7,8,12,13,18,20]
private noncomputable def pos1 := box21 :: seedPos
private noncomputable def neg1 := box21 :: neg0
private noncomputable def mask1 := fullMask 1 box21 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box21 ||| a) seedEq
private noncomputable def box22 : List (Fin 29) := [2,5,14,18,22,23,26]
private noncomputable def box23 : List (Fin 29) := [2,6,11,19,21,23,26]
private noncomputable def box24 : List (Fin 29) := [2,10,15,16,17,23,26]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box19),(232,box21),(58,box22),(116,box23),(203,box20),(29,box24)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box25 : List (Fin 29) := [2,6,11,13,18,19,22]
private noncomputable def pos3 := box25 :: pos1
private noncomputable def neg3 := box25 :: neg0
private noncomputable def mask3 := fullMask 1 box25 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box25 ||| a) eq1
private noncomputable def box26 : List (Fin 29) := [5,8,9,12,20,23,26]
private noncomputable def box27 : List (Fin 29) := [4,7,10,12,21,23,26]
private noncomputable def box28 : List (Fin 29) := [3,8,10,16,17,23,26]
private noncomputable def box29 : List (Fin 29) := [4,7,8,16,20,23,26]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(174,box19),(261,box25),(116,box17),(145,box20),(87,box26),(29,box27),(29,box28),(29,box29),(29,box18)] [(58,box10)] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box30 : List (Fin 29) := [0,6,9,11,15,23,28]
private noncomputable def pos5 := box30 :: pos3
private noncomputable def neg5 := box30 :: neg0
private noncomputable def mask5 := fullMask 1 box30 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box30 ||| a) eq3
private noncomputable def box31 : List (Fin 29) := [2,5,7,13,19,20,26]
private noncomputable def pos6 := box31 :: pos3
private noncomputable def neg6 := box31 :: neg5
private noncomputable def mask6 := fullMask 1 box31 ||| mask3
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box31 ||| a) eq3
private noncomputable def box32 : List (Fin 29) := [4,8,15,17,18,21,24]
private noncomputable def box33 : List (Fin 29) := [4,9,12,15,17,21,25]
private noncomputable def box34 : List (Fin 29) := [4,8,12,15,17,22,25]
private noncomputable def box35 : List (Fin 29) := [3,7,14,16,18,22,25]
private noncomputable def box36 : List (Fin 29) := [3,9,11,16,18,22,25]
private noncomputable def box37 : List (Fin 29) := [4,6,12,16,18,23,25]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(145,box19),(174,box30),(203,box31),(29,box32),(29,box33),(87,box34),(29,box20),(29,box35),(58,box18),(29,box36),(29,box37)] [] 203
private theorem checked7 : leaf7.checkCount tally 6 376740 mask3 pos3 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos3 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq3 checked7
private noncomputable def box38 : List (Fin 29) := [4,6,9,12,13,19,23]
private noncomputable def pos8 := box38 :: pos6
private noncomputable def neg8 := box38 :: neg5
private noncomputable def mask8 := fullMask 1 box38 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box38 ||| a) eq6
private noncomputable def box39 : List (Fin 29) := [2,8,13,17,20,21,26]
private noncomputable def box40 : List (Fin 29) := [2,8,11,16,20,22,26]
private noncomputable def box41 : List (Fin 29) := [3,9,16,17,18,20,25]
private noncomputable def box42 : List (Fin 29) := [2,8,14,16,18,22,26]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(174,box19),(29,box18),(203,box38),(29,box39),(29,box20),(174,box17),(145,box40),(29,box41),(29,box42)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box43 : List (Fin 29) := [1,2,4,10,13,26,28]
private noncomputable def pos10 := box43 :: pos8
private noncomputable def neg10 := box43 :: neg5
private noncomputable def mask10 := fullMask 1 box43 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box43 ||| a) eq8
private noncomputable def box44 : List (Fin 29) := [6,8,12,15,19,20,24]
private noncomputable def box45 : List (Fin 29) := [5,8,12,16,19,22,23]
private noncomputable def box46 : List (Fin 29) := [5,7,11,16,18,23,24]
private noncomputable def box47 : List (Fin 29) := [5,11,12,16,17,20,24]
private noncomputable def box48 : List (Fin 29) := [3,8,12,17,18,21,25]
private noncomputable def box49 : List (Fin 29) := [3,6,11,16,20,23,25]
private noncomputable def box50 : List (Fin 29) := [4,6,13,17,19,21,25]
private noncomputable def box51 : List (Fin 29) := [5,8,14,15,17,21,24]
private noncomputable def box52 : List (Fin 29) := [5,9,12,16,19,21,23]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(29,box19),(58,box44),(203,box43),(174,box18),(29,box45),(29,box46),(29,box47),(58,box48),(116,box49),(29,box50),(58,box51),(29,box52)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box53 : List (Fin 29) := [4,5,8,13,16,19,24]
private noncomputable def pos12 := box53 :: pos10
private noncomputable def neg12 := box53 :: neg5
private noncomputable def mask12 := fullMask 1 box53 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box53 ||| a) eq10
private noncomputable def box54 : List (Fin 29) := [2,6,12,15,18,22,27]
private noncomputable def box55 : List (Fin 29) := [2,9,12,15,18,22,26]
private noncomputable def box56 : List (Fin 29) := [2,7,11,17,20,22,26]
private noncomputable def box57 : List (Fin 29) := [2,7,12,15,18,20,28]
private noncomputable def box58 : List (Fin 29) := [2,9,13,17,18,21,26]
private noncomputable def box59 : List (Fin 29) := [3,7,11,16,18,21,26]
private noncomputable def box60 : List (Fin 29) := [3,10,13,16,18,20,25]
private noncomputable def box61 : List (Fin 29) := [1,15,17,18,20,22,25]
private noncomputable def box62 : List (Fin 29) := [1,7,14,18,20,23,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(29,box54),(348,box19),(406,box53),(29,box18),(377,box30),(29,box55),(290,box56),(29,box57),(29,box58),(29,box59),(29,box60),(29,box61),(29,box62)] [] 406
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box63 : List (Fin 29) := [0,6,8,16,19,21,27]
private noncomputable def pos14 := box63 :: pos12
private noncomputable def neg14 := box63 :: neg5
private noncomputable def mask14 := fullMask 1 box63 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box63 ||| a) eq12
private noncomputable def box64 : List (Fin 29) := [4,5,7,12,17,20,26]
private noncomputable def pos15 := box64 :: pos12
private noncomputable def neg15 := box64 :: neg14
private noncomputable def mask15 := fullMask 1 box64 ||| mask12
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box64 ||| a) eq12
private noncomputable def box65 : List (Fin 29) := [2,8,13,16,19,22,25]
private noncomputable def box66 : List (Fin 29) := [2,10,12,17,18,22,25]
private noncomputable def box67 : List (Fin 29) := [3,8,13,16,18,22,24]
private noncomputable def box68 : List (Fin 29) := [2,5,14,18,19,23,26]
private noncomputable def box69 : List (Fin 29) := [3,11,13,15,18,20,25]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(145,box19),(174,box30),(174,box64),(116,box65),(58,box66),(29,box67),(58,box63),(29,box20),(29,box68),(29,box69)] [] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask12 pos12 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos12 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq12 checked16
private noncomputable def box70 : List (Fin 29) := [2,3,6,11,20,23,26]
private noncomputable def pos17 := box70 :: pos15
private noncomputable def neg17 := box70 :: neg14
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [5,7,8,12,13,18,20] [2,6,11,13,18,19,22] [2,5,7,13,19,20,26] [4,6,9,12,13,19,23] [1,2,4,10,13,26,28] [4,5,8,13,16,19,24] [4,5,7,12,17,20,26] [2,3,6,11,20,23,26]
private theorem cached17 : fullMask 1 box70 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box70 ||| a) eq15).trans cached17
private noncomputable def box71 : List (Fin 29) := [5,8,13,15,18,20,24]
private noncomputable def box72 : List (Fin 29) := [5,9,12,16,17,19,25]
private noncomputable def box73 : List (Fin 29) := [5,8,11,13,17,22,25]
private noncomputable def box74 : List (Fin 29) := [4,8,12,15,17,21,25]
private noncomputable def box75 : List (Fin 29) := [4,10,12,13,18,21,25]
private noncomputable def box76 : List (Fin 29) := [5,9,12,13,17,21,25]
private noncomputable def box77 : List (Fin 29) := [1,10,13,18,21,22,25]
private noncomputable def box78 : List (Fin 29) := [3,5,11,13,19,21,28]
private noncomputable def box79 : List (Fin 29) := [5,8,13,14,17,19,26]
private noncomputable def box80 : List (Fin 29) := [2,11,13,14,19,22,25]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(319,box20),(377,box70),(261,box18),(145,box63),(87,box71),(87,box72),(87,box73),(29,box74),(58,box75),(58,box76),(29,box30),(29,box77),(29,box78),(29,box79),(29,box80),(29,box17)] [] 406
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box81 : List (Fin 29) := [1,3,11,12,17,23,26]
private noncomputable def pos19 := box81 :: pos17
private noncomputable def neg19 := box81 :: neg14
private noncomputable def mask19 := fullMask 1 box81 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box81 ||| a) eq17
private noncomputable def box82 : List (Fin 29) := [2,5,8,14,18,24,28]
private noncomputable def box83 : List (Fin 29) := [2,6,8,15,19,22,28]
private noncomputable def box84 : List (Fin 29) := [2,7,14,15,20,22,25]
private noncomputable def box85 : List (Fin 29) := [4,7,12,14,19,21,25]
private noncomputable def box86 : List (Fin 29) := [4,8,12,14,19,20,25]
private noncomputable def box87 : List (Fin 29) := [5,7,10,15,19,22,24]
private noncomputable def box88 : List (Fin 29) := [4,5,10,13,20,22,27]
private noncomputable def box89 : List (Fin 29) := [5,8,10,13,18,22,25]
private noncomputable def box90 : List (Fin 29) := [5,9,10,15,18,20,25]
private noncomputable def box91 : List (Fin 29) := [5,8,10,15,19,20,25]
private noncomputable def box92 : List (Fin 29) := [4,6,10,17,19,22,25]
private noncomputable def box93 : List (Fin 29) := [2,5,7,13,20,25,28]
private noncomputable def box94 : List (Fin 29) := [2,7,10,13,18,21,28]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(2030,box81),(116,box82),(87,box83),(348,box30),(899,box20),(1247,box63),(87,box17),(232,box18),(348,box84),(406,box85),(29,box86),(464,box87),(348,box88),(203,box89),(348,box90),(145,box91),(145,box92),(116,box93),(174,box94)] [(203,box8)] 1827
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box95 : List (Fin 29) := [2,5,9,14,18,20,25]
private noncomputable def pos21 := box95 :: pos19
private noncomputable def neg21 := box95 :: neg14
private noncomputable def mask21 := fullMask 1 box95 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box95 ||| a) eq19
private noncomputable def box96 : List (Fin 29) := [1,5,13,17,23,24,26]
private noncomputable def box97 : List (Fin 29) := [4,7,11,13,17,22,26]
private noncomputable def box98 : List (Fin 29) := [3,8,12,17,21,22,23]
private noncomputable def box99 : List (Fin 29) := [3,8,12,15,18,22,24]
private noncomputable def box100 : List (Fin 29) := [3,7,12,15,19,23,24]
private noncomputable def box101 : List (Fin 29) := [3,7,8,16,20,23,26]
private noncomputable def box102 : List (Fin 29) := [2,4,8,13,22,24,28]
private noncomputable def box103 : List (Fin 29) := [3,4,8,12,19,26,28]
private noncomputable def box104 : List (Fin 29) := [4,8,11,12,19,23,25]
private noncomputable def box105 : List (Fin 29) := [1,8,13,17,19,22,26]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(29,box96),(754,box19),(145,box20),(1392,box95),(928,box97),(957,box30),(667,box63),(29,box98),(58,box99),(261,box100),(29,box101),(174,box102),(145,box103),(29,box104),(290,box105)] [] 1421
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box106 : List (Fin 29) := [2,3,5,7,20,24,27]
private noncomputable def pos23 := box106 :: pos21
private noncomputable def neg23 := box106 :: neg14
private noncomputable def mask23 := fullMask 1 box106 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box106 ||| a) eq21
private noncomputable def box107 : List (Fin 29) := [8,11,12,15,18,20,22]
private noncomputable def box108 : List (Fin 29) := [1,10,12,16,18,23,26]
private noncomputable def box109 : List (Fin 29) := [1,9,12,16,19,22,26]
private noncomputable def box110 : List (Fin 29) := [3,8,13,15,17,21,25]
private noncomputable def box111 : List (Fin 29) := [4,9,12,15,18,21,23]
private noncomputable def box112 : List (Fin 29) := [2,8,13,15,18,21,26]
private noncomputable def box113 : List (Fin 29) := [2,7,13,17,18,21,26]
private noncomputable def box114 : List (Fin 29) := [5,8,11,14,17,19,26]
private noncomputable def box115 : List (Fin 29) := [6,7,12,14,18,19,26]
private noncomputable def box116 : List (Fin 29) := [2,6,14,17,18,22,26]
private noncomputable def box117 : List (Fin 29) := [1,10,13,18,19,22,25]
private noncomputable def box118 : List (Fin 29) := [1,10,14,17,19,22,25]
private noncomputable def box119 : List (Fin 29) := [1,8,14,18,20,22,25]
private noncomputable def box120 : List (Fin 29) := [4,12,13,15,18,20,23]
private noncomputable def box121 : List (Fin 29) := [4,8,11,14,16,22,25]
private noncomputable def box122 : List (Fin 29) := [4,11,12,14,18,22,23]
private noncomputable def box123 : List (Fin 29) := [4,8,11,13,17,21,26]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(145,box107),(3480,box106),(145,box108),(3132,box30),(870,box109),(1363,box20),(580,box110),(783,box111),(493,box112),(377,box113),(580,box114),(203,box115),(145,box116),(1131,box117),(1131,box118),(580,box63),(203,box119),(232,box120),(232,box121),(203,box122),(1247,box123)] [(435,box10)] 4060
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box124 : List (Fin 29) := [2,5,11,12,15,23,25]
private noncomputable def pos25 := box124 :: pos23
private noncomputable def neg25 := box124 :: neg14
private noncomputable def mask25 := fullMask 1 box124 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box124 ||| a) eq23
private noncomputable def box125 : List (Fin 29) := [1,7,12,19,20,22,26]
private noncomputable def box126 : List (Fin 29) := [4,7,8,13,19,20,28]
private noncomputable def box127 : List (Fin 29) := [3,6,10,16,18,22,26]
private noncomputable def box128 : List (Fin 29) := [3,10,12,17,18,20,24]
private noncomputable def box129 : List (Fin 29) := [3,8,10,13,18,22,26]
private noncomputable def box130 : List (Fin 29) := [3,7,9,13,17,20,28]
private noncomputable def box131 : List (Fin 29) := [3,7,10,16,18,21,26]
private noncomputable def box132 : List (Fin 29) := [4,7,10,13,19,21,26]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(29,box19),(58,box125),(203,box124),(29,box18),(145,box20),(29,box126),(145,box63),(58,box127),(29,box128),(29,box129),(29,box130),(29,box131),(29,box132)] [] 203
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box133 : List (Fin 29) := [1,4,5,10,16,25,28]
private noncomputable def pos27 := box133 :: pos25
private noncomputable def neg27 := box133 :: neg14
private noncomputable def mask27 := fullMask 1 box133 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box133 ||| a) eq25
private noncomputable def box134 : List (Fin 29) := [3,10,13,15,18,21,23]
private noncomputable def box135 : List (Fin 29) := [3,9,11,13,20,23,24]
private noncomputable def box136 : List (Fin 29) := [3,9,12,15,17,21,24]
private noncomputable def box137 : List (Fin 29) := [2,10,12,15,19,22,24]
private noncomputable def box138 : List (Fin 29) := [2,6,12,15,19,23,26]
private noncomputable def box139 : List (Fin 29) := [2,7,13,15,20,22,25]
private noncomputable def box140 : List (Fin 29) := [2,6,11,15,20,23,26]
private noncomputable def box141 : List (Fin 29) := [2,9,13,15,19,22,24]
private noncomputable def box142 : List (Fin 29) := [2,6,13,15,19,22,26]
private noncomputable def box143 : List (Fin 29) := [2,7,12,17,20,23,24]
private noncomputable def box144 : List (Fin 29) := [3,7,11,13,17,23,26]
private noncomputable def box145 : List (Fin 29) := [3,8,12,15,18,21,24]
private noncomputable def box146 : List (Fin 29) := [2,7,11,13,19,21,27]
private noncomputable def box147 : List (Fin 29) := [5,7,12,13,17,20,26]
private noncomputable def box148 : List (Fin 29) := [6,10,11,13,17,20,24]
private noncomputable def box149 : List (Fin 29) := [6,8,12,14,18,20,23]
private noncomputable def box150 : List (Fin 29) := [3,8,12,14,17,20,26]
private noncomputable def box151 : List (Fin 29) := [1,8,13,14,20,23,26]
private noncomputable def box152 : List (Fin 29) := [2,8,12,14,19,21,26]
private noncomputable def box153 : List (Fin 29) := [4,7,12,13,19,20,26]
private noncomputable def box154 : List (Fin 29) := [7,9,12,13,19,20,23]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(551,box134),(29,box30),(5249,box133),(1943,box63),(1595,box135),(261,box136),(348,box137),(3248,box18),(87,box138),(29,box139),(957,box140),(29,box141),(1624,box142),(1102,box143),(696,box144),(1363,box145),(29,box146),(29,box147),(522,box148),(116,box149),(754,box150),(58,box19),(29,box151),(1073,box152),(29,box153),(116,box154)] [] 5278
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box155 : List (Fin 29) := [1,3,9,11,14,24,28]
private noncomputable def pos29 := box155 :: pos27
private noncomputable def neg29 := box155 :: neg14
private noncomputable def mask29 := fullMask 1 box155 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box155 ||| a) eq27
private noncomputable def box156 : List (Fin 29) := [2,5,12,17,20,22,26]
private noncomputable def box157 : List (Fin 29) := [4,6,9,15,20,22,25]
private noncomputable def box158 : List (Fin 29) := [4,6,10,13,20,23,25]
private noncomputable def box159 : List (Fin 29) := [4,7,10,14,17,22,25]
private noncomputable def box160 : List (Fin 29) := [4,7,12,13,16,23,25]
private noncomputable def box161 : List (Fin 29) := [2,5,13,17,18,23,26]
private noncomputable def box162 : List (Fin 29) := [5,7,10,13,18,21,25]
private noncomputable def box163 : List (Fin 29) := [2,7,12,15,18,21,26]
private noncomputable def box164 : List (Fin 29) := [4,8,10,14,19,20,25]
private noncomputable def box165 : List (Fin 29) := [4,8,12,15,19,20,23]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(145,box63),(203,box155),(87,box156),(29,box157),(29,box158),(29,box159),(58,box160),(58,box18),(87,box161),(29,box162),(29,box163),(29,box164),(29,box165)] [] 203
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box166 : List (Fin 29) := [3,5,8,10,14,22,27]
private noncomputable def pos31 := box166 :: pos29
private noncomputable def neg31 := box166 :: neg14
private noncomputable def mask31 := fullMask 1 box166 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box166 ||| a) eq29
private noncomputable def box167 : List (Fin 29) := [5,7,11,13,17,20,25]
private noncomputable def box168 : List (Fin 29) := [4,7,12,13,19,21,24]
private noncomputable def box169 : List (Fin 29) := [2,9,11,13,17,22,26]
private noncomputable def box170 : List (Fin 29) := [2,7,12,17,20,21,24]
private noncomputable def box171 : List (Fin 29) := [2,7,11,17,20,22,24]
private noncomputable def box172 : List (Fin 29) := [2,7,13,16,18,23,24]
private noncomputable def box173 : List (Fin 29) := [1,4,13,18,20,25,26]
private noncomputable def box174 : List (Fin 29) := [3,7,12,15,17,19,26]
private noncomputable def box175 : List (Fin 29) := [2,9,11,15,18,21,25]
private noncomputable def box176 : List (Fin 29) := [3,5,12,16,18,21,26]
private noncomputable def box177 : List (Fin 29) := [2,9,12,16,18,19,26]
private noncomputable def box178 : List (Fin 29) := [1,10,12,17,19,21,25]
private noncomputable def box179 : List (Fin 29) := [1,7,13,16,19,23,25]
private noncomputable def box180 : List (Fin 29) := [2,6,13,17,18,22,25]
private noncomputable def box181 : List (Fin 29) := [1,6,11,18,19,23,26]
private noncomputable def box182 : List (Fin 29) := [2,4,12,17,19,24,26]
private noncomputable def box183 : List (Fin 29) := [2,4,13,17,19,23,26]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(2929,box63),(667,box17),(6061,box20),(9918,box30),(13717,box166),(696,box167),(1537,box168),(290,box169),(8033,box170),(667,box171),(58,box172),(7250,box173),(1508,box174),(1421,box175),(1566,box176),(2552,box177),(1160,box178),(3480,box179),(1972,box180),(1827,box181),(290,box182),(1363,box183)] [] 16646
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box184 : List (Fin 29) := [1,5,7,14,21,23,27]
private noncomputable def pos33 := box184 :: pos31
private noncomputable def neg33 := box184 :: neg14
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask17 [1,3,11,12,17,23,26] [2,5,9,14,18,20,25] [2,3,5,7,20,24,27] [2,5,11,12,15,23,25] [1,4,5,10,16,25,28] [1,3,9,11,14,24,28] [3,5,8,10,14,22,27] [1,5,7,14,21,23,27]
private theorem cached33 : fullMask 1 box184 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box184 ||| a) eq31).trans cached33
private noncomputable def box185 : List (Fin 29) := [1,10,13,15,17,20,26]
private noncomputable def box186 : List (Fin 29) := [3,5,11,15,19,22,25]
private noncomputable def box187 : List (Fin 29) := [4,7,12,13,19,20,24]
private noncomputable def box188 : List (Fin 29) := [2,4,10,15,18,21,28]
private noncomputable def box189 : List (Fin 29) := [2,5,13,18,20,21,25]
private noncomputable def box190 : List (Fin 29) := [3,8,12,14,17,20,24]
private noncomputable def box191 : List (Fin 29) := [3,7,12,13,17,21,25]
private noncomputable def box192 : List (Fin 29) := [4,8,11,12,17,20,25]
private noncomputable def box193 : List (Fin 29) := [2,4,10,16,19,22,27]
private noncomputable def box194 : List (Fin 29) := [3,9,10,12,18,20,26]
private noncomputable def box195 : List (Fin 29) := [3,7,10,13,18,22,25]
private noncomputable def box196 : List (Fin 29) := [1,5,10,12,19,24,28]
private noncomputable def box197 : List (Fin 29) := [1,5,13,16,20,22,26]
private noncomputable def box198 : List (Fin 29) := [2,5,8,17,20,24,26]
private noncomputable def box199 : List (Fin 29) := [3,8,10,13,18,22,24]
private noncomputable def box200 : List (Fin 29) := [2,4,12,17,18,24,26]
private noncomputable def box201 : List (Fin 29) := [2,5,13,16,19,21,26]
private noncomputable def box202 : List (Fin 29) := [2,4,13,15,19,21,27]
private noncomputable def box203 : List (Fin 29) := [2,7,12,15,18,20,26]
private noncomputable def box204 : List (Fin 29) := [2,8,12,14,17,20,26]
private noncomputable def box205 : List (Fin 29) := [2,7,13,15,19,20,25]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(203,box185),(1450,box184),(667,box186),(1073,box20),(261,box19),(2407,box30),(1450,box63),(29,box187),(58,box188),(58,box189),(406,box190),(29,box191),(783,box192),(522,box193),(377,box194),(2001,box195),(319,box196),(551,box197),(435,box198),(116,box199),(1218,box200),(377,box201),(174,box202),(29,box203),(667,box204),(319,box205)] [] 3857
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box206 : List (Fin 29) := [1,6,10,16,21,23,24]
private noncomputable def box207 : List (Fin 29) := [1,6,10,15,20,23,25]
private noncomputable def box208 : List (Fin 29) := [1,6,10,14,17,22,27]
private noncomputable def box209 : List (Fin 29) := [1,6,10,12,19,25,26]
private noncomputable def box210 : List (Fin 29) := [1,8,11,15,19,20,24]
private noncomputable def box211 : List (Fin 29) := [2,6,9,12,17,24,26]
private noncomputable def box212 : List (Fin 29) := [2,3,4,18,21,25,28]
private noncomputable def box213 : List (Fin 29) := [2,3,4,14,23,26,28]
private noncomputable def box214 : List (Fin 29) := [2,3,5,16,23,25,27]
private noncomputable def box215 : List (Fin 29) := [1,3,5,15,21,26,28]
private noncomputable def box216 : List (Fin 29) := [0,8,9,18,21,23,26]
private noncomputable def box217 : List (Fin 29) := [5,10,11,13,14,18,22]
private noncomputable def box218 : List (Fin 29) := [4,8,11,14,17,18,21]
private noncomputable def box219 : List (Fin 29) := [4,10,13,14,16,18,20]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(1131,box206),(2755,box207),(1624,box208),(1276,box209),(3364,box210),(7453,box211),(5046,box212),(696,box213),(3509,box214),(2436,box215),(725,box216),(4408,box30),(7453,box63),(6641,box217),(116,box218),(3509,box219)] [] 12586
private theorem checked35 : leaf35.checkCount tally 6 376740 mask33 pos33 neg14 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq33 checked35
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg14 := SignCertificate.splitExcludes box184 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg14 := SignCertificate.splitExcludes box166 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg14 := SignCertificate.splitExcludes box155 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg14 := SignCertificate.splitExcludes box133 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg14 := SignCertificate.splitExcludes box124 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg14 := SignCertificate.splitExcludes box106 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg14 := SignCertificate.splitExcludes box95 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg14 := SignCertificate.splitExcludes box81 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg14 := SignCertificate.splitExcludes box70 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.splitExcludes box64 (by decide) ok17 ok16
private noncomputable def box220 : List (Fin 29) := [1,5,8,13,17,19,27]
private noncomputable def pos36 := box220 :: pos14
private noncomputable def neg36 := box220 :: neg5
private noncomputable def mask36 : Nat := unionDigits% 29 1 1 seedMask [5,7,8,12,13,18,20] [2,6,11,13,18,19,22] [2,5,7,13,19,20,26] [4,6,9,12,13,19,23] [1,2,4,10,13,26,28] [4,5,8,13,16,19,24] [0,6,8,16,19,21,27] [1,5,8,13,17,19,27]
private theorem cached36 : fullMask 1 box220 ||| mask14 = mask36 := by decide +kernel
private theorem eq36 : fullUnion 1 pos36 = mask36 := (congrArg (fun a => fullMask 1 box220 ||| a) eq14).trans cached36
private noncomputable def box221 : List (Fin 29) := [2,8,12,14,20,23,25]
private noncomputable def box222 : List (Fin 29) := [2,7,11,18,19,23,25]
private noncomputable def box223 : List (Fin 29) := [2,6,10,17,20,23,26]
private noncomputable def box224 : List (Fin 29) := [3,7,11,18,20,22,24]
private noncomputable def box225 : List (Fin 29) := [4,6,12,15,20,21,25]
private noncomputable def box226 : List (Fin 29) := [4,7,11,12,19,22,26]
private noncomputable def box227 : List (Fin 29) := [2,7,12,15,19,22,26]
private noncomputable def box228 : List (Fin 29) := [2,7,12,16,21,22,25]
private noncomputable def box229 : List (Fin 29) := [3,7,11,15,18,21,26]
private noncomputable def box230 : List (Fin 29) := [3,9,12,14,18,21,25]
private noncomputable def box231 : List (Fin 29) := [3,6,11,15,18,22,26]
private noncomputable def box232 : List (Fin 29) := [3,8,10,14,20,22,25]
private noncomputable def box233 : List (Fin 29) := [4,8,10,12,18,22,26]
private noncomputable def box234 : List (Fin 29) := [3,8,12,16,18,22,24]
private noncomputable def box235 : List (Fin 29) := [3,7,11,16,20,21,25]
private noncomputable def box236 : List (Fin 29) := [3,6,10,16,20,23,25]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(203,box19),(812,box220),(29,box221),(29,box222),(348,box223),(87,box224),(174,box225),(493,box20),(58,box226),(319,box30),(29,box227),(377,box228),(203,box229),(29,box230),(87,box231),(58,box232),(87,box233),(29,box234),(29,box235),(87,box236)] [(203,box63)] 812
private theorem checked37 : leaf37.checkCount tally 6 376740 mask14 pos14 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos14 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq14 checked37
private noncomputable def box237 : List (Fin 29) := [2,4,8,16,19,21,24]
private noncomputable def pos38 := box237 :: pos36
private noncomputable def neg38 := box237 :: neg5
private noncomputable def mask38 := fullMask 1 box237 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box237 ||| a) eq36
private noncomputable def box238 : List (Fin 29) := [4,9,12,13,17,20,26]
private noncomputable def box239 : List (Fin 29) := [1,6,12,15,18,25,27]
private noncomputable def box240 : List (Fin 29) := [3,7,11,13,18,22,26]
private noncomputable def box241 : List (Fin 29) := [3,7,13,15,18,20,26]
private noncomputable def box242 : List (Fin 29) := [3,5,10,13,17,25,27]
private noncomputable def box243 : List (Fin 29) := [1,4,12,18,20,25,27]
private noncomputable def box244 : List (Fin 29) := [1,7,12,17,20,23,26]
private noncomputable def box245 : List (Fin 29) := [3,6,12,13,20,22,26]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(58,box19),(116,box238),(290,box30),(116,box20),(464,box237),(232,box18),(58,box239),(29,box240),(58,box241),(87,box242),(29,box243),(87,box244),(116,box245)] [(58,box63)] 406
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box246 : List (Fin 29) := [4,7,12,13,16,18,20]
private noncomputable def pos40 := box246 :: pos38
private noncomputable def neg40 := box246 :: neg5
private noncomputable def mask40 := fullMask 1 box246 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box246 ||| a) eq38
private noncomputable def box247 : List (Fin 29) := [2,5,8,20,22,25,26]
private noncomputable def box248 : List (Fin 29) := [1,5,12,17,21,25,26]
private noncomputable def box249 : List (Fin 29) := [4,7,8,16,19,22,26]
private noncomputable def box250 : List (Fin 29) := [1,8,14,18,19,23,25]
private noncomputable def box251 : List (Fin 29) := [3,5,8,16,22,24,26]
private noncomputable def box252 : List (Fin 29) := [5,6,8,17,19,22,26]
private noncomputable def box253 : List (Fin 29) := [2,6,13,17,18,22,26]
private noncomputable def box254 : List (Fin 29) := [2,5,15,18,19,22,26]
private noncomputable def box255 : List (Fin 29) := [2,5,8,13,17,26,28]
private noncomputable def box256 : List (Fin 29) := [2,8,11,17,19,22,25]
private noncomputable def box257 : List (Fin 29) := [4,7,8,12,19,25,26]
private noncomputable def box258 : List (Fin 29) := [2,4,7,19,22,25,27]
private noncomputable def box259 : List (Fin 29) := [2,5,8,15,19,26,27]
private noncomputable def box260 : List (Fin 29) := [2,5,9,16,22,25,26]
private noncomputable def box261 : List (Fin 29) := [2,6,10,18,19,23,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(377,box247),(116,box248),(1972,box19),(29,box249),(2088,box246),(232,box250),(1740,box30),(261,box251),(145,box252),(87,box253),(174,box254),(87,box255),(406,box17),(493,box256),(29,box257),(87,box258),(174,box259),(493,box260),(261,box261)] [] 2233
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box262 : List (Fin 29) := [1,4,5,11,16,24,28]
private noncomputable def pos42 := box262 :: pos40
private noncomputable def neg42 := box262 :: neg5
private noncomputable def mask42 := fullMask 1 box262 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box262 ||| a) eq40
private noncomputable def box263 : List (Fin 29) := [2,8,10,14,18,23,26]
private noncomputable def box264 : List (Fin 29) := [3,7,13,15,17,20,26]
private noncomputable def box265 : List (Fin 29) := [3,8,12,16,18,20,25]
private noncomputable def box266 : List (Fin 29) := [3,8,11,17,19,20,25]
private noncomputable def box267 : List (Fin 29) := [2,6,12,19,20,21,26]
private noncomputable def box268 : List (Fin 29) := [2,7,13,17,20,21,25]
private noncomputable def box269 : List (Fin 29) := [2,6,14,17,19,21,26]
private noncomputable def box270 : List (Fin 29) := [3,8,10,13,19,21,26]
private noncomputable def box271 : List (Fin 29) := [2,6,13,15,20,23,25]
private noncomputable def box272 : List (Fin 29) := [2,6,12,15,19,22,26]
private noncomputable def box273 : List (Fin 29) := [2,8,12,16,17,23,25]
private noncomputable def box274 : List (Fin 29) := [6,9,12,15,17,20,23]
private noncomputable def box275 : List (Fin 29) := [3,7,12,15,18,21,25]
private noncomputable def box276 : List (Fin 29) := [3,6,10,14,20,23,25]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(174,box19),(58,box263),(1218,box262),(29,box264),(58,box265),(87,box266),(145,box267),(87,box268),(29,box269),(1044,box18),(725,box270),(377,box271),(232,box272),(290,box273),(348,box274),(58,box275),(87,box276)] [] 1218
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box277 : List (Fin 29) := [2,4,6,11,16,21,28]
private noncomputable def pos44 := box277 :: pos42
private noncomputable def neg44 := box277 :: neg5
private noncomputable def mask44 := fullMask 1 box277 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box277 ||| a) eq42
private noncomputable def box278 : List (Fin 29) := [3,5,10,13,19,24,26]
private noncomputable def box279 : List (Fin 29) := [3,5,11,12,20,24,26]
private noncomputable def box280 : List (Fin 29) := [1,9,12,16,20,22,25]
private noncomputable def box281 : List (Fin 29) := [1,8,12,17,19,23,25]
private noncomputable def box282 : List (Fin 29) := [1,8,13,15,20,23,25]
private noncomputable def box283 : List (Fin 29) := [3,6,9,15,17,23,26]
private noncomputable def box284 : List (Fin 29) := [5,10,12,13,17,20,24]
private noncomputable def box285 : List (Fin 29) := [2,4,12,17,20,24,26]
private noncomputable def box286 : List (Fin 29) := [3,5,10,15,18,23,26]
private noncomputable def box287 : List (Fin 29) := [3,8,11,14,17,20,26]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(29,box17),(377,box277),(29,box19),(377,box18),(232,box278),(29,box279),(29,box280),(174,box281),(174,box282),(29,box283),(87,box284),(29,box285),(29,box286),(58,box287)] [] 406
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box288 : List (Fin 29) := [1,4,14,16,17,21,25]
private noncomputable def pos46 := box288 :: pos44
private noncomputable def neg46 := box288 :: neg5
private noncomputable def mask46 := fullMask 1 box288 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box288 ||| a) eq44
private noncomputable def box289 : List (Fin 29) := [3,6,11,17,19,22,24]
private noncomputable def box290 : List (Fin 29) := [3,5,9,12,18,24,27]
private noncomputable def box291 : List (Fin 29) := [3,5,7,12,18,24,28]
private noncomputable def box292 : List (Fin 29) := [3,5,8,13,18,24,27]
private noncomputable def box293 : List (Fin 29) := [4,10,12,13,18,20,24]
private noncomputable def box294 : List (Fin 29) := [2,8,10,13,19,22,26]
private noncomputable def box295 : List (Fin 29) := [2,5,10,18,20,22,26]
private noncomputable def box296 : List (Fin 29) := [2,7,8,12,20,24,27]
private noncomputable def box297 : List (Fin 29) := [2,7,12,15,17,20,27]
private noncomputable def box298 : List (Fin 29) := [3,7,10,11,18,23,26]
private noncomputable def box299 : List (Fin 29) := [6,7,10,12,17,20,26]
private noncomputable def box300 : List (Fin 29) := [3,7,9,12,19,22,26]
private noncomputable def box301 : List (Fin 29) := [3,7,10,13,18,21,26]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(58,box18),(29,box289),(1421,box288),(1363,box30),(29,box290),(58,box291),(638,box292),(174,box293),(203,box294),(522,box295),(493,box296),(203,box297),(58,box298),(29,box299),(203,box300),(406,box301)] [] 1421
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box302 : List (Fin 29) := [2,6,8,10,13,23,27]
private noncomputable def pos48 := box302 :: pos46
private noncomputable def neg48 := box302 :: neg5
private noncomputable def mask48 := fullMask 1 box302 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box302 ||| a) eq46
private noncomputable def box303 : List (Fin 29) := [1,5,15,18,20,22,26]
private noncomputable def box304 : List (Fin 29) := [1,8,13,17,18,21,26]
private noncomputable def box305 : List (Fin 29) := [1,7,12,18,20,22,25]
private noncomputable def box306 : List (Fin 29) := [1,7,14,18,19,22,25]
private noncomputable def box307 : List (Fin 29) := [4,7,12,15,18,20,24]
private noncomputable def box308 : List (Fin 29) := [3,7,12,15,17,20,25]
private noncomputable def box309 : List (Fin 29) := [3,7,12,14,18,19,26]
private noncomputable def box310 : List (Fin 29) := [1,5,11,17,20,22,27]
private noncomputable def box311 : List (Fin 29) := [2,5,11,16,19,22,26]
private noncomputable def box312 : List (Fin 29) := [3,5,10,12,17,21,28]
private noncomputable def box313 : List (Fin 29) := [2,5,9,16,19,21,28]
private noncomputable def box314 : List (Fin 29) := [2,5,9,18,21,22,26]
private noncomputable def box315 : List (Fin 29) := [3,4,11,17,19,21,27]
private noncomputable def box316 : List (Fin 29) := [1,5,12,17,20,23,26]
private noncomputable def box317 : List (Fin 29) := [1,5,10,19,21,23,26]
private noncomputable def box318 : List (Fin 29) := [4,7,10,12,20,21,25]
private noncomputable def box319 : List (Fin 29) := [3,6,9,15,19,21,26]
private noncomputable def box320 : List (Fin 29) := [3,5,12,15,18,22,25]
private noncomputable def box321 : List (Fin 29) := [3,5,10,17,19,22,25]
private noncomputable def box322 : List (Fin 29) := [3,6,11,15,19,21,25]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(464,box30),(87,box17),(116,box303),(1015,box304),(812,box305),(145,box306),(2233,box302),(551,box307),(493,box308),(406,box309),(609,box310),(2378,box20),(319,box19),(812,box311),(261,box312),(58,box313),(145,box314),(87,box315),(493,box316),(58,box317),(174,box318),(203,box319),(348,box186),(58,box320),(203,box321),(928,box322)] [] 3248
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box323 : List (Fin 29) := [3,5,10,16,18,22,25]
private noncomputable def box324 : List (Fin 29) := [1,8,13,16,19,20,26]
private noncomputable def box325 : List (Fin 29) := [2,5,8,15,20,24,26]
private noncomputable def box326 : List (Fin 29) := [2,5,12,15,18,22,26]
private noncomputable def box327 : List (Fin 29) := [2,7,12,17,19,20,25]
private noncomputable def box328 : List (Fin 29) := [4,7,8,14,17,22,25]
private noncomputable def box329 : List (Fin 29) := [1,5,8,13,19,24,28]
private noncomputable def box330 : List (Fin 29) := [4,7,10,13,18,20,25]
private noncomputable def box331 : List (Fin 29) := [2,7,10,13,18,22,26]
private noncomputable def box332 : List (Fin 29) := [4,6,10,13,18,21,25]
private noncomputable def box333 : List (Fin 29) := [1,4,7,16,21,25,27]
private noncomputable def box334 : List (Fin 29) := [2,5,9,16,19,23,26]
private noncomputable def box335 : List (Fin 29) := [4,6,8,13,17,21,27]
private noncomputable def box336 : List (Fin 29) := [3,8,12,13,17,21,24]
private noncomputable def box337 : List (Fin 29) := [3,6,8,13,17,22,27]
private noncomputable def box338 : List (Fin 29) := [3,8,13,17,19,20,22]
private noncomputable def box339 : List (Fin 29) := [3,8,12,15,18,20,23]
private noncomputable def box340 : List (Fin 29) := [3,5,7,17,19,23,26]
private noncomputable def box341 : List (Fin 29) := [3,5,8,13,20,23,26]
private noncomputable def box342 : List (Fin 29) := [2,5,11,16,18,22,26]
private noncomputable def box343 : List (Fin 29) := [1,5,12,16,19,22,27]
private noncomputable def box344 : List (Fin 29) := [2,8,12,16,17,19,26]
private noncomputable def box345 : List (Fin 29) := [4,8,10,12,17,19,26]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(232,box323),(10730,box30),(8439,box19),(638,box18),(2378,box324),(696,box325),(2610,box326),(6090,box327),(2784,box328),(1131,box329),(2784,box330),(754,box331),(2320,box332),(1218,box333),(3567,box20),(493,box334),(1856,box335),(1595,box336),(522,box337),(435,box338),(1392,box339),(1160,box340),(1653,box341),(4698,box342),(2755,box343),(87,box344),(899,box345)] [] 15428
private theorem checked50 : leaf50.checkCount tally 6 376740 mask48 pos48 neg5 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq48 checked50
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg5 := SignCertificate.splitExcludes box302 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg5 := SignCertificate.splitExcludes box288 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg5 := SignCertificate.splitExcludes box277 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg5 := SignCertificate.splitExcludes box262 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg5 := SignCertificate.splitExcludes box246 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg5 := SignCertificate.splitExcludes box237 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos14 neg5 := SignCertificate.splitExcludes box220 (by decide) ok38 ok37
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg5 := SignCertificate.splitExcludes box63 (by decide) ok36 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg5 := SignCertificate.splitExcludes box53 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg5 := SignCertificate.splitExcludes box43 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg5 := SignCertificate.splitExcludes box38 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.splitExcludes box31 (by decide) ok8 ok7
private noncomputable def box346 : List (Fin 29) := [1,5,8,13,17,20,26]
private noncomputable def pos51 := box346 :: pos5
private noncomputable def neg51 := box346 :: neg0
private noncomputable def mask51 := fullMask 1 box346 ||| mask5
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box346 ||| a) eq5
private noncomputable def box347 : List (Fin 29) := [3,6,11,15,21,23,25]
private noncomputable def box348 : List (Fin 29) := [2,7,12,19,20,23,25]
private noncomputable def box349 : List (Fin 29) := [2,8,12,15,22,23,25]
private noncomputable def box350 : List (Fin 29) := [4,7,11,12,18,21,27]
private noncomputable def box351 : List (Fin 29) := [4,6,10,12,19,22,27]
private noncomputable def box352 : List (Fin 29) := [3,10,12,15,19,22,24]
private noncomputable def box353 : List (Fin 29) := [3,6,12,16,19,23,25]
private noncomputable def box354 : List (Fin 29) := [3,7,10,12,19,22,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(58,box19),(290,box346),(58,box347),(87,box348),(29,box349),(58,box350),(29,box351),(203,box20),(29,box352),(29,box353),(29,box18),(29,box354)] [(87,box8)] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask5 pos5 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos5 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq5 checked52
private noncomputable def box355 : List (Fin 29) := [1,3,5,15,20,22,25]
private noncomputable def pos53 := box355 :: pos51
private noncomputable def neg53 := box355 :: neg0
private noncomputable def mask53 := fullMask 1 box355 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box355 ||| a) eq51
private noncomputable def box356 : List (Fin 29) := [2,7,11,16,19,23,26]
private noncomputable def box357 : List (Fin 29) := [7,10,12,13,18,21,24]
private noncomputable def box358 : List (Fin 29) := [2,6,11,17,18,21,28]
private noncomputable def box359 : List (Fin 29) := [2,7,12,17,18,21,27]
private noncomputable def box360 : List (Fin 29) := [8,10,11,12,17,19,27]
private noncomputable def box361 : List (Fin 29) := [7,10,11,13,18,19,26]
private noncomputable def box362 : List (Fin 29) := [4,10,11,13,18,19,27]
private noncomputable def box363 : List (Fin 29) := [2,8,12,13,19,22,27]
private noncomputable def box364 : List (Fin 29) := [2,8,11,12,17,24,28]
private noncomputable def box365 : List (Fin 29) := [6,7,10,12,17,21,27]
private noncomputable def box366 : List (Fin 29) := [5,8,10,13,17,21,26]
private noncomputable def box367 : List (Fin 29) := [5,8,11,12,17,19,28]
private noncomputable def box368 : List (Fin 29) := [6,10,11,12,18,19,27]
private noncomputable def box369 : List (Fin 29) := [2,8,11,12,19,24,27]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(58,box356),(58,box357),(261,box20),(522,box355),(29,box358),(29,box359),(29,box360),(87,box361),(29,box362),(87,box363),(145,box18),(58,box364),(29,box365),(145,box366),(58,box367),(29,box368),(29,box369)] [] 406
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box370 : List (Fin 29) := [1,2,5,8,13,26,28]
private noncomputable def pos55 := box370 :: pos53
private noncomputable def neg55 := box370 :: neg0
private noncomputable def mask55 := fullMask 1 box370 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box370 ||| a) eq53
private noncomputable def box371 : List (Fin 29) := [4,6,11,14,21,22,25]
private noncomputable def box372 : List (Fin 29) := [4,12,15,17,19,20,23]
private noncomputable def box373 : List (Fin 29) := [3,7,12,16,20,21,25]
private noncomputable def box374 : List (Fin 29) := [3,6,12,16,20,22,25]
private noncomputable def box375 : List (Fin 29) := [3,7,12,15,18,23,25]
private noncomputable def box376 : List (Fin 29) := [5,9,11,16,17,21,24]
private noncomputable def box377 : List (Fin 29) := [4,10,11,15,17,23,24]
private noncomputable def box378 : List (Fin 29) := [4,9,11,16,17,23,24]
private noncomputable def box379 : List (Fin 29) := [4,10,12,17,19,21,23]
private noncomputable def box380 : List (Fin 29) := [3,9,11,16,18,21,25]
private noncomputable def box381 : List (Fin 29) := [5,10,12,14,19,20,24]
private noncomputable def box382 : List (Fin 29) := [5,10,14,16,18,19,24]
private noncomputable def box383 : List (Fin 29) := [4,9,13,15,19,20,24]
private noncomputable def box384 : List (Fin 29) := [4,7,12,17,19,21,24]
private noncomputable def box385 : List (Fin 29) := [5,6,15,17,19,20,25]
private noncomputable def box386 : List (Fin 29) := [4,11,14,16,17,19,25]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(1653,box371),(4263,box19),(12789,box18),(17052,box370),(3132,box372),(1711,box373),(2610,box374),(377,box375),(812,box376),(4205,box377),(551,box378),(3567,box379),(2871,box380),(3480,box381),(1537,box382),(29,box383),(2175,box384),(870,box385),(5220,box49),(1740,box386)] [] 17052
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box387 : List (Fin 29) := [3,4,11,12,13,20,24]
private noncomputable def pos57 := box387 :: pos55
private noncomputable def neg57 := box387 :: neg0
private noncomputable def mask57 := fullMask 1 box387 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box387 ||| a) eq55
private noncomputable def box388 : List (Fin 29) := [2,6,13,16,21,22,26]
private noncomputable def box389 : List (Fin 29) := [2,6,10,18,21,23,26]
private noncomputable def box390 : List (Fin 29) := [1,10,14,17,19,23,26]
private noncomputable def box391 : List (Fin 29) := [2,8,13,16,19,21,26]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(232,box387),(174,box17),(29,box20),(203,box18),(29,box388),(145,box389),(29,box390),(29,box391)] [(29,box8)] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box392 : List (Fin 29) := [2,5,6,13,17,20,26]
private noncomputable def pos59 := box392 :: pos57
private noncomputable def neg59 := box392 :: neg0
private noncomputable def mask59 : Nat := unionDigits% 29 1 1 seedMask [5,7,8,12,13,18,20] [2,6,11,13,18,19,22] [0,6,9,11,15,23,28] [1,5,8,13,17,20,26] [1,3,5,15,20,22,25] [1,2,5,8,13,26,28] [3,4,11,12,13,20,24] [2,5,6,13,17,20,26]
private theorem cached59 : fullMask 1 box392 ||| mask57 = mask59 := by decide +kernel
private theorem eq59 : fullUnion 1 pos59 = mask59 := (congrArg (fun a => fullMask 1 box392 ||| a) eq57).trans cached59
private noncomputable def box393 : List (Fin 29) := [1,7,9,16,22,23,28]
private noncomputable def box394 : List (Fin 29) := [8,9,10,16,19,22,23]
private noncomputable def box395 : List (Fin 29) := [3,8,12,15,18,21,25]
private noncomputable def box396 : List (Fin 29) := [3,9,12,16,17,21,25]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(116,box19),(203,box392),(29,box393),(87,box20),(29,box394),(174,box18),(116,box104),(58,box395),(29,box396)] [] 203
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box397 : List (Fin 29) := [1,2,6,10,15,25,28]
private noncomputable def pos61 := box397 :: pos59
private noncomputable def neg61 := box397 :: neg0
private noncomputable def mask61 := fullMask 1 box397 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box397 ||| a) eq59
private noncomputable def box398 : List (Fin 29) := [4,8,13,16,18,20,24]
private noncomputable def box399 : List (Fin 29) := [3,8,12,13,19,21,26]
private noncomputable def box400 : List (Fin 29) := [4,5,9,17,19,23,26]
private noncomputable def box401 : List (Fin 29) := [5,8,11,17,19,21,23]
private noncomputable def box402 : List (Fin 29) := [5,8,13,17,19,20,23]
private noncomputable def box403 : List (Fin 29) := [4,8,12,16,19,22,23]
private noncomputable def box404 : List (Fin 29) := [3,7,12,17,19,22,24]
private noncomputable def box405 : List (Fin 29) := [3,5,10,16,20,23,26]
private noncomputable def box406 : List (Fin 29) := [5,8,11,16,17,21,24]
private noncomputable def box407 : List (Fin 29) := [4,7,13,16,18,21,24]
private noncomputable def box408 : List (Fin 29) := [5,7,12,13,18,20,26]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(87,box19),(203,box397),(29,box398),(116,box18),(29,box399),(29,box400),(29,box401),(29,box402),(58,box403),(29,box404),(58,box405),(58,box238),(29,box406),(29,box407),(29,box408)] [] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box409 : List (Fin 29) := [2,5,7,12,19,21,25]
private noncomputable def pos63 := box409 :: pos61
private noncomputable def neg63 := box409 :: neg0
private noncomputable def mask63 := fullMask 1 box409 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box409 ||| a) eq61
private noncomputable def box410 : List (Fin 29) := [6,11,12,15,17,20,23]
private noncomputable def box411 : List (Fin 29) := [3,6,11,17,18,23,25]
private noncomputable def box412 : List (Fin 29) := [1,10,13,16,17,23,27]
private noncomputable def box413 : List (Fin 29) := [3,11,13,15,16,20,26]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(319,box409),(174,box18),(203,box20),(29,box410),(58,box411),(29,box412),(29,box413)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box414 : List (Fin 29) := [1,4,6,8,17,22,28]
private noncomputable def pos65 := box414 :: pos63
private noncomputable def neg65 := box414 :: neg0
private noncomputable def mask65 := fullMask 1 box414 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box414 ||| a) eq63
private noncomputable def box415 : List (Fin 29) := [1,5,17,18,21,24,26]
private noncomputable def box416 : List (Fin 29) := [2,10,12,18,19,20,26]
private noncomputable def box417 : List (Fin 29) := [5,7,11,13,16,21,26]
private noncomputable def box418 : List (Fin 29) := [2,12,13,15,16,23,26]
private noncomputable def box419 : List (Fin 29) := [3,8,13,16,18,20,25]
private noncomputable def box420 : List (Fin 29) := [2,7,13,15,20,23,25]
private noncomputable def box421 : List (Fin 29) := [5,9,12,15,16,19,25]
private noncomputable def box422 : List (Fin 29) := [2,10,13,17,19,22,24]
private noncomputable def box423 : List (Fin 29) := [2,9,11,16,19,23,25]
private noncomputable def box424 : List (Fin 29) := [2,8,11,15,18,23,26]
private noncomputable def box425 : List (Fin 29) := [5,9,12,13,16,23,24]
private noncomputable def box426 : List (Fin 29) := [5,10,12,15,16,20,24]
private noncomputable def box427 : List (Fin 29) := [2,10,13,16,19,20,26]
private noncomputable def box428 : List (Fin 29) := [5,7,11,13,18,20,26]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(29,box415),(812,box416),(2639,box414),(2233,box19),(377,box417),(58,box418),(58,box419),(870,box420),(1247,box421),(406,box18),(29,box422),(464,box423),(290,box424),(174,box425),(174,box147),(348,box144),(174,box426),(87,box427),(464,box428)] [] 2639
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box429 : List (Fin 29) := [4,6,8,11,16,18,23]
private noncomputable def pos67 := box429 :: pos65
private noncomputable def neg67 := box429 :: neg0
private noncomputable def mask67 := fullMask 1 box429 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box429 ||| a) eq65
private noncomputable def box430 : List (Fin 29) := [2,10,11,13,19,20,28]
private noncomputable def box431 : List (Fin 29) := [1,9,13,17,19,22,26]
private noncomputable def box432 : List (Fin 29) := [2,8,12,15,20,21,26]
private noncomputable def box433 : List (Fin 29) := [2,8,12,14,19,22,26]
private noncomputable def box434 : List (Fin 29) := [2,9,10,15,20,22,26]
private noncomputable def box435 : List (Fin 29) := [2,7,11,13,20,22,27]
private noncomputable def box436 : List (Fin 29) := [2,7,13,16,20,22,25]
private noncomputable def box437 : List (Fin 29) := [2,7,12,17,20,22,25]
private noncomputable def box438 : List (Fin 29) := [1,5,10,13,20,26,28]
private noncomputable def box439 : List (Fin 29) := [2,5,8,13,19,25,28]
private noncomputable def box440 : List (Fin 29) := [3,5,11,13,20,25,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(754,box19),(493,box17),(870,box429),(116,box430),(29,box18),(261,box431),(58,box432),(29,box433),(261,box434),(29,box435),(145,box436),(58,box437),(87,box438),(116,box439),(58,box440)] [] 812
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box441 : List (Fin 29) := [2,5,7,9,15,17,28]
private noncomputable def pos69 := box441 :: pos67
private noncomputable def neg69 := box441 :: neg0
private noncomputable def mask69 := fullMask 1 box441 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box441 ||| a) eq67
private noncomputable def box442 : List (Fin 29) := [1,6,13,19,20,23,26]
private noncomputable def box443 : List (Fin 29) := [4,8,11,13,17,22,25]
private noncomputable def box444 : List (Fin 29) := [4,6,12,15,18,20,26]
private noncomputable def box445 : List (Fin 29) := [4,8,11,12,19,22,25]
private noncomputable def box446 : List (Fin 29) := [1,8,13,16,22,23,25]
private noncomputable def box447 : List (Fin 29) := [1,9,13,16,20,23,25]
private noncomputable def box448 : List (Fin 29) := [1,11,12,16,18,23,26]
private noncomputable def box449 : List (Fin 29) := [3,6,12,16,18,22,25]
private noncomputable def box450 : List (Fin 29) := [4,8,11,16,17,21,24]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(174,box19),(203,box441),(116,box442),(29,box443),(58,box444),(87,box445),(29,box446),(29,box447),(29,box448),(29,box18),(29,box449),(29,box450)] [] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box451 : List (Fin 29) := [1,3,5,11,17,24,28]
private noncomputable def pos71 := box451 :: pos69
private noncomputable def neg71 := box451 :: neg0
private noncomputable def mask71 := fullMask 1 box451 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box451 ||| a) eq69
private noncomputable def box452 : List (Fin 29) := [4,8,12,15,16,19,26]
private noncomputable def box453 : List (Fin 29) := [4,8,12,13,19,20,25]
private noncomputable def box454 : List (Fin 29) := [2,9,10,15,18,22,26]
private noncomputable def box455 : List (Fin 29) := [6,10,13,15,16,20,23]
private noncomputable def box456 : List (Fin 29) := [6,9,12,15,16,21,23]
private noncomputable def box457 : List (Fin 29) := [2,8,14,15,20,21,25]
private noncomputable def box458 : List (Fin 29) := [2,8,12,16,20,21,25]
private noncomputable def box459 : List (Fin 29) := [2,6,14,15,20,23,25]
private noncomputable def box460 : List (Fin 29) := [3,6,10,16,19,21,26]
private noncomputable def box461 : List (Fin 29) := [6,8,10,13,15,21,26]
private noncomputable def box462 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def box463 : List (Fin 29) := [4,7,12,13,16,21,26]
private noncomputable def box464 : List (Fin 29) := [4,8,13,15,18,21,23]
private noncomputable def box465 : List (Fin 29) := [3,6,10,13,19,23,26]
private noncomputable def box466 : List (Fin 29) := [4,9,10,13,16,23,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(145,box19),(261,box452),(290,box453),(2639,box451),(87,box454),(2494,box18),(348,box455),(116,box456),(551,box457),(1421,box458),(29,box459),(145,box460),(58,box461),(145,box142),(406,box462),(145,box463),(58,box464),(1392,box465),(203,box466)] [] 2639
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box467 : List (Fin 29) := [1,4,9,12,15,18,28]
private noncomputable def pos73 := box467 :: pos71
private noncomputable def neg73 := box467 :: neg0
private noncomputable def mask73 := fullMask 1 box467 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box467 ||| a) eq71
private noncomputable def box468 : List (Fin 29) := [3,5,8,16,20,24,26]
private noncomputable def box469 : List (Fin 29) := [5,6,8,17,20,21,26]
private noncomputable def box470 : List (Fin 29) := [2,6,8,20,22,23,26]
private noncomputable def box471 : List (Fin 29) := [2,8,12,17,19,22,24]
private noncomputable def box472 : List (Fin 29) := [5,7,11,16,18,20,24]
private noncomputable def box473 : List (Fin 29) := [5,7,11,13,17,21,25]
private noncomputable def box474 : List (Fin 29) := [5,8,11,13,17,20,25]
private noncomputable def box475 : List (Fin 29) := [5,6,11,13,18,22,25]
private noncomputable def box476 : List (Fin 29) := [2,7,11,16,17,23,26]
private noncomputable def box477 : List (Fin 29) := [2,6,11,16,21,23,25]
private noncomputable def box478 : List (Fin 29) := [2,7,13,18,19,21,25]
private noncomputable def box479 : List (Fin 29) := [5,7,8,13,18,23,26]
private noncomputable def box480 : List (Fin 29) := [3,6,8,16,21,22,26]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(638,box19),(406,box468),(58,box469),(1218,box467),(87,box470),(116,box471),(58,box472),(580,box18),(58,box473),(232,box474),(261,box475),(348,box476),(261,box477),(377,box271),(29,box478),(145,box479),(174,box480)] [] 1218
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box481 : List (Fin 29) := [4,5,8,12,15,19,25]
private noncomputable def pos75 := box481 :: pos73
private noncomputable def neg75 := box481 :: neg0
private noncomputable def mask75 : Nat := unionDigits% 29 1 1 mask59 [1,2,6,10,15,25,28] [2,5,7,12,19,21,25] [1,4,6,8,17,22,28] [4,6,8,11,16,18,23] [2,5,7,9,15,17,28] [1,3,5,11,17,24,28] [1,4,9,12,15,18,28] [4,5,8,12,15,19,25]
private theorem cached75 : fullMask 1 box481 ||| mask73 = mask75 := by decide +kernel
private theorem eq75 : fullUnion 1 pos75 = mask75 := (congrArg (fun a => fullMask 1 box481 ||| a) eq73).trans cached75
private noncomputable def box482 : List (Fin 29) := [1,6,11,15,18,23,28]
private noncomputable def box483 : List (Fin 29) := [2,8,12,17,18,20,26]
private noncomputable def box484 : List (Fin 29) := [1,9,10,17,20,23,26]
private noncomputable def box485 : List (Fin 29) := [2,6,10,17,20,22,26]
private noncomputable def box486 : List (Fin 29) := [1,7,11,17,20,23,26]
private noncomputable def box487 : List (Fin 29) := [3,10,13,16,17,22,23]
private noncomputable def box488 : List (Fin 29) := [2,9,12,13,18,22,26]
private noncomputable def box489 : List (Fin 29) := [1,6,13,17,20,23,26]
private noncomputable def box490 : List (Fin 29) := [2,6,9,13,20,22,28]
private noncomputable def box491 : List (Fin 29) := [2,7,11,13,16,22,28]
private noncomputable def box492 : List (Fin 29) := [3,6,10,13,18,20,28]
private noncomputable def box493 : List (Fin 29) := [2,6,11,16,18,23,26]
private noncomputable def box494 : List (Fin 29) := [2,9,13,16,19,21,24]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(29,box482),(1073,box19),(1247,box481),(58,box483),(87,box484),(58,box485),(290,box486),(116,box20),(580,box18),(29,box487),(29,box488),(377,box489),(174,box490),(348,box491),(116,box492),(406,box493),(145,box494)] [(116,box8)] 1218
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box495 : List (Fin 29) := [4,8,11,12,13,19,22]
private noncomputable def pos77 := box495 :: pos75
private noncomputable def neg77 := box495 :: neg0
private noncomputable def mask77 := fullMask 1 box495 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box495 ||| a) eq75
private noncomputable def box496 : List (Fin 29) := [2,6,13,17,18,21,26]
private noncomputable def box497 : List (Fin 29) := [2,8,12,16,18,20,26]
private noncomputable def box498 : List (Fin 29) := [2,6,9,16,18,25,26]
private noncomputable def box499 : List (Fin 29) := [2,6,11,16,20,23,25]
private noncomputable def box500 : List (Fin 29) := [3,5,9,16,20,22,26]
private noncomputable def box501 : List (Fin 29) := [2,6,9,18,20,21,27]
private noncomputable def box502 : List (Fin 29) := [3,6,9,17,19,21,26]
private noncomputable def box503 : List (Fin 29) := [3,6,10,15,18,23,25]
private noncomputable def box504 : List (Fin 29) := [2,6,10,15,19,23,26]
private noncomputable def box505 : List (Fin 29) := [2,7,9,14,20,23,26]
private noncomputable def box506 : List (Fin 29) := [2,5,7,16,20,23,28]
private noncomputable def box507 : List (Fin 29) := [1,6,15,18,20,23,25]
private noncomputable def box508 : List (Fin 29) := [1,6,11,18,20,23,26]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(348,box495),(87,box18),(116,box20),(290,box19),(232,box17),(58,box496),(58,box497),(58,box498),(29,box499),(58,box500),(29,box501),(29,box502),(29,box503),(87,box504),(29,box505),(58,box506),(58,box507),(29,box508)] [] 406
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box509 : List (Fin 29) := [3,5,7,11,13,22,27]
private noncomputable def pos79 := box509 :: pos77
private noncomputable def neg79 := box509 :: neg0
private noncomputable def mask79 := fullMask 1 box509 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box509 ||| a) eq77
private noncomputable def box510 : List (Fin 29) := [6,10,13,15,16,19,23]
private noncomputable def box511 : List (Fin 29) := [1,10,13,15,18,21,26]
private noncomputable def box512 : List (Fin 29) := [2,8,12,17,19,20,25]
private noncomputable def box513 : List (Fin 29) := [2,8,10,15,19,21,26]
private noncomputable def box514 : List (Fin 29) := [1,6,12,18,21,23,25]
private noncomputable def box515 : List (Fin 29) := [1,6,14,17,20,23,25]
private noncomputable def box516 : List (Fin 29) := [6,8,10,16,18,20,23]
private noncomputable def box517 : List (Fin 29) := [1,6,10,18,21,23,26]
private noncomputable def box518 : List (Fin 29) := [2,6,12,14,20,23,25]
private noncomputable def box519 : List (Fin 29) := [2,6,12,17,18,21,26]
private noncomputable def box520 : List (Fin 29) := [1,8,12,15,19,22,26]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(29,box510),(406,box509),(87,box511),(406,box20),(290,box512),(58,box513),(29,box514),(58,box515),(29,box516),(203,box517),(29,box518),(29,box519),(29,box520)] [] 406
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box521 : List (Fin 29) := [2,5,10,17,18,21,22]
private noncomputable def pos81 := box521 :: pos79
private noncomputable def neg81 := box521 :: neg0
private noncomputable def mask81 := fullMask 1 box521 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box521 ||| a) eq79
private noncomputable def box522 : List (Fin 29) := [1,5,8,16,20,25,27]
private noncomputable def box523 : List (Fin 29) := [2,6,11,13,19,23,26]
private noncomputable def box524 : List (Fin 29) := [3,8,11,12,15,24,26]
private noncomputable def box525 : List (Fin 29) := [1,7,11,13,20,25,26]
private noncomputable def box526 : List (Fin 29) := [4,7,11,12,15,23,26]
private noncomputable def box527 : List (Fin 29) := [6,7,11,13,15,20,26]
private noncomputable def box528 : List (Fin 29) := [5,8,10,12,15,20,27]
private noncomputable def box529 : List (Fin 29) := [1,6,12,13,20,23,27]
private noncomputable def box530 : List (Fin 29) := [3,7,11,14,19,20,25]
private noncomputable def box531 : List (Fin 29) := [3,7,11,13,19,20,26]
private noncomputable def box532 : List (Fin 29) := [3,8,12,15,17,19,25]
private noncomputable def box533 : List (Fin 29) := [3,6,8,14,19,23,26]
private noncomputable def box534 : List (Fin 29) := [3,7,8,12,19,22,27]
private noncomputable def box535 : List (Fin 29) := [3,6,7,12,19,25,27]
private noncomputable def box536 : List (Fin 29) := [2,6,8,15,18,23,27]
private noncomputable def box537 : List (Fin 29) := [5,8,11,13,15,21,25]
private noncomputable def box538 : List (Fin 29) := [1,8,11,12,20,23,27]
private noncomputable def box539 : List (Fin 29) := [1,8,12,15,19,23,25]
private noncomputable def box540 : List (Fin 29) := [3,6,8,13,18,23,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(87,box522),(87,box17),(232,box19),(1740,box20),(87,box18),(261,box523),(1537,box521),(87,box524),(551,box525),(87,box526),(290,box527),(58,box528),(348,box529),(58,box530),(145,box531),(203,box532),(406,box533),(203,box534),(319,box535),(29,box536),(58,box537),(290,box538),(232,box539),(174,box540)] [] 1827
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box541 : List (Fin 29) := [1,6,10,11,19,23,26]
private noncomputable def pos83 := box541 :: pos81
private noncomputable def neg83 := box541 :: neg0
private noncomputable def mask83 := fullMask 1 box541 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box541 ||| a) eq81
private noncomputable def box542 : List (Fin 29) := [3,8,12,13,17,19,26]
private noncomputable def box543 : List (Fin 29) := [2,5,7,13,20,25,27]
private noncomputable def box544 : List (Fin 29) := [2,7,9,13,20,21,27]
private noncomputable def box545 : List (Fin 29) := [3,8,10,15,17,20,25]
private noncomputable def box546 : List (Fin 29) := [3,6,12,15,18,20,25]
private noncomputable def box547 : List (Fin 29) := [3,5,7,13,20,22,28]
private noncomputable def box548 : List (Fin 29) := [3,5,8,12,19,22,28]
private noncomputable def box549 : List (Fin 29) := [1,7,12,16,17,21,27]
private noncomputable def box550 : List (Fin 29) := [1,5,11,17,19,22,27]
private noncomputable def box551 : List (Fin 29) := [3,4,8,17,20,22,27]
private noncomputable def box552 : List (Fin 29) := [2,8,13,14,17,21,25]
private noncomputable def box553 : List (Fin 29) := [2,7,12,16,18,22,24]
private noncomputable def box554 : List (Fin 29) := [2,7,11,15,20,22,24]
private noncomputable def box555 : List (Fin 29) := [4,7,12,15,17,21,23]
private noncomputable def box556 : List (Fin 29) := [2,5,13,15,20,21,26]
private noncomputable def box557 : List (Fin 29) := [2,5,8,13,21,23,27]
private noncomputable def box558 : List (Fin 29) := [3,5,11,13,18,21,27]
private noncomputable def box559 : List (Fin 29) := [4,8,10,13,17,20,25]
private noncomputable def box560 : List (Fin 29) := [4,7,11,12,18,21,25]
private noncomputable def box561 : List (Fin 29) := [3,9,12,13,17,21,24]
private noncomputable def box562 : List (Fin 29) := [1,7,12,16,20,22,25]
private noncomputable def box563 : List (Fin 29) := [3,7,9,12,18,22,26]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(1044,box17),(5394,box20),(261,box542),(261,box543),(203,box544),(5858,box541),(1624,box545),(1856,box546),(551,box547),(725,box548),(435,box549),(870,box550),(1798,box18),(1218,box551),(1885,box552),(1856,box553),(406,box554),(87,box555),(1334,box556),(1769,box557),(1160,box558),(232,box559),(783,box560),(58,box561),(29,box562),(261,box563)] [] 7714
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box564 : List (Fin 29) := [1,8,12,17,19,21,24]
private noncomputable def box565 : List (Fin 29) := [1,8,12,16,17,22,25]
private noncomputable def box566 : List (Fin 29) := [2,5,8,10,21,25,27]
private noncomputable def box567 : List (Fin 29) := [3,6,11,15,18,21,24]
private noncomputable def box568 : List (Fin 29) := [3,6,12,15,19,21,23]
private noncomputable def box569 : List (Fin 29) := [3,7,11,13,17,19,26]
private noncomputable def box570 : List (Fin 29) := [2,4,7,15,21,23,27]
private noncomputable def box571 : List (Fin 29) := [2,7,11,15,19,20,25]
private noncomputable def box572 : List (Fin 29) := [1,4,10,13,20,25,27]
private noncomputable def box573 : List (Fin 29) := [3,6,9,11,20,23,26]
private noncomputable def box574 : List (Fin 29) := [1,4,10,19,20,22,27]
private noncomputable def box575 : List (Fin 29) := [2,5,11,14,18,23,26]
private noncomputable def box576 : List (Fin 29) := [1,5,8,15,19,23,28]
private noncomputable def box577 : List (Fin 29) := [2,4,8,11,18,25,28]
private noncomputable def box578 : List (Fin 29) := [1,5,12,17,20,23,25]
private noncomputable def box579 : List (Fin 29) := [3,5,9,13,20,22,26]
private noncomputable def box580 : List (Fin 29) := [5,6,10,12,17,20,26]
private noncomputable def box581 : List (Fin 29) := [1,6,11,17,19,22,26]
private noncomputable def box582 : List (Fin 29) := [4,6,9,13,17,22,25]
private noncomputable def box583 : List (Fin 29) := [2,7,11,13,16,20,27]
private noncomputable def box584 : List (Fin 29) := [1,8,11,15,18,21,26]
private noncomputable def box585 : List (Fin 29) := [3,6,9,13,16,21,27]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(783,box564),(2610,box565),(1102,box566),(6380,box20),(2581,box19),(2436,box567),(3335,box568),(1218,box569),(493,box570),(3857,box331),(1073,box571),(1276,box572),(377,box573),(319,box574),(899,box575),(3364,box576),(2436,box577),(2407,box578),(58,box579),(3045,box580),(841,box581),(1305,box341),(1276,box582),(3219,box18),(2320,box583),(580,box584),(870,box585)] [] 12180
private theorem checked85 : leaf85.checkCount tally 6 376740 mask83 pos83 neg0 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq83 checked85
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box541 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box521 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box509 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box495 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box481 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box467 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box451 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box441 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box429 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box414 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box409 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box397 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box392 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box387 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box370 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box355 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box346 (by decide) ok53 ok52
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box30 (by decide) ok51 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box25 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box21 (by decide) ok3 ok2
private noncomputable def box586 : List (Fin 29) := [4,6,9,12,13,18,23]
private noncomputable def pos86 := box586 :: pos0
private noncomputable def neg86 := box586 :: seedNeg
private noncomputable def mask86 := fullMask 1 box586 ||| mask0
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box586 ||| a) eq0
private noncomputable def box587 : List (Fin 29) := [2,12,15,18,19,20,26]
private noncomputable def box588 : List (Fin 29) := [2,8,11,17,19,22,26]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(203,box19),(29,box587),(29,box18),(174,box17),(232,box586),(58,box40),(116,box588)] [] 203
private theorem checked87 : leaf87.checkCount tally 6 376740 mask0 pos0 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos0 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq0 checked87
private noncomputable def box589 : List (Fin 29) := [1,3,4,12,20,24,26]
private noncomputable def pos88 := box589 :: pos86
private noncomputable def neg88 := box589 :: seedNeg
private noncomputable def mask88 := fullMask 1 box589 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box589 ||| a) eq86
private noncomputable def box590 : List (Fin 29) := [8,9,11,16,19,21,23]
private noncomputable def box591 : List (Fin 29) := [6,7,10,15,16,19,28]
private noncomputable def box592 : List (Fin 29) := [2,6,13,15,16,23,28]
private noncomputable def box593 : List (Fin 29) := [6,9,11,13,17,21,25]
private noncomputable def box594 : List (Fin 29) := [5,11,13,15,17,19,25]
private noncomputable def box595 : List (Fin 29) := [5,8,15,16,19,21,23]
private noncomputable def box596 : List (Fin 29) := [2,10,14,17,19,21,25]
private noncomputable def box597 : List (Fin 29) := [2,11,14,16,20,21,25]
private noncomputable def box598 : List (Fin 29) := [6,10,14,16,17,21,23]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(609,box589),(58,box590),(58,box591),(87,box17),(145,box592),(522,box18),(174,box593),(87,box594),(58,box595),(29,box596),(29,box597),(29,box598)] [(203,box8)] 406
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box599 : List (Fin 29) := [3,5,6,11,13,17,26]
private noncomputable def pos90 := box599 :: pos88
private noncomputable def neg90 := box599 :: seedNeg
private noncomputable def mask90 := fullMask 1 box599 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box599 ||| a) eq88
private noncomputable def box600 : List (Fin 29) := [2,9,11,16,20,23,25]
private noncomputable def box601 : List (Fin 29) := [2,7,13,16,20,23,25]
private noncomputable def box602 : List (Fin 29) := [2,8,12,17,20,22,25]
private noncomputable def box603 : List (Fin 29) := [2,8,14,16,19,22,25]
private noncomputable def box604 : List (Fin 29) := [2,8,16,19,20,21,25]
private noncomputable def box605 : List (Fin 29) := [4,10,12,16,19,20,24]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(203,box599),(174,box19),(29,box600),(232,box18),(29,box601),(87,box602),(29,box603),(29,box604),(29,box605)] [] 203
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box606 : List (Fin 29) := [0,5,10,12,18,22,28]
private noncomputable def pos92 := box606 :: pos90
private noncomputable def neg92 := box606 :: seedNeg
private noncomputable def mask92 := fullMask 1 box606 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box606 ||| a) eq90
private noncomputable def box607 : List (Fin 29) := [1,3,6,10,15,21,28]
private noncomputable def pos93 := box607 :: pos90
private noncomputable def neg93 := box607 :: neg92
private noncomputable def mask93 := fullMask 1 box607 ||| mask90
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box607 ||| a) eq90
private noncomputable def box608 : List (Fin 29) := [2,7,12,17,19,24,25]
private noncomputable def box609 : List (Fin 29) := [4,5,12,16,20,23,25]
private noncomputable def box610 : List (Fin 29) := [3,8,11,13,17,23,26]
private noncomputable def box611 : List (Fin 29) := [4,10,12,13,17,20,26]
private noncomputable def box612 : List (Fin 29) := [2,5,12,19,20,23,26]
private noncomputable def box613 : List (Fin 29) := [2,5,11,18,20,24,26]
private noncomputable def box614 : List (Fin 29) := [5,8,11,16,17,19,26]
private noncomputable def box615 : List (Fin 29) := [5,8,12,16,18,20,24]
private noncomputable def box616 : List (Fin 29) := [5,9,11,13,17,20,26]
private noncomputable def box617 : List (Fin 29) := [4,8,9,13,17,24,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(203,box607),(58,box608),(58,box609),(58,box19),(145,box18),(29,box610),(29,box611),(29,box612),(29,box613),(29,box614),(29,box615),(29,box616),(87,box65),(29,box617)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask90 pos90 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos90 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq90 checked94
private noncomputable def box618 : List (Fin 29) := [2,7,8,13,16,19,25]
private noncomputable def pos95 := box618 :: pos93
private noncomputable def neg95 := box618 :: neg92
private noncomputable def mask95 := fullMask 1 box618 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box618 ||| a) eq93
private noncomputable def box619 : List (Fin 29) := [1,6,12,15,20,23,28]
private noncomputable def box620 : List (Fin 29) := [4,6,9,14,19,23,26]
private noncomputable def box621 : List (Fin 29) := [4,9,13,16,18,22,23]
private noncomputable def box622 : List (Fin 29) := [5,6,14,16,17,20,26]
private noncomputable def box623 : List (Fin 29) := [4,6,10,15,17,23,26]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(29,box619),(203,box19),(116,box620),(232,box618),(174,box606),(29,box621),(29,box622),(29,box623)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box624 : List (Fin 29) := [2,6,9,11,13,19,26]
private noncomputable def pos97 := box624 :: pos95
private noncomputable def neg97 := box624 :: neg92
private noncomputable def mask97 := fullMask 1 box624 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box624 ||| a) eq95
private noncomputable def box625 : List (Fin 29) := [3,7,14,15,20,22,24]
private noncomputable def box626 : List (Fin 29) := [4,7,11,16,18,23,24]
private noncomputable def box627 : List (Fin 29) := [4,8,13,17,18,20,24]
private noncomputable def box628 : List (Fin 29) := [4,8,14,17,18,22,23]
private noncomputable def box629 : List (Fin 29) := [4,9,12,16,20,21,23]
private noncomputable def box630 : List (Fin 29) := [4,8,12,16,20,22,23]
private noncomputable def box631 : List (Fin 29) := [4,8,12,14,16,23,25]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(522,box19),(609,box624),(145,box606),(464,box17),(29,box625),(29,box626),(29,box627),(348,box628),(58,box395),(29,box629),(87,box18),(58,box86),(87,box630),(29,box631)] [] 609
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box632 : List (Fin 29) := [2,4,8,16,19,20,23]
private noncomputable def pos99 := box632 :: pos97
private noncomputable def neg99 := box632 :: neg92
private noncomputable def mask99 : Nat := unionDigits% 29 1 1 seedMask [0,4,9,14,16,24,28] [4,6,9,12,13,18,23] [1,3,4,12,20,24,26] [3,5,6,11,13,17,26] [1,3,6,10,15,21,28] [2,7,8,13,16,19,25] [2,6,9,11,13,19,26] [2,4,8,16,19,20,23]
private theorem cached99 : fullMask 1 box632 ||| mask97 = mask99 := by decide +kernel
private theorem eq99 : fullUnion 1 pos99 = mask99 := (congrArg (fun a => fullMask 1 box632 ||| a) eq97).trans cached99
private noncomputable def box633 : List (Fin 29) := [2,6,13,15,18,24,26]
private noncomputable def box634 : List (Fin 29) := [1,6,11,15,19,26,27]
private noncomputable def box635 : List (Fin 29) := [4,6,9,15,17,25,26]
private noncomputable def box636 : List (Fin 29) := [5,6,12,13,16,25,26]
private noncomputable def box637 : List (Fin 29) := [6,7,10,12,17,23,26]
private noncomputable def box638 : List (Fin 29) := [4,9,12,13,15,23,26]
private noncomputable def box639 : List (Fin 29) := [4,8,11,13,15,25,26]
private noncomputable def box640 : List (Fin 29) := [6,8,11,13,17,21,25]
private noncomputable def box641 : List (Fin 29) := [3,9,11,14,17,21,26]
private noncomputable def box642 : List (Fin 29) := [3,7,12,14,17,22,26]
private noncomputable def box643 : List (Fin 29) := [3,7,12,13,18,22,26]
private noncomputable def box644 : List (Fin 29) := [3,7,11,13,17,24,26]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(29,box633),(58,box634),(551,box19),(783,box632),(58,box635),(29,box636),(29,box637),(348,box17),(203,box18),(464,box606),(145,box638),(174,box639),(232,box640),(29,box641),(29,box642),(116,box643),(87,box644)] [] 812
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box645 : List (Fin 29) := [2,4,8,13,16,21,26]
private noncomputable def pos101 := box645 :: pos99
private noncomputable def neg101 := box645 :: neg92
private noncomputable def mask101 := fullMask 1 box645 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box645 ||| a) eq99
private noncomputable def box646 : List (Fin 29) := [6,10,12,15,17,19,24]
private noncomputable def box647 : List (Fin 29) := [3,6,11,16,20,22,25]
private noncomputable def box648 : List (Fin 29) := [3,6,11,14,20,24,25]
private noncomputable def box649 : List (Fin 29) := [3,8,12,17,19,20,25]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(29,box19),(203,box645),(58,box646),(174,box18),(174,box606),(29,box17),(87,box647),(58,box648),(29,box649)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box650 : List (Fin 29) := [2,4,8,11,16,23,26]
private noncomputable def pos103 := box650 :: pos101
private noncomputable def neg103 := box650 :: neg92
private noncomputable def mask103 := fullMask 1 box650 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box650 ||| a) eq101
private noncomputable def box651 : List (Fin 29) := [5,9,12,13,17,20,25]
private noncomputable def box652 : List (Fin 29) := [3,6,12,17,20,21,25]
private noncomputable def box653 : List (Fin 29) := [6,9,12,15,17,19,24]
private noncomputable def box654 : List (Fin 29) := [6,7,13,15,18,20,24]
private noncomputable def box655 : List (Fin 29) := [1,8,14,18,19,20,28]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(116,box19),(29,box651),(58,box17),(203,box650),(116,box606),(87,box18),(87,box652),(58,box653),(58,box654),(29,box655)] [] 203
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box656 : List (Fin 29) := [1,4,6,14,19,22,26]
private noncomputable def pos105 := box656 :: pos103
private noncomputable def neg105 := box656 :: neg92
private noncomputable def mask105 := fullMask 1 box656 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box656 ||| a) eq103
private noncomputable def box657 : List (Fin 29) := [3,9,11,17,18,20,25]
private noncomputable def box658 : List (Fin 29) := [3,9,12,14,16,24,25]
private noncomputable def box659 : List (Fin 29) := [2,9,12,16,20,21,25]
private noncomputable def box660 : List (Fin 29) := [3,9,12,13,20,21,25]
private noncomputable def box661 : List (Fin 29) := [2,8,10,13,17,24,27]
private noncomputable def box662 : List (Fin 29) := [2,8,11,16,17,21,27]
private noncomputable def box663 : List (Fin 29) := [3,9,11,14,16,20,27]
private noncomputable def box664 : List (Fin 29) := [3,7,13,15,16,20,27]
private noncomputable def box665 : List (Fin 29) := [7,9,12,13,17,20,24]
private noncomputable def box666 : List (Fin 29) := [6,8,13,15,16,20,24]
private noncomputable def box667 : List (Fin 29) := [2,8,12,13,18,25,26]
private noncomputable def box668 : List (Fin 29) := [3,8,11,12,16,21,28]
private noncomputable def box669 : List (Fin 29) := [4,8,11,13,16,24,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(754,box19),(2001,box656),(957,box606),(232,box657),(29,box658),(348,box659),(58,box660),(203,box661),(145,box662),(348,box17),(87,box18),(174,box663),(58,box664),(493,box665),(203,box666),(145,box667),(116,box668),(261,box669)] [(725,box8)] 1421
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box670 : List (Fin 29) := [4,6,9,13,16,19,22]
private noncomputable def pos107 := box670 :: pos105
private noncomputable def neg107 := box670 :: neg92
private noncomputable def mask107 := fullMask 1 box670 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box670 ||| a) eq105
private noncomputable def box671 : List (Fin 29) := [2,6,8,19,20,23,27]
private noncomputable def box672 : List (Fin 29) := [2,7,12,15,18,23,26]
private noncomputable def box673 : List (Fin 29) := [2,8,12,14,17,24,26]
private noncomputable def box674 : List (Fin 29) := [2,8,12,15,18,24,25]
private noncomputable def box675 : List (Fin 29) := [2,8,12,16,18,23,25]
private noncomputable def box676 : List (Fin 29) := [1,8,12,15,19,25,26]
private noncomputable def box677 : List (Fin 29) := [1,8,12,16,19,24,26]
private noncomputable def box678 : List (Fin 29) := [1,7,11,17,20,25,26]
private noncomputable def box679 : List (Fin 29) := [2,5,8,12,19,26,28]
private noncomputable def box680 : List (Fin 29) := [3,8,12,15,19,20,25]
private noncomputable def box681 : List (Fin 29) := [2,7,11,16,20,23,25]
private noncomputable def box682 : List (Fin 29) := [2,7,12,17,19,21,26]
private noncomputable def box683 : List (Fin 29) := [2,8,13,18,19,20,26]
private noncomputable def box684 : List (Fin 29) := [2,8,11,16,19,20,27]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(29,box671),(3074,box19),(3538,box670),(58,box672),(29,box673),(290,box674),(348,box675),(1160,box424),(1247,box606),(1537,box17),(29,box676),(145,box677),(754,box678),(754,box679),(174,box680),(116,box681),(174,box682),(145,box683),(145,box684)] [(290,box20)] 3248
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box685 : List (Fin 29) := [1,4,7,8,11,25,28]
private noncomputable def pos109 := box685 :: pos107
private noncomputable def neg109 := box685 :: neg92
private noncomputable def mask109 := fullMask 1 box685 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box685 ||| a) eq107
private noncomputable def box686 : List (Fin 29) := [5,9,11,16,18,20,23]
private noncomputable def box687 : List (Fin 29) := [5,8,12,15,19,20,23]
private noncomputable def box688 : List (Fin 29) := [5,9,13,14,18,20,23]
private noncomputable def box689 : List (Fin 29) := [2,9,13,15,17,21,26]
private noncomputable def box690 : List (Fin 29) := [2,9,11,15,17,22,26]
private noncomputable def box691 : List (Fin 29) := [2,9,13,16,17,22,25]
private noncomputable def box692 : List (Fin 29) := [3,6,13,16,19,22,24]
private noncomputable def box693 : List (Fin 29) := [2,6,13,16,18,22,26]
private noncomputable def box694 : List (Fin 29) := [5,8,12,14,17,20,24]
private noncomputable def box695 : List (Fin 29) := [4,10,15,16,17,20,23]
private noncomputable def box696 : List (Fin 29) := [2,9,14,17,19,20,25]
private noncomputable def box697 : List (Fin 29) := [2,6,13,17,19,21,26]
private noncomputable def box698 : List (Fin 29) := [6,11,12,16,17,19,23]
private noncomputable def box699 : List (Fin 29) := [1,5,13,17,19,23,27]
private noncomputable def box700 : List (Fin 29) := [2,5,12,17,19,23,26]
private noncomputable def box701 : List (Fin 29) := [6,12,14,15,17,20,22]
private noncomputable def box702 : List (Fin 29) := [3,6,14,15,19,20,26]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(464,box19),(551,box685),(145,box686),(116,box687),(58,box688),(29,box689),(29,box690),(29,box691),(87,box692),(232,box693),(116,box18),(58,box606),(29,box455),(58,box694),(58,box695),(29,box696),(116,box697),(29,box698),(29,box699),(145,box700),(58,box701),(58,box702)] [] 609
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box703 : List (Fin 29) := [1,3,5,8,16,26,28]
private noncomputable def pos111 := box703 :: pos109
private noncomputable def neg111 := box703 :: neg92
private noncomputable def mask111 := fullMask 1 box703 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box703 ||| a) eq109
private noncomputable def box704 : List (Fin 29) := [2,5,11,13,20,23,27]
private noncomputable def box705 : List (Fin 29) := [2,10,13,17,20,22,23]
private noncomputable def box706 : List (Fin 29) := [2,7,13,17,19,21,25]
private noncomputable def box707 : List (Fin 29) := [2,6,12,17,19,23,25]
private noncomputable def box708 : List (Fin 29) := [6,9,11,15,17,19,24]
private noncomputable def box709 : List (Fin 29) := [4,10,11,13,18,21,24]
private noncomputable def box710 : List (Fin 29) := [6,9,12,14,17,20,23]
private noncomputable def box711 : List (Fin 29) := [2,8,13,15,19,21,25]
private noncomputable def box712 : List (Fin 29) := [2,7,12,15,20,22,25]
private noncomputable def box713 : List (Fin 29) := [5,7,11,15,19,20,24]
private noncomputable def box714 : List (Fin 29) := [2,6,10,15,20,23,26]
private noncomputable def box715 : List (Fin 29) := [2,7,11,13,20,23,26]
private noncomputable def box716 : List (Fin 29) := [4,9,11,16,17,20,24]
private noncomputable def box717 : List (Fin 29) := [4,10,11,15,16,20,25]
private noncomputable def box718 : List (Fin 29) := [1,10,13,15,20,23,25]
private noncomputable def box719 : List (Fin 29) := [4,11,13,15,16,20,24]
private noncomputable def box720 : List (Fin 29) := [4,7,11,15,19,21,24]
private noncomputable def box721 : List (Fin 29) := [2,6,11,14,20,21,27]
private noncomputable def box722 : List (Fin 29) := [4,6,11,15,19,21,25]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(725,box704),(2175,box19),(8323,box703),(319,box705),(406,box706),(4118,box707),(6148,box18),(812,box606),(261,box708),(4263,box709),(2349,box710),(812,box711),(1856,box712),(58,box713),(580,box714),(232,box715),(377,box716),(174,box717),(812,box718),(1566,box719),(435,box720),(87,box721),(957,box722)] [] 9135
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box723 : List (Fin 29) := [2,5,8,11,13,17,28]
private noncomputable def pos113 := box723 :: pos111
private noncomputable def neg113 := box723 :: neg92
private noncomputable def mask113 := fullMask 1 box723 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box723 ||| a) eq111
private noncomputable def box724 : List (Fin 29) := [3,9,12,16,18,19,25]
private noncomputable def box725 : List (Fin 29) := [1,6,12,18,22,24,25]
private noncomputable def box726 : List (Fin 29) := [1,7,12,17,21,24,25]
private noncomputable def box727 : List (Fin 29) := [3,7,9,17,19,22,25]
private noncomputable def box728 : List (Fin 29) := [1,7,15,16,19,22,26]
private noncomputable def box729 : List (Fin 29) := [4,7,9,15,18,22,25]
private noncomputable def box730 : List (Fin 29) := [1,6,13,16,20,23,26]
private noncomputable def box731 : List (Fin 29) := [4,7,12,16,19,21,23]
private noncomputable def box732 : List (Fin 29) := [4,6,9,12,20,23,26]
private noncomputable def box733 : List (Fin 29) := [3,4,12,17,20,23,26]
private noncomputable def box734 : List (Fin 29) := [1,7,10,18,20,24,26]
private noncomputable def box735 : List (Fin 29) := [1,9,11,18,20,23,25]
private noncomputable def box736 : List (Fin 29) := [4,6,11,14,19,20,26]
private noncomputable def box737 : List (Fin 29) := [3,7,12,16,18,20,25]
private noncomputable def box738 : List (Fin 29) := [4,6,9,17,18,23,25]
private noncomputable def box739 : List (Fin 29) := [4,6,10,15,18,22,25]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(1160,box19),(174,box724),(1421,box723),(174,box725),(58,box726),(232,box727),(348,box728),(261,box18),(174,box729),(580,box730),(203,box731),(319,box732),(58,box733),(29,box734),(232,box735),(87,box736),(116,box737),(29,box738),(232,box739)] [] 1421
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box740 : List (Fin 29) := [1,2,6,13,21,25,27]
private noncomputable def pos115 := box740 :: pos113
private noncomputable def neg115 := box740 :: neg92
private noncomputable def mask115 : Nat := unionDigits% 29 1 1 mask99 [2,4,8,13,16,21,26] [2,4,8,11,16,23,26] [1,4,6,14,19,22,26] [4,6,9,13,16,19,22] [1,4,7,8,11,25,28] [1,3,5,8,16,26,28] [2,5,8,11,13,17,28] [1,2,6,13,21,25,27]
private theorem cached115 : fullMask 1 box740 ||| mask113 = mask115 := by decide +kernel
private theorem eq115 : fullUnion 1 pos115 = mask115 := (congrArg (fun a => fullMask 1 box740 ||| a) eq113).trans cached115
private noncomputable def box741 : List (Fin 29) := [8,9,10,16,17,20,23]
private noncomputable def box742 : List (Fin 29) := [5,8,13,14,17,20,23]
private noncomputable def box743 : List (Fin 29) := [4,8,14,16,17,20,23]
private noncomputable def box744 : List (Fin 29) := [3,8,13,14,17,19,26]
private noncomputable def box745 : List (Fin 29) := [3,9,11,15,17,19,26]
private noncomputable def box746 : List (Fin 29) := [4,7,11,16,19,20,24]
private noncomputable def box747 : List (Fin 29) := [3,8,9,15,16,24,26]
private noncomputable def box748 : List (Fin 29) := [4,8,9,15,19,22,24]
private noncomputable def box749 : List (Fin 29) := [3,8,11,14,15,22,26]
private noncomputable def box750 : List (Fin 29) := [3,7,9,14,17,23,26]
private noncomputable def box751 : List (Fin 29) := [4,8,12,14,17,20,24]
private noncomputable def box752 : List (Fin 29) := [7,9,10,15,16,20,24]
private noncomputable def box753 : List (Fin 29) := [7,8,10,15,19,20,23]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(29,box741),(1508,box606),(1624,box740),(116,box742),(348,box743),(87,box744),(377,box745),(899,box746),(290,box747),(232,box748),(348,box749),(522,box750),(145,box751),(58,box752),(29,box753),(116,box18)] [] 1624
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box754 : List (Fin 29) := [2,6,8,11,17,23,26]
private noncomputable def pos117 := box754 :: pos115
private noncomputable def neg117 := box754 :: neg92
private noncomputable def mask117 := fullMask 1 box754 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box754 ||| a) eq115
private noncomputable def box755 : List (Fin 29) := [4,9,13,15,18,20,22]
private noncomputable def box756 : List (Fin 29) := [3,8,12,15,16,20,25]
private noncomputable def box757 : List (Fin 29) := [4,7,11,14,19,20,24]
private noncomputable def box758 : List (Fin 29) := [4,6,12,16,19,20,24]
private noncomputable def box759 : List (Fin 29) := [1,9,13,16,20,21,25]
private noncomputable def box760 : List (Fin 29) := [4,9,11,13,16,20,25]
private noncomputable def box761 : List (Fin 29) := [1,4,13,16,19,23,28]
private noncomputable def box762 : List (Fin 29) := [2,4,9,16,18,24,28]
private noncomputable def box763 : List (Fin 29) := [4,7,11,13,16,20,26]
private noncomputable def box764 : List (Fin 29) := [3,5,13,15,19,21,25]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(116,box19),(174,box754),(58,box17),(87,box606),(87,box18),(29,box755),(29,box756),(29,box757),(29,box758),(29,box759),(29,box760),(29,box761),(29,box762),(29,box763),(58,box764)] [] 203
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box765 : List (Fin 29) := [1,5,8,13,16,23,28]
private noncomputable def pos119 := box765 :: pos117
private noncomputable def neg119 := box765 :: neg92
private noncomputable def mask119 := fullMask 1 box765 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box765 ||| a) eq117
private noncomputable def box766 : List (Fin 29) := [2,7,12,16,19,20,25]
private noncomputable def box767 : List (Fin 29) := [3,6,11,12,18,22,26]
private noncomputable def box768 : List (Fin 29) := [2,6,11,18,19,21,25]
private noncomputable def box769 : List (Fin 29) := [4,6,12,15,18,20,24]
private noncomputable def box770 : List (Fin 29) := [4,6,11,15,17,21,24]
private noncomputable def box771 : List (Fin 29) := [2,7,10,15,19,22,25]
private noncomputable def box772 : List (Fin 29) := [3,7,9,15,17,21,26]
private noncomputable def box773 : List (Fin 29) := [2,6,9,17,20,24,25]
private noncomputable def box774 : List (Fin 29) := [2,9,12,15,17,20,25]
private noncomputable def box775 : List (Fin 29) := [2,4,11,17,19,24,26]
private noncomputable def box776 : List (Fin 29) := [2,4,6,16,20,25,28]
private noncomputable def box777 : List (Fin 29) := [3,5,11,15,19,20,26]
private noncomputable def box778 : List (Fin 29) := [4,6,10,14,17,20,26]
private noncomputable def box779 : List (Fin 29) := [2,4,8,11,20,26,28]
private noncomputable def box780 : List (Fin 29) := [4,7,11,15,18,20,23]
private noncomputable def box781 : List (Fin 29) := [4,7,9,11,19,20,27]
private noncomputable def box782 : List (Fin 29) := [4,6,10,13,18,20,26]
private noncomputable def box783 : List (Fin 29) := [1,7,11,18,20,22,25]
private noncomputable def box784 : List (Fin 29) := [4,6,9,12,19,22,26]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(14587,box19),(20735,box765),(2987,box766),(2030,box192),(4785,box767),(7627,box18),(1914,box17),(3915,box768),(1189,box769),(2088,box770),(4118,box771),(2349,box772),(290,box773),(6554,box774),(4785,box775),(116,box776),(1218,box777),(2030,box778),(174,box779),(2204,box780),(725,box781),(2204,box782),(1015,box783),(5394,box784)] [] 22939
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box785 : List (Fin 29) := [1,9,11,15,19,22,24]
private noncomputable def box786 : List (Fin 29) := [2,8,12,14,18,22,23]
private noncomputable def box787 : List (Fin 29) := [1,4,15,16,20,21,27]
private noncomputable def box788 : List (Fin 29) := [2,4,12,15,18,21,27]
private noncomputable def box789 : List (Fin 29) := [3,7,12,13,17,20,24]
private noncomputable def box790 : List (Fin 29) := [4,7,8,11,19,24,25]
private noncomputable def box791 : List (Fin 29) := [2,5,8,16,20,24,26]
private noncomputable def box792 : List (Fin 29) := [2,4,11,14,21,23,26]
private noncomputable def box793 : List (Fin 29) := [1,6,14,16,19,21,25]
private noncomputable def box794 : List (Fin 29) := [1,6,13,17,19,23,24]
private noncomputable def box795 : List (Fin 29) := [1,6,13,16,18,21,26]
private noncomputable def box796 : List (Fin 29) := [4,8,9,13,17,19,26]
private noncomputable def box797 : List (Fin 29) := [2,4,9,13,18,24,28]
private noncomputable def box798 : List (Fin 29) := [4,8,10,13,16,20,24]
private noncomputable def box799 : List (Fin 29) := [2,7,8,13,19,23,27]
private noncomputable def box800 : List (Fin 29) := [4,7,9,11,16,20,27]
private noncomputable def box801 : List (Fin 29) := [2,4,9,18,20,23,26]
private noncomputable def box802 : List (Fin 29) := [3,6,8,12,20,23,26]
private noncomputable def box803 : List (Fin 29) := [3,6,8,15,18,23,25]
private noncomputable def box804 : List (Fin 29) := [3,6,9,15,18,21,25]
private noncomputable def box805 : List (Fin 29) := [2,7,9,15,19,23,25]
private noncomputable def box806 : List (Fin 29) := [3,6,9,13,19,22,25]
private noncomputable def box807 : List (Fin 29) := [2,8,11,14,16,20,26]
private noncomputable def box808 : List (Fin 29) := [1,6,11,16,19,23,25]
private noncomputable def box809 : List (Fin 29) := [2,8,12,15,17,22,23]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(16472,box785),(2349,box786),(638,box787),(21982,box788),(64467,box17),(8265,box789),(2639,box790),(5481,box791),(26651,box792),(10382,box793),(33002,box794),(20010,box795),(60697,box19),(20242,box796),(5481,box797),(9251,box798),(71340,box606),(9222,box799),(48749,box800),(5655,box801),(22040,box802),(13543,box803),(928,box804),(7946,box805),(35815,box806),(41209,box807),(5568,box808),(15312,box809)] [] 141288
private theorem checked121 : leaf121.checkCount tally 6 376740 mask119 pos119 neg92 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq119 checked121
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg92 := SignCertificate.splitExcludes box765 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg92 := SignCertificate.splitExcludes box754 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg92 := SignCertificate.splitExcludes box740 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg92 := SignCertificate.splitExcludes box723 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg92 := SignCertificate.splitExcludes box703 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg92 := SignCertificate.splitExcludes box685 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg92 := SignCertificate.splitExcludes box670 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg92 := SignCertificate.splitExcludes box656 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg92 := SignCertificate.splitExcludes box650 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg92 := SignCertificate.splitExcludes box645 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg92 := SignCertificate.splitExcludes box632 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg92 := SignCertificate.splitExcludes box624 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg92 := SignCertificate.splitExcludes box618 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos90 neg92 := SignCertificate.splitExcludes box607 (by decide) ok95 ok94
private noncomputable def box810 : List (Fin 29) := [1,5,7,11,13,19,28]
private noncomputable def pos122 := box810 :: pos92
private noncomputable def neg122 := box810 :: seedNeg
private noncomputable def mask122 := fullMask 1 box810 ||| mask92
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box810 ||| a) eq92
private noncomputable def box811 : List (Fin 29) := [2,9,13,15,17,22,26]
private noncomputable def box812 : List (Fin 29) := [2,6,13,16,18,23,26]
private noncomputable def box813 : List (Fin 29) := [2,8,12,17,18,23,25]
private noncomputable def box814 : List (Fin 29) := [3,6,9,16,20,22,26]
private noncomputable def box815 : List (Fin 29) := [4,7,9,15,20,22,25]
private noncomputable def box816 : List (Fin 29) := [4,6,9,16,19,24,25]
private noncomputable def box817 : List (Fin 29) := [3,9,12,15,17,20,26]
private noncomputable def box818 : List (Fin 29) := [4,6,10,16,17,22,26]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(174,box19),(203,box810),(29,box18),(29,box811),(58,box812),(116,box813),(29,box630),(29,box225),(58,box814),(29,box815),(29,box816),(29,box817),(29,box818)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask92 pos92 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos92 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq92 checked123
private noncomputable def box819 : List (Fin 29) := [0,10,14,16,18,21,22]
private noncomputable def pos124 := box819 :: pos122
private noncomputable def neg124 := box819 :: seedNeg
private noncomputable def mask124 := fullMask 1 box819 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box819 ||| a) eq122
private noncomputable def box820 : List (Fin 29) := [1,4,9,11,18,22,26]
private noncomputable def pos125 := box820 :: pos122
private noncomputable def neg125 := box820 :: neg124
private noncomputable def mask125 := fullMask 1 box820 ||| mask122
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box820 ||| a) eq122
private noncomputable def box821 : List (Fin 29) := [3,8,13,16,19,21,24]
private noncomputable def box822 : List (Fin 29) := [3,8,11,14,17,20,27]
private noncomputable def box823 : List (Fin 29) := [3,7,11,14,16,20,28]
private noncomputable def box824 : List (Fin 29) := [5,7,13,14,17,23,24]
private noncomputable def box825 : List (Fin 29) := [6,7,12,14,17,23,24]
private noncomputable def box826 : List (Fin 29) := [2,6,8,13,20,24,28]
private noncomputable def box827 : List (Fin 29) := [6,8,13,14,16,20,25]
private noncomputable def box828 : List (Fin 29) := [6,7,13,16,18,20,24]
private noncomputable def box829 : List (Fin 29) := [3,6,11,13,16,24,27]
private noncomputable def box830 : List (Fin 29) := [3,6,12,14,19,20,27]
private noncomputable def box831 : List (Fin 29) := [5,8,12,15,18,20,24]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(522,box19),(1653,box820),(783,box17),(58,box821),(435,box819),(116,box822),(29,box823),(87,box824),(29,box825),(377,box826),(232,box827),(87,box828),(174,box829),(116,box830),(232,box831)] [(551,box8),(174,box606)] 1015
private theorem checked126 : leaf126.checkCount tally 6 376740 mask122 pos122 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos122 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq122 checked126
private noncomputable def box832 : List (Fin 29) := [2,6,11,13,18,20,22]
private noncomputable def pos127 := box832 :: pos125
private noncomputable def neg127 := box832 :: neg124
private noncomputable def mask127 : Nat := unionDigits% 29 1 1 seedMask [0,4,9,14,16,24,28] [4,6,9,12,13,18,23] [1,3,4,12,20,24,26] [3,5,6,11,13,17,26] [0,5,10,12,18,22,28] [1,5,7,11,13,19,28] [1,4,9,11,18,22,26] [2,6,11,13,18,20,22]
private theorem cached127 : fullMask 1 box832 ||| mask125 = mask127 := by decide +kernel
private theorem eq127 : fullUnion 1 pos127 = mask127 := (congrArg (fun a => fullMask 1 box832 ||| a) eq125).trans cached127
private noncomputable def box833 : List (Fin 29) := [4,9,11,12,16,23,26]
private noncomputable def box834 : List (Fin 29) := [3,8,13,16,18,19,26]
private noncomputable def box835 : List (Fin 29) := [4,8,9,12,19,23,26]
private noncomputable def box836 : List (Fin 29) := [4,8,10,15,16,21,26]
private noncomputable def box837 : List (Fin 29) := [4,9,12,15,16,23,24]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(174,box19),(203,box832),(203,box17),(29,box833),(29,box18),(29,box834),(116,box835),(29,box836),(29,box837)] [] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box838 : List (Fin 29) := [1,3,5,11,19,23,28]
private noncomputable def pos129 := box838 :: pos127
private noncomputable def neg129 := box838 :: neg124
private noncomputable def mask129 := fullMask 1 box838 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box838 ||| a) eq127
private noncomputable def box839 : List (Fin 29) := [2,6,12,13,17,25,27]
private noncomputable def box840 : List (Fin 29) := [2,9,12,13,17,25,26]
private noncomputable def box841 : List (Fin 29) := [5,8,9,13,17,24,25]
private noncomputable def box842 : List (Fin 29) := [6,10,11,13,16,20,25]
private noncomputable def box843 : List (Fin 29) := [6,7,10,12,18,21,26]
private noncomputable def box844 : List (Fin 29) := [6,8,11,12,17,20,26]
private noncomputable def box845 : List (Fin 29) := [5,7,8,13,17,25,26]
private noncomputable def box846 : List (Fin 29) := [3,8,10,13,16,25,26]
private noncomputable def box847 : List (Fin 29) := [6,8,10,14,15,21,26]
private noncomputable def box848 : List (Fin 29) := [2,8,10,15,17,25,26]
private noncomputable def box849 : List (Fin 29) := [7,8,10,13,16,20,26]
private noncomputable def box850 : List (Fin 29) := [4,6,10,13,17,24,26]
private noncomputable def box851 : List (Fin 29) := [6,7,10,13,15,23,26]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(1305,box838),(87,box19),(638,box18),(580,box819),(87,box839),(87,box840),(87,box841),(145,box842),(116,box443),(87,box843),(145,box844),(87,box845),(58,box846),(58,box847),(145,box848),(29,box849),(58,box850),(58,box851)] [(493,box606)] 812
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box852 : List (Fin 29) := [2,5,8,12,16,20,26]
private noncomputable def pos131 := box852 :: pos129
private noncomputable def neg131 := box852 :: neg124
private noncomputable def mask131 := fullMask 1 box852 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box852 ||| a) eq129
private noncomputable def box853 : List (Fin 29) := [4,6,9,11,17,23,28]
private noncomputable def box854 : List (Fin 29) := [4,7,11,13,17,23,25]
private noncomputable def box855 : List (Fin 29) := [4,7,10,13,19,22,25]
private noncomputable def box856 : List (Fin 29) := [1,8,11,13,19,24,28]
private noncomputable def box857 : List (Fin 29) := [4,9,11,15,18,19,25]
private noncomputable def box858 : List (Fin 29) := [4,11,13,15,18,19,24]
private noncomputable def box859 : List (Fin 29) := [4,6,9,15,19,23,25]
private noncomputable def box860 : List (Fin 29) := [1,6,13,16,18,23,28]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(87,box819),(377,box19),(435,box852),(58,box17),(58,box853),(29,box854),(174,box855),(29,box856),(29,box857),(29,box858),(116,box859),(145,box18),(145,box860)] [(29,box8)] 406
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box861 : List (Fin 29) := [3,4,6,10,16,23,25]
private noncomputable def pos133 := box861 :: pos131
private noncomputable def neg133 := box861 :: neg124
private noncomputable def mask133 := fullMask 1 box861 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box861 ||| a) eq131
private noncomputable def box862 : List (Fin 29) := [2,5,14,16,20,22,26]
private noncomputable def box863 : List (Fin 29) := [2,8,11,13,17,21,28]
private noncomputable def box864 : List (Fin 29) := [1,8,11,15,20,21,28]
private noncomputable def box865 : List (Fin 29) := [1,8,13,14,20,21,28]
private noncomputable def box866 : List (Fin 29) := [2,10,13,15,18,20,26]
private noncomputable def box867 : List (Fin 29) := [1,8,12,15,19,24,26]
private noncomputable def box868 : List (Fin 29) := [2,7,12,13,19,24,26]
private noncomputable def box869 : List (Fin 29) := [2,7,11,18,19,20,27]
private noncomputable def box870 : List (Fin 29) := [2,9,11,13,19,20,28]
private noncomputable def box871 : List (Fin 29) := [2,5,10,12,20,24,28]
private noncomputable def box872 : List (Fin 29) := [2,5,9,13,19,24,28]
private noncomputable def box873 : List (Fin 29) := [1,5,13,18,21,24,26]
private noncomputable def box874 : List (Fin 29) := [1,5,11,17,20,24,27]
private noncomputable def box875 : List (Fin 29) := [2,8,11,13,20,21,27]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(58,box862),(4176,box861),(58,box863),(1943,box18),(1566,box819),(725,box864),(87,box865),(1044,box17),(377,box866),(1508,box867),(116,box868),(29,box869),(667,box870),(29,box871),(1044,box872),(29,box873),(406,box874),(1276,box875)] [] 3654
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box876 : List (Fin 29) := [1,5,8,13,17,23,25]
private noncomputable def pos135 := box876 :: pos133
private noncomputable def neg135 := box876 :: neg124
private noncomputable def mask135 := fullMask 1 box876 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box876 ||| a) eq133
private noncomputable def box877 : List (Fin 29) := [4,7,12,15,17,19,26]
private noncomputable def box878 : List (Fin 29) := [2,4,11,16,20,22,28]
private noncomputable def box879 : List (Fin 29) := [3,7,11,12,16,21,28]
private noncomputable def box880 : List (Fin 29) := [3,9,11,12,19,20,27]
private noncomputable def box881 : List (Fin 29) := [2,6,12,15,18,20,28]
private noncomputable def box882 : List (Fin 29) := [4,6,10,16,19,20,26]
private noncomputable def box883 : List (Fin 29) := [4,6,9,15,19,21,26]
private noncomputable def box884 : List (Fin 29) := [4,7,10,12,16,20,28]
private noncomputable def box885 : List (Fin 29) := [2,7,10,12,19,22,28]
private noncomputable def box886 : List (Fin 29) := [4,6,10,12,19,20,28]
private noncomputable def box887 : List (Fin 29) := [3,7,11,15,16,22,26]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(116,box19),(29,box877),(290,box876),(29,box819),(58,box878),(29,box879),(29,box880),(29,box881),(58,box18),(29,box882),(29,box883),(29,box884),(29,box885),(29,box886),(29,box887)] [] 203
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box888 : List (Fin 29) := [1,3,6,11,15,25,28]
private noncomputable def pos137 := box888 :: pos135
private noncomputable def neg137 := box888 :: neg124
private noncomputable def mask137 := fullMask 1 box888 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box888 ||| a) eq135
private noncomputable def box889 : List (Fin 29) := [4,7,10,13,16,20,27]
private noncomputable def box890 : List (Fin 29) := [2,5,8,17,21,23,27]
private noncomputable def box891 : List (Fin 29) := [2,7,9,16,19,23,26]
private noncomputable def box892 : List (Fin 29) := [2,5,9,17,19,23,27]
private noncomputable def box893 : List (Fin 29) := [4,8,12,13,17,22,24]
private noncomputable def box894 : List (Fin 29) := [5,8,10,13,19,21,24]
private noncomputable def box895 : List (Fin 29) := [4,7,12,13,18,23,24]
private noncomputable def box896 : List (Fin 29) := [5,8,11,13,19,20,24]
private noncomputable def box897 : List (Fin 29) := [3,5,11,17,19,21,26]
private noncomputable def box898 : List (Fin 29) := [3,5,9,15,20,23,26]
private noncomputable def box899 : List (Fin 29) := [4,8,13,14,17,20,24]
private noncomputable def box900 : List (Fin 29) := [5,8,10,12,17,20,26]
private noncomputable def box901 : List (Fin 29) := [2,4,13,19,20,23,26]
private noncomputable def box902 : List (Fin 29) := [2,7,12,16,18,21,26]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(377,box19),(58,box889),(1624,box888),(609,box819),(145,box890),(551,box891),(406,box892),(638,box18),(377,box893),(174,box894),(174,box895),(348,box896),(116,box897),(29,box898),(174,box899),(406,box900),(319,box901),(203,box902)] [] 1624
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box903 : List (Fin 29) := [2,4,6,8,12,26,28]
private noncomputable def pos139 := box903 :: pos137
private noncomputable def neg139 := box903 :: neg124
private noncomputable def mask139 := fullMask 1 box903 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box903 ||| a) eq137
private noncomputable def box904 : List (Fin 29) := [1,5,12,15,20,24,27]
private noncomputable def box905 : List (Fin 29) := [5,10,13,15,16,19,23]
private noncomputable def box906 : List (Fin 29) := [2,7,11,15,20,22,25]
private noncomputable def box907 : List (Fin 29) := [3,5,11,16,20,22,25]
private noncomputable def box908 : List (Fin 29) := [5,7,11,17,18,19,24]
private noncomputable def box909 : List (Fin 29) := [3,9,11,13,17,20,26]
private noncomputable def box910 : List (Fin 29) := [1,8,13,17,19,23,25]
private noncomputable def box911 : List (Fin 29) := [5,9,11,12,17,20,25]
private noncomputable def box912 : List (Fin 29) := [1,9,13,17,18,20,27]
private noncomputable def box913 : List (Fin 29) := [3,5,13,17,19,23,24]
private noncomputable def box914 : List (Fin 29) := [3,7,13,16,17,20,25]
private noncomputable def box915 : List (Fin 29) := [5,7,13,16,17,20,23]
private noncomputable def box916 : List (Fin 29) := [3,9,13,15,17,20,24]
private noncomputable def box917 : List (Fin 29) := [5,6,11,13,20,23,24]
private noncomputable def box918 : List (Fin 29) := [5,7,10,13,19,20,25]
private noncomputable def box919 : List (Fin 29) := [5,6,10,15,19,20,25]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(2088,box904),(15573,box19),(2755,box905),(29899,box903),(2784,box906),(18560,box819),(9222,box907),(5916,box908),(2784,box17),(2784,box909),(11339,box910),(696,box911),(261,box912),(14761,box18),(1131,box913),(1131,box914),(1015,box915),(5626,box916),(2349,box917),(4292,box918),(435,box919)] [] 32683
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box920 : List (Fin 29) := [0,1,4,14,21,26,28]
private noncomputable def pos141 := box920 :: pos139
private noncomputable def neg141 := box920 :: neg124
private noncomputable def mask141 := fullMask 1 box920 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box920 ||| a) eq139
private noncomputable def box921 : List (Fin 29) := [6,9,11,12,17,19,25]
private noncomputable def box922 : List (Fin 29) := [5,7,11,12,16,22,25]
private noncomputable def box923 : List (Fin 29) := [6,9,10,12,16,20,25]
private noncomputable def box924 : List (Fin 29) := [3,8,11,13,17,22,25]
private noncomputable def box925 : List (Fin 29) := [3,7,10,16,18,22,24]
private noncomputable def box926 : List (Fin 29) := [3,8,10,13,18,22,25]
private noncomputable def box927 : List (Fin 29) := [2,6,9,15,18,23,27]
private noncomputable def box928 : List (Fin 29) := [2,6,11,13,18,23,27]
private noncomputable def box929 : List (Fin 29) := [5,8,12,15,17,19,23]
private noncomputable def box930 : List (Fin 29) := [3,7,9,13,19,20,27]
private noncomputable def box931 : List (Fin 29) := [5,7,10,14,18,20,24]
private noncomputable def box932 : List (Fin 29) := [2,5,9,15,19,23,27]
private noncomputable def box933 : List (Fin 29) := [3,8,12,16,17,20,24]
private noncomputable def box934 : List (Fin 29) := [2,7,11,15,19,22,25]
private noncomputable def box935 : List (Fin 29) := [6,8,10,13,17,20,24]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(203,box920),(29,box921),(58,box922),(29,box923),(29,box924),(58,box925),(29,box926),(29,box927),(58,box928),(29,box929),(29,box930),(29,box931),(87,box932),(58,box933),(29,box934),(58,box935)] [] 203
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box936 : List (Fin 29) := [1,6,9,12,15,19,28]
private noncomputable def pos143 := box936 :: pos141
private noncomputable def neg143 := box936 :: neg124
private noncomputable def mask143 : Nat := unionDigits% 29 1 1 mask127 [1,3,5,11,19,23,28] [2,5,8,12,16,20,26] [3,4,6,10,16,23,25] [1,5,8,13,17,23,25] [1,3,6,11,15,25,28] [2,4,6,8,12,26,28] [0,1,4,14,21,26,28] [1,6,9,12,15,19,28]
private theorem cached143 : fullMask 1 box936 ||| mask141 = mask143 := by decide +kernel
private theorem eq143 : fullUnion 1 pos143 = mask143 := (congrArg (fun a => fullMask 1 box936 ||| a) eq141).trans cached143
private noncomputable def box937 : List (Fin 29) := [2,8,11,13,18,23,26]
private noncomputable def box938 : List (Fin 29) := [4,7,8,14,18,23,25]
private noncomputable def box939 : List (Fin 29) := [4,7,8,15,18,22,25]
private noncomputable def box940 : List (Fin 29) := [3,7,11,13,17,23,25]
private noncomputable def box941 : List (Fin 29) := [5,8,11,13,16,20,24]
private noncomputable def box942 : List (Fin 29) := [4,5,11,14,17,22,26]
private noncomputable def box943 : List (Fin 29) := [4,5,8,15,20,22,26]
private noncomputable def box944 : List (Fin 29) := [2,5,11,16,18,24,26]
private noncomputable def box945 : List (Fin 29) := [2,5,11,16,21,23,25]
private noncomputable def box946 : List (Fin 29) := [3,8,11,13,17,20,26]
private noncomputable def box947 : List (Fin 29) := [4,7,11,15,17,20,24]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(261,box183),(609,box936),(493,box19),(116,box18),(87,box937),(29,box938),(261,box939),(87,box940),(145,box941),(58,box942),(58,box943),(29,box944),(87,box17),(87,box295),(145,box945),(29,box946),(29,box947)] [(87,box20)] 609
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box948 : List (Fin 29) := [2,5,8,13,15,20,28]
private noncomputable def pos145 := box948 :: pos143
private noncomputable def neg145 := box948 :: neg124
private noncomputable def mask145 := fullMask 1 box948 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box948 ||| a) eq143
private noncomputable def box949 : List (Fin 29) := [4,6,9,12,17,23,26]
private noncomputable def box950 : List (Fin 29) := [1,7,11,17,19,22,26]
private noncomputable def box951 : List (Fin 29) := [4,7,10,12,17,22,25]
private noncomputable def box952 : List (Fin 29) := [3,7,10,12,19,23,25]
private noncomputable def box953 : List (Fin 29) := [4,6,11,12,18,23,25]
private noncomputable def box954 : List (Fin 29) := [3,4,9,16,19,24,26]
private noncomputable def box955 : List (Fin 29) := [3,6,9,15,18,23,25]
private noncomputable def box956 : List (Fin 29) := [3,6,9,16,18,22,25]
private noncomputable def box957 : List (Fin 29) := [4,6,9,16,19,20,25]
private noncomputable def box958 : List (Fin 29) := [1,6,13,18,19,24,25]
private noncomputable def box959 : List (Fin 29) := [1,4,12,16,19,25,27]
private noncomputable def box960 : List (Fin 29) := [4,7,9,13,18,21,25]
private noncomputable def box961 : List (Fin 29) := [2,4,12,18,21,23,25]
private noncomputable def box962 : List (Fin 29) := [1,7,12,16,20,23,25]
private noncomputable def box963 : List (Fin 29) := [1,6,11,16,19,24,26]
private noncomputable def box964 : List (Fin 29) := [4,7,10,15,17,19,25]
private noncomputable def box965 : List (Fin 29) := [3,8,9,12,19,23,25]
private noncomputable def box966 : List (Fin 29) := [4,9,11,16,17,19,23]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(3828,box19),(1334,box18),(377,box17),(1508,box949),(5104,box948),(928,box819),(2349,box950),(609,box951),(29,box952),(1479,box953),(174,box954),(725,box955),(261,box956),(29,box957),(29,box958),(319,box959),(348,box960),(377,box961),(348,box962),(1450,box963),(87,box964),(464,box965),(551,box966)] [] 5481
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box967 : List (Fin 29) := [4,6,9,12,16,20,24]
private noncomputable def pos147 := box967 :: pos145
private noncomputable def neg147 := box967 :: neg124
private noncomputable def mask147 := fullMask 1 box967 ||| mask145
private theorem eq147 : fullUnion 1 pos147 = mask147 := congrArg (fun a => fullMask 1 box967 ||| a) eq145
private noncomputable def box968 : List (Fin 29) := [2,3,8,17,22,23,28]
private noncomputable def box969 : List (Fin 29) := [2,7,11,13,20,21,26]
private noncomputable def box970 : List (Fin 29) := [3,6,11,13,18,22,25]
private noncomputable def box971 : List (Fin 29) := [1,8,12,13,19,23,26]
private noncomputable def box972 : List (Fin 29) := [1,6,11,16,19,23,26]
private noncomputable def box973 : List (Fin 29) := [2,5,11,15,20,23,25]
private noncomputable def box974 : List (Fin 29) := [3,5,10,12,19,23,26]
private noncomputable def box975 : List (Fin 29) := [2,5,8,15,19,23,27]
private noncomputable def box976 : List (Fin 29) := [2,5,11,13,21,23,26]
private noncomputable def box977 : List (Fin 29) := [1,3,13,18,19,23,28]
private noncomputable def box978 : List (Fin 29) := [2,8,11,14,17,21,26]
private noncomputable def box979 : List (Fin 29) := [3,4,11,15,18,23,26]
private noncomputable def box980 : List (Fin 29) := [2,4,13,15,20,22,26]
private noncomputable def box981 : List (Fin 29) := [4,8,10,13,15,19,26]
private noncomputable def box982 : List (Fin 29) := [2,4,11,15,19,22,27]
private noncomputable def box983 : List (Fin 29) := [2,8,10,13,17,23,26]
private noncomputable def box984 : List (Fin 29) := [2,5,11,17,19,22,25]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(5423,box968),(16791,box18),(25549,box17),(4031,box819),(9860,box969),(32103,box967),(3538,box970),(7656,box971),(4147,box972),(1276,box973),(3828,box974),(1479,box975),(3132,box976),(8816,box977),(16385,box19),(6380,box978),(1798,box979),(348,box980),(4205,box981),(5133,box982),(2233,box983),(4524,box984)] [(3799,box8)] 39788
private theorem checked148 : leaf148.checkCount tally 6 376740 mask145 pos145 neg147 := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos145 neg147 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq145 checked148
private noncomputable def box985 : List (Fin 29) := [1,8,13,15,19,22,23]
private noncomputable def box986 : List (Fin 29) := [1,8,13,14,17,20,26]
private noncomputable def box987 : List (Fin 29) := [1,8,12,17,19,20,24]
private noncomputable def box988 : List (Fin 29) := [1,8,12,15,18,20,25]
private noncomputable def box989 : List (Fin 29) := [1,8,12,14,16,22,26]
private noncomputable def box990 : List (Fin 29) := [4,6,7,12,17,23,27]
private noncomputable def box991 : List (Fin 29) := [4,6,7,11,19,21,28]
private noncomputable def box992 : List (Fin 29) := [4,6,7,10,16,24,28]
private noncomputable def box993 : List (Fin 29) := [1,5,6,12,21,27,28]
private noncomputable def box994 : List (Fin 29) := [3,5,11,16,19,22,23]
private noncomputable def box995 : List (Fin 29) := [3,5,10,11,19,23,26]
private noncomputable def box996 : List (Fin 29) := [2,7,9,11,20,23,26]
private noncomputable def box997 : List (Fin 29) := [2,4,7,17,21,23,26]
private noncomputable def box998 : List (Fin 29) := [2,4,8,15,21,23,26]
private noncomputable def box999 : List (Fin 29) := [2,4,9,16,18,22,27]
private noncomputable def box1000 : List (Fin 29) := [2,4,8,14,18,23,28]
private noncomputable def box1001 : List (Fin 29) := [2,4,9,17,19,22,26]
private noncomputable def box1002 : List (Fin 29) := [5,9,11,13,16,18,23]
private noncomputable def box1003 : List (Fin 29) := [2,6,11,13,18,22,26]
private noncomputable def box1004 : List (Fin 29) := [5,9,12,13,16,18,22]
private noncomputable def box1005 : List (Fin 29) := [3,5,9,13,20,23,25]
private noncomputable def box1006 : List (Fin 29) := [3,6,9,11,17,21,28]
private noncomputable def box1007 : List (Fin 29) := [3,4,7,13,20,22,28]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(841,box985),(2407,box986),(116,box987),(9106,box988),(841,box989),(1508,box990),(522,box991),(4698,box992),(1508,box993),(2088,box994),(10005,box19),(116,box995),(4814,box17),(1856,box996),(1218,box997),(58,box998),(1798,box999),(1566,box1000),(3248,box1001),(3654,box1002),(5075,box1003),(1740,box1004),(899,box1005),(1508,box1006),(203,box1007)] [] 14819
private theorem checked149 : leaf149.checkCount tally 6 376740 mask147 pos147 neg124 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos147 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq147 checked149
private theorem ok147 : SignCertificate.Excludes 28 6 pos145 neg124 := SignCertificate.splitExcludes box967 (by decide) ok149 ok148
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg124 := SignCertificate.splitExcludes box948 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg124 := SignCertificate.splitExcludes box936 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg124 := SignCertificate.splitExcludes box920 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg124 := SignCertificate.splitExcludes box903 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg124 := SignCertificate.splitExcludes box888 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg124 := SignCertificate.splitExcludes box876 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg124 := SignCertificate.splitExcludes box861 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg124 := SignCertificate.splitExcludes box852 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg124 := SignCertificate.splitExcludes box838 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg124 := SignCertificate.splitExcludes box832 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.splitExcludes box820 (by decide) ok127 ok126
private noncomputable def box1008 : List (Fin 29) := [2,6,9,11,13,20,26]
private noncomputable def pos150 := box1008 :: pos124
private noncomputable def neg150 := box1008 :: seedNeg
private noncomputable def mask150 : Nat := unionDigits% 29 1 1 seedMask [0,4,9,14,16,24,28] [4,6,9,12,13,18,23] [1,3,4,12,20,24,26] [3,5,6,11,13,17,26] [0,5,10,12,18,22,28] [1,5,7,11,13,19,28] [0,10,14,16,18,21,22] [2,6,9,11,13,20,26]
private theorem cached150 : fullMask 1 box1008 ||| mask124 = mask150 := by decide +kernel
private theorem eq150 : fullUnion 1 pos150 = mask150 := (congrArg (fun a => fullMask 1 box1008 ||| a) eq124).trans cached150
private noncomputable def box1009 : List (Fin 29) := [4,8,15,17,18,21,23]
private noncomputable def box1010 : List (Fin 29) := [1,5,12,16,19,24,28]
private noncomputable def box1011 : List (Fin 29) := [4,8,13,16,18,19,25]
private noncomputable def box1012 : List (Fin 29) := [3,11,12,17,19,22,23]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(174,box19),(203,box1008),(174,box17),(116,box403),(58,box1009),(29,box1010),(29,box18),(29,box1011),(29,box1012)] [] 203
private theorem checked151 : leaf151.checkCount tally 6 376740 mask124 pos124 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos124 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq124 checked151
private noncomputable def box1013 : List (Fin 29) := [1,4,6,15,18,22,25]
private noncomputable def pos152 := box1013 :: pos150
private noncomputable def neg152 := box1013 :: seedNeg
private noncomputable def mask152 := fullMask 1 box1013 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box1013 ||| a) eq150
private noncomputable def box1014 : List (Fin 29) := [4,9,10,12,16,20,28]
private noncomputable def box1015 : List (Fin 29) := [4,5,11,13,17,21,28]
private noncomputable def box1016 : List (Fin 29) := [7,9,12,13,19,21,23]
private noncomputable def box1017 : List (Fin 29) := [9,10,12,13,17,22,23]
private noncomputable def box1018 : List (Fin 29) := [2,7,10,13,17,23,28]
private noncomputable def box1019 : List (Fin 29) := [2,8,11,13,15,24,28]
private noncomputable def box1020 : List (Fin 29) := [2,9,12,13,18,23,26]
private noncomputable def box1021 : List (Fin 29) := [5,8,11,12,19,20,26]
private noncomputable def box1022 : List (Fin 29) := [2,9,11,13,18,24,26]
private noncomputable def box1023 : List (Fin 29) := [4,8,11,13,16,21,26]
private noncomputable def box1024 : List (Fin 29) := [5,8,12,13,17,19,26]
private noncomputable def box1025 : List (Fin 29) := [5,7,9,12,17,20,28]
private noncomputable def box1026 : List (Fin 29) := [3,8,11,12,17,24,26]
private noncomputable def box1027 : List (Fin 29) := [3,9,10,13,16,20,28]
private noncomputable def box1028 : List (Fin 29) := [2,8,11,15,17,20,28]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(1711,box19),(3045,box1013),(174,box1014),(116,box1015),(319,box1016),(725,box18),(29,box1017),(348,box1018),(261,box1019),(377,box1020),(377,box1021),(58,box1022),(290,box1023),(319,box1024),(435,box1025),(406,box1026),(319,box1027),(783,box1028)] [] 2436
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1029 : List (Fin 29) := [1,4,8,13,16,23,26]
private noncomputable def pos154 := box1029 :: pos152
private noncomputable def neg154 := box1029 :: seedNeg
private noncomputable def mask154 := fullMask 1 box1029 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box1029 ||| a) eq152
private noncomputable def box1030 : List (Fin 29) := [3,10,11,15,18,20,25]
private noncomputable def box1031 : List (Fin 29) := [2,7,12,17,19,22,25]
private noncomputable def box1032 : List (Fin 29) := [2,6,10,15,18,21,28]
private noncomputable def box1033 : List (Fin 29) := [2,6,12,16,18,20,28]
private noncomputable def box1034 : List (Fin 29) := [3,6,12,16,19,21,25]
private noncomputable def box1035 : List (Fin 29) := [5,6,12,15,19,20,25]
private noncomputable def box1036 : List (Fin 29) := [3,6,10,11,19,22,28]
private noncomputable def box1037 : List (Fin 29) := [3,6,11,17,20,21,25]
private noncomputable def box1038 : List (Fin 29) := [3,6,11,14,20,22,25]
private noncomputable def box1039 : List (Fin 29) := [5,9,12,15,18,19,24]
private noncomputable def box1040 : List (Fin 29) := [2,9,11,12,19,21,28]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(725,box19),(1914,box1029),(116,box1030),(319,box1031),(696,box18),(290,box17),(290,box1032),(116,box1033),(29,box1034),(435,box1035),(319,box1036),(174,box871),(319,box472),(145,box1037),(290,box1038),(87,box1039),(116,box694),(435,box1040)] [(87,box8)] 1624
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1041 : List (Fin 29) := [1,4,11,16,19,21,23]
private noncomputable def pos156 := box1041 :: pos154
private noncomputable def neg156 := box1041 :: seedNeg
private noncomputable def mask156 := fullMask 1 box1041 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box1041 ||| a) eq154
private noncomputable def box1042 : List (Fin 29) := [2,6,10,15,17,22,28]
private noncomputable def box1043 : List (Fin 29) := [3,8,10,12,15,22,28]
private noncomputable def box1044 : List (Fin 29) := [6,8,12,13,15,20,26]
private noncomputable def box1045 : List (Fin 29) := [3,6,10,13,18,24,26]
private noncomputable def box1046 : List (Fin 29) := [3,8,10,13,17,22,26]
private noncomputable def box1047 : List (Fin 29) := [3,9,12,15,17,20,25]
private noncomputable def box1048 : List (Fin 29) := [2,5,8,14,18,25,28]
private noncomputable def box1049 : List (Fin 29) := [2,6,8,14,17,25,28]
private noncomputable def box1050 : List (Fin 29) := [2,8,10,15,20,24,25]
private noncomputable def box1051 : List (Fin 29) := [3,5,10,13,15,25,28]
private noncomputable def box1052 : List (Fin 29) := [5,9,12,13,15,20,26]
private noncomputable def box1053 : List (Fin 29) := [2,6,10,14,15,26,28]
private noncomputable def box1054 : List (Fin 29) := [2,6,9,12,18,25,28]
private noncomputable def box1055 : List (Fin 29) := [2,9,10,14,18,20,28]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(116,box1042),(928,box19),(5249,box1041),(1798,box17),(2929,box18),(58,box1043),(957,box1044),(1102,box1045),(1218,box1046),(174,box1047),(87,box1048),(551,box1049),(319,box276),(116,box1050),(58,box1051),(522,box1052),(58,box1053),(754,box1054),(377,box1055)] [(1392,box819)] 3857
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1056 : List (Fin 29) := [1,6,11,14,18,21,22]
private noncomputable def pos158 := box1056 :: pos156
private noncomputable def neg158 := box1056 :: seedNeg
private noncomputable def mask158 := fullMask 1 box1056 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box1056 ||| a) eq156
private noncomputable def box1057 : List (Fin 29) := [5,9,11,13,18,20,24]
private noncomputable def box1058 : List (Fin 29) := [2,4,13,15,17,24,28]
private noncomputable def box1059 : List (Fin 29) := [3,9,10,16,17,20,26]
private noncomputable def box1060 : List (Fin 29) := [4,9,10,15,17,19,26]
private noncomputable def box1061 : List (Fin 29) := [4,8,10,13,17,20,26]
private noncomputable def box1062 : List (Fin 29) := [3,8,9,13,16,22,27]
private noncomputable def box1063 : List (Fin 29) := [4,8,9,14,16,20,27]
private noncomputable def box1064 : List (Fin 29) := [4,9,11,13,16,20,26]
private noncomputable def box1065 : List (Fin 29) := [4,9,11,15,16,20,25]
private noncomputable def box1066 : List (Fin 29) := [2,9,13,15,19,20,26]
private noncomputable def box1067 : List (Fin 29) := [2,5,10,13,16,26,28]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(522,box19),(29,box1057),(1073,box1056),(29,box1058),(29,box1059),(87,box1060),(522,box17),(348,box1061),(58,box1062),(29,box1063),(29,box1064),(87,box1065),(58,box1066),(58,box1067)] [(435,box819)] 609
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1068 : List (Fin 29) := [1,8,11,13,16,18,24]
private noncomputable def pos160 := box1068 :: pos158
private noncomputable def neg160 := box1068 :: seedNeg
private noncomputable def mask160 := fullMask 1 box1068 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box1068 ||| a) eq158
private noncomputable def box1069 : List (Fin 29) := [2,4,7,17,19,25,28]
private noncomputable def box1070 : List (Fin 29) := [3,5,9,12,20,23,27]
private noncomputable def box1071 : List (Fin 29) := [4,5,7,12,20,23,28]
private noncomputable def box1072 : List (Fin 29) := [4,5,7,14,20,23,27]
private noncomputable def box1073 : List (Fin 29) := [3,6,9,17,20,21,26]
private noncomputable def box1074 : List (Fin 29) := [3,6,10,17,18,21,26]
private noncomputable def box1075 : List (Fin 29) := [2,6,9,17,20,23,26]
private noncomputable def box1076 : List (Fin 29) := [2,4,9,14,22,23,28]
private noncomputable def box1077 : List (Fin 29) := [2,4,10,14,20,23,28]
private noncomputable def box1078 : List (Fin 29) := [2,4,10,15,19,23,28]
private noncomputable def box1079 : List (Fin 29) := [2,5,10,15,21,22,27]
private noncomputable def box1080 : List (Fin 29) := [3,4,10,16,20,22,27]
private noncomputable def box1081 : List (Fin 29) := [3,5,10,15,22,23,25]
private noncomputable def box1082 : List (Fin 29) := [4,6,9,12,19,23,26]
private noncomputable def box1083 : List (Fin 29) := [4,5,10,16,20,22,25]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(928,box19),(406,box18),(2204,box1068),(116,box1069),(841,box17),(58,box1070),(580,box1071),(87,box1072),(696,box1073),(58,box1074),(696,box272),(58,box1075),(261,box1076),(319,box1077),(58,box1078),(348,box1079),(203,box1080),(87,box1081),(522,box1082),(29,box1083)] [(145,box20)] 2030
private theorem checked161 : leaf161.checkCount tally 6 376740 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box1084 : List (Fin 29) := [4,7,9,13,15,18,20]
private noncomputable def pos162 := box1084 :: pos160
private noncomputable def neg162 := box1084 :: seedNeg
private noncomputable def mask162 := fullMask 1 box1084 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1084 ||| a) eq160
private noncomputable def box1085 : List (Fin 29) := [2,5,11,16,20,23,26]
private noncomputable def box1086 : List (Fin 29) := [1,6,8,12,21,26,28]
private noncomputable def box1087 : List (Fin 29) := [1,8,11,17,19,25,26]
private noncomputable def box1088 : List (Fin 29) := [2,6,11,12,17,23,28]
private noncomputable def box1089 : List (Fin 29) := [2,6,12,15,21,23,25]
private noncomputable def box1090 : List (Fin 29) := [2,6,12,17,18,22,26]
private noncomputable def box1091 : List (Fin 29) := [1,6,11,19,20,25,26]
private noncomputable def box1092 : List (Fin 29) := [1,5,12,19,22,24,26]
private noncomputable def leaf163 : SignCertificate.Tree 29 := .leaf [(58,box1085),(29,box1086),(203,box19),(232,box1084),(29,box1087),(87,box1088),(116,box17),(29,box1089),(29,box1090),(29,box1091),(29,box1092)] [(29,box20)] 203
private theorem checked163 : leaf163.checkCount tally 6 376740 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 28 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box1093 : List (Fin 29) := [4,5,7,12,16,19,24]
private noncomputable def pos164 := box1093 :: pos162
private noncomputable def neg164 := box1093 :: seedNeg
private noncomputable def mask164 := fullMask 1 box1093 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1093 ||| a) eq162
private noncomputable def box1094 : List (Fin 29) := [1,11,12,17,18,23,26]
private noncomputable def box1095 : List (Fin 29) := [2,6,11,16,17,20,28]
private noncomputable def box1096 : List (Fin 29) := [2,6,9,12,18,23,28]
private noncomputable def box1097 : List (Fin 29) := [2,6,9,17,19,23,26]
private noncomputable def box1098 : List (Fin 29) := [2,6,13,15,17,23,26]
private noncomputable def box1099 : List (Fin 29) := [1,6,9,15,20,23,28]
private noncomputable def box1100 : List (Fin 29) := [1,9,11,17,21,22,26]
private noncomputable def box1101 : List (Fin 29) := [2,7,11,15,18,22,26]
private noncomputable def box1102 : List (Fin 29) := [2,9,10,13,20,22,26]
private noncomputable def box1103 : List (Fin 29) := [2,8,11,13,19,22,26]
private noncomputable def leaf165 : SignCertificate.Tree 29 := .leaf [(1189,box19),(29,box907),(1363,box1093),(377,box1094),(493,box18),(203,box1095),(87,box1096),(58,box1097),(58,box488),(203,box1098),(493,box1099),(29,box1100),(203,box1101),(29,box1102),(377,box1103)] [(116,box8),(29,box20)] 1218
private theorem checked165 : leaf165.checkCount tally 6 376740 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 28 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1104 : List (Fin 29) := [1,3,8,9,18,22,28]
private noncomputable def pos166 := box1104 :: pos164
private noncomputable def neg166 := box1104 :: seedNeg
private noncomputable def mask166 : Nat := unionDigits% 29 1 1 mask150 [1,4,6,15,18,22,25] [1,4,8,13,16,23,26] [1,4,11,16,19,21,23] [1,6,11,14,18,21,22] [1,8,11,13,16,18,24] [4,7,9,13,15,18,20] [4,5,7,12,16,19,24] [1,3,8,9,18,22,28]
private theorem cached166 : fullMask 1 box1104 ||| mask164 = mask166 := by decide +kernel
private theorem eq166 : fullUnion 1 pos166 = mask166 := (congrArg (fun a => fullMask 1 box1104 ||| a) eq164).trans cached166
private noncomputable def box1105 : List (Fin 29) := [1,5,13,15,19,24,27]
private noncomputable def box1106 : List (Fin 29) := [2,6,11,15,17,24,26]
private noncomputable def box1107 : List (Fin 29) := [2,6,12,15,17,23,26]
private noncomputable def box1108 : List (Fin 29) := [5,7,10,13,16,22,25]
private noncomputable def box1109 : List (Fin 29) := [5,8,12,15,16,20,24]
private noncomputable def box1110 : List (Fin 29) := [5,7,11,13,17,19,26]
private noncomputable def box1111 : List (Fin 29) := [5,7,11,15,18,20,24]
private noncomputable def box1112 : List (Fin 29) := [2,7,12,16,20,21,25]
private noncomputable def box1113 : List (Fin 29) := [2,5,13,17,19,23,25]
private noncomputable def box1114 : List (Fin 29) := [2,5,12,15,20,22,26]
private noncomputable def box1115 : List (Fin 29) := [4,9,11,14,16,20,25]
private noncomputable def box1116 : List (Fin 29) := [5,10,11,14,16,20,24]
private noncomputable def box1117 : List (Fin 29) := [5,6,10,13,20,21,25]
private noncomputable def box1118 : List (Fin 29) := [4,6,12,14,16,23,25]
private noncomputable def box1119 : List (Fin 29) := [2,6,13,16,18,23,25]
private noncomputable def box1120 : List (Fin 29) := [5,6,12,13,17,20,26]
private noncomputable def leaf167 : SignCertificate.Tree 29 := .leaf [(116,box1105),(1624,box19),(116,box17),(493,box18),(2117,box1104),(58,box1106),(754,box1107),(58,box1108),(116,box1109),(783,box1110),(232,box1111),(551,box1112),(29,box1113),(145,box1114),(551,box1115),(87,box1116),(58,box1117),(174,box1118),(696,box1119),(493,box1120)] [] 2233
private theorem checked167 : leaf167.checkCount tally 6 376740 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 28 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1121 : List (Fin 29) := [1,2,5,12,20,26,28]
private noncomputable def pos168 := box1121 :: pos166
private noncomputable def neg168 := box1121 :: seedNeg
private noncomputable def mask168 := fullMask 1 box1121 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1121 ||| a) eq166
private noncomputable def box1122 : List (Fin 29) := [5,8,11,16,17,19,24]
private noncomputable def box1123 : List (Fin 29) := [4,8,13,15,17,21,23]
private noncomputable def box1124 : List (Fin 29) := [3,8,10,16,19,21,24]
private noncomputable def box1125 : List (Fin 29) := [4,8,11,13,16,21,25]
private noncomputable def box1126 : List (Fin 29) := [3,6,10,15,17,23,25]
private noncomputable def box1127 : List (Fin 29) := [4,10,11,13,19,20,24]
private noncomputable def box1128 : List (Fin 29) := [4,9,12,15,18,19,24]
private noncomputable def box1129 : List (Fin 29) := [3,6,11,15,19,23,24]
private noncomputable def leaf169 : SignCertificate.Tree 29 := .leaf [(29,box1122),(203,box1121),(203,box18),(58,box1123),(29,box1124),(87,box1125),(116,box1126),(29,box1127),(29,box1128),(58,box1129)] [] 203
private theorem checked169 : leaf169.checkCount tally 6 376740 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 28 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1130 : List (Fin 29) := [4,6,11,12,15,17,25]
private noncomputable def pos170 := box1130 :: pos168
private noncomputable def neg170 := box1130 :: seedNeg
private noncomputable def mask170 := fullMask 1 box1130 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1130 ||| a) eq168
private noncomputable def box1131 : List (Fin 29) := [1,5,9,15,20,23,28]
private noncomputable def box1132 : List (Fin 29) := [1,7,12,15,20,22,26]
private noncomputable def box1133 : List (Fin 29) := [2,6,8,17,20,22,26]
private noncomputable def box1134 : List (Fin 29) := [1,6,13,18,19,22,26]
private noncomputable def box1135 : List (Fin 29) := [2,7,9,16,19,21,26]
private noncomputable def box1136 : List (Fin 29) := [2,5,9,15,19,23,26]
private noncomputable def box1137 : List (Fin 29) := [2,5,7,13,19,23,28]
private noncomputable def box1138 : List (Fin 29) := [2,5,8,13,18,23,28]
private noncomputable def box1139 : List (Fin 29) := [2,8,10,16,19,21,25]
private noncomputable def box1140 : List (Fin 29) := [3,7,9,18,19,20,25]
private noncomputable def box1141 : List (Fin 29) := [1,4,9,17,20,24,28]
private noncomputable def box1142 : List (Fin 29) := [2,8,10,15,19,20,26]
private noncomputable def box1143 : List (Fin 29) := [4,5,8,13,20,22,26]
private noncomputable def box1144 : List (Fin 29) := [1,8,10,15,20,23,26]
private noncomputable def box1145 : List (Fin 29) := [3,8,11,13,19,21,24]
private noncomputable def box1146 : List (Fin 29) := [1,4,10,17,20,23,28]
private noncomputable def box1147 : List (Fin 29) := [1,7,12,16,19,22,26]
private noncomputable def leaf171 : SignCertificate.Tree 29 := .leaf [(203,box1131),(29,box17),(290,box18),(580,box19),(667,box1130),(116,box1132),(116,box1133),(29,box1134),(29,box579),(29,box1135),(116,box1136),(87,box1137),(319,box1138),(58,box1139),(58,box1140),(87,box1141),(87,box1142),(29,box1143),(58,box1144),(145,box1145),(29,box1146),(203,box1147)] [] 812
private theorem checked171 : leaf171.checkCount tally 6 376740 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 28 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1148 : List (Fin 29) := [3,5,8,11,16,20,28]
private noncomputable def pos172 := box1148 :: pos170
private noncomputable def neg172 := box1148 :: seedNeg
private noncomputable def mask172 := fullMask 1 box1148 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box1148 ||| a) eq170
private noncomputable def box1149 : List (Fin 29) := [2,6,11,13,17,23,26]
private noncomputable def box1150 : List (Fin 29) := [4,6,9,12,19,22,25]
private noncomputable def box1151 : List (Fin 29) := [1,7,13,16,19,21,26]
private noncomputable def box1152 : List (Fin 29) := [2,4,10,16,19,23,26]
private noncomputable def box1153 : List (Fin 29) := [2,7,10,13,17,19,28]
private noncomputable def box1154 : List (Fin 29) := [2,4,7,13,19,24,28]
private noncomputable def box1155 : List (Fin 29) := [2,7,12,15,19,21,24]
private noncomputable def box1156 : List (Fin 29) := [2,5,10,15,18,22,26]
private noncomputable def box1157 : List (Fin 29) := [1,4,13,17,21,23,26]
private noncomputable def box1158 : List (Fin 29) := [4,6,9,15,17,21,25]
private noncomputable def box1159 : List (Fin 29) := [1,4,11,15,18,24,28]
private noncomputable def box1160 : List (Fin 29) := [2,6,10,15,17,22,26]
private noncomputable def box1161 : List (Fin 29) := [1,6,12,15,19,23,26]
private noncomputable def box1162 : List (Fin 29) := [2,6,10,13,17,24,26]
private noncomputable def box1163 : List (Fin 29) := [2,5,13,16,19,21,25]
private noncomputable def box1164 : List (Fin 29) := [2,6,12,14,17,23,25]
private noncomputable def box1165 : List (Fin 29) := [1,6,12,17,20,23,25]
private noncomputable def box1166 : List (Fin 29) := [2,4,10,13,17,25,27]
private noncomputable def box1167 : List (Fin 29) := [1,5,9,12,19,25,28]
private noncomputable def box1168 : List (Fin 29) := [2,5,9,13,17,23,27]
private noncomputable def box1169 : List (Fin 29) := [1,7,12,15,19,24,25]
private noncomputable def box1170 : List (Fin 29) := [4,9,10,13,16,20,25]
private noncomputable def leaf173 : SignCertificate.Tree 29 := .leaf [(11049,box18),(5075,box19),(12615,box1148),(1566,box1149),(3219,box1150),(4234,box539),(348,box1151),(870,box1152),(232,box1153),(493,box1154),(3828,box1155),(2030,box1156),(1102,box332),(4756,box1157),(522,box1158),(2668,box1159),(551,box1160),(2117,box1161),(4611,box1162),(1218,box1163),(725,box1164),(2436,box1165),(725,box17),(580,box1166),(116,box1167),(145,box1168),(174,box1169),(1798,box1170)] [] 16849
private theorem checked173 : leaf173.checkCount tally 6 376740 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 28 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1171 : List (Fin 29) := [1,7,8,14,19,23,26]
private noncomputable def box1172 : List (Fin 29) := [1,7,8,13,21,24,25]
private noncomputable def box1173 : List (Fin 29) := [1,7,8,12,16,24,28]
private noncomputable def box1174 : List (Fin 29) := [1,6,9,10,20,24,27]
private noncomputable def box1175 : List (Fin 29) := [2,6,10,13,14,21,28]
private noncomputable def box1176 : List (Fin 29) := [2,4,5,13,22,24,27]
private noncomputable def box1177 : List (Fin 29) := [8,10,12,14,16,17,20]
private noncomputable def box1178 : List (Fin 29) := [4,9,13,15,17,19,20]
private noncomputable def box1179 : List (Fin 29) := [2,3,11,15,21,22,25]
private noncomputable def box1180 : List (Fin 29) := [2,3,10,16,19,22,26]
private noncomputable def box1181 : List (Fin 29) := [2,3,12,15,18,22,26]
private noncomputable def box1182 : List (Fin 29) := [0,7,12,16,21,22,26]
private noncomputable def box1183 : List (Fin 29) := [0,6,12,17,19,24,26]
private noncomputable def box1184 : List (Fin 29) := [3,4,7,12,18,23,27]
private noncomputable def box1185 : List (Fin 29) := [4,6,11,16,18,19,22]
private noncomputable def box1186 : List (Fin 29) := [3,6,10,14,18,21,23]
private noncomputable def box1187 : List (Fin 29) := [4,8,11,12,18,20,22]
private noncomputable def leaf174 : SignCertificate.Tree 29 := .leaf [(203,box1171),(116,box1172),(29,box1173),(261,box1174),(145,box1175),(174,box1176),(116,box1177),(174,box1178),(58,box1179),(174,box1180),(58,box1181),(145,box1182),(435,box17),(29,box1183),(174,box1184),(29,box1185),(145,box1186),(58,box1187)] [] 609
private theorem checked174 : leaf174.checkCount tally 6 376740 mask172 pos172 seedNeg := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 28 6 pos172 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf174 thresholdOK eq172 checked174
private theorem ok172 : SignCertificate.Excludes 28 6 pos170 seedNeg := SignCertificate.splitExcludes box1148 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 28 6 pos168 seedNeg := SignCertificate.splitExcludes box1130 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 28 6 pos166 seedNeg := SignCertificate.splitExcludes box1121 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 28 6 pos164 seedNeg := SignCertificate.splitExcludes box1104 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 28 6 pos162 seedNeg := SignCertificate.splitExcludes box1093 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 seedNeg := SignCertificate.splitExcludes box1084 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 seedNeg := SignCertificate.splitExcludes box1068 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 seedNeg := SignCertificate.splitExcludes box1056 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 seedNeg := SignCertificate.splitExcludes box1041 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 seedNeg := SignCertificate.splitExcludes box1029 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box1013 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box1008 (by decide) ok152 ok151
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box819 (by decide) ok150 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos92 seedNeg := SignCertificate.splitExcludes box810 (by decide) ok124 ok123
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 seedNeg := SignCertificate.splitExcludes box606 (by decide) ok122 ok93
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 seedNeg := SignCertificate.splitExcludes box599 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 seedNeg := SignCertificate.splitExcludes box589 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box586 (by decide) ok88 ok87
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box20 (by decide) ok86 ok1

theorem region23 : SignCertificate.Excludes 28 6 [[2,8,9,12,13,19,23],[1,4,5,8,16,19,28],[2,4,10,12,16,21,24],[1,6,9,12,15,20,25],[1,4,6,12,16,23,26],[2,4,6,11,17,21,24],[1,4,11,15,16,19,22],[4,6,8,9,12,17,20],[0,4,12,14,20,24,26],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,7,15,17,25,28],[0,7,9,14,18,22,27],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
