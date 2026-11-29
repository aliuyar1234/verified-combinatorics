import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,5,9,11,16,24,28]
private noncomputable def box1 : List (Fin 29) := [2,5,6,11,19,21,25]
private noncomputable def box2 : List (Fin 29) := [2,5,7,12,16,21,24]
private noncomputable def box3 : List (Fin 29) := [1,5,8,10,16,23,26]
private noncomputable def box4 : List (Fin 29) := [3,4,6,10,14,21,25]
private noncomputable def box5 : List (Fin 29) := [0,5,8,13,15,21,28]
private noncomputable def box6 : List (Fin 29) := [1,4,7,11,14,19,27]
private noncomputable def box7 : List (Fin 29) := [1,4,10,12,15,19,22]
private noncomputable def box8 : List (Fin 29) := [3,6,8,10,13,16,22]
private noncomputable def box9 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box10 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box11 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box12 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box13 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box14 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box15 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15]
private noncomputable def box16 : List (Fin 29) := [0,8,9,15,17,23,27]
private noncomputable def box17 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box18 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box16,box17,box18]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [3,6,8,10,13,16,22] [1,4,10,12,15,19,22] [1,4,7,11,14,19,27] [0,5,8,13,15,21,28] [3,4,6,10,14,21,25] [1,5,8,10,16,23,26] [2,5,7,12,16,21,24] [2,5,6,11,19,21,25] [0,5,9,11,16,24,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box19 : List (Fin 29) := [0,5,11,14,21,23,26]
private noncomputable def pos0 := box19 :: seedPos
private noncomputable def neg0 := box19 :: seedNeg
private noncomputable def mask0 := fullMask 1 box19 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [0,3,7,14,20,25,28]
private noncomputable def pos1 := box20 :: seedPos
private noncomputable def neg1 := box20 :: neg0
private noncomputable def mask1 := fullMask 1 box20 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 29) := [2,6,11,13,16,18,22]
private noncomputable def pos2 := box21 :: seedPos
private noncomputable def neg2 := box21 :: neg1
private noncomputable def mask2 := fullMask 1 box21 ||| seedMask
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box21 ||| a) seedEq
private noncomputable def box22 : List (Fin 29) := [4,5,9,12,20,24,28]
private noncomputable def box23 : List (Fin 29) := [3,5,10,16,21,24,26]
private noncomputable def box24 : List (Fin 29) := [3,5,9,16,19,24,27]
private noncomputable def box25 : List (Fin 29) := [4,9,10,15,19,21,25]
private noncomputable def box26 : List (Fin 29) := [4,7,10,12,19,24,26]
private noncomputable def box27 : List (Fin 29) := [4,8,10,12,19,21,27]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(174,box20),(203,box21),(29,box22),(58,box23),(87,box19),(29,box24),(29,box25),(58,box26),(29,box27),(145,box16)] [] 203
private theorem checked3 : leaf3.checkCount tally 6 376740 seedMask seedPos neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 seedPos neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK seedEq checked3
private noncomputable def box28 : List (Fin 29) := [2,4,10,12,18,21,24]
private noncomputable def pos4 := box28 :: pos2
private noncomputable def neg4 := box28 :: neg1
private noncomputable def mask4 := fullMask 1 box28 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box28 ||| a) eq2
private noncomputable def box29 : List (Fin 29) := [7,10,11,13,18,19,26]
private noncomputable def box30 : List (Fin 29) := [5,7,9,15,17,22,26]
private noncomputable def box31 : List (Fin 29) := [5,6,10,15,16,22,27]
private noncomputable def box32 : List (Fin 29) := [6,7,13,15,16,22,25]
private noncomputable def box33 : List (Fin 29) := [5,6,11,15,16,24,26]
private noncomputable def box34 : List (Fin 29) := [5,8,12,15,17,19,26]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(928,box20),(58,box29),(1856,box28),(87,box30),(1131,box16),(290,box17),(261,box31),(261,box19),(145,box32),(116,box33),(87,box34)] [(174,box10)] 1218
private theorem checked5 : leaf5.checkCount tally 6 376740 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box35 : List (Fin 29) := [4,8,9,10,12,17,24]
private noncomputable def pos6 := box35 :: pos4
private noncomputable def neg6 := box35 :: neg1
private noncomputable def mask6 := fullMask 1 box35 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box35 ||| a) eq4
private noncomputable def box36 : List (Fin 29) := [2,7,15,17,19,23,25]
private noncomputable def box37 : List (Fin 29) := [3,7,15,18,19,22,24]
private noncomputable def box38 : List (Fin 29) := [3,6,10,17,18,20,28]
private noncomputable def box39 : List (Fin 29) := [1,6,14,17,19,24,27]
private noncomputable def box40 : List (Fin 29) := [2,6,14,17,19,21,27]
private noncomputable def box41 : List (Fin 29) := [2,6,13,16,18,22,27]
private noncomputable def box42 : List (Fin 29) := [3,8,12,16,18,19,27]
private noncomputable def box43 : List (Fin 29) := [3,9,13,15,17,19,27]
private noncomputable def box44 : List (Fin 29) := [1,11,16,18,19,22,26]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(87,box36),(87,box37),(29,box38),(29,box39),(841,box20),(986,box35),(928,box19),(87,box40),(145,box17),(841,box41),(29,box42),(29,box43),(87,box44)] [] 1015
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box45 : List (Fin 29) := [3,6,8,9,17,21,24]
private noncomputable def pos8 := box45 :: pos6
private noncomputable def neg8 := box45 :: neg1
private noncomputable def mask8 := fullMask 1 box45 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box45 ||| a) eq6
private noncomputable def box46 : List (Fin 29) := [2,7,10,13,19,25,27]
private noncomputable def box47 : List (Fin 29) := [2,9,13,15,16,22,27]
private noncomputable def box48 : List (Fin 29) := [2,7,13,14,16,25,27]
private noncomputable def box49 : List (Fin 29) := [1,7,11,16,19,25,27]
private noncomputable def box50 : List (Fin 29) := [1,10,13,16,19,23,26]
private noncomputable def box51 : List (Fin 29) := [2,5,10,15,19,25,27]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(87,box46),(232,box45),(174,box19),(203,box17),(29,box47),(58,box48),(29,box49),(29,box50),(29,box51)] [(29,box10)] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box52 : List (Fin 29) := [1,2,5,6,20,24,28]
private noncomputable def pos10 := box52 :: pos8
private noncomputable def neg10 := box52 :: neg1
private noncomputable def mask10 := fullMask 1 box52 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box52 ||| a) eq8
private noncomputable def box53 : List (Fin 29) := [4,10,12,14,17,19,26]
private noncomputable def box54 : List (Fin 29) := [3,7,13,16,19,21,25]
private noncomputable def box55 : List (Fin 29) := [4,7,10,13,16,22,27]
private noncomputable def box56 : List (Fin 29) := [4,9,11,13,16,22,26]
private noncomputable def box57 : List (Fin 29) := [4,7,12,14,18,22,25]
private noncomputable def box58 : List (Fin 29) := [3,7,11,13,17,22,27]
private noncomputable def box59 : List (Fin 29) := [3,10,13,14,18,21,25]
private noncomputable def box60 : List (Fin 29) := [7,11,12,13,16,19,26]
private noncomputable def box61 : List (Fin 29) := [7,10,11,14,18,19,25]
private noncomputable def box62 : List (Fin 29) := [2,10,12,14,18,22,26]
private noncomputable def box63 : List (Fin 29) := [3,9,11,15,19,21,25]
private noncomputable def box64 : List (Fin 29) := [4,7,10,13,19,22,26]
private noncomputable def box65 : List (Fin 29) := [3,8,12,16,18,21,25]
private noncomputable def box66 : List (Fin 29) := [3,9,12,15,19,22,24]
private noncomputable def box67 : List (Fin 29) := [3,7,10,15,18,22,26]
private noncomputable def box68 : List (Fin 29) := [3,9,10,16,19,22,25]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(19082,box52),(4582,box53),(14703,box16),(4727,box54),(4582,box19),(1682,box55),(7946,box56),(2262,box57),(2755,box17),(2900,box58),(783,box59),(1189,box60),(4118,box61),(203,box62),(1102,box63),(58,box64),(5539,box65),(2755,box66),(725,box67),(754,box68)] [(2552,box0)] 19285
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box69 : List (Fin 29) := [2,3,6,7,17,24,27]
private noncomputable def pos12 := box69 :: pos10
private noncomputable def neg12 := box69 :: neg1
private noncomputable def mask12 := fullMask 1 box69 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box69 ||| a) eq10
private noncomputable def box70 : List (Fin 29) := [8,10,11,13,16,21,25]
private noncomputable def box71 : List (Fin 29) := [5,9,10,13,18,22,25]
private noncomputable def box72 : List (Fin 29) := [1,10,13,16,20,22,26]
private noncomputable def box73 : List (Fin 29) := [4,8,10,14,18,22,25]
private noncomputable def box74 : List (Fin 29) := [7,10,12,15,16,19,25]
private noncomputable def box75 : List (Fin 29) := [3,8,11,14,19,22,25]
private noncomputable def box76 : List (Fin 29) := [1,9,10,16,19,22,28]
private noncomputable def box77 : List (Fin 29) := [8,9,13,14,16,21,24]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(203,box69),(174,box19),(174,box17),(29,box70),(87,box71),(29,box16),(29,box72),(29,box73),(29,box74),(29,box75),(29,box76),(29,box77)] [(29,box10)] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box78 : List (Fin 29) := [4,8,9,12,16,18,19]
private noncomputable def pos14 := box78 :: pos12
private noncomputable def neg14 := box78 :: neg1
private noncomputable def mask14 := fullMask 1 box78 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box78 ||| a) eq12
private noncomputable def box79 : List (Fin 29) := [1,6,11,13,22,24,28]
private noncomputable def box80 : List (Fin 29) := [2,5,12,15,21,22,27]
private noncomputable def box81 : List (Fin 29) := [2,10,12,13,16,24,27]
private noncomputable def box82 : List (Fin 29) := [3,6,10,16,22,23,25]
private noncomputable def box83 : List (Fin 29) := [2,6,10,13,21,24,27]
private noncomputable def box84 : List (Fin 29) := [2,6,11,15,17,24,27]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(29,box79),(783,box20),(899,box78),(58,box80),(812,box19),(116,box81),(29,box82),(493,box83),(145,box84)] [] 812
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box85 : List (Fin 29) := [2,6,9,10,13,19,27]
private noncomputable def pos16 := box85 :: pos14
private noncomputable def neg16 := box85 :: neg1
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,6,11,13,16,18,22] [2,4,10,12,18,21,24] [4,8,9,10,12,17,24] [3,6,8,9,17,21,24] [1,2,5,6,20,24,28] [2,3,6,7,17,24,27] [4,8,9,12,16,18,19] [2,6,9,10,13,19,27]
private theorem cached16 : fullMask 1 box85 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box85 ||| a) eq14).trans cached16
private noncomputable def box86 : List (Fin 29) := [5,7,12,16,17,22,24]
private noncomputable def box87 : List (Fin 29) := [3,8,11,17,18,21,25]
private noncomputable def box88 : List (Fin 29) := [3,8,12,16,18,23,24]
private noncomputable def box89 : List (Fin 29) := [3,8,10,15,17,22,26]
private noncomputable def box90 : List (Fin 29) := [4,8,14,16,17,21,24]
private noncomputable def box91 : List (Fin 29) := [4,7,12,16,18,22,24]
private noncomputable def box92 : List (Fin 29) := [4,7,8,17,21,24,25]
private noncomputable def box93 : List (Fin 29) := [1,8,12,18,21,24,25]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(203,box85),(116,box20),(29,box86),(29,box18),(145,box19),(87,box17),(29,box87),(29,box88),(29,box89),(58,box90),(29,box91),(29,box92),(29,box93)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box94 : List (Fin 29) := [2,4,6,10,16,18,28]
private noncomputable def pos18 := box94 :: pos16
private noncomputable def neg18 := box94 :: neg1
private noncomputable def mask18 := fullMask 1 box94 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box94 ||| a) eq16
private noncomputable def box95 : List (Fin 29) := [1,9,13,15,20,22,26]
private noncomputable def box96 : List (Fin 29) := [3,8,12,13,18,23,25]
private noncomputable def box97 : List (Fin 29) := [3,7,9,19,21,22,25]
private noncomputable def box98 : List (Fin 29) := [3,7,11,14,20,22,25]
private noncomputable def box99 : List (Fin 29) := [3,7,12,15,21,22,24]
private noncomputable def box100 : List (Fin 29) := [7,9,12,13,18,19,25]
private noncomputable def box101 : List (Fin 29) := [1,8,12,13,20,24,27]
private noncomputable def box102 : List (Fin 29) := [1,7,13,18,20,22,26]
private noncomputable def box103 : List (Fin 29) := [1,9,13,16,20,23,25]
private noncomputable def box104 : List (Fin 29) := [1,7,12,13,20,25,27]
private noncomputable def box105 : List (Fin 29) := [3,5,13,17,20,22,25]
private noncomputable def box106 : List (Fin 29) := [1,8,12,15,19,22,27]
private noncomputable def box107 : List (Fin 29) := [5,7,11,13,18,22,25]
private noncomputable def box108 : List (Fin 29) := [1,9,12,17,19,22,26]
private noncomputable def box109 : List (Fin 29) := [3,9,12,14,19,22,24]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(3103,box94),(87,box95),(1479,box16),(2001,box19),(232,box96),(261,box97),(580,box98),(174,box99),(29,box100),(580,box101),(174,box102),(667,box103),(232,box104),(116,box105),(145,box106),(319,box107),(174,box108),(406,box109)] [(667,box0)] 2436
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box110 : List (Fin 29) := [1,3,8,15,17,19,26]
private noncomputable def pos20 := box110 :: pos18
private noncomputable def neg20 := box110 :: neg1
private noncomputable def mask20 := fullMask 1 box110 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box110 ||| a) eq18
private noncomputable def box111 : List (Fin 29) := [4,8,10,12,16,22,27]
private noncomputable def box112 : List (Fin 29) := [2,5,9,12,23,24,28]
private noncomputable def box113 : List (Fin 29) := [4,7,11,14,20,22,24]
private noncomputable def box114 : List (Fin 29) := [2,7,10,14,19,22,27]
private noncomputable def box115 : List (Fin 29) := [2,7,11,12,19,24,27]
private noncomputable def box116 : List (Fin 29) := [6,7,10,14,19,22,24]
private noncomputable def box117 : List (Fin 29) := [5,7,12,13,20,22,24]
private noncomputable def box118 : List (Fin 29) := [4,7,10,11,18,23,27]
private noncomputable def box119 : List (Fin 29) := [6,10,11,13,16,23,24]
private noncomputable def box120 : List (Fin 29) := [5,8,10,13,16,24,25]
private noncomputable def box121 : List (Fin 29) := [6,7,11,12,18,23,25]
private noncomputable def box122 : List (Fin 29) := [2,10,11,13,22,24,25]
private noncomputable def box123 : List (Fin 29) := [2,6,10,13,19,22,28]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(5539,box20),(32393,box110),(1131,box111),(3393,box112),(11339,box19),(667,box16),(6003,box17),(1653,box113),(290,box114),(899,box115),(2668,box116),(4466,box117),(377,box118),(116,box119),(8845,box120),(7656,box121),(1508,box122),(8613,box123)] [] 23548
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box124 : List (Fin 29) := [4,6,8,10,13,16,27]
private noncomputable def pos22 := box124 :: pos20
private noncomputable def neg22 := box124 :: neg1
private noncomputable def mask22 := fullMask 1 box124 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box124 ||| a) eq20
private noncomputable def box125 : List (Fin 29) := [2,7,11,15,17,24,26]
private noncomputable def box126 : List (Fin 29) := [2,9,12,17,19,22,24]
private noncomputable def box127 : List (Fin 29) := [1,14,16,17,18,21,26]
private noncomputable def box128 : List (Fin 29) := [1,9,14,16,18,22,26]
private noncomputable def box129 : List (Fin 29) := [3,9,13,17,19,21,23]
private noncomputable def box130 : List (Fin 29) := [6,7,14,16,17,22,23]
private noncomputable def box131 : List (Fin 29) := [3,10,15,16,18,21,23]
private noncomputable def box132 : List (Fin 29) := [5,7,12,16,18,19,25]
private noncomputable def box133 : List (Fin 29) := [1,11,15,17,18,23,25]
private noncomputable def box134 : List (Fin 29) := [2,5,13,16,18,24,26]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(2030,box20),(2233,box124),(58,box125),(2117,box126),(145,box127),(87,box128),(1885,box19),(29,box129),(29,box130),(174,box131),(87,box132),(116,box133),(58,box134),(203,box17)] [] 2233
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box135 : List (Fin 29) := [1,2,5,12,16,25,28]
private noncomputable def pos24 := box135 :: pos22
private noncomputable def neg24 := box135 :: neg1
private noncomputable def mask24 := fullMask 1 box135 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box135 ||| a) eq22
private noncomputable def box136 : List (Fin 29) := [4,9,11,15,18,20,24]
private noncomputable def box137 : List (Fin 29) := [4,7,12,15,18,21,24]
private noncomputable def box138 : List (Fin 29) := [3,6,10,15,18,22,26]
private noncomputable def box139 : List (Fin 29) := [3,6,10,13,18,22,27]
private noncomputable def box140 : List (Fin 29) := [6,9,10,13,19,21,24]
private noncomputable def box141 : List (Fin 29) := [4,7,10,14,19,20,26]
private noncomputable def box142 : List (Fin 29) := [3,7,11,16,19,22,24]
private noncomputable def box143 : List (Fin 29) := [3,8,11,16,20,21,24]
private noncomputable def box144 : List (Fin 29) := [3,7,9,13,18,22,27]
private noncomputable def box145 : List (Fin 29) := [5,7,9,13,19,21,26]
private noncomputable def box146 : List (Fin 29) := [4,8,9,17,20,22,24]
private noncomputable def box147 : List (Fin 29) := [6,8,10,15,17,21,24]
private noncomputable def box148 : List (Fin 29) := [4,8,10,15,18,22,24]
private noncomputable def box149 : List (Fin 29) := [4,8,13,14,19,20,24]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(145,box136),(58,box137),(29,box138),(812,box135),(290,box139),(377,box19),(116,box17),(87,box140),(435,box16),(290,box141),(261,box142),(145,box143),(87,box144),(116,box145),(58,box146),(29,box147),(87,box148),(58,box149)] [(116,box0)] 812
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box150 : List (Fin 29) := [2,8,10,12,16,19,24]
private noncomputable def pos26 := box150 :: pos24
private noncomputable def neg26 := box150 :: neg1
private noncomputable def mask26 := fullMask 1 box150 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box150 ||| a) eq24
private noncomputable def box151 : List (Fin 29) := [5,6,9,13,18,23,26]
private noncomputable def box152 : List (Fin 29) := [3,6,9,15,17,22,27]
private noncomputable def box153 : List (Fin 29) := [1,4,13,18,21,23,27]
private noncomputable def box154 : List (Fin 29) := [4,6,10,13,18,22,26]
private noncomputable def box155 : List (Fin 29) := [5,7,11,13,18,21,25]
private noncomputable def box156 : List (Fin 29) := [1,5,13,18,20,22,27]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(174,box20),(29,box151),(203,box150),(116,box152),(29,box16),(29,box17),(29,box153),(116,box19),(58,box154),(29,box155),(29,box156)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box157 : List (Fin 29) := [4,6,10,12,16,18,23]
private noncomputable def pos28 := box157 :: pos26
private noncomputable def neg28 := box157 :: neg1
private noncomputable def mask28 := fullMask 1 box157 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box157 ||| a) eq26
private noncomputable def box158 : List (Fin 29) := [2,8,11,15,17,22,26]
private noncomputable def box159 : List (Fin 29) := [1,9,12,13,21,24,26]
private noncomputable def box160 : List (Fin 29) := [1,9,13,15,20,21,26]
private noncomputable def box161 : List (Fin 29) := [2,5,9,17,20,22,27]
private noncomputable def box162 : List (Fin 29) := [2,5,11,18,19,22,26]
private noncomputable def box163 : List (Fin 29) := [2,7,10,13,19,22,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(203,box20),(232,box157),(29,box158),(29,box159),(29,box160),(58,box161),(87,box16),(58,box19),(58,box162),(58,box163)] [] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box164 : List (Fin 29) := [1,5,7,10,13,26,27]
private noncomputable def pos30 := box164 :: pos28
private noncomputable def neg30 := box164 :: neg1
private noncomputable def mask30 := fullMask 1 box164 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box164 ||| a) eq28
private noncomputable def box165 : List (Fin 29) := [2,6,11,15,19,23,25]
private noncomputable def box166 : List (Fin 29) := [4,7,9,17,19,22,24]
private noncomputable def box167 : List (Fin 29) := [2,6,14,16,21,22,24]
private noncomputable def box168 : List (Fin 29) := [3,8,11,15,19,21,24]
private noncomputable def box169 : List (Fin 29) := [3,9,11,15,18,21,24]
private noncomputable def box170 : List (Fin 29) := [2,8,9,16,20,23,25]
private noncomputable def box171 : List (Fin 29) := [2,9,12,17,21,22,23]
private noncomputable def box172 : List (Fin 29) := [3,6,11,15,17,23,25]
private noncomputable def box173 : List (Fin 29) := [3,7,9,15,19,22,25]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(174,box17),(29,box16),(203,box164),(58,box165),(29,box166),(87,box167),(58,box168),(29,box169),(29,box170),(29,box171),(58,box172),(58,box173)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box174 : List (Fin 29) := [1,5,13,15,16,20,23]
private noncomputable def pos32 := box174 :: pos30
private noncomputable def neg32 := box174 :: neg1
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [2,4,6,10,16,18,28] [1,3,8,15,17,19,26] [4,6,8,10,13,16,27] [1,2,5,12,16,25,28] [2,8,10,12,16,19,24] [4,6,10,12,16,18,23] [1,5,7,10,13,26,27] [1,5,13,15,16,20,23]
private theorem cached32 : fullMask 1 box174 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box174 ||| a) eq30).trans cached32
private noncomputable def box175 : List (Fin 29) := [3,6,10,14,18,24,25]
private noncomputable def box176 : List (Fin 29) := [2,9,10,11,19,24,27]
private noncomputable def box177 : List (Fin 29) := [4,7,9,12,19,22,26]
private noncomputable def box178 : List (Fin 29) := [3,6,10,12,18,22,27]
private noncomputable def box179 : List (Fin 29) := [4,9,10,11,18,21,27]
private noncomputable def box180 : List (Fin 29) := [4,8,9,11,18,22,27]
private noncomputable def box181 : List (Fin 29) := [4,6,10,12,17,22,27]
private noncomputable def box182 : List (Fin 29) := [4,7,10,11,21,22,26]
private noncomputable def box183 : List (Fin 29) := [2,6,10,16,19,24,25]
private noncomputable def box184 : List (Fin 29) := [2,6,10,11,18,24,28]
private noncomputable def box185 : List (Fin 29) := [2,6,8,11,19,25,28]
private noncomputable def box186 : List (Fin 29) := [2,8,11,12,18,25,26]
private noncomputable def box187 : List (Fin 29) := [2,6,8,17,19,24,26]
private noncomputable def box188 : List (Fin 29) := [3,9,11,12,17,22,26]
private noncomputable def box189 : List (Fin 29) := [2,6,10,14,18,24,26]
private noncomputable def box190 : List (Fin 29) := [2,8,10,12,17,24,27]
private noncomputable def box191 : List (Fin 29) := [3,7,10,11,19,25,26]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(87,box19),(725,box16),(3567,box20),(1305,box17),(116,box175),(5684,box174),(899,box176),(1334,box177),(957,box178),(319,box179),(1740,box180),(580,box181),(406,box182),(696,box183),(261,box184),(551,box185),(377,box186),(1827,box187),(667,box188),(609,box189),(464,box190),(377,box191)] [] 5684
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box192 : List (Fin 29) := [1,3,8,15,21,22,26]
private noncomputable def pos34 := box192 :: pos32
private noncomputable def neg34 := box192 :: neg1
private noncomputable def mask34 := fullMask 1 box192 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box192 ||| a) eq32
private noncomputable def box193 : List (Fin 29) := [5,6,10,14,19,22,24]
private noncomputable def box194 : List (Fin 29) := [2,7,10,16,18,23,25]
private noncomputable def box195 : List (Fin 29) := [2,7,10,11,19,24,27]
private noncomputable def box196 : List (Fin 29) := [4,6,11,13,17,23,25]
private noncomputable def box197 : List (Fin 29) := [2,6,11,13,16,24,27]
private noncomputable def box198 : List (Fin 29) := [5,9,10,15,17,20,24]
private noncomputable def box199 : List (Fin 29) := [5,6,10,12,17,21,27]
private noncomputable def box200 : List (Fin 29) := [1,5,10,16,19,24,27]
private noncomputable def box201 : List (Fin 29) := [5,7,10,13,17,19,27]
private noncomputable def box202 : List (Fin 29) := [2,5,9,13,19,24,27]
private noncomputable def box203 : List (Fin 29) := [6,9,11,13,16,19,25]
private noncomputable def box204 : List (Fin 29) := [5,7,9,13,16,24,25]
private noncomputable def box205 : List (Fin 29) := [2,6,12,16,17,24,25]
private noncomputable def box206 : List (Fin 29) := [2,6,10,11,19,25,27]
private noncomputable def box207 : List (Fin 29) := [5,7,10,14,17,19,26]
private noncomputable def box208 : List (Fin 29) := [5,6,10,13,16,19,28]
private noncomputable def box209 : List (Fin 29) := [2,6,9,11,19,23,28]
private noncomputable def box210 : List (Fin 29) := [5,7,11,13,17,20,25]
private noncomputable def box211 : List (Fin 29) := [3,6,9,12,17,23,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(754,box192),(116,box193),(203,box194),(174,box195),(174,box16),(638,box17),(174,box196),(116,box197),(29,box198),(58,box199),(58,box200),(58,box201),(87,box202),(29,box203),(174,box204),(58,box205),(29,box206),(58,box207),(29,box208),(145,box209),(145,box210),(58,box211)] [] 812
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box212 : List (Fin 29) := [1,3,6,10,24,25,27]
private noncomputable def pos36 := box212 :: pos34
private noncomputable def neg36 := box212 :: neg1
private noncomputable def mask36 := fullMask 1 box212 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box212 ||| a) eq34
private noncomputable def box213 : List (Fin 29) := [2,8,11,13,17,22,26]
private noncomputable def box214 : List (Fin 29) := [2,7,12,14,16,22,26]
private noncomputable def box215 : List (Fin 29) := [5,8,11,14,17,19,24]
private noncomputable def box216 : List (Fin 29) := [3,9,11,16,17,22,23]
private noncomputable def box217 : List (Fin 29) := [5,7,10,15,19,21,23]
private noncomputable def box218 : List (Fin 29) := [2,9,11,16,19,21,24]
private noncomputable def box219 : List (Fin 29) := [3,7,9,15,19,21,25]
private noncomputable def box220 : List (Fin 29) := [2,5,9,16,18,22,27]
private noncomputable def box221 : List (Fin 29) := [5,8,9,15,20,21,23]
private noncomputable def box222 : List (Fin 29) := [4,7,9,14,16,21,26]
private noncomputable def box223 : List (Fin 29) := [5,7,9,13,16,21,26]
private noncomputable def box224 : List (Fin 29) := [3,5,8,15,16,22,28]
private noncomputable def box225 : List (Fin 29) := [3,8,13,15,17,22,23]
private noncomputable def box226 : List (Fin 29) := [2,6,13,16,19,22,24]
private noncomputable def box227 : List (Fin 29) := [5,8,11,13,16,21,24]
private noncomputable def box228 : List (Fin 29) := [5,8,12,16,17,20,22]
private noncomputable def box229 : List (Fin 29) := [3,5,8,14,17,21,28]
private noncomputable def box230 : List (Fin 29) := [3,7,11,13,16,21,26]
private noncomputable def box231 : List (Fin 29) := [2,7,11,15,17,21,26]
private noncomputable def box232 : List (Fin 29) := [2,8,10,14,17,22,26]
private noncomputable def box233 : List (Fin 29) := [2,7,10,13,19,22,26]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(7250,box16),(2987,box213),(232,box214),(319,box215),(18502,box17),(16675,box212),(1856,box216),(4292,box217),(2059,box218),(3422,box219),(2784,box220),(232,box221),(1595,box222),(899,box223),(4379,box19),(261,box224),(1769,box225),(3422,box226),(4234,box227),(1363,box228),(1334,box229),(1392,box230),(2871,box231),(348,box232),(5394,box233)] [(6612,box10)] 20097
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box234 : List (Fin 29) := [5,8,9,13,16,19,24]
private noncomputable def pos38 := box234 :: pos36
private noncomputable def neg38 := box234 :: neg1
private noncomputable def mask38 := fullMask 1 box234 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box234 ||| a) eq36
private noncomputable def box235 : List (Fin 29) := [1,7,10,15,18,22,27]
private noncomputable def box236 : List (Fin 29) := [1,4,10,16,20,22,28]
private noncomputable def box237 : List (Fin 29) := [1,9,10,17,18,22,26]
private noncomputable def box238 : List (Fin 29) := [2,4,10,15,21,23,26]
private noncomputable def box239 : List (Fin 29) := [1,6,11,16,19,21,27]
private noncomputable def box240 : List (Fin 29) := [3,6,8,12,18,22,27]
private noncomputable def box241 : List (Fin 29) := [2,6,11,13,17,21,27]
private noncomputable def box242 : List (Fin 29) := [1,6,10,17,19,23,26]
private noncomputable def box243 : List (Fin 29) := [1,5,12,17,21,23,25]
private noncomputable def box244 : List (Fin 29) := [2,6,10,12,17,23,27]
private noncomputable def box245 : List (Fin 29) := [1,7,11,16,21,22,25]
private noncomputable def box246 : List (Fin 29) := [2,6,11,15,18,22,25]
private noncomputable def box247 : List (Fin 29) := [1,4,11,17,21,24,26]
private noncomputable def box248 : List (Fin 29) := [3,6,10,13,16,23,26]
private noncomputable def box249 : List (Fin 29) := [3,4,10,13,18,23,27]
private noncomputable def box250 : List (Fin 29) := [2,4,11,15,19,23,26]
private noncomputable def box251 : List (Fin 29) := [3,4,10,16,19,22,26]
private noncomputable def box252 : List (Fin 29) := [3,7,9,11,17,22,27]
private noncomputable def box253 : List (Fin 29) := [3,6,10,13,19,22,25]
private noncomputable def box254 : List (Fin 29) := [1,6,12,15,19,22,26]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(2146,box235),(290,box236),(1044,box237),(9425,box234),(7685,box20),(4205,box17),(2001,box19),(3306,box238),(87,box239),(2059,box240),(1943,box241),(87,box242),(696,box16),(754,box243),(3886,box244),(1334,box245),(2378,box246),(2755,box247),(435,box248),(348,box249),(667,box250),(609,box251),(1015,box252),(29,box253),(1276,box254)] [] 12180
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box255 : List (Fin 29) := [1,7,9,17,21,23,24]
private noncomputable def box256 : List (Fin 29) := [1,7,9,14,19,24,25]
private noncomputable def box257 : List (Fin 29) := [1,7,9,13,21,24,25]
private noncomputable def box258 : List (Fin 29) := [1,7,9,13,16,24,27]
private noncomputable def box259 : List (Fin 29) := [1,11,13,14,16,19,26]
private noncomputable def box260 : List (Fin 29) := [2,7,9,11,15,23,27]
private noncomputable def box261 : List (Fin 29) := [0,6,10,16,21,25,26]
private noncomputable def box262 : List (Fin 29) := [2,5,8,11,17,22,28]
private noncomputable def box263 : List (Fin 29) := [2,5,8,14,19,22,26]
private noncomputable def box264 : List (Fin 29) := [2,7,8,13,17,22,26]
private noncomputable def box265 : List (Fin 29) := [2,3,9,15,17,22,28]
private noncomputable def box266 : List (Fin 29) := [3,5,12,15,18,20,24]
private noncomputable def box267 : List (Fin 29) := [4,5,12,15,16,20,25]
private noncomputable def box268 : List (Fin 29) := [4,5,10,12,16,20,27]
private noncomputable def box269 : List (Fin 29) := [1,4,11,18,19,23,25]
private noncomputable def box270 : List (Fin 29) := [2,4,10,12,17,23,27]
private noncomputable def box271 : List (Fin 29) := [1,10,12,15,18,21,23]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(1450,box255),(783,box256),(2001,box257),(5104,box258),(783,box259),(6090,box260),(8932,box261),(6148,box262),(7366,box263),(1769,box264),(812,box265),(6902,box266),(1305,box267),(1827,box268),(3219,box269),(2581,box270),(7308,box17),(2900,box271)] [] 16240
private theorem checked40 : leaf40.checkCount tally 6 376740 mask38 pos38 neg1 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq38 checked40
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg1 := SignCertificate.splitExcludes box234 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg1 := SignCertificate.splitExcludes box212 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg1 := SignCertificate.splitExcludes box192 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg1 := SignCertificate.splitExcludes box174 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg1 := SignCertificate.splitExcludes box164 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg1 := SignCertificate.splitExcludes box157 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg1 := SignCertificate.splitExcludes box150 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg1 := SignCertificate.splitExcludes box135 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg1 := SignCertificate.splitExcludes box124 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg1 := SignCertificate.splitExcludes box110 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg1 := SignCertificate.splitExcludes box94 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg1 := SignCertificate.splitExcludes box85 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg1 := SignCertificate.splitExcludes box78 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg1 := SignCertificate.splitExcludes box69 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg1 := SignCertificate.splitExcludes box52 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg1 := SignCertificate.splitExcludes box45 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg1 := SignCertificate.splitExcludes box35 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 neg1 := SignCertificate.splitExcludes box28 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.splitExcludes box21 (by decide) ok4 ok3
private noncomputable def box272 : List (Fin 29) := [1,6,8,15,17,19,22]
private noncomputable def pos41 := box272 :: pos1
private noncomputable def neg41 := box272 :: neg0
private noncomputable def mask41 := fullMask 1 box272 ||| mask1
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box272 ||| a) eq1
private noncomputable def box273 : List (Fin 29) := [4,9,10,11,21,24,26]
private noncomputable def box274 : List (Fin 29) := [3,7,11,13,16,23,27]
private noncomputable def box275 : List (Fin 29) := [3,4,9,12,23,27,28]
private noncomputable def box276 : List (Fin 29) := [2,4,10,16,22,26,27]
private noncomputable def box277 : List (Fin 29) := [3,7,11,13,22,24,25]
private noncomputable def box278 : List (Fin 29) := [2,7,12,13,21,24,26]
private noncomputable def box279 : List (Fin 29) := [2,7,10,13,21,23,27]
private noncomputable def box280 : List (Fin 29) := [3,5,10,12,18,25,28]
private noncomputable def box281 : List (Fin 29) := [3,4,12,13,20,24,28]
private noncomputable def box282 : List (Fin 29) := [3,5,10,12,24,25,27]
private noncomputable def box283 : List (Fin 29) := [2,5,11,13,23,25,27]
private noncomputable def box284 : List (Fin 29) := [2,4,11,16,21,25,27]
private noncomputable def box285 : List (Fin 29) := [4,8,10,13,16,24,26]
private noncomputable def box286 : List (Fin 29) := [2,9,10,13,16,24,28]
private noncomputable def box287 : List (Fin 29) := [3,4,10,13,19,26,28]
private noncomputable def box288 : List (Fin 29) := [3,8,10,13,18,23,26]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(2407,box17),(4292,box19),(87,box273),(9889,box272),(1276,box274),(1595,box275),(203,box276),(348,box277),(232,box278),(1653,box279),(870,box280),(319,box281),(1276,box282),(261,box283),(435,box284),(870,box285),(725,box286),(783,box287),(232,box288)] [] 6699
private theorem checked42 : leaf42.checkCount tally 6 376740 mask1 pos1 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos1 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq1 checked42
private noncomputable def box289 : List (Fin 29) := [2,3,7,9,16,24,27]
private noncomputable def pos43 := box289 :: pos41
private noncomputable def neg43 := box289 :: neg0
private noncomputable def mask43 := fullMask 1 box289 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box289 ||| a) eq41
private noncomputable def box290 : List (Fin 29) := [6,9,12,13,17,20,25]
private noncomputable def box291 : List (Fin 29) := [6,8,11,13,18,22,24]
private noncomputable def box292 : List (Fin 29) := [7,8,12,13,17,19,26]
private noncomputable def box293 : List (Fin 29) := [6,9,10,15,17,22,24]
private noncomputable def box294 : List (Fin 29) := [1,9,15,17,22,24,25]
private noncomputable def box295 : List (Fin 29) := [6,8,10,14,17,21,25]
private noncomputable def box296 : List (Fin 29) := [3,8,10,16,19,22,25]
private noncomputable def box297 : List (Fin 29) := [3,6,12,17,19,22,25]
private noncomputable def box298 : List (Fin 29) := [7,10,13,16,19,21,22]
private noncomputable def box299 : List (Fin 29) := [5,8,10,13,18,22,25]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(1711,box17),(1450,box19),(1624,box289),(116,box290),(58,box291),(58,box292),(58,box293),(58,box294),(203,box16),(377,box295),(116,box44),(58,box296),(232,box297),(29,box298),(870,box299)] [(203,box10),(87,box20)] 1624
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box300 : List (Fin 29) := [3,6,8,9,16,22,25]
private noncomputable def pos45 := box300 :: pos43
private noncomputable def neg45 := box300 :: neg0
private noncomputable def mask45 := fullMask 1 box300 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box300 ||| a) eq43
private noncomputable def box301 : List (Fin 29) := [2,7,11,14,19,24,26]
private noncomputable def box302 : List (Fin 29) := [2,7,11,14,17,24,27]
private noncomputable def box303 : List (Fin 29) := [1,10,14,17,19,21,27]
private noncomputable def box304 : List (Fin 29) := [2,7,10,13,19,24,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(29,box301),(58,box302),(232,box17),(232,box300),(29,box303),(174,box19),(116,box304)] [(29,box20)] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box305 : List (Fin 29) := [1,3,6,7,20,25,28]
private noncomputable def pos47 := box305 :: pos45
private noncomputable def neg47 := box305 :: neg0
private noncomputable def mask47 := fullMask 1 box305 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box305 ||| a) eq45
private noncomputable def box306 : List (Fin 29) := [3,7,9,13,19,22,27]
private noncomputable def box307 : List (Fin 29) := [3,5,13,15,16,25,27]
private noncomputable def box308 : List (Fin 29) := [2,5,10,16,19,24,27]
private noncomputable def box309 : List (Fin 29) := [2,10,13,16,19,22,24]
private noncomputable def box310 : List (Fin 29) := [2,9,11,16,19,22,25]
private noncomputable def box311 : List (Fin 29) := [3,9,10,14,18,21,26]
private noncomputable def box312 : List (Fin 29) := [3,8,10,15,16,24,26]
private noncomputable def box313 : List (Fin 29) := [3,9,10,13,17,23,26]
private noncomputable def box314 : List (Fin 29) := [3,8,12,14,19,21,25]
private noncomputable def box315 : List (Fin 29) := [3,7,13,14,18,22,25]
private noncomputable def box316 : List (Fin 29) := [5,10,13,14,15,21,25]
private noncomputable def box317 : List (Fin 29) := [3,9,14,15,16,22,25]
private noncomputable def box318 : List (Fin 29) := [3,11,12,14,17,21,25]
private noncomputable def box319 : List (Fin 29) := [3,8,13,14,17,22,25]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(174,box306),(4524,box305),(2958,box17),(116,box307),(174,box308),(406,box309),(580,box310),(116,box311),(261,box312),(319,box313),(2146,box19),(2378,box16),(174,box314),(1102,box315),(290,box316),(551,box317),(116,box318),(29,box319)] [(4640,box20)] 2842
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box320 : List (Fin 29) := [2,6,9,12,16,19,24]
private noncomputable def pos49 := box320 :: pos47
private noncomputable def neg49 := box320 :: neg0
private noncomputable def mask49 := fullMask 1 box320 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box320 ||| a) eq47
private noncomputable def box321 : List (Fin 29) := [3,7,8,17,19,22,27]
private noncomputable def box322 : List (Fin 29) := [4,7,8,10,22,25,28]
private noncomputable def box323 : List (Fin 29) := [1,4,8,18,25,27,28]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(58,box321),(116,box17),(203,box19),(348,box320),(29,box322),(29,box16),(58,box323)] [] 203
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box324 : List (Fin 29) := [1,4,10,13,17,20,25]
private noncomputable def pos51 := box324 :: pos49
private noncomputable def neg51 := box324 :: neg0
private noncomputable def mask51 := fullMask 1 box324 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box324 ||| a) eq49
private noncomputable def box325 : List (Fin 29) := [3,7,9,11,18,24,28]
private noncomputable def box326 : List (Fin 29) := [2,7,8,16,20,22,28]
private noncomputable def box327 : List (Fin 29) := [2,6,9,15,19,24,27]
private noncomputable def box328 : List (Fin 29) := [2,7,9,15,19,23,27]
private noncomputable def box329 : List (Fin 29) := [6,7,12,15,16,22,24]
private noncomputable def box330 : List (Fin 29) := [3,7,11,13,16,22,27]
private noncomputable def box331 : List (Fin 29) := [3,7,12,15,16,22,26]
private noncomputable def box332 : List (Fin 29) := [3,6,8,12,19,24,28]
private noncomputable def box333 : List (Fin 29) := [3,7,9,14,18,22,27]
private noncomputable def box334 : List (Fin 29) := [3,7,9,14,16,22,28]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(29,box325),(116,box17),(812,box324),(116,box326),(174,box327),(116,box328),(174,box16),(87,box329),(58,box330),(87,box331),(319,box332),(319,box19),(87,box333),(29,box334)] [] 609
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box335 : List (Fin 29) := [3,6,10,12,16,18,20]
private noncomputable def pos53 := box335 :: pos51
private noncomputable def neg53 := box335 :: neg0
private noncomputable def mask53 : Nat := unionDigits% 29 1 1 seedMask [0,3,7,14,20,25,28] [1,6,8,15,17,19,22] [2,3,7,9,16,24,27] [3,6,8,9,16,22,25] [1,3,6,7,20,25,28] [2,6,9,12,16,19,24] [1,4,10,13,17,20,25] [3,6,10,12,16,18,20]
private theorem cached53 : fullMask 1 box335 ||| mask51 = mask53 := by decide +kernel
private theorem eq53 : fullUnion 1 pos53 = mask53 := (congrArg (fun a => fullMask 1 box335 ||| a) eq51).trans cached53
private noncomputable def box336 : List (Fin 29) := [1,4,9,17,24,25,28]
private noncomputable def box337 : List (Fin 29) := [2,4,7,18,22,25,28]
private noncomputable def box338 : List (Fin 29) := [2,7,12,15,19,23,25]
private noncomputable def box339 : List (Fin 29) := [2,5,8,13,21,25,28]
private noncomputable def box340 : List (Fin 29) := [2,7,8,13,21,26,27]
private noncomputable def box341 : List (Fin 29) := [2,6,9,13,23,24,27]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(58,box17),(232,box335),(174,box19),(145,box16),(29,box336),(87,box337),(29,box338),(29,box339),(29,box340),(29,box341)] [] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box342 : List (Fin 29) := [3,4,6,9,12,20,28]
private noncomputable def pos55 := box342 :: pos53
private noncomputable def neg55 := box342 :: neg0
private noncomputable def mask55 := fullMask 1 box342 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box342 ||| a) eq53
private noncomputable def box343 : List (Fin 29) := [5,8,10,14,18,21,24]
private noncomputable def box344 : List (Fin 29) := [2,7,15,17,19,21,25]
private noncomputable def box345 : List (Fin 29) := [2,8,13,17,19,22,24]
private noncomputable def box346 : List (Fin 29) := [2,7,13,15,18,24,25]
private noncomputable def box347 : List (Fin 29) := [5,7,13,14,16,19,26]
private noncomputable def box348 : List (Fin 29) := [1,6,13,18,19,22,27]
private noncomputable def box349 : List (Fin 29) := [1,10,16,17,19,22,25]
private noncomputable def box350 : List (Fin 29) := [1,8,13,15,18,22,27]
private noncomputable def box351 : List (Fin 29) := [2,5,14,16,19,21,27]
private noncomputable def box352 : List (Fin 29) := [2,7,13,14,18,22,26]
private noncomputable def box353 : List (Fin 29) := [2,7,11,16,19,23,25]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(29,box343),(870,box342),(203,box344),(58,box345),(667,box19),(493,box16),(261,box346),(29,box347),(58,box348),(232,box349),(232,box350),(29,box351),(116,box352),(145,box353)] [(58,box20)] 812
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box354 : List (Fin 29) := [1,8,9,11,16,21,22]
private noncomputable def pos57 := box354 :: pos55
private noncomputable def neg57 := box354 :: neg0
private noncomputable def mask57 := fullMask 1 box354 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box354 ||| a) eq55
private noncomputable def box355 : List (Fin 29) := [2,6,10,13,17,24,28]
private noncomputable def box356 : List (Fin 29) := [2,5,9,16,19,24,27]
private noncomputable def box357 : List (Fin 29) := [3,7,13,17,18,19,26]
private noncomputable def box358 : List (Fin 29) := [5,6,7,17,20,24,26]
private noncomputable def box359 : List (Fin 29) := [6,7,11,14,15,19,27]
private noncomputable def box360 : List (Fin 29) := [3,6,14,15,17,21,26]
private noncomputable def box361 : List (Fin 29) := [4,6,13,15,16,24,25]
private noncomputable def box362 : List (Fin 29) := [3,6,12,15,19,22,25]
private noncomputable def box363 : List (Fin 29) := [2,5,12,15,19,24,26]
private noncomputable def box364 : List (Fin 29) := [2,5,7,17,23,25,27]
private noncomputable def box365 : List (Fin 29) := [3,6,7,13,24,25,27]
private noncomputable def box366 : List (Fin 29) := [4,5,7,15,19,26,27]
private noncomputable def box367 : List (Fin 29) := [3,5,10,15,19,24,26]
private noncomputable def box368 : List (Fin 29) := [2,6,10,15,17,25,27]
private noncomputable def box369 : List (Fin 29) := [3,6,9,15,19,23,26]
private noncomputable def box370 : List (Fin 29) := [4,6,10,14,18,24,25]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(348,box355),(5742,box354),(29,box356),(4727,box17),(754,box357),(348,box358),(29,box359),(29,box360),(29,box361),(174,box362),(1160,box363),(348,box19),(1798,box364),(1914,box365),(232,box366),(1160,box367),(1073,box368),(1044,box369),(87,box370)] [] 5075
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box371 : List (Fin 29) := [1,2,11,13,19,22,25]
private noncomputable def pos59 := box371 :: pos57
private noncomputable def neg59 := box371 :: neg0
private noncomputable def mask59 := fullMask 1 box371 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box371 ||| a) eq57
private noncomputable def box372 : List (Fin 29) := [2,6,7,20,21,24,27]
private noncomputable def box373 : List (Fin 29) := [3,6,9,13,20,24,26]
private noncomputable def box374 : List (Fin 29) := [2,5,12,14,18,23,27]
private noncomputable def box375 : List (Fin 29) := [1,8,10,18,20,22,27]
private noncomputable def box376 : List (Fin 29) := [5,8,9,10,21,23,27]
private noncomputable def box377 : List (Fin 29) := [5,6,7,12,17,26,28]
private noncomputable def box378 : List (Fin 29) := [4,6,7,14,17,24,28]
private noncomputable def box379 : List (Fin 29) := [6,7,9,15,16,21,26]
private noncomputable def box380 : List (Fin 29) := [5,7,10,14,16,21,26]
private noncomputable def box381 : List (Fin 29) := [3,5,9,15,18,23,27]
private noncomputable def box382 : List (Fin 29) := [3,6,8,14,18,24,27]
private noncomputable def box383 : List (Fin 29) := [3,6,10,16,17,23,26]
private noncomputable def box384 : List (Fin 29) := [5,7,10,16,18,21,24]
private noncomputable def box385 : List (Fin 29) := [4,6,10,12,18,24,26]
private noncomputable def box386 : List (Fin 29) := [3,6,10,14,18,21,27]
private noncomputable def box387 : List (Fin 29) := [3,5,7,16,21,24,27]
private noncomputable def box388 : List (Fin 29) := [3,5,8,12,20,24,28]
private noncomputable def box389 : List (Fin 29) := [3,5,7,15,20,23,28]
private noncomputable def box390 : List (Fin 29) := [4,8,9,14,17,21,26]
private noncomputable def box391 : List (Fin 29) := [4,8,10,15,16,20,26]
private noncomputable def box392 : List (Fin 29) := [4,7,10,16,20,21,24]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(1363,box372),(1566,box373),(203,box374),(56985,box17),(68092,box16),(1566,box375),(4031,box19),(127542,box371),(4321,box376),(6322,box377),(19546,box378),(29870,box379),(21982,box380),(17835,box381),(1943,box382),(27724,box383),(11368,box384),(23780,box385),(16994,box386),(16791,box387),(39353,box388),(6902,box389),(7424,box390),(6409,box391),(14964,box392)] [] 129108
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box393 : List (Fin 29) := [1,4,9,12,16,19,27]
private noncomputable def pos61 := box393 :: pos59
private noncomputable def neg61 := box393 :: neg0
private noncomputable def mask61 := fullMask 1 box393 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box393 ||| a) eq59
private noncomputable def box394 : List (Fin 29) := [2,6,7,14,21,24,28]
private noncomputable def box395 : List (Fin 29) := [2,6,8,17,21,25,26]
private noncomputable def box396 : List (Fin 29) := [3,5,10,13,22,24,26]
private noncomputable def box397 : List (Fin 29) := [5,6,10,13,18,21,26]
private noncomputable def box398 : List (Fin 29) := [3,8,10,14,19,22,25]
private noncomputable def box399 : List (Fin 29) := [3,6,10,17,20,22,25]
private noncomputable def box400 : List (Fin 29) := [3,7,11,14,18,22,25]
private noncomputable def box401 : List (Fin 29) := [3,8,13,16,17,21,24]
private noncomputable def box402 : List (Fin 29) := [6,8,10,13,17,22,24]
private noncomputable def box403 : List (Fin 29) := [2,7,8,13,22,24,27]
private noncomputable def box404 : List (Fin 29) := [3,7,8,14,20,24,26]
private noncomputable def box405 : List (Fin 29) := [2,7,13,15,18,23,25]
private noncomputable def box406 : List (Fin 29) := [3,7,10,13,20,24,25]
private noncomputable def box407 : List (Fin 29) := [2,7,8,15,17,24,28]
private noncomputable def box408 : List (Fin 29) := [3,6,8,12,18,24,28]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(174,box394),(4495,box393),(696,box17),(3161,box19),(87,box395),(290,box396),(174,box397),(261,box398),(1856,box399),(696,box400),(261,box401),(377,box402),(377,box403),(145,box404),(696,box405),(261,box406),(1885,box407),(87,box408)] [] 3857
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box409 : List (Fin 29) := [2,3,7,10,18,19,28]
private noncomputable def pos63 := box409 :: pos61
private noncomputable def neg63 := box409 :: neg0
private noncomputable def mask63 := fullMask 1 box409 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box409 ||| a) eq61
private noncomputable def box410 : List (Fin 29) := [3,6,8,16,19,24,26]
private noncomputable def box411 : List (Fin 29) := [4,6,9,13,17,22,27]
private noncomputable def box412 : List (Fin 29) := [4,8,12,13,16,21,25]
private noncomputable def box413 : List (Fin 29) := [4,6,13,17,19,20,24]
private noncomputable def box414 : List (Fin 29) := [4,6,12,15,18,20,25]
private noncomputable def box415 : List (Fin 29) := [5,6,12,16,19,20,24]
private noncomputable def box416 : List (Fin 29) := [3,6,11,14,16,22,27]
private noncomputable def box417 : List (Fin 29) := [3,5,13,15,20,22,25]
private noncomputable def box418 : List (Fin 29) := [3,6,12,13,20,24,25]
private noncomputable def box419 : List (Fin 29) := [1,9,13,17,20,22,25]
private noncomputable def box420 : List (Fin 29) := [1,6,12,16,20,22,27]
private noncomputable def box421 : List (Fin 29) := [5,8,12,13,16,20,25]
private noncomputable def box422 : List (Fin 29) := [4,5,13,15,17,24,25]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(58,box410),(1421,box409),(928,box16),(1363,box19),(29,box411),(696,box412),(58,box413),(87,box414),(145,box415),(58,box416),(145,box417),(29,box418),(145,box419),(406,box420),(58,box421),(261,box422)] [] 1421
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box423 : List (Fin 29) := [3,7,10,12,15,17,22]
private noncomputable def pos65 := box423 :: pos63
private noncomputable def neg65 := box423 :: neg0
private noncomputable def mask65 := fullMask 1 box423 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box423 ||| a) eq63
private noncomputable def box424 : List (Fin 29) := [1,6,9,16,19,24,28]
private noncomputable def box425 : List (Fin 29) := [1,6,9,17,20,25,27]
private noncomputable def box426 : List (Fin 29) := [2,4,8,16,19,25,28]
private noncomputable def box427 : List (Fin 29) := [2,6,9,13,20,24,27]
private noncomputable def box428 : List (Fin 29) := [1,8,13,16,19,24,25]
private noncomputable def box429 : List (Fin 29) := [4,6,8,13,19,24,26]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(29,box424),(58,box425),(203,box423),(29,box16),(58,box17),(203,box19),(116,box426),(87,box427),(29,box428),(29,box429)] [] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box430 : List (Fin 29) := [1,3,6,13,19,24,27]
private noncomputable def pos67 := box430 :: pos65
private noncomputable def neg67 := box430 :: neg0
private noncomputable def mask67 := fullMask 1 box430 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box430 ||| a) eq65
private noncomputable def box431 : List (Fin 29) := [2,5,10,16,21,23,26]
private noncomputable def box432 : List (Fin 29) := [4,7,10,15,18,20,25]
private noncomputable def box433 : List (Fin 29) := [3,7,9,16,20,22,25]
private noncomputable def box434 : List (Fin 29) := [2,8,11,14,17,22,26]
private noncomputable def box435 : List (Fin 29) := [5,7,8,11,17,22,28]
private noncomputable def box436 : List (Fin 29) := [2,9,11,16,20,22,24]
private noncomputable def box437 : List (Fin 29) := [2,8,11,16,18,22,25]
private noncomputable def box438 : List (Fin 29) := [2,9,10,15,21,22,25]
private noncomputable def box439 : List (Fin 29) := [6,7,9,12,18,21,26]
private noncomputable def box440 : List (Fin 29) := [4,9,11,12,16,21,26]
private noncomputable def box441 : List (Fin 29) := [4,9,10,12,18,22,25]
private noncomputable def box442 : List (Fin 29) := [4,8,9,12,17,23,26]
private noncomputable def box443 : List (Fin 29) := [5,7,9,16,17,21,25]
private noncomputable def box444 : List (Fin 29) := [5,8,10,12,15,22,26]
private noncomputable def box445 : List (Fin 29) := [6,9,10,15,17,21,23]
private noncomputable def box446 : List (Fin 29) := [2,7,10,12,17,23,28]
private noncomputable def box447 : List (Fin 29) := [5,7,10,15,16,21,25]
private noncomputable def box448 : List (Fin 29) := [5,7,10,16,17,21,24]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(1189,box431),(1914,box432),(2262,box19),(4089,box17),(2204,box16),(551,box433),(8004,box430),(1711,box434),(870,box435),(464,box436),(1305,box437),(1450,box438),(29,box439),(899,box440),(174,box441),(435,box442),(783,box443),(986,box444),(522,box445),(899,box446),(1334,box447),(87,box448)] [(1044,box10)] 7511
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box449 : List (Fin 29) := [1,9,10,11,13,17,26]
private noncomputable def pos69 := box449 :: pos67
private noncomputable def neg69 := box449 :: neg0
private noncomputable def mask69 : Nat := unionDigits% 29 1 1 mask53 [3,4,6,9,12,20,28] [1,8,9,11,16,21,22] [1,2,11,13,19,22,25] [1,4,9,12,16,19,27] [2,3,7,10,18,19,28] [3,7,10,12,15,17,22] [1,3,6,13,19,24,27] [1,9,10,11,13,17,26]
private theorem cached69 : fullMask 1 box449 ||| mask67 = mask69 := by decide +kernel
private theorem eq69 : fullUnion 1 pos69 = mask69 := (congrArg (fun a => fullMask 1 box449 ||| a) eq67).trans cached69
private noncomputable def box450 : List (Fin 29) := [1,5,15,19,21,24,25]
private noncomputable def box451 : List (Fin 29) := [1,6,7,16,22,25,28]
private noncomputable def box452 : List (Fin 29) := [1,6,7,19,22,24,28]
private noncomputable def box453 : List (Fin 29) := [3,6,8,16,17,23,27]
private noncomputable def box454 : List (Fin 29) := [4,7,8,16,19,22,25]
private noncomputable def box455 : List (Fin 29) := [2,5,8,15,21,24,27]
private noncomputable def box456 : List (Fin 29) := [3,5,7,15,21,24,27]
private noncomputable def box457 : List (Fin 29) := [2,6,10,16,20,24,25]
private noncomputable def box458 : List (Fin 29) := [2,6,9,17,22,24,25]
private noncomputable def box459 : List (Fin 29) := [3,6,8,18,22,23,25]
private noncomputable def box460 : List (Fin 29) := [2,6,12,16,19,22,25]
private noncomputable def box461 : List (Fin 29) := [2,6,13,15,19,22,25]
private noncomputable def box462 : List (Fin 29) := [2,4,7,16,23,24,28]
private noncomputable def box463 : List (Fin 29) := [2,6,7,15,19,24,28]
private noncomputable def box464 : List (Fin 29) := [3,5,7,16,21,23,27]
private noncomputable def box465 : List (Fin 29) := [2,7,13,16,19,22,24]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(203,box450),(87,box451),(174,box452),(4640,box17),(290,box453),(377,box16),(5017,box449),(783,box454),(1827,box455),(899,box456),(841,box457),(87,box458),(2204,box459),(464,box460),(812,box461),(58,box462),(522,box463),(2088,box464),(870,box465),(464,box19)] [] 5481
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box466 : List (Fin 29) := [3,5,8,13,17,19,24]
private noncomputable def pos71 := box466 :: pos69
private noncomputable def neg71 := box466 :: neg0
private noncomputable def mask71 := fullMask 1 box466 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box466 ||| a) eq69
private noncomputable def box467 : List (Fin 29) := [1,8,11,16,22,23,25]
private noncomputable def box468 : List (Fin 29) := [1,7,11,15,20,22,27]
private noncomputable def box469 : List (Fin 29) := [2,7,10,15,16,23,27]
private noncomputable def box470 : List (Fin 29) := [1,6,9,16,21,24,27]
private noncomputable def box471 : List (Fin 29) := [1,6,10,14,21,25,27]
private noncomputable def box472 : List (Fin 29) := [2,6,10,11,22,25,27]
private noncomputable def box473 : List (Fin 29) := [2,9,10,15,16,25,26]
private noncomputable def box474 : List (Fin 29) := [1,7,10,15,21,25,26]
private noncomputable def box475 : List (Fin 29) := [1,7,9,16,21,23,27]
private noncomputable def box476 : List (Fin 29) := [4,6,9,12,20,22,26]
private noncomputable def box477 : List (Fin 29) := [1,7,9,12,21,25,28]
private noncomputable def box478 : List (Fin 29) := [4,7,9,11,16,22,28]
private noncomputable def box479 : List (Fin 29) := [2,7,9,15,21,22,26]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(522,box17),(638,box466),(58,box467),(29,box468),(58,box16),(261,box19),(174,box469),(29,box470),(29,box471),(232,box472),(58,box473),(116,box474),(58,box475),(29,box476),(58,box477),(29,box478),(145,box479)] [] 609
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box480 : List (Fin 29) := [1,5,8,16,19,21,25]
private noncomputable def pos73 := box480 :: pos71
private noncomputable def neg73 := box480 :: neg0
private noncomputable def mask73 := fullMask 1 box480 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box480 ||| a) eq71
private noncomputable def box481 : List (Fin 29) := [3,4,9,11,20,26,28]
private noncomputable def box482 : List (Fin 29) := [3,7,10,13,15,23,27]
private noncomputable def box483 : List (Fin 29) := [3,6,11,13,17,23,26]
private noncomputable def box484 : List (Fin 29) := [3,7,10,13,17,23,26]
private noncomputable def box485 : List (Fin 29) := [2,7,9,11,22,24,27]
private noncomputable def box486 : List (Fin 29) := [4,7,10,15,17,22,24]
private noncomputable def box487 : List (Fin 29) := [2,6,9,12,21,24,27]
private noncomputable def box488 : List (Fin 29) := [2,6,11,14,17,24,26]
private noncomputable def box489 : List (Fin 29) := [2,6,10,12,17,24,28]
private noncomputable def box490 : List (Fin 29) := [2,6,11,15,18,22,26]
private noncomputable def box491 : List (Fin 29) := [4,9,10,11,15,22,27]
private noncomputable def box492 : List (Fin 29) := [3,9,10,15,18,22,24]
private noncomputable def box493 : List (Fin 29) := [2,6,10,15,20,22,26]
private noncomputable def box494 : List (Fin 29) := [2,7,10,13,15,24,28]
private noncomputable def box495 : List (Fin 29) := [4,6,9,12,15,22,28]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(3335,box17),(145,box481),(4060,box480),(1160,box482),(1363,box483),(870,box484),(87,box19),(638,box16),(1276,box485),(377,box486),(812,box487),(638,box488),(174,box489),(377,box490),(174,box491),(348,box492),(580,box493),(377,box494),(29,box495)] [] 4060
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box496 : List (Fin 29) := [2,4,12,13,18,20,21]
private noncomputable def pos75 := box496 :: pos73
private noncomputable def neg75 := box496 :: neg0
private noncomputable def mask75 := fullMask 1 box496 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box496 ||| a) eq73
private noncomputable def box497 : List (Fin 29) := [5,7,9,11,16,23,26]
private noncomputable def box498 : List (Fin 29) := [3,6,7,11,19,25,28]
private noncomputable def box499 : List (Fin 29) := [3,6,10,11,16,23,28]
private noncomputable def box500 : List (Fin 29) := [1,6,9,16,17,25,28]
private noncomputable def box501 : List (Fin 29) := [3,5,7,16,21,25,26]
private noncomputable def box502 : List (Fin 29) := [3,7,9,10,16,26,28]
private noncomputable def box503 : List (Fin 29) := [3,8,10,14,16,21,26]
private noncomputable def box504 : List (Fin 29) := [3,6,8,15,18,24,26]
private noncomputable def box505 : List (Fin 29) := [1,6,8,15,19,25,28]
private noncomputable def box506 : List (Fin 29) := [1,6,9,15,18,24,28]
private noncomputable def box507 : List (Fin 29) := [5,7,8,10,16,23,28]
private noncomputable def box508 : List (Fin 29) := [1,7,10,14,19,24,27]
private noncomputable def box509 : List (Fin 29) := [3,7,10,14,17,24,25]
private noncomputable def box510 : List (Fin 29) := [3,7,10,16,17,22,25]
private noncomputable def box511 : List (Fin 29) := [3,5,10,15,16,23,27]
private noncomputable def box512 : List (Fin 29) := [3,5,8,16,19,25,26]
private noncomputable def box513 : List (Fin 29) := [3,7,9,14,16,22,27]
private noncomputable def box514 : List (Fin 29) := [5,6,8,10,19,24,27]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(1160,box16),(2233,box496),(1479,box19),(58,box497),(435,box498),(261,box499),(493,box500),(116,box501),(261,box502),(29,box503),(174,box504),(493,box505),(203,box506),(87,box507),(638,box508),(29,box509),(551,box510),(203,box511),(116,box512),(58,box513),(174,box514)] [] 2233
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box515 : List (Fin 29) := [1,3,9,16,21,23,25]
private noncomputable def pos77 := box515 :: pos75
private noncomputable def neg77 := box515 :: neg0
private noncomputable def mask77 := fullMask 1 box515 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box515 ||| a) eq75
private noncomputable def box516 : List (Fin 29) := [5,6,7,13,19,24,26]
private noncomputable def box517 : List (Fin 29) := [5,6,8,12,19,22,26]
private noncomputable def box518 : List (Fin 29) := [6,8,10,13,15,20,25]
private noncomputable def box519 : List (Fin 29) := [2,7,9,13,17,24,27]
private noncomputable def box520 : List (Fin 29) := [2,6,12,15,17,20,27]
private noncomputable def box521 : List (Fin 29) := [2,8,10,11,18,24,27]
private noncomputable def box522 : List (Fin 29) := [2,6,8,15,19,23,27]
private noncomputable def box523 : List (Fin 29) := [1,6,11,14,20,23,27]
private noncomputable def box524 : List (Fin 29) := [2,8,11,15,19,22,24]
private noncomputable def box525 : List (Fin 29) := [5,7,8,11,17,24,26]
private noncomputable def box526 : List (Fin 29) := [6,8,11,13,16,19,24]
private noncomputable def box527 : List (Fin 29) := [5,7,11,14,17,19,24]
private noncomputable def box528 : List (Fin 29) := [2,6,10,15,19,22,26]
private noncomputable def box529 : List (Fin 29) := [6,7,10,11,17,19,27]
private noncomputable def box530 : List (Fin 29) := [5,7,10,11,13,22,28]
private noncomputable def box531 : List (Fin 29) := [4,7,10,11,15,22,27]
private noncomputable def box532 : List (Fin 29) := [5,7,9,11,15,22,27]
private noncomputable def box533 : List (Fin 29) := [5,8,9,13,15,19,27]
private noncomputable def box534 : List (Fin 29) := [2,7,11,13,17,23,26]
private noncomputable def box535 : List (Fin 29) := [3,6,8,13,17,24,27]
private noncomputable def box536 : List (Fin 29) := [5,6,8,13,16,22,27]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(7830,box515),(87,box19),(7685,box17),(754,box516),(174,box517),(87,box518),(725,box519),(58,box520),(232,box521),(783,box522),(87,box523),(928,box524),(1711,box525),(145,box526),(58,box527),(2929,box528),(667,box529),(232,box530),(232,box531),(1276,box532),(1479,box533),(2262,box534),(145,box16),(87,box535),(2146,box536)] [] 7917
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box537 : List (Fin 29) := [1,8,10,11,17,23,25]
private noncomputable def pos79 := box537 :: pos77
private noncomputable def neg79 := box537 :: neg0
private noncomputable def mask79 := fullMask 1 box537 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box537 ||| a) eq77
private noncomputable def box538 : List (Fin 29) := [1,5,9,15,19,24,28]
private noncomputable def box539 : List (Fin 29) := [3,5,7,16,21,24,26]
private noncomputable def box540 : List (Fin 29) := [3,6,9,13,16,23,27]
private noncomputable def box541 : List (Fin 29) := [2,6,8,14,21,22,27]
private noncomputable def box542 : List (Fin 29) := [3,6,9,13,19,22,26]
private noncomputable def box543 : List (Fin 29) := [2,5,9,16,19,22,27]
private noncomputable def box544 : List (Fin 29) := [3,7,9,15,18,22,25]
private noncomputable def box545 : List (Fin 29) := [5,7,9,13,18,21,24]
private noncomputable def box546 : List (Fin 29) := [2,7,12,16,19,21,24]
private noncomputable def box547 : List (Fin 29) := [2,5,7,15,20,25,27]
private noncomputable def box548 : List (Fin 29) := [2,6,9,13,17,24,27]
private noncomputable def box549 : List (Fin 29) := [2,7,11,15,16,22,26]
private noncomputable def box550 : List (Fin 29) := [1,7,13,16,19,21,26]
private noncomputable def box551 : List (Fin 29) := [3,6,7,14,21,24,26]
private noncomputable def box552 : List (Fin 29) := [3,5,7,14,21,23,27]
private noncomputable def box553 : List (Fin 29) := [4,6,7,13,18,22,27]
private noncomputable def box554 : List (Fin 29) := [2,7,9,13,18,24,26]
private noncomputable def box555 : List (Fin 29) := [3,6,9,15,18,21,26]
private noncomputable def box556 : List (Fin 29) := [2,5,13,15,16,22,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(58,box538),(232,box539),(58,box19),(1305,box537),(1363,box17),(203,box540),(116,box541),(232,box542),(116,box233),(377,box543),(29,box544),(87,box226),(145,box545),(58,box546),(87,box547),(116,box548),(58,box549),(58,box550),(406,box551),(116,box552),(58,box553),(58,box554),(203,box555),(348,box556)] [] 1421
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box557 : List (Fin 29) := [2,6,8,11,16,22,27]
private noncomputable def pos81 := box557 :: pos79
private noncomputable def neg81 := box557 :: neg0
private noncomputable def mask81 := fullMask 1 box557 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box557 ||| a) eq79
private noncomputable def box558 : List (Fin 29) := [3,6,10,13,19,23,25]
private noncomputable def box559 : List (Fin 29) := [2,6,9,13,15,23,28]
private noncomputable def box560 : List (Fin 29) := [1,7,9,16,20,25,26]
private noncomputable def box561 : List (Fin 29) := [3,4,9,15,19,24,26]
private noncomputable def box562 : List (Fin 29) := [3,7,10,16,17,23,24]
private noncomputable def box563 : List (Fin 29) := [2,7,9,15,19,24,25]
private noncomputable def box564 : List (Fin 29) := [5,7,9,13,17,21,24]
private noncomputable def box565 : List (Fin 29) := [3,5,10,15,17,22,26]
private noncomputable def box566 : List (Fin 29) := [3,7,9,13,18,21,26]
private noncomputable def box567 : List (Fin 29) := [1,5,10,17,21,25,26]
private noncomputable def box568 : List (Fin 29) := [1,3,10,17,20,25,28]
private noncomputable def box569 : List (Fin 29) := [1,5,10,13,18,25,28]
private noncomputable def box570 : List (Fin 29) := [1,9,12,16,19,23,24]
private noncomputable def box571 : List (Fin 29) := [1,9,13,16,18,23,24]
private noncomputable def box572 : List (Fin 29) := [1,4,10,15,19,24,28]
private noncomputable def box573 : List (Fin 29) := [1,5,13,15,19,24,26]
private noncomputable def box574 : List (Fin 29) := [1,7,13,15,21,22,25]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(2320,box19),(8120,box17),(3509,box558),(145,box559),(8816,box557),(58,box560),(1334,box16),(928,box561),(1276,box562),(1189,box563),(1972,box564),(957,box565),(1247,box566),(2523,box567),(522,box568),(261,box569),(1044,box570),(522,box571),(1102,box572),(2117,box573),(1711,box219),(377,box574)] [] 10150
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box575 : List (Fin 29) := [1,8,11,16,18,22,25]
private noncomputable def box576 : List (Fin 29) := [1,4,8,10,23,26,28]
private noncomputable def box577 : List (Fin 29) := [3,5,10,13,19,21,26]
private noncomputable def box578 : List (Fin 29) := [3,5,10,15,19,21,25]
private noncomputable def box579 : List (Fin 29) := [2,7,10,14,19,23,24]
private noncomputable def box580 : List (Fin 29) := [2,6,10,13,17,22,27]
private noncomputable def box581 : List (Fin 29) := [1,7,9,13,16,24,28]
private noncomputable def box582 : List (Fin 29) := [1,6,9,13,17,24,28]
private noncomputable def box583 : List (Fin 29) := [4,8,9,12,16,21,24]
private noncomputable def box584 : List (Fin 29) := [5,7,9,13,16,20,23]
private noncomputable def box585 : List (Fin 29) := [2,5,8,12,19,25,27]
private noncomputable def box586 : List (Fin 29) := [3,6,9,12,17,24,26]
private noncomputable def box587 : List (Fin 29) := [1,5,10,15,18,24,27]
private noncomputable def box588 : List (Fin 29) := [2,6,7,16,19,24,26]
private noncomputable def box589 : List (Fin 29) := [1,3,7,17,22,25,28]
private noncomputable def box590 : List (Fin 29) := [3,6,8,13,21,23,25]
private noncomputable def box591 : List (Fin 29) := [3,6,11,13,16,23,25]
private noncomputable def box592 : List (Fin 29) := [2,8,11,14,16,21,25]
private noncomputable def box593 : List (Fin 29) := [1,7,9,15,19,24,26]
private noncomputable def box594 : List (Fin 29) := [4,6,9,11,17,21,26]
private noncomputable def box595 : List (Fin 29) := [4,8,10,13,15,19,24]
private noncomputable def box596 : List (Fin 29) := [2,7,9,13,19,22,26]
private noncomputable def box597 : List (Fin 29) := [1,6,11,16,19,20,27]
private noncomputable def box598 : List (Fin 29) := [3,8,11,15,16,20,23]
private noncomputable def box599 : List (Fin 29) := [1,3,12,17,20,23,27]
private noncomputable def box600 : List (Fin 29) := [3,6,8,11,20,24,26]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(4843,box575),(319,box576),(24969,box17),(406,box577),(8613,box578),(3132,box579),(16733,box580),(3596,box581),(580,box582),(8120,box583),(2610,box584),(4205,box16),(6554,box585),(203,box586),(10991,box587),(5423,box588),(11339,box589),(11629,box19),(4176,box590),(4205,box591),(1073,box592),(6815,box593),(6786,box594),(609,box595),(7888,box596),(1363,box597),(9570,box598),(957,box599),(1334,box600)] [] 40803
private theorem checked83 : leaf83.checkCount tally 6 376740 mask81 pos81 neg0 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq81 checked83
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box557 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box537 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box515 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box496 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box480 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box466 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box449 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box430 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box423 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box409 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box393 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box371 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box354 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box342 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box335 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box324 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box320 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box305 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box300 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box289 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box272 (by decide) ok43 ok42
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box20 (by decide) ok41 ok2
private noncomputable def box601 : List (Fin 29) := [2,7,9,10,15,17,24]
private noncomputable def pos84 := box601 :: pos0
private noncomputable def neg84 := box601 :: seedNeg
private noncomputable def mask84 := fullMask 1 box601 ||| mask0
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box601 ||| a) eq0
private noncomputable def box602 : List (Fin 29) := [5,6,8,13,20,23,27]
private noncomputable def box603 : List (Fin 29) := [3,6,8,16,20,23,27]
private noncomputable def box604 : List (Fin 29) := [1,6,11,19,20,25,27]
private noncomputable def box605 : List (Fin 29) := [1,6,11,16,21,26,27]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(203,box17),(290,box601),(174,box18),(29,box602),(116,box603),(29,box604),(29,box605)] [(29,box11)] 203
private theorem checked85 : leaf85.checkCount tally 6 376740 mask0 pos0 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos0 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq0 checked85
private noncomputable def box606 : List (Fin 29) := [0,2,5,14,24,26,28]
private noncomputable def pos86 := box606 :: pos84
private noncomputable def neg86 := box606 :: seedNeg
private noncomputable def mask86 := fullMask 1 box606 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box606 ||| a) eq84
private noncomputable def box607 : List (Fin 29) := [3,5,6,10,13,22,26]
private noncomputable def pos87 := box607 :: pos84
private noncomputable def neg87 := box607 :: neg86
private noncomputable def mask87 := fullMask 1 box607 ||| mask84
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box607 ||| a) eq84
private noncomputable def box608 : List (Fin 29) := [2,7,14,16,19,24,25]
private noncomputable def box609 : List (Fin 29) := [2,9,11,18,19,23,25]
private noncomputable def box610 : List (Fin 29) := [6,7,11,15,19,21,24]
private noncomputable def box611 : List (Fin 29) := [2,7,11,17,21,24,25]
private noncomputable def box612 : List (Fin 29) := [2,8,11,16,20,24,25]
private noncomputable def box613 : List (Fin 29) := [2,7,11,16,20,21,27]
private noncomputable def box614 : List (Fin 29) := [1,10,15,19,20,24,25]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(58,box608),(203,box607),(203,box17),(174,box16),(29,box609),(29,box610),(58,box611),(29,box612),(29,box613),(29,box614)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask84 pos84 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos84 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq84 checked88
private noncomputable def box615 : List (Fin 29) := [1,6,9,13,17,21,23]
private noncomputable def pos89 := box615 :: pos87
private noncomputable def neg89 := box615 :: neg86
private noncomputable def mask89 := fullMask 1 box615 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box615 ||| a) eq87
private noncomputable def box616 : List (Fin 29) := [5,6,8,14,21,24,26]
private noncomputable def box617 : List (Fin 29) := [5,8,11,12,16,21,27]
private noncomputable def box618 : List (Fin 29) := [4,5,11,12,19,25,27]
private noncomputable def box619 : List (Fin 29) := [3,4,11,16,20,24,27]
private noncomputable def box620 : List (Fin 29) := [3,7,11,14,19,20,27]
private noncomputable def box621 : List (Fin 29) := [3,8,11,14,17,20,27]
private noncomputable def box622 : List (Fin 29) := [3,8,11,16,18,20,26]
private noncomputable def box623 : List (Fin 29) := [3,8,12,15,18,19,27]
private noncomputable def box624 : List (Fin 29) := [4,7,11,14,16,22,26]
private noncomputable def box625 : List (Fin 29) := [4,8,10,12,16,23,27]
private noncomputable def box626 : List (Fin 29) := [3,8,11,12,16,25,27]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(116,box616),(609,box606),(1769,box615),(58,box617),(232,box618),(29,box619),(406,box17),(58,box620),(319,box621),(203,box622),(29,box623),(87,box624),(261,box625),(29,box626)] [] 1015
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box627 : List (Fin 29) := [0,2,12,19,22,24,25]
private noncomputable def pos91 := box627 :: pos89
private noncomputable def neg91 := box627 :: neg86
private noncomputable def mask91 := fullMask 1 box627 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box627 ||| a) eq89
private noncomputable def box628 : List (Fin 29) := [3,6,8,10,15,21,26]
private noncomputable def pos92 := box628 :: pos89
private noncomputable def neg92 := box628 :: neg91
private noncomputable def mask92 := fullMask 1 box628 ||| mask89
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box628 ||| a) eq89
private noncomputable def box629 : List (Fin 29) := [5,9,12,15,17,19,25]
private noncomputable def box630 : List (Fin 29) := [2,8,10,16,17,23,27]
private noncomputable def box631 : List (Fin 29) := [5,7,12,15,17,22,24]
private noncomputable def box632 : List (Fin 29) := [5,7,10,15,17,19,27]
private noncomputable def box633 : List (Fin 29) := [2,5,14,16,17,25,27]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(1073,box628),(29,box629),(551,box627),(609,box17),(29,box630),(116,box16),(116,box631),(29,box632),(29,box633)] [(58,box10)] 609
private theorem checked93 : leaf93.checkCount tally 6 376740 mask89 pos89 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos89 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq89 checked93
private noncomputable def box634 : List (Fin 29) := [4,5,11,12,14,19,21]
private noncomputable def pos94 := box634 :: pos92
private noncomputable def neg94 := box634 :: neg91
private noncomputable def mask94 := fullMask 1 box634 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box634 ||| a) eq92
private noncomputable def box635 : List (Fin 29) := [3,7,10,13,20,23,26]
private noncomputable def box636 : List (Fin 29) := [3,9,10,14,20,22,25]
private noncomputable def box637 : List (Fin 29) := [3,7,9,17,18,23,26]
private noncomputable def box638 : List (Fin 29) := [6,7,10,13,18,22,25]
private noncomputable def box639 : List (Fin 29) := [3,7,10,14,19,22,26]
private noncomputable def box640 : List (Fin 29) := [1,8,10,17,19,22,28]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(29,box635),(377,box606),(406,box16),(580,box634),(58,box636),(174,box627),(145,box637),(29,box638),(29,box639),(29,box640)] [(174,box19)] 406
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box641 : List (Fin 29) := [3,5,7,11,13,16,28]
private noncomputable def pos96 := box641 :: pos94
private noncomputable def neg96 := box641 :: neg91
private noncomputable def mask96 := fullMask 1 box641 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box641 ||| a) eq94
private noncomputable def box642 : List (Fin 29) := [4,6,10,17,18,21,26]
private noncomputable def box643 : List (Fin 29) := [4,6,10,15,19,21,26]
private noncomputable def box644 : List (Fin 29) := [5,9,10,14,19,21,24]
private noncomputable def box645 : List (Fin 29) := [4,6,11,14,19,21,26]
private noncomputable def box646 : List (Fin 29) := [1,6,14,18,20,24,26]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(29,box17),(203,box16),(232,box641),(203,box627),(58,box642),(58,box643),(58,box644),(29,box645),(29,box646)] [(58,box0)] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box647 : List (Fin 29) := [1,5,11,13,16,21,24]
private noncomputable def pos98 := box647 :: pos96
private noncomputable def neg98 := box647 :: neg91
private noncomputable def mask98 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,21,23,26] [2,7,9,10,15,17,24] [3,5,6,10,13,22,26] [1,6,9,13,17,21,23] [3,6,8,10,15,21,26] [4,5,11,12,14,19,21] [3,5,7,11,13,16,28] [1,5,11,13,16,21,24]
private theorem cached98 : fullMask 1 box647 ||| mask96 = mask98 := by decide +kernel
private theorem eq98 : fullUnion 1 pos98 = mask98 := (congrArg (fun a => fullMask 1 box647 ||| a) eq96).trans cached98
private noncomputable def box648 : List (Fin 29) := [2,6,9,16,21,22,27]
private noncomputable def box649 : List (Fin 29) := [2,6,10,15,22,23,26]
private noncomputable def box650 : List (Fin 29) := [3,6,10,18,19,20,27]
private noncomputable def box651 : List (Fin 29) := [4,7,8,16,20,22,26]
private noncomputable def box652 : List (Fin 29) := [3,7,8,12,19,23,28]
private noncomputable def box653 : List (Fin 29) := [3,7,8,10,20,26,28]
private noncomputable def box654 : List (Fin 29) := [4,6,8,10,19,26,28]
private noncomputable def box655 : List (Fin 29) := [4,6,8,12,20,22,28]
private noncomputable def box656 : List (Fin 29) := [3,7,10,12,18,23,27]
private noncomputable def box657 : List (Fin 29) := [3,7,10,14,18,22,26]
private noncomputable def box658 : List (Fin 29) := [3,7,9,14,19,23,26]
private noncomputable def box659 : List (Fin 29) := [4,6,9,15,19,22,26]
private noncomputable def box660 : List (Fin 29) := [4,6,10,15,19,22,25]
private noncomputable def box661 : List (Fin 29) := [3,7,10,16,19,22,25]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(174,box648),(1450,box649),(1537,box650),(2378,box606),(11890,box647),(4205,box17),(5046,box16),(1537,box651),(435,box652),(1566,box653),(261,box654),(493,box655),(2581,box656),(377,box657),(2175,box658),(1943,box659),(899,box660),(667,box661),(1421,box627)] [(2349,box19)] 9338
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box662 : List (Fin 29) := [1,2,5,7,19,25,28]
private noncomputable def pos100 := box662 :: pos98
private noncomputable def neg100 := box662 :: neg91
private noncomputable def mask100 := fullMask 1 box662 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box662 ||| a) eq98
private noncomputable def box663 : List (Fin 29) := [3,8,10,14,18,21,26]
private noncomputable def box664 : List (Fin 29) := [3,10,12,15,16,20,26]
private noncomputable def box665 : List (Fin 29) := [6,11,13,16,17,20,22]
private noncomputable def box666 : List (Fin 29) := [6,9,13,16,18,20,22]
private noncomputable def box667 : List (Fin 29) := [1,7,13,16,19,22,27]
private noncomputable def box668 : List (Fin 29) := [4,6,11,13,18,22,26]
private noncomputable def box669 : List (Fin 29) := [4,6,11,16,20,22,24]
private noncomputable def box670 : List (Fin 29) := [4,8,11,12,16,21,27]
private noncomputable def box671 : List (Fin 29) := [4,9,12,15,17,20,24]
private noncomputable def box672 : List (Fin 29) := [4,9,12,13,19,21,24]
private noncomputable def box673 : List (Fin 29) := [4,9,12,14,20,21,23]
private noncomputable def box674 : List (Fin 29) := [3,11,13,14,18,21,24]
private noncomputable def box675 : List (Fin 29) := [5,9,12,14,16,21,24]
private noncomputable def box676 : List (Fin 29) := [6,10,12,13,16,21,24]
private noncomputable def box677 : List (Fin 29) := [6,10,11,13,16,22,24]
private noncomputable def box678 : List (Fin 29) := [3,6,11,14,17,22,27]
private noncomputable def box679 : List (Fin 29) := [4,6,10,14,16,22,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(6032,box662),(464,box17),(1450,box663),(957,box627),(1508,box664),(5075,box16),(261,box665),(87,box666),(58,box667),(2233,box668),(1247,box669),(116,box670),(377,box671),(174,box672),(1015,box673),(1856,box674),(464,box675),(1015,box676),(406,box677),(377,box678),(464,box679)] [(406,box0)] 6090
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box680 : List (Fin 29) := [1,4,9,13,15,20,27]
private noncomputable def pos102 := box680 :: pos100
private noncomputable def neg102 := box680 :: neg91
private noncomputable def mask102 := fullMask 1 box680 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box680 ||| a) eq100
private noncomputable def box681 : List (Fin 29) := [7,10,11,12,17,19,26]
private noncomputable def box682 : List (Fin 29) := [6,8,10,16,18,21,23]
private noncomputable def box683 : List (Fin 29) := [3,7,10,16,18,22,25]
private noncomputable def box684 : List (Fin 29) := [3,8,10,15,17,23,25]
private noncomputable def box685 : List (Fin 29) := [2,6,12,14,19,23,26]
private noncomputable def box686 : List (Fin 29) := [3,7,11,14,17,22,26]
private noncomputable def box687 : List (Fin 29) := [3,7,11,15,17,21,26]
private noncomputable def box688 : List (Fin 29) := [3,7,8,11,19,24,28]
private noncomputable def box689 : List (Fin 29) := [3,6,11,16,17,22,26]
private noncomputable def box690 : List (Fin 29) := [3,6,10,17,19,21,26]
private noncomputable def box691 : List (Fin 29) := [3,6,10,14,18,23,26]
private noncomputable def box692 : List (Fin 29) := [5,8,10,12,17,23,25]
private noncomputable def box693 : List (Fin 29) := [5,7,8,11,17,23,28]
private noncomputable def box694 : List (Fin 29) := [6,7,11,15,19,21,23]
private noncomputable def box695 : List (Fin 29) := [6,8,11,14,17,20,24]
private noncomputable def box696 : List (Fin 29) := [5,7,11,14,17,20,25]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(841,box606),(87,box681),(3306,box680),(1131,box682),(638,box683),(145,box684),(1682,box627),(783,box17),(261,box685),(203,box686),(319,box687),(667,box688),(522,box689),(319,box690),(493,box691),(232,box692),(754,box693),(29,box694),(116,box695),(348,box696)] [(261,box10)] 3045
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box697 : List (Fin 29) := [3,4,6,10,14,21,28]
private noncomputable def pos104 := box697 :: pos102
private noncomputable def neg104 := box697 :: neg91
private noncomputable def mask104 := fullMask 1 box697 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box697 ||| a) eq102
private noncomputable def box698 : List (Fin 29) := [5,7,10,13,18,20,26]
private noncomputable def box699 : List (Fin 29) := [5,9,11,15,16,20,24]
private noncomputable def box700 : List (Fin 29) := [2,8,13,15,18,20,26]
private noncomputable def box701 : List (Fin 29) := [1,10,13,16,18,22,26]
private noncomputable def box702 : List (Fin 29) := [1,7,12,16,18,23,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(203,box697),(174,box16),(174,box627),(116,box698),(29,box699),(29,box700),(29,box701),(29,box696),(29,box702),(29,box347)] [] 203
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box703 : List (Fin 29) := [5,7,9,10,11,16,27]
private noncomputable def pos106 := box703 :: pos104
private noncomputable def neg106 := box703 :: neg91
private noncomputable def mask106 := fullMask 1 box703 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box703 ||| a) eq104
private noncomputable def box704 : List (Fin 29) := [3,6,13,15,17,21,26]
private noncomputable def box705 : List (Fin 29) := [3,8,12,14,17,21,25]
private noncomputable def box706 : List (Fin 29) := [2,8,14,16,17,20,26]
private noncomputable def box707 : List (Fin 29) := [3,8,13,15,19,21,23]
private noncomputable def box708 : List (Fin 29) := [1,7,11,17,21,23,26]
private noncomputable def box709 : List (Fin 29) := [4,6,11,16,18,22,24]
private noncomputable def box710 : List (Fin 29) := [3,6,8,15,21,23,26]
private noncomputable def box711 : List (Fin 29) := [6,8,12,14,16,21,23]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(29,box606),(812,box703),(754,box627),(783,box17),(145,box704),(58,box705),(29,box706),(58,box707),(58,box708),(29,box709),(551,box710),(58,box711)] [] 812
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box712 : List (Fin 29) := [1,5,7,10,15,26,27]
private noncomputable def pos108 := box712 :: pos106
private noncomputable def neg108 := box712 :: neg91
private noncomputable def mask108 := fullMask 1 box712 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box712 ||| a) eq106
private noncomputable def box713 : List (Fin 29) := [2,8,13,16,19,21,24]
private noncomputable def box714 : List (Fin 29) := [3,9,11,13,17,22,25]
private noncomputable def box715 : List (Fin 29) := [4,8,9,14,17,22,25]
private noncomputable def box716 : List (Fin 29) := [2,6,11,17,20,22,25]
private noncomputable def box717 : List (Fin 29) := [4,6,13,16,20,21,23]
private noncomputable def box718 : List (Fin 29) := [3,6,9,14,16,22,28]
private noncomputable def box719 : List (Fin 29) := [3,8,11,14,19,21,24]
private noncomputable def box720 : List (Fin 29) := [3,9,11,16,18,22,23]
private noncomputable def box721 : List (Fin 29) := [3,6,9,16,19,23,25]
private noncomputable def box722 : List (Fin 29) := [6,8,9,14,17,22,24]
private noncomputable def box723 : List (Fin 29) := [3,8,11,17,20,21,23]
private noncomputable def box724 : List (Fin 29) := [6,8,11,14,17,20,23]
private noncomputable def box725 : List (Fin 29) := [5,8,11,14,17,21,23]
private noncomputable def box726 : List (Fin 29) := [4,8,11,13,17,22,24]
private noncomputable def box727 : List (Fin 29) := [3,9,11,15,17,21,24]
private noncomputable def box728 : List (Fin 29) := [3,6,9,14,20,22,26]
private noncomputable def box729 : List (Fin 29) := [3,6,13,16,18,22,24]
private noncomputable def box730 : List (Fin 29) := [2,6,9,13,18,23,28]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(1769,box17),(2436,box712),(696,box627),(899,box713),(377,box714),(87,box715),(348,box716),(58,box717),(174,box718),(29,box719),(116,box720),(928,box721),(29,box722),(522,box723),(319,box724),(29,box725),(522,box726),(203,box727),(29,box728),(58,box729),(493,box730)] [(29,box19)] 2436
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box731 : List (Fin 29) := [1,8,11,15,17,20,23]
private noncomputable def pos110 := box731 :: pos108
private noncomputable def neg110 := box731 :: neg91
private noncomputable def mask110 := fullMask 1 box731 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box731 ||| a) eq108
private noncomputable def box732 : List (Fin 29) := [3,9,12,15,16,21,24]
private noncomputable def box733 : List (Fin 29) := [4,6,9,13,18,21,27]
private noncomputable def box734 : List (Fin 29) := [3,6,9,13,18,22,27]
private noncomputable def box735 : List (Fin 29) := [5,7,10,13,16,22,25]
private noncomputable def box736 : List (Fin 29) := [4,7,11,14,16,21,25]
private noncomputable def box737 : List (Fin 29) := [4,7,10,12,18,21,26]
private noncomputable def box738 : List (Fin 29) := [3,6,9,12,19,23,27]
private noncomputable def box739 : List (Fin 29) := [4,7,10,13,16,24,25]
private noncomputable def box740 : List (Fin 29) := [3,7,9,12,16,25,27]
private noncomputable def box741 : List (Fin 29) := [4,6,10,16,19,20,25]
private noncomputable def box742 : List (Fin 29) := [3,6,11,16,18,21,25]
private noncomputable def box743 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def box744 : List (Fin 29) := [3,9,10,14,17,21,25]
private noncomputable def box745 : List (Fin 29) := [3,7,9,13,18,21,27]
private noncomputable def box746 : List (Fin 29) := [3,5,10,16,19,23,25]
private noncomputable def box747 : List (Fin 29) := [4,7,10,14,16,19,27]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(3625,box606),(4843,box731),(87,box732),(348,box733),(2523,box734),(1276,box735),(290,box736),(1653,box737),(377,box738),(29,box739),(638,box740),(1015,box741),(145,box742),(261,box743),(1044,box17),(609,box627),(29,box744),(493,box745),(377,box746),(290,box747)] [(609,box19)] 4669
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box748 : List (Fin 29) := [6,8,10,13,15,17,20]
private noncomputable def pos112 := box748 :: pos110
private noncomputable def neg112 := box748 :: neg91
private noncomputable def mask112 := fullMask 1 box748 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box748 ||| a) eq110
private noncomputable def box749 : List (Fin 29) := [1,5,13,16,18,23,27]
private noncomputable def box750 : List (Fin 29) := [3,7,11,12,19,22,25]
private noncomputable def box751 : List (Fin 29) := [3,5,9,14,19,21,27]
private noncomputable def box752 : List (Fin 29) := [1,5,10,16,21,23,27]
private noncomputable def box753 : List (Fin 29) := [4,7,9,11,18,21,27]
private noncomputable def box754 : List (Fin 29) := [3,5,11,13,18,21,27]
private noncomputable def box755 : List (Fin 29) := [1,3,7,18,22,25,28]
private noncomputable def box756 : List (Fin 29) := [3,4,11,14,19,23,26]
private noncomputable def box757 : List (Fin 29) := [3,7,9,11,21,23,26]
private noncomputable def box758 : List (Fin 29) := [3,7,9,14,18,22,25]
private noncomputable def box759 : List (Fin 29) := [4,6,11,13,16,23,25]
private noncomputable def box760 : List (Fin 29) := [3,7,10,13,16,22,26]
private noncomputable def box761 : List (Fin 29) := [1,6,9,16,20,23,27]
private noncomputable def box762 : List (Fin 29) := [4,7,9,12,16,23,26]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(58,box749),(783,box606),(203,box16),(406,box17),(1218,box748),(232,box750),(638,box627),(174,box751),(377,box752),(435,box753),(29,box754),(232,box755),(377,box756),(58,box757),(261,box758),(58,box759),(58,box760),(145,box761),(145,box762)] [] 1421
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box763 : List (Fin 29) := [2,3,10,15,19,22,26]
private noncomputable def pos114 := box763 :: pos112
private noncomputable def neg114 := box763 :: neg91
private noncomputable def mask114 : Nat := unionDigits% 29 1 1 mask98 [1,2,5,7,19,25,28] [1,4,9,13,15,20,27] [3,4,6,10,14,21,28] [5,7,9,10,11,16,27] [1,5,7,10,15,26,27] [1,8,11,15,17,20,23] [6,8,10,13,15,17,20] [2,3,10,15,19,22,26]
private theorem cached114 : fullMask 1 box763 ||| mask112 = mask114 := by decide +kernel
private theorem eq114 : fullUnion 1 pos114 = mask114 := (congrArg (fun a => fullMask 1 box763 ||| a) eq112).trans cached114
private noncomputable def box764 : List (Fin 29) := [1,6,12,16,18,21,27]
private noncomputable def box765 : List (Fin 29) := [4,8,10,13,16,20,25]
private noncomputable def box766 : List (Fin 29) := [2,6,9,14,20,23,25]
private noncomputable def box767 : List (Fin 29) := [2,6,11,15,17,23,25]
private noncomputable def box768 : List (Fin 29) := [1,6,10,13,21,23,27]
private noncomputable def box769 : List (Fin 29) := [1,6,10,14,19,23,27]
private noncomputable def box770 : List (Fin 29) := [1,6,10,15,18,23,27]
private noncomputable def box771 : List (Fin 29) := [2,6,11,14,18,21,26]
private noncomputable def box772 : List (Fin 29) := [3,7,9,14,18,21,25]
private noncomputable def box773 : List (Fin 29) := [1,6,11,17,21,23,25]
private noncomputable def box774 : List (Fin 29) := [3,6,8,11,18,24,27]
private noncomputable def box775 : List (Fin 29) := [5,7,11,13,16,21,24]
private noncomputable def box776 : List (Fin 29) := [2,7,9,13,20,23,25]
private noncomputable def box777 : List (Fin 29) := [2,7,9,16,18,22,25]
private noncomputable def box778 : List (Fin 29) := [4,6,9,11,18,21,27]
private noncomputable def box779 : List (Fin 29) := [1,5,8,13,19,25,28]
private noncomputable def box780 : List (Fin 29) := [4,6,9,13,17,21,26]
private noncomputable def box781 : List (Fin 29) := [1,6,9,16,20,24,26]
private noncomputable def box782 : List (Fin 29) := [4,7,10,13,17,20,25]
private noncomputable def box783 : List (Fin 29) := [5,7,10,12,17,20,25]
private noncomputable def box784 : List (Fin 29) := [4,7,9,12,17,22,25]
private noncomputable def box785 : List (Fin 29) := [1,5,8,14,20,23,28]
private noncomputable def box786 : List (Fin 29) := [3,6,11,13,19,21,25]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(522,box606),(435,box764),(174,box765),(1305,box17),(29,box766),(87,box767),(116,box768),(232,box769),(145,box770),(1102,box16),(58,box771),(1740,box763),(58,box772),(319,box773),(551,box774),(1276,box775),(174,box776),(29,box777),(58,box778),(377,box779),(29,box780),(290,box781),(203,box782),(29,box783),(870,box784),(435,box785),(290,box786)] [] 2639
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box787 : List (Fin 29) := [1,7,8,16,18,24,26]
private noncomputable def box788 : List (Fin 29) := [1,7,8,13,18,21,28]
private noncomputable def box789 : List (Fin 29) := [1,7,8,12,21,25,26]
private noncomputable def box790 : List (Fin 29) := [1,9,12,13,20,23,24]
private noncomputable def box791 : List (Fin 29) := [2,6,10,15,18,21,25]
private noncomputable def box792 : List (Fin 29) := [4,5,12,15,17,20,23]
private noncomputable def box793 : List (Fin 29) := [4,9,10,11,16,18,26]
private noncomputable def box794 : List (Fin 29) := [3,8,10,11,18,20,25]
private noncomputable def box795 : List (Fin 29) := [4,7,10,11,15,20,26]
private noncomputable def box796 : List (Fin 29) := [3,4,10,11,20,22,27]
private noncomputable def box797 : List (Fin 29) := [0,7,12,17,20,21,27]
private noncomputable def box798 : List (Fin 29) := [2,6,9,13,16,22,27]
private noncomputable def box799 : List (Fin 29) := [3,7,9,13,14,21,27]
private noncomputable def box800 : List (Fin 29) := [1,6,9,14,19,22,27]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(2088,box787),(3973,box788),(551,box789),(145,box790),(4466,box791),(5104,box606),(7279,box792),(2726,box793),(2320,box794),(1914,box795),(464,box796),(261,box797),(3451,box16),(5046,box627),(4234,box798),(3132,box799),(4147,box800)] [] 12383
private theorem checked116 : leaf116.checkCount tally 6 376740 mask114 pos114 neg91 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq114 checked116
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 neg91 := SignCertificate.splitExcludes box763 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 neg91 := SignCertificate.splitExcludes box748 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 neg91 := SignCertificate.splitExcludes box731 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 neg91 := SignCertificate.splitExcludes box712 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 neg91 := SignCertificate.splitExcludes box703 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 neg91 := SignCertificate.splitExcludes box697 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 neg91 := SignCertificate.splitExcludes box680 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 neg91 := SignCertificate.splitExcludes box662 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 neg91 := SignCertificate.splitExcludes box647 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg91 := SignCertificate.splitExcludes box641 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg91 := SignCertificate.splitExcludes box634 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.splitExcludes box628 (by decide) ok94 ok93
private noncomputable def box801 : List (Fin 29) := [3,7,10,12,13,20,22]
private noncomputable def pos117 := box801 :: pos91
private noncomputable def neg117 := box801 :: neg86
private noncomputable def mask117 := fullMask 1 box801 ||| mask91
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box801 ||| a) eq91
private noncomputable def box802 : List (Fin 29) := [1,11,15,18,20,23,25]
private noncomputable def box803 : List (Fin 29) := [1,6,15,19,21,24,26]
private noncomputable def box804 : List (Fin 29) := [4,6,11,16,19,21,25]
private noncomputable def box805 : List (Fin 29) := [4,6,12,16,18,21,25]
private noncomputable def box806 : List (Fin 29) := [5,9,11,15,17,19,25]
private noncomputable def box807 : List (Fin 29) := [5,8,11,15,18,19,25]
private noncomputable def box808 : List (Fin 29) := [2,5,11,17,19,23,27]
private noncomputable def box809 : List (Fin 29) := [2,6,12,16,18,24,26]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(1160,box606),(29,box802),(1392,box801),(1334,box16),(29,box49),(29,box803),(1102,box804),(58,box805),(116,box806),(87,box807),(261,box17),(58,box808),(232,box809)] [] 1421
private theorem checked118 : leaf118.checkCount tally 6 376740 mask91 pos91 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos91 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq91 checked118
private noncomputable def box810 : List (Fin 29) := [1,2,5,13,19,22,27]
private noncomputable def pos119 := box810 :: pos117
private noncomputable def neg119 := box810 :: neg86
private noncomputable def mask119 := fullMask 1 box810 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box810 ||| a) eq117
private noncomputable def box811 : List (Fin 29) := [6,7,10,15,16,23,25]
private noncomputable def box812 : List (Fin 29) := [7,8,10,11,17,24,26]
private noncomputable def box813 : List (Fin 29) := [3,7,9,16,20,24,25]
private noncomputable def box814 : List (Fin 29) := [4,8,9,16,17,21,26]
private noncomputable def box815 : List (Fin 29) := [3,8,11,15,21,22,24]
private noncomputable def box816 : List (Fin 29) := [3,9,11,15,17,22,25]
private noncomputable def box817 : List (Fin 29) := [6,9,11,12,17,22,25]
private noncomputable def box818 : List (Fin 29) := [3,7,9,15,18,23,26]
private noncomputable def box819 : List (Fin 29) := [3,8,10,15,18,23,25]
private noncomputable def box820 : List (Fin 29) := [6,9,11,12,16,21,26]
private noncomputable def box821 : List (Fin 29) := [6,8,11,14,17,21,24]
private noncomputable def box822 : List (Fin 29) := [3,6,10,15,21,24,25]
private noncomputable def box823 : List (Fin 29) := [6,7,10,11,20,23,26]
private noncomputable def box824 : List (Fin 29) := [3,7,11,15,18,21,26]
private noncomputable def box825 : List (Fin 29) := [3,7,10,15,17,23,26]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(348,box606),(2291,box17),(3248,box810),(638,box811),(609,box812),(667,box813),(609,box814),(203,box815),(319,box816),(203,box817),(87,box818),(609,box819),(754,box820),(609,box821),(609,box16),(812,box822),(290,box823),(261,box824),(290,box825)] [] 3248
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box826 : List (Fin 29) := [5,7,9,11,13,16,21]
private noncomputable def pos121 := box826 :: pos119
private noncomputable def neg121 := box826 :: neg86
private noncomputable def mask121 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,21,23,26] [2,7,9,10,15,17,24] [3,5,6,10,13,22,26] [1,6,9,13,17,21,23] [0,2,12,19,22,24,25] [3,7,10,12,13,20,22] [1,2,5,13,19,22,27] [5,7,9,11,13,16,21]
private theorem cached121 : fullMask 1 box826 ||| mask119 = mask121 := by decide +kernel
private theorem eq121 : fullUnion 1 pos121 = mask121 := (congrArg (fun a => fullMask 1 box826 ||| a) eq119).trans cached121
private noncomputable def box827 : List (Fin 29) := [3,9,10,18,20,22,24]
private noncomputable def box828 : List (Fin 29) := [1,4,12,18,23,25,27]
private noncomputable def box829 : List (Fin 29) := [3,8,11,16,19,22,24]
private noncomputable def box830 : List (Fin 29) := [3,6,11,16,20,22,25]
private noncomputable def box831 : List (Fin 29) := [3,6,10,18,19,23,25]
private noncomputable def box832 : List (Fin 29) := [3,7,10,17,19,22,25]
private noncomputable def box833 : List (Fin 29) := [3,8,10,18,19,21,25]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(406,box606),(464,box826),(261,box17),(87,box827),(261,box16),(145,box828),(58,box829),(116,box830),(87,box831),(29,box832),(29,box833)] [(232,box0),(29,box5)] 406
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box834 : List (Fin 29) := [1,8,11,15,16,19,21]
private noncomputable def pos123 := box834 :: pos121
private noncomputable def neg123 := box834 :: neg86
private noncomputable def mask123 := fullMask 1 box834 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box834 ||| a) eq121
private noncomputable def box835 : List (Fin 29) := [2,6,12,13,19,23,27]
private noncomputable def box836 : List (Fin 29) := [4,7,10,13,20,22,25]
private noncomputable def box837 : List (Fin 29) := [4,6,9,12,18,23,27]
private noncomputable def box838 : List (Fin 29) := [3,6,9,13,17,25,27]
private noncomputable def box839 : List (Fin 29) := [3,7,10,16,18,23,25]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(29,box835),(203,box606),(261,box834),(116,box836),(116,box837),(29,box838),(58,box839),(29,box139)] [] 203
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box840 : List (Fin 29) := [1,8,11,13,17,19,23]
private noncomputable def pos125 := box840 :: pos123
private noncomputable def neg125 := box840 :: neg86
private noncomputable def mask125 := fullMask 1 box840 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box840 ||| a) eq123
private noncomputable def box841 : List (Fin 29) := [3,7,10,12,18,22,27]
private noncomputable def box842 : List (Fin 29) := [4,7,10,12,18,22,26]
private noncomputable def box843 : List (Fin 29) := [4,6,10,12,16,21,28]
private noncomputable def box844 : List (Fin 29) := [4,7,9,12,15,22,28]
private noncomputable def box845 : List (Fin 29) := [4,5,10,15,18,21,27]
private noncomputable def box846 : List (Fin 29) := [5,9,10,14,16,21,25]
private noncomputable def box847 : List (Fin 29) := [5,6,10,15,16,22,26]
private noncomputable def box848 : List (Fin 29) := [4,6,9,16,20,22,25]
private noncomputable def box849 : List (Fin 29) := [3,6,10,16,20,22,25]
private noncomputable def box850 : List (Fin 29) := [3,7,12,15,18,21,25]
private noncomputable def box851 : List (Fin 29) := [6,7,9,15,18,21,25]
private noncomputable def box852 : List (Fin 29) := [4,7,9,14,16,21,27]
private noncomputable def box853 : List (Fin 29) := [4,6,9,15,19,21,26]
private noncomputable def box854 : List (Fin 29) := [3,5,9,12,20,25,27]
private noncomputable def box855 : List (Fin 29) := [4,6,12,15,18,21,25]
private noncomputable def box856 : List (Fin 29) := [2,4,9,15,21,25,27]
private noncomputable def box857 : List (Fin 29) := [2,6,10,12,21,24,27]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(7134,box606),(9309,box840),(3132,box841),(174,box842),(203,box843),(58,box844),(551,box845),(58,box846),(319,box847),(1508,box848),(3538,box849),(1392,box850),(870,box851),(3103,box852),(261,box16),(1334,box17),(1102,box853),(667,box854),(435,box855),(261,box856),(754,box857)] [] 8729
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box858 : List (Fin 29) := [3,6,11,12,16,20,21]
private noncomputable def pos127 := box858 :: pos125
private noncomputable def neg127 := box858 :: neg86
private noncomputable def mask127 := fullMask 1 box858 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box858 ||| a) eq125
private noncomputable def box859 : List (Fin 29) := [1,6,10,16,19,23,28]
private noncomputable def box860 : List (Fin 29) := [1,4,12,17,18,25,28]
private noncomputable def box861 : List (Fin 29) := [2,5,10,17,19,25,26]
private noncomputable def box862 : List (Fin 29) := [4,7,10,13,19,22,25]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(29,box859),(145,box606),(261,box858),(203,box16),(29,box860),(58,box861),(116,box862)] [] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box863 : List (Fin 29) := [1,3,10,11,16,24,26]
private noncomputable def pos129 := box863 :: pos127
private noncomputable def neg129 := box863 :: neg86
private noncomputable def mask129 := fullMask 1 box863 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box863 ||| a) eq127
private noncomputable def box864 : List (Fin 29) := [2,6,7,16,19,23,28]
private noncomputable def box865 : List (Fin 29) := [2,6,8,18,21,22,27]
private noncomputable def box866 : List (Fin 29) := [4,5,9,17,21,23,25]
private noncomputable def box867 : List (Fin 29) := [5,8,9,14,17,22,25]
private noncomputable def box868 : List (Fin 29) := [5,7,13,15,20,21,23]
private noncomputable def box869 : List (Fin 29) := [2,6,9,13,21,23,27]
private noncomputable def box870 : List (Fin 29) := [4,7,8,13,17,22,27]
private noncomputable def box871 : List (Fin 29) := [5,7,12,13,19,20,25]
private noncomputable def box872 : List (Fin 29) := [5,6,8,13,20,21,27]
private noncomputable def box873 : List (Fin 29) := [5,6,9,13,17,21,27]
private noncomputable def box874 : List (Fin 29) := [5,6,9,15,19,22,25]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(174,box864),(348,box865),(29,box866),(841,box17),(1015,box863),(290,box867),(377,box338),(174,box16),(145,box868),(116,box869),(145,box870),(87,box871),(58,box872),(174,box873),(203,box874),(29,box433)] [] 1015
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box875 : List (Fin 29) := [1,5,9,13,19,21,25]
private noncomputable def pos131 := box875 :: pos129
private noncomputable def neg131 := box875 :: neg86
private noncomputable def mask131 := fullMask 1 box875 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box875 ||| a) eq129
private noncomputable def box876 : List (Fin 29) := [3,6,10,11,16,24,28]
private noncomputable def box877 : List (Fin 29) := [3,7,8,16,17,22,27]
private noncomputable def box878 : List (Fin 29) := [3,7,8,15,18,24,26]
private noncomputable def box879 : List (Fin 29) := [4,7,10,12,16,22,27]
private noncomputable def box880 : List (Fin 29) := [4,7,11,15,17,23,24]
private noncomputable def box881 : List (Fin 29) := [3,6,11,12,17,23,27]
private noncomputable def box882 : List (Fin 29) := [2,6,8,15,20,23,27]
private noncomputable def box883 : List (Fin 29) := [2,8,11,16,17,22,26]
private noncomputable def box884 : List (Fin 29) := [3,6,10,15,16,22,27]
private noncomputable def box885 : List (Fin 29) := [4,7,10,15,18,23,24]
private noncomputable def box886 : List (Fin 29) := [3,7,9,12,18,23,27]
private noncomputable def box887 : List (Fin 29) := [3,7,11,15,20,23,24]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(58,box606),(29,box16),(116,box17),(232,box875),(29,box876),(29,box877),(29,box878),(29,box879),(29,box880),(29,box881),(29,box882),(87,box883),(29,box884),(29,box885),(29,box886),(29,box887)] [] 203
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box888 : List (Fin 29) := [1,3,9,15,17,21,26]
private noncomputable def pos133 := box888 :: pos131
private noncomputable def neg133 := box888 :: neg86
private noncomputable def mask133 := fullMask 1 box888 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box888 ||| a) eq131
private noncomputable def box889 : List (Fin 29) := [5,6,10,13,20,22,25]
private noncomputable def box890 : List (Fin 29) := [6,8,11,12,16,22,25]
private noncomputable def box891 : List (Fin 29) := [5,6,11,16,19,21,24]
private noncomputable def box892 : List (Fin 29) := [5,7,10,13,18,21,25]
private noncomputable def box893 : List (Fin 29) := [2,7,11,13,16,24,27]
private noncomputable def box894 : List (Fin 29) := [4,7,11,13,20,23,24]
private noncomputable def box895 : List (Fin 29) := [2,7,8,12,19,23,28]
private noncomputable def box896 : List (Fin 29) := [2,7,10,16,20,24,25]
private noncomputable def box897 : List (Fin 29) := [6,8,10,12,19,23,24]
private noncomputable def box898 : List (Fin 29) := [2,8,10,16,19,23,25]
private noncomputable def box899 : List (Fin 29) := [5,6,11,13,18,22,25]
private noncomputable def box900 : List (Fin 29) := [3,6,8,11,22,24,27]
private noncomputable def box901 : List (Fin 29) := [4,6,8,11,16,24,28]
private noncomputable def box902 : List (Fin 29) := [6,7,11,13,20,21,24]
private noncomputable def box903 : List (Fin 29) := [2,6,8,16,19,23,27]
private noncomputable def box904 : List (Fin 29) := [4,7,10,11,16,23,27]
private noncomputable def box905 : List (Fin 29) := [2,7,8,14,20,23,27]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(493,box606),(1827,box888),(116,box889),(1189,box17),(232,box890),(145,box891),(667,box892),(319,box893),(232,box894),(116,box895),(58,box896),(290,box897),(348,box898),(145,box16),(406,box899),(174,box900),(29,box901),(87,box902),(348,box903),(203,box904),(145,box905)] [] 1827
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box906 : List (Fin 29) := [1,5,6,9,13,26,27]
private noncomputable def pos135 := box906 :: pos133
private noncomputable def neg135 := box906 :: neg86
private noncomputable def mask135 := fullMask 1 box906 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box906 ||| a) eq133
private noncomputable def box907 : List (Fin 29) := [2,8,12,16,19,23,24]
private noncomputable def box908 : List (Fin 29) := [2,8,11,16,19,22,25]
private noncomputable def box909 : List (Fin 29) := [3,7,10,15,18,22,25]
private noncomputable def box910 : List (Fin 29) := [3,9,10,17,20,21,24]
private noncomputable def box911 : List (Fin 29) := [3,7,10,17,19,21,25]
private noncomputable def box912 : List (Fin 29) := [4,8,11,15,17,21,24]
private noncomputable def box913 : List (Fin 29) := [2,7,13,16,20,23,24]
private noncomputable def box914 : List (Fin 29) := [2,11,14,16,21,22,23]
private noncomputable def box915 : List (Fin 29) := [3,8,10,16,19,22,24]
private noncomputable def box916 : List (Fin 29) := [3,7,9,19,21,23,24]
private noncomputable def box917 : List (Fin 29) := [3,7,11,15,17,22,25]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(29,box907),(87,box908),(174,box17),(203,box906),(29,box909),(29,box910),(29,box911),(29,box912),(29,box16),(58,box913),(29,box914),(29,box915),(29,box916),(58,box917)] [] 203
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box918 : List (Fin 29) := [2,3,6,13,21,24,25]
private noncomputable def pos137 := box918 :: pos135
private noncomputable def neg137 := box918 :: neg86
private noncomputable def mask137 : Nat := unionDigits% 29 1 1 mask121 [1,8,11,15,16,19,21] [1,8,11,13,17,19,23] [3,6,11,12,16,20,21] [1,3,10,11,16,24,26] [1,5,9,13,19,21,25] [1,3,9,15,17,21,26] [1,5,6,9,13,26,27] [2,3,6,13,21,24,25]
private theorem cached137 : fullMask 1 box918 ||| mask135 = mask137 := by decide +kernel
private theorem eq137 : fullUnion 1 pos137 = mask137 := (congrArg (fun a => fullMask 1 box918 ||| a) eq135).trans cached137
private noncomputable def box919 : List (Fin 29) := [2,5,9,16,17,22,28]
private noncomputable def box920 : List (Fin 29) := [1,5,14,16,18,22,28]
private noncomputable def box921 : List (Fin 29) := [5,8,11,12,16,20,26]
private noncomputable def box922 : List (Fin 29) := [7,10,11,16,17,19,23]
private noncomputable def box923 : List (Fin 29) := [1,7,11,18,19,22,27]
private noncomputable def box924 : List (Fin 29) := [4,7,10,11,18,19,28]
private noncomputable def box925 : List (Fin 29) := [5,7,10,12,16,22,26]
private noncomputable def box926 : List (Fin 29) := [3,7,10,15,16,22,26]
private noncomputable def box927 : List (Fin 29) := [4,7,10,15,16,22,25]
private noncomputable def box928 : List (Fin 29) := [5,9,10,13,16,19,26]
private noncomputable def box929 : List (Fin 29) := [5,7,10,11,18,22,26]
private noncomputable def box930 : List (Fin 29) := [5,10,11,13,16,21,24]
private noncomputable def box931 : List (Fin 29) := [4,6,11,16,19,21,24]
private noncomputable def box932 : List (Fin 29) := [6,8,11,15,16,20,24]
private noncomputable def box933 : List (Fin 29) := [1,10,12,16,19,22,26]
private noncomputable def box934 : List (Fin 29) := [1,9,15,16,21,22,25]
private noncomputable def box935 : List (Fin 29) := [5,8,10,16,18,21,23]
private noncomputable def box936 : List (Fin 29) := [2,5,11,16,18,22,27]
private noncomputable def box937 : List (Fin 29) := [5,7,11,14,16,19,26]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(58,box919),(696,box920),(174,box921),(11107,box918),(783,box922),(11136,box16),(29,box923),(29,box924),(11194,box17),(261,box925),(1276,box926),(319,box927),(638,box928),(7627,box929),(232,box930),(29,box931),(609,box932),(348,box933),(551,box934),(58,box935),(812,box936),(1653,box937)] [] 11977
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box938 : List (Fin 29) := [1,4,7,10,18,20,28]
private noncomputable def pos139 := box938 :: pos137
private noncomputable def neg139 := box938 :: neg86
private noncomputable def mask139 := fullMask 1 box938 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box938 ||| a) eq137
private noncomputable def box939 : List (Fin 29) := [3,6,11,15,19,21,25]
private noncomputable def box940 : List (Fin 29) := [2,5,12,14,22,23,26]
private noncomputable def box941 : List (Fin 29) := [2,6,12,13,16,24,27]
private noncomputable def box942 : List (Fin 29) := [2,6,12,14,18,23,26]
private noncomputable def box943 : List (Fin 29) := [2,8,12,16,19,22,24]
private noncomputable def box944 : List (Fin 29) := [3,8,12,14,16,22,25]
private noncomputable def box945 : List (Fin 29) := [3,7,9,13,18,22,26]
private noncomputable def box946 : List (Fin 29) := [2,5,9,14,19,24,27]
private noncomputable def box947 : List (Fin 29) := [2,5,11,14,19,22,27]
private noncomputable def box948 : List (Fin 29) := [5,9,10,13,16,22,24]
private noncomputable def box949 : List (Fin 29) := [2,9,10,12,19,24,26]
private noncomputable def box950 : List (Fin 29) := [2,6,11,13,20,24,26]
private noncomputable def box951 : List (Fin 29) := [1,9,12,16,19,22,26]
private noncomputable def box952 : List (Fin 29) := [1,6,11,16,23,24,26]
private noncomputable def box953 : List (Fin 29) := [4,9,11,12,16,22,25]
private noncomputable def box954 : List (Fin 29) := [2,6,11,15,17,24,26]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(58,box606),(957,box938),(493,box16),(464,box18),(464,box939),(29,box940),(203,box941),(116,box942),(58,box943),(493,box944),(58,box945),(174,box946),(145,box947),(145,box948),(29,box949),(145,box950),(29,box951),(29,box952),(58,box953),(58,box954)] [] 1015
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box955 : List (Fin 29) := [4,6,9,11,15,17,24]
private noncomputable def pos141 := box955 :: pos139
private noncomputable def neg141 := box955 :: neg86
private noncomputable def mask141 := fullMask 1 box955 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box955 ||| a) eq139
private noncomputable def box956 : List (Fin 29) := [3,6,8,16,20,23,25]
private noncomputable def box957 : List (Fin 29) := [1,7,11,18,20,21,27]
private noncomputable def box958 : List (Fin 29) := [2,8,12,20,21,22,23]
private noncomputable def box959 : List (Fin 29) := [1,8,12,18,21,22,25]
private noncomputable def box960 : List (Fin 29) := [2,5,8,17,21,22,27]
private noncomputable def box961 : List (Fin 29) := [2,6,10,12,21,22,27]
private noncomputable def box962 : List (Fin 29) := [2,3,12,17,22,23,27]
private noncomputable def box963 : List (Fin 29) := [2,8,10,15,18,23,25]
private noncomputable def box964 : List (Fin 29) := [3,7,8,12,17,23,27]
private noncomputable def box965 : List (Fin 29) := [3,7,10,13,19,22,25]
private noncomputable def box966 : List (Fin 29) := [1,8,10,16,21,23,26]
private noncomputable def box967 : List (Fin 29) := [3,8,13,16,19,20,23]
private noncomputable def box968 : List (Fin 29) := [1,8,12,16,19,22,26]
private noncomputable def box969 : List (Fin 29) := [2,5,12,16,19,20,27]
private noncomputable def box970 : List (Fin 29) := [1,7,12,16,19,21,27]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(5481,box606),(203,box956),(7279,box955),(1305,box760),(841,box18),(3451,box17),(1653,box957),(406,box958),(754,box959),(580,box960),(1450,box961),(522,box962),(261,box963),(2407,box16),(116,box964),(3886,box965),(1276,box966),(2900,box967),(29,box968),(232,box969),(1972,box970)] [] 8932
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box971 : List (Fin 29) := [3,5,7,10,16,24,26]
private noncomputable def pos143 := box971 :: pos141
private noncomputable def neg143 := box971 :: neg86
private noncomputable def mask143 := fullMask 1 box971 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box971 ||| a) eq141
private noncomputable def box972 : List (Fin 29) := [4,7,8,13,21,22,25]
private noncomputable def box973 : List (Fin 29) := [2,6,11,13,18,21,27]
private noncomputable def box974 : List (Fin 29) := [1,8,13,16,17,21,27]
private noncomputable def box975 : List (Fin 29) := [2,6,11,19,21,22,24]
private noncomputable def box976 : List (Fin 29) := [3,6,11,13,19,22,25]
private noncomputable def box977 : List (Fin 29) := [1,6,11,17,21,23,26]
private noncomputable def box978 : List (Fin 29) := [2,9,11,13,19,22,25]
private noncomputable def box979 : List (Fin 29) := [2,6,10,18,19,22,25]
private noncomputable def box980 : List (Fin 29) := [2,6,10,15,20,23,25]
private noncomputable def box981 : List (Fin 29) := [2,6,12,14,20,22,25]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(174,box971),(29,box972),(29,box973),(29,box974),(203,box17),(145,box16),(29,box975),(29,box976),(29,box977),(58,box978),(29,box979),(29,box980),(29,box981)] [] 203
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box982 : List (Fin 29) := [3,6,10,13,16,21,25]
private noncomputable def pos145 := box982 :: pos143
private noncomputable def neg145 := box982 :: neg86
private noncomputable def mask145 := fullMask 1 box982 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box982 ||| a) eq143
private noncomputable def box983 : List (Fin 29) := [4,7,8,11,17,22,27]
private noncomputable def box984 : List (Fin 29) := [4,7,11,15,17,21,23]
private noncomputable def box985 : List (Fin 29) := [4,8,9,15,18,20,24]
private noncomputable def box986 : List (Fin 29) := [2,7,11,12,19,22,26]
private noncomputable def box987 : List (Fin 29) := [1,7,11,15,18,24,26]
private noncomputable def box988 : List (Fin 29) := [1,6,10,16,19,22,27]
private noncomputable def box989 : List (Fin 29) := [2,7,11,16,18,22,24]
private noncomputable def box990 : List (Fin 29) := [2,5,8,16,19,22,27]
private noncomputable def box991 : List (Fin 29) := [1,5,11,16,19,23,27]
private noncomputable def box992 : List (Fin 29) := [5,8,11,15,17,20,22]
private noncomputable def box993 : List (Fin 29) := [5,6,9,11,18,22,26]
private noncomputable def box994 : List (Fin 29) := [1,7,9,15,19,23,27]
private noncomputable def box995 : List (Fin 29) := [1,7,9,18,20,23,26]
private noncomputable def box996 : List (Fin 29) := [4,7,9,12,18,22,25]
private noncomputable def box997 : List (Fin 29) := [4,7,9,13,19,22,24]
private noncomputable def box998 : List (Fin 29) := [4,7,9,15,19,22,23]
private noncomputable def box999 : List (Fin 29) := [1,6,8,18,20,23,27]
private noncomputable def box1000 : List (Fin 29) := [3,6,8,11,20,22,27]
private noncomputable def box1001 : List (Fin 29) := [2,7,12,15,19,21,24]
private noncomputable def box1002 : List (Fin 29) := [3,5,10,17,20,22,24]
private noncomputable def box1003 : List (Fin 29) := [1,8,11,17,19,23,25]
private noncomputable def box1004 : List (Fin 29) := [5,8,10,11,19,22,24]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(2610,box606),(261,box983),(406,box984),(812,box985),(2871,box17),(4843,box982),(1943,box986),(435,box987),(29,box988),(145,box989),(551,box990),(1102,box991),(493,box992),(2494,box16),(116,box993),(551,box994),(377,box995),(435,box996),(638,box997),(58,box998),(290,box999),(203,box1000),(232,box1001),(435,box1002),(203,box1003),(174,box1004)] [] 5481
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box1005 : List (Fin 29) := [1,7,10,15,19,23,25]
private noncomputable def box1006 : List (Fin 29) := [1,7,10,14,19,22,26]
private noncomputable def box1007 : List (Fin 29) := [1,7,10,13,18,24,26]
private noncomputable def box1008 : List (Fin 29) := [1,7,10,12,19,24,26]
private noncomputable def box1009 : List (Fin 29) := [2,7,9,11,16,22,27]
private noncomputable def box1010 : List (Fin 29) := [1,3,6,12,19,27,28]
private noncomputable def box1011 : List (Fin 29) := [0,4,6,16,21,26,28]
private noncomputable def box1012 : List (Fin 29) := [4,5,9,14,18,23,24]
private noncomputable def box1013 : List (Fin 29) := [4,5,9,13,21,23,24]
private noncomputable def box1014 : List (Fin 29) := [3,6,8,18,20,22,23]
private noncomputable def box1015 : List (Fin 29) := [3,6,11,13,17,23,25]
private noncomputable def box1016 : List (Fin 29) := [5,8,11,13,15,16,26]
private noncomputable def box1017 : List (Fin 29) := [3,5,8,13,17,25,26]
private noncomputable def box1018 : List (Fin 29) := [2,6,10,16,21,22,23]
private noncomputable def box1019 : List (Fin 29) := [2,5,8,15,17,21,27]
private noncomputable def box1020 : List (Fin 29) := [2,6,11,15,19,21,24]
private noncomputable def box1021 : List (Fin 29) := [2,5,8,16,17,24,26]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(551,box1005),(493,box1006),(232,box1007),(145,box1008),(580,box1009),(203,box1010),(58,box1011),(203,box1012),(87,box1013),(348,box1014),(1276,box17),(783,box1015),(232,box1016),(290,box1017),(203,box1018),(203,box16),(638,box1019),(29,box1020),(87,box1021),(87,box606)] [] 1624
private theorem checked147 : leaf147.checkCount tally 6 376740 mask145 pos145 neg86 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos145 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq145 checked147
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg86 := SignCertificate.splitExcludes box982 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg86 := SignCertificate.splitExcludes box971 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg86 := SignCertificate.splitExcludes box955 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg86 := SignCertificate.splitExcludes box938 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg86 := SignCertificate.splitExcludes box918 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg86 := SignCertificate.splitExcludes box906 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg86 := SignCertificate.splitExcludes box888 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg86 := SignCertificate.splitExcludes box875 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg86 := SignCertificate.splitExcludes box863 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg86 := SignCertificate.splitExcludes box858 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg86 := SignCertificate.splitExcludes box840 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg86 := SignCertificate.splitExcludes box834 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg86 := SignCertificate.splitExcludes box826 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg86 := SignCertificate.splitExcludes box810 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos91 neg86 := SignCertificate.splitExcludes box801 (by decide) ok119 ok118
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg86 := SignCertificate.splitExcludes box627 (by decide) ok117 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg86 := SignCertificate.splitExcludes box615 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.splitExcludes box607 (by decide) ok89 ok88
private noncomputable def box1022 : List (Fin 29) := [1,4,8,13,19,22,23]
private noncomputable def pos148 := box1022 :: pos86
private noncomputable def neg148 := box1022 :: seedNeg
private noncomputable def mask148 := fullMask 1 box1022 ||| mask86
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box1022 ||| a) eq86
private noncomputable def box1023 : List (Fin 29) := [2,7,11,12,17,24,28]
private noncomputable def box1024 : List (Fin 29) := [3,6,10,15,17,25,26]
private noncomputable def box1025 : List (Fin 29) := [5,6,10,16,17,21,26]
private noncomputable def box1026 : List (Fin 29) := [2,7,11,15,16,25,27]
private noncomputable def box1027 : List (Fin 29) := [3,7,10,16,18,21,26]
private noncomputable def box1028 : List (Fin 29) := [3,7,11,12,17,21,28]
private noncomputable def box1029 : List (Fin 29) := [3,6,10,11,20,26,27]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(29,box1023),(145,box17),(290,box1022),(58,box16),(58,box1024),(29,box1025),(87,box1026),(58,box1027),(29,box1028),(58,box1029)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask86 pos86 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos86 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq86 checked149
private noncomputable def box1030 : List (Fin 29) := [0,4,8,12,20,25,28]
private noncomputable def pos150 := box1030 :: pos148
private noncomputable def neg150 := box1030 :: seedNeg
private noncomputable def mask150 := fullMask 1 box1030 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box1030 ||| a) eq148
private noncomputable def box1031 : List (Fin 29) := [1,5,11,13,17,21,24]
private noncomputable def pos151 := box1031 :: pos148
private noncomputable def neg151 := box1031 :: neg150
private noncomputable def mask151 := fullMask 1 box1031 ||| mask148
private theorem eq151 : fullUnion 1 pos151 = mask151 := congrArg (fun a => fullMask 1 box1031 ||| a) eq148
private noncomputable def box1032 : List (Fin 29) := [3,6,8,15,19,23,27]
private noncomputable def box1033 : List (Fin 29) := [5,8,9,14,16,22,26]
private noncomputable def box1034 : List (Fin 29) := [2,8,10,14,16,26,27]
private noncomputable def box1035 : List (Fin 29) := [3,8,10,15,16,23,26]
private noncomputable def box1036 : List (Fin 29) := [6,7,9,15,16,22,26]
private noncomputable def box1037 : List (Fin 29) := [3,7,10,13,16,23,27]
private noncomputable def box1038 : List (Fin 29) := [3,6,10,16,18,22,26]
private noncomputable def box1039 : List (Fin 29) := [2,6,10,16,19,25,26]
private noncomputable def leaf152 : SignCertificate.Tree 29 := .leaf [(609,box1030),(986,box1031),(87,box1032),(58,box1033),(58,box1034),(87,box1035),(116,box657),(29,box16),(58,box1036),(87,box1037),(203,box17),(435,box1038),(29,box1039),(551,box328)] [(29,box19)] 812
private theorem checked152 : leaf152.checkCount tally 6 376740 mask148 pos148 neg151 := by decide +kernel
private theorem ok152 : SignCertificate.Excludes 28 6 pos148 neg151 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf152 thresholdOK eq148 checked152
private noncomputable def box1040 : List (Fin 29) := [2,5,7,11,13,24,26]
private noncomputable def pos153 := box1040 :: pos151
private noncomputable def neg153 := box1040 :: neg150
private noncomputable def mask153 := fullMask 1 box1040 ||| mask151
private theorem eq153 : fullUnion 1 pos153 = mask153 := congrArg (fun a => fullMask 1 box1040 ||| a) eq151
private noncomputable def box1041 : List (Fin 29) := [2,7,9,16,20,22,27]
private noncomputable def box1042 : List (Fin 29) := [1,6,14,18,21,24,26]
private noncomputable def box1043 : List (Fin 29) := [5,9,10,15,16,21,25]
private noncomputable def box1044 : List (Fin 29) := [3,6,10,18,21,22,25]
private noncomputable def box1045 : List (Fin 29) := [3,10,13,15,17,20,25]
private noncomputable def box1046 : List (Fin 29) := [3,9,14,16,19,22,23]
private noncomputable def box1047 : List (Fin 29) := [3,9,10,14,19,22,25]
private noncomputable def box1048 : List (Fin 29) := [3,6,13,16,18,22,25]
private noncomputable def box1049 : List (Fin 29) := [3,6,12,15,20,22,25]
private noncomputable def leaf154 : SignCertificate.Tree 29 := .leaf [(29,box1041),(29,box1042),(870,box1040),(899,box17),(29,box1043),(783,box16),(522,box1044),(29,box1045),(29,box1046),(58,box1047),(87,box1048),(87,box1049)] [(87,box606)] 812
private theorem checked154 : leaf154.checkCount tally 6 376740 mask151 pos151 neg153 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 28 6 pos151 neg153 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf154 thresholdOK eq151 checked154
private noncomputable def box1050 : List (Fin 29) := [1,2,4,12,19,24,28]
private noncomputable def pos155 := box1050 :: pos153
private noncomputable def neg155 := box1050 :: neg150
private noncomputable def mask155 := fullMask 1 box1050 ||| mask153
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box1050 ||| a) eq153
private noncomputable def box1051 : List (Fin 29) := [2,7,9,16,18,23,27]
private noncomputable def box1052 : List (Fin 29) := [6,7,13,14,16,20,25]
private noncomputable def box1053 : List (Fin 29) := [3,6,11,16,18,21,26]
private noncomputable def box1054 : List (Fin 29) := [5,6,11,14,18,22,25]
private noncomputable def box1055 : List (Fin 29) := [5,7,10,14,17,21,25]
private noncomputable def box1056 : List (Fin 29) := [5,7,11,14,15,22,26]
private noncomputable def box1057 : List (Fin 29) := [3,7,11,13,18,22,26]
private noncomputable def box1058 : List (Fin 29) := [3,7,11,14,19,22,25]
private noncomputable def box1059 : List (Fin 29) := [5,8,11,14,16,20,25]
private noncomputable def box1060 : List (Fin 29) := [5,6,10,13,19,21,26]
private noncomputable def box1061 : List (Fin 29) := [5,9,10,13,16,20,26]
private noncomputable def leaf156 : SignCertificate.Tree 29 := .leaf [(58,box1051),(1711,box1050),(319,box1052),(58,box847),(406,box1038),(319,box1053),(1479,box16),(232,box18),(174,box1054),(261,box1055),(87,box1056),(174,box1057),(725,box1058),(145,box1059),(348,box1060),(319,box1061),(145,box17)] [(232,box606)] 1624
private theorem checked156 : leaf156.checkCount tally 6 376740 mask153 pos153 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 28 6 pos153 neg155 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf156 thresholdOK eq153 checked156
private noncomputable def box1062 : List (Fin 29) := [1,7,10,14,17,19,22]
private noncomputable def pos157 := box1062 :: pos155
private noncomputable def neg157 := box1062 :: neg150
private noncomputable def mask157 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,21,23,26] [2,7,9,10,15,17,24] [0,2,5,14,24,26,28] [1,4,8,13,19,22,23] [1,5,11,13,17,21,24] [2,5,7,11,13,24,26] [1,2,4,12,19,24,28] [1,7,10,14,17,19,22]
private theorem cached157 : fullMask 1 box1062 ||| mask155 = mask157 := by decide +kernel
private theorem eq157 : fullUnion 1 pos157 = mask157 := (congrArg (fun a => fullMask 1 box1062 ||| a) eq155).trans cached157
private noncomputable def box1063 : List (Fin 29) := [2,6,11,15,19,24,26]
private noncomputable def box1064 : List (Fin 29) := [3,5,11,14,16,26,27]
private noncomputable def box1065 : List (Fin 29) := [4,5,11,15,16,23,27]
private noncomputable def box1066 : List (Fin 29) := [3,6,9,13,18,23,27]
private noncomputable def box1067 : List (Fin 29) := [3,5,9,15,21,24,26]
private noncomputable def box1068 : List (Fin 29) := [2,5,11,16,18,24,27]
private noncomputable def box1069 : List (Fin 29) := [2,5,13,15,21,24,26]
private noncomputable def box1070 : List (Fin 29) := [3,6,12,15,16,24,26]
private noncomputable def leaf158 : SignCertificate.Tree 29 := .leaf [(203,box1030),(58,box1063),(261,box1062),(29,box1064),(29,box1065),(116,box1066),(29,box1067),(29,box1068),(58,box1069),(29,box1070)] [] 203
private theorem checked158 : leaf158.checkCount tally 6 376740 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 28 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box1071 : List (Fin 29) := [1,5,6,13,19,22,26]
private noncomputable def pos159 := box1071 :: pos157
private noncomputable def neg159 := box1071 :: neg150
private noncomputable def mask159 := fullMask 1 box1071 ||| mask157
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box1071 ||| a) eq157
private noncomputable def box1072 : List (Fin 29) := [2,9,11,16,18,23,25]
private noncomputable def box1073 : List (Fin 29) := [3,10,12,15,16,21,25]
private noncomputable def box1074 : List (Fin 29) := [3,8,11,16,18,20,25]
private noncomputable def box1075 : List (Fin 29) := [3,8,10,13,16,21,27]
private noncomputable def box1076 : List (Fin 29) := [3,9,10,14,17,23,25]
private noncomputable def box1077 : List (Fin 29) := [2,7,10,14,17,24,27]
private noncomputable def box1078 : List (Fin 29) := [3,9,11,15,19,21,24]
private noncomputable def box1079 : List (Fin 29) := [3,8,11,12,17,21,27]
private noncomputable def box1080 : List (Fin 29) := [4,7,10,11,16,24,27]
private noncomputable def box1081 : List (Fin 29) := [3,8,9,11,16,24,28]
private noncomputable def box1082 : List (Fin 29) := [2,7,11,15,21,24,25]
private noncomputable def box1083 : List (Fin 29) := [3,7,9,11,17,23,28]
private noncomputable def box1084 : List (Fin 29) := [3,7,11,16,17,22,25]
private noncomputable def leaf160 : SignCertificate.Tree 29 := .leaf [(783,box1030),(1276,box16),(3741,box1071),(1682,box17),(957,box1072),(319,box1073),(203,box1074),(203,box1075),(29,box1076),(928,box1077),(1160,box1078),(58,box1079),(377,box1080),(319,box1081),(87,box1082),(87,box1083),(464,box1084)] [(29,box606),(870,box19)] 2842
private theorem checked160 : leaf160.checkCount tally 6 376740 mask157 pos157 neg159 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 28 6 pos157 neg159 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf160 thresholdOK eq157 checked160
private noncomputable def box1085 : List (Fin 29) := [2,4,5,11,13,19,28]
private noncomputable def pos161 := box1085 :: pos159
private noncomputable def neg161 := box1085 :: neg150
private noncomputable def mask161 := fullMask 1 box1085 ||| mask159
private theorem eq161 : fullUnion 1 pos161 = mask161 := congrArg (fun a => fullMask 1 box1085 ||| a) eq159
private noncomputable def box1086 : List (Fin 29) := [1,10,13,16,18,24,26]
private noncomputable def box1087 : List (Fin 29) := [3,7,10,14,18,21,26]
private noncomputable def box1088 : List (Fin 29) := [1,7,12,16,22,24,26]
private noncomputable def box1089 : List (Fin 29) := [1,6,14,16,21,25,26]
private noncomputable def box1090 : List (Fin 29) := [1,6,12,19,21,24,26]
private noncomputable def box1091 : List (Fin 29) := [1,9,12,18,21,24,25]
private noncomputable def box1092 : List (Fin 29) := [3,6,12,14,20,22,25]
private noncomputable def box1093 : List (Fin 29) := [3,7,13,14,20,22,24]
private noncomputable def leaf162 : SignCertificate.Tree 29 := .leaf [(232,box1085),(203,box16),(29,box1086),(29,box1087),(116,box683),(29,box1088),(29,box1089),(87,box1090),(29,box1091),(29,box1092),(29,box1093),(29,box18)] [(29,box606)] 203
private theorem checked162 : leaf162.checkCount tally 6 376740 mask159 pos159 neg161 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 28 6 pos159 neg161 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf162 thresholdOK eq159 checked162
private noncomputable def box1094 : List (Fin 29) := [1,4,7,12,14,20,28]
private noncomputable def pos163 := box1094 :: pos161
private noncomputable def neg163 := box1094 :: neg150
private noncomputable def mask163 := fullMask 1 box1094 ||| mask161
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box1094 ||| a) eq161
private noncomputable def box1095 : List (Fin 29) := [3,6,10,16,19,22,25]
private noncomputable def box1096 : List (Fin 29) := [2,5,10,17,21,24,26]
private noncomputable def box1097 : List (Fin 29) := [2,6,11,18,19,22,26]
private noncomputable def box1098 : List (Fin 29) := [2,5,11,15,18,24,27]
private noncomputable def box1099 : List (Fin 29) := [2,8,11,13,19,24,26]
private noncomputable def box1100 : List (Fin 29) := [3,6,11,13,18,23,26]
private noncomputable def box1101 : List (Fin 29) := [5,8,10,13,16,21,25]
private noncomputable def box1102 : List (Fin 29) := [2,9,11,13,21,22,26]
private noncomputable def box1103 : List (Fin 29) := [2,5,13,18,20,24,25]
private noncomputable def leaf164 : SignCertificate.Tree 29 := .leaf [(203,box1094),(58,box18),(145,box16),(145,box1095),(29,box1096),(29,box1097),(29,box169),(58,box1098),(29,box1099),(29,box1100),(29,box1101),(29,box1102),(29,box1103)] [] 203
private theorem checked164 : leaf164.checkCount tally 6 376740 mask161 pos161 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 28 6 pos161 neg163 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf164 thresholdOK eq161 checked164
private noncomputable def box1104 : List (Fin 29) := [1,5,7,10,22,23,26]
private noncomputable def pos165 := box1104 :: pos163
private noncomputable def neg165 := box1104 :: neg150
private noncomputable def mask165 := fullMask 1 box1104 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box1104 ||| a) eq163
private noncomputable def box1105 : List (Fin 29) := [2,6,9,16,18,23,27]
private noncomputable def box1106 : List (Fin 29) := [3,9,12,15,16,19,26]
private noncomputable def box1107 : List (Fin 29) := [3,8,11,14,17,21,25]
private noncomputable def box1108 : List (Fin 29) := [2,6,12,15,16,24,27]
private noncomputable def box1109 : List (Fin 29) := [2,6,12,16,19,24,25]
private noncomputable def box1110 : List (Fin 29) := [2,9,12,15,19,21,25]
private noncomputable def box1111 : List (Fin 29) := [2,8,12,16,19,21,25]
private noncomputable def box1112 : List (Fin 29) := [2,6,11,15,19,21,27]
private noncomputable def box1113 : List (Fin 29) := [3,6,11,13,17,21,27]
private noncomputable def box1114 : List (Fin 29) := [3,6,11,16,19,21,25]
private noncomputable def box1115 : List (Fin 29) := [5,9,11,13,16,21,24]
private noncomputable def leaf166 : SignCertificate.Tree 29 := .leaf [(29,box1105),(58,box1106),(493,box1104),(145,box1107),(174,box16),(406,box17),(58,box1108),(58,box1109),(58,box1110),(29,box1111),(58,box1112),(87,box1113),(116,box1114),(58,box1115)] [(145,box19)] 406
private theorem checked166 : leaf166.checkCount tally 6 376740 mask163 pos163 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 28 6 pos163 neg165 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf166 thresholdOK eq163 checked166
private noncomputable def box1116 : List (Fin 29) := [1,3,11,15,17,21,26]
private noncomputable def pos167 := box1116 :: pos165
private noncomputable def neg167 := box1116 :: neg150
private noncomputable def mask167 := fullMask 1 box1116 ||| mask165
private theorem eq167 : fullUnion 1 pos167 = mask167 := congrArg (fun a => fullMask 1 box1116 ||| a) eq165
private noncomputable def box1117 : List (Fin 29) := [2,6,8,16,18,25,27]
private noncomputable def box1118 : List (Fin 29) := [3,6,8,15,17,23,27]
private noncomputable def box1119 : List (Fin 29) := [5,8,10,13,16,23,24]
private noncomputable def box1120 : List (Fin 29) := [5,7,9,14,18,23,24]
private noncomputable def box1121 : List (Fin 29) := [2,7,9,14,18,23,27]
private noncomputable def box1122 : List (Fin 29) := [4,6,9,16,18,19,27]
private noncomputable def box1123 : List (Fin 29) := [2,6,10,13,19,24,27]
private noncomputable def box1124 : List (Fin 29) := [6,7,10,11,19,21,26]
private noncomputable def box1125 : List (Fin 29) := [6,7,10,13,16,21,25]
private noncomputable def box1126 : List (Fin 29) := [5,6,7,13,21,23,27]
private noncomputable def box1127 : List (Fin 29) := [2,7,10,16,21,23,25]
private noncomputable def box1128 : List (Fin 29) := [5,7,10,13,18,22,24]
private noncomputable def box1129 : List (Fin 29) := [5,6,9,14,18,22,25]
private noncomputable def box1130 : List (Fin 29) := [2,6,9,16,19,22,27]
private noncomputable def leaf168 : SignCertificate.Tree 29 := .leaf [(406,box1117),(174,box1118),(6322,box1116),(3857,box1030),(2059,box1119),(1276,box1120),(1740,box1121),(87,box1122),(1305,box1123),(2639,box17),(29,box1124),(899,box1125),(174,box18),(203,box1126),(493,box1127),(1856,box1128),(841,box1129),(2552,box1130)] [] 6496
private theorem checked168 : leaf168.checkCount tally 6 376740 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 28 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box1131 : List (Fin 29) := [2,6,9,10,15,18,27]
private noncomputable def pos169 := box1131 :: pos167
private noncomputable def neg169 := box1131 :: neg150
private noncomputable def mask169 := fullMask 1 box1131 ||| mask167
private theorem eq169 : fullUnion 1 pos169 = mask169 := congrArg (fun a => fullMask 1 box1131 ||| a) eq167
private noncomputable def box1132 : List (Fin 29) := [3,7,11,13,16,22,26]
private noncomputable def box1133 : List (Fin 29) := [1,7,15,17,21,24,25]
private noncomputable def box1134 : List (Fin 29) := [3,7,13,14,19,21,24]
private noncomputable def box1135 : List (Fin 29) := [3,7,11,16,19,21,24]
private noncomputable def box1136 : List (Fin 29) := [3,8,11,13,16,23,25]
private noncomputable def box1137 : List (Fin 29) := [5,7,11,14,16,21,24]
private noncomputable def box1138 : List (Fin 29) := [1,8,14,17,19,22,26]
private noncomputable def box1139 : List (Fin 29) := [3,7,11,14,20,22,24]
private noncomputable def leaf170 : SignCertificate.Tree 29 := .leaf [(290,box1030),(116,box17),(29,box1132),(406,box1131),(29,box1133),(348,box18),(58,box1134),(203,box1135),(87,box1136),(58,box1137),(29,box1138),(29,box1139)] [] 406
private theorem checked170 : leaf170.checkCount tally 6 376740 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 28 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1140 : List (Fin 29) := [3,6,9,13,16,19,21]
private noncomputable def pos171 := box1140 :: pos169
private noncomputable def neg171 := box1140 :: neg150
private noncomputable def mask171 := fullMask 1 box1140 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box1140 ||| a) eq169
private noncomputable def box1141 : List (Fin 29) := [2,5,11,14,18,22,28]
private noncomputable def box1142 : List (Fin 29) := [2,5,13,14,20,22,27]
private noncomputable def box1143 : List (Fin 29) := [5,7,9,14,17,22,24]
private noncomputable def box1144 : List (Fin 29) := [3,4,9,17,19,23,27]
private noncomputable def box1145 : List (Fin 29) := [2,6,10,11,22,26,27]
private noncomputable def box1146 : List (Fin 29) := [2,7,11,15,17,23,26]
private noncomputable def box1147 : List (Fin 29) := [2,7,11,14,18,23,26]
private noncomputable def box1148 : List (Fin 29) := [2,5,14,15,22,24,25]
private noncomputable def box1149 : List (Fin 29) := [1,5,10,18,22,24,27]
private noncomputable def box1150 : List (Fin 29) := [1,5,11,17,22,24,27]
private noncomputable def box1151 : List (Fin 29) := [1,5,9,18,22,25,27]
private noncomputable def box1152 : List (Fin 29) := [5,7,9,14,15,21,26]
private noncomputable def box1153 : List (Fin 29) := [1,7,9,14,24,25,27]
private noncomputable def box1154 : List (Fin 29) := [5,7,10,12,14,24,26]
private noncomputable def leaf172 : SignCertificate.Tree 29 := .leaf [(58,box1141),(58,box1142),(145,box1143),(116,box1144),(2204,box16),(7598,box1140),(5945,box1030),(1711,box17),(232,box1145),(3422,box1146),(2639,box1147),(1305,box1148),(3277,box1149),(1363,box1150),(29,box1151),(899,box1152),(435,box1153),(464,box18),(58,box1154)] [] 7714
private theorem checked172 : leaf172.checkCount tally 6 376740 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 28 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1155 : List (Fin 29) := [1,3,8,10,17,26,27]
private noncomputable def pos173 := box1155 :: pos171
private noncomputable def neg173 := box1155 :: neg150
private noncomputable def mask173 : Nat := unionDigits% 29 1 1 mask157 [1,5,6,13,19,22,26] [2,4,5,11,13,19,28] [1,4,7,12,14,20,28] [1,5,7,10,22,23,26] [1,3,11,15,17,21,26] [2,6,9,10,15,18,27] [3,6,9,13,16,19,21] [1,3,8,10,17,26,27]
private theorem cached173 : fullMask 1 box1155 ||| mask171 = mask173 := by decide +kernel
private theorem eq173 : fullUnion 1 pos173 = mask173 := (congrArg (fun a => fullMask 1 box1155 ||| a) eq171).trans cached173
private noncomputable def box1156 : List (Fin 29) := [4,6,12,15,19,21,23]
private noncomputable def box1157 : List (Fin 29) := [2,9,11,16,18,23,24]
private noncomputable def box1158 : List (Fin 29) := [2,9,10,14,18,24,25]
private noncomputable def box1159 : List (Fin 29) := [6,7,9,13,15,23,25]
private noncomputable def box1160 : List (Fin 29) := [5,7,9,13,20,21,24]
private noncomputable def box1161 : List (Fin 29) := [2,6,12,18,21,22,24]
private noncomputable def box1162 : List (Fin 29) := [2,7,13,15,20,22,24]
private noncomputable def box1163 : List (Fin 29) := [6,7,10,11,19,21,25]
private noncomputable def box1164 : List (Fin 29) := [5,6,11,12,16,24,25]
private noncomputable def box1165 : List (Fin 29) := [5,7,11,15,16,22,23]
private noncomputable def box1166 : List (Fin 29) := [2,6,11,16,21,22,25]
private noncomputable def box1167 : List (Fin 29) := [4,6,9,13,19,22,25]
private noncomputable def box1168 : List (Fin 29) := [4,5,9,15,19,23,25]
private noncomputable def leaf174 : SignCertificate.Tree 29 := .leaf [(87,box1156),(1015,box17),(1015,box1155),(261,box1157),(29,box1158),(319,box1159),(145,box1160),(174,box1161),(87,box1162),(145,box465),(58,box1163),(29,box1164),(261,box1165),(319,box1166),(29,box1167),(232,box1168)] [] 1015
private theorem checked174 : leaf174.checkCount tally 6 376740 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 28 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1169 : List (Fin 29) := [1,3,7,16,21,24,26]
private noncomputable def pos175 := box1169 :: pos173
private noncomputable def neg175 := box1169 :: neg150
private noncomputable def mask175 := fullMask 1 box1169 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1169 ||| a) eq173
private noncomputable def box1170 : List (Fin 29) := [2,4,10,15,18,23,28]
private noncomputable def box1171 : List (Fin 29) := [7,10,11,13,18,19,22]
private noncomputable def box1172 : List (Fin 29) := [5,6,9,14,16,22,25]
private noncomputable def box1173 : List (Fin 29) := [5,6,9,13,17,22,25]
private noncomputable def box1174 : List (Fin 29) := [3,7,10,13,17,21,26]
private noncomputable def box1175 : List (Fin 29) := [5,8,10,11,15,23,25]
private noncomputable def box1176 : List (Fin 29) := [2,10,11,13,17,24,25]
private noncomputable def box1177 : List (Fin 29) := [2,8,11,13,19,23,25]
private noncomputable def box1178 : List (Fin 29) := [2,6,10,14,20,21,27]
private noncomputable def box1179 : List (Fin 29) := [2,8,11,12,17,22,27]
private noncomputable def box1180 : List (Fin 29) := [2,6,9,15,18,22,27]
private noncomputable def box1181 : List (Fin 29) := [2,9,10,12,20,21,27]
private noncomputable def box1182 : List (Fin 29) := [2,8,10,12,18,22,27]
private noncomputable def box1183 : List (Fin 29) := [6,8,11,13,17,19,23]
private noncomputable def box1184 : List (Fin 29) := [2,5,10,17,18,22,27]
private noncomputable def box1185 : List (Fin 29) := [5,6,10,12,17,19,27]
private noncomputable def box1186 : List (Fin 29) := [5,8,9,11,17,19,27]
private noncomputable def leaf176 : SignCertificate.Tree 29 := .leaf [(87,box1170),(29,box1171),(29,box1172),(232,box1173),(725,box17),(116,box16),(29,box1174),(783,box1169),(348,box1175),(29,box1176),(174,box1177),(58,box1178),(116,box1179),(261,box1180),(29,box1181),(29,box1182),(87,box1183),(29,box1184),(145,box1185),(29,box1186)] [] 812
private theorem checked176 : leaf176.checkCount tally 6 376740 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 28 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1187 : List (Fin 29) := [3,5,9,13,18,21,24]
private noncomputable def pos177 := box1187 :: pos175
private noncomputable def neg177 := box1187 :: neg150
private noncomputable def mask177 := fullMask 1 box1187 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1187 ||| a) eq175
private noncomputable def box1188 : List (Fin 29) := [2,8,11,14,16,22,26]
private noncomputable def box1189 : List (Fin 29) := [2,7,10,15,17,22,26]
private noncomputable def box1190 : List (Fin 29) := [1,7,12,15,17,23,27]
private noncomputable def box1191 : List (Fin 29) := [2,6,11,16,17,22,26]
private noncomputable def box1192 : List (Fin 29) := [1,7,10,15,19,23,27]
private noncomputable def box1193 : List (Fin 29) := [1,7,11,14,19,23,27]
private noncomputable def box1194 : List (Fin 29) := [5,6,10,13,16,21,25]
private noncomputable def box1195 : List (Fin 29) := [3,6,10,14,16,22,26]
private noncomputable def box1196 : List (Fin 29) := [2,6,11,14,19,24,25]
private noncomputable def leaf178 : SignCertificate.Tree 29 := .leaf [(145,box1030),(29,box1188),(174,box1187),(29,box1189),(29,box1190),(58,box17),(116,box1191),(116,box1192),(29,box1193),(29,box1194),(29,box1195),(29,box16),(29,box1196)] [] 203
private theorem checked178 : leaf178.checkCount tally 6 376740 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 28 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1197 : List (Fin 29) := [1,8,11,13,17,24,25]
private noncomputable def pos179 := box1197 :: pos177
private noncomputable def neg179 := box1197 :: neg150
private noncomputable def mask179 := fullMask 1 box1197 ||| mask177
private theorem eq179 : fullUnion 1 pos179 = mask179 := congrArg (fun a => fullMask 1 box1197 ||| a) eq177
private noncomputable def box1198 : List (Fin 29) := [3,5,9,13,17,22,27]
private noncomputable def box1199 : List (Fin 29) := [3,7,10,13,19,22,24]
private noncomputable def box1200 : List (Fin 29) := [2,6,11,15,19,21,25]
private noncomputable def box1201 : List (Fin 29) := [2,6,10,13,19,22,26]
private noncomputable def box1202 : List (Fin 29) := [2,6,10,15,18,21,26]
private noncomputable def box1203 : List (Fin 29) := [5,7,10,16,17,19,22]
private noncomputable def box1204 : List (Fin 29) := [1,5,10,16,17,23,28]
private noncomputable def box1205 : List (Fin 29) := [5,7,9,10,16,21,26]
private noncomputable def box1206 : List (Fin 29) := [4,7,10,11,16,19,26]
private noncomputable def box1207 : List (Fin 29) := [3,7,8,11,16,23,27]
private noncomputable def box1208 : List (Fin 29) := [2,5,7,15,21,23,27]
private noncomputable def box1209 : List (Fin 29) := [3,4,7,15,20,23,27]
private noncomputable def box1210 : List (Fin 29) := [1,4,9,15,19,24,28]
private noncomputable def box1211 : List (Fin 29) := [3,5,9,14,19,22,26]
private noncomputable def box1212 : List (Fin 29) := [2,5,10,16,19,22,26]
private noncomputable def box1213 : List (Fin 29) := [1,3,10,16,21,24,28]
private noncomputable def box1214 : List (Fin 29) := [3,6,9,11,16,23,27]
private noncomputable def box1215 : List (Fin 29) := [3,6,9,14,16,22,26]
private noncomputable def box1216 : List (Fin 29) := [3,6,9,13,16,23,26]
private noncomputable def box1217 : List (Fin 29) := [3,7,10,15,19,20,24]
private noncomputable def box1218 : List (Fin 29) := [1,5,12,15,19,22,27]
private noncomputable def box1219 : List (Fin 29) := [1,6,9,17,18,23,27]
private noncomputable def box1220 : List (Fin 29) := [1,8,12,17,19,21,24]
private noncomputable def box1221 : List (Fin 29) := [1,7,10,16,20,22,26]
private noncomputable def leaf180 : SignCertificate.Tree 29 := .leaf [(261,box1198),(2639,box1199),(2349,box1030),(1073,box16),(7134,box17),(1827,box1200),(522,box1201),(1827,box1202),(667,box1203),(87,box1204),(1334,box1205),(232,box1206),(261,box1207),(6380,box1197),(4350,box1208),(580,box1209),(261,box1210),(1247,box1211),(2030,box1212),(725,box1213),(1856,box1214),(2175,box1215),(754,box1216),(58,box1217),(580,box1218),(1595,box1219),(493,box1220),(435,box1221)] [] 10556
private theorem checked180 : leaf180.checkCount tally 6 376740 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 28 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1222 : List (Fin 29) := [1,5,10,13,15,23,28]
private noncomputable def box1223 : List (Fin 29) := [1,5,9,16,22,24,25]
private noncomputable def box1224 : List (Fin 29) := [1,7,8,12,18,24,27]
private noncomputable def box1225 : List (Fin 29) := [2,4,12,14,17,20,26]
private noncomputable def box1226 : List (Fin 29) := [0,6,10,16,20,23,27]
private noncomputable def box1227 : List (Fin 29) := [0,6,11,14,19,21,28]
private noncomputable def box1228 : List (Fin 29) := [6,8,9,10,17,19,21]
private noncomputable def box1229 : List (Fin 29) := [6,8,9,11,12,19,23]
private noncomputable def box1230 : List (Fin 29) := [6,9,10,11,14,15,23]
private noncomputable def box1231 : List (Fin 29) := [6,9,10,11,13,17,21]
private noncomputable def box1232 : List (Fin 29) := [2,3,11,17,19,21,26]
private noncomputable def box1233 : List (Fin 29) := [2,3,13,17,18,22,24]
private noncomputable def box1234 : List (Fin 29) := [2,3,9,14,19,22,27]
private noncomputable def box1235 : List (Fin 29) := [2,3,14,18,20,21,23]
private noncomputable def box1236 : List (Fin 29) := [4,5,7,8,13,25,28]
private noncomputable def leaf181 : SignCertificate.Tree 29 := .leaf [(12151,box1222),(27144,box1223),(22910,box1224),(37352,box1225),(20880,box1226),(25201,box1227),(5597,box1228),(4147,box1229),(6815,box1230),(638,box1231),(9280,box1232),(6235,box1233),(1740,box1234),(2088,box1235),(8729,box1236)] [] 46081
private theorem checked181 : leaf181.checkCount tally 6 376740 mask179 pos179 neg150 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 28 6 pos179 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf181 thresholdOK eq179 checked181
private theorem ok179 : SignCertificate.Excludes 28 6 pos177 neg150 := SignCertificate.splitExcludes box1197 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 28 6 pos175 neg150 := SignCertificate.splitExcludes box1187 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 28 6 pos173 neg150 := SignCertificate.splitExcludes box1169 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 28 6 pos171 neg150 := SignCertificate.splitExcludes box1155 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 28 6 pos169 neg150 := SignCertificate.splitExcludes box1140 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 28 6 pos167 neg150 := SignCertificate.splitExcludes box1131 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 28 6 pos165 neg150 := SignCertificate.splitExcludes box1116 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 28 6 pos163 neg150 := SignCertificate.splitExcludes box1104 (by decide) ok167 ok166
private theorem ok163 : SignCertificate.Excludes 28 6 pos161 neg150 := SignCertificate.splitExcludes box1094 (by decide) ok165 ok164
private theorem ok161 : SignCertificate.Excludes 28 6 pos159 neg150 := SignCertificate.splitExcludes box1085 (by decide) ok163 ok162
private theorem ok159 : SignCertificate.Excludes 28 6 pos157 neg150 := SignCertificate.splitExcludes box1071 (by decide) ok161 ok160
private theorem ok157 : SignCertificate.Excludes 28 6 pos155 neg150 := SignCertificate.splitExcludes box1062 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 28 6 pos153 neg150 := SignCertificate.splitExcludes box1050 (by decide) ok157 ok156
private theorem ok153 : SignCertificate.Excludes 28 6 pos151 neg150 := SignCertificate.splitExcludes box1040 (by decide) ok155 ok154
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.splitExcludes box1031 (by decide) ok153 ok152
private noncomputable def box1237 : List (Fin 29) := [1,4,7,12,14,18,28]
private noncomputable def pos182 := box1237 :: pos150
private noncomputable def neg182 := box1237 :: seedNeg
private noncomputable def mask182 := fullMask 1 box1237 ||| mask150
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1237 ||| a) eq150
private noncomputable def box1238 : List (Fin 29) := [2,6,10,13,20,24,27]
private noncomputable def box1239 : List (Fin 29) := [2,8,11,16,21,22,25]
private noncomputable def box1240 : List (Fin 29) := [3,5,10,19,21,24,25]
private noncomputable def box1241 : List (Fin 29) := [3,6,10,15,20,23,25]
private noncomputable def box1242 : List (Fin 29) := [5,6,11,16,19,20,25]
private noncomputable def box1243 : List (Fin 29) := [3,6,11,13,20,22,26]
private noncomputable def box1244 : List (Fin 29) := [2,5,10,19,20,25,26]
private noncomputable def leaf183 : SignCertificate.Tree 29 := .leaf [(29,box1238),(261,box1237),(174,box16),(87,box18),(87,box1239),(58,box1240),(58,box1241),(29,box1242),(87,box1243),(29,box1244)] [(58,box1030)] 203
private theorem checked183 : leaf183.checkCount tally 6 376740 mask150 pos150 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 28 6 pos150 neg182 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf183 thresholdOK eq150 checked183
private noncomputable def box1245 : List (Fin 29) := [2,3,7,9,13,24,27]
private noncomputable def pos184 := box1245 :: pos182
private noncomputable def neg184 := box1245 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1245 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1245 ||| a) eq182
private noncomputable def box1246 : List (Fin 29) := [1,6,12,17,22,25,26]
private noncomputable def box1247 : List (Fin 29) := [5,6,10,16,17,20,26]
private noncomputable def box1248 : List (Fin 29) := [5,8,11,15,16,21,24]
private noncomputable def box1249 : List (Fin 29) := [5,8,10,14,16,21,25]
private noncomputable def box1250 : List (Fin 29) := [5,6,11,14,17,22,25]
private noncomputable def box1251 : List (Fin 29) := [1,11,15,17,21,22,25]
private noncomputable def box1252 : List (Fin 29) := [1,8,11,18,22,23,26]
private noncomputable def box1253 : List (Fin 29) := [1,10,14,16,19,22,26]
private noncomputable def box1254 : List (Fin 29) := [5,9,11,15,16,19,25]
private noncomputable def box1255 : List (Fin 29) := [1,6,10,16,19,24,28]
private noncomputable def box1256 : List (Fin 29) := [1,9,11,19,20,23,26]
private noncomputable def box1257 : List (Fin 29) := [4,6,10,16,19,21,25]
private noncomputable def leaf185 : SignCertificate.Tree 29 := .leaf [(580,box17),(58,box16),(696,box1245),(29,box1246),(58,box1247),(232,box18),(29,box1248),(145,box1249),(174,box1250),(58,box1251),(290,box1252),(58,box1253),(29,box1254),(58,box1255),(29,box1256),(174,box1257)] [(87,box606),(87,box10)] 609
private theorem checked185 : leaf185.checkCount tally 6 376740 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 28 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1258 : List (Fin 29) := [1,3,6,11,21,24,27]
private noncomputable def pos186 := box1258 :: pos184
private noncomputable def neg186 := box1258 :: seedNeg
private noncomputable def mask186 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,21,23,26] [2,7,9,10,15,17,24] [0,2,5,14,24,26,28] [1,4,8,13,19,22,23] [0,4,8,12,20,25,28] [1,4,7,12,14,18,28] [2,3,7,9,13,24,27] [1,3,6,11,21,24,27]
private theorem cached186 : fullMask 1 box1258 ||| mask184 = mask186 := by decide +kernel
private theorem eq186 : fullUnion 1 pos186 = mask186 := (congrArg (fun a => fullMask 1 box1258 ||| a) eq184).trans cached186
private noncomputable def box1259 : List (Fin 29) := [2,9,10,14,17,25,26]
private noncomputable def box1260 : List (Fin 29) := [2,7,10,15,19,23,26]
private noncomputable def box1261 : List (Fin 29) := [5,7,9,13,17,24,25]
private noncomputable def box1262 : List (Fin 29) := [4,8,9,15,17,22,25]
private noncomputable def box1263 : List (Fin 29) := [2,7,13,16,17,22,26]
private noncomputable def box1264 : List (Fin 29) := [2,8,10,16,19,24,25]
private noncomputable def box1265 : List (Fin 29) := [5,8,10,13,16,22,25]
private noncomputable def box1266 : List (Fin 29) := [3,8,9,14,17,23,26]
private noncomputable def box1267 : List (Fin 29) := [3,8,10,16,17,20,26]
private noncomputable def box1268 : List (Fin 29) := [5,8,9,13,19,21,25]
private noncomputable def box1269 : List (Fin 29) := [3,7,9,16,19,23,25]
private noncomputable def leaf187 : SignCertificate.Tree 29 := .leaf [(928,box17),(870,box1258),(29,box1259),(464,box1260),(58,box1261),(174,box16),(232,box1262),(174,box1263),(87,box1264),(406,box1265),(58,box1266),(29,box1267),(58,box18),(87,box1268),(58,box1269)] [(203,box10),(145,box1030)] 812
private theorem checked187 : leaf187.checkCount tally 6 376740 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 28 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1270 : List (Fin 29) := [1,6,8,10,15,22,27]
private noncomputable def pos188 := box1270 :: pos186
private noncomputable def neg188 := box1270 :: seedNeg
private noncomputable def mask188 := fullMask 1 box1270 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1270 ||| a) eq186
private noncomputable def box1271 : List (Fin 29) := [3,8,9,17,20,21,25]
private noncomputable def box1272 : List (Fin 29) := [3,7,9,14,20,23,25]
private noncomputable def box1273 : List (Fin 29) := [3,6,9,16,20,23,25]
private noncomputable def box1274 : List (Fin 29) := [2,5,13,16,19,23,26]
private noncomputable def box1275 : List (Fin 29) := [2,5,11,17,19,24,26]
private noncomputable def box1276 : List (Fin 29) := [4,7,11,13,17,21,25]
private noncomputable def box1277 : List (Fin 29) := [3,7,12,15,19,21,24]
private noncomputable def box1278 : List (Fin 29) := [3,8,11,13,17,22,25]
private noncomputable def box1279 : List (Fin 29) := [3,7,11,13,18,23,25]
private noncomputable def leaf189 : SignCertificate.Tree 29 := .leaf [(174,box17),(29,box1271),(29,box1272),(58,box1273),(232,box1270),(87,box1274),(87,box1275),(29,box1276),(29,box18),(29,box1277),(29,box1278),(29,box1279)] [] 203
private theorem checked189 : leaf189.checkCount tally 6 376740 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 28 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1280 : List (Fin 29) := [2,6,10,11,14,19,25]
private noncomputable def pos190 := box1280 :: pos188
private noncomputable def neg190 := box1280 :: seedNeg
private noncomputable def mask190 := fullMask 1 box1280 ||| mask188
private theorem eq190 : fullUnion 1 pos190 = mask190 := congrArg (fun a => fullMask 1 box1280 ||| a) eq188
private noncomputable def box1281 : List (Fin 29) := [4,5,8,11,22,24,28]
private noncomputable def box1282 : List (Fin 29) := [3,7,9,13,19,22,26]
private noncomputable def box1283 : List (Fin 29) := [3,5,7,16,22,24,27]
private noncomputable def box1284 : List (Fin 29) := [4,5,8,16,19,24,26]
private noncomputable def box1285 : List (Fin 29) := [3,7,8,13,18,24,27]
private noncomputable def box1286 : List (Fin 29) := [3,7,8,13,21,22,27]
private noncomputable def box1287 : List (Fin 29) := [3,8,9,16,21,23,24]
private noncomputable def box1288 : List (Fin 29) := [1,8,12,13,22,24,27]
private noncomputable def box1289 : List (Fin 29) := [4,6,8,13,21,23,26]
private noncomputable def box1290 : List (Fin 29) := [1,7,8,17,22,24,28]
private noncomputable def leaf191 : SignCertificate.Tree 29 := .leaf [(696,box17),(29,box1281),(290,box1282),(841,box1280),(406,box16),(319,box1283),(406,box18),(58,box1284),(29,box1285),(29,box1286),(116,box1287),(29,box1288),(29,box1289),(87,box1290)] [] 812
private theorem checked191 : leaf191.checkCount tally 6 376740 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 28 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf191 thresholdOK eq188 checked191
private noncomputable def box1291 : List (Fin 29) := [1,5,11,14,16,18,23]
private noncomputable def pos192 := box1291 :: pos190
private noncomputable def neg192 := box1291 :: seedNeg
private noncomputable def mask192 := fullMask 1 box1291 ||| mask190
private theorem eq192 : fullUnion 1 pos192 = mask192 := congrArg (fun a => fullMask 1 box1291 ||| a) eq190
private noncomputable def box1292 : List (Fin 29) := [2,6,8,18,22,24,26]
private noncomputable def box1293 : List (Fin 29) := [3,7,10,12,17,25,26]
private noncomputable def box1294 : List (Fin 29) := [2,3,9,17,22,25,28]
private noncomputable def box1295 : List (Fin 29) := [2,7,10,13,20,22,27]
private noncomputable def box1296 : List (Fin 29) := [3,6,10,13,21,24,25]
private noncomputable def box1297 : List (Fin 29) := [3,6,8,10,21,26,28]
private noncomputable def box1298 : List (Fin 29) := [3,6,8,12,20,22,28]
private noncomputable def box1299 : List (Fin 29) := [2,6,8,13,19,25,28]
private noncomputable def box1300 : List (Fin 29) := [3,6,8,16,21,22,26]
private noncomputable def box1301 : List (Fin 29) := [3,7,10,13,18,21,26]
private noncomputable def box1302 : List (Fin 29) := [2,7,8,17,20,25,26]
private noncomputable def box1303 : List (Fin 29) := [4,6,8,12,22,24,26]
private noncomputable def box1304 : List (Fin 29) := [4,6,9,12,21,22,26]
private noncomputable def box1305 : List (Fin 29) := [2,4,7,21,22,24,28]
private noncomputable def box1306 : List (Fin 29) := [2,6,9,13,20,25,27]
private noncomputable def leaf193 : SignCertificate.Tree 29 := .leaf [(145,box1292),(725,box17),(1479,box1291),(754,box16),(290,box1293),(145,box1294),(290,box1295),(261,box1296),(116,box1297),(58,box1298),(29,box1299),(87,box1300),(464,box1301),(29,box1302),(203,box1303),(145,box1304),(348,box1305),(377,box1306)] [(58,box19)] 1421
private theorem checked193 : leaf193.checkCount tally 6 376740 mask190 pos190 neg192 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 28 6 pos190 neg192 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf193 thresholdOK eq190 checked193
private noncomputable def box1307 : List (Fin 29) := [1,3,9,16,19,21,25]
private noncomputable def pos194 := box1307 :: pos192
private noncomputable def neg194 := box1307 :: seedNeg
private noncomputable def mask194 := fullMask 1 box1307 ||| mask192
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1307 ||| a) eq192
private noncomputable def box1308 : List (Fin 29) := [2,6,8,13,19,24,28]
private noncomputable def box1309 : List (Fin 29) := [5,7,10,11,15,23,27]
private noncomputable def box1310 : List (Fin 29) := [2,7,10,15,18,23,26]
private noncomputable def box1311 : List (Fin 29) := [2,8,10,15,17,23,26]
private noncomputable def box1312 : List (Fin 29) := [6,7,10,13,14,24,26]
private noncomputable def box1313 : List (Fin 29) := [5,6,8,13,18,23,26]
private noncomputable def box1314 : List (Fin 29) := [4,6,8,13,18,24,26]
private noncomputable def box1315 : List (Fin 29) := [5,7,10,13,17,22,24]
private noncomputable def box1316 : List (Fin 29) := [2,6,10,12,22,24,27]
private noncomputable def box1317 : List (Fin 29) := [2,6,11,13,18,24,27]
private noncomputable def box1318 : List (Fin 29) := [2,6,11,13,21,22,27]
private noncomputable def box1319 : List (Fin 29) := [2,5,11,13,21,24,27]
private noncomputable def box1320 : List (Fin 29) := [4,6,8,13,16,24,27]
private noncomputable def box1321 : List (Fin 29) := [5,7,8,11,17,24,27]
private noncomputable def box1322 : List (Fin 29) := [5,6,8,15,17,22,26]
private noncomputable def box1323 : List (Fin 29) := [2,5,7,15,22,24,28]
private noncomputable def box1324 : List (Fin 29) := [2,6,7,13,22,25,28]
private noncomputable def box1325 : List (Fin 29) := [2,6,11,14,20,23,26]
private noncomputable def box1326 : List (Fin 29) := [4,7,11,12,15,24,26]
private noncomputable def box1327 : List (Fin 29) := [2,5,7,13,22,26,28]
private noncomputable def leaf195 : SignCertificate.Tree 29 := .leaf [(1189,box1308),(10933,box17),(2494,box1309),(551,box1310),(2581,box1311),(14065,box1307),(841,box1312),(1972,box1313),(319,box1314),(3480,box1315),(986,box1316),(638,box1317),(2871,box1318),(667,box1319),(667,box1320),(348,box483),(2262,box1321),(3828,box16),(1595,box1322),(870,box1323),(348,box1324),(2639,box1325),(2494,box1326),(1073,box1327)] [] 14413
private theorem checked195 : leaf195.checkCount tally 6 376740 mask192 pos192 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 28 6 pos192 neg194 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf195 thresholdOK eq192 checked195
private noncomputable def box1328 : List (Fin 29) := [2,5,8,13,16,22,24]
private noncomputable def pos196 := box1328 :: pos194
private noncomputable def neg196 := box1328 :: seedNeg
private noncomputable def mask196 := fullMask 1 box1328 ||| mask194
private theorem eq196 : fullUnion 1 pos196 = mask196 := congrArg (fun a => fullMask 1 box1328 ||| a) eq194
private noncomputable def box1329 : List (Fin 29) := [1,6,11,15,17,25,28]
private noncomputable def box1330 : List (Fin 29) := [1,6,11,15,21,22,28]
private noncomputable def box1331 : List (Fin 29) := [3,9,10,11,20,21,27]
private noncomputable def box1332 : List (Fin 29) := [4,6,11,15,17,19,26]
private noncomputable def box1333 : List (Fin 29) := [1,7,11,16,21,24,26]
private noncomputable def box1334 : List (Fin 29) := [1,7,10,19,21,24,26]
private noncomputable def box1335 : List (Fin 29) := [1,6,11,17,19,24,27]
private noncomputable def box1336 : List (Fin 29) := [1,3,11,18,21,26,28]
private noncomputable def box1337 : List (Fin 29) := [3,7,10,15,17,20,26]
private noncomputable def box1338 : List (Fin 29) := [3,7,10,11,18,23,27]
private noncomputable def box1339 : List (Fin 29) := [3,7,10,12,17,21,27]
private noncomputable def box1340 : List (Fin 29) := [3,7,9,11,19,23,27]
private noncomputable def box1341 : List (Fin 29) := [3,7,9,12,19,21,27]
private noncomputable def box1342 : List (Fin 29) := [3,6,11,12,18,23,26]
private noncomputable def box1343 : List (Fin 29) := [1,6,10,15,21,25,27]
private noncomputable def leaf197 : SignCertificate.Tree 29 := .leaf [(58,box1329),(203,box1330),(2204,box1328),(1450,box17),(435,box16),(87,box1331),(377,box1332),(58,box1333),(754,box1334),(116,box1335),(116,box1336),(290,box1337),(116,box1338),(116,box1339),(464,box1340),(29,box1341),(232,box1342),(464,box1343)] [] 1827
private theorem checked197 : leaf197.checkCount tally 6 376740 mask194 pos194 neg196 := by decide +kernel
private theorem ok197 : SignCertificate.Excludes 28 6 pos194 neg196 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf197 thresholdOK eq194 checked197
private noncomputable def box1344 : List (Fin 29) := [1,3,5,8,18,26,28]
private noncomputable def pos198 := box1344 :: pos196
private noncomputable def neg198 := box1344 :: seedNeg
private noncomputable def mask198 := fullMask 1 box1344 ||| mask196
private theorem eq198 : fullUnion 1 pos198 = mask198 := congrArg (fun a => fullMask 1 box1344 ||| a) eq196
private noncomputable def box1345 : List (Fin 29) := [1,6,10,16,21,24,27]
private noncomputable def box1346 : List (Fin 29) := [2,6,12,14,17,22,27]
private noncomputable def box1347 : List (Fin 29) := [4,6,11,13,20,22,24]
private noncomputable def box1348 : List (Fin 29) := [5,6,10,12,19,22,25]
private noncomputable def box1349 : List (Fin 29) := [2,9,12,14,19,21,25]
private noncomputable def box1350 : List (Fin 29) := [2,7,12,15,19,22,25]
private noncomputable def box1351 : List (Fin 29) := [2,7,10,16,20,23,25]
private noncomputable def box1352 : List (Fin 29) := [5,7,11,12,16,21,25]
private noncomputable def box1353 : List (Fin 29) := [4,7,11,13,16,21,25]
private noncomputable def box1354 : List (Fin 29) := [3,6,12,14,21,22,24]
private noncomputable def box1355 : List (Fin 29) := [2,6,11,15,21,24,25]
private noncomputable def box1356 : List (Fin 29) := [2,6,12,14,22,24,25]
private noncomputable def leaf199 : SignCertificate.Tree 29 := .leaf [(29,box1345),(580,box1344),(319,box17),(29,box1346),(29,box18),(551,box16),(348,box1347),(29,box1348),(203,box1349),(145,box1350),(174,box1351),(58,box1352),(232,box1353),(29,box1354),(29,box1355),(29,box1356)] [(290,box1030)] 609
private theorem checked199 : leaf199.checkCount tally 6 376740 mask196 pos196 neg198 := by decide +kernel
private theorem ok199 : SignCertificate.Excludes 28 6 pos196 neg198 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf199 thresholdOK eq196 checked199
private noncomputable def box1357 : List (Fin 29) := [1,2,8,15,22,24,27]
private noncomputable def pos200 := box1357 :: pos198
private noncomputable def neg200 := box1357 :: seedNeg
private noncomputable def mask200 := fullMask 1 box1357 ||| mask198
private theorem eq200 : fullUnion 1 pos200 = mask200 := congrArg (fun a => fullMask 1 box1357 ||| a) eq198
private noncomputable def box1358 : List (Fin 29) := [6,9,11,13,17,19,23]
private noncomputable def box1359 : List (Fin 29) := [3,7,11,13,18,21,25]
private noncomputable def box1360 : List (Fin 29) := [4,6,9,11,19,23,26]
private noncomputable def box1361 : List (Fin 29) := [5,6,10,12,17,21,26]
private noncomputable def box1362 : List (Fin 29) := [3,6,9,13,16,21,28]
private noncomputable def box1363 : List (Fin 29) := [5,7,9,13,18,20,25]
private noncomputable def box1364 : List (Fin 29) := [5,7,10,13,18,19,25]
private noncomputable def box1365 : List (Fin 29) := [6,7,10,13,17,19,25]
private noncomputable def box1366 : List (Fin 29) := [5,9,10,14,16,21,23]
private noncomputable def box1367 : List (Fin 29) := [5,7,10,11,17,21,26]
private noncomputable def box1368 : List (Fin 29) := [5,6,11,16,17,19,25]
private noncomputable def box1369 : List (Fin 29) := [5,8,9,13,16,21,25]
private noncomputable def box1370 : List (Fin 29) := [3,6,10,16,17,23,25]
private noncomputable def box1371 : List (Fin 29) := [3,7,9,13,19,21,26]
private noncomputable def leaf201 : SignCertificate.Tree 29 := .leaf [(87,box1358),(783,box17),(87,box1359),(812,box1357),(203,box1360),(29,box1361),(29,box1362),(29,box1363),(116,box1364),(29,box1365),(29,box1366),(58,box497),(145,box230),(203,box1367),(29,box1368),(116,box1369),(29,box18),(406,box1370),(145,box1371)] [] 812
private theorem checked201 : leaf201.checkCount tally 6 376740 mask198 pos198 neg200 := by decide +kernel
private theorem ok201 : SignCertificate.Excludes 28 6 pos198 neg200 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf201 thresholdOK eq198 checked201
private noncomputable def box1372 : List (Fin 29) := [1,4,7,12,18,21,28]
private noncomputable def pos202 := box1372 :: pos200
private noncomputable def neg202 := box1372 :: seedNeg
private noncomputable def mask202 : Nat := unionDigits% 29 1 1 mask186 [1,6,8,10,15,22,27] [2,6,10,11,14,19,25] [1,5,11,14,16,18,23] [1,3,9,16,19,21,25] [2,5,8,13,16,22,24] [1,3,5,8,18,26,28] [1,2,8,15,22,24,27] [1,4,7,12,18,21,28]
private theorem cached202 : fullMask 1 box1372 ||| mask200 = mask202 := by decide +kernel
private theorem eq202 : fullUnion 1 pos202 = mask202 := (congrArg (fun a => fullMask 1 box1372 ||| a) eq200).trans cached202
private noncomputable def box1373 : List (Fin 29) := [2,6,12,14,19,24,25]
private noncomputable def box1374 : List (Fin 29) := [5,6,10,13,15,24,25]
private noncomputable def box1375 : List (Fin 29) := [2,5,10,14,22,24,26]
private noncomputable def box1376 : List (Fin 29) := [3,5,10,16,20,22,25]
private noncomputable def box1377 : List (Fin 29) := [2,5,11,16,19,23,26]
private noncomputable def box1378 : List (Fin 29) := [3,8,11,14,16,20,25]
private noncomputable def box1379 : List (Fin 29) := [3,6,11,13,18,20,26]
private noncomputable def box1380 : List (Fin 29) := [3,6,10,16,19,22,24]
private noncomputable def box1381 : List (Fin 29) := [3,6,11,13,16,20,27]
private noncomputable def box1382 : List (Fin 29) := [5,6,11,13,18,20,24]
private noncomputable def leaf203 : SignCertificate.Tree 29 := .leaf [(58,box18),(348,box16),(406,box1372),(116,box1373),(29,box1374),(145,box1375),(87,box1376),(58,box1377),(29,box978),(145,box1378),(87,box1379),(29,box1380),(58,box1381),(29,box1382),(58,box528)] [] 406
private theorem checked203 : leaf203.checkCount tally 6 376740 mask200 pos200 neg202 := by decide +kernel
private theorem ok203 : SignCertificate.Excludes 28 6 pos200 neg202 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf203 thresholdOK eq200 checked203
private noncomputable def box1383 : List (Fin 29) := [1,3,12,15,17,23,25]
private noncomputable def pos204 := box1383 :: pos202
private noncomputable def neg204 := box1383 :: seedNeg
private noncomputable def mask204 := fullMask 1 box1383 ||| mask202
private theorem eq204 : fullUnion 1 pos204 = mask204 := congrArg (fun a => fullMask 1 box1383 ||| a) eq202
private noncomputable def box1384 : List (Fin 29) := [4,7,9,10,16,21,28]
private noncomputable def box1385 : List (Fin 29) := [4,7,9,10,19,21,27]
private noncomputable def box1386 : List (Fin 29) := [1,6,7,18,21,25,28]
private noncomputable def box1387 : List (Fin 29) := [2,7,10,14,18,22,26]
private noncomputable def box1388 : List (Fin 29) := [2,6,8,13,21,24,27]
private noncomputable def box1389 : List (Fin 29) := [5,7,8,11,19,21,26]
private noncomputable def box1390 : List (Fin 29) := [5,6,8,11,20,22,26]
private noncomputable def box1391 : List (Fin 29) := [2,5,6,19,21,24,28]
private noncomputable def box1392 : List (Fin 29) := [2,6,9,11,21,23,28]
private noncomputable def box1393 : List (Fin 29) := [2,6,10,13,19,24,26]
private noncomputable def box1394 : List (Fin 29) := [4,7,9,11,16,22,26]
private noncomputable def box1395 : List (Fin 29) := [5,6,9,10,16,24,27]
private noncomputable def box1396 : List (Fin 29) := [5,6,10,11,16,20,27]
private noncomputable def box1397 : List (Fin 29) := [3,6,10,16,18,22,24]
private noncomputable def box1398 : List (Fin 29) := [2,5,9,16,20,22,27]
private noncomputable def box1399 : List (Fin 29) := [2,8,11,16,19,21,24]
private noncomputable def box1400 : List (Fin 29) := [2,9,10,15,21,22,24]
private noncomputable def box1401 : List (Fin 29) := [6,7,10,11,18,22,24]
private noncomputable def box1402 : List (Fin 29) := [2,7,10,11,19,22,28]
private noncomputable def leaf205 : SignCertificate.Tree 29 := .leaf [(145,box1384),(174,box1385),(29,box1386),(609,box16),(1624,box17),(2204,box1383),(609,box1387),(406,box1388),(609,box1389),(493,box1390),(87,box1391),(145,box1392),(232,box1393),(290,box1394),(435,box1395),(203,box1396),(29,box1397),(406,box1398),(116,box1399),(29,box1400),(174,box1401),(203,box1402)] [] 2233
private theorem checked205 : leaf205.checkCount tally 6 376740 mask202 pos202 neg204 := by decide +kernel
private theorem ok205 : SignCertificate.Excludes 28 6 pos202 neg204 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf205 thresholdOK eq202 checked205
private noncomputable def box1403 : List (Fin 29) := [3,5,8,10,17,22,26]
private noncomputable def pos206 := box1403 :: pos204
private noncomputable def neg206 := box1403 :: seedNeg
private noncomputable def mask206 := fullMask 1 box1403 ||| mask204
private theorem eq206 : fullUnion 1 pos206 = mask206 := congrArg (fun a => fullMask 1 box1403 ||| a) eq204
private noncomputable def box1404 : List (Fin 29) := [5,7,10,11,18,21,24]
private noncomputable def box1405 : List (Fin 29) := [2,7,10,14,16,24,26]
private noncomputable def box1406 : List (Fin 29) := [2,6,10,13,16,25,27]
private noncomputable def box1407 : List (Fin 29) := [2,7,11,13,15,24,27]
private noncomputable def box1408 : List (Fin 29) := [2,7,11,13,19,24,25]
private noncomputable def box1409 : List (Fin 29) := [3,7,9,14,16,23,25]
private noncomputable def box1410 : List (Fin 29) := [5,6,9,14,16,20,25]
private noncomputable def box1411 : List (Fin 29) := [2,6,11,15,20,22,25]
private noncomputable def box1412 : List (Fin 29) := [1,7,9,15,20,24,27]
private noncomputable def box1413 : List (Fin 29) := [1,7,9,16,19,24,27]
private noncomputable def box1414 : List (Fin 29) := [1,7,12,16,21,23,25]
private noncomputable def box1415 : List (Fin 29) := [1,5,11,16,20,24,27]
private noncomputable def box1416 : List (Fin 29) := [1,6,11,16,19,23,27]
private noncomputable def box1417 : List (Fin 29) := [3,6,11,13,16,24,25]
private noncomputable def box1418 : List (Fin 29) := [4,6,9,11,16,23,26]
private noncomputable def box1419 : List (Fin 29) := [1,9,13,15,21,23,24]
private noncomputable def box1420 : List (Fin 29) := [2,6,9,13,15,25,28]
private noncomputable def box1421 : List (Fin 29) := [2,6,9,13,18,23,27]
private noncomputable def box1422 : List (Fin 29) := [2,6,9,15,19,21,27]
private noncomputable def leaf207 : SignCertificate.Tree 29 := .leaf [(1073,box16),(10875,box17),(319,box1404),(10498,box1403),(551,box1405),(203,box1406),(1102,box1407),(3422,box1408),(203,box1409),(638,box1410),(2175,box1411),(551,box1412),(2233,box1413),(3190,box1414),(116,box1415),(2871,box1416),(1044,box1417),(522,box1418),(2233,box1419),(696,box1420),(377,box1421),(3045,box1422)] [] 11571
private theorem checked207 : leaf207.checkCount tally 6 376740 mask204 pos204 neg206 := by decide +kernel
private theorem ok207 : SignCertificate.Excludes 28 6 pos204 neg206 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf207 thresholdOK eq204 checked207
private noncomputable def box1423 : List (Fin 29) := [1,7,10,16,19,22,26]
private noncomputable def box1424 : List (Fin 29) := [1,7,9,13,19,24,27]
private noncomputable def box1425 : List (Fin 29) := [5,6,9,11,16,23,25]
private noncomputable def box1426 : List (Fin 29) := [2,5,8,15,21,22,27]
private noncomputable def box1427 : List (Fin 29) := [1,8,11,13,19,22,26]
private noncomputable def box1428 : List (Fin 29) := [2,6,8,13,21,24,26]
private noncomputable def box1429 : List (Fin 29) := [2,6,9,14,19,22,26]
private noncomputable def box1430 : List (Fin 29) := [3,6,9,13,17,23,25]
private noncomputable def box1431 : List (Fin 29) := [2,5,9,12,19,24,27]
private noncomputable def box1432 : List (Fin 29) := [3,7,11,14,16,21,23]
private noncomputable def box1433 : List (Fin 29) := [3,7,8,11,16,24,27]
private noncomputable def box1434 : List (Fin 29) := [1,5,11,16,20,24,26]
private noncomputable def box1435 : List (Fin 29) := [3,6,10,15,17,21,24]
private noncomputable def box1436 : List (Fin 29) := [2,7,11,14,17,21,25]
private noncomputable def box1437 : List (Fin 29) := [4,7,10,11,16,21,25]
private noncomputable def box1438 : List (Fin 29) := [1,7,9,15,21,23,26]
private noncomputable def box1439 : List (Fin 29) := [2,5,11,15,19,23,25]
private noncomputable def box1440 : List (Fin 29) := [2,5,8,11,19,25,28]
private noncomputable def box1441 : List (Fin 29) := [3,8,10,13,15,22,24]
private noncomputable def box1442 : List (Fin 29) := [1,7,11,15,18,22,26]
private noncomputable def box1443 : List (Fin 29) := [2,5,10,13,17,24,27]
private noncomputable def box1444 : List (Fin 29) := [1,7,10,14,20,23,26]
private noncomputable def box1445 : List (Fin 29) := [2,6,10,13,17,21,27]
private noncomputable def leaf208 : SignCertificate.Tree 29 := .leaf [(1769,box17),(870,box1423),(145,box1424),(29,box1425),(261,box16),(638,box1426),(145,box1427),(203,box1428),(87,box1429),(1131,box1430),(261,box1431),(58,box1432),(348,box1433),(464,box1434),(319,box1435),(87,box1436),(261,box1437),(116,box1438),(261,box1439),(261,box1440),(174,box1441),(116,box1442),(116,box1443),(29,box1444),(116,box1445),(145,box770)] [] 2030
private theorem checked208 : leaf208.checkCount tally 6 376740 mask206 pos206 seedNeg := by decide +kernel
private theorem ok208 : SignCertificate.Excludes 28 6 pos206 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf208 thresholdOK eq206 checked208
private theorem ok206 : SignCertificate.Excludes 28 6 pos204 seedNeg := SignCertificate.splitExcludes box1403 (by decide) ok208 ok207
private theorem ok204 : SignCertificate.Excludes 28 6 pos202 seedNeg := SignCertificate.splitExcludes box1383 (by decide) ok206 ok205
private theorem ok202 : SignCertificate.Excludes 28 6 pos200 seedNeg := SignCertificate.splitExcludes box1372 (by decide) ok204 ok203
private theorem ok200 : SignCertificate.Excludes 28 6 pos198 seedNeg := SignCertificate.splitExcludes box1357 (by decide) ok202 ok201
private theorem ok198 : SignCertificate.Excludes 28 6 pos196 seedNeg := SignCertificate.splitExcludes box1344 (by decide) ok200 ok199
private theorem ok196 : SignCertificate.Excludes 28 6 pos194 seedNeg := SignCertificate.splitExcludes box1328 (by decide) ok198 ok197
private theorem ok194 : SignCertificate.Excludes 28 6 pos192 seedNeg := SignCertificate.splitExcludes box1307 (by decide) ok196 ok195
private theorem ok192 : SignCertificate.Excludes 28 6 pos190 seedNeg := SignCertificate.splitExcludes box1291 (by decide) ok194 ok193
private theorem ok190 : SignCertificate.Excludes 28 6 pos188 seedNeg := SignCertificate.splitExcludes box1280 (by decide) ok192 ok191
private theorem ok188 : SignCertificate.Excludes 28 6 pos186 seedNeg := SignCertificate.splitExcludes box1270 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 28 6 pos184 seedNeg := SignCertificate.splitExcludes box1258 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 28 6 pos182 seedNeg := SignCertificate.splitExcludes box1245 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box1237 (by decide) ok184 ok183
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box1030 (by decide) ok182 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos86 seedNeg := SignCertificate.splitExcludes box1022 (by decide) ok150 ok149
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 seedNeg := SignCertificate.splitExcludes box606 (by decide) ok148 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box601 (by decide) ok86 ok85
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box19 (by decide) ok84 ok1

theorem region28 : SignCertificate.Excludes 28 6 [[0,5,9,11,16,24,28],[2,5,6,11,19,21,25],[2,5,7,12,16,21,24],[1,5,8,10,16,23,26],[3,4,6,10,14,21,25],[0,5,8,13,15,21,28],[1,4,7,11,14,19,27],[1,4,10,12,15,19,22],[3,6,8,10,13,16,22],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,8,9,15,17,23,27],[0,4,12,14,18,20,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
