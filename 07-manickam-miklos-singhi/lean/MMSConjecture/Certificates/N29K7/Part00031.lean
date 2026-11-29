import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00030

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,3,7,11,19,26,28]
private noncomputable def box1 : List (Fin 29) := [2,5,6,9,13,21,26]
private noncomputable def box2 : List (Fin 29) := [1,5,8,15,16,19,23]
private noncomputable def box3 : List (Fin 29) := [1,3,6,9,19,22,27]
private noncomputable def box4 : List (Fin 29) := [2,6,8,11,15,19,24]
private noncomputable def box5 : List (Fin 29) := [1,5,8,11,17,22,25]
private noncomputable def box6 : List (Fin 29) := [0,8,9,15,17,23,27]
private noncomputable def box7 : List (Fin 29) := [0,5,8,13,15,21,28]
private noncomputable def box8 : List (Fin 29) := [1,4,7,11,14,19,27]
private noncomputable def box9 : List (Fin 29) := [1,4,10,12,15,19,22]
private noncomputable def box10 : List (Fin 29) := [3,6,8,10,13,16,22]
private noncomputable def box11 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box12 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box13 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box14 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box15 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box16 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box17 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17]
private noncomputable def box18 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box19 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box18,box19]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [3,6,8,10,13,16,22] [1,4,10,12,15,19,22] [1,4,7,11,14,19,27] [0,5,8,13,15,21,28] [0,8,9,15,17,23,27] [1,5,8,11,17,22,25] [2,6,8,11,15,19,24] [1,3,6,9,19,22,27] [1,5,8,15,16,19,23] [2,5,6,9,13,21,26] [0,3,7,11,19,26,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box20 : List (Fin 29) := [0,2,13,15,19,22,28]
private noncomputable def pos0 := box20 :: seedPos
private noncomputable def neg0 := box20 :: seedNeg
private noncomputable def mask0 := fullMask 1 box20 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 29) := [0,5,10,15,21,25,26]
private noncomputable def pos1 := box21 :: seedPos
private noncomputable def neg1 := box21 :: neg0
private noncomputable def mask1 := fullMask 1 box21 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box21 ||| a) seedEq
private noncomputable def box22 : List (Fin 29) := [2,7,8,13,16,19,22]
private noncomputable def pos2 := box22 :: seedPos
private noncomputable def neg2 := box22 :: neg1
private noncomputable def mask2 := fullMask 1 box22 ||| seedMask
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box22 ||| a) seedEq
private noncomputable def box23 : List (Fin 29) := [4,6,9,11,17,25,28]
private noncomputable def box24 : List (Fin 29) := [1,6,11,17,23,24,27]
private noncomputable def box25 : List (Fin 29) := [3,6,10,11,19,24,28]
private noncomputable def box26 : List (Fin 29) := [3,6,11,12,18,24,27]
private noncomputable def box27 : List (Fin 29) := [3,4,9,16,21,25,27]
private noncomputable def box28 : List (Fin 29) := [3,5,9,15,19,24,27]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(29,box23),(261,box22),(174,box21),(145,box18),(87,box24),(29,box25),(58,box26),(29,box27),(29,box28)] [] 203
private theorem checked3 : leaf3.checkCount tally 6 376740 seedMask seedPos neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 seedPos neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK seedEq checked3
private noncomputable def box29 : List (Fin 29) := [4,6,8,9,11,14,27]
private noncomputable def pos4 := box29 :: pos2
private noncomputable def neg4 := box29 :: neg1
private noncomputable def mask4 := fullMask 1 box29 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box29 ||| a) eq2
private noncomputable def box30 : List (Fin 29) := [2,7,13,16,19,24,25]
private noncomputable def box31 : List (Fin 29) := [3,7,10,15,19,23,25]
private noncomputable def box32 : List (Fin 29) := [3,7,12,18,19,22,24]
private noncomputable def box33 : List (Fin 29) := [3,10,11,16,18,23,24]
private noncomputable def box34 : List (Fin 29) := [3,11,12,15,18,20,25]
private noncomputable def box35 : List (Fin 29) := [3,7,14,17,18,23,24]
private noncomputable def box36 : List (Fin 29) := [3,10,14,17,19,20,24]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(58,box30),(348,box20),(406,box29),(116,box19),(29,box31),(290,box21),(232,box32),(58,box33),(29,box34),(58,box18),(29,box35),(29,box36)] [] 406
private theorem checked5 : leaf5.checkCount tally 6 376740 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box37 : List (Fin 29) := [4,6,8,11,14,17,24]
private noncomputable def pos6 := box37 :: pos4
private noncomputable def neg6 := box37 :: neg1
private noncomputable def mask6 := fullMask 1 box37 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box37 ||| a) eq4
private noncomputable def box38 : List (Fin 29) := [3,5,9,12,21,26,27]
private noncomputable def box39 : List (Fin 29) := [3,7,10,12,18,23,27]
private noncomputable def box40 : List (Fin 29) := [1,9,12,18,20,23,26]
private noncomputable def box41 : List (Fin 29) := [1,8,12,18,20,22,27]
private noncomputable def box42 : List (Fin 29) := [3,7,8,14,20,23,27]
private noncomputable def box43 : List (Fin 29) := [3,7,12,16,18,21,25]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(203,box20),(232,box37),(29,box38),(58,box39),(145,box21),(29,box40),(29,box41),(87,box42),(29,box43)] [] 203
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box44 : List (Fin 29) := [1,5,8,9,15,24,27]
private noncomputable def pos8 := box44 :: pos6
private noncomputable def neg8 := box44 :: neg1
private noncomputable def mask8 := fullMask 1 box44 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box44 ||| a) eq6
private noncomputable def box45 : List (Fin 29) := [4,9,11,13,18,21,25]
private noncomputable def box46 : List (Fin 29) := [4,10,11,17,20,21,23]
private noncomputable def box47 : List (Fin 29) := [4,6,10,16,17,22,26]
private noncomputable def box48 : List (Fin 29) := [3,6,12,16,20,21,25]
private noncomputable def box49 : List (Fin 29) := [3,6,10,16,20,23,25]
private noncomputable def box50 : List (Fin 29) := [5,10,12,16,17,21,23]
private noncomputable def box51 : List (Fin 29) := [3,7,11,14,19,22,25]
private noncomputable def box52 : List (Fin 29) := [3,7,11,16,17,21,26]
private noncomputable def box53 : List (Fin 29) := [3,6,10,13,20,23,26]
private noncomputable def box54 : List (Fin 29) := [4,6,10,13,18,23,26]
private noncomputable def box55 : List (Fin 29) := [4,6,11,13,18,22,26]
private noncomputable def box56 : List (Fin 29) := [2,7,12,16,19,23,25]
private noncomputable def box57 : List (Fin 29) := [3,7,10,14,18,22,26]
private noncomputable def box58 : List (Fin 29) := [2,10,11,16,18,23,25]
private noncomputable def box59 : List (Fin 29) := [2,7,10,18,20,22,26]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(261,box20),(725,box44),(29,box45),(116,box46),(29,box47),(29,box48),(29,box49),(87,box50),(348,box18),(203,box51),(174,box52),(116,box53),(58,box54),(29,box55),(116,box19),(145,box56),(58,box57),(58,box58),(29,box59)] [(116,box6)] 609
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box60 : List (Fin 29) := [1,3,9,14,17,21,25]
private noncomputable def pos10 := box60 :: pos8
private noncomputable def neg10 := box60 :: neg1
private noncomputable def mask10 := fullMask 1 box60 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box60 ||| a) eq8
private noncomputable def box61 : List (Fin 29) := [4,8,11,13,17,20,26]
private noncomputable def box62 : List (Fin 29) := [6,7,8,11,21,24,27]
private noncomputable def box63 : List (Fin 29) := [5,6,10,12,16,24,27]
private noncomputable def box64 : List (Fin 29) := [5,7,10,13,19,20,26]
private noncomputable def box65 : List (Fin 29) := [5,6,11,15,19,23,24]
private noncomputable def box66 : List (Fin 29) := [5,8,11,12,16,22,26]
private noncomputable def box67 : List (Fin 29) := [5,7,8,12,19,23,27]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(116,box20),(29,box61),(290,box60),(116,box62),(58,box63),(87,box18),(58,box64),(29,box65),(29,box66),(29,box67)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box68 : List (Fin 29) := [3,5,7,9,15,21,26]
private noncomputable def pos12 := box68 :: pos10
private noncomputable def neg12 := box68 :: neg1
private noncomputable def mask12 := fullMask 1 box68 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box68 ||| a) eq10
private noncomputable def box69 : List (Fin 29) := [1,6,12,17,21,23,27]
private noncomputable def box70 : List (Fin 29) := [1,6,11,18,19,25,27]
private noncomputable def box71 : List (Fin 29) := [1,8,11,16,20,23,27]
private noncomputable def box72 : List (Fin 29) := [1,8,11,17,18,25,27]
private noncomputable def box73 : List (Fin 29) := [1,11,12,19,20,24,25]
private noncomputable def box74 : List (Fin 29) := [2,10,12,16,20,22,24]
private noncomputable def box75 : List (Fin 29) := [7,10,11,12,18,22,24]
private noncomputable def box76 : List (Fin 29) := [2,10,11,13,22,24,25]
private noncomputable def box77 : List (Fin 29) := [2,8,12,14,19,24,25]
private noncomputable def box78 : List (Fin 29) := [2,9,11,14,19,24,25]
private noncomputable def box79 : List (Fin 29) := [1,11,13,16,22,23,25]
private noncomputable def box80 : List (Fin 29) := [1,7,11,17,19,24,27]
private noncomputable def box81 : List (Fin 29) := [1,8,13,17,22,24,25]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(116,box69),(1566,box20),(4785,box68),(2204,box18),(406,box70),(261,box71),(203,box72),(319,box73),(58,box74),(29,box75),(580,box76),(116,box77),(522,box78),(319,box79),(841,box80),(377,box81)] [(928,box0)] 2842
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box82 : List (Fin 29) := [3,6,8,11,16,21,23]
private noncomputable def pos14 := box82 :: pos12
private noncomputable def neg14 := box82 :: neg1
private noncomputable def mask14 := fullMask 1 box82 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box82 ||| a) eq12
private noncomputable def box83 : List (Fin 29) := [2,6,12,16,17,22,27]
private noncomputable def box84 : List (Fin 29) := [2,6,14,17,18,24,25]
private noncomputable def box85 : List (Fin 29) := [5,7,9,10,17,25,28]
private noncomputable def box86 : List (Fin 29) := [1,6,11,17,19,25,27]
private noncomputable def box87 : List (Fin 29) := [1,6,12,17,20,25,26]
private noncomputable def box88 : List (Fin 29) := [1,8,10,15,20,25,27]
private noncomputable def box89 : List (Fin 29) := [1,8,10,16,19,25,27]
private noncomputable def box90 : List (Fin 29) := [1,9,12,14,20,25,26]
private noncomputable def box91 : List (Fin 29) := [2,7,9,14,20,23,27]
private noncomputable def box92 : List (Fin 29) := [2,7,9,15,17,26,27]
private noncomputable def box93 : List (Fin 29) := [2,7,10,13,18,24,27]
private noncomputable def box94 : List (Fin 29) := [1,9,12,15,19,24,26]
private noncomputable def box95 : List (Fin 29) := [5,9,13,14,18,19,24]
private noncomputable def box96 : List (Fin 29) := [2,5,9,17,19,24,27]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(58,box83),(174,box84),(203,box85),(12992,box82),(1450,box86),(812,box87),(1856,box20),(8497,box18),(87,box88),(493,box89),(1131,box90),(6206,box21),(29,box91),(1827,box92),(3567,box93),(580,box94),(725,box95),(3045,box96)] [] 10556
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box97 : List (Fin 29) := [1,6,11,13,17,18,23]
private noncomputable def pos16 := box97 :: pos14
private noncomputable def neg16 := box97 :: neg1
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,7,8,13,16,19,22] [4,6,8,9,11,14,27] [4,6,8,11,14,17,24] [1,5,8,9,15,24,27] [1,3,9,14,17,21,25] [3,5,7,9,15,21,26] [3,6,8,11,16,21,23] [1,6,11,13,17,18,23]
private theorem cached16 : fullMask 1 box97 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box97 ||| a) eq14).trans cached16
private noncomputable def box98 : List (Fin 29) := [2,4,8,16,20,24,28]
private noncomputable def box99 : List (Fin 29) := [3,7,9,14,20,22,26]
private noncomputable def box100 : List (Fin 29) := [4,7,9,12,16,25,27]
private noncomputable def box101 : List (Fin 29) := [3,7,10,12,16,22,28]
private noncomputable def box102 : List (Fin 29) := [3,7,9,12,18,24,27]
private noncomputable def box103 : List (Fin 29) := [2,8,9,15,19,22,27]
private noncomputable def box104 : List (Fin 29) := [3,5,8,14,21,24,27]
private noncomputable def box105 : List (Fin 29) := [2,4,9,16,21,25,27]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(232,box97),(145,box21),(87,box98),(58,box99),(29,box100),(58,box101),(29,box102),(58,box18),(58,box103),(58,box104),(29,box105)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box106 : List (Fin 29) := [2,6,9,11,16,22,24]
private noncomputable def pos18 := box106 :: pos16
private noncomputable def neg18 := box106 :: neg1
private noncomputable def mask18 := fullMask 1 box106 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box106 ||| a) eq16
private noncomputable def box107 : List (Fin 29) := [6,7,8,17,19,21,26]
private noncomputable def box108 : List (Fin 29) := [3,6,8,13,19,25,27]
private noncomputable def box109 : List (Fin 29) := [3,5,8,17,19,23,27]
private noncomputable def box110 : List (Fin 29) := [1,8,13,15,18,23,27]
private noncomputable def box111 : List (Fin 29) := [1,8,13,16,19,23,26]
private noncomputable def box112 : List (Fin 29) := [1,6,12,17,19,23,27]
private noncomputable def box113 : List (Fin 29) := [3,7,13,15,17,19,27]
private noncomputable def box114 : List (Fin 29) := [1,6,13,15,20,23,27]
private noncomputable def box115 : List (Fin 29) := [5,7,8,13,17,23,27]
private noncomputable def box116 : List (Fin 29) := [5,7,8,14,19,21,27]
private noncomputable def box117 : List (Fin 29) := [4,7,8,15,19,21,27]
private noncomputable def box118 : List (Fin 29) := [3,8,12,13,17,21,26]
private noncomputable def box119 : List (Fin 29) := [3,8,9,13,19,21,27]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(58,box20),(1247,box106),(725,box21),(29,box107),(957,box18),(145,box108),(377,box109),(58,box110),(87,box111),(87,box112),(58,box113),(58,box114),(58,box115),(58,box116),(58,box117),(87,box118),(58,box119)] [] 1015
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box120 : List (Fin 29) := [3,4,6,9,12,23,27]
private noncomputable def pos20 := box120 :: pos18
private noncomputable def neg20 := box120 :: neg1
private noncomputable def mask20 := fullMask 1 box120 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box120 ||| a) eq18
private noncomputable def box121 : List (Fin 29) := [1,9,11,16,19,24,26]
private noncomputable def box122 : List (Fin 29) := [1,8,14,18,20,21,26]
private noncomputable def box123 : List (Fin 29) := [5,7,10,15,17,21,25]
private noncomputable def box124 : List (Fin 29) := [5,8,10,14,17,20,25]
private noncomputable def box125 : List (Fin 29) := [2,7,11,14,18,23,26]
private noncomputable def box126 : List (Fin 29) := [7,8,11,13,17,21,24]
private noncomputable def box127 : List (Fin 29) := [1,7,11,15,17,24,28]
private noncomputable def box128 : List (Fin 29) := [1,8,15,18,20,22,25]
private noncomputable def box129 : List (Fin 29) := [5,7,11,16,17,21,24]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(145,box20),(203,box120),(58,box121),(58,box122),(58,box123),(29,box21),(58,box124),(58,box125),(29,box126),(29,box127),(29,box18),(58,box128),(29,box129)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box130 : List (Fin 29) := [1,7,11,14,16,19,22]
private noncomputable def pos22 := box130 :: pos20
private noncomputable def neg22 := box130 :: neg1
private noncomputable def mask22 := fullMask 1 box130 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box130 ||| a) eq20
private noncomputable def box131 : List (Fin 29) := [3,7,10,12,18,24,26]
private noncomputable def box132 : List (Fin 29) := [4,8,9,10,17,24,28]
private noncomputable def box133 : List (Fin 29) := [3,6,9,13,18,23,27]
private noncomputable def box134 : List (Fin 29) := [3,5,8,17,18,24,27]
private noncomputable def box135 : List (Fin 29) := [2,4,8,12,24,25,28]
private noncomputable def box136 : List (Fin 29) := [2,4,9,17,21,24,27]
private noncomputable def box137 : List (Fin 29) := [3,5,10,13,17,25,27]
private noncomputable def box138 : List (Fin 29) := [3,4,8,13,20,24,28]
private noncomputable def box139 : List (Fin 29) := [4,5,10,13,18,25,26]
private noncomputable def box140 : List (Fin 29) := [2,6,9,17,19,24,26]
private noncomputable def box141 : List (Fin 29) := [4,6,9,13,17,23,27]
private noncomputable def box142 : List (Fin 29) := [2,5,10,12,17,26,28]
private noncomputable def box143 : List (Fin 29) := [2,6,8,12,20,24,28]
private noncomputable def box144 : List (Fin 29) := [4,6,9,15,17,23,26]
private noncomputable def box145 : List (Fin 29) := [3,5,9,12,18,23,28]
private noncomputable def box146 : List (Fin 29) := [2,4,10,13,18,25,28]
private noncomputable def box147 : List (Fin 29) := [2,4,10,18,20,23,27]
private noncomputable def box148 : List (Fin 29) := [3,6,8,10,20,26,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(116,box131),(638,box18),(3770,box130),(2407,box21),(29,box132),(1856,box133),(174,box134),(493,box135),(638,box136),(29,box137),(754,box138),(87,box139),(116,box140),(290,box141),(261,box142),(725,box143),(29,box144),(87,box145),(29,box146),(58,box147),(29,box148)] [] 3045
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box149 : List (Fin 29) := [1,2,9,13,17,23,27]
private noncomputable def pos24 := box149 :: pos22
private noncomputable def neg24 := box149 :: neg1
private noncomputable def mask24 := fullMask 1 box149 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box149 ||| a) eq22
private noncomputable def box150 : List (Fin 29) := [3,6,8,12,20,22,28]
private noncomputable def box151 : List (Fin 29) := [5,6,11,15,19,20,25]
private noncomputable def box152 : List (Fin 29) := [6,7,11,12,19,21,25]
private noncomputable def box153 : List (Fin 29) := [4,7,10,16,18,22,24]
private noncomputable def box154 : List (Fin 29) := [5,7,11,14,18,21,24]
private noncomputable def box155 : List (Fin 29) := [3,7,8,16,20,22,26]
private noncomputable def box156 : List (Fin 29) := [6,8,10,14,16,19,26]
private noncomputable def box157 : List (Fin 29) := [3,6,8,15,19,24,26]
private noncomputable def box158 : List (Fin 29) := [5,8,11,15,16,22,24]
private noncomputable def box159 : List (Fin 29) := [3,5,8,11,19,25,28]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(58,box150),(464,box149),(29,box151),(87,box152),(203,box21),(261,box18),(145,box153),(87,box154),(87,box155),(58,box156),(58,box157),(116,box158),(87,box159)] [(58,box6)] 406
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box160 : List (Fin 29) := [1,5,8,15,19,21,24]
private noncomputable def pos26 := box160 :: pos24
private noncomputable def neg26 := box160 :: neg1
private noncomputable def mask26 := fullMask 1 box160 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box160 ||| a) eq24
private noncomputable def box161 : List (Fin 29) := [3,4,9,15,22,23,27]
private noncomputable def box162 : List (Fin 29) := [3,4,10,12,22,25,27]
private noncomputable def box163 : List (Fin 29) := [3,7,10,13,16,23,27]
private noncomputable def box164 : List (Fin 29) := [3,7,9,13,17,23,27]
private noncomputable def box165 : List (Fin 29) := [3,6,11,13,16,23,27]
private noncomputable def box166 : List (Fin 29) := [4,7,10,12,17,23,26]
private noncomputable def box167 : List (Fin 29) := [3,7,11,12,17,25,26]
private noncomputable def box168 : List (Fin 29) := [3,7,9,11,18,26,27]
private noncomputable def box169 : List (Fin 29) := [2,6,11,13,18,23,27]
private noncomputable def box170 : List (Fin 29) := [2,6,10,14,17,25,27]
private noncomputable def box171 : List (Fin 29) := [2,7,10,11,17,25,28]
private noncomputable def box172 : List (Fin 29) := [2,7,11,14,17,25,26]
private noncomputable def box173 : List (Fin 29) := [2,6,10,14,21,23,26]
private noncomputable def box174 : List (Fin 29) := [3,9,11,13,16,22,26]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(29,box20),(754,box160),(29,box161),(29,box162),(29,box163),(203,box164),(58,box165),(116,box166),(29,box167),(435,box18),(145,box21),(58,box168),(116,box169),(87,box170),(145,box171),(29,box172),(58,box173),(174,box174)] [] 609
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box175 : List (Fin 29) := [4,7,10,12,14,16,20]
private noncomputable def pos28 := box175 :: pos26
private noncomputable def neg28 := box175 :: neg1
private noncomputable def mask28 := fullMask 1 box175 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box175 ||| a) eq26
private noncomputable def box176 : List (Fin 29) := [2,7,9,17,21,24,25]
private noncomputable def box177 : List (Fin 29) := [3,6,9,18,19,23,25]
private noncomputable def box178 : List (Fin 29) := [3,7,9,11,18,25,27]
private noncomputable def box179 : List (Fin 29) := [1,5,8,17,21,24,28]
private noncomputable def box180 : List (Fin 29) := [1,5,11,18,22,24,26]
private noncomputable def box181 : List (Fin 29) := [1,5,9,16,23,25,27]
private noncomputable def box182 : List (Fin 29) := [2,5,8,16,19,25,27]
private noncomputable def box183 : List (Fin 29) := [2,5,8,13,21,26,27]
private noncomputable def box184 : List (Fin 29) := [2,6,9,16,18,23,27]
private noncomputable def box185 : List (Fin 29) := [3,8,9,13,17,22,27]
private noncomputable def box186 : List (Fin 29) := [1,6,9,18,21,24,27]
private noncomputable def box187 : List (Fin 29) := [3,6,8,11,21,25,27]
private noncomputable def box188 : List (Fin 29) := [3,6,8,13,22,24,26]
private noncomputable def box189 : List (Fin 29) := [3,5,8,17,21,23,26]
private noncomputable def box190 : List (Fin 29) := [1,3,9,17,24,25,28]
private noncomputable def box191 : List (Fin 29) := [3,6,8,17,19,23,26]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(8352,box20),(11397,box175),(580,box176),(1044,box177),(696,box178),(1595,box179),(4843,box180),(3016,box21),(899,box181),(232,box182),(29,box183),(2175,box184),(1943,box185),(2610,box186),(2784,box187),(1015,box188),(725,box189),(1421,box190),(1740,box191)] [] 11368
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box192 : List (Fin 29) := [1,3,7,13,19,24,26]
private noncomputable def pos30 := box192 :: pos28
private noncomputable def neg30 := box192 :: neg1
private noncomputable def mask30 := fullMask 1 box192 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box192 ||| a) eq28
private noncomputable def box193 : List (Fin 29) := [2,9,10,16,18,23,25]
private noncomputable def box194 : List (Fin 29) := [5,6,9,16,17,23,25]
private noncomputable def box195 : List (Fin 29) := [5,8,11,15,17,21,23]
private noncomputable def box196 : List (Fin 29) := [5,8,10,11,16,22,27]
private noncomputable def box197 : List (Fin 29) := [2,6,9,16,19,22,27]
private noncomputable def box198 : List (Fin 29) := [2,6,10,15,18,22,27]
private noncomputable def box199 : List (Fin 29) := [4,6,9,15,19,22,25]
private noncomputable def box200 : List (Fin 29) := [4,6,9,14,21,22,25]
private noncomputable def box201 : List (Fin 29) := [4,8,10,11,16,23,27]
private noncomputable def box202 : List (Fin 29) := [2,8,12,16,17,22,25]
private noncomputable def box203 : List (Fin 29) := [6,8,11,12,16,21,25]
private noncomputable def box204 : List (Fin 29) := [6,8,9,11,17,21,27]
private noncomputable def box205 : List (Fin 29) := [2,9,12,16,17,21,25]
private noncomputable def box206 : List (Fin 29) := [5,8,10,12,16,23,25]
private noncomputable def box207 : List (Fin 29) := [2,9,10,11,17,23,28]
private noncomputable def box208 : List (Fin 29) := [2,6,9,11,23,25,27]
private noncomputable def box209 : List (Fin 29) := [2,5,8,11,20,25,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(27608,box192),(4292,box21),(4698,box20),(18618,box18),(1566,box193),(5510,box194),(9831,box195),(4553,box196),(3538,box197),(7424,box198),(1363,box199),(4234,box200),(3393,box201),(1798,box202),(1131,box203),(3480,box204),(3364,box205),(2755,box206),(3625,box207),(928,box208),(667,box209)] [] 27608
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box210 : List (Fin 29) := [4,7,8,12,14,18,23]
private noncomputable def pos32 := box210 :: pos30
private noncomputable def neg32 := box210 :: neg1
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [2,6,9,11,16,22,24] [3,4,6,9,12,23,27] [1,7,11,14,16,19,22] [1,2,9,13,17,23,27] [1,5,8,15,19,21,24] [4,7,10,12,14,16,20] [1,3,7,13,19,24,26] [4,7,8,12,14,18,23]
private theorem cached32 : fullMask 1 box210 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box210 ||| a) eq30).trans cached32
private noncomputable def box211 : List (Fin 29) := [3,5,9,11,21,25,27]
private noncomputable def box212 : List (Fin 29) := [1,5,13,17,20,22,27]
private noncomputable def box213 : List (Fin 29) := [1,9,11,15,17,24,27]
private noncomputable def box214 : List (Fin 29) := [3,5,10,16,20,21,26]
private noncomputable def box215 : List (Fin 29) := [3,6,10,16,19,20,26]
private noncomputable def box216 : List (Fin 29) := [1,6,11,17,20,24,26]
private noncomputable def box217 : List (Fin 29) := [1,6,10,17,21,25,26]
private noncomputable def box218 : List (Fin 29) := [2,6,10,14,17,24,27]
private noncomputable def box219 : List (Fin 29) := [3,6,9,16,19,23,25]
private noncomputable def box220 : List (Fin 29) := [3,6,8,10,20,24,28]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(87,box211),(29,box212),(174,box20),(203,box210),(58,box213),(29,box214),(29,box215),(58,box216),(58,box21),(29,box217),(29,box218),(29,box219),(29,box220)] [] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box221 : List (Fin 29) := [2,4,7,11,13,17,28]
private noncomputable def pos34 := box221 :: pos32
private noncomputable def neg34 := box221 :: neg1
private noncomputable def mask34 := fullMask 1 box221 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box221 ||| a) eq32
private noncomputable def box222 : List (Fin 29) := [6,8,9,15,17,22,24]
private noncomputable def box223 : List (Fin 29) := [1,9,12,18,22,23,24]
private noncomputable def box224 : List (Fin 29) := [3,8,9,15,19,20,26]
private noncomputable def box225 : List (Fin 29) := [3,9,12,16,19,20,23]
private noncomputable def box226 : List (Fin 29) := [1,6,14,16,20,21,27]
private noncomputable def box227 : List (Fin 29) := [1,8,14,18,20,23,24]
private noncomputable def box228 : List (Fin 29) := [1,6,15,16,18,22,27]
private noncomputable def box229 : List (Fin 29) := [3,6,9,12,18,23,27]
private noncomputable def box230 : List (Fin 29) := [1,8,12,14,19,22,27]
private noncomputable def box231 : List (Fin 29) := [3,6,9,14,19,22,26]
private noncomputable def box232 : List (Fin 29) := [3,6,12,15,19,22,24]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(406,box21),(406,box221),(58,box222),(29,box223),(58,box224),(87,box225),(58,box226),(203,box227),(29,box228),(116,box229),(87,box230),(58,box231),(87,box232)] [] 406
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box233 : List (Fin 29) := [1,6,7,9,21,24,27]
private noncomputable def pos36 := box233 :: pos34
private noncomputable def neg36 := box233 :: neg1
private noncomputable def mask36 := fullMask 1 box233 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box233 ||| a) eq34
private noncomputable def box234 : List (Fin 29) := [3,4,11,16,18,23,26]
private noncomputable def box235 : List (Fin 29) := [4,5,11,16,17,22,25]
private noncomputable def box236 : List (Fin 29) := [3,8,10,14,19,20,25]
private noncomputable def box237 : List (Fin 29) := [3,9,10,13,17,22,25]
private noncomputable def box238 : List (Fin 29) := [5,8,11,14,17,20,23]
private noncomputable def box239 : List (Fin 29) := [2,5,12,14,18,23,26]
private noncomputable def box240 : List (Fin 29) := [2,9,11,13,16,23,26]
private noncomputable def box241 : List (Fin 29) := [5,8,10,13,17,19,25]
private noncomputable def box242 : List (Fin 29) := [5,8,10,15,16,19,25]
private noncomputable def box243 : List (Fin 29) := [3,7,12,15,17,20,25]
private noncomputable def box244 : List (Fin 29) := [3,7,10,15,17,20,26]
private noncomputable def box245 : List (Fin 29) := [3,8,11,12,16,23,26]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(116,box20),(203,box233),(58,box234),(58,box235),(29,box236),(29,box237),(87,box18),(29,box238),(58,box239),(29,box240),(29,box241),(29,box242),(29,box243),(29,box244),(29,box245)] [] 203
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box246 : List (Fin 29) := [1,3,6,14,20,25,27]
private noncomputable def pos38 := box246 :: pos36
private noncomputable def neg38 := box246 :: neg1
private noncomputable def mask38 := fullMask 1 box246 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box246 ||| a) eq36
private noncomputable def box247 : List (Fin 29) := [5,8,11,15,17,19,23]
private noncomputable def box248 : List (Fin 29) := [5,8,10,13,16,21,24]
private noncomputable def box249 : List (Fin 29) := [5,8,9,11,17,22,26]
private noncomputable def box250 : List (Fin 29) := [4,7,9,12,18,21,26]
private noncomputable def box251 : List (Fin 29) := [2,7,9,16,18,22,26]
private noncomputable def box252 : List (Fin 29) := [4,8,11,12,17,23,24]
private noncomputable def box253 : List (Fin 29) := [7,9,11,12,17,19,24]
private noncomputable def box254 : List (Fin 29) := [5,7,10,12,18,23,24]
private noncomputable def box255 : List (Fin 29) := [4,7,10,11,17,23,26]
private noncomputable def box256 : List (Fin 29) := [2,9,10,16,19,22,24]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box247),(87,box18),(203,box246),(87,box248),(58,box249),(116,box20),(29,box250),(58,box251),(29,box252),(29,box253),(29,box254),(58,box255),(29,box256)] [] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box257 : List (Fin 29) := [4,7,9,10,13,18,27]
private noncomputable def pos40 := box257 :: pos38
private noncomputable def neg40 := box257 :: neg1
private noncomputable def mask40 := fullMask 1 box257 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box257 ||| a) eq38
private noncomputable def box258 : List (Fin 29) := [2,6,8,12,21,24,27]
private noncomputable def box259 : List (Fin 29) := [2,5,7,11,23,24,28]
private noncomputable def box260 : List (Fin 29) := [1,6,11,17,20,22,26]
private noncomputable def box261 : List (Fin 29) := [3,5,11,15,19,23,24]
private noncomputable def box262 : List (Fin 29) := [3,5,8,16,21,23,25]
private noncomputable def box263 : List (Fin 29) := [2,6,11,15,17,24,25]
private noncomputable def box264 : List (Fin 29) := [1,8,12,16,19,22,25]
private noncomputable def box265 : List (Fin 29) := [2,7,11,12,17,24,26]
private noncomputable def box266 : List (Fin 29) := [2,5,8,16,20,24,26]
private noncomputable def box267 : List (Fin 29) := [3,8,11,14,17,20,24]
private noncomputable def box268 : List (Fin 29) := [3,6,8,11,16,24,28]
private noncomputable def box269 : List (Fin 29) := [3,5,9,12,17,24,27]
private noncomputable def box270 : List (Fin 29) := [1,3,11,16,20,24,28]
private noncomputable def box271 : List (Fin 29) := [1,6,9,12,21,24,28]
private noncomputable def box272 : List (Fin 29) := [1,6,12,16,21,23,25]
private noncomputable def box273 : List (Fin 29) := [1,3,12,17,19,23,28]
private noncomputable def box274 : List (Fin 29) := [3,6,8,12,17,21,28]
private noncomputable def box275 : List (Fin 29) := [3,5,8,14,19,24,26]
private noncomputable def box276 : List (Fin 29) := [1,7,11,15,18,24,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(377,box18),(1479,box20),(1885,box257),(58,box258),(29,box259),(377,box21),(957,box260),(203,box261),(725,box262),(87,box263),(174,box264),(232,box265),(348,box266),(493,box267),(58,box268),(290,box269),(58,box270),(58,box271),(870,box272),(29,box273),(145,box274),(232,box275),(87,box276)] [] 2233
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box277 : List (Fin 29) := [3,5,7,11,19,23,27]
private noncomputable def pos42 := box277 :: pos40
private noncomputable def neg42 := box277 :: neg1
private noncomputable def mask42 := fullMask 1 box277 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box277 ||| a) eq40
private noncomputable def box278 : List (Fin 29) := [3,6,8,15,17,22,26]
private noncomputable def box279 : List (Fin 29) := [1,6,9,17,22,23,26]
private noncomputable def box280 : List (Fin 29) := [1,6,9,13,18,24,28]
private noncomputable def box281 : List (Fin 29) := [2,6,9,12,16,22,28]
private noncomputable def box282 : List (Fin 29) := [1,8,10,14,17,24,27]
private noncomputable def box283 : List (Fin 29) := [2,6,10,14,16,24,26]
private noncomputable def box284 : List (Fin 29) := [1,4,10,16,21,24,27]
private noncomputable def box285 : List (Fin 29) := [1,8,12,16,19,22,24]
private noncomputable def box286 : List (Fin 29) := [3,7,10,15,17,21,24]
private noncomputable def box287 : List (Fin 29) := [3,6,11,13,17,21,25]
private noncomputable def box288 : List (Fin 29) := [1,8,11,15,18,24,25]
private noncomputable def box289 : List (Fin 29) := [2,8,10,15,17,21,25]
private noncomputable def box290 : List (Fin 29) := [2,5,11,15,17,22,26]
private noncomputable def box291 : List (Fin 29) := [4,7,9,12,17,22,25]
private noncomputable def box292 : List (Fin 29) := [1,6,11,16,19,22,26]
private noncomputable def box293 : List (Fin 29) := [2,6,9,15,18,22,26]
private noncomputable def box294 : List (Fin 29) := [1,8,10,15,20,22,26]
private noncomputable def box295 : List (Fin 29) := [1,7,11,14,21,22,26]
private noncomputable def box296 : List (Fin 29) := [1,7,11,16,18,22,26]
private noncomputable def box297 : List (Fin 29) := [4,8,9,13,16,21,25]
private noncomputable def box298 : List (Fin 29) := [1,7,9,16,20,24,26]
private noncomputable def box299 : List (Fin 29) := [2,6,9,13,17,23,27]
private noncomputable def box300 : List (Fin 29) := [2,5,9,13,21,23,26]
private noncomputable def box301 : List (Fin 29) := [3,5,10,15,17,22,25]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(8062,box21),(28884,box18),(28652,box277),(2523,box278),(1827,box279),(7801,box280),(6699,box20),(261,box281),(2378,box282),(10063,box283),(1827,box284),(11774,box285),(2523,box286),(5771,box287),(2146,box288),(10556,box289),(377,box290),(2726,box291),(2088,box292),(2523,box293),(4060,box294),(2320,box295),(2291,box296),(10208,box297),(5133,box298),(10788,box299),(2378,box300),(4176,box301)] [] 43645
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box302 : List (Fin 29) := [1,5,13,15,16,21,26]
private noncomputable def box303 : List (Fin 29) := [1,5,12,16,18,22,24]
private noncomputable def box304 : List (Fin 29) := [1,5,12,13,19,21,26]
private noncomputable def box305 : List (Fin 29) := [2,5,10,14,15,22,26]
private noncomputable def box306 : List (Fin 29) := [0,6,8,16,20,23,28]
private noncomputable def box307 : List (Fin 29) := [0,6,8,18,21,24,27]
private noncomputable def box308 : List (Fin 29) := [0,6,9,12,18,27,28]
private noncomputable def box309 : List (Fin 29) := [0,6,9,13,20,24,28]
private noncomputable def box310 : List (Fin 29) := [0,1,8,18,26,27,28]
private noncomputable def box311 : List (Fin 29) := [3,4,10,14,18,20,25]
private noncomputable def box312 : List (Fin 29) := [3,4,11,14,17,21,24]
private noncomputable def box313 : List (Fin 29) := [3,4,9,14,19,21,25]
private noncomputable def box314 : List (Fin 29) := [2,4,9,16,20,21,25]
private noncomputable def box315 : List (Fin 29) := [3,4,11,15,17,19,25]
private noncomputable def box316 : List (Fin 29) := [2,3,4,16,19,27,28]
private noncomputable def box317 : List (Fin 29) := [5,8,9,11,13,22,25]
private noncomputable def box318 : List (Fin 29) := [7,9,10,11,13,18,25]
private noncomputable def box319 : List (Fin 29) := [7,8,10,11,13,17,27]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(377,box302),(1479,box303),(1827,box304),(2262,box305),(1856,box306),(638,box307),(957,box308),(203,box309),(609,box310),(870,box311),(1943,box312),(348,box313),(1334,box314),(464,box315),(638,box316),(725,box317),(696,box318),(435,box319)] [] 4263
private theorem checked44 : leaf44.checkCount tally 6 376740 mask42 pos42 neg1 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq42 checked44
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg1 := SignCertificate.splitExcludes box277 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg1 := SignCertificate.splitExcludes box257 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg1 := SignCertificate.splitExcludes box246 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg1 := SignCertificate.splitExcludes box233 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg1 := SignCertificate.splitExcludes box221 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg1 := SignCertificate.splitExcludes box210 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg1 := SignCertificate.splitExcludes box192 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg1 := SignCertificate.splitExcludes box175 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg1 := SignCertificate.splitExcludes box160 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg1 := SignCertificate.splitExcludes box149 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg1 := SignCertificate.splitExcludes box130 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg1 := SignCertificate.splitExcludes box120 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg1 := SignCertificate.splitExcludes box106 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg1 := SignCertificate.splitExcludes box97 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg1 := SignCertificate.splitExcludes box82 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg1 := SignCertificate.splitExcludes box68 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg1 := SignCertificate.splitExcludes box60 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg1 := SignCertificate.splitExcludes box44 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg1 := SignCertificate.splitExcludes box37 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 neg1 := SignCertificate.splitExcludes box29 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.splitExcludes box22 (by decide) ok4 ok3
private noncomputable def box320 : List (Fin 29) := [3,7,8,10,14,19,22]
private noncomputable def pos45 := box320 :: pos1
private noncomputable def neg45 := box320 :: neg0
private noncomputable def mask45 := fullMask 1 box320 ||| mask1
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box320 ||| a) eq1
private noncomputable def box321 : List (Fin 29) := [1,5,12,17,22,25,27]
private noncomputable def box322 : List (Fin 29) := [1,6,11,17,20,26,27]
private noncomputable def box323 : List (Fin 29) := [2,6,11,14,18,24,27]
private noncomputable def box324 : List (Fin 29) := [5,6,9,11,18,25,27]
private noncomputable def box325 : List (Fin 29) := [2,6,9,16,23,25,26]
private noncomputable def box326 : List (Fin 29) := [4,6,10,12,16,25,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(87,box20),(261,box320),(58,box321),(116,box18),(116,box19),(29,box322),(58,box323),(29,box324),(58,box325),(29,box326)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask1 pos1 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos1 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq1 checked46
private noncomputable def box327 : List (Fin 29) := [1,3,6,12,16,24,27]
private noncomputable def pos47 := box327 :: pos45
private noncomputable def neg47 := box327 :: neg0
private noncomputable def mask47 := fullMask 1 box327 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box327 ||| a) eq45
private noncomputable def box328 : List (Fin 29) := [5,8,11,14,17,20,25]
private noncomputable def box329 : List (Fin 29) := [5,7,10,14,17,20,26]
private noncomputable def box330 : List (Fin 29) := [6,8,10,11,18,23,26]
private noncomputable def box331 : List (Fin 29) := [4,9,10,11,20,23,26]
private noncomputable def box332 : List (Fin 29) := [4,8,10,11,21,23,26]
private noncomputable def box333 : List (Fin 29) := [5,7,9,15,17,23,25]
private noncomputable def box334 : List (Fin 29) := [4,8,9,15,18,22,25]
private noncomputable def box335 : List (Fin 29) := [5,7,9,14,18,21,26]
private noncomputable def box336 : List (Fin 29) := [4,7,9,17,20,21,25]
private noncomputable def box337 : List (Fin 29) := [5,8,10,14,18,20,25]
private noncomputable def box338 : List (Fin 29) := [4,9,11,16,20,21,23]
private noncomputable def box339 : List (Fin 29) := [4,7,11,14,18,21,25]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(203,box20),(203,box327),(29,box328),(29,box329),(29,box330),(29,box331),(58,box332),(29,box333),(29,box334),(58,box335),(29,box336),(58,box337),(29,box338),(29,box339)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box340 : List (Fin 29) := [0,7,12,14,19,23,24]
private noncomputable def pos49 := box340 :: pos47
private noncomputable def neg49 := box340 :: neg0
private noncomputable def mask49 := fullMask 1 box340 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box340 ||| a) eq47
private noncomputable def box341 : List (Fin 29) := [3,5,8,10,16,21,26]
private noncomputable def pos50 := box341 :: pos47
private noncomputable def neg50 := box341 :: neg49
private noncomputable def mask50 := fullMask 1 box341 ||| mask47
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box341 ||| a) eq47
private noncomputable def box342 : List (Fin 29) := [2,10,13,16,18,21,25]
private noncomputable def box343 : List (Fin 29) := [5,9,13,15,16,18,26]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(174,box20),(29,box342),(377,box341),(203,box340),(29,box343),(29,box18)] [] 203
private theorem checked51 : leaf51.checkCount tally 6 376740 mask47 pos47 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos47 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq47 checked51
private noncomputable def box344 : List (Fin 29) := [4,6,9,10,12,18,25]
private noncomputable def pos52 := box344 :: pos50
private noncomputable def neg52 := box344 :: neg49
private noncomputable def mask52 := fullMask 1 box344 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box344 ||| a) eq50
private noncomputable def box345 : List (Fin 29) := [1,6,13,17,20,24,26]
private noncomputable def box346 : List (Fin 29) := [2,5,8,17,22,24,27]
private noncomputable def box347 : List (Fin 29) := [3,5,8,17,19,24,27]
private noncomputable def box348 : List (Fin 29) := [3,5,8,15,20,24,27]
private noncomputable def box349 : List (Fin 29) := [1,8,11,16,21,24,26]
private noncomputable def box350 : List (Fin 29) := [1,8,10,17,21,23,27]
private noncomputable def box351 : List (Fin 29) := [1,8,11,15,20,23,27]
private noncomputable def box352 : List (Fin 29) := [2,6,7,16,22,26,27]
private noncomputable def box353 : List (Fin 29) := [3,6,7,11,22,26,28]
private noncomputable def box354 : List (Fin 29) := [3,8,11,14,17,21,26]
private noncomputable def box355 : List (Fin 29) := [3,7,11,15,17,21,26]
private noncomputable def box356 : List (Fin 29) := [1,5,11,17,21,25,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(2610,box344),(58,box345),(2262,box20),(29,box346),(87,box347),(1305,box348),(174,box349),(551,box350),(203,box351),(783,box340),(145,box352),(174,box353),(87,box354),(725,box19),(783,box355),(116,box356)] [] 2436
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box357 : List (Fin 29) := [2,4,5,10,13,22,28]
private noncomputable def pos54 := box357 :: pos52
private noncomputable def neg54 := box357 :: neg49
private noncomputable def mask54 := fullMask 1 box357 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box357 ||| a) eq52
private noncomputable def box358 : List (Fin 29) := [3,6,9,16,18,21,27]
private noncomputable def box359 : List (Fin 29) := [1,6,11,17,19,24,27]
private noncomputable def box360 : List (Fin 29) := [1,8,11,14,18,26,27]
private noncomputable def box361 : List (Fin 29) := [3,7,11,16,17,20,26]
private noncomputable def box362 : List (Fin 29) := [3,9,11,14,18,20,25]
private noncomputable def box363 : List (Fin 29) := [3,8,9,17,18,21,26]
private noncomputable def box364 : List (Fin 29) := [5,8,9,15,17,20,26]
private noncomputable def box365 : List (Fin 29) := [1,8,11,16,19,25,26]
private noncomputable def box366 : List (Fin 29) := [1,9,14,16,18,21,27]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(87,box358),(58,box359),(203,box357),(29,box19),(232,box340),(29,box360),(58,box361),(29,box362),(29,box363),(29,box364),(29,box365),(29,box366)] [] 203
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box367 : List (Fin 29) := [1,6,8,10,15,25,27]
private noncomputable def pos56 := box367 :: pos54
private noncomputable def neg56 := box367 :: neg49
private noncomputable def mask56 := fullMask 1 box367 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box367 ||| a) eq54
private noncomputable def box368 : List (Fin 29) := [5,7,9,15,20,21,24]
private noncomputable def box369 : List (Fin 29) := [3,7,11,14,18,23,24]
private noncomputable def box370 : List (Fin 29) := [3,7,11,17,18,21,24]
private noncomputable def box371 : List (Fin 29) := [4,7,9,12,18,23,26]
private noncomputable def box372 : List (Fin 29) := [4,7,12,14,20,21,23]
private noncomputable def box373 : List (Fin 29) := [4,5,8,16,22,23,26]
private noncomputable def box374 : List (Fin 29) := [2,5,11,16,19,23,26]
private noncomputable def box375 : List (Fin 29) := [4,5,9,16,21,23,25]
private noncomputable def box376 : List (Fin 29) := [4,5,11,15,17,22,26]
private noncomputable def box377 : List (Fin 29) := [3,5,9,17,19,23,26]
private noncomputable def box378 : List (Fin 29) := [5,9,12,13,17,21,23]
private noncomputable def box379 : List (Fin 29) := [4,9,11,13,17,21,24]
private noncomputable def box380 : List (Fin 29) := [2,7,9,16,21,22,26]
private noncomputable def box381 : List (Fin 29) := [3,8,11,13,18,21,25]
private noncomputable def box382 : List (Fin 29) := [3,5,12,16,18,21,26]
private noncomputable def box383 : List (Fin 29) := [3,8,11,13,16,22,26]
private noncomputable def box384 : List (Fin 29) := [3,5,9,14,20,22,27]
private noncomputable def box385 : List (Fin 29) := [3,5,10,15,20,22,26]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(16501,box20),(377,box368),(36482,box367),(3074,box369),(9918,box370),(319,box371),(17197,box18),(232,box372),(2900,box373),(6873,box374),(58,box375),(2117,box376),(12876,box377),(4437,box378),(10875,box379),(9454,box340),(7540,box380),(87,box381),(3103,box382),(754,box383),(3741,box384),(145,box385)] [(2929,box21),(6525,box6)] 33698
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box386 : List (Fin 29) := [1,4,6,11,21,25,27]
private noncomputable def pos58 := box386 :: pos56
private noncomputable def neg58 := box386 :: neg49
private noncomputable def mask58 : Nat := unionDigits% 29 1 1 seedMask [0,5,10,15,21,25,26] [3,7,8,10,14,19,22] [1,3,6,12,16,24,27] [3,5,8,10,16,21,26] [4,6,9,10,12,18,25] [2,4,5,10,13,22,28] [1,6,8,10,15,25,27] [1,4,6,11,21,25,27]
private theorem cached58 : fullMask 1 box386 ||| mask56 = mask58 := by decide +kernel
private theorem eq58 : fullUnion 1 pos58 = mask58 := (congrArg (fun a => fullMask 1 box386 ||| a) eq56).trans cached58
private noncomputable def box387 : List (Fin 29) := [5,7,12,15,17,19,24]
private noncomputable def box388 : List (Fin 29) := [4,7,10,13,17,20,26]
private noncomputable def box389 : List (Fin 29) := [3,8,9,15,16,24,26]
private noncomputable def box390 : List (Fin 29) := [3,8,10,13,16,23,26]
private noncomputable def box391 : List (Fin 29) := [3,8,10,16,18,21,24]
private noncomputable def box392 : List (Fin 29) := [2,9,12,14,17,20,26]
private noncomputable def box393 : List (Fin 29) := [2,7,9,12,17,24,28]
private noncomputable def box394 : List (Fin 29) := [3,9,10,16,17,22,24]
private noncomputable def box395 : List (Fin 29) := [3,7,9,15,18,23,25]
private noncomputable def box396 : List (Fin 29) := [3,7,9,15,17,22,26]
private noncomputable def box397 : List (Fin 29) := [5,9,10,13,15,20,26]
private noncomputable def box398 : List (Fin 29) := [2,5,10,16,19,24,26]
private noncomputable def box399 : List (Fin 29) := [5,8,10,16,18,20,23]
private noncomputable def box400 : List (Fin 29) := [5,8,10,13,17,21,24]
private noncomputable def box401 : List (Fin 29) := [2,8,10,14,17,24,26]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(435,box20),(29,box387),(29,box388),(812,box386),(58,box389),(145,box390),(87,box391),(232,box340),(116,box392),(29,box393),(348,box18),(58,box206),(29,box394),(145,box395),(348,box396),(87,box397),(116,box398),(232,box399),(116,box400),(116,box401)] [(203,box21)] 812
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box402 : List (Fin 29) := [1,7,9,11,17,23,26]
private noncomputable def pos60 := box402 :: pos58
private noncomputable def neg60 := box402 :: neg49
private noncomputable def mask60 := fullMask 1 box402 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box402 ||| a) eq58
private noncomputable def box403 : List (Fin 29) := [2,5,9,16,20,24,26]
private noncomputable def box404 : List (Fin 29) := [2,5,9,15,19,23,27]
private noncomputable def box405 : List (Fin 29) := [3,5,10,13,18,22,27]
private noncomputable def box406 : List (Fin 29) := [5,6,8,16,18,23,25]
private noncomputable def box407 : List (Fin 29) := [4,7,11,15,16,21,24]
private noncomputable def box408 : List (Fin 29) := [3,6,12,16,17,22,24]
private noncomputable def box409 : List (Fin 29) := [2,6,10,15,18,21,27]
private noncomputable def box410 : List (Fin 29) := [3,6,10,13,17,21,27]
private noncomputable def box411 : List (Fin 29) := [3,6,11,13,16,24,26]
private noncomputable def box412 : List (Fin 29) := [3,6,12,15,16,23,25]
private noncomputable def box413 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def box414 : List (Fin 29) := [3,5,10,14,20,24,25]
private noncomputable def box415 : List (Fin 29) := [3,6,8,16,21,24,25]
private noncomputable def box416 : List (Fin 29) := [3,6,8,15,18,22,27]
private noncomputable def box417 : List (Fin 29) := [2,5,12,16,20,22,25]
private noncomputable def box418 : List (Fin 29) := [4,5,8,14,20,22,27]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(29,box403),(261,box404),(406,box405),(725,box20),(58,box406),(1102,box18),(1769,box402),(29,box407),(116,box408),(551,box409),(174,box410),(29,box411),(232,box412),(290,box340),(493,box413),(203,box414),(580,box415),(87,box416),(87,box417),(406,box418),(174,box182)] [(232,box6)] 1827
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box419 : List (Fin 29) := [1,5,9,13,19,22,25]
private noncomputable def pos62 := box419 :: pos60
private noncomputable def neg62 := box419 :: neg49
private noncomputable def mask62 := fullMask 1 box419 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box419 ||| a) eq60
private noncomputable def box420 : List (Fin 29) := [6,7,10,11,15,23,27]
private noncomputable def box421 : List (Fin 29) := [3,8,10,12,15,23,27]
private noncomputable def box422 : List (Fin 29) := [2,6,8,15,18,25,27]
private noncomputable def box423 : List (Fin 29) := [2,8,11,15,17,21,25]
private noncomputable def box424 : List (Fin 29) := [4,6,8,14,16,23,27]
private noncomputable def box425 : List (Fin 29) := [3,7,8,16,17,24,26]
private noncomputable def box426 : List (Fin 29) := [3,6,10,14,16,21,27]
private noncomputable def box427 : List (Fin 29) := [2,6,10,16,17,24,26]
private noncomputable def box428 : List (Fin 29) := [3,6,8,11,20,23,28]
private noncomputable def box429 : List (Fin 29) := [2,4,8,17,20,25,27]
private noncomputable def box430 : List (Fin 29) := [2,6,10,15,17,22,27]
private noncomputable def box431 : List (Fin 29) := [3,7,10,11,18,24,27]
private noncomputable def box432 : List (Fin 29) := [2,7,10,15,17,21,27]
private noncomputable def box433 : List (Fin 29) := [2,7,11,15,16,21,27]
private noncomputable def box434 : List (Fin 29) := [2,4,11,16,20,23,26]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(29,box20),(58,box420),(29,box421),(435,box18),(609,box419),(29,box422),(145,box423),(58,box424),(174,box425),(116,box426),(145,box340),(145,box427),(145,box428),(29,box429),(58,box430),(145,box431),(58,box432),(29,box433),(87,box434)] [] 609
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box435 : List (Fin 29) := [2,3,6,9,17,26,28]
private noncomputable def pos64 := box435 :: pos62
private noncomputable def neg64 := box435 :: neg49
private noncomputable def mask64 := fullMask 1 box435 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box435 ||| a) eq62
private noncomputable def box436 : List (Fin 29) := [1,8,12,14,18,22,27]
private noncomputable def box437 : List (Fin 29) := [1,8,12,16,20,22,25]
private noncomputable def box438 : List (Fin 29) := [4,5,9,14,17,21,27]
private noncomputable def box439 : List (Fin 29) := [1,4,10,18,22,25,27]
private noncomputable def box440 : List (Fin 29) := [5,8,10,11,17,22,25]
private noncomputable def box441 : List (Fin 29) := [5,8,10,11,16,20,27]
private noncomputable def box442 : List (Fin 29) := [5,8,10,13,16,21,23]
private noncomputable def box443 : List (Fin 29) := [5,8,10,12,15,21,25]
private noncomputable def box444 : List (Fin 29) := [1,10,11,16,20,21,26]
private noncomputable def box445 : List (Fin 29) := [4,8,10,13,15,21,25]
private noncomputable def box446 : List (Fin 29) := [1,8,11,15,20,21,27]
private noncomputable def box447 : List (Fin 29) := [3,5,10,15,18,20,27]
private noncomputable def box448 : List (Fin 29) := [1,9,13,16,18,22,25]
private noncomputable def box449 : List (Fin 29) := [3,5,11,16,17,22,25]
private noncomputable def box450 : List (Fin 29) := [4,5,11,13,18,22,25]
private noncomputable def box451 : List (Fin 29) := [5,7,10,13,16,20,25]
private noncomputable def box452 : List (Fin 29) := [4,5,11,14,18,21,25]
private noncomputable def box453 : List (Fin 29) := [4,7,11,16,18,20,22]
private noncomputable def box454 : List (Fin 29) := [1,5,11,16,20,24,27]
private noncomputable def box455 : List (Fin 29) := [4,5,10,15,18,20,26]
private noncomputable def box456 : List (Fin 29) := [1,8,13,16,17,21,27]
private noncomputable def box457 : List (Fin 29) := [4,6,10,15,16,21,25]
private noncomputable def box458 : List (Fin 29) := [1,6,13,16,18,22,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(957,box20),(5336,box435),(232,box436),(435,box437),(5336,box340),(290,box438),(928,box439),(145,box440),(348,box441),(957,box442),(290,box443),(174,box444),(1682,box445),(2001,box446),(638,box447),(667,box448),(319,box449),(1044,box450),(87,box451),(435,box452),(870,box453),(957,box454),(783,box455),(203,box456),(261,box457),(696,box458)] [] 6293
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box459 : List (Fin 29) := [4,7,9,11,15,17,26]
private noncomputable def pos66 := box459 :: pos64
private noncomputable def neg66 := box459 :: neg49
private noncomputable def mask66 := fullMask 1 box459 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box459 ||| a) eq64
private noncomputable def box460 : List (Fin 29) := [1,5,10,17,20,24,27]
private noncomputable def box461 : List (Fin 29) := [1,5,10,16,20,22,28]
private noncomputable def box462 : List (Fin 29) := [1,5,10,15,18,24,28]
private noncomputable def box463 : List (Fin 29) := [1,4,10,16,23,25,27]
private noncomputable def box464 : List (Fin 29) := [4,6,10,12,18,21,25]
private noncomputable def box465 : List (Fin 29) := [3,5,8,14,20,23,26]
private noncomputable def box466 : List (Fin 29) := [3,6,9,14,20,21,25]
private noncomputable def box467 : List (Fin 29) := [1,6,8,16,23,25,27]
private noncomputable def box468 : List (Fin 29) := [1,6,10,14,21,25,27]
private noncomputable def box469 : List (Fin 29) := [1,6,8,14,20,25,28]
private noncomputable def box470 : List (Fin 29) := [3,6,8,12,18,23,27]
private noncomputable def box471 : List (Fin 29) := [1,3,10,16,22,24,28]
private noncomputable def box472 : List (Fin 29) := [3,5,11,14,18,21,25]
private noncomputable def box473 : List (Fin 29) := [3,6,10,13,18,22,25]
private noncomputable def box474 : List (Fin 29) := [2,5,10,16,19,24,25]
private noncomputable def box475 : List (Fin 29) := [3,5,8,13,19,23,27]
private noncomputable def box476 : List (Fin 29) := [5,8,9,12,16,21,25]
private noncomputable def box477 : List (Fin 29) := [1,5,11,16,21,25,26]
private noncomputable def box478 : List (Fin 29) := [2,5,8,16,21,24,26]
private noncomputable def box479 : List (Fin 29) := [1,8,10,20,21,23,25]
private noncomputable def box480 : List (Fin 29) := [2,5,8,12,21,23,28]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(2813,box460),(232,box461),(261,box462),(6525,box20),(174,box463),(6235,box459),(1508,box464),(3103,box340),(406,box465),(1276,box466),(174,box467),(1276,box468),(261,box469),(2755,box470),(493,box471),(1595,box472),(667,box473),(58,box474),(725,box475),(406,box476),(87,box477),(1189,box478),(435,box479),(145,box480)] [] 7917
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box481 : List (Fin 29) := [1,6,9,15,20,24,27]
private noncomputable def box482 : List (Fin 29) := [1,6,9,16,20,23,27]
private noncomputable def box483 : List (Fin 29) := [1,5,8,15,23,25,27]
private noncomputable def box484 : List (Fin 29) := [1,3,8,16,21,25,28]
private noncomputable def box485 : List (Fin 29) := [3,5,9,13,17,24,26]
private noncomputable def box486 : List (Fin 29) := [1,4,11,15,18,26,27]
private noncomputable def box487 : List (Fin 29) := [3,5,10,11,17,25,27]
private noncomputable def box488 : List (Fin 29) := [2,6,9,15,18,21,26]
private noncomputable def box489 : List (Fin 29) := [1,8,11,16,17,21,26]
private noncomputable def box490 : List (Fin 29) := [3,4,8,14,18,23,27]
private noncomputable def box491 : List (Fin 29) := [2,6,10,13,16,22,27]
private noncomputable def box492 : List (Fin 29) := [3,6,9,12,16,22,27]
private noncomputable def box493 : List (Fin 29) := [2,5,10,14,17,21,27]
private noncomputable def box494 : List (Fin 29) := [3,5,10,12,16,23,27]
private noncomputable def box495 : List (Fin 29) := [2,5,8,13,20,23,27]
private noncomputable def box496 : List (Fin 29) := [1,7,11,16,19,22,25]
private noncomputable def box497 : List (Fin 29) := [4,5,7,11,17,24,28]
private noncomputable def box498 : List (Fin 29) := [3,5,8,10,19,24,28]
private noncomputable def box499 : List (Fin 29) := [3,8,10,13,15,21,25]
private noncomputable def box500 : List (Fin 29) := [1,7,10,15,20,23,26]
private noncomputable def box501 : List (Fin 29) := [4,7,10,13,15,22,24]
private noncomputable def box502 : List (Fin 29) := [2,4,9,15,20,23,26]
private noncomputable def box503 : List (Fin 29) := [1,6,11,15,20,22,26]
private noncomputable def box504 : List (Fin 29) := [3,6,9,15,17,21,25]
private noncomputable def box505 : List (Fin 29) := [3,6,9,13,18,22,25]
private noncomputable def box506 : List (Fin 29) := [4,6,9,13,17,21,25]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(1537,box20),(5336,box340),(5713,box18),(783,box481),(174,box482),(899,box483),(1218,box484),(522,box485),(174,box486),(3074,box487),(3596,box488),(4814,box489),(319,box490),(1972,box491),(1218,box492),(1218,box493),(319,box494),(2436,box495),(2871,box496),(1276,box497),(2842,box498),(58,box499),(1276,box500),(1827,box501),(1827,box502),(377,box503),(232,box504),(2784,box505),(1450,box506)] [] 12586
private theorem checked68 : leaf68.checkCount tally 6 376740 mask66 pos66 neg49 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq66 checked68
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg49 := SignCertificate.splitExcludes box459 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg49 := SignCertificate.splitExcludes box435 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg49 := SignCertificate.splitExcludes box419 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg49 := SignCertificate.splitExcludes box402 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg49 := SignCertificate.splitExcludes box386 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg49 := SignCertificate.splitExcludes box367 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg49 := SignCertificate.splitExcludes box357 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg49 := SignCertificate.splitExcludes box344 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.splitExcludes box341 (by decide) ok52 ok51
private noncomputable def box507 : List (Fin 29) := [1,5,8,13,16,21,26]
private noncomputable def pos69 := box507 :: pos49
private noncomputable def neg69 := box507 :: neg0
private noncomputable def mask69 := fullMask 1 box507 ||| mask49
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box507 ||| a) eq49
private noncomputable def box508 : List (Fin 29) := [2,7,8,18,20,23,27]
private noncomputable def box509 : List (Fin 29) := [3,7,10,11,19,24,27]
private noncomputable def box510 : List (Fin 29) := [3,9,10,12,21,24,25]
private noncomputable def box511 : List (Fin 29) := [4,6,10,17,18,21,25]
private noncomputable def box512 : List (Fin 29) := [3,7,9,14,22,23,25]
private noncomputable def box513 : List (Fin 29) := [3,7,10,14,19,22,25]
private noncomputable def box514 : List (Fin 29) := [3,6,9,18,19,24,25]
private noncomputable def box515 : List (Fin 29) := [3,7,9,16,19,23,25]
private noncomputable def box516 : List (Fin 29) := [2,6,11,17,21,23,25]
private noncomputable def box517 : List (Fin 29) := [2,9,11,17,21,23,24]
private noncomputable def box518 : List (Fin 29) := [5,9,10,11,20,24,25]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(203,box20),(29,box508),(3915,box507),(1334,box509),(203,box510),(116,box511),(2436,box18),(348,box512),(812,box513),(116,box514),(116,box515),(754,box516),(377,box517),(174,box518)] [] 2639
private theorem checked70 : leaf70.checkCount tally 6 376740 mask49 pos49 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos49 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq49 checked70
private noncomputable def box519 : List (Fin 29) := [3,5,7,9,16,20,26]
private noncomputable def pos71 := box519 :: pos69
private noncomputable def neg71 := box519 :: neg0
private noncomputable def mask71 := fullMask 1 box519 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box519 ||| a) eq69
private noncomputable def box520 : List (Fin 29) := [2,6,13,16,19,23,25]
private noncomputable def box521 : List (Fin 29) := [1,11,13,17,20,24,25]
private noncomputable def box522 : List (Fin 29) := [1,9,12,18,23,24,25]
private noncomputable def box523 : List (Fin 29) := [6,8,11,12,18,22,24]
private noncomputable def box524 : List (Fin 29) := [1,9,12,17,18,23,27]
private noncomputable def box525 : List (Fin 29) := [1,8,11,15,19,25,27]
private noncomputable def box526 : List (Fin 29) := [1,11,14,18,19,24,25]
private noncomputable def box527 : List (Fin 29) := [1,8,11,14,22,24,27]
private noncomputable def box528 : List (Fin 29) := [2,6,11,14,17,24,27]
private noncomputable def box529 : List (Fin 29) := [4,6,11,14,17,22,25]
private noncomputable def box530 : List (Fin 29) := [4,9,11,12,18,21,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(29,box520),(348,box20),(609,box519),(29,box521),(116,box522),(58,box523),(29,box524),(116,box18),(58,box525),(29,box526),(145,box527),(29,box528),(87,box529),(58,box530)] [(58,box0)] 406
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box531 : List (Fin 29) := [1,4,7,11,20,24,26]
private noncomputable def pos73 := box531 :: pos71
private noncomputable def neg73 := box531 :: neg0
private noncomputable def mask73 := fullMask 1 box531 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box531 ||| a) eq71
private noncomputable def box532 : List (Fin 29) := [2,6,12,13,18,23,27]
private noncomputable def box533 : List (Fin 29) := [3,7,9,15,17,21,27]
private noncomputable def box534 : List (Fin 29) := [6,8,10,15,17,22,23]
private noncomputable def box535 : List (Fin 29) := [5,7,10,12,16,21,27]
private noncomputable def box536 : List (Fin 29) := [5,9,10,14,16,18,27]
private noncomputable def box537 : List (Fin 29) := [3,6,10,14,16,23,27]
private noncomputable def box538 : List (Fin 29) := [3,6,9,14,17,23,27]
private noncomputable def box539 : List (Fin 29) := [3,8,10,15,17,22,25]
private noncomputable def box540 : List (Fin 29) := [3,6,10,16,18,23,25]
private noncomputable def box541 : List (Fin 29) := [5,8,10,16,17,19,25]
private noncomputable def box542 : List (Fin 29) := [5,8,10,12,18,21,25]
private noncomputable def box543 : List (Fin 29) := [3,9,12,15,16,21,25]
private noncomputable def box544 : List (Fin 29) := [5,8,9,13,18,21,25]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(87,box532),(319,box20),(406,box531),(29,box533),(58,box534),(29,box535),(87,box18),(29,box536),(29,box537),(203,box538),(29,box539),(29,box540),(87,box541),(116,box542),(87,box543),(58,box544)] [] 406
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box545 : List (Fin 29) := [2,3,8,10,12,16,28]
private noncomputable def pos75 := box545 :: pos73
private noncomputable def neg75 := box545 :: neg0
private noncomputable def mask75 : Nat := unionDigits% 29 1 1 seedMask [0,5,10,15,21,25,26] [3,7,8,10,14,19,22] [1,3,6,12,16,24,27] [0,7,12,14,19,23,24] [1,5,8,13,16,21,26] [3,5,7,9,16,20,26] [1,4,7,11,20,24,26] [2,3,8,10,12,16,28]
private theorem cached75 : fullMask 1 box545 ||| mask73 = mask75 := by decide +kernel
private theorem eq75 : fullUnion 1 pos75 = mask75 := (congrArg (fun a => fullMask 1 box545 ||| a) eq73).trans cached75
private noncomputable def box546 : List (Fin 29) := [4,7,9,15,19,22,24]
private noncomputable def box547 : List (Fin 29) := [1,6,13,15,20,24,27]
private noncomputable def box548 : List (Fin 29) := [4,7,11,13,18,20,25]
private noncomputable def box549 : List (Fin 29) := [6,7,11,13,19,20,24]
private noncomputable def box550 : List (Fin 29) := [1,9,14,18,21,22,25]
private noncomputable def box551 : List (Fin 29) := [4,8,9,11,18,22,27]
private noncomputable def box552 : List (Fin 29) := [4,6,9,14,19,22,25]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(87,box546),(87,box547),(203,box545),(203,box19),(58,box548),(29,box549),(29,box550),(29,box551),(29,box552),(87,box86)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box553 : List (Fin 29) := [1,3,9,15,19,22,25]
private noncomputable def pos77 := box553 :: pos75
private noncomputable def neg77 := box553 :: neg0
private noncomputable def mask77 := fullMask 1 box553 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box553 ||| a) eq75
private noncomputable def box554 : List (Fin 29) := [2,6,8,17,20,23,27]
private noncomputable def box555 : List (Fin 29) := [5,7,11,13,17,21,24]
private noncomputable def box556 : List (Fin 29) := [6,8,10,11,16,23,26]
private noncomputable def box557 : List (Fin 29) := [5,6,8,11,20,24,27]
private noncomputable def box558 : List (Fin 29) := [2,7,11,14,17,24,26]
private noncomputable def box559 : List (Fin 29) := [5,7,10,11,17,23,26]
private noncomputable def box560 : List (Fin 29) := [2,8,10,13,17,23,27]
private noncomputable def box561 : List (Fin 29) := [5,7,10,13,16,20,26]
private noncomputable def box562 : List (Fin 29) := [2,6,10,15,17,23,27]
private noncomputable def box563 : List (Fin 29) := [4,6,8,12,18,24,27]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(29,box554),(58,box20),(203,box553),(145,box18),(29,box555),(29,box556),(58,box557),(58,box558),(29,box559),(29,box560),(87,box561),(29,box562),(58,box563)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box564 : List (Fin 29) := [3,5,9,11,17,18,23]
private noncomputable def pos79 := box564 :: pos77
private noncomputable def neg79 := box564 :: neg0
private noncomputable def mask79 := fullMask 1 box564 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box564 ||| a) eq77
private noncomputable def box565 : List (Fin 29) := [1,6,10,15,23,25,27]
private noncomputable def box566 : List (Fin 29) := [4,6,8,13,16,25,27]
private noncomputable def box567 : List (Fin 29) := [4,6,7,14,22,25,26]
private noncomputable def box568 : List (Fin 29) := [1,7,12,16,21,24,26]
private noncomputable def box569 : List (Fin 29) := [5,7,8,10,20,25,27]
private noncomputable def box570 : List (Fin 29) := [2,7,8,13,20,25,27]
private noncomputable def box571 : List (Fin 29) := [1,8,10,14,20,26,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(174,box20),(261,box564),(29,box565),(58,box566),(29,box567),(29,box18),(116,box568),(29,box569),(29,box570),(58,box571),(29,box413)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box572 : List (Fin 29) := [1,6,9,11,17,21,27]
private noncomputable def pos81 := box572 :: pos79
private noncomputable def neg81 := box572 :: neg0
private noncomputable def mask81 := fullMask 1 box572 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box572 ||| a) eq79
private noncomputable def box573 : List (Fin 29) := [2,5,11,15,19,24,26]
private noncomputable def box574 : List (Fin 29) := [4,7,9,12,16,24,26]
private noncomputable def box575 : List (Fin 29) := [3,5,8,16,20,25,26]
private noncomputable def box576 : List (Fin 29) := [3,5,10,15,21,24,25]
private noncomputable def box577 : List (Fin 29) := [4,7,8,14,19,23,25]
private noncomputable def box578 : List (Fin 29) := [3,7,10,13,18,23,25]
private noncomputable def box579 : List (Fin 29) := [4,8,10,14,16,22,24]
private noncomputable def box580 : List (Fin 29) := [4,5,10,13,20,22,26]
private noncomputable def box581 : List (Fin 29) := [2,5,10,16,20,24,26]
private noncomputable def box582 : List (Fin 29) := [3,5,8,17,22,23,26]
private noncomputable def box583 : List (Fin 29) := [5,7,8,14,16,23,26]
private noncomputable def box584 : List (Fin 29) := [3,7,12,14,18,22,24]
private noncomputable def box585 : List (Fin 29) := [3,8,12,15,16,23,24]
private noncomputable def box586 : List (Fin 29) := [4,8,11,12,18,22,24]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(87,box573),(348,box20),(261,box18),(58,box574),(609,box572),(145,box575),(58,box576),(174,box577),(232,box578),(58,box579),(29,box580),(174,box581),(29,box582),(87,box583),(58,box584),(87,box585),(29,box586)] [] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box587 : List (Fin 29) := [3,5,8,10,15,23,25]
private noncomputable def pos83 := box587 :: pos81
private noncomputable def neg83 := box587 :: neg0
private noncomputable def mask83 := fullMask 1 box587 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box587 ||| a) eq81
private noncomputable def box588 : List (Fin 29) := [2,5,9,16,18,24,27]
private noncomputable def box589 : List (Fin 29) := [1,7,13,14,19,24,27]
private noncomputable def box590 : List (Fin 29) := [2,7,11,17,20,22,24]
private noncomputable def box591 : List (Fin 29) := [6,7,11,12,17,21,24]
private noncomputable def box592 : List (Fin 29) := [2,7,11,12,17,24,27]
private noncomputable def box593 : List (Fin 29) := [2,5,11,14,19,22,27]
private noncomputable def box594 : List (Fin 29) := [1,9,13,17,19,21,26]
private noncomputable def box595 : List (Fin 29) := [1,7,11,17,21,22,27]
private noncomputable def box596 : List (Fin 29) := [1,7,12,16,20,22,27]
private noncomputable def box597 : List (Fin 29) := [2,7,9,14,19,24,26]
private noncomputable def box598 : List (Fin 29) := [4,6,9,13,18,21,26]
private noncomputable def box599 : List (Fin 29) := [5,6,9,13,17,21,26]
private noncomputable def box600 : List (Fin 29) := [1,6,12,16,20,23,27]
private noncomputable def box601 : List (Fin 29) := [2,7,11,15,18,21,26]
private noncomputable def box602 : List (Fin 29) := [1,6,13,16,21,24,26]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(145,box588),(435,box20),(1508,box587),(783,box18),(87,box589),(87,box590),(87,box591),(87,box592),(145,box593),(348,box594),(406,box595),(145,box596),(203,box597),(174,box598),(58,box599),(203,box600),(116,box601),(29,box602)] [] 1218
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box603 : List (Fin 29) := [4,6,8,11,14,17,25]
private noncomputable def pos85 := box603 :: pos83
private noncomputable def neg85 := box603 :: neg0
private noncomputable def mask85 := fullMask 1 box603 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box603 ||| a) eq83
private noncomputable def box604 : List (Fin 29) := [3,7,10,15,19,21,24]
private noncomputable def box605 : List (Fin 29) := [1,3,12,18,20,24,28]
private noncomputable def box606 : List (Fin 29) := [1,3,12,20,22,25,27]
private noncomputable def box607 : List (Fin 29) := [5,9,10,12,16,21,24]
private noncomputable def box608 : List (Fin 29) := [1,5,11,17,22,23,27]
private noncomputable def box609 : List (Fin 29) := [1,9,10,15,20,23,27]
private noncomputable def box610 : List (Fin 29) := [3,7,9,12,19,21,27]
private noncomputable def box611 : List (Fin 29) := [2,7,10,12,21,24,26]
private noncomputable def box612 : List (Fin 29) := [1,7,9,18,20,24,27]
private noncomputable def box613 : List (Fin 29) := [2,5,9,17,21,23,26]
private noncomputable def box614 : List (Fin 29) := [3,5,9,17,18,23,26]
private noncomputable def box615 : List (Fin 29) := [3,5,10,13,20,23,26]
private noncomputable def box616 : List (Fin 29) := [1,7,10,15,21,24,27]
private noncomputable def box617 : List (Fin 29) := [1,7,9,16,22,24,27]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(319,box20),(464,box603),(116,box604),(29,box605),(116,box606),(58,box607),(29,box608),(58,box609),(58,box18),(29,box610),(29,box611),(29,box612),(29,box19),(58,box613),(58,box614),(58,box615),(87,box616),(58,box617)] [] 406
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box618 : List (Fin 29) := [1,5,8,11,20,25,27]
private noncomputable def pos87 := box618 :: pos85
private noncomputable def neg87 := box618 :: neg0
private noncomputable def mask87 := fullMask 1 box618 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box618 ||| a) eq85
private noncomputable def box619 : List (Fin 29) := [6,9,10,12,16,20,24]
private noncomputable def box620 : List (Fin 29) := [4,6,10,15,17,19,26]
private noncomputable def box621 : List (Fin 29) := [4,7,9,16,17,21,24]
private noncomputable def box622 : List (Fin 29) := [3,6,10,14,16,23,26]
private noncomputable def box623 : List (Fin 29) := [3,7,9,13,17,22,26]
private noncomputable def box624 : List (Fin 29) := [3,6,9,14,17,23,26]
private noncomputable def box625 : List (Fin 29) := [3,7,10,13,18,23,24]
private noncomputable def box626 : List (Fin 29) := [2,7,12,16,18,21,24]
private noncomputable def box627 : List (Fin 29) := [2,9,12,15,19,21,23]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(116,box20),(203,box618),(29,box619),(58,box620),(58,box621),(58,box622),(29,box623),(58,box624),(87,box18),(58,box625),(58,box626),(29,box627)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box628 : List (Fin 29) := [1,6,11,14,18,21,25]
private noncomputable def pos89 := box628 :: pos87
private noncomputable def neg89 := box628 :: neg0
private noncomputable def mask89 := fullMask 1 box628 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box628 ||| a) eq87
private noncomputable def box629 : List (Fin 29) := [1,5,10,16,22,24,27]
private noncomputable def box630 : List (Fin 29) := [3,8,10,13,16,20,25]
private noncomputable def box631 : List (Fin 29) := [3,8,9,12,16,23,26]
private noncomputable def box632 : List (Fin 29) := [5,7,8,10,20,22,27]
private noncomputable def box633 : List (Fin 29) := [2,5,10,13,17,24,27]
private noncomputable def box634 : List (Fin 29) := [3,6,8,10,23,25,27]
private noncomputable def box635 : List (Fin 29) := [3,7,9,12,15,23,27]
private noncomputable def box636 : List (Fin 29) := [3,4,7,16,19,24,27]
private noncomputable def box637 : List (Fin 29) := [4,7,9,12,17,20,26]
private noncomputable def box638 : List (Fin 29) := [4,5,9,13,17,23,26]
private noncomputable def box639 : List (Fin 29) := [3,4,9,16,17,23,27]
private noncomputable def box640 : List (Fin 29) := [4,7,9,11,17,23,26]
private noncomputable def box641 : List (Fin 29) := [5,7,9,12,16,21,25]
private noncomputable def box642 : List (Fin 29) := [2,4,9,16,21,24,26]
private noncomputable def box643 : List (Fin 29) := [2,5,9,17,20,24,25]
private noncomputable def box644 : List (Fin 29) := [4,8,9,10,19,24,26]
private noncomputable def box645 : List (Fin 29) := [3,5,8,15,19,23,26]
private noncomputable def box646 : List (Fin 29) := [2,8,10,15,17,23,24]
private noncomputable def box647 : List (Fin 29) := [5,7,10,12,16,21,24]
private noncomputable def box648 : List (Fin 29) := [3,5,8,12,21,23,27]
private noncomputable def box649 : List (Fin 29) := [3,6,8,12,17,24,27]
private noncomputable def box650 : List (Fin 29) := [1,7,10,16,20,24,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(406,box629),(1972,box18),(5394,box628),(348,box630),(1624,box631),(1566,box632),(1218,box633),(406,box634),(174,box635),(4930,box20),(580,box636),(551,box637),(406,box638),(1392,box639),(1508,box640),(145,box641),(29,box642),(609,box643),(464,box644),(1218,box645),(116,box646),(1276,box647),(58,box648),(1102,box649),(1102,box650)] [] 6902
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box651 : List (Fin 29) := [1,9,10,16,18,23,26]
private noncomputable def box652 : List (Fin 29) := [3,5,8,11,19,24,27]
private noncomputable def box653 : List (Fin 29) := [2,7,9,14,16,22,26]
private noncomputable def box654 : List (Fin 29) := [2,6,10,16,17,22,25]
private noncomputable def box655 : List (Fin 29) := [2,8,9,14,17,20,26]
private noncomputable def box656 : List (Fin 29) := [3,6,8,15,17,23,25]
private noncomputable def box657 : List (Fin 29) := [3,6,7,14,21,23,25]
private noncomputable def box658 : List (Fin 29) := [3,6,7,15,19,23,25]
private noncomputable def box659 : List (Fin 29) := [5,6,8,11,18,22,26]
private noncomputable def box660 : List (Fin 29) := [2,5,9,13,17,23,27]
private noncomputable def box661 : List (Fin 29) := [5,6,9,11,17,21,26]
private noncomputable def box662 : List (Fin 29) := [2,5,11,13,17,23,26]
private noncomputable def box663 : List (Fin 29) := [1,3,11,16,23,24,27]
private noncomputable def box664 : List (Fin 29) := [1,8,11,16,19,23,25]
private noncomputable def box665 : List (Fin 29) := [1,6,11,15,19,23,27]
private noncomputable def box666 : List (Fin 29) := [3,7,10,13,15,21,25]
private noncomputable def box667 : List (Fin 29) := [1,7,10,17,21,22,26]
private noncomputable def box668 : List (Fin 29) := [2,6,9,12,16,24,27]
private noncomputable def box669 : List (Fin 29) := [1,5,7,20,22,24,27]
private noncomputable def box670 : List (Fin 29) := [4,7,10,12,16,20,24]
private noncomputable def box671 : List (Fin 29) := [1,4,8,19,22,24,27]
private noncomputable def box672 : List (Fin 29) := [5,6,10,12,16,21,24]
private noncomputable def box673 : List (Fin 29) := [1,6,8,16,22,24,27]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(319,box651),(1624,box18),(377,box652),(290,box653),(203,box654),(290,box655),(261,box656),(29,box657),(203,box658),(290,box659),(435,box660),(609,box661),(116,box662),(290,box663),(464,box664),(87,box665),(1073,box666),(319,box667),(609,box20),(290,box668),(203,box669),(116,box670),(493,box671),(203,box672),(58,box673)] [] 2233
private theorem checked91 : leaf91.checkCount tally 6 376740 mask89 pos89 neg0 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq89 checked91
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box628 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box618 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box603 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box587 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box572 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box564 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box553 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box545 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box531 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box519 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box507 (by decide) ok71 ok70
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box340 (by decide) ok69 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box327 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box320 (by decide) ok47 ok46
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box21 (by decide) ok45 ok2
private noncomputable def box674 : List (Fin 29) := [0,5,10,13,18,24,28]
private noncomputable def pos92 := box674 :: pos0
private noncomputable def neg92 := box674 :: seedNeg
private noncomputable def mask92 := fullMask 1 box674 ||| mask0
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box674 ||| a) eq0
private noncomputable def box675 : List (Fin 29) := [1,8,10,11,15,19,23]
private noncomputable def pos94 := box675 :: pos92
private noncomputable def neg94 := box675 :: seedNeg
private noncomputable def mask94 := fullMask 1 box675 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box675 ||| a) eq92
private noncomputable def box676 : List (Fin 29) := [2,5,9,18,22,25,26]
private noncomputable def box677 : List (Fin 29) := [3,5,7,16,21,25,27]
private noncomputable def box678 : List (Fin 29) := [5,6,9,13,17,24,26]
private noncomputable def box679 : List (Fin 29) := [2,6,9,13,17,26,28]
private noncomputable def box680 : List (Fin 29) := [4,6,9,13,17,25,26]
private noncomputable def box681 : List (Fin 29) := [2,6,11,17,20,22,26]
private noncomputable def box682 : List (Fin 29) := [2,6,9,13,22,24,27]
private noncomputable def box683 : List (Fin 29) := [2,6,9,15,17,24,28]
private noncomputable def box684 : List (Fin 29) := [2,6,7,15,22,24,28]
private noncomputable def box685 : List (Fin 29) := [3,7,9,15,17,24,26]
private noncomputable def box686 : List (Fin 29) := [3,6,9,14,18,25,26]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(928,box18),(1189,box675),(87,box676),(261,box19),(725,box677),(58,box678),(29,box679),(87,box680),(203,box681),(348,box682),(58,box683),(116,box684),(174,box685),(116,box686)] [(58,box6),(116,box674)] 1015
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box687 : List (Fin 29) := [1,3,5,8,21,25,27]
private noncomputable def pos96 := box687 :: pos94
private noncomputable def neg96 := box687 :: seedNeg
private noncomputable def mask96 := fullMask 1 box687 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box687 ||| a) eq94
private noncomputable def box688 : List (Fin 29) := [2,9,13,16,17,21,26]
private noncomputable def box689 : List (Fin 29) := [6,10,11,16,17,19,24]
private noncomputable def box690 : List (Fin 29) := [6,9,11,13,16,22,24]
private noncomputable def box691 : List (Fin 29) := [6,7,12,13,17,23,24]
private noncomputable def box692 : List (Fin 29) := [2,7,10,15,19,23,26]
private noncomputable def box693 : List (Fin 29) := [6,9,11,14,17,22,23]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(203,box687),(203,box18),(58,box688),(58,box689),(116,box690),(29,box691),(145,box692),(29,box693)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box694 : List (Fin 29) := [1,4,8,14,17,21,25]
private noncomputable def pos98 := box694 :: pos96
private noncomputable def neg98 := box694 :: seedNeg
private noncomputable def mask98 := fullMask 1 box694 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box694 ||| a) eq96
private noncomputable def box695 : List (Fin 29) := [3,7,10,11,20,23,27]
private noncomputable def box696 : List (Fin 29) := [3,7,10,12,16,24,27]
private noncomputable def box697 : List (Fin 29) := [2,7,11,15,16,24,27]
private noncomputable def box698 : List (Fin 29) := [2,6,10,13,21,23,27]
private noncomputable def box699 : List (Fin 29) := [5,7,10,13,19,23,24]
private noncomputable def box700 : List (Fin 29) := [2,7,11,13,18,23,27]
private noncomputable def box701 : List (Fin 29) := [3,8,9,11,19,24,27]
private noncomputable def box702 : List (Fin 29) := [3,6,10,13,18,24,26]
private noncomputable def box703 : List (Fin 29) := [5,9,11,13,16,23,24]
private noncomputable def box704 : List (Fin 29) := [2,8,10,13,20,24,26]
private noncomputable def box705 : List (Fin 29) := [3,7,10,11,16,24,28]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(2697,box18),(5713,box694),(696,box695),(957,box696),(232,box163),(29,box697),(580,box698),(116,box682),(174,box699),(609,box700),(435,box701),(957,box19),(377,box702),(348,box703),(261,box704),(957,box705)] [] 3654
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box706 : List (Fin 29) := [0,6,14,16,17,23,25]
private noncomputable def pos100 := box706 :: pos98
private noncomputable def neg100 := box706 :: seedNeg
private noncomputable def mask100 := fullMask 1 box706 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box706 ||| a) eq98
private noncomputable def box707 : List (Fin 29) := [2,4,7,9,13,19,28]
private noncomputable def pos101 := box707 :: pos98
private noncomputable def neg101 := box707 :: neg100
private noncomputable def mask101 := fullMask 1 box707 ||| mask98
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box707 ||| a) eq98
private noncomputable def box708 : List (Fin 29) := [1,10,12,18,21,22,26]
private noncomputable def box709 : List (Fin 29) := [1,5,12,18,21,24,27]
private noncomputable def box710 : List (Fin 29) := [1,10,11,15,20,23,27]
private noncomputable def box711 : List (Fin 29) := [1,7,11,15,21,24,27]
private noncomputable def box712 : List (Fin 29) := [3,7,11,12,18,21,27]
private noncomputable def box713 : List (Fin 29) := [3,7,10,12,19,21,27]
private noncomputable def box714 : List (Fin 29) := [5,8,11,12,19,22,24]
private noncomputable def box715 : List (Fin 29) := [3,10,11,15,18,21,24]
private noncomputable def box716 : List (Fin 29) := [3,5,11,15,19,22,26]
private noncomputable def box717 : List (Fin 29) := [1,9,11,17,20,24,26]
private noncomputable def box718 : List (Fin 29) := [3,5,10,12,19,24,27]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(1479,box707),(1015,box706),(377,box708),(145,box709),(232,box710),(203,box711),(261,box712),(29,box713),(58,box714),(87,box715),(116,box716),(464,box19),(58,box717),(145,box718)] [(377,box674),(87,box20)] 1015
private theorem checked102 : leaf102.checkCount tally 6 376740 mask98 pos98 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos98 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq98 checked102
private noncomputable def box719 : List (Fin 29) := [3,5,8,9,13,23,25]
private noncomputable def pos103 := box719 :: pos101
private noncomputable def neg103 := box719 :: neg100
private noncomputable def mask103 := fullMask 1 box719 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box719 ||| a) eq101
private noncomputable def box720 : List (Fin 29) := [1,6,14,15,21,22,28]
private noncomputable def box721 : List (Fin 29) := [2,7,11,16,19,21,26]
private noncomputable def box722 : List (Fin 29) := [2,9,12,17,19,22,24]
private noncomputable def box723 : List (Fin 29) := [6,10,11,16,18,21,22]
private noncomputable def box724 : List (Fin 29) := [1,6,10,19,21,24,27]
private noncomputable def box725 : List (Fin 29) := [2,7,10,14,19,22,27]
private noncomputable def box726 : List (Fin 29) := [1,7,10,17,21,24,27]
private noncomputable def box727 : List (Fin 29) := [1,6,11,17,22,23,27]
private noncomputable def box728 : List (Fin 29) := [2,6,11,13,21,22,27]
private noncomputable def box729 : List (Fin 29) := [1,9,11,16,21,22,27]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(58,box720),(1160,box18),(1305,box719),(609,box721),(87,box722),(87,box723),(522,box706),(87,box724),(464,box725),(145,box726),(290,box727),(58,box728),(174,box729)] [] 1218
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box730 : List (Fin 29) := [1,3,9,13,19,23,24]
private noncomputable def pos105 := box730 :: pos103
private noncomputable def neg105 := box730 :: neg100
private noncomputable def mask105 : Nat := unionDigits% 29 1 1 seedMask [0,2,13,15,19,22,28] [0,5,10,13,18,24,28] [1,8,10,11,15,19,23] [1,3,5,8,21,25,27] [1,4,8,14,17,21,25] [2,4,7,9,13,19,28] [3,5,8,9,13,23,25] [1,3,9,13,19,23,24]
private theorem cached105 : fullMask 1 box730 ||| mask103 = mask105 := by decide +kernel
private theorem eq105 : fullUnion 1 pos105 = mask105 := (congrArg (fun a => fullMask 1 box730 ||| a) eq103).trans cached105
private noncomputable def box731 : List (Fin 29) := [4,6,7,15,21,22,27]
private noncomputable def box732 : List (Fin 29) := [5,7,11,12,16,21,26]
private noncomputable def box733 : List (Fin 29) := [5,7,9,11,20,22,26]
private noncomputable def box734 : List (Fin 29) := [2,8,10,16,19,21,26]
private noncomputable def box735 : List (Fin 29) := [5,7,8,11,17,25,27]
private noncomputable def box736 : List (Fin 29) := [2,7,8,16,22,24,26]
private noncomputable def box737 : List (Fin 29) := [2,6,11,16,18,21,27]
private noncomputable def box738 : List (Fin 29) := [4,6,11,13,16,22,26]
private noncomputable def box739 : List (Fin 29) := [5,7,9,14,16,21,26]
private noncomputable def box740 : List (Fin 29) := [2,6,7,15,22,26,27]
private noncomputable def box741 : List (Fin 29) := [2,5,8,15,20,26,27]
private noncomputable def box742 : List (Fin 29) := [2,6,10,14,17,22,28]
private noncomputable def box743 : List (Fin 29) := [2,7,11,14,17,22,27]
private noncomputable def box744 : List (Fin 29) := [4,7,9,12,16,22,27]
private noncomputable def box745 : List (Fin 29) := [4,8,10,15,16,21,25]
private noncomputable def box746 : List (Fin 29) := [5,8,10,12,15,22,26]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(2871,box18),(3973,box730),(551,box731),(116,box732),(609,box733),(870,box734),(1595,box735),(203,box736),(986,box706),(986,box737),(261,box738),(377,box739),(87,box740),(319,box741),(986,box742),(290,box743),(29,box744),(29,box745),(841,box746)] [] 3857
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box747 : List (Fin 29) := [2,5,6,13,16,21,25]
private noncomputable def pos107 := box747 :: pos105
private noncomputable def neg107 := box747 :: neg100
private noncomputable def mask107 := fullMask 1 box747 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box747 ||| a) eq105
private noncomputable def box748 : List (Fin 29) := [3,7,8,18,20,24,25]
private noncomputable def box749 : List (Fin 29) := [1,9,11,16,21,23,26]
private noncomputable def box750 : List (Fin 29) := [4,9,10,11,17,23,26]
private noncomputable def box751 : List (Fin 29) := [5,8,9,10,19,23,27]
private noncomputable def box752 : List (Fin 29) := [1,8,10,15,21,24,27]
private noncomputable def box753 : List (Fin 29) := [1,7,10,15,22,24,27]
private noncomputable def box754 : List (Fin 29) := [1,9,11,14,19,24,27]
private noncomputable def box755 : List (Fin 29) := [1,7,10,17,18,24,28]
private noncomputable def box756 : List (Fin 29) := [3,8,9,11,19,23,27]
private noncomputable def box757 : List (Fin 29) := [3,8,10,15,19,22,24]
private noncomputable def box758 : List (Fin 29) := [3,8,10,11,20,24,26]
private noncomputable def box759 : List (Fin 29) := [3,8,9,12,19,23,26]
private noncomputable def box760 : List (Fin 29) := [1,9,10,17,18,26,27]
private noncomputable def box761 : List (Fin 29) := [1,8,12,18,19,23,26]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(3016,box18),(29,box748),(696,box749),(435,box750),(4321,box747),(58,box751),(580,box752),(754,box753),(609,box754),(435,box755),(1305,box756),(638,box757),(406,box758),(203,box759),(145,box760),(232,box761),(435,box706)] [] 3451
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box762 : List (Fin 29) := [3,5,9,12,15,17,21]
private noncomputable def pos109 := box762 :: pos107
private noncomputable def neg109 := box762 :: neg100
private noncomputable def mask109 := fullMask 1 box762 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box762 ||| a) eq107
private noncomputable def box763 : List (Fin 29) := [1,6,11,18,21,24,26]
private noncomputable def box764 : List (Fin 29) := [2,8,10,16,21,22,25]
private noncomputable def box765 : List (Fin 29) := [4,7,9,11,19,23,26]
private noncomputable def box766 : List (Fin 29) := [1,7,10,16,20,24,27]
private noncomputable def box767 : List (Fin 29) := [1,4,10,20,22,26,27]
private noncomputable def box768 : List (Fin 29) := [2,6,8,13,22,25,27]
private noncomputable def box769 : List (Fin 29) := [2,7,8,13,22,24,27]
private noncomputable def box770 : List (Fin 29) := [1,8,11,13,20,25,27]
private noncomputable def box771 : List (Fin 29) := [2,6,10,11,22,26,27]
private noncomputable def box772 : List (Fin 29) := [2,7,10,11,19,24,28]
private noncomputable def box773 : List (Fin 29) := [1,4,8,19,23,25,28]
private noncomputable def box774 : List (Fin 29) := [2,7,8,16,21,25,26]
private noncomputable def box775 : List (Fin 29) := [2,8,11,13,18,23,26]
private noncomputable def box776 : List (Fin 29) := [1,7,11,18,19,25,26]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(232,box763),(551,box18),(1015,box762),(29,box764),(145,box765),(377,box766),(29,box767),(58,box768),(232,box769),(58,box770),(261,box771),(174,box772),(290,box773),(464,box706),(145,box774),(116,box775),(29,box776)] [] 1015
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box777 : List (Fin 29) := [1,5,8,11,16,24,27]
private noncomputable def pos111 := box777 :: pos109
private noncomputable def neg111 := box777 :: neg100
private noncomputable def mask111 := fullMask 1 box777 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box777 ||| a) eq109
private noncomputable def box778 : List (Fin 29) := [3,8,12,15,19,22,23]
private noncomputable def box779 : List (Fin 29) := [3,9,13,15,18,21,23]
private noncomputable def box780 : List (Fin 29) := [3,7,13,16,19,22,23]
private noncomputable def box781 : List (Fin 29) := [3,6,10,15,17,22,26]
private noncomputable def box782 : List (Fin 29) := [2,6,11,13,21,23,26]
private noncomputable def box783 : List (Fin 29) := [3,6,9,17,21,22,25]
private noncomputable def box784 : List (Fin 29) := [2,9,10,14,21,23,25]
private noncomputable def box785 : List (Fin 29) := [2,7,9,15,20,23,26]
private noncomputable def box786 : List (Fin 29) := [2,6,10,17,18,23,26]
private noncomputable def box787 : List (Fin 29) := [3,7,10,13,18,21,26]
private noncomputable def box788 : List (Fin 29) := [2,7,10,18,20,22,25]
private noncomputable def box789 : List (Fin 29) := [4,7,9,13,19,22,25]
private noncomputable def box790 : List (Fin 29) := [2,7,12,14,19,23,25]
private noncomputable def box791 : List (Fin 29) := [2,6,9,13,19,22,28]
private noncomputable def box792 : List (Fin 29) := [2,7,13,15,18,22,25]
private noncomputable def box793 : List (Fin 29) := [3,6,10,13,18,23,26]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(4872,box18),(5916,box777),(116,box778),(348,box779),(348,box780),(1421,box781),(203,box782),(986,box783),(1392,box784),(1218,box785),(377,box786),(2088,box787),(261,box788),(812,box789),(261,box790),(1044,box791),(1276,box706),(696,box792),(377,box793)] [(232,box6),(232,box674)] 5684
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box794 : List (Fin 29) := [2,3,9,12,15,19,27]
private noncomputable def pos113 := box794 :: pos111
private noncomputable def neg113 := box794 :: neg100
private noncomputable def mask113 := fullMask 1 box794 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box794 ||| a) eq111
private noncomputable def box795 : List (Fin 29) := [1,6,10,19,22,24,26]
private noncomputable def box796 : List (Fin 29) := [1,6,11,13,20,24,28]
private noncomputable def box797 : List (Fin 29) := [4,6,8,11,18,22,28]
private noncomputable def box798 : List (Fin 29) := [5,7,10,11,19,22,25]
private noncomputable def box799 : List (Fin 29) := [5,8,11,14,18,21,22]
private noncomputable def box800 : List (Fin 29) := [5,7,8,16,20,22,24]
private noncomputable def box801 : List (Fin 29) := [4,7,8,11,18,21,28]
private noncomputable def box802 : List (Fin 29) := [4,7,8,11,21,24,26]
private noncomputable def box803 : List (Fin 29) := [4,7,10,13,18,22,24]
private noncomputable def box804 : List (Fin 29) := [1,5,10,17,21,23,28]
private noncomputable def box805 : List (Fin 29) := [1,5,8,17,21,25,28]
private noncomputable def box806 : List (Fin 29) := [1,5,13,18,22,23,26]
private noncomputable def box807 : List (Fin 29) := [5,8,10,11,18,20,26]
private noncomputable def box808 : List (Fin 29) := [6,7,10,11,16,22,26]
private noncomputable def box809 : List (Fin 29) := [1,8,10,16,21,24,26]
private noncomputable def box810 : List (Fin 29) := [1,8,11,16,20,23,26]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(174,box795),(261,box796),(1073,box706),(1827,box794),(696,box18),(116,box797),(406,box798),(58,box799),(174,box800),(174,box801),(493,box802),(377,box803),(232,box804),(348,box805),(319,box806),(174,box19),(87,box807),(203,box808),(348,box809),(29,box810)] [] 1827
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box811 : List (Fin 29) := [1,2,6,16,22,24,27]
private noncomputable def pos115 := box811 :: pos113
private noncomputable def neg115 := box811 :: neg100
private noncomputable def mask115 := fullMask 1 box811 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box811 ||| a) eq113
private noncomputable def box812 : List (Fin 29) := [5,7,11,12,15,23,25]
private noncomputable def box813 : List (Fin 29) := [3,7,10,13,19,20,26]
private noncomputable def box814 : List (Fin 29) := [3,7,11,13,18,21,25]
private noncomputable def box815 : List (Fin 29) := [3,6,10,15,19,21,25]
private noncomputable def box816 : List (Fin 29) := [5,9,10,13,15,19,26]
private noncomputable def box817 : List (Fin 29) := [4,8,9,11,17,23,26]
private noncomputable def box818 : List (Fin 29) := [3,8,9,15,17,21,26]
private noncomputable def box819 : List (Fin 29) := [5,8,9,13,16,21,25]
private noncomputable def box820 : List (Fin 29) := [5,8,10,13,18,21,23]
private noncomputable def box821 : List (Fin 29) := [3,8,10,11,15,23,28]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(174,box18),(29,box706),(203,box811),(29,box812),(29,box813),(58,box814),(58,box815),(58,box816),(87,box817),(29,box818),(29,box819),(29,box820),(29,box821)] [] 203
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box822 : List (Fin 29) := [2,5,9,13,17,21,24]
private noncomputable def pos117 := box822 :: pos115
private noncomputable def neg117 := box822 :: neg100
private noncomputable def mask117 := fullMask 1 box822 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box822 ||| a) eq115
private noncomputable def box823 : List (Fin 29) := [2,5,7,15,23,25,27]
private noncomputable def box824 : List (Fin 29) := [2,5,8,15,20,22,28]
private noncomputable def box825 : List (Fin 29) := [4,6,8,11,20,22,27]
private noncomputable def box826 : List (Fin 29) := [4,7,8,11,18,22,27]
private noncomputable def box827 : List (Fin 29) := [1,6,8,14,20,26,28]
private noncomputable def box828 : List (Fin 29) := [1,7,10,15,18,23,28]
private noncomputable def box829 : List (Fin 29) := [1,7,11,15,21,23,26]
private noncomputable def box830 : List (Fin 29) := [3,8,9,11,19,23,26]
private noncomputable def box831 : List (Fin 29) := [3,7,8,11,19,24,27]
private noncomputable def box832 : List (Fin 29) := [3,6,8,12,19,23,27]
private noncomputable def box833 : List (Fin 29) := [3,8,10,13,16,23,25]
private noncomputable def box834 : List (Fin 29) := [1,8,10,14,19,25,27]
private noncomputable def box835 : List (Fin 29) := [1,6,11,16,19,23,27]
private noncomputable def box836 : List (Fin 29) := [3,6,10,14,16,22,26]
private noncomputable def box837 : List (Fin 29) := [1,6,10,16,22,25,26]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(116,box823),(29,box824),(3306,box822),(2958,box18),(348,box825),(145,box826),(116,box827),(348,box828),(928,box829),(261,box830),(1218,box831),(493,box832),(261,box833),(580,box834),(551,box835),(1218,box836),(928,box837),(493,box706)] [] 3451
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box838 : List (Fin 29) := [3,7,9,10,14,21,25]
private noncomputable def pos119 := box838 :: pos117
private noncomputable def neg119 := box838 :: neg100
private noncomputable def mask119 := fullMask 1 box838 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box838 ||| a) eq117
private noncomputable def box839 : List (Fin 29) := [2,7,8,17,19,23,26]
private noncomputable def box840 : List (Fin 29) := [2,5,8,18,21,24,26]
private noncomputable def box841 : List (Fin 29) := [2,6,8,15,21,24,26]
private noncomputable def box842 : List (Fin 29) := [2,5,7,13,21,24,28]
private noncomputable def box843 : List (Fin 29) := [4,6,8,13,16,22,27]
private noncomputable def box844 : List (Fin 29) := [2,5,8,17,19,24,27]
private noncomputable def box845 : List (Fin 29) := [1,5,13,16,19,23,27]
private noncomputable def box846 : List (Fin 29) := [1,6,11,16,19,24,26]
private noncomputable def box847 : List (Fin 29) := [1,5,12,16,21,24,26]
private noncomputable def box848 : List (Fin 29) := [2,6,11,13,17,23,27]
private noncomputable def box849 : List (Fin 29) := [1,5,11,16,21,23,27]
private noncomputable def box850 : List (Fin 29) := [1,6,11,17,21,22,26]
private noncomputable def box851 : List (Fin 29) := [1,8,13,16,20,23,24]
private noncomputable def box852 : List (Fin 29) := [2,8,13,15,17,22,24]
private noncomputable def box853 : List (Fin 29) := [2,7,11,13,18,22,26]
private noncomputable def box854 : List (Fin 29) := [2,5,11,15,19,22,26]
private noncomputable def box855 : List (Fin 29) := [5,6,8,12,17,23,26]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(116,box19),(928,box18),(1015,box838),(87,box839),(29,box840),(87,box841),(87,box842),(87,box843),(290,box844),(232,box845),(348,box846),(29,box847),(290,box848),(116,box849),(145,box850),(116,box851),(29,box852),(58,box853),(58,box854),(58,box855)] [] 1015
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box856 : List (Fin 29) := [1,6,12,14,16,20,22]
private noncomputable def pos121 := box856 :: pos119
private noncomputable def neg121 := box856 :: neg100
private noncomputable def mask121 : Nat := unionDigits% 29 1 1 mask105 [2,5,6,13,16,21,25] [3,5,9,12,15,17,21] [1,5,8,11,16,24,27] [2,3,9,12,15,19,27] [1,2,6,16,22,24,27] [2,5,9,13,17,21,24] [3,7,9,10,14,21,25] [1,6,12,14,16,20,22]
private theorem cached121 : fullMask 1 box856 ||| mask119 = mask121 := by decide +kernel
private theorem eq121 : fullUnion 1 pos121 = mask121 := (congrArg (fun a => fullMask 1 box856 ||| a) eq119).trans cached121
private noncomputable def box857 : List (Fin 29) := [3,4,8,10,21,25,28]
private noncomputable def box858 : List (Fin 29) := [3,7,9,11,17,23,27]
private noncomputable def box859 : List (Fin 29) := [2,5,9,11,19,24,28]
private noncomputable def box860 : List (Fin 29) := [3,6,10,11,19,23,26]
private noncomputable def box861 : List (Fin 29) := [2,5,9,15,19,25,26]
private noncomputable def box862 : List (Fin 29) := [2,4,8,15,19,26,27]
private noncomputable def box863 : List (Fin 29) := [4,5,8,11,18,24,27]
private noncomputable def box864 : List (Fin 29) := [2,8,9,13,18,24,26]
private noncomputable def box865 : List (Fin 29) := [2,7,10,13,19,24,25]
private noncomputable def box866 : List (Fin 29) := [2,7,9,11,20,24,27]
private noncomputable def box867 : List (Fin 29) := [2,7,10,11,22,24,26]
private noncomputable def box868 : List (Fin 29) := [3,6,8,10,22,24,27]
private noncomputable def box869 : List (Fin 29) := [3,8,10,13,17,21,25]
private noncomputable def box870 : List (Fin 29) := [3,5,8,10,18,25,28]
private noncomputable def box871 : List (Fin 29) := [1,8,10,17,19,22,26]
private noncomputable def box872 : List (Fin 29) := [2,6,8,15,19,24,26]
private noncomputable def box873 : List (Fin 29) := [1,3,10,17,24,26,27]
private noncomputable def box874 : List (Fin 29) := [1,8,9,15,19,24,27]
private noncomputable def box875 : List (Fin 29) := [2,4,10,15,19,23,27]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(435,box857),(870,box19),(1653,box18),(522,box706),(2523,box856),(1160,box858),(348,box859),(406,box860),(667,box861),(261,box862),(551,box863),(232,box864),(667,box865),(464,box866),(116,box867),(174,box868),(145,box869),(609,box870),(232,box871),(145,box872),(116,box873),(174,box874),(145,box875)] [] 3045
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box876 : List (Fin 29) := [1,5,8,15,21,24,26]
private noncomputable def pos123 := box876 :: pos121
private noncomputable def neg123 := box876 :: neg100
private noncomputable def mask123 := fullMask 1 box876 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box876 ||| a) eq121
private noncomputable def box877 : List (Fin 29) := [2,3,8,15,19,25,28]
private noncomputable def box878 : List (Fin 29) := [5,6,9,10,18,21,27]
private noncomputable def box879 : List (Fin 29) := [4,7,9,13,16,21,25]
private noncomputable def box880 : List (Fin 29) := [2,6,10,13,19,22,26]
private noncomputable def box881 : List (Fin 29) := [2,9,10,12,19,23,25]
private noncomputable def box882 : List (Fin 29) := [3,7,9,11,16,23,27]
private noncomputable def box883 : List (Fin 29) := [3,6,9,11,17,23,27]
private noncomputable def box884 : List (Fin 29) := [3,6,10,11,17,22,27]
private noncomputable def box885 : List (Fin 29) := [3,7,11,15,18,20,23]
private noncomputable def box886 : List (Fin 29) := [3,7,11,13,17,20,25]
private noncomputable def box887 : List (Fin 29) := [3,5,8,13,18,23,27]
private noncomputable def box888 : List (Fin 29) := [2,5,11,16,18,23,25]
private noncomputable def box889 : List (Fin 29) := [1,9,12,15,18,22,25]
private noncomputable def box890 : List (Fin 29) := [1,8,10,18,19,23,25]
private noncomputable def box891 : List (Fin 29) := [1,7,13,17,18,22,25]
private noncomputable def box892 : List (Fin 29) := [2,6,10,13,17,20,28]
private noncomputable def box893 : List (Fin 29) := [2,5,9,11,19,23,28]
private noncomputable def box894 : List (Fin 29) := [3,6,9,16,17,19,27]
private noncomputable def box895 : List (Fin 29) := [2,7,10,16,19,22,24]
private noncomputable def box896 : List (Fin 29) := [4,7,11,13,15,19,25]
private noncomputable def box897 : List (Fin 29) := [2,8,9,13,17,22,27]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(2204,box877),(35148,box18),(11194,box706),(116,box878),(6757,box879),(35264,box876),(15747,box880),(7482,box881),(14297,box882),(1972,box883),(11020,box884),(232,box885),(8671,box886),(2349,box887),(319,box888),(1305,box889),(203,box890),(3770,box891),(696,box892),(5394,box893),(2697,box894),(8178,box895),(1537,box896),(3422,box897)] [] 43442
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box898 : List (Fin 29) := [1,7,9,11,21,25,27]
private noncomputable def box899 : List (Fin 29) := [1,7,8,18,21,24,26]
private noncomputable def box900 : List (Fin 29) := [2,6,9,10,19,23,27]
private noncomputable def box901 : List (Fin 29) := [2,6,9,11,16,24,27]
private noncomputable def box902 : List (Fin 29) := [1,3,5,17,21,27,28]
private noncomputable def box903 : List (Fin 29) := [3,6,13,17,18,20,21]
private noncomputable def box904 : List (Fin 29) := [0,6,14,18,20,24,25]
private noncomputable def box905 : List (Fin 29) := [0,6,13,17,19,25,26]
private noncomputable def box906 : List (Fin 29) := [2,4,11,15,17,22,26]
private noncomputable def box907 : List (Fin 29) := [1,4,15,16,21,22,25]
private noncomputable def box908 : List (Fin 29) := [1,9,14,15,17,22,23]
private noncomputable def box909 : List (Fin 29) := [2,4,13,15,17,23,25]
private noncomputable def box910 : List (Fin 29) := [3,7,8,12,15,23,26]
private noncomputable def box911 : List (Fin 29) := [3,6,8,12,16,22,26]
private noncomputable def box912 : List (Fin 29) := [3,7,10,13,16,22,23]
private noncomputable def box913 : List (Fin 29) := [3,5,8,12,19,20,27]
private noncomputable def box914 : List (Fin 29) := [1,5,9,10,21,25,28]
private noncomputable def box915 : List (Fin 29) := [4,8,10,11,16,18,24]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(145,box898),(87,box899),(145,box900),(29,box901),(58,box902),(29,box903),(58,box904),(29,box905),(116,box906),(29,box907),(58,box908),(116,box909),(58,box910),(116,box911),(116,box912),(29,box913),(29,box914),(116,box915),(319,box18)] [] 406
private theorem checked125 : leaf125.checkCount tally 6 376740 mask123 pos123 neg100 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq123 checked125
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg100 := SignCertificate.splitExcludes box876 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg100 := SignCertificate.splitExcludes box856 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg100 := SignCertificate.splitExcludes box838 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg100 := SignCertificate.splitExcludes box822 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg100 := SignCertificate.splitExcludes box811 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg100 := SignCertificate.splitExcludes box794 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg100 := SignCertificate.splitExcludes box777 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg100 := SignCertificate.splitExcludes box762 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg100 := SignCertificate.splitExcludes box747 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg100 := SignCertificate.splitExcludes box730 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg100 := SignCertificate.splitExcludes box719 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.splitExcludes box707 (by decide) ok103 ok102
private noncomputable def box916 : List (Fin 29) := [3,5,7,10,13,22,25]
private noncomputable def pos126 := box916 :: pos100
private noncomputable def neg126 := box916 :: seedNeg
private noncomputable def mask126 := fullMask 1 box916 ||| mask100
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box916 ||| a) eq100
private noncomputable def box917 : List (Fin 29) := [2,9,11,16,21,23,24]
private noncomputable def box918 : List (Fin 29) := [1,6,9,17,20,24,28]
private noncomputable def box919 : List (Fin 29) := [2,6,9,15,18,24,27]
private noncomputable def box920 : List (Fin 29) := [2,6,9,17,18,23,27]
private noncomputable def box921 : List (Fin 29) := [1,9,12,16,19,24,26]
private noncomputable def box922 : List (Fin 29) := [1,9,11,16,21,24,26]
private noncomputable def box923 : List (Fin 29) := [1,7,11,18,21,24,26]
private noncomputable def box924 : List (Fin 29) := [2,8,14,16,17,21,26]
private noncomputable def box925 : List (Fin 29) := [1,8,11,17,19,23,27]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(580,box18),(696,box916),(87,box917),(29,box918),(290,box919),(29,box920),(58,box921),(116,box922),(29,box923),(203,box924),(232,box925),(58,box71),(116,box19)] [] 609
private theorem checked127 : leaf127.checkCount tally 6 376740 mask100 pos100 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos100 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq100 checked127
private noncomputable def box926 : List (Fin 29) := [2,5,7,9,16,23,26]
private noncomputable def pos128 := box926 :: pos126
private noncomputable def neg128 := box926 :: seedNeg
private noncomputable def mask128 : Nat := unionDigits% 29 1 1 seedMask [0,2,13,15,19,22,28] [0,5,10,13,18,24,28] [1,8,10,11,15,19,23] [1,3,5,8,21,25,27] [1,4,8,14,17,21,25] [0,6,14,16,17,23,25] [3,5,7,10,13,22,25] [2,5,7,9,16,23,26]
private theorem cached128 : fullMask 1 box926 ||| mask126 = mask128 := by decide +kernel
private theorem eq128 : fullUnion 1 pos128 = mask128 := (congrArg (fun a => fullMask 1 box926 ||| a) eq126).trans cached128
private noncomputable def box927 : List (Fin 29) := [1,8,13,15,20,22,27]
private noncomputable def box928 : List (Fin 29) := [1,11,13,19,21,22,25]
private noncomputable def box929 : List (Fin 29) := [1,11,15,17,21,22,25]
private noncomputable def box930 : List (Fin 29) := [6,9,12,13,17,19,24]
private noncomputable def box931 : List (Fin 29) := [1,9,13,17,19,21,27]
private noncomputable def box932 : List (Fin 29) := [3,10,13,14,17,21,24]
private noncomputable def box933 : List (Fin 29) := [1,6,13,15,19,25,27]
private noncomputable def box934 : List (Fin 29) := [1,6,11,15,20,25,27]
private noncomputable def box935 : List (Fin 29) := [3,8,11,13,19,21,25]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(406,box18),(609,box926),(29,box927),(116,box757),(116,box928),(87,box929),(58,box930),(29,box931),(29,box932),(29,box933),(116,box934),(58,box935)] [] 406
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box936 : List (Fin 29) := [1,3,10,15,17,23,25]
private noncomputable def pos130 := box936 :: pos128
private noncomputable def neg130 := box936 :: seedNeg
private noncomputable def mask130 := fullMask 1 box936 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box936 ||| a) eq128
private noncomputable def box937 : List (Fin 29) := [2,6,10,15,21,22,26]
private noncomputable def box938 : List (Fin 29) := [5,7,9,13,16,21,26]
private noncomputable def box939 : List (Fin 29) := [5,6,9,11,19,22,27]
private noncomputable def box940 : List (Fin 29) := [6,8,9,11,19,21,26]
private noncomputable def box941 : List (Fin 29) := [2,5,8,16,21,24,27]
private noncomputable def box942 : List (Fin 29) := [5,6,11,13,19,22,24]
private noncomputable def box943 : List (Fin 29) := [2,7,8,16,19,23,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(29,box937),(203,box18),(232,box936),(87,box769),(87,box938),(58,box939),(58,box940),(29,box941),(29,box942),(29,box943)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box944 : List (Fin 29) := [1,3,8,15,17,21,27]
private noncomputable def pos132 := box944 :: pos130
private noncomputable def neg132 := box944 :: seedNeg
private noncomputable def mask132 := fullMask 1 box944 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box944 ||| a) eq130
private noncomputable def box945 : List (Fin 29) := [6,9,10,13,16,19,25]
private noncomputable def box946 : List (Fin 29) := [2,7,11,13,22,24,25]
private noncomputable def box947 : List (Fin 29) := [2,6,10,17,21,23,25]
private noncomputable def box948 : List (Fin 29) := [5,7,9,13,19,22,24]
private noncomputable def box949 : List (Fin 29) := [2,9,11,16,19,23,24]
private noncomputable def box950 : List (Fin 29) := [5,9,10,11,16,22,26]
private noncomputable def box951 : List (Fin 29) := [5,7,10,11,16,24,26]
private noncomputable def box952 : List (Fin 29) := [2,5,10,16,21,23,26]
private noncomputable def box953 : List (Fin 29) := [5,6,9,13,18,23,25]
private noncomputable def box954 : List (Fin 29) := [2,6,11,15,18,23,26]
private noncomputable def box955 : List (Fin 29) := [2,7,11,15,19,23,25]
private noncomputable def box956 : List (Fin 29) := [2,7,9,13,21,24,26]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(29,box945),(406,box18),(406,box944),(87,box946),(87,box947),(29,box948),(29,box949),(58,box950),(174,box951),(58,box952),(174,box953),(29,box954),(29,box955),(87,box956)] [] 406
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box957 : List (Fin 29) := [2,7,10,11,13,18,25]
private noncomputable def pos134 := box957 :: pos132
private noncomputable def neg134 := box957 :: seedNeg
private noncomputable def mask134 := fullMask 1 box957 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box957 ||| a) eq132
private noncomputable def box958 : List (Fin 29) := [1,6,11,16,20,24,27]
private noncomputable def box959 : List (Fin 29) := [4,6,9,16,19,22,24]
private noncomputable def box960 : List (Fin 29) := [3,6,8,15,17,23,27]
private noncomputable def box961 : List (Fin 29) := [1,5,9,15,23,24,28]
private noncomputable def box962 : List (Fin 29) := [1,6,10,16,21,24,27]
private noncomputable def box963 : List (Fin 29) := [3,5,8,16,19,22,27]
private noncomputable def box964 : List (Fin 29) := [3,5,8,14,22,24,26]
private noncomputable def box965 : List (Fin 29) := [1,6,8,17,21,24,28]
private noncomputable def box966 : List (Fin 29) := [3,5,9,15,21,22,26]
private noncomputable def box967 : List (Fin 29) := [3,6,9,15,17,23,26]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(29,box958),(174,box18),(203,box957),(29,box959),(58,box960),(87,box19),(29,box961),(29,box962),(29,box963),(58,box617),(29,box964),(29,box965),(58,box966),(29,box967)] [(29,box674)] 203
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box968 : List (Fin 29) := [2,3,7,10,15,19,28]
private noncomputable def pos136 := box968 :: pos134
private noncomputable def neg136 := box968 :: seedNeg
private noncomputable def mask136 := fullMask 1 box968 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box968 ||| a) eq134
private noncomputable def box969 : List (Fin 29) := [4,8,11,12,16,22,25]
private noncomputable def box970 : List (Fin 29) := [1,8,11,16,18,24,27]
private noncomputable def box971 : List (Fin 29) := [1,7,11,14,20,24,27]
private noncomputable def box972 : List (Fin 29) := [1,9,12,14,20,22,27]
private noncomputable def box973 : List (Fin 29) := [1,9,10,14,20,24,27]
private noncomputable def box974 : List (Fin 29) := [5,6,11,13,16,22,25]
private noncomputable def box975 : List (Fin 29) := [4,6,9,14,18,22,25]
private noncomputable def box976 : List (Fin 29) := [4,6,11,13,18,22,24]
private noncomputable def box977 : List (Fin 29) := [6,8,10,12,16,20,25]
private noncomputable def box978 : List (Fin 29) := [1,6,9,17,22,24,27]
private noncomputable def box979 : List (Fin 29) := [4,6,9,12,20,23,25]
private noncomputable def box980 : List (Fin 29) := [5,8,9,12,16,24,25]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(203,box19),(203,box968),(58,box18),(29,box969),(87,box970),(29,box971),(29,box972),(29,box973),(29,box974),(58,box975),(29,box976),(29,box977),(29,box978),(29,box979),(29,box980)] [(58,box674)] 203
private theorem checked137 : leaf137.checkCount tally 6 376740 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box981 : List (Fin 29) := [3,5,9,12,16,17,22]
private noncomputable def pos138 := box981 :: pos136
private noncomputable def neg138 := box981 :: seedNeg
private noncomputable def mask138 := fullMask 1 box981 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box981 ||| a) eq136
private noncomputable def box982 : List (Fin 29) := [1,6,10,18,19,24,27]
private noncomputable def box983 : List (Fin 29) := [1,7,11,15,21,24,26]
private noncomputable def box984 : List (Fin 29) := [1,8,10,15,22,24,26]
private noncomputable def box985 : List (Fin 29) := [2,6,8,13,19,25,27]
private noncomputable def box986 : List (Fin 29) := [0,9,11,19,23,25,27]
private noncomputable def box987 : List (Fin 29) := [4,7,8,10,18,25,27]
private noncomputable def box988 : List (Fin 29) := [0,8,11,21,24,25,27]
private noncomputable def box989 : List (Fin 29) := [3,7,8,11,20,23,27]
private noncomputable def box990 : List (Fin 29) := [2,6,10,15,18,23,26]
private noncomputable def box991 : List (Fin 29) := [2,7,11,15,18,23,25]
private noncomputable def box992 : List (Fin 29) := [1,7,10,19,21,23,26]
private noncomputable def box993 : List (Fin 29) := [2,6,10,17,19,23,25]
private noncomputable def box994 : List (Fin 29) := [2,6,8,10,24,25,28]
private noncomputable def box995 : List (Fin 29) := [2,6,10,14,19,21,27]
private noncomputable def box996 : List (Fin 29) := [4,6,8,11,18,23,27]
private noncomputable def box997 : List (Fin 29) := [1,6,9,15,21,25,27]
private noncomputable def box998 : List (Fin 29) := [2,4,8,16,22,24,27]
private noncomputable def box999 : List (Fin 29) := [1,8,10,16,20,24,26]
private noncomputable def box1000 : List (Fin 29) := [1,8,10,14,20,24,27]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(58,box982),(377,box19),(3016,box18),(3509,box981),(1885,box983),(145,box984),(1044,box985),(319,box986),(116,box987),(145,box988),(348,box989),(609,box990),(725,box991),(783,box992),(174,box993),(841,box994),(174,box995),(435,box996),(493,box997),(290,box998),(58,box999),(435,box1000)] [] 3857
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box1001 : List (Fin 29) := [3,7,9,11,15,19,24]
private noncomputable def pos140 := box1001 :: pos138
private noncomputable def neg140 := box1001 :: seedNeg
private noncomputable def mask140 := fullMask 1 box1001 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box1001 ||| a) eq138
private noncomputable def box1002 : List (Fin 29) := [2,5,7,16,19,23,28]
private noncomputable def box1003 : List (Fin 29) := [2,5,8,13,22,24,27]
private noncomputable def box1004 : List (Fin 29) := [1,6,9,14,22,23,28]
private noncomputable def box1005 : List (Fin 29) := [1,6,9,17,21,22,28]
private noncomputable def box1006 : List (Fin 29) := [2,6,12,15,17,23,26]
private noncomputable def box1007 : List (Fin 29) := [5,8,10,13,17,21,23]
private noncomputable def box1008 : List (Fin 29) := [1,5,8,16,23,26,27]
private noncomputable def box1009 : List (Fin 29) := [2,6,9,17,21,23,25]
private noncomputable def box1010 : List (Fin 29) := [2,6,10,14,18,24,26]
private noncomputable def box1011 : List (Fin 29) := [2,6,10,14,16,25,27]
private noncomputable def box1012 : List (Fin 29) := [1,6,8,16,22,25,27]
private noncomputable def box1013 : List (Fin 29) := [2,8,10,13,17,22,27]
private noncomputable def box1014 : List (Fin 29) := [1,6,10,16,21,25,26]
private noncomputable def box1015 : List (Fin 29) := [2,6,10,15,19,22,26]
private noncomputable def box1016 : List (Fin 29) := [2,6,9,15,18,22,27]
private noncomputable def box1017 : List (Fin 29) := [3,6,10,15,16,22,26]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(58,box1002),(522,box1003),(58,box1004),(58,box1005),(1653,box18),(1914,box1001),(87,box1006),(87,box1007),(290,box1008),(870,box19),(377,box1009),(29,box1010),(87,box1011),(435,box1012),(348,box1013),(290,box1014),(174,box1015),(145,box1016),(87,box1017)] [] 1827
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box1018 : List (Fin 29) := [2,5,11,15,16,19,23]
private noncomputable def pos142 := box1018 :: pos140
private noncomputable def neg142 := box1018 :: seedNeg
private noncomputable def mask142 := fullMask 1 box1018 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box1018 ||| a) eq140
private noncomputable def box1019 : List (Fin 29) := [3,7,8,10,20,25,27]
private noncomputable def box1020 : List (Fin 29) := [3,6,9,13,17,24,26]
private noncomputable def box1021 : List (Fin 29) := [3,6,8,13,20,22,26]
private noncomputable def box1022 : List (Fin 29) := [1,6,10,13,21,25,27]
private noncomputable def box1023 : List (Fin 29) := [6,8,9,12,17,22,24]
private noncomputable def box1024 : List (Fin 29) := [1,6,9,17,22,24,26]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(116,box1019),(203,box1018),(203,box18),(58,box1020),(29,box1021),(87,box1022),(29,box1023),(116,box1024)] [] 203
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box1025 : List (Fin 29) := [3,6,7,10,19,22,25]
private noncomputable def pos144 := box1025 :: pos142
private noncomputable def neg144 := box1025 :: seedNeg
private noncomputable def mask144 : Nat := unionDigits% 29 1 1 mask128 [1,3,10,15,17,23,25] [1,3,8,15,17,21,27] [2,7,10,11,13,18,25] [2,3,7,10,15,19,28] [3,5,9,12,16,17,22] [3,7,9,11,15,19,24] [2,5,11,15,16,19,23] [3,6,7,10,19,22,25]
private theorem cached144 : fullMask 1 box1025 ||| mask142 = mask144 := by decide +kernel
private theorem eq144 : fullUnion 1 pos144 = mask144 := (congrArg (fun a => fullMask 1 box1025 ||| a) eq142).trans cached144
private noncomputable def box1026 : List (Fin 29) := [2,6,8,14,17,24,27]
private noncomputable def box1027 : List (Fin 29) := [2,5,8,15,20,22,27]
private noncomputable def box1028 : List (Fin 29) := [2,5,9,13,20,22,27]
private noncomputable def box1029 : List (Fin 29) := [3,7,9,13,16,23,26]
private noncomputable def box1030 : List (Fin 29) := [2,9,11,14,16,21,26]
private noncomputable def box1031 : List (Fin 29) := [5,8,11,13,16,17,26]
private noncomputable def box1032 : List (Fin 29) := [1,9,11,13,17,24,27]
private noncomputable def box1033 : List (Fin 29) := [1,9,13,16,19,23,24]
private noncomputable def box1034 : List (Fin 29) := [2,5,8,16,19,24,26]
private noncomputable def box1035 : List (Fin 29) := [1,8,12,16,21,23,24]
private noncomputable def box1036 : List (Fin 29) := [2,5,9,15,17,24,27]
private noncomputable def box1037 : List (Fin 29) := [2,7,11,15,17,21,26]
private noncomputable def box1038 : List (Fin 29) := [2,8,10,12,16,23,27]
private noncomputable def box1039 : List (Fin 29) := [1,6,10,16,21,23,26]
private noncomputable def box1040 : List (Fin 29) := [3,5,11,13,17,23,26]
private noncomputable def box1041 : List (Fin 29) := [1,8,11,15,21,23,25]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(609,box18),(29,box1026),(435,box1025),(145,box1027),(29,box1028),(116,box1029),(29,box1030),(87,box1031),(203,box1032),(58,box1033),(116,box1034),(29,box1035),(174,box1036),(58,box1037),(29,box1038),(145,box1039),(58,box1040),(174,box1041)] [] 609
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box1042 : List (Fin 29) := [3,5,9,16,17,22,25]
private noncomputable def pos146 := box1042 :: pos144
private noncomputable def neg146 := box1042 :: seedNeg
private noncomputable def mask146 := fullMask 1 box1042 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box1042 ||| a) eq144
private noncomputable def box1043 : List (Fin 29) := [3,6,8,13,19,22,26]
private noncomputable def box1044 : List (Fin 29) := [3,7,9,11,15,24,27]
private noncomputable def box1045 : List (Fin 29) := [2,5,8,13,19,23,27]
private noncomputable def box1046 : List (Fin 29) := [2,6,9,11,21,25,26]
private noncomputable def box1047 : List (Fin 29) := [2,6,10,11,21,24,26]
private noncomputable def box1048 : List (Fin 29) := [2,6,9,13,21,24,25]
private noncomputable def box1049 : List (Fin 29) := [1,7,10,15,19,23,26]
private noncomputable def box1050 : List (Fin 29) := [1,6,8,16,19,24,27]
private noncomputable def box1051 : List (Fin 29) := [1,7,11,17,21,23,24]
private noncomputable def box1052 : List (Fin 29) := [1,8,11,15,20,22,25]
private noncomputable def box1053 : List (Fin 29) := [3,8,11,13,17,21,24]
private noncomputable def box1054 : List (Fin 29) := [1,6,8,17,21,24,26]
private noncomputable def box1055 : List (Fin 29) := [3,6,10,15,17,21,25]
private noncomputable def box1056 : List (Fin 29) := [2,7,11,14,19,22,24]
private noncomputable def box1057 : List (Fin 29) := [5,6,8,11,14,23,27]
private noncomputable def box1058 : List (Fin 29) := [5,7,8,13,16,21,25]
private noncomputable def box1059 : List (Fin 29) := [1,7,11,13,17,24,27]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(29,box1043),(1015,box18),(551,box1042),(232,box1044),(319,box1045),(145,box1046),(145,box1047),(87,box1048),(551,box1049),(290,box491),(87,box1050),(87,box1051),(116,box1052),(174,box1053),(145,box1054),(29,box1055),(29,box1056),(58,box1057),(87,box1058),(29,box1059)] [] 1015
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box1060 : List (Fin 29) := [1,5,7,12,18,25,27]
private noncomputable def box1061 : List (Fin 29) := [1,5,7,10,20,23,28]
private noncomputable def box1062 : List (Fin 29) := [2,4,10,13,18,20,27]
private noncomputable def box1063 : List (Fin 29) := [1,6,10,13,17,23,26]
private noncomputable def box1064 : List (Fin 29) := [0,6,7,18,23,25,26]
private noncomputable def box1065 : List (Fin 29) := [2,9,11,14,15,18,25]
private noncomputable def box1066 : List (Fin 29) := [1,4,6,15,23,24,26]
private noncomputable def box1067 : List (Fin 29) := [0,4,9,12,22,26,28]
private noncomputable def box1068 : List (Fin 29) := [0,8,12,15,17,22,28]
private noncomputable def box1069 : List (Fin 29) := [6,8,9,10,15,20,22]
private noncomputable def box1070 : List (Fin 29) := [5,7,8,13,15,19,22]
private noncomputable def box1071 : List (Fin 29) := [7,8,9,11,15,18,21]
private noncomputable def box1072 : List (Fin 29) := [2,3,8,13,18,24,27]
private noncomputable def box1073 : List (Fin 29) := [1,3,12,18,21,23,24]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(290,box1060),(1044,box1061),(2407,box1062),(2320,box1063),(1044,box1064),(3335,box1065),(1247,box1066),(1102,box1067),(1392,box1068),(1131,box18),(58,box1069),(2117,box1070),(174,box1071),(928,box1072),(754,box1073)] [] 4669
private theorem checked148 : leaf148.checkCount tally 6 376740 mask146 pos146 seedNeg := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq146 checked148
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box1042 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.splitExcludes box1025 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box1018 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box1001 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box981 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos134 seedNeg := SignCertificate.splitExcludes box968 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box957 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box944 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box936 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box926 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box916 (by decide) ok128 ok127
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box706 (by decide) ok126 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box694 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 seedNeg := SignCertificate.splitExcludes box687 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 seedNeg := SignCertificate.splitExcludes box675 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box674 (by decide) ok94 region30
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box20 (by decide) ok92 ok1

theorem region31 : SignCertificate.Excludes 28 6 [[0,3,7,11,19,26,28],[2,5,6,9,13,21,26],[1,5,8,15,16,19,23],[1,3,6,9,19,22,27],[2,6,8,11,15,19,24],[1,5,8,11,17,22,25],[0,8,9,15,17,23,27],[0,5,8,13,15,21,28],[1,4,7,11,14,19,27],[1,4,10,12,15,19,22],[3,6,8,10,13,16,22],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,12,14,18,20,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
