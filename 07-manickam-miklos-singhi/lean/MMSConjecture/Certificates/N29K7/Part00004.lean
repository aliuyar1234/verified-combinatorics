import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,3,6,11,14,21,28]
private noncomputable def box1 : List (Fin 29) := [0,2,9,11,20,26,27]
private noncomputable def box2 : List (Fin 29) := [0,6,12,16,19,20,26]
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
private noncomputable def box15 : List (Fin 29) := [0,5,7,15,18,25,27]
private noncomputable def box16 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box15,box16]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [0,5,9,14,19,22,26] [1,6,9,13,16,19,23] [3,6,10,13,14,19,23] [2,3,10,11,13,16,28] [1,4,9,12,17,21,24] [1,9,11,12,14,19,24] [0,6,12,16,19,20,26] [0,2,9,11,20,26,27] [1,3,6,11,14,21,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box17 : List (Fin 29) := [0,7,13,16,19,23,24]
private noncomputable def pos0 := box17 :: seedPos
private noncomputable def neg0 := box17 :: seedNeg
private noncomputable def mask0 := fullMask 1 box17 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 29) := [0,3,11,14,17,24,27]
private noncomputable def pos1 := box18 :: seedPos
private noncomputable def neg1 := box18 :: neg0
private noncomputable def mask1 := fullMask 1 box18 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [6,9,10,12,13,16,23]
private noncomputable def pos2 := box19 :: seedPos
private noncomputable def neg2 := box19 :: neg1
private noncomputable def mask2 := fullMask 1 box19 ||| seedMask
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [2,5,7,17,20,25,28]
private noncomputable def box21 : List (Fin 29) := [5,6,9,18,21,23,25]
private noncomputable def box22 : List (Fin 29) := [5,6,15,16,21,23,24]
private noncomputable def box23 : List (Fin 29) := [2,5,14,17,20,21,28]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(29,box20),(812,box18),(116,box21),(29,box22),(783,box19),(522,box15),(812,box16),(261,box23)] [] 812
private theorem checked3 : leaf3.checkCount tally 6 376740 seedMask seedPos neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 seedPos neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK seedEq checked3
private noncomputable def box24 : List (Fin 29) := [2,5,7,12,15,20,28]
private noncomputable def pos4 := box24 :: pos2
private noncomputable def neg4 := box24 :: neg1
private noncomputable def mask4 := fullMask 1 box24 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box24 ||| a) eq2
private noncomputable def box25 : List (Fin 29) := [5,9,10,16,18,21,25]
private noncomputable def box26 : List (Fin 29) := [6,9,10,13,16,23,26]
private noncomputable def box27 : List (Fin 29) := [4,6,10,13,19,22,27]
private noncomputable def box28 : List (Fin 29) := [5,6,10,13,19,23,26]
private noncomputable def box29 : List (Fin 29) := [3,8,11,16,19,22,25]
private noncomputable def box30 : List (Fin 29) := [5,8,10,13,19,23,25]
private noncomputable def box31 : List (Fin 29) := [4,9,10,14,18,23,25]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(174,box18),(203,box24),(145,box16),(87,box17),(58,box25),(29,box26),(29,box27),(29,box28),(29,box29),(29,box30),(29,box31)] [] 203
private theorem checked5 : leaf5.checkCount tally 6 376740 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box32 : List (Fin 29) := [2,7,10,13,15,19,25]
private noncomputable def pos6 := box32 :: pos4
private noncomputable def neg6 := box32 :: neg1
private noncomputable def mask6 := fullMask 1 box32 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box32 ||| a) eq4
private noncomputable def box33 : List (Fin 29) := [1,6,10,15,20,23,28]
private noncomputable def box34 : List (Fin 29) := [1,6,9,15,20,24,28]
private noncomputable def box35 : List (Fin 29) := [5,6,12,16,21,22,24]
private noncomputable def box36 : List (Fin 29) := [5,6,9,11,18,23,28]
private noncomputable def box37 : List (Fin 29) := [4,5,11,14,16,23,28]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(29,box33),(29,box34),(145,box18),(203,box16),(261,box32),(29,box35),(116,box36),(29,box37)] [] 203
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box38 : List (Fin 29) := [2,6,10,12,13,23,25]
private noncomputable def pos8 := box38 :: pos6
private noncomputable def neg8 := box38 :: neg1
private noncomputable def mask8 := fullMask 1 box38 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box38 ||| a) eq6
private noncomputable def box39 : List (Fin 29) := [4,7,9,14,18,21,27]
private noncomputable def box40 : List (Fin 29) := [3,7,9,18,19,20,28]
private noncomputable def box41 : List (Fin 29) := [4,5,9,15,19,21,28]
private noncomputable def box42 : List (Fin 29) := [1,7,12,15,19,22,28]
private noncomputable def box43 : List (Fin 29) := [3,7,11,15,16,21,28]
private noncomputable def box44 : List (Fin 29) := [3,8,10,15,16,21,28]
private noncomputable def box45 : List (Fin 29) := [5,8,11,15,16,19,28]
private noncomputable def box46 : List (Fin 29) := [1,9,14,16,18,21,28]
private noncomputable def box47 : List (Fin 29) := [5,7,9,16,18,21,26]
private noncomputable def box48 : List (Fin 29) := [2,6,9,15,19,22,28]
private noncomputable def box49 : List (Fin 29) := [3,7,8,16,19,21,28]
private noncomputable def box50 : List (Fin 29) := [5,7,14,15,16,19,28]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(783,box18),(261,box39),(58,box40),(261,box41),(1189,box38),(29,box42),(1160,box16),(232,box43),(29,box44),(203,box45),(174,box46),(232,box17),(145,box47),(29,box48),(116,box49),(87,box50),(58,box15)] [] 1218
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box51 : List (Fin 29) := [2,3,6,9,13,25,28]
private noncomputable def pos10 := box51 :: pos8
private noncomputable def neg10 := box51 :: neg1
private noncomputable def mask10 := fullMask 1 box51 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box51 ||| a) eq8
private noncomputable def box52 : List (Fin 29) := [5,10,12,16,18,21,23]
private noncomputable def box53 : List (Fin 29) := [5,8,12,14,15,21,27]
private noncomputable def box54 : List (Fin 29) := [6,9,12,15,18,21,23]
private noncomputable def box55 : List (Fin 29) := [1,10,12,16,18,21,28]
private noncomputable def box56 : List (Fin 29) := [1,10,11,15,20,21,28]
private noncomputable def box57 : List (Fin 29) := [7,11,12,15,16,21,24]
private noncomputable def box58 : List (Fin 29) := [5,10,11,15,16,19,27]
private noncomputable def box59 : List (Fin 29) := [2,7,12,15,19,22,26]
private noncomputable def box60 : List (Fin 29) := [2,9,12,14,18,21,27]
private noncomputable def box61 : List (Fin 29) := [7,10,12,14,19,21,23]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(319,box18),(551,box51),(580,box16),(116,box52),(203,box17),(29,box53),(203,box54),(29,box55),(29,box56),(87,box57),(58,box15),(174,box58),(29,box59),(29,box60),(87,box61)] [] 609
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box62 : List (Fin 29) := [2,6,7,12,19,21,25]
private noncomputable def pos12 := box62 :: pos10
private noncomputable def neg12 := box62 :: neg1
private noncomputable def mask12 := fullMask 1 box62 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box62 ||| a) eq10
private noncomputable def box63 : List (Fin 29) := [1,8,9,14,20,23,28]
private noncomputable def box64 : List (Fin 29) := [1,5,10,16,20,23,28]
private noncomputable def box65 : List (Fin 29) := [5,9,10,13,16,22,26]
private noncomputable def box66 : List (Fin 29) := [5,9,12,14,16,18,28]
private noncomputable def box67 : List (Fin 29) := [5,8,13,15,18,22,23]
private noncomputable def box68 : List (Fin 29) := [4,8,10,13,15,22,28]
private noncomputable def box69 : List (Fin 29) := [4,9,10,14,16,22,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(203,box62),(203,box18),(29,box63),(116,box16),(58,box64),(58,box65),(58,box66),(29,box67),(58,box68),(29,box69)] [] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box70 : List (Fin 29) := [4,6,9,12,15,21,25]
private noncomputable def pos14 := box70 :: pos12
private noncomputable def neg14 := box70 :: neg1
private noncomputable def mask14 := fullMask 1 box70 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box70 ||| a) eq12
private noncomputable def box71 : List (Fin 29) := [2,4,10,16,18,23,28]
private noncomputable def box72 : List (Fin 29) := [2,7,12,13,16,23,28]
private noncomputable def box73 : List (Fin 29) := [2,7,10,13,19,23,27]
private noncomputable def box74 : List (Fin 29) := [1,7,10,15,19,22,28]
private noncomputable def box75 : List (Fin 29) := [3,7,10,13,19,20,28]
private noncomputable def box76 : List (Fin 29) := [2,8,10,16,19,22,26]
private noncomputable def box77 : List (Fin 29) := [2,8,11,15,18,20,28]
private noncomputable def box78 : List (Fin 29) := [2,5,10,14,18,23,28]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(174,box18),(29,box71),(145,box16),(203,box70),(29,box72),(58,box73),(29,box74),(58,box17),(29,box75),(29,box76),(29,box77),(29,box78)] [] 203
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box79 : List (Fin 29) := [2,9,10,15,16,19,23]
private noncomputable def pos16 := box79 :: pos14
private noncomputable def neg16 := box79 :: neg1
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [6,9,10,12,13,16,23] [2,5,7,12,15,20,28] [2,7,10,13,15,19,25] [2,6,10,12,13,23,25] [2,3,6,9,13,25,28] [2,6,7,12,19,21,25] [4,6,9,12,15,21,25] [2,9,10,15,16,19,23]
private theorem cached16 : fullMask 1 box79 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box79 ||| a) eq14).trans cached16
private noncomputable def box80 : List (Fin 29) := [3,6,8,13,20,25,26]
private noncomputable def box81 : List (Fin 29) := [1,5,10,13,20,23,28]
private noncomputable def box82 : List (Fin 29) := [5,7,12,14,18,20,25]
private noncomputable def box83 : List (Fin 29) := [3,6,7,14,20,22,28]
private noncomputable def box84 : List (Fin 29) := [6,7,12,13,18,21,25]
private noncomputable def box85 : List (Fin 29) := [2,6,7,12,20,25,28]
private noncomputable def box86 : List (Fin 29) := [1,6,8,12,21,25,28]
private noncomputable def box87 : List (Fin 29) := [4,7,11,13,18,21,26]
private noncomputable def box88 : List (Fin 29) := [3,5,11,13,19,24,26]
private noncomputable def box89 : List (Fin 29) := [4,6,11,13,16,22,27]
private noncomputable def box90 : List (Fin 29) := [4,5,12,13,21,22,26]
private noncomputable def box91 : List (Fin 29) := [3,5,9,12,20,22,28]
private noncomputable def box92 : List (Fin 29) := [5,6,9,12,19,24,26]
private noncomputable def box93 : List (Fin 29) := [4,5,9,12,19,22,28]
private noncomputable def box94 : List (Fin 29) := [2,5,7,14,21,23,28]
private noncomputable def box95 : List (Fin 29) := [3,6,10,13,16,22,28]
private noncomputable def box96 : List (Fin 29) := [1,5,8,13,21,24,28]
private noncomputable def box97 : List (Fin 29) := [3,5,7,11,22,24,28]
private noncomputable def box98 : List (Fin 29) := [5,7,11,13,20,21,25]
private noncomputable def box99 : List (Fin 29) := [4,6,9,13,19,23,26]
private noncomputable def box100 : List (Fin 29) := [5,6,12,14,20,21,25]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(58,box80),(174,box81),(29,box17),(638,box15),(2059,box18),(1595,box16),(2204,box79),(377,box82),(58,box83),(522,box84),(377,box85),(754,box86),(493,box87),(58,box88),(145,box89),(261,box90),(87,box91),(203,box92),(174,box93),(261,box94),(464,box95),(435,box96),(58,box97),(29,box98),(174,box99),(87,box100)] [] 2842
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box101 : List (Fin 29) := [5,8,10,12,14,19,25]
private noncomputable def pos18 := box101 :: pos16
private noncomputable def neg18 := box101 :: neg1
private noncomputable def mask18 := fullMask 1 box101 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box101 ||| a) eq16
private noncomputable def box102 : List (Fin 29) := [3,7,9,11,16,23,28]
private noncomputable def box103 : List (Fin 29) := [2,6,10,16,20,23,25]
private noncomputable def box104 : List (Fin 29) := [2,6,12,16,21,23,24]
private noncomputable def box105 : List (Fin 29) := [2,6,10,13,16,23,28]
private noncomputable def box106 : List (Fin 29) := [2,5,12,13,21,23,26]
private noncomputable def box107 : List (Fin 29) := [2,6,11,13,20,23,26]
private noncomputable def box108 : List (Fin 29) := [3,5,12,16,18,21,26]
private noncomputable def box109 : List (Fin 29) := [2,6,12,15,16,21,28]
private noncomputable def box110 : List (Fin 29) := [3,6,7,16,20,21,28]
private noncomputable def box111 : List (Fin 29) := [2,6,9,15,18,21,28]
private noncomputable def box112 : List (Fin 29) := [1,7,11,13,21,22,27]
private noncomputable def box113 : List (Fin 29) := [2,6,9,12,21,23,27]
private noncomputable def box114 : List (Fin 29) := [2,7,9,15,20,21,27]
private noncomputable def box115 : List (Fin 29) := [3,4,7,13,21,23,28]
private noncomputable def box116 : List (Fin 29) := [2,6,9,13,18,22,28]
private noncomputable def box117 : List (Fin 29) := [3,5,7,13,20,24,27]
private noncomputable def box118 : List (Fin 29) := [2,5,7,16,21,22,28]
private noncomputable def box119 : List (Fin 29) := [2,7,11,13,16,22,28]
private noncomputable def box120 : List (Fin 29) := [6,7,11,13,16,21,26]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(2059,box101),(2262,box16),(1943,box18),(203,box102),(319,box103),(58,box104),(464,box105),(87,box106),(145,box107),(58,box108),(406,box109),(29,box110),(783,box111),(203,box112),(174,box113),(29,box114),(812,box17),(580,box115),(174,box116),(29,box117),(145,box118),(58,box119),(290,box120),(464,box15)] [] 2842
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box121 : List (Fin 29) := [2,6,9,16,18,21,24]
private noncomputable def pos20 := box121 :: pos18
private noncomputable def neg20 := box121 :: neg1
private noncomputable def mask20 := fullMask 1 box121 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box121 ||| a) eq18
private noncomputable def box122 : List (Fin 29) := [2,5,8,12,19,23,28]
private noncomputable def box123 : List (Fin 29) := [1,5,11,13,20,23,27]
private noncomputable def box124 : List (Fin 29) := [5,7,10,15,19,20,25]
private noncomputable def box125 : List (Fin 29) := [1,5,9,13,19,23,28]
private noncomputable def box126 : List (Fin 29) := [1,7,12,14,18,23,26]
private noncomputable def box127 : List (Fin 29) := [3,7,10,15,19,20,26]
private noncomputable def box128 : List (Fin 29) := [2,5,10,13,15,25,28]
private noncomputable def box129 : List (Fin 29) := [3,6,10,13,15,22,28]
private noncomputable def box130 : List (Fin 29) := [4,8,11,12,15,22,27]
private noncomputable def box131 : List (Fin 29) := [3,8,12,13,15,20,28]
private noncomputable def box132 : List (Fin 29) := [1,7,10,12,16,25,28]
private noncomputable def box133 : List (Fin 29) := [5,7,11,13,15,23,26]
private noncomputable def box134 : List (Fin 29) := [4,7,10,14,19,21,25]
private noncomputable def box135 : List (Fin 29) := [3,5,10,13,19,23,26]
private noncomputable def box136 : List (Fin 29) := [3,5,11,15,19,22,25]
private noncomputable def box137 : List (Fin 29) := [3,8,11,12,15,23,27]
private noncomputable def box138 : List (Fin 29) := [4,7,12,14,15,19,28]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(435,box16),(638,box121),(377,box18),(87,box122),(174,box123),(87,box124),(58,box15),(174,box125),(232,box126),(29,box127),(87,box128),(174,box129),(174,box130),(87,box131),(174,box132),(29,box133),(174,box134),(87,box135),(29,box136),(29,box137),(29,box138)] [] 812
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box139 : List (Fin 29) := [1,9,11,14,21,22,25]
private noncomputable def box140 : List (Fin 29) := [1,9,10,14,16,21,28]
private noncomputable def box141 : List (Fin 29) := [1,9,10,12,19,24,26]
private noncomputable def box142 : List (Fin 29) := [2,5,6,14,20,24,27]
private noncomputable def box143 : List (Fin 29) := [4,9,11,15,18,20,23]
private noncomputable def box144 : List (Fin 29) := [5,8,11,14,19,20,23]
private noncomputable def box145 : List (Fin 29) := [3,5,14,16,18,21,25]
private noncomputable def box146 : List (Fin 29) := [3,5,10,16,18,23,25]
private noncomputable def box147 : List (Fin 29) := [3,5,12,13,17,19,28]
private noncomputable def box148 : List (Fin 29) := [1,6,9,12,16,24,28]
private noncomputable def box149 : List (Fin 29) := [1,5,9,13,16,24,28]
private noncomputable def box150 : List (Fin 29) := [1,5,8,13,16,25,28]
private noncomputable def box151 : List (Fin 29) := [1,7,13,14,19,23,25]
private noncomputable def box152 : List (Fin 29) := [2,6,10,14,18,21,27]
private noncomputable def box153 : List (Fin 29) := [2,5,10,12,18,23,27]
private noncomputable def box154 : List (Fin 29) := [3,7,9,12,15,23,27]
private noncomputable def box155 : List (Fin 29) := [3,7,10,13,18,21,26]
private noncomputable def box156 : List (Fin 29) := [4,7,10,12,15,24,26]
private noncomputable def box157 : List (Fin 29) := [5,7,11,14,15,21,26]
private noncomputable def box158 : List (Fin 29) := [5,6,10,15,19,21,25]
private noncomputable def box159 : List (Fin 29) := [2,4,6,12,19,25,28]
private noncomputable def box160 : List (Fin 29) := [3,7,13,15,19,21,23]
private noncomputable def box161 : List (Fin 29) := [5,7,11,13,17,21,25]
private noncomputable def box162 : List (Fin 29) := [2,6,12,13,19,24,25]
private noncomputable def box163 : List (Fin 29) := [2,7,11,15,19,22,25]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(10121,box139),(23258,box140),(551,box141),(11658,box142),(193430,box16),(63974,box143),(12296,box144),(1566,box145),(30827,box146),(14239,box147),(87928,box18),(122438,box148),(27637,box149),(75632,box150),(21721,box151),(86942,box152),(61451,box153),(33379,box154),(55709,box155),(5800,box156),(25868,box157),(16820,box158),(18154,box159),(57710,box160),(3364,box161),(25346,box162),(77807,box163)] [] 281358
private theorem checked22 : leaf22.checkCount tally 6 376740 mask20 pos20 neg1 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq20 checked22
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg1 := SignCertificate.splitExcludes box121 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg1 := SignCertificate.splitExcludes box101 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg1 := SignCertificate.splitExcludes box79 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg1 := SignCertificate.splitExcludes box70 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg1 := SignCertificate.splitExcludes box62 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg1 := SignCertificate.splitExcludes box51 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg1 := SignCertificate.splitExcludes box38 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg1 := SignCertificate.splitExcludes box32 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 neg1 := SignCertificate.splitExcludes box24 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.splitExcludes box19 (by decide) ok4 ok3
private noncomputable def box164 : List (Fin 29) := [1,3,6,9,18,22,27]
private noncomputable def pos23 := box164 :: pos1
private noncomputable def neg23 := box164 :: neg0
private noncomputable def mask23 := fullMask 1 box164 ||| mask1
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box164 ||| a) eq1
private noncomputable def box165 : List (Fin 29) := [6,10,12,13,17,20,26]
private noncomputable def box166 : List (Fin 29) := [10,11,12,14,15,21,26]
private noncomputable def box167 : List (Fin 29) := [5,10,12,15,17,20,25]
private noncomputable def box168 : List (Fin 29) := [4,11,13,14,17,21,25]
private noncomputable def box169 : List (Fin 29) := [2,8,13,15,17,25,26]
private noncomputable def box170 : List (Fin 29) := [2,9,12,14,17,21,28]
private noncomputable def box171 : List (Fin 29) := [2,8,12,15,17,21,28]
private noncomputable def box172 : List (Fin 29) := [2,11,14,15,19,21,26]
private noncomputable def box173 : List (Fin 29) := [5,8,11,14,15,25,26]
private noncomputable def box174 : List (Fin 29) := [4,11,12,14,16,21,26]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(2320,box164),(29,box165),(174,box166),(899,box17),(261,box16),(377,box167),(348,box168),(145,box169),(261,box15),(87,box170),(174,box171),(116,box172),(174,box173),(522,box174)] [] 1421
private theorem checked24 : leaf24.checkCount tally 6 376740 mask1 pos1 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos1 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq1 checked24
private noncomputable def box175 : List (Fin 29) := [0,5,9,13,19,21,28]
private noncomputable def pos25 := box175 :: pos23
private noncomputable def neg25 := box175 :: neg0
private noncomputable def mask25 := fullMask 1 box175 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box175 ||| a) eq23
private noncomputable def box176 : List (Fin 29) := [2,6,11,12,16,20,26]
private noncomputable def pos26 := box176 :: pos23
private noncomputable def neg26 := box176 :: neg25
private noncomputable def mask26 := fullMask 1 box176 ||| mask23
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box176 ||| a) eq23
private noncomputable def box177 : List (Fin 29) := [4,6,11,15,19,23,25]
private noncomputable def box178 : List (Fin 29) := [3,9,10,14,16,23,27]
private noncomputable def box179 : List (Fin 29) := [3,6,9,14,18,24,27]
private noncomputable def box180 : List (Fin 29) := [3,9,12,15,18,19,28]
private noncomputable def box181 : List (Fin 29) := [3,8,13,15,18,19,28]
private noncomputable def box182 : List (Fin 29) := [3,9,11,16,18,22,25]
private noncomputable def box183 : List (Fin 29) := [3,10,15,17,19,21,24]
private noncomputable def box184 : List (Fin 29) := [4,8,10,14,18,23,25]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(696,box16),(29,box177),(29,box178),(87,box179),(1247,box176),(58,box180),(58,box181),(696,box175),(609,box15),(87,box182),(58,box183),(667,box17),(87,box184)] [(1044,box2)] 812
private theorem checked27 : leaf27.checkCount tally 6 376740 mask23 pos23 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos23 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq23 checked27
private noncomputable def box185 : List (Fin 29) := [3,7,10,11,12,16,26]
private noncomputable def pos28 := box185 :: pos26
private noncomputable def neg28 := box185 :: neg25
private noncomputable def mask28 := fullMask 1 box185 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box185 ||| a) eq26
private noncomputable def box186 : List (Fin 29) := [2,5,10,14,18,24,28]
private noncomputable def box187 : List (Fin 29) := [2,6,11,15,18,24,27]
private noncomputable def box188 : List (Fin 29) := [2,6,12,15,18,23,27]
private noncomputable def box189 : List (Fin 29) := [5,6,13,15,21,22,24]
private noncomputable def box190 : List (Fin 29) := [4,5,14,15,19,24,25]
private noncomputable def box191 : List (Fin 29) := [2,9,14,15,18,24,25]
private noncomputable def box192 : List (Fin 29) := [2,3,14,15,22,24,28]
private noncomputable def box193 : List (Fin 29) := [3,6,13,17,18,24,25]
private noncomputable def box194 : List (Fin 29) := [3,6,10,18,20,23,25]
private noncomputable def box195 : List (Fin 29) := [2,6,13,16,21,24,25]
private noncomputable def box196 : List (Fin 29) := [4,6,11,14,20,23,25]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(4176,box16),(4002,box185),(116,box186),(203,box187),(2001,box188),(116,box189),(29,box190),(1276,box191),(4698,box175),(1508,box17),(464,box192),(870,box15),(348,box193),(464,box194),(1218,box195),(1073,box196)] [(696,box2)] 5278
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box197 : List (Fin 29) := [2,5,10,11,14,18,28]
private noncomputable def pos30 := box197 :: pos28
private noncomputable def neg30 := box197 :: neg25
private noncomputable def mask30 := fullMask 1 box197 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box197 ||| a) eq28
private noncomputable def box198 : List (Fin 29) := [3,7,9,16,21,23,25]
private noncomputable def box199 : List (Fin 29) := [3,6,12,15,16,24,27]
private noncomputable def box200 : List (Fin 29) := [5,9,12,13,15,21,27]
private noncomputable def box201 : List (Fin 29) := [3,6,9,12,21,24,27]
private noncomputable def box202 : List (Fin 29) := [3,9,12,13,19,23,25]
private noncomputable def box203 : List (Fin 29) := [3,8,12,15,20,21,25]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(29,box198),(203,box16),(203,box197),(116,box17),(58,box199),(29,box200),(87,box15),(29,box201),(58,box202),(29,box203)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box204 : List (Fin 29) := [1,5,7,14,16,22,25]
private noncomputable def pos32 := box204 :: pos30
private noncomputable def neg32 := box204 :: neg25
private noncomputable def mask32 := fullMask 1 box204 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box204 ||| a) eq30
private noncomputable def box205 : List (Fin 29) := [2,8,11,15,19,21,27]
private noncomputable def box206 : List (Fin 29) := [3,9,10,13,19,21,27]
private noncomputable def box207 : List (Fin 29) := [3,9,11,12,15,24,28]
private noncomputable def box208 : List (Fin 29) := [3,10,12,13,15,24,27]
private noncomputable def box209 : List (Fin 29) := [4,10,12,15,19,20,24]
private noncomputable def box210 : List (Fin 29) := [3,8,9,12,18,24,27]
private noncomputable def box211 : List (Fin 29) := [3,10,12,16,18,19,27]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(174,box16),(319,box204),(29,box205),(29,box206),(145,box175),(58,box207),(29,box208),(29,box209),(58,box210),(29,box211)] [(58,box8)] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box212 : List (Fin 29) := [1,2,5,12,18,25,27]
private noncomputable def pos34 := box212 :: pos32
private noncomputable def neg34 := box212 :: neg25
private noncomputable def mask34 := fullMask 1 box212 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box212 ||| a) eq32
private noncomputable def box213 : List (Fin 29) := [7,10,11,15,16,21,24]
private noncomputable def box214 : List (Fin 29) := [4,9,13,14,17,22,24]
private noncomputable def box215 : List (Fin 29) := [6,9,11,14,17,19,26]
private noncomputable def box216 : List (Fin 29) := [3,8,10,14,16,23,27]
private noncomputable def box217 : List (Fin 29) := [3,7,10,13,16,23,28]
private noncomputable def box218 : List (Fin 29) := [7,10,13,15,17,20,23]
private noncomputable def box219 : List (Fin 29) := [3,9,10,13,15,23,28]
private noncomputable def box220 : List (Fin 29) := [6,11,13,15,16,20,24]
private noncomputable def box221 : List (Fin 29) := [6,8,11,15,18,20,24]
private noncomputable def box222 : List (Fin 29) := [3,9,12,15,19,22,24]
private noncomputable def box223 : List (Fin 29) := [8,9,11,14,16,22,24]
private noncomputable def box224 : List (Fin 29) := [3,7,9,14,20,23,26]
private noncomputable def box225 : List (Fin 29) := [4,9,11,15,18,21,24]
private noncomputable def box226 : List (Fin 29) := [3,6,11,14,19,23,26]
private noncomputable def box227 : List (Fin 29) := [3,7,9,14,17,23,27]
private noncomputable def box228 : List (Fin 29) := [3,7,11,14,16,23,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(1653,box212),(1247,box16),(783,box175),(725,box213),(261,box214),(29,box215),(29,box216),(522,box217),(29,box218),(319,box219),(145,box220),(261,box221),(29,box222),(87,box223),(174,box224),(116,box225),(377,box226),(58,box227),(116,box228)] [(232,box1)] 1624
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box229 : List (Fin 29) := [3,5,9,12,15,21,25]
private noncomputable def pos36 := box229 :: pos34
private noncomputable def neg36 := box229 :: neg25
private noncomputable def mask36 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,14,17,24,27] [1,3,6,9,18,22,27] [2,6,11,12,16,20,26] [3,7,10,11,12,16,26] [2,5,10,11,14,18,28] [1,5,7,14,16,22,25] [1,2,5,12,18,25,27] [3,5,9,12,15,21,25]
private theorem cached36 : fullMask 1 box229 ||| mask34 = mask36 := by decide +kernel
private theorem eq36 : fullUnion 1 pos36 = mask36 := (congrArg (fun a => fullMask 1 box229 ||| a) eq34).trans cached36
private noncomputable def box230 : List (Fin 29) := [2,6,11,14,18,24,27]
private noncomputable def box231 : List (Fin 29) := [2,7,9,13,18,23,28]
private noncomputable def box232 : List (Fin 29) := [4,9,11,14,17,19,27]
private noncomputable def box233 : List (Fin 29) := [2,8,11,16,18,20,28]
private noncomputable def box234 : List (Fin 29) := [2,7,10,14,16,24,28]
private noncomputable def box235 : List (Fin 29) := [1,10,11,14,16,26,28]
private noncomputable def box236 : List (Fin 29) := [2,7,11,14,18,23,27]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(87,box230),(203,box229),(87,box17),(174,box16),(87,box175),(29,box231),(29,box232),(29,box233),(29,box234),(29,box235),(29,box15),(29,box236)] [] 203
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box237 : List (Fin 29) := [6,8,10,12,14,16,23]
private noncomputable def pos38 := box237 :: pos36
private noncomputable def neg38 := box237 :: neg25
private noncomputable def mask38 := fullMask 1 box237 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box237 ||| a) eq36
private noncomputable def box238 : List (Fin 29) := [2,3,12,18,22,24,27]
private noncomputable def box239 : List (Fin 29) := [2,3,11,15,21,24,28]
private noncomputable def box240 : List (Fin 29) := [2,3,13,17,18,25,28]
private noncomputable def box241 : List (Fin 29) := [2,3,11,18,19,24,28]
private noncomputable def box242 : List (Fin 29) := [2,3,12,13,23,25,28]
private noncomputable def box243 : List (Fin 29) := [3,6,11,13,19,24,26]
private noncomputable def box244 : List (Fin 29) := [3,7,11,13,20,24,25]
private noncomputable def box245 : List (Fin 29) := [2,7,11,15,19,21,27]
private noncomputable def box246 : List (Fin 29) := [2,12,13,16,18,21,25]
private noncomputable def box247 : List (Fin 29) := [2,4,12,14,21,24,27]
private noncomputable def box248 : List (Fin 29) := [2,3,14,17,20,25,27]
private noncomputable def box249 : List (Fin 29) := [2,3,11,16,24,25,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(899,box237),(638,box15),(406,box175),(928,box16),(87,box238),(232,box239),(58,box240),(261,box241),(58,box242),(87,box243),(174,box244),(145,box245),(29,box246),(87,box247),(29,box248),(29,box249),(58,box17)] [] 1015
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box250 : List (Fin 29) := [2,3,8,16,17,21,24]
private noncomputable def pos40 := box250 :: pos38
private noncomputable def neg40 := box250 :: neg25
private noncomputable def mask40 := fullMask 1 box250 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box250 ||| a) eq38
private noncomputable def box251 : List (Fin 29) := [4,7,10,12,20,22,26]
private noncomputable def box252 : List (Fin 29) := [4,6,10,12,18,25,26]
private noncomputable def box253 : List (Fin 29) := [4,6,10,12,14,26,28]
private noncomputable def box254 : List (Fin 29) := [1,8,11,14,19,23,27]
private noncomputable def box255 : List (Fin 29) := [4,9,11,14,18,20,25]
private noncomputable def box256 : List (Fin 29) := [4,8,11,14,15,23,26]
private noncomputable def box257 : List (Fin 29) := [1,6,11,14,20,24,27]
private noncomputable def box258 : List (Fin 29) := [6,7,11,12,15,23,27]
private noncomputable def box259 : List (Fin 29) := [1,7,12,15,20,23,26]
private noncomputable def box260 : List (Fin 29) := [4,6,12,13,18,22,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(203,box250),(87,box15),(174,box175),(29,box251),(29,box252),(29,box253),(58,box254),(58,box255),(29,box256),(29,box257),(29,box258),(58,box259),(29,box260)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box261 : List (Fin 29) := [1,3,6,11,18,23,28]
private noncomputable def pos42 := box261 :: pos40
private noncomputable def neg42 := box261 :: neg25
private noncomputable def mask42 := fullMask 1 box261 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box261 ||| a) eq40
private noncomputable def box262 : List (Fin 29) := [2,9,12,14,16,22,27]
private noncomputable def box263 : List (Fin 29) := [2,7,10,13,17,24,27]
private noncomputable def box264 : List (Fin 29) := [4,9,12,14,16,20,26]
private noncomputable def box265 : List (Fin 29) := [2,9,13,16,20,21,24]
private noncomputable def box266 : List (Fin 29) := [5,9,12,14,15,22,25]
private noncomputable def box267 : List (Fin 29) := [4,9,10,14,20,21,24]
private noncomputable def box268 : List (Fin 29) := [5,8,14,15,16,21,24]
private noncomputable def box269 : List (Fin 29) := [5,8,12,13,16,22,25]
private noncomputable def box270 : List (Fin 29) := [2,9,12,14,19,21,26]
private noncomputable def box271 : List (Fin 29) := [7,10,13,15,16,19,24]
private noncomputable def box272 : List (Fin 29) := [4,10,11,15,16,21,25]
private noncomputable def box273 : List (Fin 29) := [5,9,10,13,16,20,27]
private noncomputable def box274 : List (Fin 29) := [2,9,14,15,18,21,25]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(406,box261),(232,box16),(174,box15),(29,box262),(174,box263),(29,box264),(29,box265),(29,box266),(87,box267),(58,box268),(116,box269),(145,box270),(58,box271),(58,box272),(29,box273),(29,box274)] [] 406
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box275 : List (Fin 29) := [2,10,12,14,16,19,24]
private noncomputable def pos44 := box275 :: pos42
private noncomputable def neg44 := box275 :: neg25
private noncomputable def mask44 := fullMask 1 box275 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box275 ||| a) eq42
private noncomputable def box276 : List (Fin 29) := [1,5,11,15,21,23,27]
private noncomputable def box277 : List (Fin 29) := [3,8,11,13,16,23,26]
private noncomputable def box278 : List (Fin 29) := [3,7,11,13,17,23,26]
private noncomputable def box279 : List (Fin 29) := [3,7,11,14,17,22,26]
private noncomputable def box280 : List (Fin 29) := [4,6,7,12,21,23,27]
private noncomputable def box281 : List (Fin 29) := [2,8,10,15,17,23,26]
private noncomputable def box282 : List (Fin 29) := [3,4,11,15,20,23,26]
private noncomputable def box283 : List (Fin 29) := [4,6,8,11,17,23,28]
private noncomputable def box284 : List (Fin 29) := [3,6,7,11,22,25,27]
private noncomputable def box285 : List (Fin 29) := [3,6,11,13,20,23,25]
private noncomputable def box286 : List (Fin 29) := [3,7,11,12,22,23,25]
private noncomputable def box287 : List (Fin 29) := [3,6,9,11,18,23,28]
private noncomputable def box288 : List (Fin 29) := [3,6,12,14,15,24,27]
private noncomputable def box289 : List (Fin 29) := [5,6,9,12,15,26,27]
private noncomputable def box290 : List (Fin 29) := [3,6,12,13,16,23,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(116,box276),(3161,box15),(2871,box175),(638,box277),(261,box278),(203,box279),(232,box280),(116,box281),(4350,box275),(348,box282),(290,box283),(3596,box16),(435,box284),(696,box285),(174,box286),(1305,box287),(116,box288),(116,box289),(290,box290)] [(812,box2)] 4466
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box291 : List (Fin 29) := [3,9,11,14,16,21,24]
private noncomputable def pos46 := box291 :: pos44
private noncomputable def neg46 := box291 :: neg25
private noncomputable def mask46 := fullMask 1 box291 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box291 ||| a) eq44
private noncomputable def box292 : List (Fin 29) := [3,6,10,12,16,23,27]
private noncomputable def box293 : List (Fin 29) := [2,6,9,13,15,24,28]
private noncomputable def box294 : List (Fin 29) := [2,8,11,14,18,20,27]
private noncomputable def box295 : List (Fin 29) := [5,7,11,14,18,19,25]
private noncomputable def box296 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def box297 : List (Fin 29) := [2,4,12,13,17,23,28]
private noncomputable def box298 : List (Fin 29) := [2,7,10,13,18,23,26]
private noncomputable def box299 : List (Fin 29) := [1,6,10,12,19,23,28]
private noncomputable def box300 : List (Fin 29) := [2,7,11,13,19,23,25]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(174,box16),(58,box175),(58,box292),(145,box291),(58,box293),(29,box294),(116,box15),(29,box295),(29,box296),(29,box297),(29,box298),(58,box299),(29,box300)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box301 : List (Fin 29) := [1,7,8,12,15,24,28]
private noncomputable def box302 : List (Fin 29) := [1,6,14,16,17,23,25]
private noncomputable def box303 : List (Fin 29) := [1,6,13,16,18,21,26]
private noncomputable def box304 : List (Fin 29) := [2,6,13,15,19,20,25]
private noncomputable def box305 : List (Fin 29) := [2,4,5,12,21,24,28]
private noncomputable def box306 : List (Fin 29) := [2,3,4,17,21,25,28]
private noncomputable def box307 : List (Fin 29) := [5,6,10,11,17,19,27]
private noncomputable def box308 : List (Fin 29) := [4,9,11,12,18,22,23]
private noncomputable def box309 : List (Fin 29) := [7,10,11,12,18,19,23]
private noncomputable def box310 : List (Fin 29) := [0,6,10,14,21,22,28]
private noncomputable def box311 : List (Fin 29) := [0,8,14,15,16,22,28]
private noncomputable def box312 : List (Fin 29) := [2,3,10,14,20,22,27]
private noncomputable def box313 : List (Fin 29) := [2,3,9,14,21,22,27]
private noncomputable def box314 : List (Fin 29) := [2,3,8,13,21,23,27]
private noncomputable def box315 : List (Fin 29) := [2,3,11,14,19,24,26]
private noncomputable def box316 : List (Fin 29) := [3,7,10,12,14,25,26]
private noncomputable def box317 : List (Fin 29) := [5,7,10,12,14,24,25]
private noncomputable def box318 : List (Fin 29) := [4,9,10,12,14,24,25]
private noncomputable def box319 : List (Fin 29) := [4,7,10,13,16,18,27]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(18415,box301),(27956,box302),(1334,box303),(3741,box304),(1740,box305),(2610,box306),(13514,box307),(8439,box308),(5713,box309),(23954,box175),(58,box310),(928,box311),(22765,box16),(3103,box312),(12412,box313),(5597,box314),(18879,box315),(4727,box316),(5771,box317),(2900,box318),(13079,box319)] [] 47705
private theorem checked48 : leaf48.checkCount tally 6 376740 mask46 pos46 neg25 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq46 checked48
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg25 := SignCertificate.splitExcludes box291 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg25 := SignCertificate.splitExcludes box275 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg25 := SignCertificate.splitExcludes box261 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg25 := SignCertificate.splitExcludes box250 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg25 := SignCertificate.splitExcludes box237 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg25 := SignCertificate.splitExcludes box229 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg25 := SignCertificate.splitExcludes box212 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg25 := SignCertificate.splitExcludes box204 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg25 := SignCertificate.splitExcludes box197 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg25 := SignCertificate.splitExcludes box185 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.splitExcludes box176 (by decide) ok28 ok27
private noncomputable def box320 : List (Fin 29) := [3,6,9,11,12,21,25]
private noncomputable def pos49 := box320 :: pos25
private noncomputable def neg49 := box320 :: neg0
private noncomputable def mask49 := fullMask 1 box320 ||| mask25
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box320 ||| a) eq25
private noncomputable def box321 : List (Fin 29) := [2,9,10,14,17,22,28]
private noncomputable def box322 : List (Fin 29) := [2,5,10,16,18,23,28]
private noncomputable def box323 : List (Fin 29) := [2,4,13,14,19,24,28]
private noncomputable def box324 : List (Fin 29) := [2,9,12,15,18,20,28]
private noncomputable def box325 : List (Fin 29) := [2,5,11,15,19,24,27]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(145,box16),(203,box320),(29,box37),(58,box321),(29,box322),(145,box17),(116,box15),(29,box323),(58,box324),(29,box325)] [] 203
private theorem checked50 : leaf50.checkCount tally 6 376740 mask25 pos25 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos25 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq25 checked50
private noncomputable def box326 : List (Fin 29) := [2,3,11,14,16,21,23]
private noncomputable def pos51 := box326 :: pos49
private noncomputable def neg51 := box326 :: neg0
private noncomputable def mask51 := fullMask 1 box326 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box326 ||| a) eq49
private noncomputable def box327 : List (Fin 29) := [5,7,9,12,15,24,28]
private noncomputable def box328 : List (Fin 29) := [5,8,10,12,19,24,25]
private noncomputable def box329 : List (Fin 29) := [1,8,10,13,19,26,28]
private noncomputable def box330 : List (Fin 29) := [1,8,12,13,18,25,28]
private noncomputable def box331 : List (Fin 29) := [4,6,10,12,18,22,28]
private noncomputable def box332 : List (Fin 29) := [6,9,10,12,16,20,28]
private noncomputable def box333 : List (Fin 29) := [5,6,10,13,15,23,28]
private noncomputable def box334 : List (Fin 29) := [6,8,9,13,19,20,27]
private noncomputable def box335 : List (Fin 29) := [6,9,12,13,19,21,24]
private noncomputable def box336 : List (Fin 29) := [3,6,10,12,19,24,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(145,box16),(203,box326),(29,box327),(29,box328),(58,box329),(29,box330),(29,box17),(145,box15),(29,box331),(29,box332),(29,box333),(29,box334),(29,box335),(29,box336)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box337 : List (Fin 29) := [0,7,11,12,17,24,26]
private noncomputable def pos53 := box337 :: pos51
private noncomputable def neg53 := box337 :: neg0
private noncomputable def mask53 := fullMask 1 box337 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box337 ||| a) eq51
private noncomputable def box338 : List (Fin 29) := [2,9,10,13,16,19,23]
private noncomputable def pos54 := box338 :: pos51
private noncomputable def neg54 := box338 :: neg53
private noncomputable def mask54 := fullMask 1 box338 ||| mask51
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box338 ||| a) eq51
private noncomputable def box339 : List (Fin 29) := [4,5,6,14,22,25,28]
private noncomputable def box340 : List (Fin 29) := [3,5,10,11,21,24,28]
private noncomputable def box341 : List (Fin 29) := [3,6,12,14,15,24,28]
private noncomputable def box342 : List (Fin 29) := [3,5,12,14,19,21,28]
private noncomputable def box343 : List (Fin 29) := [3,6,11,14,20,21,27]
private noncomputable def box344 : List (Fin 29) := [1,6,10,14,21,24,28]
private noncomputable def box345 : List (Fin 29) := [3,5,8,12,20,24,28]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(29,box339),(174,box16),(232,box338),(145,box15),(29,box340),(58,box341),(29,box342),(29,box343),(29,box344),(29,box345),(58,box337)] [] 203
private theorem checked55 : leaf55.checkCount tally 6 376740 mask51 pos51 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos51 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq51 checked55
private noncomputable def box346 : List (Fin 29) := [0,11,12,14,18,22,23]
private noncomputable def pos56 := box346 :: pos54
private noncomputable def neg56 := box346 :: neg53
private noncomputable def mask56 := fullMask 1 box346 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box346 ||| a) eq54
private noncomputable def box347 : List (Fin 29) := [3,5,8,10,16,19,27]
private noncomputable def pos57 := box347 :: pos54
private noncomputable def neg57 := box347 :: neg56
private noncomputable def mask57 := fullMask 1 box347 ||| mask54
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box347 ||| a) eq54
private noncomputable def box348 : List (Fin 29) := [2,7,12,13,20,21,28]
private noncomputable def box349 : List (Fin 29) := [2,8,11,13,15,25,28]
private noncomputable def box350 : List (Fin 29) := [2,6,9,15,21,24,26]
private noncomputable def box351 : List (Fin 29) := [4,6,14,15,19,21,25]
private noncomputable def box352 : List (Fin 29) := [2,6,13,15,21,24,25]
private noncomputable def box353 : List (Fin 29) := [2,4,11,13,20,24,28]
private noncomputable def box354 : List (Fin 29) := [2,6,7,13,21,25,28]
private noncomputable def box355 : List (Fin 29) := [2,5,9,14,20,23,28]
private noncomputable def box356 : List (Fin 29) := [1,6,9,14,20,25,28]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(1769,box347),(1131,box16),(609,box15),(1044,box346),(377,box348),(58,box349),(493,box337),(145,box350),(87,box351),(725,box352),(261,box353),(29,box354),(29,box355),(116,box356)] [(145,box2)] 1624
private theorem checked58 : leaf58.checkCount tally 6 376740 mask54 pos54 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos54 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq54 checked58
private noncomputable def box357 : List (Fin 29) := [2,3,6,8,16,25,28]
private noncomputable def pos59 := box357 :: pos57
private noncomputable def neg59 := box357 :: neg56
private noncomputable def mask59 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,14,17,24,27] [1,3,6,9,18,22,27] [0,5,9,13,19,21,28] [3,6,9,11,12,21,25] [2,3,11,14,16,21,23] [2,9,10,13,16,19,23] [3,5,8,10,16,19,27] [2,3,6,8,16,25,28]
private theorem cached59 : fullMask 1 box357 ||| mask57 = mask59 := by decide +kernel
private theorem eq59 : fullUnion 1 pos59 = mask59 := (congrArg (fun a => fullMask 1 box357 ||| a) eq57).trans cached59
private noncomputable def box358 : List (Fin 29) := [4,5,10,14,18,21,28]
private noncomputable def box359 : List (Fin 29) := [4,5,10,15,20,21,27]
private noncomputable def box360 : List (Fin 29) := [6,8,10,14,17,19,27]
private noncomputable def box361 : List (Fin 29) := [4,9,13,15,17,21,24]
private noncomputable def box362 : List (Fin 29) := [5,9,12,14,17,21,24]
private noncomputable def box363 : List (Fin 29) := [5,8,13,14,19,20,24]
private noncomputable def box364 : List (Fin 29) := [5,9,12,13,19,21,24]
private noncomputable def box365 : List (Fin 29) := [3,9,14,15,19,21,24]
private noncomputable def box366 : List (Fin 29) := [1,7,10,14,21,24,27]
private noncomputable def box367 : List (Fin 29) := [2,9,10,15,19,21,27]
private noncomputable def box368 : List (Fin 29) := [5,7,10,13,18,21,26]
private noncomputable def box369 : List (Fin 29) := [4,6,10,15,19,20,27]
private noncomputable def box370 : List (Fin 29) := [5,9,10,13,15,20,28]
private noncomputable def box371 : List (Fin 29) := [4,7,10,13,19,21,26]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(29,box358),(174,box359),(870,box357),(290,box15),(145,box17),(667,box346),(551,box16),(348,box337),(29,box360),(29,box361),(58,box362),(58,box363),(203,box364),(145,box365),(29,box366),(145,box367),(29,box368),(116,box369),(116,box370),(174,box371)] [] 1015
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box372 : List (Fin 29) := [1,5,7,10,14,24,28]
private noncomputable def pos61 := box372 :: pos59
private noncomputable def neg61 := box372 :: neg56
private noncomputable def mask61 := fullMask 1 box372 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box372 ||| a) eq59
private noncomputable def box373 : List (Fin 29) := [3,10,12,15,18,20,25]
private noncomputable def box374 : List (Fin 29) := [3,9,12,15,17,21,25]
private noncomputable def box375 : List (Fin 29) := [3,6,11,13,16,25,27]
private noncomputable def box376 : List (Fin 29) := [2,6,11,16,19,21,27]
private noncomputable def box377 : List (Fin 29) := [4,9,12,15,18,19,25]
private noncomputable def box378 : List (Fin 29) := [2,6,12,16,19,23,25]
private noncomputable def box379 : List (Fin 29) := [3,9,13,15,16,21,26]
private noncomputable def box380 : List (Fin 29) := [2,9,12,13,19,21,27]
private noncomputable def box381 : List (Fin 29) := [3,6,9,13,18,23,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(174,box16),(203,box372),(29,box373),(58,box374),(58,box346),(29,box375),(87,box376),(29,box377),(58,box378),(29,box379),(29,box380),(58,box381)] [] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box382 : List (Fin 29) := [5,6,9,13,15,16,24]
private noncomputable def pos63 := box382 :: pos61
private noncomputable def neg63 := box382 :: neg56
private noncomputable def mask63 := fullMask 1 box382 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box382 ||| a) eq61
private noncomputable def box383 : List (Fin 29) := [2,5,10,13,19,23,28]
private noncomputable def box384 : List (Fin 29) := [2,3,7,18,23,25,28]
private noncomputable def box385 : List (Fin 29) := [2,3,10,14,21,25,28]
private noncomputable def box386 : List (Fin 29) := [2,3,11,16,21,23,28]
private noncomputable def box387 : List (Fin 29) := [1,3,10,19,23,26,27]
private noncomputable def box388 : List (Fin 29) := [3,9,12,14,18,19,27]
private noncomputable def box389 : List (Fin 29) := [2,3,9,17,19,26,28]
private noncomputable def box390 : List (Fin 29) := [2,7,10,15,19,21,27]
private noncomputable def box391 : List (Fin 29) := [3,6,11,13,17,21,28]
private noncomputable def box392 : List (Fin 29) := [3,6,9,14,18,21,28]
private noncomputable def box393 : List (Fin 29) := [3,7,10,12,18,21,28]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(87,box383),(1624,box16),(116,box384),(754,box385),(116,box386),(1421,box382),(29,box387),(58,box388),(841,box337),(638,box346),(174,box389),(377,box390),(116,box15),(29,box391),(174,box392),(174,box393)] [] 1624
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box394 : List (Fin 29) := [6,9,10,12,14,19,21]
private noncomputable def pos65 := box394 :: pos63
private noncomputable def neg65 := box394 :: neg56
private noncomputable def mask65 := fullMask 1 box394 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box394 ||| a) eq63
private noncomputable def box395 : List (Fin 29) := [1,3,10,16,22,24,28]
private noncomputable def box396 : List (Fin 29) := [2,5,12,15,16,23,28]
private noncomputable def box397 : List (Fin 29) := [3,5,12,15,19,22,25]
private noncomputable def box398 : List (Fin 29) := [2,3,12,16,22,23,27]
private noncomputable def box399 : List (Fin 29) := [1,3,13,16,19,25,28]
private noncomputable def box400 : List (Fin 29) := [2,3,11,16,19,24,28]
private noncomputable def box401 : List (Fin 29) := [2,6,10,13,16,24,28]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(58,box337),(203,box394),(145,box15),(29,box395),(203,box16),(29,box396),(29,box397),(58,box398),(29,box399),(58,box400),(58,box401)] [(58,box2)] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box402 : List (Fin 29) := [1,7,9,13,16,21,28]
private noncomputable def pos67 := box402 :: pos65
private noncomputable def neg67 := box402 :: neg56
private noncomputable def mask67 := fullMask 1 box402 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box402 ||| a) eq65
private noncomputable def box403 : List (Fin 29) := [3,6,9,11,19,23,27]
private noncomputable def box404 : List (Fin 29) := [3,5,8,13,19,23,27]
private noncomputable def box405 : List (Fin 29) := [3,6,11,13,19,22,25]
private noncomputable def box406 : List (Fin 29) := [3,6,9,13,16,24,27]
private noncomputable def box407 : List (Fin 29) := [4,6,12,14,16,19,28]
private noncomputable def box408 : List (Fin 29) := [3,5,10,14,15,24,28]
private noncomputable def box409 : List (Fin 29) := [3,5,12,15,18,20,27]
private noncomputable def box410 : List (Fin 29) := [2,4,11,14,19,23,27]
private noncomputable def box411 : List (Fin 29) := [2,5,10,12,19,24,27]
private noncomputable def box412 : List (Fin 29) := [3,6,11,15,18,21,25]
private noncomputable def box413 : List (Fin 29) := [2,4,10,15,19,23,27]
private noncomputable def box414 : List (Fin 29) := [3,5,12,14,18,23,25]
private noncomputable def box415 : List (Fin 29) := [4,8,12,14,18,20,24]
private noncomputable def box416 : List (Fin 29) := [4,8,10,15,16,20,26]
private noncomputable def box417 : List (Fin 29) := [3,8,10,14,18,20,26]
private noncomputable def box418 : List (Fin 29) := [3,6,9,14,18,22,26]
private noncomputable def box419 : List (Fin 29) := [2,6,11,13,18,23,26]
private noncomputable def box420 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box421 : List (Fin 29) := [3,5,10,15,16,23,27]
private noncomputable def box422 : List (Fin 29) := [3,9,12,15,18,20,24]
private noncomputable def box423 : List (Fin 29) := [3,6,10,15,17,23,25]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(261,box337),(638,box346),(29,box403),(87,box404),(29,box405),(348,box406),(2581,box16),(116,box407),(2726,box402),(609,box408),(58,box409),(261,box410),(1682,box411),(841,box412),(116,box413),(696,box15),(145,box414),(290,box415),(87,box416),(174,box417),(87,box418),(261,box419),(1131,box420),(174,box421),(261,box422),(609,box423)] [] 3451
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box424 : List (Fin 29) := [1,5,10,13,18,25,28]
private noncomputable def box425 : List (Fin 29) := [1,5,10,15,18,24,27]
private noncomputable def box426 : List (Fin 29) := [1,6,9,14,18,24,28]
private noncomputable def box427 : List (Fin 29) := [1,6,10,16,19,24,25]
private noncomputable def box428 : List (Fin 29) := [3,6,10,14,17,22,25]
private noncomputable def box429 : List (Fin 29) := [2,6,11,14,18,21,26]
private noncomputable def box430 : List (Fin 29) := [3,6,12,14,18,21,24]
private noncomputable def box431 : List (Fin 29) := [2,5,10,11,18,23,28]
private noncomputable def box432 : List (Fin 29) := [4,7,10,13,16,20,27]
private noncomputable def box433 : List (Fin 29) := [3,7,10,14,16,21,27]
private noncomputable def box434 : List (Fin 29) := [2,9,12,14,16,20,27]
private noncomputable def box435 : List (Fin 29) := [2,8,13,14,16,20,27]
private noncomputable def box436 : List (Fin 29) := [3,5,9,14,16,22,28]
private noncomputable def box437 : List (Fin 29) := [3,6,9,12,16,22,28]
private noncomputable def box438 : List (Fin 29) := [2,5,8,14,19,23,26]
private noncomputable def box439 : List (Fin 29) := [3,5,9,13,19,21,27]
private noncomputable def box440 : List (Fin 29) := [2,6,9,13,20,23,25]
private noncomputable def box441 : List (Fin 29) := [2,7,9,16,19,21,25]
private noncomputable def box442 : List (Fin 29) := [2,5,9,15,19,23,25]
private noncomputable def box443 : List (Fin 29) := [1,4,8,15,19,24,28]
private noncomputable def box444 : List (Fin 29) := [3,6,10,13,16,21,28]
private noncomputable def box445 : List (Fin 29) := [1,5,8,14,20,23,28]
private noncomputable def box446 : List (Fin 29) := [1,4,10,13,21,23,28]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(16791,box16),(58,box424),(2610,box425),(406,box426),(9541,box15),(1102,box427),(4408,box428),(4379,box429),(2929,box430),(4901,box431),(5249,box432),(5626,box433),(3161,box434),(2639,box435),(15544,box337),(435,box436),(3190,box437),(11919,box346),(29,box438),(7917,box439),(8091,box440),(3103,box441),(10440,box442),(14152,box443),(12238,box444),(812,box445),(551,box446)] [] 36743
private theorem checked69 : leaf69.checkCount tally 6 376740 mask67 pos67 neg56 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq67 checked69
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg56 := SignCertificate.splitExcludes box402 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg56 := SignCertificate.splitExcludes box394 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg56 := SignCertificate.splitExcludes box382 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg56 := SignCertificate.splitExcludes box372 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg56 := SignCertificate.splitExcludes box357 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.splitExcludes box347 (by decide) ok59 ok58
private noncomputable def box447 : List (Fin 29) := [2,5,6,11,15,20,28]
private noncomputable def pos70 := box447 :: pos56
private noncomputable def neg70 := box447 :: neg53
private noncomputable def mask70 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,14,17,24,27] [1,3,6,9,18,22,27] [0,5,9,13,19,21,28] [3,6,9,11,12,21,25] [2,3,11,14,16,21,23] [2,9,10,13,16,19,23] [0,11,12,14,18,22,23] [2,5,6,11,15,20,28]
private theorem cached70 : fullMask 1 box447 ||| mask56 = mask70 := by decide +kernel
private theorem eq70 : fullUnion 1 pos70 = mask70 := (congrArg (fun a => fullMask 1 box447 ||| a) eq56).trans cached70
private noncomputable def box448 : List (Fin 29) := [3,8,13,14,16,21,27]
private noncomputable def box449 : List (Fin 29) := [4,7,12,14,18,21,25]
private noncomputable def box450 : List (Fin 29) := [3,4,12,14,18,25,27]
private noncomputable def box451 : List (Fin 29) := [3,8,10,13,17,22,27]
private noncomputable def box452 : List (Fin 29) := [3,8,10,14,19,23,25]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(145,box16),(29,box448),(116,box17),(58,box15),(203,box447),(29,box449),(87,box337),(29,box450),(58,box451),(87,box452)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask56 pos56 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos56 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq56 checked71
private noncomputable def box453 : List (Fin 29) := [2,3,9,13,16,23,25]
private noncomputable def pos72 := box453 :: pos70
private noncomputable def neg72 := box453 :: neg53
private noncomputable def mask72 := fullMask 1 box453 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box453 ||| a) eq70
private noncomputable def box454 : List (Fin 29) := [4,7,10,14,15,21,28]
private noncomputable def box455 : List (Fin 29) := [5,6,11,14,17,19,28]
private noncomputable def box456 : List (Fin 29) := [5,6,12,14,15,21,28]
private noncomputable def box457 : List (Fin 29) := [1,10,12,15,19,21,28]
private noncomputable def box458 : List (Fin 29) := [4,6,10,14,19,20,27]
private noncomputable def box459 : List (Fin 29) := [6,8,10,15,18,21,24]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(203,box453),(29,box15),(203,box16),(145,box337),(29,box454),(58,box455),(58,box456),(29,box457),(29,box458),(58,box459)] [] 203
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box460 : List (Fin 29) := [2,6,10,12,16,19,26]
private noncomputable def pos74 := box460 :: pos72
private noncomputable def neg74 := box460 :: neg53
private noncomputable def mask74 := fullMask 1 box460 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box460 ||| a) eq72
private noncomputable def box461 : List (Fin 29) := [1,5,13,14,20,23,28]
private noncomputable def box462 : List (Fin 29) := [1,9,14,15,18,21,28]
private noncomputable def box463 : List (Fin 29) := [1,6,9,15,19,24,28]
private noncomputable def box464 : List (Fin 29) := [5,6,12,14,18,21,25]
private noncomputable def box465 : List (Fin 29) := [3,8,12,14,19,21,25]
private noncomputable def box466 : List (Fin 29) := [1,5,9,14,20,25,28]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(58,box461),(203,box16),(348,box460),(87,box15),(145,box17),(29,box462),(29,box56),(58,box463),(29,box464),(58,box465),(29,box466)] [(232,box2)] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box467 : List (Fin 29) := [5,7,9,11,14,18,23]
private noncomputable def pos76 := box467 :: pos74
private noncomputable def neg76 := box467 :: neg53
private noncomputable def mask76 := fullMask 1 box467 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box467 ||| a) eq74
private noncomputable def box468 : List (Fin 29) := [2,5,12,13,19,24,27]
private noncomputable def box469 : List (Fin 29) := [1,3,12,15,21,25,28]
private noncomputable def box470 : List (Fin 29) := [1,3,13,16,21,24,28]
private noncomputable def box471 : List (Fin 29) := [2,3,13,16,21,24,27]
private noncomputable def box472 : List (Fin 29) := [2,10,13,15,19,21,25]
private noncomputable def box473 : List (Fin 29) := [2,6,10,13,16,25,28]
private noncomputable def box474 : List (Fin 29) := [2,3,10,15,19,26,28]
private noncomputable def box475 : List (Fin 29) := [1,6,12,16,18,24,27]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(29,box468),(232,box467),(203,box16),(87,box469),(29,box470),(58,box471),(29,box472),(29,box15),(58,box473),(29,box474),(58,box475)] [] 203
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box476 : List (Fin 29) := [1,7,10,12,19,21,24]
private noncomputable def pos78 := box476 :: pos76
private noncomputable def neg78 := box476 :: neg53
private noncomputable def mask78 := fullMask 1 box476 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box476 ||| a) eq76
private noncomputable def box477 : List (Fin 29) := [5,6,11,13,16,20,28]
private noncomputable def box478 : List (Fin 29) := [5,6,12,14,16,20,27]
private noncomputable def box479 : List (Fin 29) := [2,9,13,15,16,23,26]
private noncomputable def box480 : List (Fin 29) := [2,4,11,14,18,23,28]
private noncomputable def box481 : List (Fin 29) := [3,5,13,14,15,23,28]
private noncomputable def box482 : List (Fin 29) := [3,6,11,15,18,22,25]
private noncomputable def box483 : List (Fin 29) := [3,6,12,14,16,22,27]
private noncomputable def box484 : List (Fin 29) := [2,5,12,16,18,23,26]
private noncomputable def box485 : List (Fin 29) := [3,6,11,14,17,23,26]
private noncomputable def box486 : List (Fin 29) := [2,6,12,13,17,22,28]
private noncomputable def box487 : List (Fin 29) := [2,5,9,15,17,23,28]
private noncomputable def box488 : List (Fin 29) := [2,6,11,14,16,25,27]
private noncomputable def box489 : List (Fin 29) := [3,6,9,13,16,25,27]
private noncomputable def box490 : List (Fin 29) := [2,5,9,14,16,26,28]
private noncomputable def box491 : List (Fin 29) := [3,8,11,13,16,20,28]
private noncomputable def box492 : List (Fin 29) := [2,6,9,14,19,23,27]
private noncomputable def box493 : List (Fin 29) := [3,5,9,14,18,23,27]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(1537,box16),(696,box15),(2233,box476),(174,box477),(145,box478),(319,box479),(696,box480),(290,box481),(522,box482),(29,box483),(29,box484),(145,box485),(145,box486),(406,box487),(377,box488),(638,box489),(203,box490),(319,box491),(58,box492),(290,box493)] [] 2233
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box494 : List (Fin 29) := [1,5,12,14,18,21,25]
private noncomputable def pos80 := box494 :: pos78
private noncomputable def neg80 := box494 :: neg53
private noncomputable def mask80 := fullMask 1 box494 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box494 ||| a) eq78
private noncomputable def box495 : List (Fin 29) := [3,6,11,15,16,20,28]
private noncomputable def box496 : List (Fin 29) := [3,6,10,13,16,23,27]
private noncomputable def box497 : List (Fin 29) := [2,7,10,13,16,23,28]
private noncomputable def box498 : List (Fin 29) := [6,8,10,13,16,19,27]
private noncomputable def box499 : List (Fin 29) := [4,7,9,13,15,23,27]
private noncomputable def box500 : List (Fin 29) := [3,6,8,11,19,24,27]
private noncomputable def box501 : List (Fin 29) := [3,5,7,11,19,24,28]
private noncomputable def box502 : List (Fin 29) := [6,9,10,14,15,19,27]
private noncomputable def box503 : List (Fin 29) := [2,4,9,15,19,24,27]
private noncomputable def box504 : List (Fin 29) := [2,7,9,15,17,23,27]
private noncomputable def box505 : List (Fin 29) := [3,7,9,12,15,23,28]
private noncomputable def box506 : List (Fin 29) := [3,8,10,11,15,23,28]
private noncomputable def box507 : List (Fin 29) := [2,6,9,15,16,23,28]
private noncomputable def box508 : List (Fin 29) := [2,7,10,15,19,22,26]
private noncomputable def box509 : List (Fin 29) := [2,5,10,15,19,22,27]
private noncomputable def box510 : List (Fin 29) := [3,6,9,11,20,23,27]
private noncomputable def box511 : List (Fin 29) := [3,9,13,15,18,20,24]
private noncomputable def box512 : List (Fin 29) := [3,7,11,15,18,19,27]
private noncomputable def box513 : List (Fin 29) := [3,6,9,11,16,24,28]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(696,box337),(2523,box16),(232,box17),(3451,box494),(58,box495),(232,box496),(1392,box497),(377,box498),(58,box499),(87,box500),(174,box501),(58,box502),(870,box503),(232,box504),(203,box505),(464,box506),(29,box507),(232,box508),(696,box509),(609,box510),(261,box511),(232,box512),(1131,box513)] [] 3451
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box514 : List (Fin 29) := [3,6,9,14,19,21,23]
private noncomputable def pos82 := box514 :: pos80
private noncomputable def neg82 := box514 :: neg53
private noncomputable def mask82 := fullMask 1 box514 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box514 ||| a) eq80
private noncomputable def box515 : List (Fin 29) := [3,9,11,13,16,20,27]
private noncomputable def box516 : List (Fin 29) := [2,8,10,13,16,22,28]
private noncomputable def box517 : List (Fin 29) := [2,10,12,13,16,22,27]
private noncomputable def box518 : List (Fin 29) := [1,9,13,15,18,20,28]
private noncomputable def box519 : List (Fin 29) := [5,9,12,14,15,20,25]
private noncomputable def box520 : List (Fin 29) := [1,6,11,13,16,25,28]
private noncomputable def box521 : List (Fin 29) := [2,4,10,12,18,24,28]
private noncomputable def box522 : List (Fin 29) := [2,5,8,13,20,24,27]
private noncomputable def box523 : List (Fin 29) := [1,7,11,13,16,24,28]
private noncomputable def box524 : List (Fin 29) := [1,5,11,13,21,24,27]
private noncomputable def box525 : List (Fin 29) := [2,11,13,16,18,20,25]
private noncomputable def box526 : List (Fin 29) := [2,10,13,16,19,20,25]
private noncomputable def box527 : List (Fin 29) := [2,10,14,15,16,20,27]
private noncomputable def box528 : List (Fin 29) := [1,5,11,15,16,25,28]
private noncomputable def box529 : List (Fin 29) := [4,8,11,13,16,19,27]
private noncomputable def box530 : List (Fin 29) := [2,8,11,13,16,23,27]
private noncomputable def box531 : List (Fin 29) := [2,5,9,13,20,23,27]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(609,box16),(957,box514),(406,box337),(58,box515),(232,box516),(174,box517),(29,box518),(116,box519),(551,box15),(58,box520),(377,box521),(58,box522),(116,box523),(58,box524),(58,box525),(29,box526),(29,box527),(203,box528),(29,box529),(29,box530),(29,box531)] [] 1015
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box532 : List (Fin 29) := [2,5,8,12,16,24,28]
private noncomputable def box533 : List (Fin 29) := [1,6,11,15,18,21,28]
private noncomputable def box534 : List (Fin 29) := [3,6,10,12,15,23,27]
private noncomputable def box535 : List (Fin 29) := [1,3,10,14,21,23,28]
private noncomputable def box536 : List (Fin 29) := [2,3,11,14,18,23,28]
private noncomputable def box537 : List (Fin 29) := [5,7,12,13,15,21,25]
private noncomputable def box538 : List (Fin 29) := [3,6,10,14,16,21,27]
private noncomputable def box539 : List (Fin 29) := [5,9,11,14,16,19,24]
private noncomputable def box540 : List (Fin 29) := [2,4,9,12,18,23,28]
private noncomputable def box541 : List (Fin 29) := [2,7,11,15,16,21,27]
private noncomputable def box542 : List (Fin 29) := [1,5,10,12,16,25,28]
private noncomputable def box543 : List (Fin 29) := [2,5,10,15,20,23,25]
private noncomputable def box544 : List (Fin 29) := [2,6,10,14,15,22,28]
private noncomputable def box545 : List (Fin 29) := [2,6,10,13,16,23,27]
private noncomputable def box546 : List (Fin 29) := [7,9,12,15,16,19,22]
private noncomputable def box547 : List (Fin 29) := [2,9,14,15,18,21,24]
private noncomputable def box548 : List (Fin 29) := [2,7,12,14,19,22,25]
private noncomputable def box549 : List (Fin 29) := [3,6,9,13,18,21,27]
private noncomputable def box550 : List (Fin 29) := [3,6,13,15,18,21,25]
private noncomputable def box551 : List (Fin 29) := [3,7,11,15,18,22,24]
private noncomputable def box552 : List (Fin 29) := [1,3,10,13,20,24,28]
private noncomputable def box553 : List (Fin 29) := [3,7,10,15,19,22,24]
private noncomputable def box554 : List (Fin 29) := [1,6,7,14,19,23,28]
private noncomputable def box555 : List (Fin 29) := [2,8,11,15,19,21,25]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(3132,box532),(57855,box16),(3132,box533),(7830,box534),(16501,box535),(145,box536),(22040,box15),(5945,box537),(18067,box337),(1334,box538),(35380,box539),(18067,box540),(2900,box541),(8004,box542),(1421,box543),(696,box544),(22359,box545),(2813,box546),(203,box547),(12064,box548),(19459,box549),(11513,box550),(1363,box551),(16646,box552),(1131,box553),(9599,box554),(14935,box555)] [] 75922
private theorem checked84 : leaf84.checkCount tally 6 376740 mask82 pos82 neg53 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq82 checked84
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg53 := SignCertificate.splitExcludes box514 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg53 := SignCertificate.splitExcludes box494 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg53 := SignCertificate.splitExcludes box476 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg53 := SignCertificate.splitExcludes box467 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg53 := SignCertificate.splitExcludes box460 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg53 := SignCertificate.splitExcludes box453 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos56 neg53 := SignCertificate.splitExcludes box447 (by decide) ok72 ok71
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg53 := SignCertificate.splitExcludes box346 (by decide) ok70 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.splitExcludes box338 (by decide) ok56 ok55
private noncomputable def box556 : List (Fin 29) := [6,9,11,12,13,16,19]
private noncomputable def pos85 := box556 :: pos53
private noncomputable def neg85 := box556 :: neg0
private noncomputable def mask85 := fullMask 1 box556 ||| mask53
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box556 ||| a) eq53
private noncomputable def box557 : List (Fin 29) := [1,3,13,18,23,24,28]
private noncomputable def box558 : List (Fin 29) := [2,3,10,15,21,26,28]
private noncomputable def box559 : List (Fin 29) := [2,3,10,17,20,25,28]
private noncomputable def box560 : List (Fin 29) := [2,3,9,19,23,24,28]
private noncomputable def box561 : List (Fin 29) := [2,6,12,14,21,23,26]
private noncomputable def box562 : List (Fin 29) := [2,6,10,14,20,23,27]
private noncomputable def box563 : List (Fin 29) := [2,3,14,16,20,24,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(232,box16),(232,box556),(58,box557),(29,box558),(174,box15),(29,box559),(58,box560),(29,box561),(29,box17),(29,box562),(29,box563)] [(87,box2)] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask53 pos53 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos53 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq53 checked86
private noncomputable def box564 : List (Fin 29) := [1,6,12,14,16,19,25]
private noncomputable def pos87 := box564 :: pos85
private noncomputable def neg87 := box564 :: neg0
private noncomputable def mask87 : Nat := unionDigits% 29 1 1 seedMask [0,3,11,14,17,24,27] [1,3,6,9,18,22,27] [0,5,9,13,19,21,28] [3,6,9,11,12,21,25] [2,3,11,14,16,21,23] [0,7,11,12,17,24,26] [6,9,11,12,13,16,19] [1,6,12,14,16,19,25]
private theorem cached87 : fullMask 1 box564 ||| mask85 = mask87 := by decide +kernel
private theorem eq87 : fullUnion 1 pos87 = mask87 := (congrArg (fun a => fullMask 1 box564 ||| a) eq85).trans cached87
private noncomputable def box565 : List (Fin 29) := [2,6,11,14,20,21,28]
private noncomputable def box566 : List (Fin 29) := [3,7,10,13,17,21,28]
private noncomputable def box567 : List (Fin 29) := [3,7,9,13,18,21,28]
private noncomputable def box568 : List (Fin 29) := [3,7,10,11,21,23,27]
private noncomputable def box569 : List (Fin 29) := [3,9,11,13,15,24,27]
private noncomputable def box570 : List (Fin 29) := [3,7,9,11,18,23,28]
private noncomputable def box571 : List (Fin 29) := [2,4,10,15,18,24,28]
private noncomputable def box572 : List (Fin 29) := [2,9,10,11,18,24,28]
private noncomputable def box573 : List (Fin 29) := [3,6,11,13,15,24,28]
private noncomputable def box574 : List (Fin 29) := [3,7,11,12,15,24,28]
private noncomputable def box575 : List (Fin 29) := [2,5,10,13,21,24,27]
private noncomputable def box576 : List (Fin 29) := [5,9,10,12,15,21,28]
private noncomputable def box577 : List (Fin 29) := [5,7,10,11,18,21,28]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(435,box565),(5191,box16),(5278,box564),(435,box566),(145,box75),(174,box567),(725,box568),(725,box569),(1160,box570),(348,box571),(116,box572),(203,box573),(290,box574),(638,box17),(1537,box575),(348,box576),(87,box15),(203,box577)] [(2059,box2)] 3857
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box578 : List (Fin 29) := [2,5,9,11,14,20,28]
private noncomputable def pos89 := box578 :: pos87
private noncomputable def neg89 := box578 :: neg0
private noncomputable def mask89 := fullMask 1 box578 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box578 ||| a) eq87
private noncomputable def box579 : List (Fin 29) := [3,6,10,15,17,22,27]
private noncomputable def box580 : List (Fin 29) := [3,10,13,16,18,19,26]
private noncomputable def box581 : List (Fin 29) := [3,10,11,12,18,21,27]
private noncomputable def box582 : List (Fin 29) := [3,6,10,11,19,25,27]
private noncomputable def box583 : List (Fin 29) := [3,6,8,13,19,24,27]
private noncomputable def box584 : List (Fin 29) := [3,10,11,13,18,23,25]
private noncomputable def box585 : List (Fin 29) := [3,6,12,15,18,24,25]
private noncomputable def box586 : List (Fin 29) := [5,10,11,13,16,19,27]
private noncomputable def box587 : List (Fin 29) := [4,11,12,16,18,19,25]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(522,box578),(232,box15),(319,box17),(377,box16),(29,box579),(29,box580),(29,box581),(29,box582),(58,box583),(87,box584),(29,box585),(29,box586),(29,box587)] [(116,box175)] 406
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box588 : List (Fin 29) := [1,6,9,13,19,21,24]
private noncomputable def pos91 := box588 :: pos89
private noncomputable def neg91 := box588 :: neg0
private noncomputable def mask91 := fullMask 1 box588 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box588 ||| a) eq89
private noncomputable def box589 : List (Fin 29) := [2,4,9,14,18,25,28]
private noncomputable def box590 : List (Fin 29) := [2,9,10,12,16,24,28]
private noncomputable def box591 : List (Fin 29) := [3,9,11,15,16,24,25]
private noncomputable def box592 : List (Fin 29) := [3,7,12,14,16,23,26]
private noncomputable def box593 : List (Fin 29) := [3,8,11,12,16,23,27]
private noncomputable def box594 : List (Fin 29) := [3,5,10,14,17,22,28]
private noncomputable def box595 : List (Fin 29) := [3,5,12,15,16,22,28]
private noncomputable def box596 : List (Fin 29) := [3,7,10,12,15,24,28]
private noncomputable def box597 : List (Fin 29) := [2,7,8,12,17,26,28]
private noncomputable def box598 : List (Fin 29) := [3,7,12,13,17,20,28]
private noncomputable def box599 : List (Fin 29) := [2,9,11,15,17,20,28]
private noncomputable def box600 : List (Fin 29) := [4,8,11,12,16,20,28]
private noncomputable def box601 : List (Fin 29) := [2,7,11,13,16,23,28]
private noncomputable def box602 : List (Fin 29) := [2,5,11,15,18,23,27]
private noncomputable def box603 : List (Fin 29) := [4,10,11,12,16,22,26]
private noncomputable def box604 : List (Fin 29) := [3,7,11,12,16,22,28]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(406,box589),(986,box16),(174,box590),(87,box591),(1798,box588),(580,box592),(406,box593),(638,box15),(348,box594),(58,box595),(58,box596),(29,box597),(58,box598),(203,box599),(203,box600),(58,box601),(580,box602),(29,box603),(29,box604)] [] 1624
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box605 : List (Fin 29) := [2,11,12,13,16,19,21]
private noncomputable def pos93 := box605 :: pos91
private noncomputable def neg93 := box605 :: neg0
private noncomputable def mask93 := fullMask 1 box605 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box605 ||| a) eq91
private noncomputable def box606 : List (Fin 29) := [1,7,9,14,19,24,28]
private noncomputable def box607 : List (Fin 29) := [3,6,8,13,16,24,28]
private noncomputable def box608 : List (Fin 29) := [1,6,10,12,23,24,28]
private noncomputable def box609 : List (Fin 29) := [5,6,9,12,16,23,27]
private noncomputable def box610 : List (Fin 29) := [3,9,10,14,20,23,24]
private noncomputable def box611 : List (Fin 29) := [3,6,10,14,18,23,26]
private noncomputable def box612 : List (Fin 29) := [3,6,10,13,15,24,28]
private noncomputable def box613 : List (Fin 29) := [3,6,9,10,18,25,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(203,box605),(232,box16),(29,box606),(174,box15),(58,box607),(58,box608),(29,box609),(29,box610),(58,box611),(29,box612),(29,box613)] [(87,box2)] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box614 : List (Fin 29) := [1,3,6,12,19,23,28]
private noncomputable def pos95 := box614 :: pos93
private noncomputable def neg95 := box614 :: neg0
private noncomputable def mask95 := fullMask 1 box614 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box614 ||| a) eq93
private noncomputable def box615 : List (Fin 29) := [2,7,9,14,17,24,27]
private noncomputable def box616 : List (Fin 29) := [5,9,11,15,17,21,23]
private noncomputable def box617 : List (Fin 29) := [7,10,11,13,15,21,25]
private noncomputable def box618 : List (Fin 29) := [4,9,11,14,15,21,26]
private noncomputable def box619 : List (Fin 29) := [4,8,11,13,16,21,26]
private noncomputable def box620 : List (Fin 29) := [2,7,13,15,17,21,27]
private noncomputable def box621 : List (Fin 29) := [2,8,14,16,18,21,25]
private noncomputable def box622 : List (Fin 29) := [2,5,10,14,18,24,27]
private noncomputable def box623 : List (Fin 29) := [5,9,11,14,16,20,25]
private noncomputable def box624 : List (Fin 29) := [5,7,10,14,16,22,25]
private noncomputable def box625 : List (Fin 29) := [5,9,10,13,16,20,26]
private noncomputable def box626 : List (Fin 29) := [2,8,10,15,16,23,27]
private noncomputable def box627 : List (Fin 29) := [7,10,11,13,16,21,24]
private noncomputable def box628 : List (Fin 29) := [4,8,9,13,16,21,27]
private noncomputable def box629 : List (Fin 29) := [2,8,13,15,18,22,25]
private noncomputable def box630 : List (Fin 29) := [2,7,11,13,18,22,27]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(87,box17),(1160,box15),(2813,box16),(4060,box614),(696,box615),(377,box616),(464,box617),(638,box618),(290,box619),(174,box620),(522,box621),(1247,box622),(841,box623),(116,box624),(319,box625),(290,box626),(1276,box627),(319,box628),(957,box629),(174,box630)] [] 4060
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box631 : List (Fin 29) := [1,2,9,15,19,22,28]
private noncomputable def pos97 := box631 :: pos95
private noncomputable def neg97 := box631 :: neg0
private noncomputable def mask97 := fullMask 1 box631 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box631 ||| a) eq95
private noncomputable def box632 : List (Fin 29) := [4,6,11,13,14,24,27]
private noncomputable def box633 : List (Fin 29) := [5,9,10,13,18,20,24]
private noncomputable def box634 : List (Fin 29) := [3,6,11,13,16,24,26]
private noncomputable def box635 : List (Fin 29) := [3,7,11,14,18,21,25]
private noncomputable def box636 : List (Fin 29) := [4,8,10,12,14,23,27]
private noncomputable def box637 : List (Fin 29) := [3,6,11,12,16,23,27]
private noncomputable def box638 : List (Fin 29) := [5,6,10,12,16,21,27]
private noncomputable def box639 : List (Fin 29) := [5,7,12,13,17,21,24]
private noncomputable def box640 : List (Fin 29) := [3,8,10,14,18,21,25]
private noncomputable def box641 : List (Fin 29) := [5,6,10,12,14,25,27]
private noncomputable def box642 : List (Fin 29) := [6,10,11,13,16,20,24]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(145,box16),(58,box15),(203,box631),(29,box632),(29,box633),(58,box634),(87,box635),(29,box636),(29,box637),(29,box638),(58,box639),(29,box640),(29,box641),(29,box642)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box643 : List (Fin 29) := [1,4,10,13,18,23,26]
private noncomputable def pos99 := box643 :: pos97
private noncomputable def neg99 := box643 :: neg0
private noncomputable def mask99 := fullMask 1 box643 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box643 ||| a) eq97
private noncomputable def box644 : List (Fin 29) := [5,8,9,11,15,20,28]
private noncomputable def box645 : List (Fin 29) := [2,6,10,12,16,24,28]
private noncomputable def box646 : List (Fin 29) := [2,7,10,15,16,21,28]
private noncomputable def box647 : List (Fin 29) := [2,9,11,15,17,22,25]
private noncomputable def box648 : List (Fin 29) := [3,9,12,15,17,20,24]
private noncomputable def box649 : List (Fin 29) := [2,8,11,15,20,22,24]
private noncomputable def box650 : List (Fin 29) := [2,6,9,14,19,22,27]
private noncomputable def box651 : List (Fin 29) := [2,6,9,14,16,23,28]
private noncomputable def box652 : List (Fin 29) := [5,7,9,14,16,21,25]
private noncomputable def box653 : List (Fin 29) := [3,8,11,15,16,21,25]
private noncomputable def box654 : List (Fin 29) := [2,8,12,16,19,21,24]
private noncomputable def box655 : List (Fin 29) := [3,7,9,12,15,22,28]
private noncomputable def box656 : List (Fin 29) := [3,6,11,14,19,21,25]
private noncomputable def box657 : List (Fin 29) := [2,7,9,11,17,24,28]
private noncomputable def box658 : List (Fin 29) := [1,7,9,12,20,24,28]
private noncomputable def box659 : List (Fin 29) := [2,7,11,14,17,20,28]
private noncomputable def box660 : List (Fin 29) := [2,9,11,14,17,21,26]
private noncomputable def box661 : List (Fin 29) := [1,6,9,13,20,24,28]
private noncomputable def box662 : List (Fin 29) := [3,6,9,14,17,21,27]
private noncomputable def box663 : List (Fin 29) := [6,8,11,12,15,21,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(29,box644),(3219,box15),(522,box17),(6206,box16),(2407,box645),(9338,box643),(464,box646),(145,box647),(1653,box648),(290,box649),(406,box650),(2320,box651),(1102,box652),(957,box653),(2175,box654),(2900,box655),(4234,box656),(58,box657),(522,box658),(1160,box659),(522,box660),(87,box661),(203,box662),(290,box663)] [] 9947
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box664 : List (Fin 29) := [5,7,11,12,15,19,24]
private noncomputable def pos101 := box664 :: pos99
private noncomputable def neg101 := box664 :: neg0
private noncomputable def mask101 := fullMask 1 box664 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box664 ||| a) eq99
private noncomputable def box665 : List (Fin 29) := [2,6,9,14,18,24,26]
private noncomputable def box666 : List (Fin 29) := [2,6,8,14,18,23,27]
private noncomputable def box667 : List (Fin 29) := [2,6,10,13,19,23,26]
private noncomputable def box668 : List (Fin 29) := [2,6,11,14,18,21,27]
private noncomputable def box669 : List (Fin 29) := [1,3,10,14,21,25,28]
private noncomputable def box670 : List (Fin 29) := [2,6,10,14,17,21,28]
private noncomputable def box671 : List (Fin 29) := [2,6,13,16,18,21,25]
private noncomputable def box672 : List (Fin 29) := [2,4,10,16,18,23,27]
private noncomputable def box673 : List (Fin 29) := [3,9,11,13,17,18,27]
private noncomputable def box674 : List (Fin 29) := [3,6,10,13,16,20,28]
private noncomputable def box675 : List (Fin 29) := [2,10,13,16,18,21,23]
private noncomputable def box676 : List (Fin 29) := [2,9,11,13,16,21,27]
private noncomputable def box677 : List (Fin 29) := [2,6,13,14,18,23,25]
private noncomputable def box678 : List (Fin 29) := [3,6,9,13,16,22,27]
private noncomputable def box679 : List (Fin 29) := [1,9,10,15,16,23,28]
private noncomputable def box680 : List (Fin 29) := [2,6,8,12,18,23,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(116,box17),(145,box15),(551,box16),(29,box665),(87,box666),(29,box667),(29,box668),(377,box669),(29,box670),(464,box664),(29,box671),(58,box672),(29,box673),(58,box674),(29,box675),(116,box676),(58,box677),(145,box678),(29,box679),(116,box680)] [] 609
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box681 : List (Fin 29) := [1,6,10,14,19,24,26]
private noncomputable def box682 : List (Fin 29) := [1,6,10,13,16,23,28]
private noncomputable def box683 : List (Fin 29) := [2,5,11,14,19,20,26]
private noncomputable def box684 : List (Fin 29) := [3,5,7,9,18,22,28]
private noncomputable def box685 : List (Fin 29) := [0,6,9,15,18,25,28]
private noncomputable def box686 : List (Fin 29) := [0,9,13,15,22,23,24]
private noncomputable def box687 : List (Fin 29) := [3,4,10,18,19,22,23]
private noncomputable def box688 : List (Fin 29) := [4,8,13,15,18,19,21]
private noncomputable def box689 : List (Fin 29) := [4,10,12,15,17,19,21]
private noncomputable def box690 : List (Fin 29) := [4,9,11,12,15,17,27]
private noncomputable def box691 : List (Fin 29) := [4,8,10,12,15,18,27]
private noncomputable def box692 : List (Fin 29) := [0,3,12,16,22,24,27]
private noncomputable def box693 : List (Fin 29) := [1,3,12,13,21,24,27]
private noncomputable def box694 : List (Fin 29) := [2,6,10,15,17,21,25]
private noncomputable def box695 : List (Fin 29) := [2,7,8,15,16,24,25]
private noncomputable def box696 : List (Fin 29) := [2,7,10,13,18,21,25]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(203,box681),(435,box682),(290,box683),(319,box684),(58,box685),(58,box686),(29,box687),(58,box688),(29,box689),(145,box690),(116,box691),(174,box692),(174,box693),(522,box16),(116,box694),(203,box695),(435,box696)] [] 812
private theorem checked103 : leaf103.checkCount tally 6 376740 mask101 pos101 neg0 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq101 checked103
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg0 := SignCertificate.splitExcludes box664 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg0 := SignCertificate.splitExcludes box643 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg0 := SignCertificate.splitExcludes box631 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.splitExcludes box614 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box605 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box588 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box578 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box564 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box556 (by decide) ok87 ok86
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box337 (by decide) ok85 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box326 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos25 neg0 := SignCertificate.splitExcludes box320 (by decide) ok51 ok50
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg0 := SignCertificate.splitExcludes box175 (by decide) ok49 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box164 (by decide) ok25 ok24
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box18 (by decide) ok23 ok2
private noncomputable def box697 : List (Fin 29) := [1,3,8,14,18,22,24]
private noncomputable def pos104 := box697 :: pos0
private noncomputable def neg104 := box697 :: seedNeg
private noncomputable def mask104 := fullMask 1 box697 ||| mask0
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box697 ||| a) eq0
private noncomputable def box698 : List (Fin 29) := [2,7,12,16,17,21,28]
private noncomputable def box699 : List (Fin 29) := [6,7,9,13,16,21,28]
private noncomputable def box700 : List (Fin 29) := [5,10,11,12,16,20,28]
private noncomputable def box701 : List (Fin 29) := [6,9,11,13,16,20,27]
private noncomputable def box702 : List (Fin 29) := [2,5,9,12,20,26,28]
private noncomputable def box703 : List (Fin 29) := [2,6,11,12,20,23,28]
private noncomputable def box704 : List (Fin 29) := [7,9,11,13,16,21,26]
private noncomputable def box705 : List (Fin 29) := [4,10,12,13,17,21,26]
private noncomputable def box706 : List (Fin 29) := [6,9,12,13,17,20,26]
private noncomputable def box707 : List (Fin 29) := [2,6,11,13,17,24,28]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(87,box698),(232,box16),(406,box15),(870,box697),(116,box699),(145,box700),(203,box701),(29,box702),(145,box703),(29,box704),(145,box705),(58,box706),(87,box707)] [(29,box17)] 609
private theorem checked105 : leaf105.checkCount tally 6 376740 mask0 pos0 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos0 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq0 checked105
private noncomputable def box708 : List (Fin 29) := [2,7,11,13,15,19,24]
private noncomputable def pos106 := box708 :: pos104
private noncomputable def neg106 := box708 :: seedNeg
private noncomputable def mask106 := fullMask 1 box708 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box708 ||| a) eq104
private noncomputable def box709 : List (Fin 29) := [1,6,12,14,22,26,27]
private noncomputable def box710 : List (Fin 29) := [1,6,12,18,22,23,27]
private noncomputable def box711 : List (Fin 29) := [3,5,10,13,18,23,28]
private noncomputable def box712 : List (Fin 29) := [5,6,11,12,16,22,28]
private noncomputable def box713 : List (Fin 29) := [3,6,10,14,16,23,28]
private noncomputable def box714 : List (Fin 29) := [3,6,10,12,16,25,28]
private noncomputable def box715 : List (Fin 29) := [5,6,9,12,16,23,28]
private noncomputable def box716 : List (Fin 29) := [1,6,10,14,20,25,28]
private noncomputable def box717 : List (Fin 29) := [1,8,10,12,22,25,28]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(58,box709),(29,box710),(899,box16),(116,box711),(899,box708),(29,box712),(116,box713),(87,box714),(58,box715),(174,box716),(29,box717),(174,box15)] [(145,box17)] 609
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box718 : List (Fin 29) := [3,9,10,11,13,20,23]
private noncomputable def pos108 := box718 :: pos106
private noncomputable def neg108 := box718 :: seedNeg
private noncomputable def mask108 := fullMask 1 box718 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box718 ||| a) eq106
private noncomputable def box719 : List (Fin 29) := [2,5,9,13,19,24,28]
private noncomputable def box720 : List (Fin 29) := [6,11,13,16,17,19,25]
private noncomputable def box721 : List (Fin 29) := [2,6,13,14,19,21,28]
private noncomputable def box722 : List (Fin 29) := [2,8,12,16,19,22,26]
private noncomputable def box723 : List (Fin 29) := [1,6,12,14,19,24,28]
private noncomputable def box724 : List (Fin 29) := [2,4,14,16,19,24,27]
private noncomputable def box725 : List (Fin 29) := [2,6,10,15,16,24,28]
private noncomputable def box726 : List (Fin 29) := [2,6,10,12,18,24,28]
private noncomputable def box727 : List (Fin 29) := [2,7,11,17,19,23,26]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(348,box16),(29,box719),(406,box718),(377,box15),(29,box720),(87,box721),(58,box722),(116,box723),(58,box724),(145,box725),(29,box726),(29,box727)] [(29,box1)] 406
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box728 : List (Fin 29) := [1,3,9,11,14,23,27]
private noncomputable def pos110 := box728 :: pos108
private noncomputable def neg110 := box728 :: seedNeg
private noncomputable def mask110 := fullMask 1 box728 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box728 ||| a) eq108
private noncomputable def box729 : List (Fin 29) := [2,7,9,15,18,24,27]
private noncomputable def box730 : List (Fin 29) := [6,7,13,16,18,22,24]
private noncomputable def box731 : List (Fin 29) := [2,7,12,16,19,21,27]
private noncomputable def box732 : List (Fin 29) := [5,6,13,16,19,21,25]
private noncomputable def box733 : List (Fin 29) := [5,7,13,16,17,21,25]
private noncomputable def box734 : List (Fin 29) := [4,7,12,16,18,21,25]
private noncomputable def box735 : List (Fin 29) := [6,10,13,15,18,19,25]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(29,box729),(203,box16),(319,box728),(29,box730),(58,box731),(87,box732),(29,box733),(29,box734),(58,box735)] [] 203
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box736 : List (Fin 29) := [1,2,5,12,19,21,28]
private noncomputable def pos112 := box736 :: pos110
private noncomputable def neg112 := box736 :: seedNeg
private noncomputable def mask112 := fullMask 1 box736 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box736 ||| a) eq110
private noncomputable def box737 : List (Fin 29) := [3,8,10,13,16,24,27]
private noncomputable def box738 : List (Fin 29) := [7,10,13,14,18,20,24]
private noncomputable def box739 : List (Fin 29) := [6,9,11,14,16,22,25]
private noncomputable def box740 : List (Fin 29) := [3,8,11,15,18,23,25]
private noncomputable def box741 : List (Fin 29) := [3,6,10,13,18,23,27]
private noncomputable def box742 : List (Fin 29) := [6,9,11,15,17,22,24]
private noncomputable def box743 : List (Fin 29) := [3,7,10,15,17,24,26]
private noncomputable def box744 : List (Fin 29) := [4,7,12,13,16,24,26]
private noncomputable def box745 : List (Fin 29) := [4,7,11,13,15,24,27]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box736),(145,box16),(58,box15),(29,box737),(58,box738),(58,box216),(87,box739),(58,box740),(29,box741),(29,box742),(29,box743),(29,box744),(29,box745)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box746 : List (Fin 29) := [2,10,12,13,16,19,21]
private noncomputable def pos114 := box746 :: pos112
private noncomputable def neg114 := box746 :: seedNeg
private noncomputable def mask114 := fullMask 1 box746 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box746 ||| a) eq112
private noncomputable def box747 : List (Fin 29) := [1,6,10,14,20,24,28]
private noncomputable def box748 : List (Fin 29) := [4,6,9,12,16,23,28]
private noncomputable def box749 : List (Fin 29) := [2,6,9,11,22,24,28]
private noncomputable def box750 : List (Fin 29) := [3,5,10,11,19,24,28]
private noncomputable def box751 : List (Fin 29) := [3,6,9,14,21,23,26]
private noncomputable def box752 : List (Fin 29) := [3,6,9,14,16,23,28]
private noncomputable def box753 : List (Fin 29) := [5,7,9,12,19,23,26]
private noncomputable def box754 : List (Fin 29) := [1,6,9,12,24,26,28]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(145,box747),(464,box16),(522,box746),(29,box748),(406,box15),(87,box749),(29,box750),(87,box751),(87,box752),(29,box753),(29,box754)] [(29,box17),(203,box2)] 406
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box755 : List (Fin 29) := [3,5,7,10,13,21,25]
private noncomputable def pos116 := box755 :: pos114
private noncomputable def neg116 := box755 :: seedNeg
private noncomputable def mask116 : Nat := unionDigits% 29 1 1 seedMask [0,7,13,16,19,23,24] [1,3,8,14,18,22,24] [2,7,11,13,15,19,24] [3,9,10,11,13,20,23] [1,3,9,11,14,23,27] [1,2,5,12,19,21,28] [2,10,12,13,16,19,21] [3,5,7,10,13,21,25]
private theorem cached116 : fullMask 1 box755 ||| mask114 = mask116 := by decide +kernel
private theorem eq116 : fullUnion 1 pos116 = mask116 := (congrArg (fun a => fullMask 1 box755 ||| a) eq114).trans cached116
private noncomputable def box756 : List (Fin 29) := [8,11,14,15,18,19,24]
private noncomputable def box757 : List (Fin 29) := [1,9,11,16,17,23,28]
private noncomputable def box758 : List (Fin 29) := [1,8,12,16,19,23,27]
private noncomputable def box759 : List (Fin 29) := [2,10,14,17,18,19,28]
private noncomputable def box760 : List (Fin 29) := [1,9,12,14,19,24,27]
private noncomputable def box761 : List (Fin 29) := [1,6,13,14,18,24,28]
private noncomputable def box762 : List (Fin 29) := [1,6,12,15,19,23,28]
private noncomputable def box763 : List (Fin 29) := [2,8,11,15,16,24,27]
private noncomputable def box764 : List (Fin 29) := [2,6,10,15,18,23,27]
private noncomputable def box765 : List (Fin 29) := [2,6,10,14,16,24,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(203,box16),(29,box756),(203,box755),(29,box757),(58,box758),(29,box759),(29,box760),(29,box761),(58,box762),(58,box763),(58,box764),(58,box765)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box766 : List (Fin 29) := [1,5,9,11,15,18,28]
private noncomputable def pos118 := box766 :: pos116
private noncomputable def neg118 := box766 :: seedNeg
private noncomputable def mask118 := fullMask 1 box766 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box766 ||| a) eq116
private noncomputable def box767 : List (Fin 29) := [3,6,14,16,18,21,26]
private noncomputable def box768 : List (Fin 29) := [3,6,12,14,21,23,25]
private noncomputable def box769 : List (Fin 29) := [3,7,10,14,16,23,27]
private noncomputable def box770 : List (Fin 29) := [2,8,13,15,19,24,25]
private noncomputable def box771 : List (Fin 29) := [4,8,13,16,18,21,24]
private noncomputable def box772 : List (Fin 29) := [7,10,12,14,18,20,24]
private noncomputable def box773 : List (Fin 29) := [6,10,12,14,17,21,24]
private noncomputable def box774 : List (Fin 29) := [4,7,12,14,19,21,25]
private noncomputable def box775 : List (Fin 29) := [2,6,10,13,19,24,27]
private noncomputable def box776 : List (Fin 29) := [3,7,12,13,17,24,26]
private noncomputable def box777 : List (Fin 29) := [3,7,11,13,19,21,27]
private noncomputable def box778 : List (Fin 29) := [3,9,13,16,19,22,24]
private noncomputable def box779 : List (Fin 29) := [2,6,12,16,21,24,25]
private noncomputable def box780 : List (Fin 29) := [2,11,13,14,19,24,25]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(29,box767),(1015,box766),(58,box15),(957,box16),(377,box768),(377,box769),(29,box770),(29,box771),(58,box772),(29,box773),(29,box774),(116,box775),(348,box73),(29,box776),(116,box777),(87,box778),(406,box779),(116,box780)] [] 1015
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box781 : List (Fin 29) := [1,5,11,13,18,19,25]
private noncomputable def pos120 := box781 :: pos118
private noncomputable def neg120 := box781 :: seedNeg
private noncomputable def mask120 := fullMask 1 box781 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box781 ||| a) eq118
private noncomputable def box782 : List (Fin 29) := [2,6,9,14,20,23,27]
private noncomputable def box783 : List (Fin 29) := [3,8,11,15,16,21,27]
private noncomputable def box784 : List (Fin 29) := [4,7,8,12,16,23,28]
private noncomputable def box785 : List (Fin 29) := [5,7,10,12,16,22,27]
private noncomputable def box786 : List (Fin 29) := [3,6,9,12,16,24,28]
private noncomputable def box787 : List (Fin 29) := [2,9,10,15,16,24,27]
private noncomputable def box788 : List (Fin 29) := [2,6,12,14,16,23,28]
private noncomputable def box789 : List (Fin 29) := [5,7,9,14,16,21,27]
private noncomputable def box790 : List (Fin 29) := [7,10,12,15,16,21,24]
private noncomputable def box791 : List (Fin 29) := [3,7,10,14,16,21,28]
private noncomputable def box792 : List (Fin 29) := [3,6,7,15,21,23,27]
private noncomputable def box793 : List (Fin 29) := [3,7,14,16,21,22,24]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(638,box782),(87,box783),(1218,box781),(1218,box16),(638,box596),(58,box784),(29,box785),(87,box786),(319,box787),(261,box788),(29,box789),(58,box790),(174,box791),(116,box792),(116,box793)] [] 1218
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box794 : List (Fin 29) := [3,6,10,12,16,20,23]
private noncomputable def pos122 := box794 :: pos120
private noncomputable def neg122 := box794 :: seedNeg
private noncomputable def mask122 := fullMask 1 box794 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box794 ||| a) eq120
private noncomputable def box795 : List (Fin 29) := [2,8,11,13,18,21,28]
private noncomputable def box796 : List (Fin 29) := [1,7,10,14,18,24,28]
private noncomputable def box797 : List (Fin 29) := [1,10,11,14,19,22,28]
private noncomputable def box798 : List (Fin 29) := [2,8,11,15,19,22,26]
private noncomputable def box799 : List (Fin 29) := [2,8,12,13,18,25,26]
private noncomputable def box800 : List (Fin 29) := [2,8,11,14,15,24,28]
private noncomputable def box801 : List (Fin 29) := [2,4,9,14,19,24,28]
private noncomputable def box802 : List (Fin 29) := [1,8,12,14,19,24,27]
private noncomputable def box803 : List (Fin 29) := [1,8,11,13,17,25,28]
private noncomputable def box804 : List (Fin 29) := [2,7,9,12,17,24,28]
private noncomputable def box805 : List (Fin 29) := [2,5,9,14,17,24,28]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(435,box16),(464,box15),(696,box794),(87,box795),(29,box796),(116,box797),(58,box798),(116,box799),(87,box800),(87,box801),(145,box802),(29,box803),(29,box804),(145,box805)] [] 609
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box806 : List (Fin 29) := [2,9,11,13,16,19,24]
private noncomputable def pos124 := box806 :: pos122
private noncomputable def neg124 := box806 :: seedNeg
private noncomputable def mask124 := fullMask 1 box806 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box806 ||| a) eq122
private noncomputable def box807 : List (Fin 29) := [4,6,12,14,15,21,28]
private noncomputable def box808 : List (Fin 29) := [5,6,9,12,14,25,28]
private noncomputable def box809 : List (Fin 29) := [5,6,8,14,15,23,28]
private noncomputable def box810 : List (Fin 29) := [1,6,10,14,20,23,28]
private noncomputable def box811 : List (Fin 29) := [3,6,11,12,18,23,27]
private noncomputable def box812 : List (Fin 29) := [3,5,10,12,21,23,27]
private noncomputable def box813 : List (Fin 29) := [3,7,12,13,15,22,28]
private noncomputable def box814 : List (Fin 29) := [3,6,11,14,21,23,25]
private noncomputable def box815 : List (Fin 29) := [3,6,7,13,19,23,28]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(1537,box806),(957,box15),(1189,box16),(29,box807),(87,box808),(58,box809),(435,box810),(116,box811),(348,box812),(174,box813),(29,box814),(232,box815)] [(145,box17)] 1218
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box816 : List (Fin 29) := [2,3,7,10,13,24,27]
private noncomputable def pos126 := box816 :: pos124
private noncomputable def neg126 := box816 :: seedNeg
private noncomputable def mask126 := fullMask 1 box816 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box816 ||| a) eq124
private noncomputable def box817 : List (Fin 29) := [1,5,13,16,18,23,28]
private noncomputable def box818 : List (Fin 29) := [1,5,11,14,18,25,28]
private noncomputable def box819 : List (Fin 29) := [6,11,13,14,15,21,25]
private noncomputable def box820 : List (Fin 29) := [5,6,11,15,19,21,25]
private noncomputable def box821 : List (Fin 29) := [1,7,11,15,16,25,28]
private noncomputable def box822 : List (Fin 29) := [1,7,12,14,16,25,28]
private noncomputable def box823 : List (Fin 29) := [1,8,12,16,19,21,28]
private noncomputable def box824 : List (Fin 29) := [6,9,12,15,17,19,25]
private noncomputable def box825 : List (Fin 29) := [1,6,11,14,19,23,28]
private noncomputable def box826 : List (Fin 29) := [5,9,12,16,18,21,23]
private noncomputable def box827 : List (Fin 29) := [5,10,12,15,16,20,25]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(87,box817),(58,box818),(406,box16),(406,box816),(87,box819),(58,box820),(29,box821),(29,box822),(58,box823),(116,box824),(145,box825),(174,box826),(29,box827)] [] 406
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box828 : List (Fin 29) := [1,3,6,12,16,24,28]
private noncomputable def pos128 := box828 :: pos126
private noncomputable def neg128 := box828 :: seedNeg
private noncomputable def mask128 := fullMask 1 box828 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box828 ||| a) eq126
private noncomputable def box829 : List (Fin 29) := [7,10,13,14,18,20,23]
private noncomputable def box830 : List (Fin 29) := [5,9,11,13,17,21,25]
private noncomputable def box831 : List (Fin 29) := [2,7,11,15,21,23,25]
private noncomputable def box832 : List (Fin 29) := [2,9,10,14,19,21,27]
private noncomputable def box833 : List (Fin 29) := [2,9,11,13,19,23,26]
private noncomputable def box834 : List (Fin 29) := [5,9,10,14,15,20,27]
private noncomputable def box835 : List (Fin 29) := [5,8,11,15,19,22,23]
private noncomputable def box836 : List (Fin 29) := [5,8,12,15,19,21,23]
private noncomputable def box837 : List (Fin 29) := [2,5,11,15,19,22,27]
private noncomputable def box838 : List (Fin 29) := [4,7,10,13,18,23,25]
private noncomputable def box839 : List (Fin 29) := [4,9,11,14,17,21,25]
private noncomputable def box840 : List (Fin 29) := [2,7,11,14,19,23,26]
private noncomputable def box841 : List (Fin 29) := [2,8,11,15,18,22,26]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(116,box829),(261,box16),(406,box828),(87,box830),(29,box831),(174,box832),(58,box833),(29,box834),(145,box15),(29,box835),(58,box836),(58,box837),(87,box838),(58,box839),(29,box840),(58,box841)] [] 406
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box842 : List (Fin 29) := [1,6,9,14,15,23,25]
private noncomputable def pos130 := box842 :: pos128
private noncomputable def neg130 := box842 :: seedNeg
private noncomputable def mask130 := fullMask 1 box842 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box842 ||| a) eq128
private noncomputable def box843 : List (Fin 29) := [3,6,11,13,18,21,27]
private noncomputable def box844 : List (Fin 29) := [3,9,12,13,17,19,28]
private noncomputable def box845 : List (Fin 29) := [5,11,12,16,17,19,24]
private noncomputable def box846 : List (Fin 29) := [2,9,12,15,18,19,28]
private noncomputable def box847 : List (Fin 29) := [2,6,10,11,18,24,28]
private noncomputable def box848 : List (Fin 29) := [2,5,12,13,19,23,27]
private noncomputable def box849 : List (Fin 29) := [3,7,10,12,16,22,28]
private noncomputable def box850 : List (Fin 29) := [4,7,11,13,16,19,28]
private noncomputable def box851 : List (Fin 29) := [2,5,10,15,16,24,28]
private noncomputable def box852 : List (Fin 29) := [3,5,10,12,19,23,27]
private noncomputable def box853 : List (Fin 29) := [3,5,11,13,18,21,28]
private noncomputable def box854 : List (Fin 29) := [2,7,10,13,18,21,28]
private noncomputable def box855 : List (Fin 29) := [3,11,12,15,19,21,24]
private noncomputable def box856 : List (Fin 29) := [2,5,12,16,19,21,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(1827,box842),(1682,box16),(522,box843),(29,box844),(116,box845),(87,box846),(145,box15),(406,box847),(319,box848),(145,box849),(145,box850),(145,box491),(203,box851),(493,box852),(203,box853),(464,box854),(290,box855),(348,box856)] [] 1827
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box857 : List (Fin 29) := [5,7,11,12,14,17,21]
private noncomputable def pos132 := box857 :: pos130
private noncomputable def neg132 := box857 :: seedNeg
private noncomputable def mask132 : Nat := unionDigits% 29 1 1 mask116 [1,5,9,11,15,18,28] [1,5,11,13,18,19,25] [3,6,10,12,16,20,23] [2,9,11,13,16,19,24] [2,3,7,10,13,24,27] [1,3,6,12,16,24,28] [1,6,9,14,15,23,25] [5,7,11,12,14,17,21]
private theorem cached132 : fullMask 1 box857 ||| mask130 = mask132 := by decide +kernel
private theorem eq132 : fullUnion 1 pos132 = mask132 := (congrArg (fun a => fullMask 1 box857 ||| a) eq130).trans cached132
private noncomputable def box858 : List (Fin 29) := [1,3,10,16,21,25,28]
private noncomputable def box859 : List (Fin 29) := [2,7,10,14,16,24,27]
private noncomputable def box860 : List (Fin 29) := [1,6,9,16,19,25,27]
private noncomputable def box861 : List (Fin 29) := [2,3,9,16,19,25,28]
private noncomputable def box862 : List (Fin 29) := [2,6,9,13,18,24,27]
private noncomputable def box863 : List (Fin 29) := [2,4,10,15,19,24,27]
private noncomputable def box864 : List (Fin 29) := [1,3,12,15,22,24,28]
private noncomputable def box865 : List (Fin 29) := [2,5,10,13,20,23,27]
private noncomputable def box866 : List (Fin 29) := [2,6,9,15,19,24,26]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(232,box857),(174,box16),(116,box858),(29,box859),(29,box860),(29,box861),(58,box862),(29,box15),(29,box863),(58,box864),(29,box865),(29,box866)] [] 203
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box867 : List (Fin 29) := [1,6,10,14,19,23,24]
private noncomputable def pos134 := box867 :: pos132
private noncomputable def neg134 := box867 :: seedNeg
private noncomputable def mask134 := fullMask 1 box867 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box867 ||| a) eq132
private noncomputable def box868 : List (Fin 29) := [2,4,9,12,18,25,28]
private noncomputable def box869 : List (Fin 29) := [2,9,11,16,17,21,26]
private noncomputable def box870 : List (Fin 29) := [3,8,11,13,15,22,27]
private noncomputable def box871 : List (Fin 29) := [2,11,12,15,18,21,25]
private noncomputable def box872 : List (Fin 29) := [5,7,12,13,16,20,26]
private noncomputable def box873 : List (Fin 29) := [3,7,10,12,16,21,28]
private noncomputable def box874 : List (Fin 29) := [3,5,10,13,17,21,28]
private noncomputable def box875 : List (Fin 29) := [2,5,9,15,18,21,28]
private noncomputable def box876 : List (Fin 29) := [2,5,11,15,16,22,28]
private noncomputable def box877 : List (Fin 29) := [3,7,11,13,17,20,27]
private noncomputable def box878 : List (Fin 29) := [3,5,11,16,18,21,26]
private noncomputable def box879 : List (Fin 29) := [2,5,12,15,16,24,27]
private noncomputable def box880 : List (Fin 29) := [2,5,11,13,18,23,27]
private noncomputable def box881 : List (Fin 29) := [3,5,9,12,17,25,27]
private noncomputable def box882 : List (Fin 29) := [2,8,9,13,16,25,27]
private noncomputable def box883 : List (Fin 29) := [3,9,12,13,19,21,25]
private noncomputable def box884 : List (Fin 29) := [3,7,9,13,16,21,28]
private noncomputable def box885 : List (Fin 29) := [3,9,11,13,16,19,28]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(377,box868),(116,box869),(1247,box16),(261,box870),(319,box871),(1624,box867),(232,box872),(290,box873),(58,box874),(116,box875),(116,box876),(580,box15),(145,box877),(29,box878),(232,box879),(203,box880),(58,box881),(145,box882),(116,box883),(580,box884),(87,box885)] [(203,box17)] 1624
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box886 : List (Fin 29) := [3,7,9,12,13,16,28]
private noncomputable def pos136 := box886 :: pos134
private noncomputable def neg136 := box886 :: seedNeg
private noncomputable def mask136 := fullMask 1 box886 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box886 ||| a) eq134
private noncomputable def box887 : List (Fin 29) := [2,11,13,15,18,23,24]
private noncomputable def box888 : List (Fin 29) := [2,6,11,17,18,24,25]
private noncomputable def box889 : List (Fin 29) := [5,6,10,14,18,21,25]
private noncomputable def box890 : List (Fin 29) := [2,6,9,11,21,23,27]
private noncomputable def box891 : List (Fin 29) := [2,6,12,14,21,23,25]
private noncomputable def box892 : List (Fin 29) := [2,5,10,15,21,24,25]
private noncomputable def box893 : List (Fin 29) := [3,8,11,16,19,21,24]
private noncomputable def box894 : List (Fin 29) := [1,9,10,18,19,21,27]
private noncomputable def box895 : List (Fin 29) := [1,6,11,15,19,23,27]
private noncomputable def box896 : List (Fin 29) := [2,5,13,14,18,21,27]
private noncomputable def box897 : List (Fin 29) := [1,5,10,14,21,24,27]
private noncomputable def box898 : List (Fin 29) := [1,5,10,13,19,24,28]
private noncomputable def box899 : List (Fin 29) := [2,5,13,18,19,22,25]
private noncomputable def box900 : List (Fin 29) := [1,9,13,17,19,23,25]
private noncomputable def box901 : List (Fin 29) := [2,7,11,14,19,24,25]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(609,box16),(580,box886),(58,box887),(116,box888),(87,box889),(29,box890),(29,box891),(203,box892),(29,box893),(29,box894),(348,box895),(58,box896),(145,box897),(29,box898),(87,box899),(58,box900),(29,box901)] [] 609
private theorem checked137 : leaf137.checkCount tally 6 376740 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box902 : List (Fin 29) := [1,3,10,14,18,24,28]
private noncomputable def pos138 := box902 :: pos136
private noncomputable def neg138 := box902 :: seedNeg
private noncomputable def mask138 := fullMask 1 box902 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box902 ||| a) eq136
private noncomputable def box903 : List (Fin 29) := [2,5,12,15,19,23,25]
private noncomputable def box904 : List (Fin 29) := [5,9,11,13,16,21,24]
private noncomputable def box905 : List (Fin 29) := [6,7,11,13,16,20,25]
private noncomputable def box906 : List (Fin 29) := [6,7,11,12,16,21,25]
private noncomputable def box907 : List (Fin 29) := [3,6,10,13,15,23,27]
private noncomputable def box908 : List (Fin 29) := [4,9,12,13,15,21,25]
private noncomputable def box909 : List (Fin 29) := [2,5,9,15,19,21,27]
private noncomputable def box910 : List (Fin 29) := [2,5,9,13,19,22,27]
private noncomputable def box911 : List (Fin 29) := [2,7,9,15,19,21,26]
private noncomputable def box912 : List (Fin 29) := [7,9,12,15,16,19,23]
private noncomputable def box913 : List (Fin 29) := [2,5,11,14,16,23,27]
private noncomputable def box914 : List (Fin 29) := [1,6,11,13,17,23,28]
private noncomputable def box915 : List (Fin 29) := [2,6,8,12,19,23,27]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(174,box16),(174,box902),(29,box903),(29,box15),(29,box904),(29,box905),(87,box906),(29,box907),(29,box908),(29,box909),(58,box910),(29,box911),(29,box912),(29,box913),(29,box914),(29,box915)] [] 203
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box916 : List (Fin 29) := [1,6,7,17,19,23,26]
private noncomputable def box917 : List (Fin 29) := [1,3,7,18,20,22,28]
private noncomputable def box918 : List (Fin 29) := [2,5,8,12,17,21,27]
private noncomputable def box919 : List (Fin 29) := [2,6,9,14,18,21,25]
private noncomputable def box920 : List (Fin 29) := [4,5,10,13,17,19,25]
private noncomputable def box921 : List (Fin 29) := [4,5,10,14,18,19,24]
private noncomputable def box922 : List (Fin 29) := [1,7,13,14,19,22,25]
private noncomputable def box923 : List (Fin 29) := [0,5,15,16,17,24,27]
private noncomputable def box924 : List (Fin 29) := [0,6,7,16,20,24,27]
private noncomputable def box925 : List (Fin 29) := [2,4,11,13,16,23,26]
private noncomputable def box926 : List (Fin 29) := [2,3,8,12,21,24,26]
private noncomputable def box927 : List (Fin 29) := [1,8,10,11,15,23,28]
private noncomputable def box928 : List (Fin 29) := [0,9,10,14,18,21,28]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(116,box916),(58,box917),(203,box918),(232,box919),(87,box920),(58,box921),(87,box922),(58,box923),(145,box924),(261,box925),(29,box926),(145,box927),(203,box928)] [] 406
private theorem checked140 : leaf140.checkCount tally 6 376740 mask138 pos138 seedNeg := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq138 checked140
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box902 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos134 seedNeg := SignCertificate.splitExcludes box886 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box867 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box857 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box842 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box828 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box816 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box806 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box794 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box781 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box766 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box755 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box746 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box736 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box728 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box718 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box708 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box697 (by decide) ok106 ok105
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box17 (by decide) ok104 ok1

theorem region4 : SignCertificate.Excludes 28 6 [[1,3,6,11,14,21,28],[0,2,9,11,20,26,27],[0,6,12,16,19,20,26],[1,9,11,12,14,19,24],[1,4,9,12,17,21,24],[2,3,10,11,13,16,28],[3,6,10,13,14,19,23],[1,6,9,13,16,19,23],[0,5,9,14,19,22,26],[1,5,7,12,14,19,27],[1,2,6,10,16,23,25],[2,6,10,12,15,18,24],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,7,15,18,25,27],[0,4,8,17,20,22,26]] := ok0

end MMSConjecture.N29K7
