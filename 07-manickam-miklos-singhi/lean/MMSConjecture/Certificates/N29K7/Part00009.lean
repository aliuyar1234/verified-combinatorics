import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,5,6,9,15,23,28]
private noncomputable def box1 : List (Fin 29) := [3,5,6,13,16,22,23]
private noncomputable def box2 : List (Fin 29) := [0,6,11,15,19,20,25]
private noncomputable def box3 : List (Fin 29) := [3,6,8,11,13,21,23]
private noncomputable def box4 : List (Fin 29) := [1,2,5,12,19,23,27]
private noncomputable def box5 : List (Fin 29) := [1,3,6,12,13,22,28]
private noncomputable def box6 : List (Fin 29) := [1,4,8,13,17,20,26]
private noncomputable def box7 : List (Fin 29) := [2,6,9,11,15,20,23]
private noncomputable def box8 : List (Fin 29) := [2,5,8,9,15,17,28]
private noncomputable def box9 : List (Fin 29) := [1,5,8,12,15,22,24]
private noncomputable def box10 : List (Fin 29) := [1,4,11,12,15,20,23]
private noncomputable def box11 : List (Fin 29) := [2,4,6,12,15,20,26]
private noncomputable def box12 : List (Fin 29) := [2,4,5,12,14,23,27]
private noncomputable def box13 : List (Fin 29) := [3,5,6,12,13,15,24]
private noncomputable def box14 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box15 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box16 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box17 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17]
private noncomputable def box18 : List (Fin 29) := [0,8,10,15,18,20,26]
private noncomputable def box19 : List (Fin 29) := [0,4,12,14,19,24,26]
private noncomputable def box20 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def seedNeg : List (List (Fin 29)) := [box18,box19,box20]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [3,5,6,12,13,15,24] [2,4,5,12,14,23,27] [2,4,6,12,15,20,26] [1,4,11,12,15,20,23] [1,5,8,12,15,22,24] [2,5,8,9,15,17,28] [2,6,9,11,15,20,23] [1,4,8,13,17,20,26] [1,3,6,12,13,22,28] [1,2,5,12,19,23,27] [3,6,8,11,13,21,23] [0,6,11,15,19,20,25] [3,5,6,13,16,22,23] [2,5,6,9,15,23,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box21 : List (Fin 29) := [0,6,9,12,18,24,27]
private noncomputable def pos0 := box21 :: seedPos
private noncomputable def neg0 := box21 :: seedNeg
private noncomputable def mask0 := fullMask 1 box21 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box21 ||| a) seedEq
private noncomputable def box22 : List (Fin 29) := [0,6,10,12,16,23,27]
private noncomputable def pos1 := box22 :: seedPos
private noncomputable def neg1 := box22 :: neg0
private noncomputable def mask1 := fullMask 1 box22 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box22 ||| a) seedEq
private noncomputable def box23 : List (Fin 29) := [1,2,4,7,19,25,28]
private noncomputable def pos2 := box23 :: seedPos
private noncomputable def neg2 := box23 :: neg1
private noncomputable def mask2 := fullMask 1 box23 ||| seedMask
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box23 ||| a) seedEq
private noncomputable def box24 : List (Fin 29) := [2,8,10,14,17,23,28]
private noncomputable def box25 : List (Fin 29) := [4,6,12,14,17,22,27]
private noncomputable def box26 : List (Fin 29) := [5,8,11,14,17,21,26]
private noncomputable def box27 : List (Fin 29) := [3,8,14,18,19,22,24]
private noncomputable def box28 : List (Fin 29) := [3,9,12,17,20,22,24]
private noncomputable def box29 : List (Fin 29) := [3,11,13,16,18,23,24]
private noncomputable def box30 : List (Fin 29) := [5,9,11,15,18,22,24]
private noncomputable def box31 : List (Fin 29) := [5,10,14,16,19,21,23]
private noncomputable def box32 : List (Fin 29) := [5,9,12,16,20,22,23]
private noncomputable def box33 : List (Fin 29) := [5,9,12,14,20,21,24]
private noncomputable def box34 : List (Fin 29) := [3,8,12,15,17,22,26]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(58,box24),(754,box23),(203,box25),(609,box22),(145,box26),(29,box27),(232,box28),(87,box29),(145,box30),(29,box31),(29,box32),(319,box33),(58,box20),(174,box34),(493,box18)] [] 812
private theorem checked3 : leaf3.checkCount tally 6 376740 seedMask seedPos neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 seedPos neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK seedEq checked3
private noncomputable def box35 : List (Fin 29) := [2,4,5,14,19,24,25]
private noncomputable def pos4 := box35 :: pos2
private noncomputable def neg4 := box35 :: neg1
private noncomputable def mask4 := fullMask 1 box35 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box35 ||| a) eq2
private noncomputable def box36 : List (Fin 29) := [2,8,9,14,21,22,28]
private noncomputable def box37 : List (Fin 29) := [3,9,11,12,17,22,28]
private noncomputable def box38 : List (Fin 29) := [3,6,12,13,20,21,28]
private noncomputable def box39 : List (Fin 29) := [3,7,9,13,19,22,28]
private noncomputable def box40 : List (Fin 29) := [4,9,15,16,20,22,23]
private noncomputable def box41 : List (Fin 29) := [5,9,13,16,17,21,24]
private noncomputable def box42 : List (Fin 29) := [3,8,11,13,17,21,28]
private noncomputable def box43 : List (Fin 29) := [3,7,12,15,17,21,27]
private noncomputable def box44 : List (Fin 29) := [3,8,9,14,17,22,28]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(29,box36),(174,box20),(377,box22),(377,box35),(29,box37),(261,box18),(29,box38),(203,box39),(29,box40),(29,box41),(29,box42),(29,box43),(87,box44)] [] 406
private theorem checked5 : leaf5.checkCount tally 6 376740 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box45 : List (Fin 29) := [2,4,5,14,17,22,28]
private noncomputable def pos6 := box45 :: pos4
private noncomputable def neg6 := box45 :: neg1
private noncomputable def mask6 := fullMask 1 box45 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box45 ||| a) eq4
private noncomputable def box46 : List (Fin 29) := [3,8,13,14,18,23,25]
private noncomputable def box47 : List (Fin 29) := [5,8,12,13,20,23,24]
private noncomputable def box48 : List (Fin 29) := [3,9,11,13,20,24,25]
private noncomputable def box49 : List (Fin 29) := [3,7,9,15,21,23,26]
private noncomputable def box50 : List (Fin 29) := [3,7,12,13,19,21,27]
private noncomputable def box51 : List (Fin 29) := [3,7,11,13,19,24,26]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(203,box45),(87,box21),(87,box22),(116,box18),(116,box20),(29,box46),(29,box47),(58,box48),(58,box49),(29,box50),(29,box51)] [] 203
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box52 : List (Fin 29) := [3,7,9,11,17,20,22]
private noncomputable def pos8 := box52 :: pos6
private noncomputable def neg8 := box52 :: neg1
private noncomputable def mask8 := fullMask 1 box52 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box52 ||| a) eq6
private noncomputable def box53 : List (Fin 29) := [4,5,8,13,21,24,28]
private noncomputable def box54 : List (Fin 29) := [2,5,8,17,21,24,28]
private noncomputable def box55 : List (Fin 29) := [2,5,8,14,22,25,28]
private noncomputable def box56 : List (Fin 29) := [2,5,12,14,18,24,28]
private noncomputable def box57 : List (Fin 29) := [2,5,12,15,18,25,27]
private noncomputable def box58 : List (Fin 29) := [2,6,12,15,19,21,28]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(174,box19),(203,box52),(29,box18),(29,box20),(174,box22),(29,box53),(87,box54),(29,box55),(29,box56),(29,box57),(29,box58)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box59 : List (Fin 29) := [2,5,7,14,19,22,24]
private noncomputable def pos10 := box59 :: pos8
private noncomputable def neg10 := box59 :: neg1
private noncomputable def mask10 := fullMask 1 box59 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box59 ||| a) eq8
private noncomputable def box60 : List (Fin 29) := [3,6,9,15,20,22,27]
private noncomputable def box61 : List (Fin 29) := [4,8,9,13,17,21,28]
private noncomputable def box62 : List (Fin 29) := [3,4,9,13,21,25,28]
private noncomputable def box63 : List (Fin 29) := [3,9,11,15,17,19,28]
private noncomputable def box64 : List (Fin 29) := [3,9,12,14,17,19,28]
private noncomputable def box65 : List (Fin 29) := [2,4,13,16,17,26,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(29,box60),(58,box19),(377,box22),(261,box18),(145,box20),(406,box59),(58,box61),(203,box62),(29,box63),(29,box64),(87,box65)] [] 406
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box66 : List (Fin 29) := [2,3,9,11,15,22,28]
private noncomputable def pos12 := box66 :: pos10
private noncomputable def neg12 := box66 :: neg1
private noncomputable def mask12 := fullMask 1 box66 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box66 ||| a) eq10
private noncomputable def box67 : List (Fin 29) := [5,6,8,14,19,23,27]
private noncomputable def box68 : List (Fin 29) := [3,6,8,17,20,23,27]
private noncomputable def box69 : List (Fin 29) := [5,6,8,15,18,23,27]
private noncomputable def box70 : List (Fin 29) := [5,8,12,15,19,20,24]
private noncomputable def box71 : List (Fin 29) := [5,7,12,13,20,21,25]
private noncomputable def box72 : List (Fin 29) := [5,8,11,13,17,20,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(203,box66),(58,box22),(174,box20),(174,box19),(29,box67),(87,box68),(29,box69),(29,box70),(29,box71),(29,box72)] [] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box73 : List (Fin 29) := [4,5,6,9,14,22,26]
private noncomputable def pos14 := box73 :: pos12
private noncomputable def neg14 := box73 :: neg1
private noncomputable def mask14 := fullMask 1 box73 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box73 ||| a) eq12
private noncomputable def box74 : List (Fin 29) := [2,3,13,19,22,23,28]
private noncomputable def box75 : List (Fin 29) := [2,3,13,17,20,24,28]
private noncomputable def box76 : List (Fin 29) := [2,3,12,17,21,24,28]
private noncomputable def box77 : List (Fin 29) := [2,8,12,15,19,23,25]
private noncomputable def box78 : List (Fin 29) := [3,12,13,14,18,23,24]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(203,box73),(29,box19),(116,box22),(174,box20),(116,box18),(29,box74),(116,box75),(29,box76),(29,box77),(29,box78)] [(29,box14)] 203
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box79 : List (Fin 29) := [3,6,9,11,13,17,27]
private noncomputable def pos16 := box79 :: pos14
private noncomputable def neg16 := box79 :: neg1
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [1,2,4,7,19,25,28] [2,4,5,14,19,24,25] [2,4,5,14,17,22,28] [3,7,9,11,17,20,22] [2,5,7,14,19,22,24] [2,3,9,11,15,22,28] [4,5,6,9,14,22,26] [3,6,9,11,13,17,27]
private theorem cached16 : fullMask 1 box79 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box79 ||| a) eq14).trans cached16
private noncomputable def box80 : List (Fin 29) := [2,5,14,15,20,22,27]
private noncomputable def box81 : List (Fin 29) := [2,5,8,15,21,24,28]
private noncomputable def box82 : List (Fin 29) := [2,5,8,18,22,23,28]
private noncomputable def box83 : List (Fin 29) := [4,8,12,15,21,22,23]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(58,box80),(203,box79),(174,box19),(29,box81),(203,box20),(116,box82),(29,box18),(29,box83)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box84 : List (Fin 29) := [2,3,5,14,22,24,25]
private noncomputable def pos18 := box84 :: pos16
private noncomputable def neg18 := box84 :: neg1
private noncomputable def mask18 := fullMask 1 box84 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box84 ||| a) eq16
private noncomputable def box85 : List (Fin 29) := [1,9,13,17,18,20,28]
private noncomputable def box86 : List (Fin 29) := [3,8,9,15,17,21,28]
private noncomputable def box87 : List (Fin 29) := [4,7,9,13,19,21,27]
private noncomputable def box88 : List (Fin 29) := [4,7,9,12,19,21,28]
private noncomputable def box89 : List (Fin 29) := [4,6,12,13,17,20,28]
private noncomputable def box90 : List (Fin 29) := [4,8,11,13,16,19,28]
private noncomputable def box91 : List (Fin 29) := [7,9,14,16,17,19,23]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(203,box84),(145,box18),(29,box85),(174,box22),(29,box86),(29,box87),(87,box88),(29,box89),(29,box90),(29,box91),(58,box20)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box92 : List (Fin 29) := [2,3,11,13,17,22,25]
private noncomputable def pos20 := box92 :: pos18
private noncomputable def neg20 := box92 :: neg1
private noncomputable def mask20 := fullMask 1 box92 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box92 ||| a) eq18
private noncomputable def box93 : List (Fin 29) := [5,7,13,15,18,20,24]
private noncomputable def box94 : List (Fin 29) := [3,5,8,14,21,23,28]
private noncomputable def box95 : List (Fin 29) := [5,7,9,15,16,21,27]
private noncomputable def box96 : List (Fin 29) := [4,7,9,13,19,20,28]
private noncomputable def box97 : List (Fin 29) := [3,5,8,15,20,23,28]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(203,box92),(29,box19),(116,box20),(58,box22),(58,box18),(145,box21),(29,box93),(58,box94),(29,box95),(29,box96),(87,box97)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box98 : List (Fin 29) := [3,5,9,14,18,20,24]
private noncomputable def pos22 := box98 :: pos20
private noncomputable def neg22 := box98 :: neg1
private noncomputable def mask22 := fullMask 1 box98 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box98 ||| a) eq20
private noncomputable def box99 : List (Fin 29) := [2,4,8,13,22,26,28]
private noncomputable def box100 : List (Fin 29) := [2,8,11,15,17,20,28]
private noncomputable def box101 : List (Fin 29) := [2,7,10,14,17,22,28]
private noncomputable def box102 : List (Fin 29) := [4,6,8,15,17,22,28]
private noncomputable def box103 : List (Fin 29) := [2,7,13,15,20,22,25]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(203,box98),(58,box19),(203,box22),(29,box18),(116,box20),(116,box99),(29,box100),(29,box101),(29,box102),(29,box103)] [] 203
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box104 : List (Fin 29) := [1,3,6,13,19,24,27]
private noncomputable def pos24 := box104 :: pos22
private noncomputable def neg24 := box104 :: neg1
private noncomputable def mask24 := fullMask 1 box104 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box104 ||| a) eq22
private noncomputable def box105 : List (Fin 29) := [4,9,11,14,15,23,25]
private noncomputable def box106 : List (Fin 29) := [4,9,11,13,15,21,26]
private noncomputable def box107 : List (Fin 29) := [5,8,12,15,17,21,23]
private noncomputable def box108 : List (Fin 29) := [4,8,9,11,17,22,28]
private noncomputable def box109 : List (Fin 29) := [2,7,11,14,20,22,26]
private noncomputable def box110 : List (Fin 29) := [2,5,9,15,19,23,28]
private noncomputable def box111 : List (Fin 29) := [2,5,9,14,20,23,28]
private noncomputable def box112 : List (Fin 29) := [2,5,12,16,17,22,28]
private noncomputable def box113 : List (Fin 29) := [4,8,10,12,17,22,26]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(29,box22),(464,box104),(290,box20),(58,box105),(87,box106),(116,box107),(29,box108),(29,box109),(29,box110),(174,box111),(116,box18),(87,box112),(174,box113)] [] 406
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box114 : List (Fin 29) := [5,7,8,13,15,18,21]
private noncomputable def pos26 := box114 :: pos24
private noncomputable def neg26 := box114 :: neg1
private noncomputable def mask26 := fullMask 1 box114 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box114 ||| a) eq24
private noncomputable def box115 : List (Fin 29) := [2,4,9,11,22,27,28]
private noncomputable def box116 : List (Fin 29) := [2,3,10,14,22,25,28]
private noncomputable def box117 : List (Fin 29) := [2,3,9,17,22,24,28]
private noncomputable def box118 : List (Fin 29) := [2,3,9,15,20,26,28]
private noncomputable def box119 : List (Fin 29) := [3,5,9,11,20,24,28]
private noncomputable def box120 : List (Fin 29) := [2,4,11,19,20,24,26]
private noncomputable def box121 : List (Fin 29) := [2,3,11,18,20,25,27]
private noncomputable def box122 : List (Fin 29) := [3,6,11,15,20,22,25]
private noncomputable def box123 : List (Fin 29) := [2,4,9,15,21,23,28]
private noncomputable def box124 : List (Fin 29) := [2,4,11,15,19,23,28]
private noncomputable def box125 : List (Fin 29) := [1,4,10,17,21,23,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(522,box114),(29,box21),(261,box20),(377,box19),(493,box22),(29,box115),(29,box116),(203,box117),(145,box118),(87,box119),(87,box120),(58,box121),(87,box122),(29,box123),(29,box124),(58,box125)] [] 609
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box126 : List (Fin 29) := [2,5,9,11,17,21,28]
private noncomputable def pos28 := box126 :: pos26
private noncomputable def neg28 := box126 :: neg1
private noncomputable def mask28 := fullMask 1 box126 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box126 ||| a) eq26
private noncomputable def box127 : List (Fin 29) := [3,7,13,15,18,20,25]
private noncomputable def box128 : List (Fin 29) := [3,6,8,13,20,23,27]
private noncomputable def box129 : List (Fin 29) := [4,8,12,13,15,22,25]
private noncomputable def box130 : List (Fin 29) := [3,7,12,15,18,22,24]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(174,box19),(58,box22),(145,box20),(203,box126),(29,box127),(29,box18),(145,box128),(29,box129),(29,box130)] [] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box131 : List (Fin 29) := [5,7,11,13,15,19,22]
private noncomputable def pos30 := box131 :: pos28
private noncomputable def neg30 := box131 :: neg1
private noncomputable def mask30 := fullMask 1 box131 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box131 ||| a) eq28
private noncomputable def box132 : List (Fin 29) := [2,3,9,18,21,24,27]
private noncomputable def box133 : List (Fin 29) := [2,3,9,17,18,25,28]
private noncomputable def box134 : List (Fin 29) := [2,4,8,16,21,24,27]
private noncomputable def box135 : List (Fin 29) := [2,7,8,14,20,24,26]
private noncomputable def box136 : List (Fin 29) := [3,5,8,17,20,23,26]
private noncomputable def box137 : List (Fin 29) := [3,6,8,14,20,23,26]
private noncomputable def box138 : List (Fin 29) := [2,4,11,16,20,23,26]
private noncomputable def box139 : List (Fin 29) := [1,4,9,14,21,24,28]
private noncomputable def box140 : List (Fin 29) := [2,8,12,14,17,20,26]
private noncomputable def box141 : List (Fin 29) := [2,6,8,16,20,22,27]
private noncomputable def box142 : List (Fin 29) := [1,3,9,17,21,26,27]
private noncomputable def box143 : List (Fin 29) := [2,6,11,16,17,21,27]
private noncomputable def box144 : List (Fin 29) := [2,6,9,17,20,22,26]
private noncomputable def box145 : List (Fin 29) := [2,5,8,11,21,25,28]
private noncomputable def box146 : List (Fin 29) := [1,5,8,14,18,26,28]
private noncomputable def box147 : List (Fin 29) := [1,3,8,18,20,25,28]
private noncomputable def box148 : List (Fin 29) := [2,3,8,15,20,25,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(290,box132),(2755,box133),(5916,box131),(2697,box19),(2465,box20),(261,box21),(4379,box22),(1218,box134),(29,box135),(493,box136),(1247,box137),(580,box138),(2204,box139),(203,box140),(58,box141),(464,box142),(29,box143),(725,box144),(29,box145),(261,box146),(667,box147),(783,box148)] [] 6699
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box149 : List (Fin 29) := [1,8,12,15,17,21,25]
private noncomputable def box150 : List (Fin 29) := [1,8,12,14,18,23,24]
private noncomputable def box151 : List (Fin 29) := [1,8,12,14,16,20,27]
private noncomputable def box152 : List (Fin 29) := [1,5,8,14,20,23,28]
private noncomputable def box153 : List (Fin 29) := [0,6,10,13,19,24,28]
private noncomputable def box154 : List (Fin 29) := [3,4,9,15,19,24,26]
private noncomputable def box155 : List (Fin 29) := [3,8,12,14,18,19,24]
private noncomputable def box156 : List (Fin 29) := [2,8,13,14,18,19,25]
private noncomputable def box157 : List (Fin 29) := [4,5,9,13,20,22,26]
private noncomputable def box158 : List (Fin 29) := [2,9,10,14,15,22,26]
private noncomputable def box159 : List (Fin 29) := [2,5,11,15,18,22,26]
private noncomputable def box160 : List (Fin 29) := [2,4,9,13,18,24,28]
private noncomputable def box161 : List (Fin 29) := [2,4,8,13,17,25,28]
private noncomputable def box162 : List (Fin 29) := [2,4,7,13,19,25,28]
private noncomputable def box163 : List (Fin 29) := [1,7,9,15,19,21,27]
private noncomputable def box164 : List (Fin 29) := [4,7,9,13,17,20,26]
private noncomputable def box165 : List (Fin 29) := [1,3,12,17,20,22,27]
private noncomputable def box166 : List (Fin 29) := [3,7,11,15,17,21,24]
private noncomputable def box167 : List (Fin 29) := [1,3,11,15,20,24,27]
private noncomputable def box168 : List (Fin 29) := [1,3,9,16,21,24,27]
private noncomputable def box169 : List (Fin 29) := [3,6,11,14,18,21,25]
private noncomputable def box170 : List (Fin 29) := [1,6,10,14,18,21,28]
private noncomputable def box171 : List (Fin 29) := [1,4,6,13,22,26,28]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(2552,box149),(5191,box150),(145,box151),(24795,box152),(33147,box22),(1624,box153),(6148,box21),(4843,box154),(8178,box155),(3219,box156),(9918,box157),(1537,box158),(28420,box159),(10266,box160),(19053,box161),(638,box162),(6525,box163),(16269,box164),(22214,box20),(7772,box165),(17487,box166),(1769,box167),(7627,box168),(15457,box169),(4611,box170),(2146,box171)] [] 63133
private theorem checked32 : leaf32.checkCount tally 6 376740 mask30 pos30 neg1 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq30 checked32
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg1 := SignCertificate.splitExcludes box131 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg1 := SignCertificate.splitExcludes box126 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg1 := SignCertificate.splitExcludes box114 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg1 := SignCertificate.splitExcludes box104 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg1 := SignCertificate.splitExcludes box98 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg1 := SignCertificate.splitExcludes box92 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg1 := SignCertificate.splitExcludes box84 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg1 := SignCertificate.splitExcludes box79 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg1 := SignCertificate.splitExcludes box73 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg1 := SignCertificate.splitExcludes box66 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg1 := SignCertificate.splitExcludes box59 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg1 := SignCertificate.splitExcludes box52 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg1 := SignCertificate.splitExcludes box45 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 neg1 := SignCertificate.splitExcludes box35 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.splitExcludes box23 (by decide) ok4 ok3
private noncomputable def box172 : List (Fin 29) := [2,3,5,14,17,22,28]
private noncomputable def pos33 := box172 :: pos1
private noncomputable def neg33 := box172 :: neg0
private noncomputable def mask33 := fullMask 1 box172 ||| mask1
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box172 ||| a) eq1
private noncomputable def box173 : List (Fin 29) := [3,8,12,15,20,21,25]
private noncomputable def box174 : List (Fin 29) := [7,9,12,13,18,22,24]
private noncomputable def box175 : List (Fin 29) := [4,9,10,13,19,23,25]
private noncomputable def box176 : List (Fin 29) := [4,8,10,13,16,23,27]
private noncomputable def box177 : List (Fin 29) := [7,8,11,14,15,23,26]
private noncomputable def box178 : List (Fin 29) := [4,6,11,13,20,23,26]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(203,box172),(29,box19),(29,box173),(145,box20),(29,box174),(145,box21),(29,box175),(58,box176),(29,box177),(58,box178),(87,box18)] [] 203
private theorem checked34 : leaf34.checkCount tally 6 376740 mask1 pos1 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos1 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq1 checked34
private noncomputable def box179 : List (Fin 29) := [2,5,11,14,17,20,22]
private noncomputable def pos35 := box179 :: pos33
private noncomputable def neg35 := box179 :: neg0
private noncomputable def mask35 := fullMask 1 box179 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box179 ||| a) eq33
private noncomputable def box180 : List (Fin 29) := [3,4,7,15,22,27,28]
private noncomputable def box181 : List (Fin 29) := [3,6,10,13,16,25,28]
private noncomputable def box182 : List (Fin 29) := [3,4,8,15,21,25,28]
private noncomputable def box183 : List (Fin 29) := [3,7,8,13,20,23,28]
private noncomputable def box184 : List (Fin 29) := [3,4,8,13,23,26,28]
private noncomputable def box185 : List (Fin 29) := [3,8,9,15,16,23,28]
private noncomputable def box186 : List (Fin 29) := [6,7,10,14,16,23,26]
private noncomputable def box187 : List (Fin 29) := [4,7,10,14,16,23,27]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(29,box180),(261,box19),(609,box179),(87,box18),(348,box20),(58,box181),(522,box21),(29,box182),(145,box183),(232,box184),(116,box185),(29,box186),(58,box187)] [] 609
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box188 : List (Fin 29) := [0,5,9,15,20,23,27]
private noncomputable def pos37 := box188 :: pos35
private noncomputable def neg37 := box188 :: neg0
private noncomputable def mask37 := fullMask 1 box188 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box188 ||| a) eq35
private noncomputable def pos38 := box23 :: pos35
private noncomputable def neg38 := box23 :: neg37
private noncomputable def mask38 := fullMask 1 box23 ||| mask35
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box23 ||| a) eq35
private noncomputable def box189 : List (Fin 29) := [5,8,12,13,16,21,26]
private noncomputable def box190 : List (Fin 29) := [5,9,11,13,16,21,26]
private noncomputable def box191 : List (Fin 29) := [6,9,11,13,20,21,24]
private noncomputable def box192 : List (Fin 29) := [6,10,12,13,17,22,24]
private noncomputable def box193 : List (Fin 29) := [3,9,11,14,16,22,27]
private noncomputable def box194 : List (Fin 29) := [3,9,12,14,16,21,27]
private noncomputable def box195 : List (Fin 29) := [3,11,12,15,18,23,24]
private noncomputable def box196 : List (Fin 29) := [6,10,13,14,18,22,23]
private noncomputable def box197 : List (Fin 29) := [5,10,13,15,17,20,24]
private noncomputable def box198 : List (Fin 29) := [3,6,10,14,18,23,27]
private noncomputable def box199 : List (Fin 29) := [3,6,10,14,21,23,26]
private noncomputable def box200 : List (Fin 29) := [3,6,13,15,17,22,27]
private noncomputable def box201 : List (Fin 29) := [3,8,12,14,17,22,26]
private noncomputable def box202 : List (Fin 29) := [3,6,12,14,21,22,26]
private noncomputable def box203 : List (Fin 29) := [5,8,12,16,17,21,24]
private noncomputable def box204 : List (Fin 29) := [5,9,13,14,17,21,24]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(2030,box23),(116,box189),(145,box190),(232,box191),(667,box192),(493,box20),(493,box193),(116,box194),(261,box195),(290,box196),(899,box188),(261,box197),(348,box198),(232,box199),(174,box200),(319,box201),(87,box202),(638,box18),(464,box203),(145,box204)] [] 2030
private theorem checked39 : leaf39.checkCount tally 6 376740 mask35 pos35 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos35 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq35 checked39
private noncomputable def box205 : List (Fin 29) := [3,7,8,13,14,19,21]
private noncomputable def pos40 := box205 :: pos38
private noncomputable def neg40 := box205 :: neg37
private noncomputable def mask40 := fullMask 1 box205 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box205 ||| a) eq38
private noncomputable def box206 : List (Fin 29) := [2,6,11,17,20,23,26]
private noncomputable def box207 : List (Fin 29) := [4,6,10,11,17,25,28]
private noncomputable def box208 : List (Fin 29) := [2,4,11,16,18,25,28]
private noncomputable def box209 : List (Fin 29) := [2,5,11,14,17,26,28]
private noncomputable def box210 : List (Fin 29) := [2,5,11,16,22,24,26]
private noncomputable def box211 : List (Fin 29) := [1,4,10,17,21,25,28]
private noncomputable def box212 : List (Fin 29) := [2,6,12,15,17,25,27]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(87,box19),(203,box205),(58,box20),(87,box21),(58,box206),(29,box207),(58,box208),(29,box209),(145,box188),(29,box210),(29,box211),(29,box212)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box213 : List (Fin 29) := [2,4,11,13,16,21,25]
private noncomputable def pos42 := box213 :: pos40
private noncomputable def neg42 := box213 :: neg37
private noncomputable def mask42 := fullMask 1 box213 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box213 ||| a) eq40
private noncomputable def box214 : List (Fin 29) := [3,7,14,15,20,23,24]
private noncomputable def box215 : List (Fin 29) := [3,6,8,14,19,23,28]
private noncomputable def box216 : List (Fin 29) := [3,5,8,14,19,24,28]
private noncomputable def box217 : List (Fin 29) := [4,7,8,15,17,22,28]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(261,box213),(58,box18),(145,box21),(87,box188),(116,box20),(29,box214),(87,box215),(29,box216),(29,box217)] [] 203
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box218 : List (Fin 29) := [1,3,6,13,20,23,25]
private noncomputable def pos44 := box218 :: pos42
private noncomputable def neg44 := box218 :: neg37
private noncomputable def mask44 := fullMask 1 box218 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box218 ||| a) eq42
private noncomputable def box219 : List (Fin 29) := [4,9,11,15,16,19,27]
private noncomputable def box220 : List (Fin 29) := [5,8,9,11,18,21,28]
private noncomputable def box221 : List (Fin 29) := [2,7,9,15,17,24,28]
private noncomputable def box222 : List (Fin 29) := [2,9,11,16,17,22,27]
private noncomputable def box223 : List (Fin 29) := [2,7,12,14,17,22,28]
private noncomputable def box224 : List (Fin 29) := [2,8,10,15,17,22,28]
private noncomputable def box225 : List (Fin 29) := [5,9,12,15,16,22,24]
private noncomputable def box226 : List (Fin 29) := [5,8,11,12,17,19,28]
private noncomputable def box227 : List (Fin 29) := [4,5,11,14,19,22,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(261,box218),(58,box219),(58,box19),(29,box21),(29,box220),(87,box20),(58,box18),(29,box221),(29,box222),(29,box223),(58,box224),(29,box225),(58,box226),(58,box227)] [(29,box2)] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box228 : List (Fin 29) := [3,7,10,13,16,17,22]
private noncomputable def pos46 := box228 :: pos44
private noncomputable def neg46 := box228 :: neg37
private noncomputable def mask46 : Nat := unionDigits% 29 1 1 seedMask [0,6,10,12,16,23,27] [2,3,5,14,17,22,28] [2,5,11,14,17,20,22] [1,2,4,7,19,25,28] [3,7,8,13,14,19,21] [2,4,11,13,16,21,25] [1,3,6,13,20,23,25] [3,7,10,13,16,17,22]
private theorem cached46 : fullMask 1 box228 ||| mask44 = mask46 := by decide +kernel
private theorem eq46 : fullUnion 1 pos46 = mask46 := (congrArg (fun a => fullMask 1 box228 ||| a) eq44).trans cached46
private noncomputable def box229 : List (Fin 29) := [4,6,8,10,21,25,28]
private noncomputable def box230 : List (Fin 29) := [4,6,8,11,22,23,28]
private noncomputable def box231 : List (Fin 29) := [4,5,6,17,21,25,28]
private noncomputable def box232 : List (Fin 29) := [2,6,10,17,20,21,28]
private noncomputable def box233 : List (Fin 29) := [1,6,8,17,20,25,28]
private noncomputable def box234 : List (Fin 29) := [3,5,10,11,21,24,28]
private noncomputable def box235 : List (Fin 29) := [3,5,8,11,21,26,28]
private noncomputable def box236 : List (Fin 29) := [2,6,11,15,20,24,26]
private noncomputable def box237 : List (Fin 29) := [2,4,10,18,21,24,27]
private noncomputable def box238 : List (Fin 29) := [2,5,8,13,21,25,28]
private noncomputable def box239 : List (Fin 29) := [2,4,11,14,19,25,28]
private noncomputable def box240 : List (Fin 29) := [2,6,8,16,20,23,28]
private noncomputable def box241 : List (Fin 29) := [2,6,8,15,21,23,28]
private noncomputable def box242 : List (Fin 29) := [2,4,9,15,21,24,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(1479,box19),(1392,box188),(2233,box228),(29,box229),(203,box230),(116,box231),(957,box21),(87,box232),(29,box233),(348,box18),(667,box20),(87,box234),(116,box235),(319,box206),(174,box236),(87,box237),(725,box238),(435,box239),(87,box240),(435,box241),(87,box242)] [] 2436
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box243 : List (Fin 29) := [1,2,8,11,15,24,28]
private noncomputable def pos48 := box243 :: pos46
private noncomputable def neg48 := box243 :: neg37
private noncomputable def mask48 := fullMask 1 box243 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box243 ||| a) eq46
private noncomputable def box244 : List (Fin 29) := [3,5,13,14,20,23,26]
private noncomputable def box245 : List (Fin 29) := [3,5,13,17,20,23,25]
private noncomputable def box246 : List (Fin 29) := [4,6,9,14,18,22,27]
private noncomputable def box247 : List (Fin 29) := [4,7,12,13,17,20,27]
private noncomputable def box248 : List (Fin 29) := [4,6,11,13,17,22,27]
private noncomputable def box249 : List (Fin 29) := [3,6,13,14,17,22,27]
private noncomputable def box250 : List (Fin 29) := [4,8,9,12,19,21,27]
private noncomputable def box251 : List (Fin 29) := [5,9,12,16,19,20,23]
private noncomputable def box252 : List (Fin 29) := [3,6,12,16,19,21,26]
private noncomputable def box253 : List (Fin 29) := [4,6,10,13,19,23,26]
private noncomputable def box254 : List (Fin 29) := [4,6,9,14,19,23,26]
private noncomputable def box255 : List (Fin 29) := [4,6,11,13,19,22,26]
private noncomputable def box256 : List (Fin 29) := [3,9,12,13,17,22,26]
private noncomputable def box257 : List (Fin 29) := [3,5,13,16,19,22,26]
private noncomputable def box258 : List (Fin 29) := [3,5,12,14,19,22,27]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(29,box244),(87,box245),(87,box188),(609,box243),(522,box20),(87,box246),(87,box247),(58,box248),(58,box249),(29,box250),(87,box251),(58,box252),(87,box253),(232,box254),(29,box255),(58,box256),(116,box257),(203,box258)] [] 609
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box259 : List (Fin 29) := [1,2,4,14,19,24,28]
private noncomputable def pos50 := box259 :: pos48
private noncomputable def neg50 := box259 :: neg37
private noncomputable def mask50 := fullMask 1 box259 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box259 ||| a) eq48
private noncomputable def box260 : List (Fin 29) := [6,8,11,12,17,22,25]
private noncomputable def box261 : List (Fin 29) := [3,5,12,15,17,23,27]
private noncomputable def box262 : List (Fin 29) := [3,6,10,13,18,23,27]
private noncomputable def box263 : List (Fin 29) := [5,7,9,12,17,22,27]
private noncomputable def box264 : List (Fin 29) := [5,8,11,13,15,22,26]
private noncomputable def box265 : List (Fin 29) := [3,6,12,15,19,21,26]
private noncomputable def box266 : List (Fin 29) := [6,9,12,13,15,20,26]
private noncomputable def box267 : List (Fin 29) := [5,9,12,16,17,21,23]
private noncomputable def box268 : List (Fin 29) := [3,6,8,14,20,23,27]
private noncomputable def box269 : List (Fin 29) := [3,6,11,15,17,22,27]
private noncomputable def box270 : List (Fin 29) := [3,8,9,13,20,23,26]
private noncomputable def box271 : List (Fin 29) := [5,9,11,13,16,20,26]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(609,box20),(87,box18),(812,box259),(261,box260),(87,box261),(232,box262),(203,box263),(203,box264),(87,box265),(58,box266),(116,box267),(29,box268),(145,box269),(232,box270),(116,box188),(87,box271)] [] 812
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box272 : List (Fin 29) := [5,7,9,11,13,16,21]
private noncomputable def pos52 := box272 :: pos50
private noncomputable def neg52 := box272 :: neg37
private noncomputable def mask52 := fullMask 1 box272 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box272 ||| a) eq50
private noncomputable def box273 : List (Fin 29) := [2,6,11,13,18,23,28]
private noncomputable def box274 : List (Fin 29) := [2,3,10,17,19,27,28]
private noncomputable def box275 : List (Fin 29) := [2,4,10,16,20,23,28]
private noncomputable def box276 : List (Fin 29) := [2,6,13,16,20,23,25]
private noncomputable def box277 : List (Fin 29) := [2,3,11,15,21,25,28]
private noncomputable def box278 : List (Fin 29) := [3,6,8,15,18,22,28]
private noncomputable def box279 : List (Fin 29) := [2,3,8,17,22,26,28]
private noncomputable def box280 : List (Fin 29) := [2,6,8,15,20,23,28]
private noncomputable def box281 : List (Fin 29) := [2,3,12,17,20,24,28]
private noncomputable def box282 : List (Fin 29) := [2,4,11,16,19,25,27]
private noncomputable def box283 : List (Fin 29) := [2,4,12,15,19,23,28]
private noncomputable def box284 : List (Fin 29) := [2,4,14,18,19,23,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(87,box273),(1624,box272),(1856,box19),(116,box274),(116,box275),(406,box276),(1131,box188),(1247,box20),(377,box277),(609,box278),(319,box268),(609,box279),(58,box280),(203,box281),(232,box21),(145,box282),(58,box283),(58,box284)] [] 2233
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box285 : List (Fin 29) := [1,3,8,10,18,23,27]
private noncomputable def pos54 := box285 :: pos52
private noncomputable def neg54 := box285 :: neg37
private noncomputable def mask54 := fullMask 1 box285 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box285 ||| a) eq52
private noncomputable def box286 : List (Fin 29) := [5,6,9,14,17,20,28]
private noncomputable def box287 : List (Fin 29) := [4,9,13,15,16,22,24]
private noncomputable def box288 : List (Fin 29) := [5,9,13,14,16,21,24]
private noncomputable def box289 : List (Fin 29) := [5,9,11,13,15,21,26]
private noncomputable def box290 : List (Fin 29) := [2,7,12,13,17,22,28]
private noncomputable def box291 : List (Fin 29) := [2,6,10,13,20,22,28]
private noncomputable def box292 : List (Fin 29) := [4,6,13,15,16,22,26]
private noncomputable def box293 : List (Fin 29) := [5,6,13,15,20,21,24]
private noncomputable def box294 : List (Fin 29) := [5,6,9,15,20,22,25]
private noncomputable def box295 : List (Fin 29) := [4,5,13,15,20,22,25]
private noncomputable def box296 : List (Fin 29) := [5,6,11,14,15,21,28]
private noncomputable def box297 : List (Fin 29) := [2,6,9,13,17,25,28]
private noncomputable def box298 : List (Fin 29) := [2,5,9,15,17,25,28]
private noncomputable def box299 : List (Fin 29) := [5,7,12,15,17,22,24]
private noncomputable def box300 : List (Fin 29) := [5,7,11,14,17,21,25]
private noncomputable def box301 : List (Fin 29) := [5,9,11,14,17,21,24]
private noncomputable def box302 : List (Fin 29) := [2,8,12,15,17,22,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(783,box19),(899,box20),(1595,box285),(406,box286),(29,box287),(87,box288),(58,box289),(406,box290),(145,box291),(406,box292),(232,box293),(174,box294),(29,box295),(29,box296),(29,box297),(232,box298),(58,box299),(58,box300),(58,box301),(174,box302)] [] 1421
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box303 : List (Fin 29) := [3,6,8,11,13,20,28]
private noncomputable def pos56 := box303 :: pos54
private noncomputable def neg56 := box303 :: neg37
private noncomputable def mask56 := fullMask 1 box303 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box303 ||| a) eq54
private noncomputable def box304 : List (Fin 29) := [2,5,14,16,17,22,28]
private noncomputable def box305 : List (Fin 29) := [2,5,13,16,19,23,26]
private noncomputable def box306 : List (Fin 29) := [3,8,9,14,17,22,27]
private noncomputable def box307 : List (Fin 29) := [2,6,12,15,17,23,27]
private noncomputable def box308 : List (Fin 29) := [4,8,11,15,17,22,24]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(29,box304),(29,box305),(145,box188),(174,box19),(203,box20),(174,box303),(29,box306),(29,box307),(29,box308)] [] 203
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box309 : List (Fin 29) := [1,2,5,9,21,26,28]
private noncomputable def pos58 := box309 :: pos56
private noncomputable def neg58 := box309 :: neg37
private noncomputable def mask58 := fullMask 1 box309 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box309 ||| a) eq56
private noncomputable def box310 : List (Fin 29) := [3,8,12,15,20,22,23]
private noncomputable def box311 : List (Fin 29) := [4,8,12,13,16,19,27]
private noncomputable def box312 : List (Fin 29) := [4,8,12,15,17,20,24]
private noncomputable def box313 : List (Fin 29) := [3,6,11,13,17,23,27]
private noncomputable def box314 : List (Fin 29) := [3,6,13,15,17,20,27]
private noncomputable def box315 : List (Fin 29) := [4,11,13,14,17,19,24]
private noncomputable def box316 : List (Fin 29) := [4,8,11,14,19,20,24]
private noncomputable def box317 : List (Fin 29) := [3,7,13,14,19,22,24]
private noncomputable def box318 : List (Fin 29) := [4,6,11,14,15,23,27]
private noncomputable def box319 : List (Fin 29) := [3,6,12,14,18,23,25]
private noncomputable def box320 : List (Fin 29) := [6,8,11,14,19,20,23]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(29,box310),(29,box19),(29,box18),(174,box20),(203,box309),(29,box311),(87,box312),(87,box313),(29,box314),(29,box315),(29,box316),(29,box317),(29,box318),(29,box319),(29,box320)] [(29,box14)] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box321 : List (Fin 29) := [2,4,6,12,19,22,28]
private noncomputable def pos60 := box321 :: pos58
private noncomputable def neg60 := box321 :: neg37
private noncomputable def mask60 := fullMask 1 box321 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box321 ||| a) eq58
private noncomputable def box322 : List (Fin 29) := [3,5,9,15,17,22,28]
private noncomputable def box323 : List (Fin 29) := [2,8,12,14,17,24,25]
private noncomputable def box324 : List (Fin 29) := [3,5,8,14,21,24,26]
private noncomputable def box325 : List (Fin 29) := [2,7,11,13,17,23,27]
private noncomputable def box326 : List (Fin 29) := [5,8,11,13,17,21,24]
private noncomputable def box327 : List (Fin 29) := [3,8,11,12,16,24,26]
private noncomputable def box328 : List (Fin 29) := [3,7,11,14,17,23,25]
private noncomputable def box329 : List (Fin 29) := [3,5,10,14,17,24,27]
private noncomputable def box330 : List (Fin 29) := [1,8,11,14,16,24,28]
private noncomputable def box331 : List (Fin 29) := [3,9,12,14,17,22,24]
private noncomputable def box332 : List (Fin 29) := [1,9,12,14,17,24,26]
private noncomputable def box333 : List (Fin 29) := [4,8,11,13,15,21,26]
private noncomputable def box334 : List (Fin 29) := [3,8,11,13,16,21,27]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(58,box322),(116,box21),(1102,box188),(1073,box20),(638,box18),(58,box323),(116,box324),(1740,box321),(29,box325),(232,box326),(348,box327),(696,box328),(203,box329),(29,box330),(29,box331),(174,box19),(522,box332),(29,box333),(377,box334)] [] 1827
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box335 : List (Fin 29) := [4,6,8,11,15,19,25]
private noncomputable def pos62 := box335 :: pos60
private noncomputable def neg62 := box335 :: neg37
private noncomputable def mask62 : Nat := unionDigits% 29 1 1 mask46 [1,2,8,11,15,24,28] [1,2,4,14,19,24,28] [5,7,9,11,13,16,21] [1,3,8,10,18,23,27] [3,6,8,11,13,20,28] [1,2,5,9,21,26,28] [2,4,6,12,19,22,28] [4,6,8,11,15,19,25]
private theorem cached62 : fullMask 1 box335 ||| mask60 = mask62 := by decide +kernel
private theorem eq62 : fullUnion 1 pos62 = mask62 := (congrArg (fun a => fullMask 1 box335 ||| a) eq60).trans cached62
private noncomputable def box336 : List (Fin 29) := [1,5,9,14,22,23,28]
private noncomputable def box337 : List (Fin 29) := [2,3,12,17,20,23,27]
private noncomputable def box338 : List (Fin 29) := [2,6,10,15,19,22,26]
private noncomputable def box339 : List (Fin 29) := [3,6,9,15,18,22,26]
private noncomputable def box340 : List (Fin 29) := [3,6,9,14,19,22,26]
private noncomputable def box341 : List (Fin 29) := [3,7,14,15,19,21,23]
private noncomputable def box342 : List (Fin 29) := [1,3,11,16,20,24,28]
private noncomputable def box343 : List (Fin 29) := [2,7,10,13,17,23,27]
private noncomputable def box344 : List (Fin 29) := [2,7,10,14,17,22,27]
private noncomputable def box345 : List (Fin 29) := [2,8,12,13,17,22,26]
private noncomputable def box346 : List (Fin 29) := [2,5,9,13,20,23,28]
private noncomputable def box347 : List (Fin 29) := [3,5,9,13,21,22,27]
private noncomputable def box348 : List (Fin 29) := [1,5,12,14,17,24,28]
private noncomputable def box349 : List (Fin 29) := [2,5,12,15,17,23,27]
private noncomputable def box350 : List (Fin 29) := [3,8,13,15,17,22,23]
private noncomputable def box351 : List (Fin 29) := [1,5,13,15,18,22,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(377,box336),(464,box337),(348,box21),(58,box18),(29,box338),(58,box339),(29,box340),(1160,box335),(87,box341),(493,box19),(464,box342),(1160,box20),(58,box343),(319,box344),(261,box345),(435,box346),(377,box347),(319,box348),(58,box349),(145,box350),(29,box351)] [] 1624
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box352 : List (Fin 29) := [1,5,7,16,21,22,25]
private noncomputable def pos64 := box352 :: pos62
private noncomputable def neg64 := box352 :: neg37
private noncomputable def mask64 := fullMask 1 box352 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box352 ||| a) eq62
private noncomputable def box353 : List (Fin 29) := [5,7,10,11,14,23,28]
private noncomputable def box354 : List (Fin 29) := [4,8,10,13,17,19,26]
private noncomputable def box355 : List (Fin 29) := [2,8,11,13,18,19,28]
private noncomputable def box356 : List (Fin 29) := [2,8,12,13,17,19,28]
private noncomputable def box357 : List (Fin 29) := [3,9,11,13,17,22,24]
private noncomputable def box358 : List (Fin 29) := [3,8,11,14,17,21,24]
private noncomputable def box359 : List (Fin 29) := [2,7,11,14,16,20,28]
private noncomputable def box360 : List (Fin 29) := [3,6,11,14,16,23,26]
private noncomputable def box361 : List (Fin 29) := [2,6,10,14,17,21,28]
private noncomputable def box362 : List (Fin 29) := [3,6,10,14,18,20,27]
private noncomputable def box363 : List (Fin 29) := [3,9,11,12,18,20,26]
private noncomputable def box364 : List (Fin 29) := [3,5,10,12,17,23,28]
private noncomputable def box365 : List (Fin 29) := [2,4,9,13,17,26,28]
private noncomputable def box366 : List (Fin 29) := [2,4,11,15,17,23,28]
private noncomputable def box367 : List (Fin 29) := [2,6,9,13,19,23,27]
private noncomputable def box368 : List (Fin 29) := [3,9,11,13,15,20,27]
private noncomputable def box369 : List (Fin 29) := [3,7,10,14,17,22,25]
private noncomputable def box370 : List (Fin 29) := [3,8,10,13,15,20,28]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(6641,box352),(3219,box19),(2320,box18),(2842,box21),(116,box353),(957,box354),(203,box355),(116,box356),(609,box357),(841,box358),(812,box359),(58,box360),(29,box361),(1566,box362),(580,box363),(754,box364),(377,box365),(2958,box366),(3016,box367),(87,box368),(870,box369),(2146,box370)] [] 7511
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box371 : List (Fin 29) := [3,4,11,13,15,22,28]
private noncomputable def pos66 := box371 :: pos64
private noncomputable def neg66 := box371 :: neg37
private noncomputable def mask66 := fullMask 1 box371 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box371 ||| a) eq64
private noncomputable def box372 : List (Fin 29) := [2,6,11,12,16,23,28]
private noncomputable def box373 : List (Fin 29) := [1,3,10,17,20,23,28]
private noncomputable def box374 : List (Fin 29) := [3,5,8,14,20,22,27]
private noncomputable def box375 : List (Fin 29) := [2,5,11,15,17,22,27]
private noncomputable def box376 : List (Fin 29) := [2,5,8,17,21,23,26]
private noncomputable def box377 : List (Fin 29) := [2,6,9,13,20,23,26]
private noncomputable def box378 : List (Fin 29) := [2,5,12,13,19,23,26]
private noncomputable def box379 : List (Fin 29) := [2,6,11,14,19,21,26]
private noncomputable def box380 : List (Fin 29) := [4,8,11,14,17,20,23]
private noncomputable def box381 : List (Fin 29) := [1,5,8,12,19,26,28]
private noncomputable def box382 : List (Fin 29) := [2,5,8,12,17,25,28]
private noncomputable def box383 : List (Fin 29) := [2,7,11,16,17,20,26]
private noncomputable def box384 : List (Fin 29) := [3,7,8,14,17,23,26]
private noncomputable def box385 : List (Fin 29) := [1,6,12,15,19,22,26]
private noncomputable def box386 : List (Fin 29) := [3,6,9,12,17,21,28]
private noncomputable def box387 : List (Fin 29) := [2,5,8,14,17,24,28]
private noncomputable def box388 : List (Fin 29) := [3,8,11,16,17,19,24]
private noncomputable def box389 : List (Fin 29) := [3,6,11,17,19,22,23]
private noncomputable def box390 : List (Fin 29) := [3,6,8,14,18,23,26]
private noncomputable def box391 : List (Fin 29) := [3,6,8,13,19,22,27]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(29,box372),(754,box21),(87,box18),(1856,box20),(87,box373),(1015,box371),(435,box188),(290,box374),(377,box375),(29,box376),(725,box377),(116,box378),(29,box379),(377,box380),(87,box381),(174,box382),(29,box383),(145,box384),(116,box385),(638,box19),(116,box386),(522,box387),(116,box388),(58,box389),(29,box390),(174,box391)] [] 2030
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box392 : List (Fin 29) := [1,6,11,16,19,20,26]
private noncomputable def box393 : List (Fin 29) := [1,6,11,15,18,22,25]
private noncomputable def box394 : List (Fin 29) := [2,6,12,14,15,21,27]
private noncomputable def box395 : List (Fin 29) := [3,4,5,17,20,24,27]
private noncomputable def box396 : List (Fin 29) := [1,3,5,16,24,26,27]
private noncomputable def box397 : List (Fin 29) := [7,8,9,10,16,20,25]
private noncomputable def box398 : List (Fin 29) := [3,5,7,10,20,23,28]
private noncomputable def box399 : List (Fin 29) := [0,4,11,16,21,24,26]
private noncomputable def box400 : List (Fin 29) := [0,8,13,16,18,22,24]
private noncomputable def box401 : List (Fin 29) := [2,7,9,13,17,21,26]
private noncomputable def box402 : List (Fin 29) := [3,8,9,11,17,23,24]
private noncomputable def box403 : List (Fin 29) := [2,9,11,13,16,22,23]
private noncomputable def box404 : List (Fin 29) := [3,4,9,13,17,23,28]
private noncomputable def box405 : List (Fin 29) := [2,3,9,17,20,23,26]
private noncomputable def box406 : List (Fin 29) := [5,8,10,12,15,16,27]
private noncomputable def box407 : List (Fin 29) := [5,8,10,15,16,19,21]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(4466,box392),(15167,box393),(1218,box394),(1566,box395),(2030,box396),(1247,box397),(12789,box398),(1798,box399),(4959,box400),(13543,box19),(15602,box401),(290,box402),(1885,box403),(3393,box404),(232,box405),(2233,box406),(1682,box407)] [] 20300
private theorem checked68 : leaf68.checkCount tally 6 376740 mask66 pos66 neg37 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq66 checked68
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg37 := SignCertificate.splitExcludes box371 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg37 := SignCertificate.splitExcludes box352 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg37 := SignCertificate.splitExcludes box335 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg37 := SignCertificate.splitExcludes box321 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg37 := SignCertificate.splitExcludes box309 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg37 := SignCertificate.splitExcludes box303 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg37 := SignCertificate.splitExcludes box285 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg37 := SignCertificate.splitExcludes box272 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg37 := SignCertificate.splitExcludes box259 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg37 := SignCertificate.splitExcludes box243 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg37 := SignCertificate.splitExcludes box228 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg37 := SignCertificate.splitExcludes box218 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg37 := SignCertificate.splitExcludes box213 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg37 := SignCertificate.splitExcludes box205 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.splitExcludes box23 (by decide) ok40 ok39
private noncomputable def box408 : List (Fin 29) := [5,6,9,11,13,17,22]
private noncomputable def pos69 := box408 :: pos37
private noncomputable def neg69 := box408 :: neg0
private noncomputable def mask69 := fullMask 1 box408 ||| mask37
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box408 ||| a) eq37
private noncomputable def box409 : List (Fin 29) := [2,6,8,16,21,23,28]
private noncomputable def box410 : List (Fin 29) := [3,7,8,15,19,23,27]
private noncomputable def box411 : List (Fin 29) := [2,3,15,18,23,24,27]
private noncomputable def box412 : List (Fin 29) := [2,3,14,19,22,23,28]
private noncomputable def box413 : List (Fin 29) := [2,5,8,13,20,26,28]
private noncomputable def box414 : List (Fin 29) := [2,3,9,15,23,27,28]
private noncomputable def box415 : List (Fin 29) := [2,3,12,16,20,25,28]
private noncomputable def box416 : List (Fin 29) := [1,3,11,17,21,27,28]
private noncomputable def box417 : List (Fin 29) := [2,4,8,15,22,25,28]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(174,box19),(174,box408),(58,box18),(29,box409),(145,box20),(58,box410),(29,box411),(29,box412),(29,box413),(29,box414),(29,box415),(29,box416),(29,box417)] [] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask37 pos37 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos37 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq37 checked70
private noncomputable def box418 : List (Fin 29) := [2,3,5,8,15,26,28]
private noncomputable def pos71 := box418 :: pos69
private noncomputable def neg71 := box418 :: neg0
private noncomputable def mask71 := fullMask 1 box418 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box418 ||| a) eq69
private noncomputable def box419 : List (Fin 29) := [4,10,13,14,19,22,23]
private noncomputable def box420 : List (Fin 29) := [6,8,13,15,17,22,23]
private noncomputable def box421 : List (Fin 29) := [5,9,12,16,17,22,23]
private noncomputable def box422 : List (Fin 29) := [6,11,13,14,16,20,24]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(29,box18),(203,box20),(203,box418),(58,box19),(116,box21),(145,box419),(29,box420),(29,box421),(29,box422)] [] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box423 : List (Fin 29) := [3,7,10,13,15,17,20]
private noncomputable def pos73 := box423 :: pos71
private noncomputable def neg73 := box423 :: neg0
private noncomputable def mask73 := fullMask 1 box423 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box423 ||| a) eq71
private noncomputable def box424 : List (Fin 29) := [1,4,8,20,22,25,28]
private noncomputable def box425 : List (Fin 29) := [2,5,9,19,20,22,28]
private noncomputable def box426 : List (Fin 29) := [2,5,9,14,22,23,28]
private noncomputable def box427 : List (Fin 29) := [2,5,8,14,23,26,27]
private noncomputable def box428 : List (Fin 29) := [4,5,8,16,20,23,27]
private noncomputable def box429 : List (Fin 29) := [4,6,8,11,21,23,28]
private noncomputable def box430 : List (Fin 29) := [2,6,11,16,19,23,26]
private noncomputable def box431 : List (Fin 29) := [2,5,11,18,20,22,27]
private noncomputable def box432 : List (Fin 29) := [1,4,11,17,23,25,27]
private noncomputable def box433 : List (Fin 29) := [2,4,8,14,22,25,28]
private noncomputable def box434 : List (Fin 29) := [1,5,8,16,22,25,28]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(609,box423),(29,box18),(145,box20),(319,box19),(348,box21),(58,box424),(116,box425),(145,box426),(58,box427),(29,box428),(58,box429),(203,box430),(58,box431),(116,box432),(29,box433),(203,box434)] [] 609
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box435 : List (Fin 29) := [3,5,9,13,17,22,23]
private noncomputable def pos75 := box435 :: pos73
private noncomputable def neg75 := box435 :: neg0
private noncomputable def mask75 : Nat := unionDigits% 29 1 1 seedMask [0,6,10,12,16,23,27] [2,3,5,14,17,22,28] [2,5,11,14,17,20,22] [0,5,9,15,20,23,27] [5,6,9,11,13,17,22] [2,3,5,8,15,26,28] [3,7,10,13,15,17,20] [3,5,9,13,17,22,23]
private theorem cached75 : fullMask 1 box435 ||| mask73 = mask75 := by decide +kernel
private theorem eq75 : fullUnion 1 pos75 = mask75 := (congrArg (fun a => fullMask 1 box435 ||| a) eq73).trans cached75
private noncomputable def box436 : List (Fin 29) := [5,7,10,14,15,21,27]
private noncomputable def box437 : List (Fin 29) := [2,4,7,15,21,26,28]
private noncomputable def box438 : List (Fin 29) := [2,6,8,12,20,25,28]
private noncomputable def box439 : List (Fin 29) := [2,6,11,14,16,24,28]
private noncomputable def box440 : List (Fin 29) := [2,4,8,14,20,26,28]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(203,box435),(87,box21),(87,box19),(145,box20),(87,box18),(29,box436),(29,box437),(29,box438),(58,box439),(87,box440)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box441 : List (Fin 29) := [3,4,7,9,17,22,26]
private noncomputable def pos77 := box441 :: pos75
private noncomputable def neg77 := box441 :: neg0
private noncomputable def mask77 := fullMask 1 box441 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box441 ||| a) eq75
private noncomputable def box442 : List (Fin 29) := [2,6,10,14,16,24,28]
private noncomputable def box443 : List (Fin 29) := [2,6,12,15,21,23,25]
private noncomputable def box444 : List (Fin 29) := [1,5,12,14,21,23,28]
private noncomputable def box445 : List (Fin 29) := [1,5,12,15,20,23,28]
private noncomputable def box446 : List (Fin 29) := [2,5,11,13,19,23,28]
private noncomputable def box447 : List (Fin 29) := [2,6,13,16,20,22,25]
private noncomputable def box448 : List (Fin 29) := [2,6,12,16,20,23,25]
private noncomputable def box449 : List (Fin 29) := [5,8,13,14,17,20,24]
private noncomputable def box450 : List (Fin 29) := [2,6,11,15,17,22,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(203,box441),(58,box21),(116,box20),(116,box18),(29,box442),(29,box443),(58,box444),(29,box445),(58,box446),(29,box447),(29,box448),(29,box449),(87,box19),(29,box450)] [(58,box14)] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box451 : List (Fin 29) := [2,6,9,11,13,22,27]
private noncomputable def pos79 := box451 :: pos77
private noncomputable def neg79 := box451 :: neg0
private noncomputable def mask79 := fullMask 1 box451 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box451 ||| a) eq77
private noncomputable def box452 : List (Fin 29) := [3,5,11,14,17,22,28]
private noncomputable def box453 : List (Fin 29) := [3,5,8,17,20,23,27]
private noncomputable def box454 : List (Fin 29) := [3,5,8,15,18,23,28]
private noncomputable def box455 : List (Fin 29) := [4,8,12,16,17,20,24]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(174,box19),(203,box20),(29,box18),(58,box452),(203,box451),(87,box453),(58,box454),(29,box455)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box456 : List (Fin 29) := [1,2,5,13,22,24,28]
private noncomputable def pos81 := box456 :: pos79
private noncomputable def neg81 := box456 :: neg0
private noncomputable def mask81 := fullMask 1 box456 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box456 ||| a) eq79
private noncomputable def box457 : List (Fin 29) := [4,8,12,14,19,21,23]
private noncomputable def box458 : List (Fin 29) := [6,8,9,15,17,20,25]
private noncomputable def box459 : List (Fin 29) := [4,7,12,14,17,20,25]
private noncomputable def box460 : List (Fin 29) := [4,7,9,14,16,23,26]
private noncomputable def box461 : List (Fin 29) := [3,7,11,14,17,20,27]
private noncomputable def box462 : List (Fin 29) := [3,8,12,15,17,19,26]
private noncomputable def box463 : List (Fin 29) := [3,8,11,15,17,21,25]
private noncomputable def box464 : List (Fin 29) := [3,6,11,12,18,23,27]
private noncomputable def box465 : List (Fin 29) := [6,9,12,15,17,19,23]
private noncomputable def box466 : List (Fin 29) := [4,8,10,14,16,19,27]
private noncomputable def box467 : List (Fin 29) := [4,8,11,14,16,19,26]
private noncomputable def box468 : List (Fin 29) := [4,9,11,14,17,19,25]
private noncomputable def box469 : List (Fin 29) := [4,6,9,14,17,22,27]
private noncomputable def box470 : List (Fin 29) := [4,9,11,12,15,21,27]
private noncomputable def box471 : List (Fin 29) := [4,8,11,12,16,20,27]
private noncomputable def box472 : List (Fin 29) := [3,9,12,15,16,21,25]
private noncomputable def box473 : List (Fin 29) := [3,6,9,14,20,23,26]
private noncomputable def box474 : List (Fin 29) := [4,6,9,15,19,21,26]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(4234,box18),(6960,box20),(174,box21),(957,box457),(11368,box456),(783,box458),(551,box459),(1566,box460),(2291,box461),(2059,box462),(957,box463),(3973,box464),(841,box465),(174,box466),(319,box467),(1479,box468),(2407,box469),(464,box470),(1885,box471),(464,box472),(1624,box473),(1566,box474)] [] 11368
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box475 : List (Fin 29) := [1,4,6,12,20,24,27]
private noncomputable def pos83 := box475 :: pos81
private noncomputable def neg83 := box475 :: neg0
private noncomputable def mask83 := fullMask 1 box475 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box475 ||| a) eq81
private noncomputable def box476 : List (Fin 29) := [3,8,9,13,15,22,28]
private noncomputable def box477 : List (Fin 29) := [2,9,11,14,17,23,25]
private noncomputable def box478 : List (Fin 29) := [5,9,11,14,16,22,23]
private noncomputable def box479 : List (Fin 29) := [2,5,14,17,19,22,25]
private noncomputable def box480 : List (Fin 29) := [3,5,11,13,17,22,28]
private noncomputable def box481 : List (Fin 29) := [3,5,8,13,19,23,28]
private noncomputable def box482 : List (Fin 29) := [3,7,13,15,17,19,26]
private noncomputable def box483 : List (Fin 29) := [2,7,12,14,17,22,26]
private noncomputable def box484 : List (Fin 29) := [2,7,9,14,17,22,28]
private noncomputable def box485 : List (Fin 29) := [2,5,11,16,19,23,26]
private noncomputable def box486 : List (Fin 29) := [3,9,11,13,15,19,28]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(87,box18),(116,box20),(58,box476),(203,box475),(58,box477),(29,box478),(29,box479),(29,box480),(58,box481),(29,box482),(29,box483),(29,box484),(58,box485),(29,box486)] [] 203
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box487 : List (Fin 29) := [1,5,7,17,21,22,25]
private noncomputable def pos85 := box487 :: pos83
private noncomputable def neg85 := box487 :: neg0
private noncomputable def mask85 := fullMask 1 box487 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box487 ||| a) eq83
private noncomputable def box488 : List (Fin 29) := [3,5,9,13,17,23,28]
private noncomputable def box489 : List (Fin 29) := [2,4,11,15,19,23,27]
private noncomputable def box490 : List (Fin 29) := [3,7,9,13,16,20,28]
private noncomputable def box491 : List (Fin 29) := [3,6,10,14,16,20,28]
private noncomputable def box492 : List (Fin 29) := [3,8,11,13,14,20,28]
private noncomputable def box493 : List (Fin 29) := [2,6,10,14,16,23,28]
private noncomputable def box494 : List (Fin 29) := [2,5,9,13,19,23,28]
private noncomputable def box495 : List (Fin 29) := [3,8,11,13,16,20,26]
private noncomputable def box496 : List (Fin 29) := [4,8,10,13,15,22,25]
private noncomputable def box497 : List (Fin 29) := [3,9,12,14,16,21,24]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(58,box19),(87,box18),(116,box21),(174,box487),(29,box488),(116,box489),(29,box490),(29,box491),(29,box492),(58,box493),(29,box494),(58,box495),(29,box496),(29,box497)] [(29,box188)] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box498 : List (Fin 29) := [3,8,11,14,15,20,23]
private noncomputable def pos87 := box498 :: pos85
private noncomputable def neg87 := box498 :: neg0
private noncomputable def mask87 := fullMask 1 box498 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box498 ||| a) eq85
private noncomputable def box499 : List (Fin 29) := [1,3,9,13,22,26,28]
private noncomputable def box500 : List (Fin 29) := [1,4,8,13,21,26,28]
private noncomputable def box501 : List (Fin 29) := [3,5,10,13,17,23,27]
private noncomputable def box502 : List (Fin 29) := [2,5,11,13,17,22,28]
private noncomputable def box503 : List (Fin 29) := [2,5,8,16,21,23,27]
private noncomputable def box504 : List (Fin 29) := [2,5,7,13,22,26,27]
private noncomputable def box505 : List (Fin 29) := [3,6,8,15,19,22,26]
private noncomputable def box506 : List (Fin 29) := [4,6,8,15,17,22,26]
private noncomputable def box507 : List (Fin 29) := [3,5,8,15,17,22,28]
private noncomputable def box508 : List (Fin 29) := [2,5,6,14,22,25,28]
private noncomputable def box509 : List (Fin 29) := [2,4,6,15,23,25,28]
private noncomputable def box510 : List (Fin 29) := [2,4,8,15,20,23,28]
private noncomputable def box511 : List (Fin 29) := [3,4,9,13,20,22,28]
private noncomputable def box512 : List (Fin 29) := [4,6,9,13,17,20,27]
private noncomputable def box513 : List (Fin 29) := [3,5,9,17,20,23,25]
private noncomputable def box514 : List (Fin 29) := [2,4,9,17,21,24,26]
private noncomputable def box515 : List (Fin 29) := [2,4,9,11,20,25,28]
private noncomputable def box516 : List (Fin 29) := [4,6,9,15,17,20,26]
private noncomputable def box517 : List (Fin 29) := [3,5,8,17,19,23,26]
private noncomputable def box518 : List (Fin 29) := [3,5,11,14,17,21,27]
private noncomputable def box519 : List (Fin 29) := [2,4,7,12,21,26,28]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(2320,box498),(580,box499),(29,box500),(2059,box19),(4089,box20),(2581,box21),(580,box501),(2262,box502),(464,box503),(551,box504),(435,box505),(145,box506),(232,box507),(261,box508),(145,box509),(870,box510),(203,box511),(464,box512),(116,box513),(29,box514),(58,box515),(638,box516),(174,box517),(29,box518),(29,box519)] [] 4669
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box520 : List (Fin 29) := [1,7,12,13,17,22,26]
private noncomputable def box521 : List (Fin 29) := [1,7,11,15,17,23,25]
private noncomputable def box522 : List (Fin 29) := [1,7,11,13,20,21,26]
private noncomputable def box523 : List (Fin 29) := [2,7,10,12,17,21,27]
private noncomputable def box524 : List (Fin 29) := [2,7,10,13,14,21,28]
private noncomputable def box525 : List (Fin 29) := [2,5,6,15,20,23,28]
private noncomputable def box526 : List (Fin 29) := [4,5,9,14,18,21,25]
private noncomputable def box527 : List (Fin 29) := [4,6,8,14,18,22,24]
private noncomputable def box528 : List (Fin 29) := [4,5,9,12,19,22,25]
private noncomputable def box529 : List (Fin 29) := [0,4,15,17,20,21,28]
private noncomputable def box530 : List (Fin 29) := [0,4,10,17,22,23,28]
private noncomputable def box531 : List (Fin 29) := [0,4,14,16,19,22,28]
private noncomputable def box532 : List (Fin 29) := [0,2,13,20,22,23,28]
private noncomputable def box533 : List (Fin 29) := [3,4,14,17,20,22,23]
private noncomputable def box534 : List (Fin 29) := [3,8,10,13,16,19,26]
private noncomputable def box535 : List (Fin 29) := [3,4,11,13,16,20,28]
private noncomputable def box536 : List (Fin 29) := [2,3,10,16,19,24,26]
private noncomputable def box537 : List (Fin 29) := [1,3,11,14,20,22,28]
private noncomputable def box538 : List (Fin 29) := [3,5,8,14,19,22,26]
private noncomputable def box539 : List (Fin 29) := [2,5,8,15,19,22,27]
private noncomputable def box540 : List (Fin 29) := [1,3,10,15,21,22,28]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(493,box520),(4147,box521),(1595,box522),(841,box523),(1276,box524),(1508,box525),(2117,box526),(638,box527),(4553,box21),(435,box528),(435,box529),(464,box530),(986,box531),(261,box532),(319,box533),(1769,box534),(1305,box535),(1508,box536),(29,box537),(1334,box538),(1305,box539),(435,box540)] [] 6699
private theorem checked89 : leaf89.checkCount tally 6 376740 mask87 pos87 neg0 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq87 checked89
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box498 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box487 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box475 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box456 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box451 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box441 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box435 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box423 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box418 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos37 neg0 := SignCertificate.splitExcludes box408 (by decide) ok71 ok70
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg0 := SignCertificate.splitExcludes box188 (by decide) ok69 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg0 := SignCertificate.splitExcludes box179 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box172 (by decide) ok35 ok34
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box22 (by decide) ok33 ok2
private noncomputable def box541 : List (Fin 29) := [0,2,10,15,19,23,28]
private noncomputable def pos90 := box541 :: pos0
private noncomputable def neg90 := box541 :: seedNeg
private noncomputable def mask90 := fullMask 1 box541 ||| mask0
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box541 ||| a) eq0
private noncomputable def box542 : List (Fin 29) := [5,7,9,11,13,18,22]
private noncomputable def pos91 := box542 :: pos0
private noncomputable def neg91 := box542 :: neg90
private noncomputable def mask91 := fullMask 1 box542 ||| mask0
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box542 ||| a) eq0
private noncomputable def box543 : List (Fin 29) := [3,8,10,15,17,21,27]
private noncomputable def box544 : List (Fin 29) := [3,6,8,15,20,24,27]
private noncomputable def box545 : List (Fin 29) := [3,5,13,15,17,24,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(203,box541),(232,box542),(203,box19),(29,box543),(145,box544),(29,box545)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask0 pos0 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos0 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq0 checked92
private noncomputable def box546 : List (Fin 29) := [3,5,7,11,17,21,26]
private noncomputable def pos93 := box546 :: pos91
private noncomputable def neg93 := box546 :: neg90
private noncomputable def mask93 := fullMask 1 box546 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box546 ||| a) eq91
private noncomputable def box547 : List (Fin 29) := [8,9,12,13,17,22,24]
private noncomputable def box548 : List (Fin 29) := [5,7,9,13,16,24,27]
private noncomputable def box549 : List (Fin 29) := [6,8,9,16,20,23,24]
private noncomputable def box550 : List (Fin 29) := [4,6,9,13,16,24,28]
private noncomputable def box551 : List (Fin 29) := [6,9,13,14,16,20,25]
private noncomputable def box552 : List (Fin 29) := [6,9,12,14,16,23,24]
private noncomputable def box553 : List (Fin 29) := [5,8,9,14,20,22,25]
private noncomputable def box554 : List (Fin 29) := [4,8,9,15,19,23,25]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(783,box541),(58,box547),(435,box20),(1131,box546),(435,box19),(58,box548),(29,box549),(29,box550),(232,box551),(29,box552),(116,box553),(29,box554)] [] 812
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box555 : List (Fin 29) := [2,3,6,8,13,27,28]
private noncomputable def pos95 := box555 :: pos93
private noncomputable def neg95 := box555 :: neg90
private noncomputable def mask95 := fullMask 1 box555 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box555 ||| a) eq93
private noncomputable def box556 : List (Fin 29) := [5,8,11,15,20,22,23]
private noncomputable def box557 : List (Fin 29) := [5,6,9,16,17,22,27]
private noncomputable def box558 : List (Fin 29) := [5,11,13,15,17,21,23]
private noncomputable def box559 : List (Fin 29) := [4,9,12,16,18,22,23]
private noncomputable def box560 : List (Fin 29) := [4,9,12,15,17,21,24]
private noncomputable def box561 : List (Fin 29) := [5,9,11,14,17,22,24]
private noncomputable def box562 : List (Fin 29) := [3,5,13,16,20,23,25]
private noncomputable def box563 : List (Fin 29) := [3,9,14,15,17,23,24]
private noncomputable def box564 : List (Fin 29) := [5,7,12,16,20,22,23]
private noncomputable def box565 : List (Fin 29) := [5,6,11,16,17,20,27]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(58,box541),(348,box555),(377,box20),(319,box19),(87,box18),(174,box556),(58,box557),(29,box558),(58,box559),(29,box560),(58,box561),(29,box562),(29,box563),(29,box564),(29,box565)] [(29,box21)] 406
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box566 : List (Fin 29) := [3,7,9,13,16,18,22]
private noncomputable def pos97 := box566 :: pos95
private noncomputable def neg97 := box566 :: neg90
private noncomputable def mask97 := fullMask 1 box566 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box566 ||| a) eq95
private noncomputable def box567 : List (Fin 29) := [3,5,8,14,21,25,27]
private noncomputable def box568 : List (Fin 29) := [1,5,11,15,21,25,27]
private noncomputable def box569 : List (Fin 29) := [5,6,8,12,17,25,28]
private noncomputable def box570 : List (Fin 29) := [2,6,8,14,21,26,27]
private noncomputable def box571 : List (Fin 29) := [4,6,8,12,21,25,27]
private noncomputable def box572 : List (Fin 29) := [5,7,8,11,20,26,27]
private noncomputable def box573 : List (Fin 29) := [4,6,11,16,17,24,25]
private noncomputable def box574 : List (Fin 29) := [5,6,11,16,17,23,25]
private noncomputable def box575 : List (Fin 29) := [5,6,10,11,19,25,27]
private noncomputable def box576 : List (Fin 29) := [5,6,8,14,21,24,26]
private noncomputable def box577 : List (Fin 29) := [5,6,11,15,16,21,27]
private noncomputable def box578 : List (Fin 29) := [4,6,11,14,17,21,27]
private noncomputable def box579 : List (Fin 29) := [1,5,11,17,21,24,27]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(1015,box541),(1247,box566),(87,box567),(87,box568),(783,box19),(203,box569),(203,box570),(232,box571),(58,box572),(58,box573),(174,box574),(203,box575),(87,box576),(87,box18),(174,box20),(29,box577),(29,box578),(290,box579)] [] 1218
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box580 : List (Fin 29) := [1,3,9,14,19,22,24]
private noncomputable def pos99 := box580 :: pos97
private noncomputable def neg99 := box580 :: neg90
private noncomputable def mask99 := fullMask 1 box580 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box580 ||| a) eq97
private noncomputable def box581 : List (Fin 29) := [2,6,8,15,17,26,28]
private noncomputable def box582 : List (Fin 29) := [2,6,8,12,21,25,28]
private noncomputable def box583 : List (Fin 29) := [5,8,12,13,17,21,25]
private noncomputable def box584 : List (Fin 29) := [4,7,11,12,16,23,27]
private noncomputable def box585 : List (Fin 29) := [5,6,11,12,17,23,27]
private noncomputable def box586 : List (Fin 29) := [2,6,11,13,16,25,28]
private noncomputable def box587 : List (Fin 29) := [4,6,8,13,18,26,27]
private noncomputable def box588 : List (Fin 29) := [4,5,8,13,20,26,27]
private noncomputable def box589 : List (Fin 29) := [2,5,11,13,17,25,28]
private noncomputable def box590 : List (Fin 29) := [4,7,12,13,16,23,26]
private noncomputable def box591 : List (Fin 29) := [2,8,13,16,17,20,27]
private noncomputable def box592 : List (Fin 29) := [5,7,11,13,17,21,26]
private noncomputable def box593 : List (Fin 29) := [2,6,12,15,17,21,28]
private noncomputable def box594 : List (Fin 29) := [5,6,8,13,18,22,28]
private noncomputable def box595 : List (Fin 29) := [4,8,10,13,16,21,27]
private noncomputable def box596 : List (Fin 29) := [5,6,8,12,16,27,28]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(435,box581),(116,box582),(667,box541),(58,box583),(928,box18),(2059,box20),(4292,box580),(899,box584),(899,box585),(145,box586),(406,box587),(1189,box588),(638,box589),(290,box590),(29,box591),(406,box592),(203,box89),(986,box593),(261,box594),(29,box595),(203,box596)] [] 3654
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box597 : List (Fin 29) := [2,3,6,13,17,23,28]
private noncomputable def pos101 := box597 :: pos99
private noncomputable def neg101 := box597 :: neg90
private noncomputable def mask101 := fullMask 1 box597 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box597 ||| a) eq99
private noncomputable def box598 : List (Fin 29) := [5,8,9,11,20,22,27]
private noncomputable def box599 : List (Fin 29) := [5,9,12,15,16,21,24]
private noncomputable def box600 : List (Fin 29) := [4,8,9,15,19,22,25]
private noncomputable def box601 : List (Fin 29) := [4,7,11,14,15,22,27]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(203,box597),(29,box264),(58,box18),(174,box20),(174,box19),(116,box598),(29,box599),(29,box600),(29,box601)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box602 : List (Fin 29) := [4,7,8,12,16,20,22]
private noncomputable def pos103 := box602 :: pos101
private noncomputable def neg103 := box602 :: neg90
private noncomputable def mask103 : Nat := unionDigits% 29 1 1 seedMask [0,6,9,12,18,24,27] [5,7,9,11,13,18,22] [3,5,7,11,17,21,26] [2,3,6,8,13,27,28] [3,7,9,13,16,18,22] [1,3,9,14,19,22,24] [2,3,6,13,17,23,28] [4,7,8,12,16,20,22]
private theorem cached103 : fullMask 1 box602 ||| mask101 = mask103 := by decide +kernel
private theorem eq103 : fullUnion 1 pos103 = mask103 := (congrArg (fun a => fullMask 1 box602 ||| a) eq101).trans cached103
private noncomputable def box603 : List (Fin 29) := [3,6,9,13,18,24,27]
private noncomputable def box604 : List (Fin 29) := [3,5,11,13,17,25,27]
private noncomputable def box605 : List (Fin 29) := [3,6,12,13,17,25,26]
private noncomputable def box606 : List (Fin 29) := [1,5,11,17,21,25,26]
private noncomputable def box607 : List (Fin 29) := [5,6,10,11,17,26,27]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(203,box541),(58,box20),(203,box602),(87,box19),(145,box603),(29,box604),(29,box605),(58,box606),(29,box607)] [] 203
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box608 : List (Fin 29) := [3,5,9,12,16,22,25]
private noncomputable def pos105 := box608 :: pos103
private noncomputable def neg105 := box608 :: neg90
private noncomputable def mask105 := fullMask 1 box608 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box608 ||| a) eq103
private noncomputable def box609 : List (Fin 29) := [5,6,8,14,17,24,27]
private noncomputable def box610 : List (Fin 29) := [4,5,8,13,21,24,27]
private noncomputable def box611 : List (Fin 29) := [4,6,8,13,20,23,27]
private noncomputable def box612 : List (Fin 29) := [2,7,8,14,20,24,27]
private noncomputable def box613 : List (Fin 29) := [5,8,11,13,14,20,28]
private noncomputable def box614 : List (Fin 29) := [4,6,11,14,17,20,27]
private noncomputable def box615 : List (Fin 29) := [4,7,13,14,18,21,24]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(174,box541),(203,box608),(145,box20),(29,box18),(29,box609),(29,box610),(58,box611),(29,box612),(58,box19),(29,box613),(29,box614),(29,box615)] [] 203
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box616 : List (Fin 29) := [1,7,10,12,16,21,24]
private noncomputable def pos107 := box616 :: pos105
private noncomputable def neg107 := box616 :: neg90
private noncomputable def mask107 := fullMask 1 box616 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box616 ||| a) eq105
private noncomputable def box617 : List (Fin 29) := [2,5,8,13,22,25,27]
private noncomputable def box618 : List (Fin 29) := [4,6,11,14,19,20,26]
private noncomputable def box619 : List (Fin 29) := [4,6,9,14,18,23,26]
private noncomputable def box620 : List (Fin 29) := [3,5,6,17,21,26,27]
private noncomputable def box621 : List (Fin 29) := [3,6,9,14,17,22,28]
private noncomputable def box622 : List (Fin 29) := [3,5,12,16,18,20,27]
private noncomputable def box623 : List (Fin 29) := [5,6,9,15,18,20,27]
private noncomputable def box624 : List (Fin 29) := [3,6,9,15,18,22,27]
private noncomputable def box625 : List (Fin 29) := [3,5,9,15,18,22,28]
private noncomputable def box626 : List (Fin 29) := [4,6,8,16,20,22,26]
private noncomputable def box627 : List (Fin 29) := [3,5,8,17,19,23,27]
private noncomputable def box628 : List (Fin 29) := [3,5,9,14,20,23,27]
private noncomputable def box629 : List (Fin 29) := [4,5,9,13,18,25,27]
private noncomputable def box630 : List (Fin 29) := [3,5,8,13,20,23,28]
private noncomputable def box631 : List (Fin 29) := [5,6,11,14,18,21,25]
private noncomputable def box632 : List (Fin 29) := [2,4,8,17,20,25,27]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(87,box617),(377,box541),(986,box616),(87,box618),(174,box619),(87,box620),(174,box621),(58,box622),(116,box623),(116,box624),(116,box625),(29,box626),(145,box18),(290,box19),(58,box627),(58,box628),(58,box629),(145,box630),(29,box631),(174,box632)] [] 812
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box633 : List (Fin 29) := [4,6,8,13,16,17,26]
private noncomputable def pos109 := box633 :: pos107
private noncomputable def neg109 := box633 :: neg90
private noncomputable def mask109 := fullMask 1 box633 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box633 ||| a) eq107
private noncomputable def box634 : List (Fin 29) := [1,5,9,18,22,23,27]
private noncomputable def box635 : List (Fin 29) := [1,5,10,14,20,25,27]
private noncomputable def box636 : List (Fin 29) := [2,9,11,14,20,21,25]
private noncomputable def box637 : List (Fin 29) := [3,7,11,14,21,22,24]
private noncomputable def box638 : List (Fin 29) := [3,9,11,14,18,22,24]
private noncomputable def box639 : List (Fin 29) := [3,8,10,13,20,22,25]
private noncomputable def box640 : List (Fin 29) := [3,6,12,18,19,20,25]
private noncomputable def box641 : List (Fin 29) := [3,5,9,12,21,24,27]
private noncomputable def box642 : List (Fin 29) := [3,6,9,12,19,22,28]
private noncomputable def box643 : List (Fin 29) := [3,7,9,12,21,22,27]
private noncomputable def box644 : List (Fin 29) := [5,7,9,13,21,22,25]
private noncomputable def box645 : List (Fin 29) := [5,7,9,14,20,21,25]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(29,box634),(174,box635),(1189,box541),(29,box18),(1102,box633),(29,box636),(145,box637),(203,box638),(87,box639),(580,box20),(87,box640),(435,box641),(29,box642),(232,box643),(435,box19),(29,box644),(232,box645)] [] 1218
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box646 : List (Fin 29) := [1,2,5,14,23,24,27]
private noncomputable def pos111 := box646 :: pos109
private noncomputable def neg111 := box646 :: neg90
private noncomputable def mask111 := fullMask 1 box646 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box646 ||| a) eq109
private noncomputable def box647 : List (Fin 29) := [4,9,13,15,18,20,22]
private noncomputable def box648 : List (Fin 29) := [4,6,7,12,20,25,27]
private noncomputable def box649 : List (Fin 29) := [3,5,7,12,19,25,28]
private noncomputable def box650 : List (Fin 29) := [3,7,12,13,17,22,26]
private noncomputable def box651 : List (Fin 29) := [4,9,11,13,17,22,24]
private noncomputable def box652 : List (Fin 29) := [4,8,9,12,15,25,27]
private noncomputable def box653 : List (Fin 29) := [3,6,11,13,17,20,28]
private noncomputable def box654 : List (Fin 29) := [4,6,9,13,17,21,28]
private noncomputable def box655 : List (Fin 29) := [4,6,10,12,17,21,28]
private noncomputable def box656 : List (Fin 29) := [3,6,11,14,19,22,25]
private noncomputable def box657 : List (Fin 29) := [3,9,12,15,17,19,25]
private noncomputable def box658 : List (Fin 29) := [6,8,11,12,16,22,25]
private noncomputable def box659 : List (Fin 29) := [3,8,9,15,19,22,25]
private noncomputable def box660 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def box661 : List (Fin 29) := [3,8,11,12,16,20,28]
private noncomputable def box662 : List (Fin 29) := [4,6,9,12,16,23,28]
private noncomputable def box663 : List (Fin 29) := [3,4,11,16,20,22,26]
private noncomputable def box664 : List (Fin 29) := [4,8,11,15,16,19,26]
private noncomputable def box665 : List (Fin 29) := [4,7,11,12,19,21,26]
private noncomputable def box666 : List (Fin 29) := [4,7,11,12,17,19,28]
private noncomputable def box667 : List (Fin 29) := [3,6,8,13,19,22,28]
private noncomputable def box668 : List (Fin 29) := [3,6,9,13,17,22,28]
private noncomputable def box669 : List (Fin 29) := [5,8,12,13,16,19,26]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(2001,box647),(319,box648),(261,box649),(841,box650),(11658,box646),(522,box651),(203,box652),(6438,box20),(6264,box18),(1276,box653),(2552,box654),(58,box655),(522,box656),(1595,box657),(1682,box658),(638,box659),(522,box660),(1595,box661),(522,box662),(725,box663),(957,box664),(3132,box665),(1189,box666),(580,box667),(4147,box668),(261,box669)] [] 12180
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box670 : List (Fin 29) := [4,6,7,9,20,23,25]
private noncomputable def pos113 := box670 :: pos111
private noncomputable def neg113 := box670 :: neg90
private noncomputable def mask113 := fullMask 1 box670 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box670 ||| a) eq111
private noncomputable def box671 : List (Fin 29) := [3,8,11,13,16,21,26]
private noncomputable def box672 : List (Fin 29) := [2,6,11,14,17,22,27]
private noncomputable def box673 : List (Fin 29) := [3,6,12,14,16,20,27]
private noncomputable def box674 : List (Fin 29) := [2,5,9,14,18,22,28]
private noncomputable def box675 : List (Fin 29) := [1,5,12,15,17,22,28]
private noncomputable def box676 : List (Fin 29) := [1,5,12,14,18,24,27]
private noncomputable def box677 : List (Fin 29) := [3,5,9,13,18,22,28]
private noncomputable def box678 : List (Fin 29) := [1,5,12,17,18,22,27]
private noncomputable def box679 : List (Fin 29) := [1,8,11,13,17,24,27]
private noncomputable def box680 : List (Fin 29) := [3,6,9,13,19,22,27]
private noncomputable def box681 : List (Fin 29) := [2,8,13,15,17,21,24]
private noncomputable def box682 : List (Fin 29) := [3,9,12,15,17,19,24]
private noncomputable def box683 : List (Fin 29) := [3,8,10,13,17,20,27]
private noncomputable def box684 : List (Fin 29) := [1,5,8,14,20,24,28]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(203,box541),(29,box18),(145,box20),(261,box670),(145,box19),(232,box671),(87,box672),(29,box673),(29,box674),(58,box675),(58,box676),(58,box677),(87,box678),(29,box679),(29,box680),(29,box681),(29,box682),(29,box683),(58,box684),(58,box375)] [] 406
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box685 : List (Fin 29) := [1,6,12,14,17,22,25]
private noncomputable def pos115 := box685 :: pos113
private noncomputable def neg115 := box685 :: neg90
private noncomputable def mask115 := fullMask 1 box685 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box685 ||| a) eq113
private noncomputable def box686 : List (Fin 29) := [4,7,10,12,15,22,27]
private noncomputable def box687 : List (Fin 29) := [3,6,11,13,18,21,26]
private noncomputable def box688 : List (Fin 29) := [4,5,8,13,18,24,27]
private noncomputable def box689 : List (Fin 29) := [5,9,11,13,16,19,24]
private noncomputable def box690 : List (Fin 29) := [3,5,11,15,19,23,24]
private noncomputable def box691 : List (Fin 29) := [3,7,9,11,20,22,27]
private noncomputable def box692 : List (Fin 29) := [4,7,9,11,19,24,26]
private noncomputable def box693 : List (Fin 29) := [2,5,7,16,19,24,27]
private noncomputable def box694 : List (Fin 29) := [3,5,8,11,17,25,28]
private noncomputable def box695 : List (Fin 29) := [3,7,9,12,16,24,27]
private noncomputable def box696 : List (Fin 29) := [3,4,7,16,21,23,27]
private noncomputable def box697 : List (Fin 29) := [2,4,8,16,21,23,27]
private noncomputable def box698 : List (Fin 29) := [4,7,9,11,16,21,28]
private noncomputable def box699 : List (Fin 29) := [2,4,9,15,18,22,28]
private noncomputable def box700 : List (Fin 29) := [2,4,9,13,19,23,28]
private noncomputable def box701 : List (Fin 29) := [2,4,9,16,20,24,26]
private noncomputable def box702 : List (Fin 29) := [3,5,9,14,17,23,27]
private noncomputable def box703 : List (Fin 29) := [2,5,11,13,20,23,26]
private noncomputable def box704 : List (Fin 29) := [1,5,8,13,20,24,28]
private noncomputable def box705 : List (Fin 29) := [2,5,11,14,17,24,26]
private noncomputable def box706 : List (Fin 29) := [4,7,11,15,17,21,23]
private noncomputable def box707 : List (Fin 29) := [1,5,11,13,20,24,27]
private noncomputable def box708 : List (Fin 29) := [4,8,9,13,15,21,27]
private noncomputable def box709 : List (Fin 29) := [3,5,8,16,19,21,27]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(2349,box686),(10382,box541),(26071,box685),(9048,box687),(3248,box688),(580,box689),(4292,box690),(6264,box691),(203,box692),(2349,box19),(14442,box18),(7946,box20),(4002,box693),(1102,box694),(4350,box695),(2958,box696),(2030,box697),(5800,box698),(435,box699),(9193,box700),(3335,box701),(2987,box702),(2030,box703),(8207,box704),(3712,box705),(1247,box706),(841,box707),(1972,box708),(4118,box709)] [] 35119
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box710 : List (Fin 29) := [1,8,9,15,17,22,27]
private noncomputable def box711 : List (Fin 29) := [1,8,9,14,19,21,27]
private noncomputable def box712 : List (Fin 29) := [1,8,9,14,15,22,28]
private noncomputable def box713 : List (Fin 29) := [1,4,11,13,18,22,28]
private noncomputable def box714 : List (Fin 29) := [3,7,14,16,19,20,21]
private noncomputable def box715 : List (Fin 29) := [1,7,8,17,21,22,26]
private noncomputable def box716 : List (Fin 29) := [3,7,11,12,17,23,25]
private noncomputable def box717 : List (Fin 29) := [0,3,5,18,26,27,28]
private noncomputable def box718 : List (Fin 29) := [4,6,10,12,15,20,27]
private noncomputable def box719 : List (Fin 29) := [5,6,10,11,16,20,27]
private noncomputable def box720 : List (Fin 29) := [3,5,8,16,18,24,25]
private noncomputable def box721 : List (Fin 29) := [2,3,6,17,22,23,28]
private noncomputable def box722 : List (Fin 29) := [2,3,11,15,20,21,27]
private noncomputable def box723 : List (Fin 29) := [2,5,9,15,18,23,26]
private noncomputable def box724 : List (Fin 29) := [3,5,12,14,20,21,24]
private noncomputable def box725 : List (Fin 29) := [2,5,7,13,17,24,28]
private noncomputable def box726 : List (Fin 29) := [1,5,7,11,21,24,28]
private noncomputable def box727 : List (Fin 29) := [1,5,7,13,19,24,28]
private noncomputable def box728 : List (Fin 29) := [3,9,12,13,15,20,24]
private noncomputable def box729 : List (Fin 29) := [2,6,8,13,17,24,27]
private noncomputable def box730 : List (Fin 29) := [1,3,9,13,22,25,27]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(290,box710),(1102,box711),(1421,box712),(2523,box713),(870,box714),(609,box715),(2030,box716),(87,box717),(1218,box718),(2030,box719),(3654,box20),(348,box720),(1827,box721),(116,box722),(3045,box723),(348,box724),(319,box725),(203,box726),(522,box727),(812,box728),(1827,box729),(232,box730),(3161,box19)] [] 6902
private theorem checked117 : leaf117.checkCount tally 6 376740 mask115 pos115 neg90 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq115 checked117
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg90 := SignCertificate.splitExcludes box685 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg90 := SignCertificate.splitExcludes box670 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg90 := SignCertificate.splitExcludes box646 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg90 := SignCertificate.splitExcludes box633 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg90 := SignCertificate.splitExcludes box616 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg90 := SignCertificate.splitExcludes box608 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg90 := SignCertificate.splitExcludes box602 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg90 := SignCertificate.splitExcludes box597 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg90 := SignCertificate.splitExcludes box580 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg90 := SignCertificate.splitExcludes box566 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg90 := SignCertificate.splitExcludes box555 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg90 := SignCertificate.splitExcludes box546 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos0 neg90 := SignCertificate.splitExcludes box542 (by decide) ok93 ok92
private noncomputable def box731 : List (Fin 29) := [3,5,8,9,13,22,28]
private noncomputable def pos118 := box731 :: pos90
private noncomputable def neg118 := box731 :: seedNeg
private noncomputable def mask118 := fullMask 1 box731 ||| mask90
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box731 ||| a) eq90
private noncomputable def box732 : List (Fin 29) := [2,6,15,16,17,23,27]
private noncomputable def box733 : List (Fin 29) := [5,10,12,14,17,20,24]
private noncomputable def box734 : List (Fin 29) := [2,6,11,15,19,23,27]
private noncomputable def box735 : List (Fin 29) := [4,9,15,17,19,20,23]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(377,box19),(406,box731),(58,box18),(406,box20),(145,box732),(29,box733),(232,box734),(29,box735)] [] 406
private theorem checked119 : leaf119.checkCount tally 6 376740 mask90 pos90 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos90 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq90 checked119
private noncomputable def box736 : List (Fin 29) := [2,3,6,9,13,27,28]
private noncomputable def pos120 := box736 :: pos118
private noncomputable def neg120 := box736 :: seedNeg
private noncomputable def mask120 := fullMask 1 box736 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box736 ||| a) eq118
private noncomputable def box737 : List (Fin 29) := [5,9,11,17,19,20,23]
private noncomputable def box738 : List (Fin 29) := [5,8,12,16,17,22,23]
private noncomputable def box739 : List (Fin 29) := [4,8,10,15,18,22,24]
private noncomputable def box740 : List (Fin 29) := [5,8,14,15,19,20,23]
private noncomputable def box741 : List (Fin 29) := [5,8,11,14,21,22,23]
private noncomputable def box742 : List (Fin 29) := [5,11,13,15,17,20,23]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(203,box736),(174,box19),(29,box737),(58,box738),(29,box18),(203,box20),(29,box739),(29,box740),(58,box741),(29,box742)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box743 : List (Fin 29) := [3,5,7,11,15,21,25]
private noncomputable def pos122 := box743 :: pos120
private noncomputable def neg122 := box743 :: seedNeg
private noncomputable def mask122 := fullMask 1 box743 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box743 ||| a) eq120
private noncomputable def box744 : List (Fin 29) := [2,9,13,16,19,22,24]
private noncomputable def box745 : List (Fin 29) := [2,9,11,13,17,23,27]
private noncomputable def box746 : List (Fin 29) := [2,9,10,13,17,22,28]
private noncomputable def box747 : List (Fin 29) := [1,6,12,14,21,23,28]
private noncomputable def box748 : List (Fin 29) := [1,6,9,18,22,23,28]
private noncomputable def box749 : List (Fin 29) := [2,6,10,15,17,23,28]
private noncomputable def box750 : List (Fin 29) := [2,6,9,16,19,22,28]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(174,box19),(232,box743),(145,box18),(29,box240),(29,box744),(58,box745),(29,box746),(29,box747),(58,box748),(29,box749),(29,box750)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box751 : List (Fin 29) := [1,3,6,13,19,24,25]
private noncomputable def pos124 := box751 :: pos122
private noncomputable def neg124 := box751 :: seedNeg
private noncomputable def mask124 := fullMask 1 box751 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box751 ||| a) eq122
private noncomputable def box752 : List (Fin 29) := [2,5,10,15,20,22,28]
private noncomputable def box753 : List (Fin 29) := [3,5,9,15,19,22,28]
private noncomputable def box754 : List (Fin 29) := [4,8,10,11,17,22,28]
private noncomputable def box755 : List (Fin 29) := [4,5,11,14,17,23,27]
private noncomputable def box756 : List (Fin 29) := [4,7,9,12,16,23,28]
private noncomputable def box757 : List (Fin 29) := [2,8,11,14,17,22,27]
private noncomputable def box758 : List (Fin 29) := [2,8,12,14,17,21,27]
private noncomputable def box759 : List (Fin 29) := [2,5,12,14,20,23,27]
private noncomputable def box760 : List (Fin 29) := [5,9,11,15,17,22,23]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(29,box752),(58,box753),(203,box751),(87,box18),(116,box20),(29,box754),(29,box755),(87,box756),(58,box757),(58,box758),(58,box759),(29,box760)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box761 : List (Fin 29) := [2,7,9,10,13,18,24]
private noncomputable def pos126 := box761 :: pos124
private noncomputable def neg126 := box761 :: seedNeg
private noncomputable def mask126 := fullMask 1 box761 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box761 ||| a) eq124
private noncomputable def box762 : List (Fin 29) := [1,6,11,16,21,22,28]
private noncomputable def box763 : List (Fin 29) := [3,5,8,17,21,22,28]
private noncomputable def box764 : List (Fin 29) := [3,6,8,14,22,23,27]
private noncomputable def box765 : List (Fin 29) := [3,6,14,16,17,20,27]
private noncomputable def box766 : List (Fin 29) := [4,5,12,16,17,21,27]
private noncomputable def box767 : List (Fin 29) := [1,5,15,17,20,23,27]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(116,box762),(174,box19),(232,box761),(29,box763),(29,box97),(29,box94),(58,box764),(29,box765),(29,box766),(87,box767),(29,box18)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box768 : List (Fin 29) := [2,3,7,11,18,22,27]
private noncomputable def pos128 := box768 :: pos126
private noncomputable def neg128 := box768 :: seedNeg
private noncomputable def mask128 : Nat := unionDigits% 29 1 1 seedMask [0,6,9,12,18,24,27] [0,2,10,15,19,23,28] [3,5,8,9,13,22,28] [2,3,6,9,13,27,28] [3,5,7,11,15,21,25] [1,3,6,13,19,24,25] [2,7,9,10,13,18,24] [2,3,7,11,18,22,27]
private theorem cached128 : fullMask 1 box768 ||| mask126 = mask128 := by decide +kernel
private theorem eq128 : fullUnion 1 pos128 = mask128 := (congrArg (fun a => fullMask 1 box768 ||| a) eq126).trans cached128
private noncomputable def box769 : List (Fin 29) := [4,9,13,15,17,21,23]
private noncomputable def box770 : List (Fin 29) := [1,6,12,15,17,25,28]
private noncomputable def box771 : List (Fin 29) := [4,6,9,13,16,23,28]
private noncomputable def box772 : List (Fin 29) := [5,6,13,15,17,23,24]
private noncomputable def box773 : List (Fin 29) := [1,9,12,14,17,23,28]
private noncomputable def box774 : List (Fin 29) := [1,5,9,15,21,25,28]
private noncomputable def box775 : List (Fin 29) := [5,8,10,13,17,21,25]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(145,box19),(29,box769),(203,box768),(116,box20),(29,box770),(29,box286),(87,box771),(58,box772),(29,box773),(58,box18),(29,box774),(29,box775)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box776 : List (Fin 29) := [2,6,10,13,15,19,21]
private noncomputable def pos130 := box776 :: pos128
private noncomputable def neg130 := box776 :: seedNeg
private noncomputable def mask130 := fullMask 1 box776 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box776 ||| a) eq128
private noncomputable def box777 : List (Fin 29) := [3,5,9,14,18,23,28]
private noncomputable def box778 : List (Fin 29) := [4,5,9,15,17,25,27]
private noncomputable def box779 : List (Fin 29) := [1,5,9,18,21,26,27]
private noncomputable def box780 : List (Fin 29) := [3,7,8,12,17,26,28]
private noncomputable def box781 : List (Fin 29) := [3,8,9,12,17,23,28]
private noncomputable def box782 : List (Fin 29) := [3,7,9,12,17,24,28]
private noncomputable def box783 : List (Fin 29) := [1,3,9,17,24,27,28]
private noncomputable def box784 : List (Fin 29) := [1,4,8,16,23,27,28]
private noncomputable def box785 : List (Fin 29) := [3,5,8,17,21,23,27]
private noncomputable def box786 : List (Fin 29) := [3,7,8,14,18,25,27]
private noncomputable def box787 : List (Fin 29) := [3,5,9,12,23,25,27]
private noncomputable def box788 : List (Fin 29) := [4,7,9,11,20,23,27]
private noncomputable def box789 : List (Fin 29) := [5,8,9,11,17,24,27]
private noncomputable def box790 : List (Fin 29) := [4,8,9,11,18,24,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(2552,box776),(232,box777),(145,box778),(435,box779),(957,box20),(174,box18),(1247,box19),(174,box780),(116,box781),(261,box782),(232,box783),(348,box784),(232,box785),(667,box434),(29,box786),(232,box787),(87,box788),(87,box789),(203,box790)] [] 2030
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box791 : List (Fin 29) := [1,3,6,15,20,22,26]
private noncomputable def pos132 := box791 :: pos130
private noncomputable def neg132 := box791 :: seedNeg
private noncomputable def mask132 := fullMask 1 box791 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box791 ||| a) eq130
private noncomputable def box792 : List (Fin 29) := [5,9,11,13,15,19,27]
private noncomputable def box793 : List (Fin 29) := [4,8,10,14,17,23,24]
private noncomputable def box794 : List (Fin 29) := [2,8,11,12,17,23,28]
private noncomputable def box795 : List (Fin 29) := [2,8,11,13,17,21,28]
private noncomputable def box796 : List (Fin 29) := [4,8,9,14,17,23,25]
private noncomputable def box797 : List (Fin 29) := [4,8,9,13,19,23,25]
private noncomputable def box798 : List (Fin 29) := [5,8,9,13,17,23,25]
private noncomputable def box799 : List (Fin 29) := [5,9,12,13,16,21,24]
private noncomputable def box800 : List (Fin 29) := [5,7,9,11,18,21,28]
private noncomputable def box801 : List (Fin 29) := [2,5,10,14,18,24,28]
private noncomputable def box802 : List (Fin 29) := [4,9,11,13,17,19,26]
private noncomputable def box803 : List (Fin 29) := [4,7,9,13,16,23,27]
private noncomputable def box804 : List (Fin 29) := [4,7,10,13,17,19,28]
private noncomputable def box805 : List (Fin 29) := [2,5,11,14,19,24,27]
private noncomputable def box806 : List (Fin 29) := [5,8,9,11,17,23,27]
private noncomputable def box807 : List (Fin 29) := [2,8,10,13,18,23,27]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(348,box19),(348,box20),(696,box791),(87,box792),(29,box793),(203,box794),(116,box795),(58,box796),(58,box797),(145,box798),(58,box799),(87,box800),(145,box801),(29,box802),(29,box803),(58,box804),(29,box805),(58,box806),(29,box807)] [(87,box14)] 609
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box808 : List (Fin 29) := [1,3,5,8,20,26,28]
private noncomputable def pos134 := box808 :: pos132
private noncomputable def neg134 := box808 :: seedNeg
private noncomputable def mask134 := fullMask 1 box808 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box808 ||| a) eq132
private noncomputable def box809 : List (Fin 29) := [6,10,11,12,14,21,27]
private noncomputable def box810 : List (Fin 29) := [4,10,12,14,18,19,24]
private noncomputable def box811 : List (Fin 29) := [4,9,12,15,17,19,24]
private noncomputable def box812 : List (Fin 29) := [2,6,13,14,17,23,27]
private noncomputable def box813 : List (Fin 29) := [4,6,11,13,19,23,25]
private noncomputable def box814 : List (Fin 29) := [4,9,11,15,17,22,23]
private noncomputable def box815 : List (Fin 29) := [6,8,11,13,16,22,24]
private noncomputable def box816 : List (Fin 29) := [2,9,12,15,19,22,24]
private noncomputable def box817 : List (Fin 29) := [4,7,11,13,15,22,27]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(203,box808),(174,box20),(29,box809),(29,box810),(29,box811),(116,box812),(29,box813),(29,box19),(58,box814),(29,box815),(87,box816),(29,box817)] [] 203
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box818 : List (Fin 29) := [1,5,9,12,15,19,28]
private noncomputable def pos136 := box818 :: pos134
private noncomputable def neg136 := box818 :: seedNeg
private noncomputable def mask136 := fullMask 1 box818 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box818 ||| a) eq134
private noncomputable def box819 : List (Fin 29) := [2,5,11,19,20,22,26]
private noncomputable def box820 : List (Fin 29) := [3,6,8,15,21,22,27]
private noncomputable def box821 : List (Fin 29) := [3,6,8,16,20,22,27]
private noncomputable def box822 : List (Fin 29) := [3,6,8,17,20,23,26]
private noncomputable def box823 : List (Fin 29) := [3,8,11,14,18,22,24]
private noncomputable def box824 : List (Fin 29) := [4,6,8,13,22,23,26]
private noncomputable def box825 : List (Fin 29) := [3,8,11,13,17,23,25]
private noncomputable def box826 : List (Fin 29) := [3,6,10,13,17,23,27]
private noncomputable def box827 : List (Fin 29) := [2,8,11,16,17,23,25]
private noncomputable def box828 : List (Fin 29) := [2,4,11,14,22,24,27]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(29,box819),(174,box19),(348,box20),(406,box818),(58,box820),(29,box821),(145,box822),(58,box823),(58,box824),(29,box825),(87,box826),(58,box325),(29,box827),(174,box828)] [] 406
private theorem checked137 : leaf137.checkCount tally 6 376740 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box829 : List (Fin 29) := [1,4,11,14,17,22,24]
private noncomputable def pos138 := box829 :: pos136
private noncomputable def neg138 := box829 :: seedNeg
private noncomputable def mask138 := fullMask 1 box829 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box829 ||| a) eq136
private noncomputable def box830 : List (Fin 29) := [2,5,9,13,18,26,28]
private noncomputable def box831 : List (Fin 29) := [3,6,12,13,16,23,27]
private noncomputable def box832 : List (Fin 29) := [3,5,9,14,19,23,27]
private noncomputable def box833 : List (Fin 29) := [3,6,9,13,18,23,27]
private noncomputable def box834 : List (Fin 29) := [2,5,7,14,20,26,28]
private noncomputable def box835 : List (Fin 29) := [5,8,9,12,16,21,27]
private noncomputable def box836 : List (Fin 29) := [3,7,9,13,19,21,27]
private noncomputable def box837 : List (Fin 29) := [3,6,8,12,20,23,28]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(232,box829),(87,box18),(58,box830),(116,box20),(58,box831),(58,box438),(29,box832),(58,box833),(58,box834),(29,box835),(29,box836),(29,box837)] [] 203
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box838 : List (Fin 29) := [1,3,9,13,17,23,28]
private noncomputable def pos140 := box838 :: pos138
private noncomputable def neg140 := box838 :: seedNeg
private noncomputable def mask140 := fullMask 1 box838 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box838 ||| a) eq138
private noncomputable def box839 : List (Fin 29) := [2,6,12,19,20,21,25]
private noncomputable def box840 : List (Fin 29) := [2,5,8,15,21,24,27]
private noncomputable def box841 : List (Fin 29) := [5,7,11,12,16,20,26]
private noncomputable def box842 : List (Fin 29) := [6,7,10,12,18,20,25]
private noncomputable def box843 : List (Fin 29) := [2,6,10,14,20,22,27]
private noncomputable def box844 : List (Fin 29) := [2,6,11,14,18,22,27]
private noncomputable def box845 : List (Fin 29) := [4,6,8,15,19,22,26]
private noncomputable def box846 : List (Fin 29) := [5,6,8,16,19,22,25]
private noncomputable def box847 : List (Fin 29) := [4,7,11,15,16,20,25]
private noncomputable def box848 : List (Fin 29) := [4,6,10,11,20,22,27]
private noncomputable def box849 : List (Fin 29) := [4,6,10,12,18,22,26]
private noncomputable def box850 : List (Fin 29) := [4,6,10,14,19,21,25]
private noncomputable def box851 : List (Fin 29) := [4,5,12,14,19,22,25]
private noncomputable def box852 : List (Fin 29) := [2,5,12,15,19,22,27]
private noncomputable def box853 : List (Fin 29) := [5,8,11,12,15,22,25]
private noncomputable def box854 : List (Fin 29) := [4,7,11,12,20,22,24]
private noncomputable def box855 : List (Fin 29) := [2,6,8,14,19,25,27]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(2059,box19),(5684,box838),(58,box839),(2639,box840),(2030,box20),(1450,box841),(203,box842),(319,box843),(1595,box18),(2146,box844),(58,box845),(1189,box846),(1015,box847),(58,box848),(522,box849),(957,box850),(29,box851),(348,box852),(29,box853),(986,box854),(174,box855)] [] 5684
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box856 : List (Fin 29) := [2,6,9,11,15,22,27]
private noncomputable def pos142 := box856 :: pos140
private noncomputable def neg142 := box856 :: seedNeg
private noncomputable def mask142 := fullMask 1 box856 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box856 ||| a) eq140
private noncomputable def box857 : List (Fin 29) := [3,5,9,15,16,24,28]
private noncomputable def box858 : List (Fin 29) := [3,7,12,15,19,22,23]
private noncomputable def box859 : List (Fin 29) := [3,6,11,13,17,21,27]
private noncomputable def box860 : List (Fin 29) := [5,8,13,15,17,18,23]
private noncomputable def box861 : List (Fin 29) := [1,5,8,17,20,25,28]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(29,box857),(29,box858),(174,box20),(29,box18),(203,box19),(29,box859),(203,box856),(29,box860),(29,box861),(116,box630)] [(29,box21)] 203
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box862 : List (Fin 29) := [1,3,5,12,22,26,28]
private noncomputable def pos144 := box862 :: pos142
private noncomputable def neg144 := box862 :: seedNeg
private noncomputable def mask144 : Nat := unionDigits% 29 1 1 mask128 [2,6,10,13,15,19,21] [1,3,6,15,20,22,26] [1,3,5,8,20,26,28] [1,5,9,12,15,19,28] [1,4,11,14,17,22,24] [1,3,9,13,17,23,28] [2,6,9,11,15,22,27] [1,3,5,12,22,26,28]
private theorem cached144 : fullMask 1 box862 ||| mask142 = mask144 := by decide +kernel
private theorem eq144 : fullUnion 1 pos144 = mask144 := (congrArg (fun a => fullMask 1 box862 ||| a) eq142).trans cached144
private noncomputable def box863 : List (Fin 29) := [4,6,13,14,17,19,25]
private noncomputable def box864 : List (Fin 29) := [4,6,11,14,19,20,24]
private noncomputable def box865 : List (Fin 29) := [4,8,9,13,17,22,24]
private noncomputable def box866 : List (Fin 29) := [2,9,11,15,17,23,24]
private noncomputable def box867 : List (Fin 29) := [4,7,12,14,17,20,23]
private noncomputable def box868 : List (Fin 29) := [2,7,11,14,17,21,27]
private noncomputable def box869 : List (Fin 29) := [6,8,11,13,15,19,24]
private noncomputable def box870 : List (Fin 29) := [2,6,10,13,19,23,27]
private noncomputable def box871 : List (Fin 29) := [4,7,9,14,17,20,25]
private noncomputable def box872 : List (Fin 29) := [4,7,9,13,17,19,27]
private noncomputable def box873 : List (Fin 29) := [2,6,9,13,21,23,27]
private noncomputable def box874 : List (Fin 29) := [2,6,11,14,17,21,28]
private noncomputable def box875 : List (Fin 29) := [5,6,9,14,17,19,27]
private noncomputable def box876 : List (Fin 29) := [2,6,8,15,20,23,27]
private noncomputable def box877 : List (Fin 29) := [6,9,11,13,17,18,23]
private noncomputable def box878 : List (Fin 29) := [4,8,11,13,16,20,24]
private noncomputable def box879 : List (Fin 29) := [4,8,11,14,16,19,24]
private noncomputable def box880 : List (Fin 29) := [3,8,11,14,17,20,24]
private noncomputable def box881 : List (Fin 29) := [2,9,12,15,18,20,24]
private noncomputable def box882 : List (Fin 29) := [2,8,13,15,19,21,23]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(9106,box20),(14007,box862),(4408,box18),(1885,box863),(1305,box864),(203,box865),(4872,box866),(1073,box867),(290,box868),(986,box869),(1885,box870),(3219,box871),(522,box872),(3016,box873),(203,box874),(1682,box875),(1711,box876),(899,box19),(58,box877),(1653,box878),(3451,box879),(203,box880),(638,box881),(1595,box882)] [] 14210
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box883 : List (Fin 29) := [4,6,9,11,16,21,23]
private noncomputable def pos146 := box883 :: pos144
private noncomputable def neg146 := box883 :: seedNeg
private noncomputable def mask146 := fullMask 1 box883 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box883 ||| a) eq144
private noncomputable def box884 : List (Fin 29) := [3,5,7,13,20,23,28]
private noncomputable def box885 : List (Fin 29) := [1,3,12,14,20,27,28]
private noncomputable def box886 : List (Fin 29) := [1,3,12,15,22,26,27]
private noncomputable def box887 : List (Fin 29) := [1,5,13,15,19,22,27]
private noncomputable def box888 : List (Fin 29) := [2,3,13,15,19,23,28]
private noncomputable def box889 : List (Fin 29) := [1,3,13,17,20,24,27]
private noncomputable def box890 : List (Fin 29) := [2,7,8,13,19,23,27]
private noncomputable def box891 : List (Fin 29) := [1,6,8,15,19,24,28]
private noncomputable def box892 : List (Fin 29) := [2,7,12,14,17,20,26]
private noncomputable def box893 : List (Fin 29) := [3,7,9,12,17,20,28]
private noncomputable def box894 : List (Fin 29) := [3,7,8,13,17,22,27]
private noncomputable def box895 : List (Fin 29) := [2,5,8,14,17,25,28]
private noncomputable def box896 : List (Fin 29) := [2,6,7,11,22,25,28]
private noncomputable def box897 : List (Fin 29) := [2,5,9,12,19,24,28]
private noncomputable def box898 : List (Fin 29) := [2,5,11,13,18,22,28]
private noncomputable def box899 : List (Fin 29) := [2,5,11,14,18,22,27]
private noncomputable def box900 : List (Fin 29) := [2,7,10,13,17,22,27]
private noncomputable def box901 : List (Fin 29) := [2,7,10,14,18,22,25]
private noncomputable def box902 : List (Fin 29) := [2,3,12,15,20,24,27]
private noncomputable def box903 : List (Fin 29) := [1,5,11,12,20,25,28]
private noncomputable def box904 : List (Fin 29) := [1,6,9,13,19,25,28]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(4495,box19),(3364,box20),(7395,box883),(667,box884),(493,box885),(1073,box886),(1218,box887),(1247,box888),(1972,box889),(29,box890),(783,box891),(3741,box18),(29,box892),(377,box893),(2233,box894),(2552,box895),(406,box896),(812,box897),(464,box898),(290,box899),(754,box900),(1479,box901),(1276,box902),(783,box903),(754,box904)] [] 9338
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box905 : List (Fin 29) := [1,8,12,14,16,21,26]
private noncomputable def box906 : List (Fin 29) := [1,8,12,13,19,21,25]
private noncomputable def box907 : List (Fin 29) := [1,8,12,13,16,23,26]
private noncomputable def box908 : List (Fin 29) := [1,8,11,17,20,21,23]
private noncomputable def box909 : List (Fin 29) := [1,8,11,15,19,21,24]
private noncomputable def box910 : List (Fin 29) := [1,5,10,14,19,22,28]
private noncomputable def box911 : List (Fin 29) := [2,8,9,16,17,20,25]
private noncomputable def box912 : List (Fin 29) := [4,6,7,13,18,22,27]
private noncomputable def box913 : List (Fin 29) := [4,5,7,17,19,22,25]
private noncomputable def box914 : List (Fin 29) := [3,6,7,14,17,23,27]
private noncomputable def box915 : List (Fin 29) := [2,4,10,13,18,23,28]
private noncomputable def box916 : List (Fin 29) := [3,6,10,12,16,22,27]
private noncomputable def box917 : List (Fin 29) := [2,7,9,12,19,22,26]
private noncomputable def box918 : List (Fin 29) := [2,8,10,11,16,22,28]
private noncomputable def box919 : List (Fin 29) := [1,6,9,16,18,23,27]
private noncomputable def box920 : List (Fin 29) := [1,7,9,13,16,25,28]
private noncomputable def box921 : List (Fin 29) := [1,6,9,11,19,26,28]
private noncomputable def box922 : List (Fin 29) := [1,6,9,13,18,24,28]
private noncomputable def box923 : List (Fin 29) := [1,5,9,13,21,23,28]
private noncomputable def box924 : List (Fin 29) := [3,5,8,15,18,22,26]
private noncomputable def box925 : List (Fin 29) := [3,5,11,13,17,20,27]
private noncomputable def box926 : List (Fin 29) := [2,5,9,15,20,22,25]
private noncomputable def box927 : List (Fin 29) := [4,6,8,11,19,20,28]
private noncomputable def box928 : List (Fin 29) := [4,8,10,12,15,17,27]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(783,box905),(725,box906),(174,box907),(406,box908),(1856,box909),(348,box910),(899,box911),(377,box912),(290,box913),(4118,box914),(2059,box915),(5075,box19),(957,box916),(261,box917),(1972,box918),(261,box919),(29,box920),(1044,box921),(1392,box922),(1305,box923),(3248,box20),(986,box924),(2262,box925),(3132,box926),(174,box927),(348,box928)] [] 8323
private theorem checked148 : leaf148.checkCount tally 6 376740 mask146 pos146 seedNeg := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq146 checked148
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box883 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.splitExcludes box862 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box856 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box838 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box829 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos134 seedNeg := SignCertificate.splitExcludes box818 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box808 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box791 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box776 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box768 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box761 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box751 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box743 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box736 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos90 seedNeg := SignCertificate.splitExcludes box731 (by decide) ok120 ok119
private theorem ok90 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box541 (by decide) ok118 ok91
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box21 (by decide) ok90 ok1

theorem region9 : SignCertificate.Excludes 28 6 [[2,5,6,9,15,23,28],[3,5,6,13,16,22,23],[0,6,11,15,19,20,25],[3,6,8,11,13,21,23],[1,2,5,12,19,23,27],[1,3,6,12,13,22,28],[1,4,8,13,17,20,26],[2,6,9,11,15,20,23],[2,5,8,9,15,17,28],[1,5,8,12,15,22,24],[1,4,11,12,15,20,23],[2,4,6,12,15,20,26],[2,4,5,12,14,23,27],[3,5,6,12,13,15,24],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,8,10,15,18,20,26],[0,4,12,14,19,24,26],[0,7,10,16,18,21,25]] := ok0

end MMSConjecture.N29K7
