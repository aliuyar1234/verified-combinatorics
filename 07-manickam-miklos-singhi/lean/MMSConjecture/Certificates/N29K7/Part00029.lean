import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00028

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,5,6,11,19,21,25]
private noncomputable def box1 : List (Fin 29) := [2,5,7,12,16,21,24]
private noncomputable def box2 : List (Fin 29) := [1,5,8,10,16,23,26]
private noncomputable def box3 : List (Fin 29) := [3,4,6,10,14,21,25]
private noncomputable def box4 : List (Fin 29) := [0,5,8,13,15,21,28]
private noncomputable def box5 : List (Fin 29) := [1,4,7,11,14,19,27]
private noncomputable def box6 : List (Fin 29) := [1,4,10,12,15,19,22]
private noncomputable def box7 : List (Fin 29) := [3,6,8,10,13,16,22]
private noncomputable def box8 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box9 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box10 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box11 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box12 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box13 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box14 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 29) := [0,8,9,15,17,23,27]
private noncomputable def box16 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box17 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box15,box16,box17]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [3,6,8,10,13,16,22] [1,4,10,12,15,19,22] [1,4,7,11,14,19,27] [0,5,8,13,15,21,28] [3,4,6,10,14,21,25] [1,5,8,10,16,23,26] [2,5,7,12,16,21,24] [2,5,6,11,19,21,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box18 : List (Fin 29) := [0,5,9,11,16,24,28]
private noncomputable def pos0 := box18 :: seedPos
private noncomputable def neg0 := box18 :: seedNeg
private noncomputable def mask0 := fullMask 1 box18 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [1,4,9,15,17,20,23]
private noncomputable def pos1 := box19 :: seedPos
private noncomputable def neg1 := box19 :: neg0
private noncomputable def mask1 := fullMask 1 box19 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [2,6,11,13,19,26,27]
private noncomputable def box21 : List (Fin 29) := [3,7,8,13,20,26,27]
private noncomputable def box22 : List (Fin 29) := [3,6,8,13,24,25,27]
private noncomputable def box23 : List (Fin 29) := [3,7,11,14,19,22,26]
private noncomputable def box24 : List (Fin 29) := [2,8,12,14,19,24,26]
private noncomputable def box25 : List (Fin 29) := [2,7,10,14,19,24,27]
private noncomputable def box26 : List (Fin 29) := [2,8,11,14,19,22,27]
private noncomputable def box27 : List (Fin 29) := [5,7,12,13,19,22,25]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(145,box16),(638,box19),(29,box20),(203,box21),(87,box22),(116,box23),(261,box18),(58,box24),(29,box25),(58,box26),(58,box27)] [] 406
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box28 : List (Fin 29) := [0,7,13,14,18,22,25]
private noncomputable def pos3 := box28 :: pos1
private noncomputable def neg3 := box28 :: neg0
private noncomputable def mask3 := fullMask 1 box28 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box28 ||| a) eq1
private noncomputable def box29 : List (Fin 29) := [1,5,9,13,15,21,25]
private noncomputable def pos4 := box29 :: pos1
private noncomputable def neg4 := box29 :: neg3
private noncomputable def mask4 := fullMask 1 box29 ||| mask1
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box29 ||| a) eq1
private noncomputable def box30 : List (Fin 29) := [3,7,10,12,19,24,27]
private noncomputable def box31 : List (Fin 29) := [3,7,8,18,19,23,27]
private noncomputable def box32 : List (Fin 29) := [3,7,8,16,20,23,27]
private noncomputable def box33 : List (Fin 29) := [2,4,11,20,23,24,27]
private noncomputable def box34 : List (Fin 29) := [3,8,12,16,20,23,24]
private noncomputable def box35 : List (Fin 29) := [4,6,8,17,21,24,26]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(145,box16),(377,box29),(29,box30),(116,box31),(29,box32),(87,box18),(29,box33),(29,box34),(29,box35)] [(29,box4)] 203
private theorem checked5 : leaf5.checkCount tally 6 376740 mask1 pos1 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos1 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq1 checked5
private noncomputable def box36 : List (Fin 29) := [2,4,8,14,18,20,24]
private noncomputable def pos6 := box36 :: pos4
private noncomputable def neg6 := box36 :: neg3
private noncomputable def mask6 := fullMask 1 box36 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box36 ||| a) eq4
private noncomputable def box37 : List (Fin 29) := [2,8,11,15,19,23,26]
private noncomputable def box38 : List (Fin 29) := [3,7,9,17,19,23,26]
private noncomputable def box39 : List (Fin 29) := [1,10,12,17,21,22,27]
private noncomputable def box40 : List (Fin 29) := [5,7,11,12,18,23,26]
private noncomputable def box41 : List (Fin 29) := [5,6,11,12,19,22,27]
private noncomputable def box42 : List (Fin 29) := [3,7,10,12,20,23,27]
private noncomputable def box43 : List (Fin 29) := [3,6,11,16,17,22,27]
private noncomputable def box44 : List (Fin 29) := [3,7,12,13,17,22,27]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(29,box37),(232,box16),(29,box38),(2146,box36),(1392,box18),(58,box39),(377,box15),(580,box28),(609,box17),(87,box40),(145,box41),(493,box42),(116,box43),(435,box44)] [] 1624
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box45 : List (Fin 29) := [3,6,7,9,12,19,26]
private noncomputable def pos8 := box45 :: pos6
private noncomputable def neg8 := box45 :: neg3
private noncomputable def mask8 := fullMask 1 box45 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box45 ||| a) eq6
private noncomputable def box46 : List (Fin 29) := [2,5,11,16,22,23,27]
private noncomputable def box47 : List (Fin 29) := [2,4,11,16,23,25,27]
private noncomputable def box48 : List (Fin 29) := [2,10,15,18,20,21,25]
private noncomputable def box49 : List (Fin 29) := [2,11,15,17,20,21,25]
private noncomputable def box50 : List (Fin 29) := [4,9,10,17,19,23,24]
private noncomputable def box51 : List (Fin 29) := [2,4,14,18,20,24,27]
private noncomputable def box52 : List (Fin 29) := [2,10,14,17,21,23,24]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(609,box16),(1363,box45),(319,box46),(203,box47),(290,box17),(29,box15),(609,box18),(29,box48),(87,box49),(899,box28),(29,box50),(232,box51),(348,box52)] [] 1218
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box53 : List (Fin 29) := [1,2,12,14,17,19,26]
private noncomputable def pos10 := box53 :: pos8
private noncomputable def neg10 := box53 :: neg3
private noncomputable def mask10 := fullMask 1 box53 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box53 ||| a) eq8
private noncomputable def box54 : List (Fin 29) := [5,6,10,18,20,22,25]
private noncomputable def box55 : List (Fin 29) := [4,7,10,15,20,22,25]
private noncomputable def box56 : List (Fin 29) := [4,8,10,13,20,23,25]
private noncomputable def box57 : List (Fin 29) := [4,7,8,13,21,23,27]
private noncomputable def box58 : List (Fin 29) := [6,8,10,14,21,22,24]
private noncomputable def box59 : List (Fin 29) := [3,6,8,18,20,23,27]
private noncomputable def box60 : List (Fin 29) := [3,6,10,13,19,23,27]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(29,box54),(261,box53),(203,box18),(116,box55),(29,box56),(58,box57),(29,box58),(87,box59),(29,box28),(29,box60)] [(29,box9)] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box61 : List (Fin 29) := [3,4,6,8,15,23,27]
private noncomputable def pos12 := box61 :: pos10
private noncomputable def neg12 := box61 :: neg3
private noncomputable def mask12 := fullMask 1 box61 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box61 ||| a) eq10
private noncomputable def box62 : List (Fin 29) := [7,10,12,16,18,19,24]
private noncomputable def box63 : List (Fin 29) := [8,11,15,17,19,20,22]
private noncomputable def box64 : List (Fin 29) := [2,10,13,17,18,21,26]
private noncomputable def box65 : List (Fin 29) := [2,9,12,16,20,21,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(58,box16),(348,box18),(406,box61),(29,box62),(29,box63),(87,box64),(406,box28),(319,box65)] [] 406
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box66 : List (Fin 29) := [2,6,8,11,15,21,25]
private noncomputable def pos14 := box66 :: pos12
private noncomputable def neg14 := box66 :: neg3
private noncomputable def mask14 := fullMask 1 box66 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box66 ||| a) eq12
private noncomputable def box67 : List (Fin 29) := [5,7,10,16,19,23,24]
private noncomputable def box68 : List (Fin 29) := [3,4,10,17,22,24,27]
private noncomputable def box69 : List (Fin 29) := [3,5,9,15,20,24,27]
private noncomputable def box70 : List (Fin 29) := [3,5,10,16,19,23,27]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(145,box16),(58,box18),(261,box66),(58,box15),(29,box17),(29,box67),(58,box68),(58,box69),(29,box70),(116,box28)] [] 203
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box71 : List (Fin 29) := [2,3,6,10,17,26,27]
private noncomputable def pos16 := box71 :: pos14
private noncomputable def neg16 := box71 :: neg3
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [1,4,9,15,17,20,23] [1,5,9,13,15,21,25] [2,4,8,14,18,20,24] [3,6,7,9,12,19,26] [1,2,12,14,17,19,26] [3,4,6,8,15,23,27] [2,6,8,11,15,21,25] [2,3,6,10,17,26,27]
private theorem cached16 : fullMask 1 box71 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box71 ||| a) eq14).trans cached16
private noncomputable def box72 : List (Fin 29) := [4,8,11,16,19,21,24]
private noncomputable def box73 : List (Fin 29) := [5,8,12,15,20,21,23]
private noncomputable def box74 : List (Fin 29) := [4,9,12,15,19,22,23]
private noncomputable def box75 : List (Fin 29) := [3,9,10,18,21,23,24]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(203,box71),(87,box16),(29,box15),(203,box28),(116,box18),(87,box72),(87,box73),(29,box74),(29,box75)] [(29,box9)] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box76 : List (Fin 29) := [2,3,5,10,19,21,28]
private noncomputable def pos18 := box76 :: pos16
private noncomputable def neg18 := box76 :: neg3
private noncomputable def mask18 := fullMask 1 box76 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box76 ||| a) eq16
private noncomputable def box77 : List (Fin 29) := [4,6,11,15,16,24,26]
private noncomputable def box78 : List (Fin 29) := [4,6,11,12,20,23,26]
private noncomputable def box79 : List (Fin 29) := [5,9,11,13,16,20,26]
private noncomputable def box80 : List (Fin 29) := [4,8,12,16,18,20,24]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(203,box76),(203,box15),(203,box28),(58,box77),(116,box78),(29,box79),(29,box80)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box81 : List (Fin 29) := [3,6,8,12,17,21,23]
private noncomputable def pos20 := box81 :: pos18
private noncomputable def neg20 := box81 :: neg3
private noncomputable def mask20 := fullMask 1 box81 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box81 ||| a) eq18
private noncomputable def box82 : List (Fin 29) := [2,5,10,16,19,25,27]
private noncomputable def box83 : List (Fin 29) := [2,4,10,19,20,26,27]
private noncomputable def box84 : List (Fin 29) := [4,9,11,14,15,20,27]
private noncomputable def box85 : List (Fin 29) := [2,9,10,15,18,24,26]
private noncomputable def box86 : List (Fin 29) := [2,4,13,15,20,25,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(29,box16),(203,box81),(29,box82),(174,box18),(203,box28),(116,box83),(29,box84),(29,box85),(29,box86)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box87 : List (Fin 29) := [1,4,6,13,17,23,27]
private noncomputable def pos22 := box87 :: pos20
private noncomputable def neg22 := box87 :: neg3
private noncomputable def mask22 := fullMask 1 box87 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box87 ||| a) eq20
private noncomputable def box88 : List (Fin 29) := [7,9,12,14,15,22,24]
private noncomputable def box89 : List (Fin 29) := [3,7,10,15,20,21,26]
private noncomputable def box90 : List (Fin 29) := [3,8,11,12,20,22,26]
private noncomputable def box91 : List (Fin 29) := [3,8,10,15,18,21,26]
private noncomputable def box92 : List (Fin 29) := [2,9,10,15,19,22,26]
private noncomputable def box93 : List (Fin 29) := [2,8,14,16,19,21,25]
private noncomputable def box94 : List (Fin 29) := [2,8,11,17,19,22,25]
private noncomputable def box95 : List (Fin 29) := [2,8,12,18,20,22,24]
private noncomputable def box96 : List (Fin 29) := [3,11,12,14,19,20,25]
private noncomputable def box97 : List (Fin 29) := [7,10,11,12,18,20,25]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(58,box16),(29,box88),(348,box18),(406,box87),(232,box89),(29,box90),(116,box91),(29,box92),(116,box28),(58,box93),(174,box94),(29,box95),(29,box96),(29,box97)] [] 406
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box98 : List (Fin 29) := [3,6,8,10,17,21,26]
private noncomputable def pos24 := box98 :: pos22
private noncomputable def neg24 := box98 :: neg3
private noncomputable def mask24 := fullMask 1 box98 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box98 ||| a) eq22
private noncomputable def box99 : List (Fin 29) := [2,4,13,16,20,23,27]
private noncomputable def box100 : List (Fin 29) := [2,5,12,14,20,23,27]
private noncomputable def box101 : List (Fin 29) := [2,5,12,16,19,22,27]
private noncomputable def box102 : List (Fin 29) := [2,5,10,16,20,23,27]
private noncomputable def box103 : List (Fin 29) := [2,9,11,15,19,22,25]
private noncomputable def box104 : List (Fin 29) := [4,9,11,15,18,20,24]
private noncomputable def box105 : List (Fin 29) := [2,7,9,15,19,23,27]
private noncomputable def box106 : List (Fin 29) := [2,4,12,15,21,24,27]
private noncomputable def box107 : List (Fin 29) := [1,4,12,19,23,24,27]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(87,box16),(174,box28),(116,box18),(203,box98),(29,box99),(29,box100),(29,box101),(29,box102),(29,box103),(29,box104),(29,box105),(29,box106),(29,box107)] [] 203
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box108 : List (Fin 29) := [1,3,12,14,19,21,25]
private noncomputable def pos26 := box108 :: pos24
private noncomputable def neg26 := box108 :: neg3
private noncomputable def mask26 := fullMask 1 box108 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box108 ||| a) eq24
private noncomputable def box109 : List (Fin 29) := [2,6,8,18,22,23,27]
private noncomputable def box110 : List (Fin 29) := [4,8,10,13,18,20,26]
private noncomputable def box111 : List (Fin 29) := [5,7,10,13,18,20,26]
private noncomputable def box112 : List (Fin 29) := [4,6,7,17,20,23,27]
private noncomputable def box113 : List (Fin 29) := [4,7,8,13,18,24,27]
private noncomputable def box114 : List (Fin 29) := [6,8,10,15,17,20,24]
private noncomputable def box115 : List (Fin 29) := [2,8,10,15,17,22,27]
private noncomputable def box116 : List (Fin 29) := [5,7,8,15,18,23,26]
private noncomputable def box117 : List (Fin 29) := [4,7,10,13,16,23,26]
private noncomputable def box118 : List (Fin 29) := [2,7,10,15,18,22,27]
private noncomputable def box119 : List (Fin 29) := [4,6,10,13,18,23,26]
private noncomputable def box120 : List (Fin 29) := [4,8,10,13,16,22,26]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(87,box109),(406,box18),(551,box108),(29,box110),(29,box111),(145,box112),(29,box113),(58,box114),(58,box115),(29,box116),(29,box28),(58,box15),(29,box117),(116,box118),(58,box119),(58,box120)] [(87,box9)] 406
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box121 : List (Fin 29) := [3,7,10,12,15,17,21]
private noncomputable def pos28 := box121 :: pos26
private noncomputable def neg28 := box121 :: neg3
private noncomputable def mask28 := fullMask 1 box121 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box121 ||| a) eq26
private noncomputable def box122 : List (Fin 29) := [3,5,8,14,22,24,27]
private noncomputable def box123 : List (Fin 29) := [1,6,8,18,22,25,27]
private noncomputable def box124 : List (Fin 29) := [2,4,9,17,20,26,27]
private noncomputable def box125 : List (Fin 29) := [2,5,9,17,23,24,26]
private noncomputable def box126 : List (Fin 29) := [2,4,12,16,23,24,26]
private noncomputable def box127 : List (Fin 29) := [2,4,10,19,22,25,26]
private noncomputable def box128 : List (Fin 29) := [1,6,14,16,21,23,26]
private noncomputable def box129 : List (Fin 29) := [2,6,9,16,19,23,27]
private noncomputable def box130 : List (Fin 29) := [2,5,11,14,20,23,27]
private noncomputable def box131 : List (Fin 29) := [2,6,10,13,20,23,27]
private noncomputable def box132 : List (Fin 29) := [2,6,11,17,18,23,26]
private noncomputable def box133 : List (Fin 29) := [2,6,9,14,21,23,27]
private noncomputable def box134 : List (Fin 29) := [2,4,13,16,20,25,26]
private noncomputable def box135 : List (Fin 29) := [2,5,11,17,20,23,26]
private noncomputable def box136 : List (Fin 29) := [2,4,11,18,20,23,27]
private noncomputable def box137 : List (Fin 29) := [4,6,8,15,20,23,26]
private noncomputable def box138 : List (Fin 29) := [4,6,8,14,20,24,26]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(1653,box16),(4466,box121),(3016,box18),(203,box122),(2465,box123),(667,box124),(377,box125),(609,box126),(116,box127),(232,box128),(261,box129),(232,box130),(87,box131),(609,box132),(348,box133),(551,box134),(435,box17),(1537,box28),(406,box135),(406,box136),(203,box137),(464,box138)] [] 4669
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box139 : List (Fin 29) := [1,2,5,8,23,24,28]
private noncomputable def pos30 := box139 :: pos28
private noncomputable def neg30 := box139 :: neg3
private noncomputable def mask30 := fullMask 1 box139 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box139 ||| a) eq28
private noncomputable def box140 : List (Fin 29) := [4,8,11,13,17,19,26]
private noncomputable def box141 : List (Fin 29) := [4,7,11,12,17,20,27]
private noncomputable def box142 : List (Fin 29) := [3,6,10,14,17,22,27]
private noncomputable def box143 : List (Fin 29) := [3,9,11,12,17,21,27]
private noncomputable def box144 : List (Fin 29) := [3,6,11,15,16,22,27]
private noncomputable def box145 : List (Fin 29) := [3,6,12,14,17,21,27]
private noncomputable def box146 : List (Fin 29) := [4,6,10,15,18,21,26]
private noncomputable def box147 : List (Fin 29) := [3,9,10,15,16,20,27]
private noncomputable def box148 : List (Fin 29) := [6,9,10,12,16,20,26]
private noncomputable def box149 : List (Fin 29) := [3,6,11,16,18,21,26]
private noncomputable def box150 : List (Fin 29) := [3,10,11,16,19,20,24]
private noncomputable def box151 : List (Fin 29) := [5,9,13,15,17,20,22]
private noncomputable def box152 : List (Fin 29) := [4,9,12,15,20,21,22]
private noncomputable def box153 : List (Fin 29) := [3,9,12,15,17,19,26]
private noncomputable def box154 : List (Fin 29) := [4,6,10,16,19,21,25]
private noncomputable def box155 : List (Fin 29) := [1,9,12,16,19,22,26]
private noncomputable def box156 : List (Fin 29) := [4,10,11,12,17,20,26]
private noncomputable def box157 : List (Fin 29) := [4,10,11,16,17,19,24]
private noncomputable def box158 : List (Fin 29) := [2,6,12,15,18,21,27]
private noncomputable def box159 : List (Fin 29) := [3,6,11,15,18,20,27]
private noncomputable def box160 : List (Fin 29) := [1,9,11,17,19,21,27]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(17545,box139),(2668,box140),(928,box18),(15805,box28),(812,box16),(3480,box141),(29,box142),(783,box143),(203,box144),(3219,box145),(3509,box146),(6554,box147),(1015,box148),(4988,box149),(493,box150),(812,box151),(1131,box152),(1914,box153),(3480,box154),(1305,box155),(3886,box156),(319,box157),(1740,box158),(1102,box159),(435,box160),(1740,box15)] [] 19285
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box161 : List (Fin 29) := [2,4,12,15,19,20,22]
private noncomputable def pos32 := box161 :: pos30
private noncomputable def neg32 := box161 :: neg3
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 mask16 [2,3,5,10,19,21,28] [3,6,8,12,17,21,23] [1,4,6,13,17,23,27] [3,6,8,10,17,21,26] [1,3,12,14,19,21,25] [3,7,10,12,15,17,21] [1,2,5,8,23,24,28] [2,4,12,15,19,20,22]
private theorem cached32 : fullMask 1 box161 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box161 ||| a) eq30).trans cached32
private noncomputable def box162 : List (Fin 29) := [6,8,9,11,17,21,27]
private noncomputable def box163 : List (Fin 29) := [6,7,8,14,17,21,27]
private noncomputable def box164 : List (Fin 29) := [3,7,10,16,20,21,25]
private noncomputable def box165 : List (Fin 29) := [3,7,10,18,19,21,25]
private noncomputable def box166 : List (Fin 29) := [3,7,9,17,19,21,26]
private noncomputable def box167 : List (Fin 29) := [3,6,8,10,21,25,28]
private noncomputable def box168 : List (Fin 29) := [3,6,8,17,20,23,26]
private noncomputable def box169 : List (Fin 29) := [3,6,8,13,18,26,27]
private noncomputable def box170 : List (Fin 29) := [1,7,10,18,21,23,26]
private noncomputable def box171 : List (Fin 29) := [5,7,10,12,18,21,26]
private noncomputable def box172 : List (Fin 29) := [4,6,10,13,20,21,26]
private noncomputable def box173 : List (Fin 29) := [1,6,10,14,20,25,27]
private noncomputable def box174 : List (Fin 29) := [3,6,10,14,17,25,26]
private noncomputable def box175 : List (Fin 29) := [3,8,10,14,17,22,26]
private noncomputable def box176 : List (Fin 29) := [3,7,10,14,17,23,26]
private noncomputable def box177 : List (Fin 29) := [2,7,8,13,21,24,27]
private noncomputable def box178 : List (Fin 29) := [3,7,8,13,21,25,26]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(1189,box161),(290,box15),(29,box162),(1189,box18),(87,box163),(580,box28),(87,box164),(29,box165),(87,box166),(29,box167),(145,box168),(493,box169),(87,box170),(29,box171),(29,box172),(290,box173),(116,box174),(29,box175),(116,box176),(29,box177),(87,box178)] [] 1218
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box179 : List (Fin 29) := [1,7,11,14,17,21,22]
private noncomputable def pos34 := box179 :: pos32
private noncomputable def neg34 := box179 :: neg3
private noncomputable def mask34 := fullMask 1 box179 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box179 ||| a) eq32
private noncomputable def box180 : List (Fin 29) := [2,4,12,17,20,24,26]
private noncomputable def box181 : List (Fin 29) := [3,5,10,14,18,25,26]
private noncomputable def box182 : List (Fin 29) := [3,7,8,17,20,24,25]
private noncomputable def box183 : List (Fin 29) := [2,4,8,16,21,25,27]
private noncomputable def box184 : List (Fin 29) := [3,4,8,15,23,24,27]
private noncomputable def box185 : List (Fin 29) := [3,6,10,13,19,23,26]
private noncomputable def box186 : List (Fin 29) := [1,4,10,18,20,26,27]
private noncomputable def box187 : List (Fin 29) := [2,5,9,13,20,25,27]
private noncomputable def box188 : List (Fin 29) := [2,4,10,16,20,24,27]
private noncomputable def box189 : List (Fin 29) := [4,7,10,13,18,20,26]
private noncomputable def box190 : List (Fin 29) := [2,6,10,15,19,23,26]
private noncomputable def box191 : List (Fin 29) := [4,6,8,16,19,24,25]
private noncomputable def box192 : List (Fin 29) := [2,5,8,16,19,25,27]
private noncomputable def box193 : List (Fin 29) := [2,4,9,17,19,25,27]
private noncomputable def box194 : List (Fin 29) := [2,8,10,13,17,25,26]
private noncomputable def box195 : List (Fin 29) := [2,7,8,15,20,25,26]
private noncomputable def box196 : List (Fin 29) := [3,6,9,15,18,23,26]
private noncomputable def box197 : List (Fin 29) := [3,6,8,15,18,23,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(29,box180),(116,box181),(145,box182),(2001,box16),(2668,box18),(4640,box179),(58,box183),(696,box184),(2610,box185),(29,box186),(1247,box187),(725,box188),(87,box189),(377,box190),(580,box191),(638,box192),(464,box193),(725,box194),(406,box195),(290,box196),(812,box197)] [] 4669
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box198 : List (Fin 29) := [4,6,10,12,15,19,23]
private noncomputable def pos36 := box198 :: pos34
private noncomputable def neg36 := box198 :: neg3
private noncomputable def mask36 := fullMask 1 box198 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box198 ||| a) eq34
private noncomputable def box199 : List (Fin 29) := [1,5,8,18,20,26,27]
private noncomputable def box200 : List (Fin 29) := [2,3,13,16,21,24,27]
private noncomputable def box201 : List (Fin 29) := [3,6,9,18,20,21,26]
private noncomputable def box202 : List (Fin 29) := [3,6,8,17,21,22,26]
private noncomputable def box203 : List (Fin 29) := [2,7,8,17,20,23,26]
private noncomputable def box204 : List (Fin 29) := [2,3,8,15,20,26,28]
private noncomputable def box205 : List (Fin 29) := [2,7,8,16,20,22,27]
private noncomputable def box206 : List (Fin 29) := [2,3,11,17,20,25,27]
private noncomputable def box207 : List (Fin 29) := [2,8,10,17,18,21,26]
private noncomputable def box208 : List (Fin 29) := [3,6,9,14,19,21,27]
private noncomputable def box209 : List (Fin 29) := [3,5,9,14,21,23,26]
private noncomputable def box210 : List (Fin 29) := [2,4,8,17,21,24,27]
private noncomputable def box211 : List (Fin 29) := [2,7,9,16,19,21,27]
private noncomputable def box212 : List (Fin 29) := [1,3,13,17,21,26,27]
private noncomputable def box213 : List (Fin 29) := [2,8,12,13,20,21,26]
private noncomputable def box214 : List (Fin 29) := [1,8,10,19,20,22,26]
private noncomputable def box215 : List (Fin 29) := [2,5,8,17,20,23,27]
private noncomputable def box216 : List (Fin 29) := [3,5,11,17,19,21,26]
private noncomputable def box217 : List (Fin 29) := [1,7,8,17,20,24,27]
private noncomputable def box218 : List (Fin 29) := [1,3,8,16,21,27,28]
private noncomputable def box219 : List (Fin 29) := [3,5,9,17,20,22,26]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(145,box199),(2233,box28),(2117,box18),(2436,box198),(145,box200),(203,box201),(145,box202),(174,box203),(406,box204),(87,box205),(609,box206),(261,box207),(58,box208),(58,box209),(406,box210),(174,box211),(551,box212),(406,box213),(145,box214),(174,box215),(116,box216),(174,box217),(319,box218),(232,box219)] [] 2842
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box220 : List (Fin 29) := [1,3,7,15,23,24,26]
private noncomputable def pos38 := box220 :: pos36
private noncomputable def neg38 := box220 :: neg3
private noncomputable def mask38 := fullMask 1 box220 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box220 ||| a) eq36
private noncomputable def box221 : List (Fin 29) := [3,8,10,13,19,21,25]
private noncomputable def box222 : List (Fin 29) := [4,5,9,12,19,22,27]
private noncomputable def box223 : List (Fin 29) := [4,6,9,12,17,22,27]
private noncomputable def box224 : List (Fin 29) := [2,6,10,13,18,22,27]
private noncomputable def box225 : List (Fin 29) := [4,9,11,13,17,19,25]
private noncomputable def box226 : List (Fin 29) := [6,8,9,13,17,20,25]
private noncomputable def box227 : List (Fin 29) := [4,9,11,15,17,20,23]
private noncomputable def box228 : List (Fin 29) := [2,7,11,13,17,21,27]
private noncomputable def box229 : List (Fin 29) := [5,8,11,14,16,21,23]
private noncomputable def box230 : List (Fin 29) := [4,8,10,13,17,21,25]
private noncomputable def box231 : List (Fin 29) := [2,6,10,14,19,21,27]
private noncomputable def box232 : List (Fin 29) := [2,6,11,16,19,21,26]
private noncomputable def box233 : List (Fin 29) := [1,6,10,17,19,22,27]
private noncomputable def box234 : List (Fin 29) := [3,5,12,17,19,21,25]
private noncomputable def box235 : List (Fin 29) := [2,5,11,15,17,22,27]
private noncomputable def box236 : List (Fin 29) := [5,8,10,12,18,20,25]
private noncomputable def box237 : List (Fin 29) := [5,8,12,16,17,20,22]
private noncomputable def box238 : List (Fin 29) := [2,8,11,16,18,21,25]
private noncomputable def box239 : List (Fin 29) := [3,8,9,13,17,20,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(3596,box28),(8381,box16),(9686,box18),(3248,box221),(15689,box220),(2349,box222),(1479,box223),(4263,box224),(493,box225),(580,box226),(2291,box227),(1624,box228),(87,box229),(3074,box230),(8294,box231),(2378,box232),(1073,box233),(232,box234),(87,box235),(406,box236),(5220,box237),(1421,box238),(1189,box239)] [(2291,box9)] 18067
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box240 : List (Fin 29) := [2,4,10,15,18,23,27]
private noncomputable def box241 : List (Fin 29) := [1,6,12,17,21,22,25]
private noncomputable def box242 : List (Fin 29) := [3,7,10,13,19,21,25]
private noncomputable def box243 : List (Fin 29) := [3,8,10,13,17,21,25]
private noncomputable def box244 : List (Fin 29) := [3,7,12,15,18,20,24]
private noncomputable def box245 : List (Fin 29) := [3,5,8,14,17,23,27]
private noncomputable def box246 : List (Fin 29) := [3,8,12,15,17,21,23]
private noncomputable def box247 : List (Fin 29) := [2,5,8,15,20,22,27]
private noncomputable def box248 : List (Fin 29) := [2,6,8,12,19,24,27]
private noncomputable def box249 : List (Fin 29) := [3,6,8,15,20,23,25]
private noncomputable def box250 : List (Fin 29) := [3,6,9,12,19,23,26]
private noncomputable def box251 : List (Fin 29) := [1,6,9,18,20,23,26]
private noncomputable def box252 : List (Fin 29) := [3,4,7,17,20,23,27]
private noncomputable def box253 : List (Fin 29) := [1,6,11,15,19,23,26]
private noncomputable def box254 : List (Fin 29) := [2,6,10,14,18,22,26]
private noncomputable def box255 : List (Fin 29) := [4,7,12,16,17,20,23]
private noncomputable def box256 : List (Fin 29) := [2,7,11,14,17,21,26]
private noncomputable def box257 : List (Fin 29) := [2,7,9,14,17,23,26]
private noncomputable def box258 : List (Fin 29) := [4,8,9,12,16,21,26]
private noncomputable def box259 : List (Fin 29) := [3,6,9,14,17,22,26]
private noncomputable def box260 : List (Fin 29) := [2,4,8,16,19,24,27]
private noncomputable def box261 : List (Fin 29) := [1,6,12,15,20,22,26]
private noncomputable def box262 : List (Fin 29) := [2,7,10,13,17,21,27]
private noncomputable def box263 : List (Fin 29) := [1,5,10,17,21,23,26]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(1827,box240),(5510,box18),(3016,box16),(609,box241),(2900,box28),(2552,box242),(2146,box243),(145,box244),(290,box245),(406,box246),(1943,box247),(1073,box248),(319,box249),(638,box250),(348,box251),(667,box252),(2465,box253),(290,box254),(667,box255),(551,box256),(116,box257),(551,box258),(1363,box259),(1798,box260),(1421,box261),(928,box262),(783,box263)] [] 8526
private theorem checked40 : leaf40.checkCount tally 6 376740 mask38 pos38 neg3 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq38 checked40
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg3 := SignCertificate.splitExcludes box220 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg3 := SignCertificate.splitExcludes box198 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg3 := SignCertificate.splitExcludes box179 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg3 := SignCertificate.splitExcludes box161 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg3 := SignCertificate.splitExcludes box139 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg3 := SignCertificate.splitExcludes box121 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg3 := SignCertificate.splitExcludes box108 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg3 := SignCertificate.splitExcludes box98 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg3 := SignCertificate.splitExcludes box87 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg3 := SignCertificate.splitExcludes box81 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg3 := SignCertificate.splitExcludes box76 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg3 := SignCertificate.splitExcludes box71 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg3 := SignCertificate.splitExcludes box66 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg3 := SignCertificate.splitExcludes box61 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg3 := SignCertificate.splitExcludes box53 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg3 := SignCertificate.splitExcludes box45 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg3 := SignCertificate.splitExcludes box36 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.splitExcludes box29 (by decide) ok6 ok5
private noncomputable def box264 : List (Fin 29) := [2,4,8,10,14,19,27]
private noncomputable def pos41 := box264 :: pos3
private noncomputable def neg41 := box264 :: neg0
private noncomputable def mask41 := fullMask 1 box264 ||| mask3
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box264 ||| a) eq3
private noncomputable def box265 : List (Fin 29) := [3,9,11,15,18,22,25]
private noncomputable def box266 : List (Fin 29) := [3,7,13,15,19,22,25]
private noncomputable def box267 : List (Fin 29) := [3,7,12,15,20,22,25]
private noncomputable def box268 : List (Fin 29) := [5,7,12,15,18,23,24]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(58,box16),(203,box264),(145,box18),(203,box17),(58,box265),(29,box266),(116,box267),(29,box268)] [] 203
private theorem checked42 : leaf42.checkCount tally 6 376740 mask3 pos3 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos3 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq3 checked42
private noncomputable def box269 : List (Fin 29) := [1,3,12,14,18,21,23]
private noncomputable def pos43 := box269 :: pos41
private noncomputable def neg43 := box269 :: neg0
private noncomputable def mask43 := fullMask 1 box269 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box269 ||| a) eq41
private noncomputable def box270 : List (Fin 29) := [4,7,11,13,17,22,26]
private noncomputable def box271 : List (Fin 29) := [4,6,8,10,21,26,28]
private noncomputable def box272 : List (Fin 29) := [4,7,8,14,20,22,27]
private noncomputable def box273 : List (Fin 29) := [5,6,8,15,20,22,27]
private noncomputable def box274 : List (Fin 29) := [6,7,8,13,20,22,27]
private noncomputable def box275 : List (Fin 29) := [5,8,10,14,17,20,26]
private noncomputable def box276 : List (Fin 29) := [2,7,10,13,19,25,27]
private noncomputable def box277 : List (Fin 29) := [2,7,10,16,20,22,27]
private noncomputable def box278 : List (Fin 29) := [4,6,7,16,19,26,27]
private noncomputable def box279 : List (Fin 29) := [5,7,8,13,20,25,26]
private noncomputable def box280 : List (Fin 29) := [4,6,8,17,19,25,26]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(377,box18),(29,box270),(580,box269),(29,box271),(29,box272),(29,box273),(29,box274),(145,box275),(145,box276),(87,box277),(58,box278),(29,box15),(29,box279),(87,box280)] [] 406
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box281 : List (Fin 29) := [1,7,10,12,16,19,22]
private noncomputable def pos45 := box281 :: pos43
private noncomputable def neg45 := box281 :: neg0
private noncomputable def mask45 := fullMask 1 box281 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box281 ||| a) eq43
private noncomputable def box282 : List (Fin 29) := [3,5,9,14,21,24,27]
private noncomputable def box283 : List (Fin 29) := [3,6,9,13,18,25,27]
private noncomputable def box284 : List (Fin 29) := [2,6,9,15,21,24,27]
private noncomputable def box285 : List (Fin 29) := [4,6,11,15,18,24,25]
private noncomputable def box286 : List (Fin 29) := [2,4,8,15,24,25,28]
private noncomputable def box287 : List (Fin 29) := [4,5,8,14,23,24,27]
private noncomputable def box288 : List (Fin 29) := [2,4,9,18,23,26,27]
private noncomputable def box289 : List (Fin 29) := [3,6,8,17,21,25,26]
private noncomputable def box290 : List (Fin 29) := [3,6,8,15,18,26,27]
private noncomputable def box291 : List (Fin 29) := [3,6,11,15,18,23,26]
private noncomputable def box292 : List (Fin 29) := [2,6,11,15,20,25,26]
private noncomputable def box293 : List (Fin 29) := [3,4,13,15,19,25,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(580,box16),(2291,box281),(174,box282),(145,box283),(406,box284),(783,box18),(464,box17),(29,box285),(261,box286),(203,box287),(116,box288),(551,box289),(145,box290),(174,box291),(174,box292),(435,box293)] [(203,box10)] 1624
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box294 : List (Fin 29) := [0,2,10,11,20,25,28]
private noncomputable def pos47 := box294 :: pos45
private noncomputable def neg47 := box294 :: neg0
private noncomputable def mask47 := fullMask 1 box294 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box294 ||| a) eq45
private noncomputable def box295 : List (Fin 29) := [1,2,9,13,17,21,27]
private noncomputable def pos48 := box295 :: pos45
private noncomputable def neg48 := box295 :: neg47
private noncomputable def mask48 := fullMask 1 box295 ||| mask45
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box295 ||| a) eq45
private noncomputable def box296 : List (Fin 29) := [6,7,10,16,19,22,24]
private noncomputable def box297 : List (Fin 29) := [4,6,8,15,20,24,26]
private noncomputable def box298 : List (Fin 29) := [4,7,8,15,20,23,26]
private noncomputable def box299 : List (Fin 29) := [5,6,12,14,18,23,25]
private noncomputable def box300 : List (Fin 29) := [3,8,11,16,18,22,25]
private noncomputable def box301 : List (Fin 29) := [3,7,8,19,21,23,26]
private noncomputable def box302 : List (Fin 29) := [3,7,12,15,19,22,25]
private noncomputable def box303 : List (Fin 29) := [3,6,11,14,19,23,26]
private noncomputable def box304 : List (Fin 29) := [5,8,10,13,18,22,25]
private noncomputable def box305 : List (Fin 29) := [5,6,10,16,18,23,25]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(29,box296),(116,box18),(203,box295),(58,box297),(58,box298),(29,box299),(87,box16),(29,box300),(29,box301),(87,box302),(58,box303),(29,box304),(29,box305)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask45 pos45 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos45 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq45 checked49
private noncomputable def box306 : List (Fin 29) := [4,5,7,11,16,19,24]
private noncomputable def pos50 := box306 :: pos48
private noncomputable def neg50 := box306 :: neg47
private noncomputable def mask50 := fullMask 1 box306 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box306 ||| a) eq48
private noncomputable def box307 : List (Fin 29) := [3,7,9,13,20,22,27]
private noncomputable def box308 : List (Fin 29) := [3,6,12,14,17,22,27]
private noncomputable def box309 : List (Fin 29) := [2,9,13,15,18,22,26]
private noncomputable def box310 : List (Fin 29) := [3,9,10,15,18,21,26]
private noncomputable def box311 : List (Fin 29) := [3,8,14,15,17,22,25]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(174,box294),(203,box306),(87,box15),(116,box17),(58,box307),(58,box308),(29,box16),(29,box309),(29,box310),(58,box311)] [] 203
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box312 : List (Fin 29) := [1,3,10,14,17,22,25]
private noncomputable def pos52 := box312 :: pos50
private noncomputable def neg52 := box312 :: neg47
private noncomputable def mask52 : Nat := unionDigits% 29 1 1 seedMask [1,4,9,15,17,20,23] [0,7,13,14,18,22,25] [2,4,8,10,14,19,27] [1,3,12,14,18,21,23] [1,7,10,12,16,19,22] [1,2,9,13,17,21,27] [4,5,7,11,16,19,24] [1,3,10,14,17,22,25]
private theorem cached52 : fullMask 1 box312 ||| mask50 = mask52 := by decide +kernel
private theorem eq52 : fullUnion 1 pos52 = mask52 := (congrArg (fun a => fullMask 1 box312 ||| a) eq50).trans cached52
private noncomputable def box313 : List (Fin 29) := [4,7,9,16,19,21,26]
private noncomputable def box314 : List (Fin 29) := [5,8,9,13,19,21,26]
private noncomputable def box315 : List (Fin 29) := [6,7,11,15,19,21,24]
private noncomputable def box316 : List (Fin 29) := [5,6,8,13,20,23,27]
private noncomputable def box317 : List (Fin 29) := [4,7,8,13,20,25,26]
private noncomputable def box318 : List (Fin 29) := [5,7,8,12,20,23,27]
private noncomputable def box319 : List (Fin 29) := [2,7,8,15,19,26,27]
private noncomputable def box320 : List (Fin 29) := [4,6,8,13,19,24,27]
private noncomputable def box321 : List (Fin 29) := [2,8,12,16,19,21,26]
private noncomputable def box322 : List (Fin 29) := [2,6,12,17,20,21,27]
private noncomputable def box323 : List (Fin 29) := [2,7,11,16,19,21,27]
private noncomputable def box324 : List (Fin 29) := [2,7,9,13,21,24,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(377,box313),(609,box314),(6496,box312),(1131,box315),(2581,box18),(1595,box316),(348,box317),(580,box318),(493,box17),(2088,box16),(174,box15),(116,box319),(696,box320),(551,box321),(58,box322),(1189,box323),(928,box324)] [(667,box9)] 4669
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box325 : List (Fin 29) := [3,6,8,14,16,18,23]
private noncomputable def pos54 := box325 :: pos52
private noncomputable def neg54 := box325 :: neg47
private noncomputable def mask54 := fullMask 1 box325 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box325 ||| a) eq52
private noncomputable def box326 : List (Fin 29) := [1,6,12,15,21,25,27]
private noncomputable def box327 : List (Fin 29) := [4,7,9,12,19,22,27]
private noncomputable def box328 : List (Fin 29) := [1,5,11,17,21,26,27]
private noncomputable def box329 : List (Fin 29) := [2,7,12,13,21,22,27]
private noncomputable def box330 : List (Fin 29) := [4,9,10,13,15,22,27]
private noncomputable def box331 : List (Fin 29) := [5,8,12,14,15,21,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(29,box326),(174,box294),(261,box325),(87,box327),(29,box328),(145,box17),(29,box16),(29,box329),(29,box330),(29,box331)] [] 203
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box332 : List (Fin 29) := [1,5,8,15,19,21,24]
private noncomputable def pos56 := box332 :: pos54
private noncomputable def neg56 := box332 :: neg47
private noncomputable def mask56 := fullMask 1 box332 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box332 ||| a) eq54
private noncomputable def box333 : List (Fin 29) := [2,6,14,16,18,23,26]
private noncomputable def box334 : List (Fin 29) := [3,7,10,13,17,23,27]
private noncomputable def box335 : List (Fin 29) := [4,6,11,12,18,22,27]
private noncomputable def box336 : List (Fin 29) := [2,4,12,16,18,23,28]
private noncomputable def box337 : List (Fin 29) := [4,9,11,12,16,23,26]
private noncomputable def box338 : List (Fin 29) := [4,9,11,13,15,23,26]
private noncomputable def box339 : List (Fin 29) := [4,7,9,13,17,25,26]
private noncomputable def box340 : List (Fin 29) := [3,6,11,13,18,25,26]
private noncomputable def box341 : List (Fin 29) := [3,6,9,14,17,24,27]
private noncomputable def box342 : List (Fin 29) := [3,6,9,13,17,25,27]
private noncomputable def box343 : List (Fin 29) := [2,10,12,14,18,22,26]
private noncomputable def box344 : List (Fin 29) := [2,7,12,14,18,22,27]
private noncomputable def box345 : List (Fin 29) := [4,7,11,14,16,22,26]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(377,box333),(1885,box294),(7859,box332),(3567,box334),(203,box335),(348,box336),(2639,box16),(725,box337),(319,box338),(58,box339),(1218,box340),(348,box15),(377,box341),(522,box342),(812,box18),(232,box343),(667,box344),(1392,box345)] [] 5684
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box346 : List (Fin 29) := [4,6,9,12,15,18,22]
private noncomputable def pos58 := box346 :: pos56
private noncomputable def neg58 := box346 :: neg47
private noncomputable def mask58 := fullMask 1 box346 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box346 ||| a) eq56
private noncomputable def box347 : List (Fin 29) := [1,5,15,16,21,24,27]
private noncomputable def box348 : List (Fin 29) := [3,6,12,14,17,24,26]
private noncomputable def box349 : List (Fin 29) := [3,7,8,13,19,24,27]
private noncomputable def box350 : List (Fin 29) := [3,8,13,14,18,20,26]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(232,box346),(203,box294),(145,box17),(29,box15),(29,box347),(29,box348),(145,box349),(29,box350)] [] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box351 : List (Fin 29) := [1,3,6,13,19,23,27]
private noncomputable def pos60 := box351 :: pos58
private noncomputable def neg60 := box351 :: neg47
private noncomputable def mask60 := fullMask 1 box351 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box351 ||| a) eq58
private noncomputable def box352 : List (Fin 29) := [4,9,12,14,17,22,24]
private noncomputable def box353 : List (Fin 29) := [4,8,12,14,16,20,26]
private noncomputable def box354 : List (Fin 29) := [4,8,9,13,18,22,26]
private noncomputable def box355 : List (Fin 29) := [4,7,13,15,17,21,25]
private noncomputable def box356 : List (Fin 29) := [5,8,10,15,17,21,25]
private noncomputable def box357 : List (Fin 29) := [5,7,10,15,18,21,25]
private noncomputable def box358 : List (Fin 29) := [2,9,12,15,17,22,26]
private noncomputable def box359 : List (Fin 29) := [2,8,14,15,17,22,26]
private noncomputable def box360 : List (Fin 29) := [2,6,11,17,20,22,26]
private noncomputable def box361 : List (Fin 29) := [2,7,12,16,18,22,26]
private noncomputable def box362 : List (Fin 29) := [2,8,11,16,21,22,25]
private noncomputable def box363 : List (Fin 29) := [4,8,12,15,17,22,24]
private noncomputable def box364 : List (Fin 29) := [2,7,9,16,21,23,26]
private noncomputable def box365 : List (Fin 29) := [6,8,10,15,18,21,24]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(116,box294),(87,box352),(406,box351),(87,box353),(58,box354),(174,box18),(116,box16),(29,box355),(116,box356),(116,box357),(29,box358),(29,box359),(87,box360),(58,box361),(29,box362),(29,box363),(58,box364),(58,box365)] [] 406
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box366 : List (Fin 29) := [4,5,6,14,16,22,24]
private noncomputable def pos62 := box366 :: pos60
private noncomputable def neg62 := box366 :: neg47
private noncomputable def mask62 := fullMask 1 box366 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box366 ||| a) eq60
private noncomputable def box367 : List (Fin 29) := [1,7,13,16,19,23,27]
private noncomputable def box368 : List (Fin 29) := [3,7,12,13,19,21,26]
private noncomputable def box369 : List (Fin 29) := [3,8,11,13,18,21,26]
private noncomputable def box370 : List (Fin 29) := [3,10,14,17,18,19,25]
private noncomputable def box371 : List (Fin 29) := [2,9,13,15,17,21,26]
private noncomputable def box372 : List (Fin 29) := [2,11,12,14,18,21,26]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(348,box294),(406,box366),(29,box367),(377,box15),(319,box368),(29,box369),(58,box370),(58,box16),(29,box371),(29,box372)] [] 406
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box373 : List (Fin 29) := [1,3,6,12,16,19,28]
private noncomputable def pos64 := box373 :: pos62
private noncomputable def neg64 := box373 :: neg47
private noncomputable def mask64 := fullMask 1 box373 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box373 ||| a) eq62
private noncomputable def box374 : List (Fin 29) := [4,8,11,14,18,22,24]
private noncomputable def box375 : List (Fin 29) := [4,7,9,13,18,21,27]
private noncomputable def box376 : List (Fin 29) := [4,5,11,15,20,24,25]
private noncomputable def box377 : List (Fin 29) := [2,9,13,15,18,22,25]
private noncomputable def box378 : List (Fin 29) := [2,7,10,11,21,25,27]
private noncomputable def box379 : List (Fin 29) := [2,5,11,17,19,24,26]
private noncomputable def box380 : List (Fin 29) := [2,7,10,14,20,23,26]
private noncomputable def box381 : List (Fin 29) := [5,7,11,14,19,20,25]
private noncomputable def box382 : List (Fin 29) := [4,6,11,14,20,22,25]
private noncomputable def box383 : List (Fin 29) := [4,8,10,13,18,22,25]
private noncomputable def box384 : List (Fin 29) := [3,7,10,15,20,22,25]
private noncomputable def box385 : List (Fin 29) := [5,7,10,14,17,22,25]
private noncomputable def box386 : List (Fin 29) := [2,9,11,14,18,22,26]
private noncomputable def box387 : List (Fin 29) := [2,4,11,15,21,24,27]
private noncomputable def box388 : List (Fin 29) := [2,8,11,13,21,22,26]
private noncomputable def box389 : List (Fin 29) := [2,5,9,15,21,24,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(290,box374),(87,box375),(1015,box373),(522,box15),(493,box17),(29,box376),(87,box377),(145,box378),(87,box379),(348,box380),(203,box381),(29,box382),(319,box383),(116,box384),(87,box385),(58,box386),(145,box387),(29,box388),(116,box389)] [] 1015
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box390 : List (Fin 29) := [1,5,7,9,17,24,27]
private noncomputable def pos66 := box390 :: pos64
private noncomputable def neg66 := box390 :: neg47
private noncomputable def mask66 := fullMask 1 box390 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box390 ||| a) eq64
private noncomputable def box391 : List (Fin 29) := [7,8,12,13,19,22,23]
private noncomputable def box392 : List (Fin 29) := [5,8,12,14,19,21,23]
private noncomputable def box393 : List (Fin 29) := [3,6,10,14,20,22,26]
private noncomputable def box394 : List (Fin 29) := [3,8,15,16,19,22,23]
private noncomputable def box395 : List (Fin 29) := [3,8,11,15,16,21,26]
private noncomputable def box396 : List (Fin 29) := [4,7,10,14,16,22,26]
private noncomputable def box397 : List (Fin 29) := [4,8,11,13,16,21,26]
private noncomputable def box398 : List (Fin 29) := [4,8,12,13,16,20,26]
private noncomputable def box399 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def box400 : List (Fin 29) := [2,6,12,15,18,23,26]
private noncomputable def box401 : List (Fin 29) := [3,6,13,16,18,22,25]
private noncomputable def box402 : List (Fin 29) := [5,10,12,16,19,21,22]
private noncomputable def box403 : List (Fin 29) := [2,8,12,17,19,21,25]
private noncomputable def box404 : List (Fin 29) := [3,8,10,15,20,21,25]
private noncomputable def box405 : List (Fin 29) := [2,9,13,15,19,21,25]
private noncomputable def box406 : List (Fin 29) := [3,10,13,15,19,22,23]
private noncomputable def box407 : List (Fin 29) := [2,8,13,14,21,22,25]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(1276,box294),(3248,box390),(29,box391),(406,box392),(232,box393),(406,box394),(203,box395),(319,box396),(377,box397),(580,box398),(1972,box16),(1392,box399),(145,box400),(1044,box401),(29,box402),(87,box403),(493,box404),(29,box405),(870,box406),(319,box407)] [] 3248
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box408 : List (Fin 29) := [4,7,9,13,15,18,22]
private noncomputable def pos68 := box408 :: pos66
private noncomputable def neg68 := box408 :: neg47
private noncomputable def mask68 : Nat := unionDigits% 29 1 1 mask52 [3,6,8,14,16,18,23] [1,5,8,15,19,21,24] [4,6,9,12,15,18,22] [1,3,6,13,19,23,27] [4,5,6,14,16,22,24] [1,3,6,12,16,19,28] [1,5,7,9,17,24,27] [4,7,9,13,15,18,22]
private theorem cached68 : fullMask 1 box408 ||| mask66 = mask68 := by decide +kernel
private theorem eq68 : fullUnion 1 pos68 = mask68 := (congrArg (fun a => fullMask 1 box408 ||| a) eq66).trans cached68
private noncomputable def box409 : List (Fin 29) := [1,5,12,17,20,24,27]
private noncomputable def box410 : List (Fin 29) := [1,6,12,16,20,23,27]
private noncomputable def box411 : List (Fin 29) := [3,6,8,16,19,24,26]
private noncomputable def box412 : List (Fin 29) := [3,6,8,13,19,24,27]
private noncomputable def box413 : List (Fin 29) := [3,6,11,13,18,21,27]
private noncomputable def box414 : List (Fin 29) := [3,5,11,14,17,23,27]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(203,box294),(232,box408),(58,box409),(29,box410),(87,box17),(116,box411),(29,box412),(29,box413),(29,box414),(29,box15)] [] 203
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box415 : List (Fin 29) := [1,4,12,15,18,20,25]
private noncomputable def pos70 := box415 :: pos68
private noncomputable def neg70 := box415 :: neg47
private noncomputable def mask70 := fullMask 1 box415 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box415 ||| a) eq68
private noncomputable def box416 : List (Fin 29) := [7,9,12,14,20,21,22]
private noncomputable def box417 : List (Fin 29) := [3,7,8,13,19,23,27]
private noncomputable def box418 : List (Fin 29) := [3,7,8,16,21,22,26]
private noncomputable def box419 : List (Fin 29) := [2,7,8,13,20,22,28]
private noncomputable def box420 : List (Fin 29) := [3,6,10,13,17,22,27]
private noncomputable def box421 : List (Fin 29) := [3,7,10,14,17,22,26]
private noncomputable def box422 : List (Fin 29) := [6,8,10,13,19,21,24]
private noncomputable def box423 : List (Fin 29) := [2,8,11,14,19,21,26]
private noncomputable def box424 : List (Fin 29) := [6,8,11,14,18,21,23]
private noncomputable def box425 : List (Fin 29) := [2,6,11,13,21,23,26]
private noncomputable def box426 : List (Fin 29) := [2,6,12,14,20,22,26]
private noncomputable def box427 : List (Fin 29) := [2,6,10,14,18,23,27]
private noncomputable def box428 : List (Fin 29) := [2,5,8,17,20,24,27]
private noncomputable def box429 : List (Fin 29) := [3,6,8,14,20,24,26]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(29,box416),(3451,box415),(783,box417),(841,box418),(435,box419),(2610,box18),(406,box15),(377,box420),(957,box421),(290,box422),(29,box423),(116,box424),(290,box425),(406,box426),(29,box17),(1421,box427),(58,box428),(87,box429)] [] 3045
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box430 : List (Fin 29) := [1,2,5,10,18,25,28]
private noncomputable def pos72 := box430 :: pos70
private noncomputable def neg72 := box430 :: neg47
private noncomputable def mask72 := fullMask 1 box430 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box430 ||| a) eq70
private noncomputable def box431 : List (Fin 29) := [7,10,11,13,17,21,23]
private noncomputable def box432 : List (Fin 29) := [4,7,11,14,19,22,24]
private noncomputable def box433 : List (Fin 29) := [3,8,12,14,20,21,24]
private noncomputable def box434 : List (Fin 29) := [3,7,13,14,20,22,24]
private noncomputable def box435 : List (Fin 29) := [4,7,12,14,16,20,26]
private noncomputable def box436 : List (Fin 29) := [4,7,12,16,19,20,24]
private noncomputable def box437 : List (Fin 29) := [4,7,10,13,17,21,26]
private noncomputable def box438 : List (Fin 29) := [4,6,13,14,16,21,26]
private noncomputable def box439 : List (Fin 29) := [3,6,10,13,19,22,26]
private noncomputable def box440 : List (Fin 29) := [2,7,11,13,19,21,27]
private noncomputable def box441 : List (Fin 29) := [3,6,11,13,17,21,27]
private noncomputable def box442 : List (Fin 29) := [1,8,12,16,21,22,26]
private noncomputable def box443 : List (Fin 29) := [3,6,12,15,20,21,25]
private noncomputable def box444 : List (Fin 29) := [3,6,11,14,18,21,26]
private noncomputable def box445 : List (Fin 29) := [3,7,12,16,18,22,24]
private noncomputable def box446 : List (Fin 29) := [4,10,12,14,16,21,24]
private noncomputable def box447 : List (Fin 29) := [6,8,11,13,20,21,23]
private noncomputable def box448 : List (Fin 29) := [6,7,12,15,18,21,23]
private noncomputable def box449 : List (Fin 29) := [5,9,12,13,16,21,24]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(116,box431),(5771,box15),(6003,box430),(1653,box432),(377,box433),(464,box434),(406,box435),(1682,box436),(145,box437),(1595,box438),(493,box16),(232,box17),(2639,box439),(493,box440),(232,box441),(493,box442),(493,box443),(986,box444),(1305,box445),(522,box446),(87,box447),(232,box448),(493,box449)] [] 6496
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box450 : List (Fin 29) := [1,4,12,13,15,23,26]
private noncomputable def pos74 := box450 :: pos72
private noncomputable def neg74 := box450 :: neg47
private noncomputable def mask74 := fullMask 1 box450 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box450 ||| a) eq72
private noncomputable def box451 : List (Fin 29) := [3,7,11,15,19,22,24]
private noncomputable def box452 : List (Fin 29) := [6,7,8,17,20,21,25]
private noncomputable def box453 : List (Fin 29) := [3,6,9,14,18,21,27]
private noncomputable def box454 : List (Fin 29) := [2,6,10,13,19,22,27]
private noncomputable def box455 : List (Fin 29) := [3,7,10,16,18,21,25]
private noncomputable def box456 : List (Fin 29) := [2,6,8,14,19,24,27]
private noncomputable def box457 : List (Fin 29) := [1,8,9,19,21,22,27]
private noncomputable def box458 : List (Fin 29) := [5,8,13,17,18,20,22]
private noncomputable def box459 : List (Fin 29) := [2,6,8,17,20,22,27]
private noncomputable def box460 : List (Fin 29) := [3,7,9,14,19,23,25]
private noncomputable def box461 : List (Fin 29) := [2,7,10,14,19,22,26]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(58,box294),(29,box451),(58,box16),(290,box18),(377,box450),(29,box452),(58,box453),(58,box454),(290,box455),(87,box456),(29,box457),(87,box458),(174,box459),(29,box460),(29,box461)] [] 406
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box462 : List (Fin 29) := [1,8,10,13,15,21,25]
private noncomputable def pos76 := box462 :: pos74
private noncomputable def neg76 := box462 :: neg47
private noncomputable def mask76 := fullMask 1 box462 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box462 ||| a) eq74
private noncomputable def box463 : List (Fin 29) := [1,5,12,17,20,23,27]
private noncomputable def box464 : List (Fin 29) := [3,6,7,13,20,24,27]
private noncomputable def box465 : List (Fin 29) := [5,6,7,14,18,23,27]
private noncomputable def box466 : List (Fin 29) := [3,5,7,15,21,23,27]
private noncomputable def box467 : List (Fin 29) := [3,6,9,12,18,22,27]
private noncomputable def box468 : List (Fin 29) := [3,6,10,14,17,20,27]
private noncomputable def box469 : List (Fin 29) := [2,5,10,17,19,23,26]
private noncomputable def box470 : List (Fin 29) := [3,6,7,17,19,25,26]
private noncomputable def box471 : List (Fin 29) := [2,6,8,15,19,23,27]
private noncomputable def box472 : List (Fin 29) := [2,4,9,16,20,24,27]
private noncomputable def box473 : List (Fin 29) := [3,4,7,17,21,24,27]
private noncomputable def box474 : List (Fin 29) := [2,7,9,15,17,22,27]
private noncomputable def box475 : List (Fin 29) := [3,7,9,17,20,23,24]
private noncomputable def box476 : List (Fin 29) := [1,6,11,16,19,23,27]
private noncomputable def box477 : List (Fin 29) := [2,6,7,18,23,24,26]
private noncomputable def box478 : List (Fin 29) := [3,6,11,17,19,22,24]
private noncomputable def box479 : List (Fin 29) := [4,6,9,13,17,23,26]
private noncomputable def box480 : List (Fin 29) := [2,6,11,14,19,22,26]
private noncomputable def box481 : List (Fin 29) := [3,7,9,12,16,23,27]
private noncomputable def box482 : List (Fin 29) := [4,7,9,15,17,20,26]
private noncomputable def box483 : List (Fin 29) := [3,5,7,16,23,24,26]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(116,box463),(12122,box18),(40049,box462),(1682,box464),(2175,box465),(5365,box466),(11745,box467),(551,box468),(30102,box16),(14848,box469),(2175,box470),(2175,box471),(3625,box472),(4640,box473),(7830,box474),(2784,box475),(2059,box476),(4350,box477),(5423,box478),(493,box479),(9396,box480),(261,box481),(3364,box482),(7598,box483)] [] 42224
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box484 : List (Fin 29) := [3,7,12,13,17,19,22]
private noncomputable def pos78 := box484 :: pos76
private noncomputable def neg78 := box484 :: neg47
private noncomputable def mask78 := fullMask 1 box484 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box484 ||| a) eq76
private noncomputable def box485 : List (Fin 29) := [4,6,8,13,16,23,27]
private noncomputable def box486 : List (Fin 29) := [3,6,9,15,18,21,26]
private noncomputable def box487 : List (Fin 29) := [1,5,14,16,22,23,26]
private noncomputable def box488 : List (Fin 29) := [1,5,14,15,22,24,26]
private noncomputable def box489 : List (Fin 29) := [4,7,8,14,18,21,26]
private noncomputable def box490 : List (Fin 29) := [4,6,8,16,18,21,26]
private noncomputable def box491 : List (Fin 29) := [2,5,10,14,18,23,27]
private noncomputable def box492 : List (Fin 29) := [4,6,9,15,20,21,25]
private noncomputable def box493 : List (Fin 29) := [1,6,8,15,21,25,27]
private noncomputable def box494 : List (Fin 29) := [1,6,10,15,20,24,27]
private noncomputable def box495 : List (Fin 29) := [4,6,9,14,17,21,26]
private noncomputable def box496 : List (Fin 29) := [2,5,9,14,21,24,26]
private noncomputable def box497 : List (Fin 29) := [4,6,10,14,19,23,24]
private noncomputable def box498 : List (Fin 29) := [2,4,9,14,21,24,27]
private noncomputable def box499 : List (Fin 29) := [1,4,11,16,20,25,27]
private noncomputable def box500 : List (Fin 29) := [4,5,10,15,18,23,25]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(870,box294),(174,box485),(58,box486),(1363,box484),(145,box487),(290,box488),(58,box489),(551,box490),(116,box16),(435,box18),(406,box15),(145,box491),(87,box492),(232,box493),(232,box494),(29,box495),(290,box496),(58,box497),(116,box498),(116,box499),(116,box500)] [] 1421
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box501 : List (Fin 29) := [3,5,9,13,14,21,27]
private noncomputable def pos80 := box501 :: pos78
private noncomputable def neg80 := box501 :: neg47
private noncomputable def mask80 := fullMask 1 box501 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box501 ||| a) eq78
private noncomputable def box502 : List (Fin 29) := [1,7,15,16,20,22,25]
private noncomputable def box503 : List (Fin 29) := [2,6,8,15,19,23,26]
private noncomputable def box504 : List (Fin 29) := [1,6,10,17,19,24,26]
private noncomputable def box505 : List (Fin 29) := [2,7,11,16,19,22,24]
private noncomputable def box506 : List (Fin 29) := [4,7,8,12,16,23,26]
private noncomputable def box507 : List (Fin 29) := [1,6,11,18,21,23,25]
private noncomputable def box508 : List (Fin 29) := [3,7,8,15,18,23,25]
private noncomputable def box509 : List (Fin 29) := [3,5,10,15,17,22,26]
private noncomputable def box510 : List (Fin 29) := [3,6,8,17,18,23,25]
private noncomputable def box511 : List (Fin 29) := [4,7,10,12,17,22,25]
private noncomputable def box512 : List (Fin 29) := [1,6,13,18,21,22,25]
private noncomputable def box513 : List (Fin 29) := [2,6,8,13,17,24,27]
private noncomputable def box514 : List (Fin 29) := [1,8,13,16,20,22,25]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(29,box502),(58,box18),(116,box294),(87,box15),(290,box501),(232,box16),(87,box503),(145,box504),(174,box505),(116,box506),(58,box507),(29,box508),(58,box509),(29,box510),(58,box511),(58,box512),(29,box513),(29,box514)] [] 406
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box515 : List (Fin 29) := [1,7,13,15,19,22,25]
private noncomputable def box516 : List (Fin 29) := [1,7,12,16,18,19,27]
private noncomputable def box517 : List (Fin 29) := [1,7,11,17,18,23,25]
private noncomputable def box518 : List (Fin 29) := [1,6,14,16,20,21,25]
private noncomputable def box519 : List (Fin 29) := [2,7,9,18,19,21,24]
private noncomputable def box520 : List (Fin 29) := [3,5,6,9,18,25,28]
private noncomputable def box521 : List (Fin 29) := [2,5,6,10,17,26,28]
private noncomputable def box522 : List (Fin 29) := [0,6,9,15,20,25,27]
private noncomputable def box523 : List (Fin 29) := [2,12,13,15,17,19,23]
private noncomputable def box524 : List (Fin 29) := [0,2,15,17,22,23,28]
private noncomputable def box525 : List (Fin 29) := [4,5,10,14,16,23,25]
private noncomputable def box526 : List (Fin 29) := [3,9,10,11,16,23,25]
private noncomputable def box527 : List (Fin 29) := [4,7,10,11,15,23,25]
private noncomputable def box528 : List (Fin 29) := [5,8,9,11,14,23,25]
private noncomputable def box529 : List (Fin 29) := [2,6,8,12,21,22,26]
private noncomputable def box530 : List (Fin 29) := [3,6,8,13,17,22,26]
private noncomputable def box531 : List (Fin 29) := [1,4,10,15,19,24,27]
private noncomputable def box532 : List (Fin 29) := [2,5,10,11,20,22,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(1624,box515),(2320,box516),(2233,box517),(11977,box518),(4843,box519),(4176,box520),(493,box521),(4669,box522),(9222,box523),(14645,box16),(464,box524),(2262,box525),(3219,box526),(1247,box527),(1682,box528),(6902,box529),(25694,box530),(14935,box531),(13311,box18),(11165,box532)] [] 33089
private theorem checked82 : leaf82.checkCount tally 6 376740 mask80 pos80 neg47 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq80 checked82
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg47 := SignCertificate.splitExcludes box501 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg47 := SignCertificate.splitExcludes box484 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg47 := SignCertificate.splitExcludes box462 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg47 := SignCertificate.splitExcludes box450 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg47 := SignCertificate.splitExcludes box430 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg47 := SignCertificate.splitExcludes box415 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg47 := SignCertificate.splitExcludes box408 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg47 := SignCertificate.splitExcludes box390 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg47 := SignCertificate.splitExcludes box373 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg47 := SignCertificate.splitExcludes box366 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg47 := SignCertificate.splitExcludes box351 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg47 := SignCertificate.splitExcludes box346 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg47 := SignCertificate.splitExcludes box332 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg47 := SignCertificate.splitExcludes box325 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg47 := SignCertificate.splitExcludes box312 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg47 := SignCertificate.splitExcludes box306 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.splitExcludes box295 (by decide) ok50 ok49
private noncomputable def box533 : List (Fin 29) := [1,7,9,11,16,19,25]
private noncomputable def pos83 := box533 :: pos47
private noncomputable def neg83 := box533 :: neg0
private noncomputable def mask83 := fullMask 1 box533 ||| mask47
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box533 ||| a) eq47
private noncomputable def box534 : List (Fin 29) := [5,6,13,14,21,23,24]
private noncomputable def box535 : List (Fin 29) := [4,6,14,15,21,22,24]
private noncomputable def box536 : List (Fin 29) := [3,5,10,14,22,24,26]
private noncomputable def box537 : List (Fin 29) := [2,6,8,18,20,24,27]
private noncomputable def box538 : List (Fin 29) := [3,6,8,15,23,24,26]
private noncomputable def box539 : List (Fin 29) := [3,5,8,17,21,23,27]
private noncomputable def box540 : List (Fin 29) := [2,6,10,15,18,24,27]
private noncomputable def box541 : List (Fin 29) := [2,6,12,14,20,22,27]
private noncomputable def box542 : List (Fin 29) := [3,6,10,15,19,22,26]
private noncomputable def box543 : List (Fin 29) := [3,6,9,14,19,22,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(551,box16),(957,box533),(29,box534),(58,box535),(145,box536),(145,box537),(87,box538),(174,box17),(203,box539),(58,box18),(87,box540),(29,box541),(29,box542),(145,box543)] [(174,box10)] 609
private theorem checked84 : leaf84.checkCount tally 6 376740 mask47 pos47 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos47 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq47 checked84
private noncomputable def pos85 := box351 :: pos83
private noncomputable def neg85 := box351 :: neg0
private noncomputable def mask85 : Nat := unionDigits% 29 1 1 seedMask [1,4,9,15,17,20,23] [0,7,13,14,18,22,25] [2,4,8,10,14,19,27] [1,3,12,14,18,21,23] [1,7,10,12,16,19,22] [0,2,10,11,20,25,28] [1,7,9,11,16,19,25] [1,3,6,13,19,23,27]
private theorem cached85 : fullMask 1 box351 ||| mask83 = mask85 := by decide +kernel
private theorem eq85 : fullUnion 1 pos85 = mask85 := (congrArg (fun a => fullMask 1 box351 ||| a) eq83).trans cached85
private noncomputable def box544 : List (Fin 29) := [2,8,11,19,21,22,25]
private noncomputable def box545 : List (Fin 29) := [5,8,11,13,17,21,25]
private noncomputable def box546 : List (Fin 29) := [7,8,10,15,16,21,25]
private noncomputable def box547 : List (Fin 29) := [5,8,10,16,18,21,24]
private noncomputable def box548 : List (Fin 29) := [2,8,14,17,18,21,26]
private noncomputable def box549 : List (Fin 29) := [2,8,10,15,18,25,26]
private noncomputable def box550 : List (Fin 29) := [4,8,10,14,17,22,25]
private noncomputable def box551 : List (Fin 29) := [2,8,10,16,21,22,26]
private noncomputable def box552 : List (Fin 29) := [6,7,11,15,18,21,24]
private noncomputable def box553 : List (Fin 29) := [4,7,10,14,17,21,26]
private noncomputable def box554 : List (Fin 29) := [4,7,10,15,18,22,25]
private noncomputable def box555 : List (Fin 29) := [2,7,12,15,20,22,26]
private noncomputable def box556 : List (Fin 29) := [2,9,12,17,18,21,26]
private noncomputable def box557 : List (Fin 29) := [2,7,11,17,20,24,25]
private noncomputable def box558 : List (Fin 29) := [4,9,11,14,18,20,25]
private noncomputable def box559 : List (Fin 29) := [4,9,11,15,17,20,25]
private noncomputable def box560 : List (Fin 29) := [2,8,10,17,21,24,25]
private noncomputable def box561 : List (Fin 29) := [2,8,9,15,21,24,26]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(29,box89),(2291,box16),(29,box15),(7279,box351),(29,box544),(5017,box18),(1131,box545),(957,box546),(1160,box547),(841,box548),(174,box549),(1856,box550),(174,box551),(58,box552),(870,box553),(1334,box554),(3915,box555),(1102,box556),(116,box557),(348,box558),(609,box559),(754,box560),(203,box561)] [] 7308
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box562 : List (Fin 29) := [0,3,13,18,20,23,26]
private noncomputable def pos87 := box562 :: pos85
private noncomputable def neg87 := box562 :: neg0
private noncomputable def mask87 := fullMask 1 box562 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box562 ||| a) eq85
private noncomputable def box563 : List (Fin 29) := [4,6,10,12,15,19,22]
private noncomputable def pos88 := box563 :: pos85
private noncomputable def neg88 := box563 :: neg87
private noncomputable def mask88 := fullMask 1 box563 ||| mask85
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box563 ||| a) eq85
private noncomputable def box564 : List (Fin 29) := [2,7,10,14,17,25,27]
private noncomputable def box565 : List (Fin 29) := [6,8,9,16,17,21,25]
private noncomputable def box566 : List (Fin 29) := [2,7,8,15,20,25,27]
private noncomputable def box567 : List (Fin 29) := [2,7,8,14,21,25,27]
private noncomputable def box568 : List (Fin 29) := [2,8,13,15,17,21,27]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(29,box564),(203,box562),(29,box565),(203,box563),(203,box18),(58,box566),(87,box567),(29,box568)] [] 203
private theorem checked89 : leaf89.checkCount tally 6 376740 mask85 pos85 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos85 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq85 checked89
private noncomputable def box569 : List (Fin 29) := [3,6,8,9,17,21,23]
private noncomputable def pos90 := box569 :: pos88
private noncomputable def neg90 := box569 :: neg87
private noncomputable def mask90 := fullMask 1 box569 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box569 ||| a) eq88
private noncomputable def box570 : List (Fin 29) := [2,5,11,13,19,25,27]
private noncomputable def box571 : List (Fin 29) := [2,5,12,15,20,22,27]
private noncomputable def box572 : List (Fin 29) := [1,7,13,15,18,24,27]
private noncomputable def box573 : List (Fin 29) := [2,7,13,16,19,22,25]
private noncomputable def box574 : List (Fin 29) := [2,7,10,14,18,25,26]
private noncomputable def box575 : List (Fin 29) := [1,7,11,14,19,26,27]
private noncomputable def box576 : List (Fin 29) := [1,7,12,15,21,25,26]
private noncomputable def box577 : List (Fin 29) := [2,9,12,14,16,24,26]
private noncomputable def box578 : List (Fin 29) := [1,5,11,15,22,25,27]
private noncomputable def box579 : List (Fin 29) := [2,8,12,15,19,22,25]
private noncomputable def box580 : List (Fin 29) := [1,5,12,16,19,26,27]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(87,box562),(435,box569),(145,box18),(58,box570),(58,box571),(29,box396),(261,box16),(58,box572),(116,box573),(58,box574),(87,box575),(29,box576),(87,box577),(116,box578),(29,box579),(29,box580)] [] 406
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box581 : List (Fin 29) := [1,4,5,9,15,24,28]
private noncomputable def pos92 := box581 :: pos90
private noncomputable def neg92 := box581 :: neg87
private noncomputable def mask92 := fullMask 1 box581 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box581 ||| a) eq90
private noncomputable def box582 : List (Fin 29) := [2,7,11,14,19,21,27]
private noncomputable def box583 : List (Fin 29) := [6,8,11,13,17,20,25]
private noncomputable def box584 : List (Fin 29) := [6,7,11,12,17,21,26]
private noncomputable def box585 : List (Fin 29) := [3,7,11,12,17,22,27]
private noncomputable def box586 : List (Fin 29) := [6,8,11,12,18,21,25]
private noncomputable def box587 : List (Fin 29) := [2,7,12,17,19,22,25]
private noncomputable def box588 : List (Fin 29) := [2,8,12,16,18,22,25]
private noncomputable def box589 : List (Fin 29) := [6,10,12,16,18,21,22]
private noncomputable def box590 : List (Fin 29) := [2,8,10,14,17,22,27]
private noncomputable def box591 : List (Fin 29) := [6,8,10,13,16,22,25]
private noncomputable def box592 : List (Fin 29) := [3,6,11,14,20,21,26]
private noncomputable def box593 : List (Fin 29) := [3,6,10,14,19,22,26]
private noncomputable def box594 : List (Fin 29) := [6,9,12,14,16,19,25]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(261,box562),(406,box581),(203,box582),(58,box583),(145,box15),(29,box584),(29,box585),(29,box586),(116,box587),(58,box588),(58,box589),(29,box590),(87,box591),(87,box592),(29,box593),(58,box594)] [] 406
private theorem checked93 : leaf93.checkCount tally 6 376740 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box595 : List (Fin 29) := [1,3,13,15,17,22,25]
private noncomputable def pos94 := box595 :: pos92
private noncomputable def neg94 := box595 :: neg87
private noncomputable def mask94 := fullMask 1 box595 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box595 ||| a) eq92
private noncomputable def box596 : List (Fin 29) := [5,8,10,12,18,20,26]
private noncomputable def box597 : List (Fin 29) := [5,6,10,14,19,20,26]
private noncomputable def box598 : List (Fin 29) := [5,6,9,12,20,21,27]
private noncomputable def box599 : List (Fin 29) := [4,6,10,12,20,21,27]
private noncomputable def box600 : List (Fin 29) := [2,6,10,14,19,22,27]
private noncomputable def box601 : List (Fin 29) := [2,7,9,16,19,23,26]
private noncomputable def box602 : List (Fin 29) := [2,6,8,16,20,23,27]
private noncomputable def box603 : List (Fin 29) := [2,7,10,18,20,21,26]
private noncomputable def box604 : List (Fin 29) := [6,7,10,14,19,21,24]
private noncomputable def box605 : List (Fin 29) := [4,7,8,12,18,23,27]
private noncomputable def box606 : List (Fin 29) := [2,6,8,17,21,24,26]
private noncomputable def box607 : List (Fin 29) := [4,6,8,14,19,23,26]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(319,box18),(406,box595),(87,box16),(29,box596),(29,box597),(29,box598),(87,box599),(87,box600),(58,box601),(29,box602),(116,box603),(58,box604),(174,box605),(87,box423),(29,box606),(58,box607)] [] 406
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box608 : List (Fin 29) := [3,4,8,14,18,21,23]
private noncomputable def pos96 := box608 :: pos94
private noncomputable def neg96 := box608 :: neg87
private noncomputable def mask96 := fullMask 1 box608 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box608 ||| a) eq94
private noncomputable def box609 : List (Fin 29) := [2,7,10,13,19,22,27]
private noncomputable def box610 : List (Fin 29) := [2,7,12,13,17,25,26]
private noncomputable def box611 : List (Fin 29) := [2,7,10,15,17,22,27]
private noncomputable def box612 : List (Fin 29) := [1,11,13,15,19,22,26]
private noncomputable def box613 : List (Fin 29) := [1,6,12,16,20,25,26]
private noncomputable def box614 : List (Fin 29) := [6,7,12,13,17,20,25]
private noncomputable def box615 : List (Fin 29) := [1,7,13,15,20,24,26]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(203,box608),(29,box15),(29,box16),(174,box18),(87,box609),(29,box610),(29,box611),(29,box612),(116,box613),(29,box614),(58,box600),(29,box615)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box616 : List (Fin 29) := [1,5,7,11,22,24,25]
private noncomputable def pos98 := box616 :: pos96
private noncomputable def neg98 := box616 :: neg87
private noncomputable def mask98 := fullMask 1 box616 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box616 ||| a) eq96
private noncomputable def box617 : List (Fin 29) := [7,9,12,14,16,20,23]
private noncomputable def box618 : List (Fin 29) := [2,8,12,15,19,21,25]
private noncomputable def box619 : List (Fin 29) := [3,6,9,14,17,22,27]
private noncomputable def box620 : List (Fin 29) := [3,6,9,16,17,23,26]
private noncomputable def box621 : List (Fin 29) := [3,9,10,14,17,20,26]
private noncomputable def box622 : List (Fin 29) := [3,7,9,13,16,23,27]
private noncomputable def box623 : List (Fin 29) := [2,6,10,13,18,23,27]
private noncomputable def box624 : List (Fin 29) := [3,6,10,13,18,21,27]
private noncomputable def box625 : List (Fin 29) := [3,8,10,15,16,21,26]
private noncomputable def box626 : List (Fin 29) := [2,7,11,15,19,21,26]
private noncomputable def box627 : List (Fin 29) := [2,8,11,13,17,21,27]
private noncomputable def box628 : List (Fin 29) := [2,7,9,14,17,21,28]
private noncomputable def box629 : List (Fin 29) := [3,9,13,16,17,19,25]
private noncomputable def box630 : List (Fin 29) := [2,8,10,14,17,21,27]
private noncomputable def box631 : List (Fin 29) := [2,6,9,17,19,23,26]
private noncomputable def box632 : List (Fin 29) := [2,9,10,16,17,20,27]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(58,box617),(348,box618),(261,box15),(232,box18),(2233,box16),(2001,box616),(232,box619),(290,box620),(29,box621),(116,box622),(841,box623),(203,box624),(1218,box625),(29,box626),(377,box627),(29,box628),(145,box629),(29,box630),(667,box631),(174,box632)] [(261,box294)] 2233
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box633 : List (Fin 29) := [4,6,7,10,14,22,27]
private noncomputable def pos100 := box633 :: pos98
private noncomputable def neg100 := box633 :: neg87
private noncomputable def mask100 := fullMask 1 box633 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box633 ||| a) eq98
private noncomputable def box634 : List (Fin 29) := [3,6,10,15,18,21,26]
private noncomputable def box635 : List (Fin 29) := [2,8,11,15,17,21,26]
private noncomputable def box636 : List (Fin 29) := [2,8,12,16,17,22,25]
private noncomputable def box637 : List (Fin 29) := [1,6,12,16,19,25,26]
private noncomputable def box638 : List (Fin 29) := [3,7,11,13,17,24,25]
private noncomputable def box639 : List (Fin 29) := [2,12,13,15,18,21,24]
private noncomputable def box640 : List (Fin 29) := [2,9,13,16,18,21,24]
private noncomputable def box641 : List (Fin 29) := [2,7,12,17,19,21,25]
private noncomputable def box642 : List (Fin 29) := [3,8,10,14,17,19,27]
private noncomputable def box643 : List (Fin 29) := [3,8,11,13,18,21,25]
private noncomputable def box644 : List (Fin 29) := [5,9,10,15,16,19,25]
private noncomputable def box645 : List (Fin 29) := [4,9,11,14,17,19,25]
private noncomputable def box646 : List (Fin 29) := [5,8,13,15,18,19,23]
private noncomputable def box647 : List (Fin 29) := [1,10,14,15,19,24,25]
private noncomputable def box648 : List (Fin 29) := [2,8,13,15,18,21,25]
private noncomputable def box649 : List (Fin 29) := [4,5,12,17,19,21,25]
private noncomputable def box650 : List (Fin 29) := [5,6,14,16,17,21,24]
private noncomputable def box651 : List (Fin 29) := [5,6,11,15,17,21,25]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(464,box634),(1102,box16),(928,box15),(6061,box633),(522,box635),(1450,box636),(116,box637),(29,box638),(6409,box18),(6409,box562),(87,box639),(203,box640),(1421,box641),(522,box642),(87,box643),(29,box644),(319,box645),(174,box646),(58,box647),(3306,box618),(522,box648),(29,box649),(725,box650),(145,box651)] [] 7511
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box652 : List (Fin 29) := [1,6,13,15,17,21,25]
private noncomputable def pos102 := box652 :: pos100
private noncomputable def neg102 := box652 :: neg87
private noncomputable def mask102 : Nat := unionDigits% 29 1 1 mask85 [4,6,10,12,15,19,22] [3,6,8,9,17,21,23] [1,4,5,9,15,24,28] [1,3,13,15,17,22,25] [3,4,8,14,18,21,23] [1,5,7,11,22,24,25] [4,6,7,10,14,22,27] [1,6,13,15,17,21,25]
private theorem cached102 : fullMask 1 box652 ||| mask100 = mask102 := by decide +kernel
private theorem eq102 : fullUnion 1 pos102 = mask102 := (congrArg (fun a => fullMask 1 box652 ||| a) eq100).trans cached102
private noncomputable def box653 : List (Fin 29) := [3,6,10,12,17,22,27]
private noncomputable def box654 : List (Fin 29) := [4,7,8,15,19,22,25]
private noncomputable def box655 : List (Fin 29) := [4,6,8,15,21,22,25]
private noncomputable def box656 : List (Fin 29) := [3,8,10,14,18,21,24]
private noncomputable def box657 : List (Fin 29) := [2,7,9,14,19,22,26]
private noncomputable def box658 : List (Fin 29) := [2,5,8,18,21,23,26]
private noncomputable def box659 : List (Fin 29) := [4,7,10,12,17,23,25]
private noncomputable def box660 : List (Fin 29) := [4,8,10,12,16,20,26]
private noncomputable def box661 : List (Fin 29) := [2,6,10,12,20,22,27]
private noncomputable def box662 : List (Fin 29) := [2,7,10,11,19,23,27]
private noncomputable def box663 : List (Fin 29) := [2,4,8,15,20,25,27]
private noncomputable def box664 : List (Fin 29) := [2,4,11,15,20,22,27]
private noncomputable def box665 : List (Fin 29) := [2,4,11,16,19,22,27]
private noncomputable def box666 : List (Fin 29) := [3,5,8,13,20,23,27]
private noncomputable def box667 : List (Fin 29) := [3,5,8,14,18,23,27]
private noncomputable def box668 : List (Fin 29) := [3,7,10,15,19,21,24]
private noncomputable def box669 : List (Fin 29) := [2,6,8,15,19,24,26]
private noncomputable def box670 : List (Fin 29) := [1,7,10,17,19,23,26]
private noncomputable def box671 : List (Fin 29) := [2,4,8,17,22,25,26]
private noncomputable def box672 : List (Fin 29) := [4,7,8,12,18,22,27]
private noncomputable def box673 : List (Fin 29) := [3,7,8,12,18,23,27]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(174,box562),(435,box18),(174,box16),(58,box653),(29,box654),(29,box655),(406,box652),(87,box656),(232,box657),(29,box658),(87,box659),(87,box660),(87,box661),(58,box662),(29,box663),(29,box664),(87,box665),(29,box666),(116,box667),(58,box668),(29,box669),(29,box670),(29,box671),(29,box672),(87,box673)] [] 609
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box674 : List (Fin 29) := [2,8,12,13,19,22,24]
private noncomputable def box675 : List (Fin 29) := [2,6,8,12,17,25,27]
private noncomputable def box676 : List (Fin 29) := [2,8,11,14,17,22,25]
private noncomputable def box677 : List (Fin 29) := [2,8,11,15,17,21,25]
private noncomputable def box678 : List (Fin 29) := [2,7,10,13,17,22,26]
private noncomputable def box679 : List (Fin 29) := [1,7,10,14,18,23,27]
private noncomputable def box680 : List (Fin 29) := [4,6,12,14,16,21,25]
private noncomputable def box681 : List (Fin 29) := [3,6,10,15,19,22,24]
private noncomputable def box682 : List (Fin 29) := [1,4,9,15,21,25,27]
private noncomputable def box683 : List (Fin 29) := [3,6,10,14,20,22,24]
private noncomputable def box684 : List (Fin 29) := [1,7,9,16,19,22,27]
private noncomputable def box685 : List (Fin 29) := [2,6,8,15,20,21,27]
private noncomputable def box686 : List (Fin 29) := [3,6,8,15,16,22,27]
private noncomputable def box687 : List (Fin 29) := [4,7,10,12,17,21,25]
private noncomputable def box688 : List (Fin 29) := [1,6,10,18,19,23,26]
private noncomputable def box689 : List (Fin 29) := [3,6,7,15,19,23,26]
private noncomputable def box690 : List (Fin 29) := [4,6,8,15,19,20,26]
private noncomputable def box691 : List (Fin 29) := [4,8,11,14,17,19,23]
private noncomputable def box692 : List (Fin 29) := [2,5,11,15,19,21,26]
private noncomputable def box693 : List (Fin 29) := [2,5,8,14,19,23,27]
private noncomputable def box694 : List (Fin 29) := [1,5,14,15,19,22,27]
private noncomputable def box695 : List (Fin 29) := [3,8,12,13,15,21,25]
private noncomputable def box696 : List (Fin 29) := [1,6,9,14,18,25,27]
private noncomputable def box697 : List (Fin 29) := [5,6,8,13,19,22,25]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(13978,box562),(19517,box18),(8903,box16),(2088,box674),(3132,box675),(1450,box676),(2639,box677),(8497,box678),(3306,box679),(2929,box680),(5742,box681),(3306,box682),(1073,box683),(3828,box684),(5307,box685),(2146,box686),(9338,box687),(464,box688),(3451,box689),(580,box690),(3364,box691),(1450,box692),(3857,box693),(1769,box694),(2030,box695),(1769,box696),(1827,box697)] [] 28420
private theorem checked104 : leaf104.checkCount tally 6 376740 mask102 pos102 neg87 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq102 checked104
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 neg87 := SignCertificate.splitExcludes box652 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 neg87 := SignCertificate.splitExcludes box633 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 neg87 := SignCertificate.splitExcludes box616 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg87 := SignCertificate.splitExcludes box608 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg87 := SignCertificate.splitExcludes box595 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg87 := SignCertificate.splitExcludes box581 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg87 := SignCertificate.splitExcludes box569 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.splitExcludes box563 (by decide) ok90 ok89
private noncomputable def box698 : List (Fin 29) := [2,5,6,10,15,24,26]
private noncomputable def pos105 := box698 :: pos87
private noncomputable def neg105 := box698 :: neg0
private noncomputable def mask105 := fullMask 1 box698 ||| mask87
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box698 ||| a) eq87
private noncomputable def box699 : List (Fin 29) := [7,9,11,16,19,21,22]
private noncomputable def box700 : List (Fin 29) := [3,7,11,13,19,23,25]
private noncomputable def box701 : List (Fin 29) := [3,8,11,13,19,22,25]
private noncomputable def box702 : List (Fin 29) := [1,8,13,16,20,22,27]
private noncomputable def box703 : List (Fin 29) := [1,7,11,18,20,23,27]
private noncomputable def box704 : List (Fin 29) := [1,14,15,19,21,22,25]
private noncomputable def box705 : List (Fin 29) := [3,7,9,17,20,22,25]
private noncomputable def box706 : List (Fin 29) := [3,7,12,15,17,22,25]
private noncomputable def box707 : List (Fin 29) := [3,7,13,16,19,20,25]
private noncomputable def box708 : List (Fin 29) := [3,7,11,13,17,21,27]
private noncomputable def box709 : List (Fin 29) := [1,10,13,17,20,21,27]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(145,box699),(1015,box16),(1015,box698),(290,box700),(319,box701),(203,box702),(174,box703),(551,box15),(29,box704),(261,box705),(58,box706),(58,box707),(29,box708),(58,box709)] [] 1015
private theorem checked106 : leaf106.checkCount tally 6 376740 mask87 pos87 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos87 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq87 checked106
private noncomputable def box710 : List (Fin 29) := [3,5,8,11,16,19,24]
private noncomputable def pos107 := box710 :: pos105
private noncomputable def neg107 := box710 :: neg0
private noncomputable def mask107 := fullMask 1 box710 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box710 ||| a) eq105
private noncomputable def box711 : List (Fin 29) := [1,6,10,16,21,25,27]
private noncomputable def box712 : List (Fin 29) := [2,7,10,15,19,23,26]
private noncomputable def box713 : List (Fin 29) := [2,7,9,13,22,23,27]
private noncomputable def box714 : List (Fin 29) := [1,7,13,15,22,25,26]
private noncomputable def box715 : List (Fin 29) := [2,6,9,15,21,25,26]
private noncomputable def box716 : List (Fin 29) := [2,7,10,16,20,22,26]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(58,box711),(203,box16),(232,box710),(58,box15),(29,box712),(87,box713),(58,box714),(29,box17),(58,box715),(29,box716)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box717 : List (Fin 29) := [2,4,5,9,14,18,28]
private noncomputable def pos109 := box717 :: pos107
private noncomputable def neg109 := box717 :: neg0
private noncomputable def mask109 := fullMask 1 box717 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box717 ||| a) eq107
private noncomputable def box718 : List (Fin 29) := [1,6,12,16,22,25,26]
private noncomputable def box719 : List (Fin 29) := [3,7,11,16,18,21,25]
private noncomputable def box720 : List (Fin 29) := [1,7,12,17,20,24,26]
private noncomputable def box721 : List (Fin 29) := [3,11,12,13,19,22,24]
private noncomputable def box722 : List (Fin 29) := [3,6,10,16,20,22,25]
private noncomputable def box723 : List (Fin 29) := [1,7,10,16,20,24,27]
private noncomputable def box724 : List (Fin 29) := [3,6,12,14,20,22,25]
private noncomputable def box725 : List (Fin 29) := [1,7,11,15,20,24,27]
private noncomputable def box726 : List (Fin 29) := [1,10,12,16,21,22,26]
private noncomputable def box727 : List (Fin 29) := [3,8,11,13,18,22,25]
private noncomputable def box728 : List (Fin 29) := [6,8,12,13,16,21,24]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(29,box718),(116,box15),(203,box717),(58,box719),(58,box720),(29,box721),(87,box17),(29,box722),(29,box723),(29,box724),(58,box725),(29,box726),(58,box727),(29,box728)] [] 203
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box729 : List (Fin 29) := [3,4,6,13,18,20,26]
private noncomputable def pos111 := box729 :: pos109
private noncomputable def neg111 := box729 :: neg0
private noncomputable def mask111 := fullMask 1 box729 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box729 ||| a) eq109
private noncomputable def box730 : List (Fin 29) := [2,7,12,16,19,22,25]
private noncomputable def box731 : List (Fin 29) := [2,7,12,15,21,22,25]
private noncomputable def box732 : List (Fin 29) := [2,8,10,16,21,22,25]
private noncomputable def box733 : List (Fin 29) := [1,10,13,14,18,23,27]
private noncomputable def box734 : List (Fin 29) := [1,8,10,14,21,24,27]
private noncomputable def box735 : List (Fin 29) := [7,8,11,13,18,21,23]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(174,box18),(29,box16),(203,box729),(87,box730),(87,box731),(29,box732),(58,box733),(116,box15),(29,box734),(29,box735)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box736 : List (Fin 29) := [2,4,12,14,19,20,22]
private noncomputable def pos113 := box736 :: pos111
private noncomputable def neg113 := box736 :: neg0
private noncomputable def mask113 := fullMask 1 box736 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box736 ||| a) eq111
private noncomputable def box737 : List (Fin 29) := [1,6,10,15,20,25,27]
private noncomputable def box738 : List (Fin 29) := [3,7,10,13,17,21,27]
private noncomputable def box739 : List (Fin 29) := [3,7,8,15,18,25,26]
private noncomputable def box740 : List (Fin 29) := [3,7,8,13,18,24,27]
private noncomputable def box741 : List (Fin 29) := [6,7,10,13,18,20,25]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(29,box737),(203,box736),(58,box15),(203,box18),(58,box738),(87,box739),(29,box740),(87,box17),(29,box741),(29,box123),(29,box196)] [] 203
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box742 : List (Fin 29) := [3,7,10,11,14,17,23]
private noncomputable def pos115 := box742 :: pos113
private noncomputable def neg115 := box742 :: neg0
private noncomputable def mask115 := fullMask 1 box742 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box742 ||| a) eq113
private noncomputable def box743 : List (Fin 29) := [2,5,13,17,20,22,26]
private noncomputable def box744 : List (Fin 29) := [1,6,9,18,20,24,27]
private noncomputable def box745 : List (Fin 29) := [2,5,9,13,21,25,27]
private noncomputable def box746 : List (Fin 29) := [2,6,8,18,21,24,26]
private noncomputable def box747 : List (Fin 29) := [1,6,8,18,21,25,27]
private noncomputable def box748 : List (Fin 29) := [1,9,12,17,19,22,26]
private noncomputable def box749 : List (Fin 29) := [1,4,16,19,22,25,26]
private noncomputable def box750 : List (Fin 29) := [1,4,13,16,21,25,27]
private noncomputable def box751 : List (Fin 29) := [1,4,15,20,22,25,26]
private noncomputable def box752 : List (Fin 29) := [2,8,9,15,20,22,26]
private noncomputable def box753 : List (Fin 29) := [4,5,9,16,19,22,26]
private noncomputable def box754 : List (Fin 29) := [2,4,9,16,22,24,27]
private noncomputable def box755 : List (Fin 29) := [2,6,12,15,19,22,26]
private noncomputable def box756 : List (Fin 29) := [2,8,13,15,19,21,25]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(1015,box743),(174,box744),(1334,box16),(3538,box742),(87,box745),(1914,box18),(377,box746),(1972,box747),(29,box748),(145,box749),(580,box750),(290,box751),(58,box17),(435,box752),(174,box753),(435,box754),(725,box755),(174,box756)] [] 3248
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box757 : List (Fin 29) := [2,4,8,12,14,22,27]
private noncomputable def pos117 := box757 :: pos115
private noncomputable def neg117 := box757 :: neg0
private noncomputable def mask117 : Nat := unionDigits% 29 1 1 mask85 [0,3,13,18,20,23,26] [2,5,6,10,15,24,26] [3,5,8,11,16,19,24] [2,4,5,9,14,18,28] [3,4,6,13,18,20,26] [2,4,12,14,19,20,22] [3,7,10,11,14,17,23] [2,4,8,12,14,22,27]
private theorem cached117 : fullMask 1 box757 ||| mask115 = mask117 := by decide +kernel
private theorem eq117 : fullUnion 1 pos117 = mask117 := (congrArg (fun a => fullMask 1 box757 ||| a) eq115).trans cached117
private noncomputable def box758 : List (Fin 29) := [1,7,10,17,20,24,26]
private noncomputable def box759 : List (Fin 29) := [2,7,10,17,19,23,25]
private noncomputable def box760 : List (Fin 29) := [6,7,10,13,18,21,24]
private noncomputable def box761 : List (Fin 29) := [3,6,11,15,18,22,25]
private noncomputable def box762 : List (Fin 29) := [3,6,9,17,19,21,26]
private noncomputable def box763 : List (Fin 29) := [3,6,14,15,18,21,25]
private noncomputable def box764 : List (Fin 29) := [3,7,10,15,19,21,25]
private noncomputable def box765 : List (Fin 29) := [1,6,13,17,20,23,26]
private noncomputable def box766 : List (Fin 29) := [3,7,11,17,19,20,25]
private noncomputable def box767 : List (Fin 29) := [1,8,11,16,19,23,26]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(29,box17),(29,box15),(58,box16),(145,box18),(174,box757),(29,box758),(29,box759),(29,box760),(29,box761),(29,box762),(29,box763),(87,box764),(87,box765),(29,box766),(29,box767)] [] 203
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box768 : List (Fin 29) := [3,6,8,10,19,21,23]
private noncomputable def pos119 := box768 :: pos117
private noncomputable def neg119 := box768 :: neg0
private noncomputable def mask119 := fullMask 1 box768 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box768 ||| a) eq117
private noncomputable def box769 : List (Fin 29) := [2,4,13,16,17,26,27]
private noncomputable def box770 : List (Fin 29) := [1,7,10,15,17,26,27]
private noncomputable def box771 : List (Fin 29) := [2,7,11,15,20,22,25]
private noncomputable def box772 : List (Fin 29) := [1,7,13,16,18,24,26]
private noncomputable def box773 : List (Fin 29) := [2,5,11,16,18,25,26]
private noncomputable def box774 : List (Fin 29) := [1,5,13,15,18,26,27]
private noncomputable def box775 : List (Fin 29) := [2,6,12,14,17,22,27]
private noncomputable def box776 : List (Fin 29) := [2,9,13,15,17,21,25]
private noncomputable def box777 : List (Fin 29) := [4,7,10,13,17,21,25]
private noncomputable def box778 : List (Fin 29) := [4,7,9,13,16,22,26]
private noncomputable def box779 : List (Fin 29) := [1,4,12,15,22,25,27]
private noncomputable def box780 : List (Fin 29) := [1,5,9,17,20,25,27]
private noncomputable def box781 : List (Fin 29) := [2,7,13,14,20,22,25]
private noncomputable def box782 : List (Fin 29) := [4,7,12,14,15,20,26]
private noncomputable def box783 : List (Fin 29) := [2,5,13,15,18,24,26]
private noncomputable def box784 : List (Fin 29) := [2,5,11,14,20,24,26]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(812,box16),(1624,box768),(116,box769),(319,box770),(87,box771),(493,box772),(145,box773),(812,box18),(58,box774),(377,box775),(464,box776),(58,box777),(58,box778),(464,box779),(290,box780),(116,box781),(116,box782),(116,box783),(203,box784)] [] 1624
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box785 : List (Fin 29) := [1,4,7,10,13,24,28]
private noncomputable def pos121 := box785 :: pos119
private noncomputable def neg121 := box785 :: neg0
private noncomputable def mask121 := fullMask 1 box785 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box785 ||| a) eq119
private noncomputable def box786 : List (Fin 29) := [1,5,14,19,20,23,26]
private noncomputable def box787 : List (Fin 29) := [1,5,15,18,19,22,27]
private noncomputable def box788 : List (Fin 29) := [3,8,14,16,18,21,23]
private noncomputable def box789 : List (Fin 29) := [3,8,12,14,16,21,25]
private noncomputable def box790 : List (Fin 29) := [2,8,11,14,19,22,25]
private noncomputable def box791 : List (Fin 29) := [2,6,9,16,21,22,26]
private noncomputable def box792 : List (Fin 29) := [2,6,11,16,18,22,26]
private noncomputable def box793 : List (Fin 29) := [2,6,10,16,19,22,26]
private noncomputable def box794 : List (Fin 29) := [3,6,11,15,19,21,25]
private noncomputable def box795 : List (Fin 29) := [3,5,11,15,20,21,26]
private noncomputable def box796 : List (Fin 29) := [3,5,11,14,18,21,27]
private noncomputable def box797 : List (Fin 29) := [4,6,12,14,18,20,25]
private noncomputable def box798 : List (Fin 29) := [3,6,14,17,18,20,25]
private noncomputable def box799 : List (Fin 29) := [3,6,9,16,20,22,25]
private noncomputable def box800 : List (Fin 29) := [3,5,12,18,20,21,25]
private noncomputable def box801 : List (Fin 29) := [3,5,9,14,19,22,27]
private noncomputable def box802 : List (Fin 29) := [3,5,11,17,19,22,25]
private noncomputable def box803 : List (Fin 29) := [2,6,12,15,19,20,27]
private noncomputable def box804 : List (Fin 29) := [2,9,12,16,19,21,24]
private noncomputable def box805 : List (Fin 29) := [2,9,12,14,20,22,24]
private noncomputable def box806 : List (Fin 29) := [2,7,12,14,18,20,27]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(1740,box786),(116,box787),(1856,box16),(9918,box15),(11948,box785),(116,box788),(2813,box789),(1189,box790),(116,box791),(6583,box792),(1856,box793),(1943,box794),(1479,box795),(812,box796),(1972,box797),(58,box798),(928,box799),(3103,box800),(754,box801),(2030,box17),(1798,box802),(348,box803),(1392,box804),(464,box805),(1856,box806)] [] 13804
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box807 : List (Fin 29) := [2,3,13,14,19,21,25]
private noncomputable def pos123 := box807 :: pos121
private noncomputable def neg123 := box807 :: neg0
private noncomputable def mask123 := fullMask 1 box807 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box807 ||| a) eq121
private noncomputable def box808 : List (Fin 29) := [4,6,8,15,17,22,26]
private noncomputable def box809 : List (Fin 29) := [4,7,8,13,18,20,27]
private noncomputable def box810 : List (Fin 29) := [4,7,8,12,16,23,27]
private noncomputable def box811 : List (Fin 29) := [5,7,8,12,17,21,27]
private noncomputable def box812 : List (Fin 29) := [1,7,10,15,22,23,26]
private noncomputable def box813 : List (Fin 29) := [1,5,10,18,20,23,27]
private noncomputable def box814 : List (Fin 29) := [5,7,10,17,18,20,23]
private noncomputable def box815 : List (Fin 29) := [2,8,10,17,20,22,24]
private noncomputable def box816 : List (Fin 29) := [1,8,12,16,18,22,26]
private noncomputable def box817 : List (Fin 29) := [5,7,10,12,18,20,25]
private noncomputable def box818 : List (Fin 29) := [4,6,10,12,16,21,27]
private noncomputable def box819 : List (Fin 29) := [4,6,9,12,18,22,26]
private noncomputable def box820 : List (Fin 29) := [3,7,10,12,17,21,27]
private noncomputable def box821 : List (Fin 29) := [4,7,10,12,17,19,27]
private noncomputable def box822 : List (Fin 29) := [2,6,8,14,20,23,27]
private noncomputable def box823 : List (Fin 29) := [1,7,12,17,18,23,26]
private noncomputable def box824 : List (Fin 29) := [1,6,11,14,20,23,27]
private noncomputable def box825 : List (Fin 29) := [4,7,8,12,20,22,26]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(7946,box18),(8932,box807),(2523,box808),(609,box809),(522,box810),(406,box811),(2030,box812),(1827,box15),(1595,box16),(1015,box813),(1334,box814),(29,box815),(870,box816),(609,box817),(203,box818),(2871,box819),(609,box820),(609,box821),(580,box822),(1566,box217),(638,box823),(1595,box824),(609,box825)] [] 9541
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box826 : List (Fin 29) := [2,3,7,14,18,25,27]
private noncomputable def pos125 := box826 :: pos123
private noncomputable def neg125 := box826 :: neg0
private noncomputable def mask125 := fullMask 1 box826 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box826 ||| a) eq123
private noncomputable def box827 : List (Fin 29) := [5,6,13,15,17,19,24]
private noncomputable def box828 : List (Fin 29) := [4,6,10,13,17,20,26]
private noncomputable def box829 : List (Fin 29) := [2,6,11,15,19,21,26]
private noncomputable def box830 : List (Fin 29) := [1,7,10,16,20,23,26]
private noncomputable def box831 : List (Fin 29) := [1,7,12,14,20,23,26]
private noncomputable def box832 : List (Fin 29) := [4,7,12,15,16,22,23]
private noncomputable def box833 : List (Fin 29) := [1,7,13,15,18,23,26]
private noncomputable def box834 : List (Fin 29) := [4,8,10,15,17,20,23]
private noncomputable def box835 : List (Fin 29) := [4,8,10,13,19,21,23]
private noncomputable def box836 : List (Fin 29) := [1,8,10,17,19,22,26]
private noncomputable def box837 : List (Fin 29) := [1,8,10,13,21,22,27]
private noncomputable def box838 : List (Fin 29) := [1,6,11,17,21,22,26]
private noncomputable def box839 : List (Fin 29) := [1,6,12,16,21,22,26]
private noncomputable def box840 : List (Fin 29) := [5,6,10,13,18,22,24]
private noncomputable def box841 : List (Fin 29) := [1,6,10,14,20,23,27]
private noncomputable def box842 : List (Fin 29) := [6,8,12,13,15,20,23]
private noncomputable def box843 : List (Fin 29) := [3,6,9,13,19,22,26]
private noncomputable def box844 : List (Fin 29) := [1,9,12,15,20,22,25]
private noncomputable def box845 : List (Fin 29) := [3,8,12,13,17,22,24]
private noncomputable def box846 : List (Fin 29) := [1,8,12,13,20,23,26]
private noncomputable def box847 : List (Fin 29) := [1,5,13,17,19,22,27]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(493,box16),(1740,box18),(1914,box826),(232,box827),(145,box828),(319,box829),(87,box830),(87,box831),(58,box832),(87,box833),(725,box834),(812,box835),(174,box836),(87,box837),(667,box838),(348,box839),(116,box840),(87,box841),(145,box842),(174,box843),(319,box844),(145,box845),(145,box846),(145,box847)] [] 2233
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box848 : List (Fin 29) := [3,7,9,12,19,23,25]
private noncomputable def box849 : List (Fin 29) := [1,4,9,16,22,24,27]
private noncomputable def box850 : List (Fin 29) := [2,7,11,13,18,21,26]
private noncomputable def box851 : List (Fin 29) := [2,8,11,15,18,21,24]
private noncomputable def box852 : List (Fin 29) := [2,7,9,15,18,24,25]
private noncomputable def box853 : List (Fin 29) := [2,7,10,14,19,22,25]
private noncomputable def box854 : List (Fin 29) := [2,8,11,13,17,22,25]
private noncomputable def box855 : List (Fin 29) := [2,6,12,16,17,22,25]
private noncomputable def box856 : List (Fin 29) := [4,6,8,13,17,23,25]
private noncomputable def box857 : List (Fin 29) := [3,6,10,13,17,23,25]
private noncomputable def box858 : List (Fin 29) := [3,5,8,15,20,22,26]
private noncomputable def box859 : List (Fin 29) := [1,5,8,16,20,25,27]
private noncomputable def box860 : List (Fin 29) := [1,5,11,16,19,24,26]
private noncomputable def box861 : List (Fin 29) := [1,5,8,19,22,24,26]
private noncomputable def box862 : List (Fin 29) := [1,7,11,13,17,23,27]
private noncomputable def box863 : List (Fin 29) := [3,7,12,13,17,20,25]
private noncomputable def box864 : List (Fin 29) := [4,7,9,13,15,21,25]
private noncomputable def box865 : List (Fin 29) := [1,7,12,15,17,21,27]
private noncomputable def box866 : List (Fin 29) := [2,6,9,16,19,23,25]
private noncomputable def box867 : List (Fin 29) := [3,5,9,13,19,21,27]
private noncomputable def box868 : List (Fin 29) := [2,6,9,14,18,23,26]
private noncomputable def box869 : List (Fin 29) := [3,7,10,12,17,21,26]
private noncomputable def box870 : List (Fin 29) := [2,7,10,13,16,21,27]
private noncomputable def box871 : List (Fin 29) := [1,7,10,15,19,21,27]
private noncomputable def box872 : List (Fin 29) := [2,6,8,16,19,21,27]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(174,box848),(2262,box16),(754,box253),(870,box849),(29,box850),(667,box851),(87,box852),(1392,box18),(783,box853),(377,box854),(29,box855),(435,box856),(1334,box857),(1102,box858),(145,box859),(145,box860),(493,box861),(290,box862),(145,box863),(87,box864),(522,box865),(58,box866),(377,box867),(609,box868),(522,box869),(580,box870),(435,box871),(435,box872)] [] 3654
private theorem checked127 : leaf127.checkCount tally 6 376740 mask125 pos125 neg0 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq125 checked127
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg0 := SignCertificate.splitExcludes box826 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg0 := SignCertificate.splitExcludes box807 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg0 := SignCertificate.splitExcludes box785 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg0 := SignCertificate.splitExcludes box768 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg0 := SignCertificate.splitExcludes box757 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg0 := SignCertificate.splitExcludes box742 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg0 := SignCertificate.splitExcludes box736 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg0 := SignCertificate.splitExcludes box729 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg0 := SignCertificate.splitExcludes box717 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg0 := SignCertificate.splitExcludes box710 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box698 (by decide) ok107 ok106
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box562 (by decide) ok105 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box351 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box533 (by decide) ok85 ok84
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box294 (by decide) ok83 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box281 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box269 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box264 (by decide) ok43 ok42
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box28 (by decide) ok41 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box19 (by decide) ok3 ok2
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box18 (by decide) region28 ok1

theorem region29 : SignCertificate.Excludes 28 6 [[2,5,6,11,19,21,25],[2,5,7,12,16,21,24],[1,5,8,10,16,23,26],[3,4,6,10,14,21,25],[0,5,8,13,15,21,28],[1,4,7,11,14,19,27],[1,4,10,12,15,19,22],[3,6,8,10,13,16,22],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,8,9,15,17,23,27],[0,4,12,14,18,20,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
