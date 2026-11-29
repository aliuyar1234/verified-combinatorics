import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [3,5,7,10,14,18,22]
private noncomputable def box1 : List (Fin 29) := [1,3,7,9,16,22,26]
private noncomputable def box2 : List (Fin 29) := [2,6,8,10,14,20,23]
private noncomputable def box3 : List (Fin 29) := [1,4,8,11,15,19,26]
private noncomputable def box4 : List (Fin 29) := [0,4,7,11,22,25,28]
private noncomputable def box5 : List (Fin 29) := [1,3,5,9,11,19,28]
private noncomputable def box6 : List (Fin 29) := [2,5,8,11,14,18,22]
private noncomputable def box7 : List (Fin 29) := [1,5,10,12,14,20,24]
private noncomputable def box8 : List (Fin 29) := [0,5,8,10,20,24,28]
private noncomputable def box9 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def box10 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box11 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box12 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box13 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box14 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box15 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box16 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16]
private noncomputable def box17 : List (Fin 29) := [0,8,14,16,20,23,24]
private noncomputable def box18 : List (Fin 29) := [0,4,11,17,19,25,27]
private noncomputable def box19 : List (Fin 29) := [0,6,12,16,20,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box17,box18,box19]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,5,13,17,21,23,26] [0,5,8,10,20,24,28] [1,5,10,12,14,20,24] [2,5,8,11,14,18,22] [1,3,5,9,11,19,28] [0,4,7,11,22,25,28] [1,4,8,11,15,19,26] [2,6,8,10,14,20,23] [1,3,7,9,16,22,26] [3,5,7,10,14,18,22]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box20 : List (Fin 29) := [0,5,10,13,17,25,28]
private noncomputable def pos0 := box20 :: seedPos
private noncomputable def neg0 := box20 :: seedNeg
private noncomputable def mask0 := fullMask 1 box20 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 29) := [1,5,7,13,17,21,26]
private noncomputable def pos1 := box21 :: seedPos
private noncomputable def neg1 := box21 :: neg0
private noncomputable def mask1 := fullMask 1 box21 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box21 ||| a) seedEq
private noncomputable def box22 : List (Fin 29) := [3,9,11,12,15,22,28]
private noncomputable def box23 : List (Fin 29) := [3,5,10,12,21,22,28]
private noncomputable def box24 : List (Fin 29) := [4,6,10,15,19,22,25]
private noncomputable def box25 : List (Fin 29) := [3,6,11,13,15,23,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(174,box18),(406,box21),(203,box17),(29,box22),(116,box23),(29,box24),(58,box25)] [(174,box9)] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box26 : List (Fin 29) := [0,6,9,13,18,23,28]
private noncomputable def pos3 := box26 :: pos1
private noncomputable def neg3 := box26 :: neg0
private noncomputable def mask3 := fullMask 1 box26 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box26 ||| a) eq1
private noncomputable def box27 : List (Fin 29) := [1,4,6,11,18,22,27]
private noncomputable def pos4 := box27 :: pos1
private noncomputable def neg4 := box27 :: neg3
private noncomputable def mask4 := fullMask 1 box27 ||| mask1
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box27 ||| a) eq1
private noncomputable def box28 : List (Fin 29) := [3,9,10,15,16,22,26]
private noncomputable def box29 : List (Fin 29) := [5,8,12,13,15,21,26]
private noncomputable def box30 : List (Fin 29) := [3,7,9,15,17,24,26]
private noncomputable def box31 : List (Fin 29) := [3,7,9,15,20,23,25]
private noncomputable def box32 : List (Fin 29) := [3,7,11,15,19,21,25]
private noncomputable def box33 : List (Fin 29) := [3,7,11,15,17,21,26]
private noncomputable def box34 : List (Fin 29) := [3,7,9,12,21,24,26]
private noncomputable def box35 : List (Fin 29) := [2,9,12,14,20,21,26]
private noncomputable def box36 : List (Fin 29) := [2,8,9,15,19,25,26]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(319,box27),(174,box20),(29,box28),(145,box17),(29,box29),(29,box30),(29,box31),(58,box32),(29,box33),(29,box34),(58,box35),(29,box36)] [(87,box4),(29,box9)] 203
private theorem checked5 : leaf5.checkCount tally 6 376740 mask1 pos1 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos1 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq1 checked5
private noncomputable def box37 : List (Fin 29) := [2,7,10,12,15,16,22]
private noncomputable def pos6 := box37 :: pos4
private noncomputable def neg6 := box37 :: neg3
private noncomputable def mask6 := fullMask 1 box37 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box37 ||| a) eq4
private noncomputable def box38 : List (Fin 29) := [3,5,8,20,21,24,26]
private noncomputable def box39 : List (Fin 29) := [4,5,9,13,21,25,26]
private noncomputable def box40 : List (Fin 29) := [3,5,8,14,20,24,27]
private noncomputable def box41 : List (Fin 29) := [1,5,13,14,20,26,28]
private noncomputable def box42 : List (Fin 29) := [3,6,11,14,19,21,26]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(174,box18),(232,box37),(174,box26),(116,box38),(29,box39),(29,box40),(29,box41),(29,box42),(29,box17)] [] 203
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box43 : List (Fin 29) := [1,4,10,15,17,21,24]
private noncomputable def pos8 := box43 :: pos6
private noncomputable def neg8 := box43 :: neg3
private noncomputable def mask8 := fullMask 1 box43 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box43 ||| a) eq6
private noncomputable def box44 : List (Fin 29) := [5,7,10,12,14,25,27]
private noncomputable def box45 : List (Fin 29) := [3,5,8,14,18,26,27]
private noncomputable def box46 : List (Fin 29) := [3,7,8,12,21,23,27]
private noncomputable def box47 : List (Fin 29) := [2,7,8,14,20,25,27]
private noncomputable def box48 : List (Fin 29) := [3,8,12,13,16,22,26]
private noncomputable def box49 : List (Fin 29) := [3,6,8,14,20,25,26]
private noncomputable def box50 : List (Fin 29) := [3,7,12,14,18,20,26]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(87,box18),(406,box26),(696,box43),(58,box44),(58,box45),(87,box46),(116,box47),(116,box48),(29,box49),(116,box50)] [(87,box9)] 406
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box51 : List (Fin 29) := [1,3,5,14,19,24,26]
private noncomputable def pos10 := box51 :: pos8
private noncomputable def neg10 := box51 :: neg3
private noncomputable def mask10 := fullMask 1 box51 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box51 ||| a) eq8
private noncomputable def box52 : List (Fin 29) := [2,8,11,15,17,21,27]
private noncomputable def box53 : List (Fin 29) := [2,8,12,15,19,22,25]
private noncomputable def box54 : List (Fin 29) := [4,7,10,12,20,22,25]
private noncomputable def box55 : List (Fin 29) := [4,7,11,13,17,22,25]
private noncomputable def box56 : List (Fin 29) := [4,7,10,12,16,21,27]
private noncomputable def box57 : List (Fin 29) := [4,8,10,16,17,20,25]
private noncomputable def box58 : List (Fin 29) := [2,7,12,17,20,22,25]
private noncomputable def box59 : List (Fin 29) := [7,10,11,16,19,21,22]
private noncomputable def box60 : List (Fin 29) := [2,9,11,15,16,22,27]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(203,box51),(203,box26),(87,box52),(58,box53),(29,box54),(29,box55),(87,box56),(58,box57),(29,box58),(29,box59),(29,box60)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box61 : List (Fin 29) := [3,5,8,12,15,21,22]
private noncomputable def pos12 := box61 :: pos10
private noncomputable def neg12 := box61 :: neg3
private noncomputable def mask12 := fullMask 1 box61 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box61 ||| a) eq10
private noncomputable def box62 : List (Fin 29) := [2,9,13,15,19,20,26]
private noncomputable def box63 : List (Fin 29) := [2,7,11,15,18,23,26]
private noncomputable def box64 : List (Fin 29) := [2,7,9,16,20,23,26]
private noncomputable def box65 : List (Fin 29) := [2,7,10,14,20,23,26]
private noncomputable def box66 : List (Fin 29) := [1,7,13,16,20,23,27]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(174,box18),(232,box61),(29,box62),(58,box20),(29,box17),(145,box26),(58,box63),(29,box64),(87,box65),(29,box66)] [(29,box9)] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box67 : List (Fin 29) := [3,6,7,9,12,18,26]
private noncomputable def pos14 := box67 :: pos12
private noncomputable def neg14 := box67 :: neg3
private noncomputable def mask14 := fullMask 1 box67 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box67 ||| a) eq12
private noncomputable def box68 : List (Fin 29) := [2,9,13,15,21,22,24]
private noncomputable def box69 : List (Fin 29) := [2,5,12,15,19,22,27]
private noncomputable def box70 : List (Fin 29) := [2,5,11,15,19,21,28]
private noncomputable def box71 : List (Fin 29) := [1,5,14,19,21,22,28]
private noncomputable def box72 : List (Fin 29) := [2,5,10,13,20,22,28]
private noncomputable def box73 : List (Fin 29) := [1,8,13,15,21,22,27]
private noncomputable def box74 : List (Fin 29) := [2,4,11,15,20,22,28]
private noncomputable def box75 : List (Fin 29) := [4,10,12,15,17,21,23]
private noncomputable def box76 : List (Fin 29) := [2,9,11,16,20,21,25]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(232,box18),(435,box67),(29,box68),(377,box17),(116,box69),(29,box70),(29,box71),(87,box72),(145,box20),(29,box73),(116,box74),(29,box75),(29,box76)] [] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box77 : List (Fin 29) := [1,5,8,14,20,22,24]
private noncomputable def pos16 := box77 :: pos14
private noncomputable def neg16 := box77 :: neg3
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [1,5,7,13,17,21,26] [1,4,6,11,18,22,27] [2,7,10,12,15,16,22] [1,4,10,15,17,21,24] [1,3,5,14,19,24,26] [3,5,8,12,15,21,22] [3,6,7,9,12,18,26] [1,5,8,14,20,22,24]
private theorem cached16 : fullMask 1 box77 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box77 ||| a) eq14).trans cached16
private noncomputable def box78 : List (Fin 29) := [3,9,10,15,16,21,26]
private noncomputable def box79 : List (Fin 29) := [3,6,11,13,17,23,26]
private noncomputable def box80 : List (Fin 29) := [2,7,11,15,20,21,26]
private noncomputable def box81 : List (Fin 29) := [3,7,11,12,17,21,27]
private noncomputable def box82 : List (Fin 29) := [2,7,11,16,19,21,26]
private noncomputable def box83 : List (Fin 29) := [4,7,10,13,16,21,26]
private noncomputable def box84 : List (Fin 29) := [3,7,10,16,18,20,26]
private noncomputable def box85 : List (Fin 29) := [3,4,12,16,21,23,26]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(145,box18),(319,box77),(174,box26),(58,box78),(29,box79),(29,box80),(58,box81),(58,box82),(29,box83),(29,box84),(116,box20),(29,box85)] [(145,box9),(87,box8)] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box86 : List (Fin 29) := [0,1,13,15,20,25,28]
private noncomputable def pos18 := box86 :: pos16
private noncomputable def neg18 := box86 :: neg3
private noncomputable def mask18 := fullMask 1 box86 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box86 ||| a) eq16
private noncomputable def box87 : List (Fin 29) := [4,7,8,11,14,18,24]
private noncomputable def pos19 := box87 :: pos16
private noncomputable def neg19 := box87 :: neg18
private noncomputable def mask19 := fullMask 1 box87 ||| mask16
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box87 ||| a) eq16
private noncomputable def box88 : List (Fin 29) := [2,6,9,16,21,23,26]
private noncomputable def box89 : List (Fin 29) := [2,5,12,16,18,22,27]
private noncomputable def box90 : List (Fin 29) := [3,9,12,16,18,22,23]
private noncomputable def box91 : List (Fin 29) := [3,9,10,12,17,22,26]
private noncomputable def box92 : List (Fin 29) := [3,6,10,12,20,21,27]
private noncomputable def box93 : List (Fin 29) := [5,6,9,12,17,23,26]
private noncomputable def box94 : List (Fin 29) := [3,6,10,12,17,23,27]
private noncomputable def box95 : List (Fin 29) := [3,5,9,17,19,23,26]
private noncomputable def box96 : List (Fin 29) := [3,5,10,16,20,22,26]
private noncomputable def box97 : List (Fin 29) := [2,5,9,19,21,22,27]
private noncomputable def box98 : List (Fin 29) := [2,6,10,15,18,22,27]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(232,box88),(609,box86),(667,box87),(232,box89),(29,box90),(87,box91),(58,box92),(58,box26),(29,box93),(174,box94),(87,box95),(174,box96),(87,box97),(58,box98)] [(58,box4)] 609
private theorem checked20 : leaf20.checkCount tally 6 376740 mask16 pos16 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos16 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq16 checked20
private noncomputable def box99 : List (Fin 29) := [3,5,10,14,17,20,22]
private noncomputable def pos21 := box99 :: pos19
private noncomputable def neg21 := box99 :: neg18
private noncomputable def mask21 := fullMask 1 box99 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box99 ||| a) eq19
private noncomputable def box100 : List (Fin 29) := [2,7,9,12,18,24,27]
private noncomputable def box101 : List (Fin 29) := [5,6,9,12,16,24,26]
private noncomputable def box102 : List (Fin 29) := [1,8,11,16,19,24,26]
private noncomputable def box103 : List (Fin 29) := [4,7,8,12,19,23,26]
private noncomputable def box104 : List (Fin 29) := [2,6,11,16,19,21,26]
private noncomputable def box105 : List (Fin 29) := [2,6,8,16,21,24,26]
private noncomputable def box106 : List (Fin 29) := [4,7,8,12,16,23,27]
private noncomputable def box107 : List (Fin 29) := [2,6,11,13,18,24,26]
private noncomputable def box108 : List (Fin 29) := [2,6,9,15,20,23,26]
private noncomputable def box109 : List (Fin 29) := [2,7,9,13,17,23,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(145,box86),(232,box99),(58,box100),(58,box26),(29,box101),(58,box102),(58,box103),(58,box18),(29,box104),(29,box105),(58,box106),(29,box107),(29,box108),(29,box109)] [(58,box9)] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box110 : List (Fin 29) := [2,4,8,11,18,21,27]
private noncomputable def pos23 := box110 :: pos21
private noncomputable def neg23 := box110 :: neg18
private noncomputable def mask23 := fullMask 1 box110 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box110 ||| a) eq21
private noncomputable def box111 : List (Fin 29) := [5,9,10,11,16,23,25]
private noncomputable def box112 : List (Fin 29) := [3,5,7,12,18,23,28]
private noncomputable def box113 : List (Fin 29) := [3,6,10,14,17,22,26]
private noncomputable def box114 : List (Fin 29) := [1,7,12,17,19,23,26]
private noncomputable def box115 : List (Fin 29) := [5,7,10,14,16,19,26]
private noncomputable def box116 : List (Fin 29) := [5,9,10,12,17,22,24]
private noncomputable def box117 : List (Fin 29) := [3,7,10,15,19,23,24]
private noncomputable def box118 : List (Fin 29) := [5,7,12,13,16,22,24]
private noncomputable def box119 : List (Fin 29) := [5,7,10,12,19,23,24]
private noncomputable def box120 : List (Fin 29) := [3,6,9,13,17,23,26]
private noncomputable def box121 : List (Fin 29) := [6,9,11,14,16,19,24]
private noncomputable def box122 : List (Fin 29) := [3,7,9,12,17,23,26]
private noncomputable def box123 : List (Fin 29) := [5,7,11,15,17,22,23]
private noncomputable def box124 : List (Fin 29) := [5,6,9,16,19,22,24]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(377,box86),(29,box111),(29,box112),(406,box110),(174,box113),(29,box114),(58,box115),(29,box116),(58,box117),(58,box118),(29,box17),(58,box119),(58,box120),(58,box121),(87,box122),(29,box123),(116,box124)] [] 406
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box125 : List (Fin 29) := [2,5,10,14,16,21,26]
private noncomputable def pos25 := box125 :: pos23
private noncomputable def neg25 := box125 :: neg18
private noncomputable def mask25 := fullMask 1 box125 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box125 ||| a) eq23
private noncomputable def box126 : List (Fin 29) := [3,6,8,11,19,23,27]
private noncomputable def box127 : List (Fin 29) := [4,7,9,13,19,22,24]
private noncomputable def box128 : List (Fin 29) := [4,6,7,12,18,23,27]
private noncomputable def box129 : List (Fin 29) := [1,6,8,18,22,23,27]
private noncomputable def box130 : List (Fin 29) := [1,7,11,17,18,21,27]
private noncomputable def box131 : List (Fin 29) := [4,8,9,12,20,22,24]
private noncomputable def box132 : List (Fin 29) := [3,6,11,15,18,22,24]
private noncomputable def box133 : List (Fin 29) := [4,8,10,12,17,22,24]
private noncomputable def box134 : List (Fin 29) := [3,5,8,12,19,24,27]
private noncomputable def box135 : List (Fin 29) := [3,7,9,12,17,22,26]
private noncomputable def box136 : List (Fin 29) := [1,7,12,17,19,23,25]
private noncomputable def box137 : List (Fin 29) := [4,7,12,16,17,20,23]
private noncomputable def box138 : List (Fin 29) := [3,5,7,15,19,23,27]
private noncomputable def box139 : List (Fin 29) := [3,8,11,17,18,20,23]
private noncomputable def box140 : List (Fin 29) := [4,5,8,16,18,21,27]
private noncomputable def box141 : List (Fin 29) := [4,7,11,13,17,21,24]
private noncomputable def box142 : List (Fin 29) := [1,5,9,18,20,24,27]
private noncomputable def box143 : List (Fin 29) := [4,8,11,13,17,21,23]
private noncomputable def box144 : List (Fin 29) := [1,4,7,18,22,24,28]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(1624,box86),(638,box126),(2639,box125),(464,box127),(928,box26),(290,box128),(174,box129),(203,box130),(377,box131),(609,box132),(145,box133),(435,box134),(783,box135),(464,box136),(551,box18),(145,box137),(87,box138),(87,box139),(319,box17),(174,box140),(116,box141),(87,box142),(290,box143),(87,box144)] [(783,box9)] 2639
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box145 : List (Fin 29) := [1,8,11,16,17,20,24]
private noncomputable def pos27 := box145 :: pos25
private noncomputable def neg27 := box145 :: neg18
private noncomputable def mask27 := fullMask 1 box145 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box145 ||| a) eq25
private noncomputable def box146 : List (Fin 29) := [2,4,7,12,19,24,28]
private noncomputable def box147 : List (Fin 29) := [5,9,11,14,16,18,22]
private noncomputable def box148 : List (Fin 29) := [5,8,10,14,18,19,22]
private noncomputable def box149 : List (Fin 29) := [3,5,8,12,18,23,27]
private noncomputable def box150 : List (Fin 29) := [3,5,8,11,18,24,27]
private noncomputable def box151 : List (Fin 29) := [3,5,10,12,19,23,26]
private noncomputable def box152 : List (Fin 29) := [3,7,9,14,16,21,26]
private noncomputable def box153 : List (Fin 29) := [4,7,10,14,16,21,24]
private noncomputable def box154 : List (Fin 29) := [3,4,10,14,19,22,27]
private noncomputable def box155 : List (Fin 29) := [2,6,11,14,19,21,26]
private noncomputable def box156 : List (Fin 29) := [4,6,10,12,18,21,25]
private noncomputable def box157 : List (Fin 29) := [4,7,9,11,17,22,25]
private noncomputable def box158 : List (Fin 29) := [4,7,9,13,15,22,25]
private noncomputable def box159 : List (Fin 29) := [3,7,9,11,15,22,27]
private noncomputable def box160 : List (Fin 29) := [2,5,9,14,21,22,27]
private noncomputable def box161 : List (Fin 29) := [2,5,12,15,21,22,25]
private noncomputable def box162 : List (Fin 29) := [3,6,10,14,17,22,25]
private noncomputable def box163 : List (Fin 29) := [2,6,10,15,17,21,27]
private noncomputable def box164 : List (Fin 29) := [2,5,7,16,18,24,27]
private noncomputable def box165 : List (Fin 29) := [2,7,9,14,18,22,26]
private noncomputable def box166 : List (Fin 29) := [2,8,10,14,16,22,26]
private noncomputable def box167 : List (Fin 29) := [4,7,8,12,16,22,26]
private noncomputable def box168 : List (Fin 29) := [2,7,10,14,17,22,26]
private noncomputable def box169 : List (Fin 29) := [3,6,8,15,17,22,26]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(1160,box146),(4147,box86),(29,box147),(116,box148),(2175,box149),(29,box150),(4379,box145),(3132,box151),(3219,box26),(435,box152),(2001,box153),(986,box154),(1160,box18),(1972,box155),(870,box156),(493,box157),(1160,box158),(464,box159),(1595,box160),(493,box161),(203,box162),(1160,box163),(957,box164),(1131,box165),(29,box166),(696,box167),(29,box168),(1102,box169)] [] 8526
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box170 : List (Fin 29) := [1,7,8,11,13,25,28]
private noncomputable def box171 : List (Fin 29) := [1,7,8,10,14,25,28]
private noncomputable def box172 : List (Fin 29) := [1,6,14,17,19,22,24]
private noncomputable def box173 : List (Fin 29) := [1,6,13,16,19,20,26]
private noncomputable def box174 : List (Fin 29) := [2,6,9,11,14,24,27]
private noncomputable def box175 : List (Fin 29) := [2,6,9,11,19,24,25]
private noncomputable def box176 : List (Fin 29) := [2,4,5,16,17,23,28]
private noncomputable def box177 : List (Fin 29) := [1,2,4,17,23,26,28]
private noncomputable def box178 : List (Fin 29) := [2,3,5,18,22,24,27]
private noncomputable def box179 : List (Fin 29) := [2,3,5,16,19,23,28]
private noncomputable def box180 : List (Fin 29) := [2,3,5,12,22,24,28]
private noncomputable def box181 : List (Fin 29) := [3,4,5,11,23,25,27]
private noncomputable def box182 : List (Fin 29) := [0,9,12,17,19,20,27]
private noncomputable def box183 : List (Fin 29) := [0,9,11,14,19,22,27]
private noncomputable def box184 : List (Fin 29) := [0,9,12,15,18,21,27]
private noncomputable def box185 : List (Fin 29) := [0,10,11,15,19,21,27]
private noncomputable def box186 : List (Fin 29) := [4,7,10,13,15,21,23]
private noncomputable def box187 : List (Fin 29) := [0,9,13,16,17,24,26]
private noncomputable def box188 : List (Fin 29) := [3,7,13,14,15,17,26]
private noncomputable def box189 : List (Fin 29) := [4,6,8,12,17,21,25]
private noncomputable def box190 : List (Fin 29) := [3,7,8,12,16,22,25]
private noncomputable def box191 : List (Fin 29) := [5,8,11,12,16,18,22]
private noncomputable def box192 : List (Fin 29) := [3,5,8,12,18,22,26]
private noncomputable def box193 : List (Fin 29) := [4,6,8,11,17,20,26]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(29,box170),(667,box171),(522,box172),(348,box173),(29,box174),(464,box175),(232,box176),(261,box177),(203,box178),(464,box179),(174,box180),(203,box181),(319,box182),(261,box183),(319,box184),(493,box185),(667,box186),(435,box187),(348,box188),(348,box189),(116,box190),(232,box191),(319,box192),(116,box193)] [] 1827
private theorem checked29 : leaf29.checkCount tally 6 376740 mask27 pos27 neg18 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq27 checked29
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg18 := SignCertificate.splitExcludes box145 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg18 := SignCertificate.splitExcludes box125 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg18 := SignCertificate.splitExcludes box110 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg18 := SignCertificate.splitExcludes box99 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.splitExcludes box87 (by decide) ok21 ok20
private noncomputable def box194 : List (Fin 29) := [1,8,9,13,16,20,22]
private noncomputable def pos30 := box194 :: pos18
private noncomputable def neg30 := box194 :: neg3
private noncomputable def mask30 := fullMask 1 box194 ||| mask18
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box194 ||| a) eq18
private noncomputable def box195 : List (Fin 29) := [4,5,10,12,18,25,26]
private noncomputable def box196 : List (Fin 29) := [2,5,7,14,21,24,28]
private noncomputable def box197 : List (Fin 29) := [3,4,7,15,20,24,28]
private noncomputable def box198 : List (Fin 29) := [3,5,7,12,20,24,28]
private noncomputable def box199 : List (Fin 29) := [3,6,10,12,15,25,27]
private noncomputable def box200 : List (Fin 29) := [4,7,10,12,15,21,27]
private noncomputable def box201 : List (Fin 29) := [3,6,11,12,17,24,26]
private noncomputable def box202 : List (Fin 29) := [3,6,12,13,18,21,26]
private noncomputable def box203 : List (Fin 29) := [3,7,12,14,17,21,25]
private noncomputable def box204 : List (Fin 29) := [3,7,12,15,18,19,26]
private noncomputable def box205 : List (Fin 29) := [2,4,7,14,23,25,28]
private noncomputable def box206 : List (Fin 29) := [2,4,12,15,22,25,26]
private noncomputable def box207 : List (Fin 29) := [2,5,10,15,18,23,27]
private noncomputable def box208 : List (Fin 29) := [2,6,11,15,18,23,26]
private noncomputable def box209 : List (Fin 29) := [2,6,10,15,18,24,26]
private noncomputable def box210 : List (Fin 29) := [3,5,10,15,19,22,26]
private noncomputable def box211 : List (Fin 29) := [4,6,7,14,21,24,26]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(1711,box18),(2436,box194),(58,box195),(725,box26),(899,box196),(116,box197),(522,box198),(58,box199),(261,box200),(493,box201),(261,box202),(348,box203),(87,box204),(174,box205),(87,box206),(406,box207),(493,box208),(377,box209),(551,box210),(29,box211)] [] 2436
private theorem checked31 : leaf31.checkCount tally 6 376740 mask18 pos18 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos18 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq18 checked31
private noncomputable def box212 : List (Fin 29) := [1,5,9,10,13,18,28]
private noncomputable def pos32 := box212 :: pos30
private noncomputable def neg32 := box212 :: neg3
private noncomputable def mask32 := fullMask 1 box212 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box212 ||| a) eq30
private noncomputable def box213 : List (Fin 29) := [3,7,12,16,21,22,23]
private noncomputable def box214 : List (Fin 29) := [3,7,8,14,17,22,27]
private noncomputable def box215 : List (Fin 29) := [2,6,8,14,20,23,27]
private noncomputable def box216 : List (Fin 29) := [3,6,7,15,19,23,27]
private noncomputable def box217 : List (Fin 29) := [3,6,8,15,19,23,26]
private noncomputable def box218 : List (Fin 29) := [3,6,12,15,16,21,26]
private noncomputable def box219 : List (Fin 29) := [2,7,13,15,17,21,26]
private noncomputable def box220 : List (Fin 29) := [2,7,8,16,20,24,26]
private noncomputable def box221 : List (Fin 29) := [3,6,8,17,19,22,26]
private noncomputable def box222 : List (Fin 29) := [2,6,12,16,20,22,25]
private noncomputable def box223 : List (Fin 29) := [3,6,12,14,17,22,25]
private noncomputable def box224 : List (Fin 29) := [3,4,11,14,21,24,26]
private noncomputable def box225 : List (Fin 29) := [3,7,11,12,21,22,25]
private noncomputable def box226 : List (Fin 29) := [4,7,11,12,21,22,24]
private noncomputable def box227 : List (Fin 29) := [2,7,11,14,18,22,26]
private noncomputable def box228 : List (Fin 29) := [2,7,8,15,21,24,26]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(348,box18),(609,box212),(87,box213),(261,box17),(29,box214),(145,box215),(87,box216),(29,box217),(58,box218),(116,box219),(29,box220),(58,box221),(174,box222),(58,box223),(174,box224),(29,box225),(87,box226),(87,box227),(58,box228)] [] 609
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box229 : List (Fin 29) := [1,4,11,12,16,21,27]
private noncomputable def pos34 := box229 :: pos32
private noncomputable def neg34 := box229 :: neg3
private noncomputable def mask34 := fullMask 1 box229 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box229 ||| a) eq32
private noncomputable def box230 : List (Fin 29) := [2,7,10,15,18,22,26]
private noncomputable def box231 : List (Fin 29) := [3,7,12,15,17,20,25]
private noncomputable def box232 : List (Fin 29) := [3,6,8,17,20,23,25]
private noncomputable def box233 : List (Fin 29) := [2,7,8,15,20,24,26]
private noncomputable def box234 : List (Fin 29) := [3,6,8,13,19,24,26]
private noncomputable def box235 : List (Fin 29) := [2,7,13,15,19,21,25]
private noncomputable def box236 : List (Fin 29) := [2,7,10,18,19,22,25]
private noncomputable def box237 : List (Fin 29) := [2,5,8,14,17,24,28]
private noncomputable def box238 : List (Fin 29) := [5,6,9,15,19,20,25]
private noncomputable def box239 : List (Fin 29) := [5,7,8,15,17,22,25]
private noncomputable def box240 : List (Fin 29) := [3,5,10,14,19,22,26]
private noncomputable def box241 : List (Fin 29) := [3,5,9,15,20,22,26]
private noncomputable def box242 : List (Fin 29) := [3,7,9,15,17,23,25]
private noncomputable def box243 : List (Fin 29) := [2,6,9,15,19,24,26]
private noncomputable def box244 : List (Fin 29) := [3,6,10,14,17,24,25]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(406,box229),(29,box230),(58,box20),(116,box17),(261,box26),(58,box231),(29,box232),(116,box233),(29,box234),(29,box235),(116,box236),(87,box237),(29,box238),(29,box239),(174,box240),(58,box241),(29,box242),(29,box243),(29,box244)] [(29,box9)] 406
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box245 : List (Fin 29) := [1,3,8,9,22,23,27]
private noncomputable def pos36 := box245 :: pos34
private noncomputable def neg36 := box245 :: neg3
private noncomputable def mask36 := fullMask 1 box245 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box245 ||| a) eq34
private noncomputable def box246 : List (Fin 29) := [4,7,12,15,16,20,24]
private noncomputable def box247 : List (Fin 29) := [4,7,11,13,16,19,26]
private noncomputable def box248 : List (Fin 29) := [2,6,12,15,19,21,26]
private noncomputable def box249 : List (Fin 29) := [2,7,11,15,16,21,27]
private noncomputable def box250 : List (Fin 29) := [2,10,14,16,18,20,24]
private noncomputable def box251 : List (Fin 29) := [2,5,10,14,18,21,28]
private noncomputable def box252 : List (Fin 29) := [2,5,11,15,19,20,28]
private noncomputable def box253 : List (Fin 29) := [3,6,11,14,18,21,25]
private noncomputable def box254 : List (Fin 29) := [4,7,11,13,18,20,24]
private noncomputable def box255 : List (Fin 29) := [4,7,10,16,17,20,24]
private noncomputable def box256 : List (Fin 29) := [2,6,11,15,18,22,26]
private noncomputable def box257 : List (Fin 29) := [5,7,14,16,18,20,22]
private noncomputable def box258 : List (Fin 29) := [1,11,14,16,19,21,26]
private noncomputable def box259 : List (Fin 29) := [5,7,11,14,16,18,26]
private noncomputable def box260 : List (Fin 29) := [2,8,14,16,18,21,24]
private noncomputable def box261 : List (Fin 29) := [4,7,10,14,16,20,25]
private noncomputable def box262 : List (Fin 29) := [4,6,12,14,16,19,26]
private noncomputable def box263 : List (Fin 29) := [2,6,11,16,18,19,28]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(261,box18),(116,box17),(319,box26),(2755,box20),(3132,box245),(899,box246),(174,box247),(2320,box248),(58,box249),(348,box250),(232,box251),(29,box252),(319,box253),(1334,box254),(435,box255),(145,box256),(174,box257),(319,box258),(261,box259),(203,box260),(116,box261),(232,box262),(116,box263)] [] 3451
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box264 : List (Fin 29) := [3,5,7,10,14,22,26]
private noncomputable def pos38 := box264 :: pos36
private noncomputable def neg38 := box264 :: neg3
private noncomputable def mask38 := fullMask 1 box264 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box264 ||| a) eq36
private noncomputable def box265 : List (Fin 29) := [2,8,11,13,18,21,26]
private noncomputable def box266 : List (Fin 29) := [2,4,12,16,18,21,28]
private noncomputable def box267 : List (Fin 29) := [4,6,12,15,17,20,24]
private noncomputable def box268 : List (Fin 29) := [1,9,12,16,19,21,27]
private noncomputable def box269 : List (Fin 29) := [2,8,12,15,17,21,25]
private noncomputable def box270 : List (Fin 29) := [2,5,12,15,19,21,27]
private noncomputable def box271 : List (Fin 29) := [2,10,12,14,20,21,24]
private noncomputable def box272 : List (Fin 29) := [2,8,13,15,19,21,24]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(87,box17),(174,box26),(203,box264),(29,box265),(29,box266),(145,box18),(29,box267),(29,box268),(58,box269),(29,box270),(29,box271),(29,box272)] [(29,box9)] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box273 : List (Fin 29) := [2,5,9,12,16,20,25]
private noncomputable def pos40 := box273 :: pos38
private noncomputable def neg40 := box273 :: neg3
private noncomputable def mask40 := fullMask 1 box273 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box273 ||| a) eq38
private noncomputable def box274 : List (Fin 29) := [1,3,8,18,22,26,28]
private noncomputable def box275 : List (Fin 29) := [1,4,7,17,22,26,28]
private noncomputable def box276 : List (Fin 29) := [1,8,14,15,19,22,26]
private noncomputable def box277 : List (Fin 29) := [3,7,11,15,18,22,23]
private noncomputable def box278 : List (Fin 29) := [3,7,10,14,19,21,24]
private noncomputable def box279 : List (Fin 29) := [3,4,7,15,22,24,27]
private noncomputable def box280 : List (Fin 29) := [4,7,11,12,17,21,24]
private noncomputable def box281 : List (Fin 29) := [3,6,8,15,17,21,27]
private noncomputable def box282 : List (Fin 29) := [1,6,11,15,19,24,27]
private noncomputable def box283 : List (Fin 29) := [3,4,8,14,20,24,27]
private noncomputable def box284 : List (Fin 29) := [1,7,11,14,20,23,27]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(58,box18),(145,box26),(232,box273),(29,box17),(29,box274),(29,box275),(87,box276),(29,box277),(29,box278),(29,box279),(58,box280),(29,box281),(29,box282),(29,box283),(29,box284)] [(29,box9)] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box285 : List (Fin 29) := [1,3,8,12,18,26,27]
private noncomputable def pos42 := box285 :: pos40
private noncomputable def neg42 := box285 :: neg3
private noncomputable def mask42 : Nat := unionDigits% 29 1 1 mask16 [0,1,13,15,20,25,28] [1,8,9,13,16,20,22] [1,5,9,10,13,18,28] [1,4,11,12,16,21,27] [1,3,8,9,22,23,27] [3,5,7,10,14,22,26] [2,5,9,12,16,20,25] [1,3,8,12,18,26,27]
private theorem cached42 : fullMask 1 box285 ||| mask40 = mask42 := by decide +kernel
private theorem eq42 : fullUnion 1 pos42 = mask42 := (congrArg (fun a => fullMask 1 box285 ||| a) eq40).trans cached42
private noncomputable def box286 : List (Fin 29) := [2,5,11,16,20,23,25]
private noncomputable def box287 : List (Fin 29) := [4,7,10,14,16,20,24]
private noncomputable def box288 : List (Fin 29) := [5,7,10,16,17,21,22]
private noncomputable def box289 : List (Fin 29) := [4,6,9,15,17,22,24]
private noncomputable def box290 : List (Fin 29) := [2,7,13,14,19,22,24]
private noncomputable def box291 : List (Fin 29) := [2,7,11,15,19,21,25]
private noncomputable def box292 : List (Fin 29) := [2,7,13,15,19,21,24]
private noncomputable def box293 : List (Fin 29) := [4,10,11,14,16,21,22]
private noncomputable def box294 : List (Fin 29) := [4,6,11,15,17,21,23]
private noncomputable def box295 : List (Fin 29) := [2,4,9,14,19,22,28]
private noncomputable def box296 : List (Fin 29) := [5,6,11,15,19,21,22]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(87,box20),(87,box26),(203,box285),(58,box286),(29,box17),(58,box287),(29,box288),(58,box289),(29,box290),(58,box291),(29,box292),(29,box293),(29,box294),(29,box295),(29,box296)] [] 203
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box297 : List (Fin 29) := [2,5,12,15,16,21,23]
private noncomputable def pos44 := box297 :: pos42
private noncomputable def neg44 := box297 :: neg3
private noncomputable def mask44 := fullMask 1 box297 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box297 ||| a) eq42
private noncomputable def box298 : List (Fin 29) := [5,7,9,12,14,21,26]
private noncomputable def box299 : List (Fin 29) := [4,5,8,14,17,21,27]
private noncomputable def box300 : List (Fin 29) := [2,5,7,14,21,24,27]
private noncomputable def box301 : List (Fin 29) := [2,8,11,13,18,21,25]
private noncomputable def box302 : List (Fin 29) := [3,7,10,13,17,21,25]
private noncomputable def box303 : List (Fin 29) := [4,7,10,13,16,20,24]
private noncomputable def box304 : List (Fin 29) := [1,8,10,14,19,24,26]
private noncomputable def box305 : List (Fin 29) := [3,6,8,11,19,22,27]
private noncomputable def box306 : List (Fin 29) := [3,6,8,14,18,20,27]
private noncomputable def box307 : List (Fin 29) := [3,4,11,14,20,22,26]
private noncomputable def box308 : List (Fin 29) := [1,4,7,17,20,26,28]
private noncomputable def box309 : List (Fin 29) := [1,7,11,15,21,22,26]
private noncomputable def box310 : List (Fin 29) := [3,5,10,13,18,22,26]
private noncomputable def box311 : List (Fin 29) := [3,7,8,13,19,21,26]
private noncomputable def box312 : List (Fin 29) := [3,5,9,13,17,22,27]
private noncomputable def box313 : List (Fin 29) := [3,7,9,14,17,21,25]
private noncomputable def box314 : List (Fin 29) := [1,7,9,17,20,22,27]
private noncomputable def box315 : List (Fin 29) := [1,7,12,17,20,22,25]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(232,box298),(638,box20),(6583,box18),(8323,box26),(435,box299),(725,box300),(348,box301),(957,box302),(1015,box303),(10701,box297),(6554,box304),(2726,box305),(493,box306),(928,box307),(2813,box308),(1189,box309),(2610,box310),(1218,box311),(435,box312),(2407,box313),(377,box314),(841,box315)] [(3770,box9)] 11774
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box316 : List (Fin 29) := [1,3,12,20,21,24,25]
private noncomputable def pos46 := box316 :: pos44
private noncomputable def neg46 := box316 :: neg3
private noncomputable def mask46 := fullMask 1 box316 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box316 ||| a) eq44
private noncomputable def box317 : List (Fin 29) := [2,3,10,15,18,22,28]
private noncomputable def box318 : List (Fin 29) := [5,7,9,12,14,20,25]
private noncomputable def box319 : List (Fin 29) := [4,6,8,12,16,21,26]
private noncomputable def box320 : List (Fin 29) := [3,7,11,14,18,20,23]
private noncomputable def box321 : List (Fin 29) := [4,7,10,13,15,19,24]
private noncomputable def box322 : List (Fin 29) := [1,7,11,14,17,22,27]
private noncomputable def box323 : List (Fin 29) := [4,7,11,14,15,18,24]
private noncomputable def box324 : List (Fin 29) := [2,7,9,13,19,21,26]
private noncomputable def box325 : List (Fin 29) := [2,5,9,14,18,22,27]
private noncomputable def box326 : List (Fin 29) := [2,5,9,12,19,23,27]
private noncomputable def box327 : List (Fin 29) := [2,4,8,11,19,24,28]
private noncomputable def box328 : List (Fin 29) := [3,7,8,11,18,20,27]
private noncomputable def box329 : List (Fin 29) := [2,5,8,15,18,20,28]
private noncomputable def box330 : List (Fin 29) := [2,5,8,11,20,22,28]
private noncomputable def box331 : List (Fin 29) := [4,6,10,11,16,20,26]
private noncomputable def box332 : List (Fin 29) := [2,5,10,15,19,22,26]
private noncomputable def box333 : List (Fin 29) := [2,5,7,16,18,23,27]
private noncomputable def box334 : List (Fin 29) := [4,7,9,15,17,19,23]
private noncomputable def box335 : List (Fin 29) := [3,7,9,15,16,19,26]
private noncomputable def box336 : List (Fin 29) := [3,6,11,14,16,19,26]
private noncomputable def box337 : List (Fin 29) := [3,8,10,14,16,20,24]
private noncomputable def box338 : List (Fin 29) := [2,8,11,13,16,21,26]
private noncomputable def box339 : List (Fin 29) := [3,8,11,13,16,20,24]
private noncomputable def box340 : List (Fin 29) := [2,4,8,15,19,23,27]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(2465,box317),(8178,box18),(16153,box20),(2059,box318),(30653,box316),(20938,box319),(174,box320),(203,box321),(26390,box322),(8845,box323),(899,box324),(4669,box325),(3393,box326),(33031,box26),(725,box327),(290,box328),(2378,box329),(2291,box330),(2581,box331),(21228,box332),(5191,box333),(6641,box334),(6351,box335),(493,box336),(14413,box337),(4872,box338),(2204,box339),(8932,box340)] [(319,box9)] 57043
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box341 : List (Fin 29) := [1,6,13,15,18,22,25]
private noncomputable def box342 : List (Fin 29) := [1,6,12,16,17,21,26]
private noncomputable def box343 : List (Fin 29) := [6,8,9,11,15,17,22]
private noncomputable def box344 : List (Fin 29) := [3,7,8,10,11,24,28]
private noncomputable def box345 : List (Fin 29) := [0,7,8,14,20,24,28]
private noncomputable def box346 : List (Fin 29) := [0,6,13,17,20,22,27]
private noncomputable def box347 : List (Fin 29) := [3,4,11,16,17,19,26]
private noncomputable def box348 : List (Fin 29) := [2,4,8,13,18,19,28]
private noncomputable def box349 : List (Fin 29) := [3,4,10,13,16,20,27]
private noncomputable def box350 : List (Fin 29) := [3,4,11,14,15,20,27]
private noncomputable def box351 : List (Fin 29) := [0,2,10,19,23,25,28]
private noncomputable def box352 : List (Fin 29) := [2,3,10,12,24,25,26]
private noncomputable def box353 : List (Fin 29) := [2,5,9,12,21,23,25]
private noncomputable def box354 : List (Fin 29) := [2,5,11,12,19,23,25]
private noncomputable def box355 : List (Fin 29) := [2,5,10,12,19,24,25]
private noncomputable def box356 : List (Fin 29) := [1,5,10,15,18,23,27]
private noncomputable def box357 : List (Fin 29) := [1,5,10,14,19,23,27]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(638,box341),(928,box342),(696,box343),(145,box344),(1740,box345),(464,box346),(1073,box347),(319,box348),(638,box349),(464,box350),(232,box351),(116,box352),(1276,box353),(58,box354),(435,box355),(638,box356),(232,box357)] [] 2436
private theorem checked48 : leaf48.checkCount tally 6 376740 mask46 pos46 neg3 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq46 checked48
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg3 := SignCertificate.splitExcludes box316 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg3 := SignCertificate.splitExcludes box297 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg3 := SignCertificate.splitExcludes box285 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg3 := SignCertificate.splitExcludes box273 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg3 := SignCertificate.splitExcludes box264 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg3 := SignCertificate.splitExcludes box245 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg3 := SignCertificate.splitExcludes box229 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg3 := SignCertificate.splitExcludes box212 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos18 neg3 := SignCertificate.splitExcludes box194 (by decide) ok32 ok31
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg3 := SignCertificate.splitExcludes box86 (by decide) ok30 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg3 := SignCertificate.splitExcludes box77 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg3 := SignCertificate.splitExcludes box67 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg3 := SignCertificate.splitExcludes box61 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg3 := SignCertificate.splitExcludes box51 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg3 := SignCertificate.splitExcludes box43 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg3 := SignCertificate.splitExcludes box37 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.splitExcludes box27 (by decide) ok6 ok5
private noncomputable def box358 : List (Fin 29) := [2,4,7,9,13,19,27]
private noncomputable def pos49 := box358 :: pos3
private noncomputable def neg49 := box358 :: neg0
private noncomputable def mask49 := fullMask 1 box358 ||| mask3
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box358 ||| a) eq3
private noncomputable def box359 : List (Fin 29) := [3,6,11,16,18,22,25]
private noncomputable def box360 : List (Fin 29) := [1,9,14,18,21,22,26]
private noncomputable def box361 : List (Fin 29) := [5,6,10,12,18,22,26]
private noncomputable def box362 : List (Fin 29) := [1,10,11,19,22,23,26]
private noncomputable def box363 : List (Fin 29) := [1,9,11,17,21,24,26]
private noncomputable def box364 : List (Fin 29) := [1,6,12,15,21,23,28]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(261,box358),(116,box359),(29,box360),(145,box17),(29,box361),(116,box20),(29,box362),(58,box363),(29,box42),(29,box364)] [] 203
private theorem checked50 : leaf50.checkCount tally 6 376740 mask3 pos3 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos3 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq3 checked50
private noncomputable def box365 : List (Fin 29) := [1,2,5,9,19,26,27]
private noncomputable def pos51 := box365 :: pos49
private noncomputable def neg51 := box365 :: neg0
private noncomputable def mask51 := fullMask 1 box365 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box365 ||| a) eq49
private noncomputable def box366 : List (Fin 29) := [4,6,11,13,18,21,26]
private noncomputable def box367 : List (Fin 29) := [4,7,12,16,18,22,23]
private noncomputable def box368 : List (Fin 29) := [3,7,10,14,15,21,28]
private noncomputable def box369 : List (Fin 29) := [3,6,11,15,18,22,25]
private noncomputable def box370 : List (Fin 29) := [4,7,12,13,17,21,25]
private noncomputable def box371 : List (Fin 29) := [3,6,11,12,17,21,28]
private noncomputable def box372 : List (Fin 29) := [4,8,12,13,17,22,24]
private noncomputable def box373 : List (Fin 29) := [7,11,12,14,18,21,22]
private noncomputable def box374 : List (Fin 29) := [4,10,12,15,18,20,23]
private noncomputable def box375 : List (Fin 29) := [4,7,10,13,17,22,25]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(203,box365),(174,box17),(29,box366),(29,box367),(58,box368),(58,box369),(29,box370),(87,box371),(58,box20),(29,box372),(29,box373),(29,box374),(58,box375)] [(29,box9)] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box376 : List (Fin 29) := [1,2,11,15,20,22,24]
private noncomputable def pos53 := box376 :: pos51
private noncomputable def neg53 := box376 :: neg0
private noncomputable def mask53 := fullMask 1 box376 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box376 ||| a) eq51
private noncomputable def box377 : List (Fin 29) := [4,6,9,12,19,21,27]
private noncomputable def box378 : List (Fin 29) := [3,6,9,13,17,23,27]
private noncomputable def box379 : List (Fin 29) := [6,8,12,16,18,19,23]
private noncomputable def box380 : List (Fin 29) := [3,7,9,15,18,21,26]
private noncomputable def box381 : List (Fin 29) := [4,6,8,16,18,22,26]
private noncomputable def box382 : List (Fin 29) := [4,7,9,13,18,21,26]
private noncomputable def box383 : List (Fin 29) := [3,7,8,14,19,23,26]
private noncomputable def box384 : List (Fin 29) := [4,7,8,13,16,23,27]
private noncomputable def box385 : List (Fin 29) := [4,7,11,14,16,19,27]
private noncomputable def box386 : List (Fin 29) := [3,8,12,14,16,19,27]
private noncomputable def box387 : List (Fin 29) := [4,8,9,12,16,23,26]
private noncomputable def box388 : List (Fin 29) := [3,6,12,14,16,21,27]
private noncomputable def box389 : List (Fin 29) := [4,6,8,12,18,23,27]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(1218,box376),(435,box377),(1218,box20),(116,box378),(174,box379),(406,box380),(116,box381),(203,box382),(435,box383),(116,box384),(58,box385),(116,box386),(58,box387),(174,box388),(203,box389)] [] 1218
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box390 : List (Fin 29) := [1,4,9,15,19,22,23]
private noncomputable def pos55 := box390 :: pos53
private noncomputable def neg55 := box390 :: neg0
private noncomputable def mask55 := fullMask 1 box390 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box390 ||| a) eq53
private noncomputable def box391 : List (Fin 29) := [2,8,12,14,18,21,26]
private noncomputable def box392 : List (Fin 29) := [3,7,11,14,17,20,26]
private noncomputable def box393 : List (Fin 29) := [3,6,12,14,17,21,26]
private noncomputable def box394 : List (Fin 29) := [3,6,8,14,21,23,26]
private noncomputable def box395 : List (Fin 29) := [3,7,11,12,16,24,26]
private noncomputable def box396 : List (Fin 29) := [2,7,11,13,18,24,26]
private noncomputable def box397 : List (Fin 29) := [2,7,11,14,18,21,27]
private noncomputable def box398 : List (Fin 29) := [5,7,8,12,17,24,26]
private noncomputable def box399 : List (Fin 29) := [3,6,8,16,20,21,27]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(232,box390),(203,box20),(58,box391),(29,box392),(29,box393),(29,box394),(29,box395),(58,box19),(58,box396),(58,box397),(29,box398),(87,box399)] [(58,box9)] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box400 : List (Fin 29) := [3,4,6,11,12,19,27]
private noncomputable def pos57 := box400 :: pos55
private noncomputable def neg57 := box400 :: neg0
private noncomputable def mask57 := fullMask 1 box400 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box400 ||| a) eq55
private noncomputable def box401 : List (Fin 29) := [1,9,13,18,21,22,26]
private noncomputable def box402 : List (Fin 29) := [2,7,9,15,18,22,27]
private noncomputable def box403 : List (Fin 29) := [2,7,11,15,18,22,26]
private noncomputable def box404 : List (Fin 29) := [2,7,9,17,21,22,26]
private noncomputable def box405 : List (Fin 29) := [2,9,10,15,19,21,26]
private noncomputable def box406 : List (Fin 29) := [5,7,9,14,17,21,25]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(203,box400),(174,box20),(203,box17),(29,box401),(29,box402),(58,box403),(87,box404),(29,box405),(29,box406)] [] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box407 : List (Fin 29) := [1,3,6,11,18,22,28]
private noncomputable def pos59 := box407 :: pos57
private noncomputable def neg59 := box407 :: neg0
private noncomputable def mask59 : Nat := unionDigits% 29 1 1 seedMask [1,5,7,13,17,21,26] [0,6,9,13,18,23,28] [2,4,7,9,13,19,27] [1,2,5,9,19,26,27] [1,2,11,15,20,22,24] [1,4,9,15,19,22,23] [3,4,6,11,12,19,27] [1,3,6,11,18,22,28]
private theorem cached59 : fullMask 1 box407 ||| mask57 = mask59 := by decide +kernel
private theorem eq59 : fullUnion 1 pos59 = mask59 := (congrArg (fun a => fullMask 1 box407 ||| a) eq57).trans cached59
private noncomputable def box408 : List (Fin 29) := [2,6,10,15,19,23,26]
private noncomputable def box409 : List (Fin 29) := [2,6,10,13,21,24,26]
private noncomputable def box410 : List (Fin 29) := [2,5,9,14,20,24,27]
private noncomputable def box411 : List (Fin 29) := [4,7,10,14,17,20,25]
private noncomputable def box412 : List (Fin 29) := [2,9,13,15,17,20,26]
private noncomputable def box413 : List (Fin 29) := [5,7,9,12,15,21,27]
private noncomputable def box414 : List (Fin 29) := [5,8,9,13,15,21,26]
private noncomputable def box415 : List (Fin 29) := [2,9,12,14,19,21,25]
private noncomputable def box416 : List (Fin 29) := [4,7,9,12,16,23,26]
private noncomputable def box417 : List (Fin 29) := [4,7,10,13,16,22,25]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(87,box408),(87,box409),(232,box18),(58,box410),(261,box17),(493,box407),(58,box411),(29,box412),(87,box20),(116,box413),(145,box414),(58,box415),(58,box416),(87,box417)] [(116,box4),(58,box26)] 406
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box418 : List (Fin 29) := [2,5,8,12,15,20,24]
private noncomputable def pos61 := box418 :: pos59
private noncomputable def neg61 := box418 :: neg0
private noncomputable def mask61 := fullMask 1 box418 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box418 ||| a) eq59
private noncomputable def box419 : List (Fin 29) := [1,9,12,14,18,22,28]
private noncomputable def box420 : List (Fin 29) := [1,7,10,14,22,23,28]
private noncomputable def box421 : List (Fin 29) := [6,9,13,16,17,18,23]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(203,box18),(406,box418),(29,box419),(174,box420),(29,box421)] [] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box422 : List (Fin 29) := [1,8,10,12,14,18,24]
private noncomputable def pos63 := box422 :: pos61
private noncomputable def neg63 := box422 :: neg0
private noncomputable def mask63 := fullMask 1 box422 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box422 ||| a) eq61
private noncomputable def box423 : List (Fin 29) := [2,6,7,16,20,23,28]
private noncomputable def box424 : List (Fin 29) := [3,5,9,15,21,22,26]
private noncomputable def box425 : List (Fin 29) := [4,7,12,13,19,22,23]
private noncomputable def box426 : List (Fin 29) := [3,6,11,13,16,21,27]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(174,box423),(174,box18),(174,box424),(232,box422),(29,box20),(29,box425),(29,box426)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box427 : List (Fin 29) := [3,6,8,9,14,21,23]
private noncomputable def pos65 := box427 :: pos63
private noncomputable def neg65 := box427 :: neg0
private noncomputable def mask65 := fullMask 1 box427 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box427 ||| a) eq63
private noncomputable def box428 : List (Fin 29) := [2,5,12,16,20,22,26]
private noncomputable def box429 : List (Fin 29) := [2,7,12,14,18,21,26]
private noncomputable def box430 : List (Fin 29) := [1,10,12,15,18,24,26]
private noncomputable def box431 : List (Fin 29) := [1,5,13,16,18,24,28]
private noncomputable def box432 : List (Fin 29) := [1,4,13,18,19,24,28]
private noncomputable def box433 : List (Fin 29) := [1,6,13,15,19,24,27]
private noncomputable def box434 : List (Fin 29) := [1,7,11,15,19,22,28]
private noncomputable def box435 : List (Fin 29) := [1,6,13,18,20,24,26]
private noncomputable def box436 : List (Fin 29) := [2,7,11,13,17,22,27]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(116,box428),(145,box18),(232,box427),(87,box20),(58,box429),(29,box430),(58,box431),(29,box432),(29,box433),(29,box434),(29,box17),(29,box435),(29,box436)] [(58,box9)] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box437 : List (Fin 29) := [1,5,8,10,15,21,28]
private noncomputable def pos67 := box437 :: pos65
private noncomputable def neg67 := box437 :: neg0
private noncomputable def mask67 := fullMask 1 box437 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box437 ||| a) eq65
private noncomputable def box438 : List (Fin 29) := [3,5,10,15,18,22,26]
private noncomputable def box439 : List (Fin 29) := [3,7,11,13,20,22,24]
private noncomputable def box440 : List (Fin 29) := [3,7,12,14,17,22,24]
private noncomputable def box441 : List (Fin 29) := [3,7,10,14,18,23,24]
private noncomputable def box442 : List (Fin 29) := [2,6,9,15,19,23,26]
private noncomputable def box443 : List (Fin 29) := [2,7,13,15,16,22,26]
private noncomputable def box444 : List (Fin 29) := [2,6,12,15,18,20,27]
private noncomputable def box445 : List (Fin 29) := [4,6,11,13,18,20,25]
private noncomputable def box446 : List (Fin 29) := [4,6,12,13,16,20,26]
private noncomputable def box447 : List (Fin 29) := [3,6,9,13,20,23,25]
private noncomputable def box448 : List (Fin 29) := [2,4,12,14,20,23,27]
private noncomputable def box449 : List (Fin 29) := [3,7,9,13,17,22,26]
private noncomputable def box450 : List (Fin 29) := [2,7,11,14,17,22,26]
private noncomputable def box451 : List (Fin 29) := [2,7,12,13,18,22,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(29,box438),(580,box18),(812,box437),(29,box439),(406,box440),(29,box441),(232,box17),(261,box442),(58,box443),(116,box444),(116,box107),(58,box445),(58,box446),(174,box447),(116,box448),(145,box449),(29,box450),(116,box451)] [] 812
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box452 : List (Fin 29) := [2,4,9,14,18,21,23]
private noncomputable def pos69 := box452 :: pos67
private noncomputable def neg69 := box452 :: neg0
private noncomputable def mask69 := fullMask 1 box452 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box452 ||| a) eq67
private noncomputable def box453 : List (Fin 29) := [3,7,8,14,16,21,28]
private noncomputable def box454 : List (Fin 29) := [3,7,8,16,17,22,26]
private noncomputable def box455 : List (Fin 29) := [3,7,8,14,18,22,26]
private noncomputable def box456 : List (Fin 29) := [3,6,11,16,18,19,26]
private noncomputable def box457 : List (Fin 29) := [3,6,8,12,20,22,27]
private noncomputable def box458 : List (Fin 29) := [5,6,8,13,17,22,26]
private noncomputable def box459 : List (Fin 29) := [1,8,11,16,19,22,27]
private noncomputable def box460 : List (Fin 29) := [1,7,12,15,20,22,27]
private noncomputable def box461 : List (Fin 29) := [1,7,12,16,19,22,27]
private noncomputable def box462 : List (Fin 29) := [4,7,8,12,16,24,26]
private noncomputable def box463 : List (Fin 29) := [3,6,8,12,17,24,27]
private noncomputable def box464 : List (Fin 29) := [1,7,11,16,20,24,26]
private noncomputable def box465 : List (Fin 29) := [1,8,11,15,19,25,26]
private noncomputable def box466 : List (Fin 29) := [3,6,11,13,15,24,26]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(928,box19),(377,box17),(4843,box20),(29,box453),(29,box454),(899,box455),(116,box456),(6119,box452),(1189,box457),(638,box458),(58,box459),(580,box460),(1479,box461),(58,box462),(638,box463),(1798,box464),(957,box465),(725,box466)] [(1276,box9)] 4872
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box467 : List (Fin 29) := [2,4,6,11,18,23,26]
private noncomputable def pos71 := box467 :: pos69
private noncomputable def neg71 := box467 :: neg0
private noncomputable def mask71 := fullMask 1 box467 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box467 ||| a) eq69
private noncomputable def box468 : List (Fin 29) := [3,9,12,15,16,20,24]
private noncomputable def box469 : List (Fin 29) := [1,8,10,15,21,22,27]
private noncomputable def box470 : List (Fin 29) := [1,7,13,14,20,22,27]
private noncomputable def box471 : List (Fin 29) := [1,8,12,14,19,22,27]
private noncomputable def box472 : List (Fin 29) := [1,7,13,16,19,21,27]
private noncomputable def box473 : List (Fin 29) := [1,9,12,14,20,21,27]
private noncomputable def box474 : List (Fin 29) := [1,8,14,15,18,21,27]
private noncomputable def box475 : List (Fin 29) := [3,5,9,14,17,22,27]
private noncomputable def box476 : List (Fin 29) := [3,5,12,15,20,21,25]
private noncomputable def box477 : List (Fin 29) := [3,9,13,15,19,21,22]
private noncomputable def box478 : List (Fin 29) := [3,7,9,15,18,21,25]
private noncomputable def box479 : List (Fin 29) := [3,5,8,12,19,22,28]
private noncomputable def box480 : List (Fin 29) := [1,8,11,15,18,21,28]
private noncomputable def box481 : List (Fin 29) := [5,7,12,15,17,21,22]
private noncomputable def box482 : List (Fin 29) := [1,8,9,17,19,22,28]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(1943,box20),(2697,box467),(1189,box17),(493,box468),(493,box469),(232,box470),(29,box471),(754,box472),(435,box473),(232,box474),(435,box135),(261,box475),(87,box476),(261,box477),(406,box478),(232,box479),(116,box480),(348,box481),(145,box482)] [(696,box9)] 2436
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box483 : List (Fin 29) := [1,3,11,15,18,21,27]
private noncomputable def pos73 := box483 :: pos71
private noncomputable def neg73 := box483 :: neg0
private noncomputable def mask73 := fullMask 1 box483 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box483 ||| a) eq71
private noncomputable def box484 : List (Fin 29) := [4,6,10,12,16,20,26]
private noncomputable def box485 : List (Fin 29) := [4,6,8,12,16,24,26]
private noncomputable def box486 : List (Fin 29) := [2,7,8,16,19,23,26]
private noncomputable def box487 : List (Fin 29) := [2,7,12,13,19,22,25]
private noncomputable def box488 : List (Fin 29) := [2,6,9,14,20,23,26]
private noncomputable def box489 : List (Fin 29) := [4,7,9,14,17,21,24]
private noncomputable def box490 : List (Fin 29) := [5,7,9,12,17,22,24]
private noncomputable def box491 : List (Fin 29) := [4,7,8,12,18,21,26]
private noncomputable def box492 : List (Fin 29) := [4,7,9,13,16,20,25]
private noncomputable def box493 : List (Fin 29) := [2,6,9,12,19,22,28]
private noncomputable def box494 : List (Fin 29) := [4,5,8,14,19,22,26]
private noncomputable def box495 : List (Fin 29) := [2,6,8,16,21,23,26]
private noncomputable def box496 : List (Fin 29) := [4,7,8,13,17,22,25]
private noncomputable def box497 : List (Fin 29) := [2,6,7,14,20,23,28]
private noncomputable def box498 : List (Fin 29) := [4,7,10,13,17,20,24]
private noncomputable def box499 : List (Fin 29) := [4,7,9,12,18,23,24]
private noncomputable def box500 : List (Fin 29) := [4,6,9,12,18,22,25]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(841,box20),(1218,box483),(58,box484),(203,box485),(377,box17),(232,box486),(145,box487),(377,box488),(29,box489),(174,box490),(58,box491),(58,box492),(348,box493),(203,box494),(87,box495),(58,box496),(29,box497),(116,box498),(203,box287),(116,box499),(116,box500)] [] 1218
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box501 : List (Fin 29) := [1,5,8,13,21,23,26]
private noncomputable def pos75 := box501 :: pos73
private noncomputable def neg75 := box501 :: neg0
private noncomputable def mask75 : Nat := unionDigits% 29 1 1 mask59 [2,5,8,12,15,20,24] [1,8,10,12,14,18,24] [3,6,8,9,14,21,23] [1,5,8,10,15,21,28] [2,4,9,14,18,21,23] [2,4,6,11,18,23,26] [1,3,11,15,18,21,27] [1,5,8,13,21,23,26]
private theorem cached75 : fullMask 1 box501 ||| mask73 = mask75 := by decide +kernel
private theorem eq75 : fullUnion 1 pos75 = mask75 := (congrArg (fun a => fullMask 1 box501 ||| a) eq73).trans cached75
private noncomputable def box502 : List (Fin 29) := [2,6,9,13,17,23,27]
private noncomputable def box503 : List (Fin 29) := [3,7,11,16,19,21,22]
private noncomputable def box504 : List (Fin 29) := [3,7,11,13,16,22,24]
private noncomputable def box505 : List (Fin 29) := [2,7,12,16,18,21,24]
private noncomputable def box506 : List (Fin 29) := [2,7,12,15,18,22,24]
private noncomputable def box507 : List (Fin 29) := [2,6,10,15,16,20,28]
private noncomputable def box508 : List (Fin 29) := [4,7,10,14,19,20,22]
private noncomputable def box509 : List (Fin 29) := [2,4,9,15,20,22,28]
private noncomputable def box510 : List (Fin 29) := [3,6,9,12,16,21,27]
private noncomputable def box511 : List (Fin 29) := [3,6,12,15,18,21,23]
private noncomputable def box512 : List (Fin 29) := [3,6,9,14,17,20,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(145,box18),(58,box17),(145,box20),(29,box502),(203,box501),(29,box503),(29,box504),(29,box505),(87,box506),(29,box507),(29,box508),(29,box509),(29,box510),(58,box511),(58,box512)] [(145,box9)] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box513 : List (Fin 29) := [1,8,14,15,18,20,22]
private noncomputable def pos77 := box513 :: pos75
private noncomputable def neg77 := box513 :: neg0
private noncomputable def mask77 := fullMask 1 box513 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box513 ||| a) eq75
private noncomputable def box514 : List (Fin 29) := [3,4,7,16,20,23,27]
private noncomputable def box515 : List (Fin 29) := [3,4,7,17,21,24,26]
private noncomputable def box516 : List (Fin 29) := [4,6,11,12,18,20,23]
private noncomputable def box517 : List (Fin 29) := [2,7,10,11,19,23,26]
private noncomputable def box518 : List (Fin 29) := [2,5,7,12,19,24,28]
private noncomputable def box519 : List (Fin 29) := [2,4,9,11,21,24,28]
private noncomputable def box520 : List (Fin 29) := [4,7,9,11,16,22,24]
private noncomputable def box521 : List (Fin 29) := [3,7,9,12,15,21,26]
private noncomputable def box522 : List (Fin 29) := [3,6,8,12,16,21,27]
private noncomputable def box523 : List (Fin 29) := [3,6,9,11,16,21,27]
private noncomputable def box524 : List (Fin 29) := [2,7,9,13,17,23,26]
private noncomputable def box525 : List (Fin 29) := [2,6,7,13,20,24,27]
private noncomputable def box526 : List (Fin 29) := [4,6,7,13,17,21,26]
private noncomputable def box527 : List (Fin 29) := [2,7,10,13,19,21,25]
private noncomputable def box528 : List (Fin 29) := [2,4,7,16,19,23,28]
private noncomputable def box529 : List (Fin 29) := [3,5,10,12,16,23,26]
private noncomputable def box530 : List (Fin 29) := [4,7,10,13,16,19,23]
private noncomputable def box531 : List (Fin 29) := [3,6,10,13,16,23,24]
private noncomputable def box532 : List (Fin 29) := [1,6,9,14,21,24,27]
private noncomputable def box533 : List (Fin 29) := [2,6,8,13,21,24,26]
private noncomputable def box534 : List (Fin 29) := [1,6,11,16,21,23,26]
private noncomputable def box535 : List (Fin 29) := [3,6,9,11,19,23,25]
private noncomputable def box536 : List (Fin 29) := [2,6,9,12,22,23,26]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(348,box514),(667,box515),(9309,box18),(580,box17),(8178,box20),(232,box516),(15109,box513),(667,box517),(4727,box518),(3364,box519),(174,box520),(4176,box521),(986,box522),(3248,box523),(1450,box524),(1798,box525),(1189,box526),(87,box527),(1798,box528),(5162,box529),(986,box530),(2987,box531),(2378,box532),(1392,box533),(580,box534),(493,box535),(2784,box536)] [] 18067
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box537 : List (Fin 29) := [1,7,8,17,19,22,27]
private noncomputable def box538 : List (Fin 29) := [1,7,8,16,17,24,27]
private noncomputable def box539 : List (Fin 29) := [1,7,8,14,16,26,27]
private noncomputable def box540 : List (Fin 29) := [2,5,13,16,18,21,24]
private noncomputable def box541 : List (Fin 29) := [0,7,9,17,20,26,27]
private noncomputable def box542 : List (Fin 29) := [0,7,10,14,23,25,27]
private noncomputable def box543 : List (Fin 29) := [0,1,12,20,25,27,28]
private noncomputable def box544 : List (Fin 29) := [4,6,11,12,19,20,21]
private noncomputable def box545 : List (Fin 29) := [3,6,10,12,18,21,23]
private noncomputable def box546 : List (Fin 29) := [4,6,9,12,15,21,23]
private noncomputable def box547 : List (Fin 29) := [3,6,11,12,16,22,23]
private noncomputable def box548 : List (Fin 29) := [3,4,9,15,19,22,25]
private noncomputable def box549 : List (Fin 29) := [1,3,9,16,19,24,28]
private noncomputable def box550 : List (Fin 29) := [1,3,7,17,19,25,28]
private noncomputable def box551 : List (Fin 29) := [3,4,12,14,19,20,25]
private noncomputable def box552 : List (Fin 29) := [3,5,9,15,19,20,24]
private noncomputable def box553 : List (Fin 29) := [3,5,9,14,18,19,25]
private noncomputable def box554 : List (Fin 29) := [0,2,11,18,22,26,28]
private noncomputable def box555 : List (Fin 29) := [4,7,10,12,14,17,24]
private noncomputable def box556 : List (Fin 29) := [2,8,11,13,17,20,24]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(754,box537),(261,box538),(2697,box539),(1421,box540),(290,box541),(1044,box542),(232,box543),(1044,box544),(1218,box545),(2639,box546),(377,box547),(812,box548),(522,box549),(58,box550),(609,box551),(1334,box552),(348,box553),(2291,box554),(2175,box20),(174,box555),(1566,box556)] [] 5278
private theorem checked79 : leaf79.checkCount tally 6 376740 mask77 pos77 neg0 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq77 checked79
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box513 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box501 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box483 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box467 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box452 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box437 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box427 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg0 := SignCertificate.splitExcludes box422 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box418 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box407 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box400 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box390 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box376 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box365 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box358 (by decide) ok51 ok50
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box26 (by decide) ok49 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box21 (by decide) ok3 ok2
private noncomputable def box557 : List (Fin 29) := [1,6,8,14,16,20,23]
private noncomputable def pos80 := box557 :: pos0
private noncomputable def neg80 := box557 :: seedNeg
private noncomputable def mask80 := fullMask 1 box557 ||| mask0
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box557 ||| a) eq0
private noncomputable def box558 : List (Fin 29) := [3,5,12,13,21,23,26]
private noncomputable def box559 : List (Fin 29) := [2,5,9,12,21,25,28]
private noncomputable def box560 : List (Fin 29) := [2,5,10,12,18,27,28]
private noncomputable def box561 : List (Fin 29) := [3,6,10,13,15,24,28]
private noncomputable def box562 : List (Fin 29) := [3,9,10,13,15,21,28]
private noncomputable def box563 : List (Fin 29) := [3,5,10,13,19,21,28]
private noncomputable def box564 : List (Fin 29) := [3,7,10,13,18,22,26]
private noncomputable def box565 : List (Fin 29) := [5,10,11,12,15,22,26]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(203,box18),(319,box557),(58,box558),(58,box559),(29,box560),(29,box561),(29,box562),(29,box563),(58,box564),(29,box565)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask0 pos0 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos0 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq0 checked81
private noncomputable def box566 : List (Fin 29) := [1,5,7,10,14,21,28]
private noncomputable def pos82 := box566 :: pos80
private noncomputable def neg82 := box566 :: seedNeg
private noncomputable def mask82 := fullMask 1 box566 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box566 ||| a) eq80
private noncomputable def box567 : List (Fin 29) := [3,6,9,13,19,24,26]
private noncomputable def box568 : List (Fin 29) := [3,6,10,13,18,23,26]
private noncomputable def box569 : List (Fin 29) := [2,9,12,16,18,22,25]
private noncomputable def box570 : List (Fin 29) := [4,9,12,13,17,20,25]
private noncomputable def box571 : List (Fin 29) := [3,6,11,13,17,24,26]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(203,box18),(319,box566),(58,box567),(116,box17),(29,box564),(87,box568),(87,box569),(29,box570),(29,box571)] [(29,box4),(87,box20)] 203
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box572 : List (Fin 29) := [2,5,7,10,15,18,26]
private noncomputable def pos84 := box572 :: pos82
private noncomputable def neg84 := box572 :: seedNeg
private noncomputable def mask84 := fullMask 1 box572 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box572 ||| a) eq82
private noncomputable def box573 : List (Fin 29) := [4,6,10,13,19,22,25]
private noncomputable def box574 : List (Fin 29) := [1,9,11,13,21,23,28]
private noncomputable def box575 : List (Fin 29) := [1,8,12,14,20,22,28]
private noncomputable def box576 : List (Fin 29) := [1,4,12,20,21,24,28]
private noncomputable def box577 : List (Fin 29) := [3,9,11,13,21,22,24]
private noncomputable def box578 : List (Fin 29) := [1,3,13,21,23,25,28]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(116,box18),(348,box572),(145,box17),(58,box573),(29,box574),(58,box575),(29,box576),(29,box577),(29,box578)] [] 203
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box579 : List (Fin 29) := [0,8,12,14,15,22,27]
private noncomputable def pos86 := box579 :: pos84
private noncomputable def neg86 := box579 :: seedNeg
private noncomputable def mask86 := fullMask 1 box579 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box579 ||| a) eq84
private noncomputable def box580 : List (Fin 29) := [2,5,7,10,18,21,24]
private noncomputable def pos87 := box580 :: pos84
private noncomputable def neg87 := box580 :: neg86
private noncomputable def mask87 := fullMask 1 box580 ||| mask84
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box580 ||| a) eq84
private noncomputable def box581 : List (Fin 29) := [3,6,11,15,16,23,26]
private noncomputable def box582 : List (Fin 29) := [4,7,9,15,18,20,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(203,box18),(348,box580),(58,box581),(232,box579),(29,box582)] [(29,box4)] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask84 pos84 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos84 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq84 checked88
private noncomputable def box583 : List (Fin 29) := [1,2,5,11,17,26,28]
private noncomputable def pos89 := box583 :: pos87
private noncomputable def neg89 := box583 :: neg86
private noncomputable def mask89 := fullMask 1 box583 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box583 ||| a) eq87
private noncomputable def box584 : List (Fin 29) := [3,6,10,13,21,23,25]
private noncomputable def box585 : List (Fin 29) := [4,8,11,15,19,21,23]
private noncomputable def box586 : List (Fin 29) := [3,7,9,15,19,22,25]
private noncomputable def box587 : List (Fin 29) := [4,7,9,15,18,21,25]
private noncomputable def box588 : List (Fin 29) := [3,6,10,13,18,21,27]
private noncomputable def box589 : List (Fin 29) := [4,8,12,14,17,20,24]
private noncomputable def box590 : List (Fin 29) := [4,7,13,14,19,20,24]
private noncomputable def box591 : List (Fin 29) := [3,6,9,12,19,22,27]
private noncomputable def box592 : List (Fin 29) := [4,6,10,17,18,23,24]
private noncomputable def box593 : List (Fin 29) := [4,6,9,13,19,23,25]
private noncomputable def box594 : List (Fin 29) := [6,7,10,16,18,20,24]
private noncomputable def box595 : List (Fin 29) := [6,9,10,15,19,20,23]
private noncomputable def box596 : List (Fin 29) := [4,6,10,15,18,21,25]
private noncomputable def box597 : List (Fin 29) := [4,7,10,13,18,21,25]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(435,box17),(812,box583),(145,box584),(58,box585),(232,box586),(58,box587),(377,box579),(174,box588),(116,box589),(174,box590),(261,box591),(29,box592),(29,box593),(58,box594),(58,box595),(58,box596),(290,box597)] [] 812
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box598 : List (Fin 29) := [1,4,7,16,19,21,25]
private noncomputable def pos91 := box598 :: pos89
private noncomputable def neg91 := box598 :: neg86
private noncomputable def mask91 := fullMask 1 box598 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box598 ||| a) eq89
private noncomputable def box599 : List (Fin 29) := [2,6,10,17,19,22,26]
private noncomputable def box600 : List (Fin 29) := [2,8,10,13,19,20,28]
private noncomputable def box601 : List (Fin 29) := [3,5,11,13,18,24,26]
private noncomputable def box602 : List (Fin 29) := [3,6,9,11,18,23,28]
private noncomputable def box603 : List (Fin 29) := [3,6,10,11,17,23,28]
private noncomputable def box604 : List (Fin 29) := [5,9,10,13,18,20,24]
private noncomputable def box605 : List (Fin 29) := [2,6,10,12,17,24,28]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(29,box599),(290,box598),(203,box579),(29,box600),(87,box601),(58,box602),(58,box603),(29,box604),(58,box605)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box606 : List (Fin 29) := [1,8,9,12,14,17,24]
private noncomputable def pos93 := box606 :: pos91
private noncomputable def neg93 := box606 :: neg86
private noncomputable def mask93 : Nat := unionDigits% 29 1 1 seedMask [0,5,10,13,17,25,28] [1,6,8,14,16,20,23] [1,5,7,10,14,21,28] [2,5,7,10,15,18,26] [2,5,7,10,18,21,24] [1,2,5,11,17,26,28] [1,4,7,16,19,21,25] [1,8,9,12,14,17,24]
private theorem cached93 : fullMask 1 box606 ||| mask91 = mask93 := by decide +kernel
private theorem eq93 : fullUnion 1 pos93 = mask93 := (congrArg (fun a => fullMask 1 box606 ||| a) eq91).trans cached93
private noncomputable def box607 : List (Fin 29) := [3,6,7,12,21,23,28]
private noncomputable def box608 : List (Fin 29) := [3,5,7,16,21,22,28]
private noncomputable def box609 : List (Fin 29) := [2,6,10,16,20,22,26]
private noncomputable def box610 : List (Fin 29) := [2,5,12,16,19,23,26]
private noncomputable def box611 : List (Fin 29) := [4,5,7,14,20,22,28]
private noncomputable def box612 : List (Fin 29) := [3,5,11,15,19,21,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(174,box18),(232,box606),(87,box607),(87,box608),(58,box609),(58,box610),(58,box408),(29,box579),(29,box611),(29,box612)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box613 : List (Fin 29) := [2,4,5,10,17,23,26]
private noncomputable def pos95 := box613 :: pos93
private noncomputable def neg95 := box613 :: neg86
private noncomputable def mask95 := fullMask 1 box613 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box613 ||| a) eq93
private noncomputable def box614 : List (Fin 29) := [5,6,9,12,18,23,25]
private noncomputable def box615 : List (Fin 29) := [3,7,8,13,20,21,27]
private noncomputable def box616 : List (Fin 29) := [1,9,13,16,19,20,28]
private noncomputable def box617 : List (Fin 29) := [3,7,9,16,20,21,25]
private noncomputable def box618 : List (Fin 29) := [1,7,11,13,19,24,28]
private noncomputable def box619 : List (Fin 29) := [3,6,11,15,18,21,25]
private noncomputable def box620 : List (Fin 29) := [1,6,11,18,19,22,28]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(203,box613),(174,box579),(29,box614),(29,box615),(58,box616),(87,box617),(29,box17),(87,box618),(87,box619),(58,box620)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box621 : List (Fin 29) := [2,5,9,13,16,21,23]
private noncomputable def pos97 := box621 :: pos95
private noncomputable def neg97 := box621 :: neg86
private noncomputable def mask97 := fullMask 1 box621 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box621 ||| a) eq95
private noncomputable def box622 : List (Fin 29) := [2,6,8,11,20,26,28]
private noncomputable def box623 : List (Fin 29) := [1,6,12,18,20,25,26]
private noncomputable def box624 : List (Fin 29) := [1,6,7,18,22,26,28]
private noncomputable def box625 : List (Fin 29) := [4,7,8,12,19,22,26]
private noncomputable def box626 : List (Fin 29) := [3,6,8,15,18,23,26]
private noncomputable def box627 : List (Fin 29) := [3,7,8,13,18,24,26]
private noncomputable def box628 : List (Fin 29) := [1,7,11,15,23,24,26]
private noncomputable def box629 : List (Fin 29) := [1,7,11,17,20,24,26]
private noncomputable def box630 : List (Fin 29) := [1,7,10,14,19,24,28]
private noncomputable def box631 : List (Fin 29) := [3,6,10,15,18,20,26]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(29,box622),(116,box623),(522,box18),(899,box621),(319,box579),(145,box624),(87,box625),(145,box626),(29,box627),(29,box628),(116,box629),(203,box630),(116,box631)] [(232,box9)] 609
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box632 : List (Fin 29) := [1,2,9,14,16,22,28]
private noncomputable def pos99 := box632 :: pos97
private noncomputable def neg99 := box632 :: neg86
private noncomputable def mask99 := fullMask 1 box632 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box632 ||| a) eq97
private noncomputable def box633 : List (Fin 29) := [3,5,7,19,21,24,26]
private noncomputable def box634 : List (Fin 29) := [5,6,10,12,15,23,26]
private noncomputable def box635 : List (Fin 29) := [3,7,10,12,18,21,26]
private noncomputable def box636 : List (Fin 29) := [5,6,10,12,18,20,26]
private noncomputable def box637 : List (Fin 29) := [3,5,10,13,19,23,26]
private noncomputable def box638 : List (Fin 29) := [3,6,7,13,19,24,27]
private noncomputable def box639 : List (Fin 29) := [5,7,11,14,18,20,23]
private noncomputable def box640 : List (Fin 29) := [3,5,8,13,19,23,27]
private noncomputable def box641 : List (Fin 29) := [5,6,8,12,20,24,25]
private noncomputable def box642 : List (Fin 29) := [4,6,10,15,19,21,24]
private noncomputable def box643 : List (Fin 29) := [4,6,10,13,18,21,25]
private noncomputable def box644 : List (Fin 29) := [4,6,8,13,20,23,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(232,box18),(406,box632),(87,box234),(29,box633),(87,box17),(29,box634),(87,box579),(174,box635),(58,box636),(29,box637),(29,box638),(87,box141),(87,box639),(58,box640),(58,box641),(29,box642),(87,box643),(29,box644)] [] 406
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box645 : List (Fin 29) := [4,5,7,9,11,20,25]
private noncomputable def pos101 := box645 :: pos99
private noncomputable def neg101 := box645 :: neg86
private noncomputable def mask101 := fullMask 1 box645 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box645 ||| a) eq99
private noncomputable def box646 : List (Fin 29) := [1,6,10,16,21,23,27]
private noncomputable def box647 : List (Fin 29) := [3,6,10,14,17,21,26]
private noncomputable def box648 : List (Fin 29) := [2,10,13,16,19,22,23]
private noncomputable def box649 : List (Fin 29) := [2,9,14,16,17,19,26]
private noncomputable def box650 : List (Fin 29) := [2,8,13,17,18,19,26]
private noncomputable def box651 : List (Fin 29) := [3,6,10,15,19,23,24]
private noncomputable def box652 : List (Fin 29) := [1,3,13,17,23,24,28]
private noncomputable def box653 : List (Fin 29) := [1,6,10,15,18,24,28]
private noncomputable def box654 : List (Fin 29) := [2,6,9,16,18,22,27]
private noncomputable def box655 : List (Fin 29) := [1,5,10,17,19,24,28]
private noncomputable def box656 : List (Fin 29) := [1,3,14,18,21,24,28]
private noncomputable def box657 : List (Fin 29) := [2,6,10,15,18,23,26]
private noncomputable def box658 : List (Fin 29) := [1,3,13,19,21,24,28]
private noncomputable def box659 : List (Fin 29) := [3,9,10,13,18,19,26]
private noncomputable def box660 : List (Fin 29) := [2,6,10,13,18,21,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(58,box646),(58,box19),(261,box18),(203,box17),(2117,box579),(493,box647),(2378,box645),(377,box648),(29,box649),(261,box114),(319,box650),(58,box651),(754,box652),(522,box104),(58,box653),(145,box654),(261,box655),(783,box656),(928,box657),(464,box658),(87,box659),(319,box660)] [] 2639
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box661 : List (Fin 29) := [3,5,6,9,19,22,24]
private noncomputable def pos103 := box661 :: pos101
private noncomputable def neg103 := box661 :: neg86
private noncomputable def mask103 := fullMask 1 box661 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box661 ||| a) eq101
private noncomputable def box662 : List (Fin 29) := [2,4,12,16,21,23,26]
private noncomputable def box663 : List (Fin 29) := [2,8,10,14,18,21,26]
private noncomputable def box664 : List (Fin 29) := [2,9,10,13,20,21,26]
private noncomputable def box665 : List (Fin 29) := [2,7,13,16,17,20,26]
private noncomputable def box666 : List (Fin 29) := [1,4,13,16,18,25,28]
private noncomputable def box667 : List (Fin 29) := [1,10,12,16,19,21,26]
private noncomputable def box668 : List (Fin 29) := [1,7,11,17,18,21,28]
private noncomputable def box669 : List (Fin 29) := [2,4,11,15,17,23,28]
private noncomputable def box670 : List (Fin 29) := [1,4,11,15,20,25,28]
private noncomputable def box671 : List (Fin 29) := [2,7,11,16,17,21,26]
private noncomputable def box672 : List (Fin 29) := [1,7,11,13,18,23,28]
private noncomputable def box673 : List (Fin 29) := [2,7,10,13,18,20,28]
private noncomputable def box674 : List (Fin 29) := [4,7,10,13,17,20,25]
private noncomputable def box675 : List (Fin 29) := [1,7,10,13,18,24,28]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(29,box662),(609,box661),(145,box18),(464,box579),(145,box663),(58,box664),(58,box665),(203,box666),(116,box667),(58,box668),(58,box669),(87,box670),(203,box671),(58,box672),(58,box673),(87,box674),(87,box675)] [] 609
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box676 : List (Fin 29) := [0,1,5,19,23,26,28]
private noncomputable def pos105 := box676 :: pos103
private noncomputable def neg105 := box676 :: neg86
private noncomputable def mask105 := fullMask 1 box676 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box676 ||| a) eq103
private noncomputable def box677 : List (Fin 29) := [4,6,9,15,17,21,25]
private noncomputable def box678 : List (Fin 29) := [2,6,11,13,17,22,27]
private noncomputable def box679 : List (Fin 29) := [2,7,10,14,17,21,27]
private noncomputable def box680 : List (Fin 29) := [4,8,10,14,16,20,24]
private noncomputable def box681 : List (Fin 29) := [3,5,11,14,18,21,26]
private noncomputable def box682 : List (Fin 29) := [2,6,10,15,18,22,26]
private noncomputable def box683 : List (Fin 29) := [3,6,9,13,18,20,27]
private noncomputable def box684 : List (Fin 29) := [3,7,11,13,18,20,25]
private noncomputable def box685 : List (Fin 29) := [2,6,9,12,20,23,27]
private noncomputable def box686 : List (Fin 29) := [2,5,11,14,17,23,27]
private noncomputable def box687 : List (Fin 29) := [2,5,10,14,18,23,27]
private noncomputable def box688 : List (Fin 29) := [3,9,10,13,17,20,25]
private noncomputable def box689 : List (Fin 29) := [5,6,10,14,17,21,24]
private noncomputable def box690 : List (Fin 29) := [4,8,10,15,17,20,23]
private noncomputable def box691 : List (Fin 29) := [3,9,10,14,17,21,24]
private noncomputable def box692 : List (Fin 29) := [3,8,11,13,16,21,25]
private noncomputable def box693 : List (Fin 29) := [5,7,10,13,16,21,24]
private noncomputable def box694 : List (Fin 29) := [4,7,11,13,16,21,24]
private noncomputable def box695 : List (Fin 29) := [2,6,12,16,18,22,25]
private noncomputable def box696 : List (Fin 29) := [2,8,11,15,18,21,25]
private noncomputable def box697 : List (Fin 29) := [2,8,12,14,18,21,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(23403,box676),(3393,box677),(3161,box678),(7685,box579),(1044,box679),(4466,box680),(203,box681),(1798,box682),(7105,box683),(5220,box135),(3335,box684),(203,box685),(1682,box686),(2059,box687),(4089,box688),(2204,box689),(3277,box690),(2929,box691),(58,box692),(1537,box693),(11803,box694),(5075,box695),(4089,box269),(2697,box696),(667,box697)] [(7685,box9),(464,box20)] 22939
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box698 : List (Fin 29) := [3,7,9,11,14,18,23]
private noncomputable def pos107 := box698 :: pos105
private noncomputable def neg107 := box698 :: neg86
private noncomputable def mask107 := fullMask 1 box698 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box698 ||| a) eq105
private noncomputable def box699 : List (Fin 29) := [1,6,8,13,21,25,28]
private noncomputable def box700 : List (Fin 29) := [1,6,8,16,21,25,27]
private noncomputable def box701 : List (Fin 29) := [1,5,10,17,21,22,28]
private noncomputable def box702 : List (Fin 29) := [1,5,13,16,20,25,26]
private noncomputable def box703 : List (Fin 29) := [4,5,8,13,19,23,26]
private noncomputable def box704 : List (Fin 29) := [2,5,8,15,21,25,26]
private noncomputable def box705 : List (Fin 29) := [2,5,8,13,17,25,28]
private noncomputable def box706 : List (Fin 29) := [2,4,8,13,20,24,28]
private noncomputable def box707 : List (Fin 29) := [1,6,10,15,19,22,28]
private noncomputable def box708 : List (Fin 29) := [1,6,10,17,20,24,26]
private noncomputable def box709 : List (Fin 29) := [3,6,10,15,17,21,25]
private noncomputable def box710 : List (Fin 29) := [2,6,10,16,19,21,26]
private noncomputable def box711 : List (Fin 29) := [4,6,10,12,16,21,26]
private noncomputable def box712 : List (Fin 29) := [2,5,13,16,20,22,25]
private noncomputable def box713 : List (Fin 29) := [2,5,6,15,22,24,28]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(58,box699),(29,box700),(232,box19),(1421,box698),(29,box17),(522,box579),(464,box701),(464,box702),(145,box703),(29,box704),(29,box705),(580,box706),(638,box18),(145,box707),(261,box708),(29,box709),(493,box710),(29,box711),(145,box712),(145,box713)] [] 1421
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box714 : List (Fin 29) := [2,5,9,13,18,21,25]
private noncomputable def pos109 := box714 :: pos107
private noncomputable def neg109 := box714 :: neg86
private noncomputable def mask109 : Nat := unionDigits% 29 1 1 mask93 [2,4,5,10,17,23,26] [2,5,9,13,16,21,23] [1,2,9,14,16,22,28] [4,5,7,9,11,20,25] [3,5,6,9,19,22,24] [0,1,5,19,23,26,28] [3,7,9,11,14,18,23] [2,5,9,13,18,21,25]
private theorem cached109 : fullMask 1 box714 ||| mask107 = mask109 := by decide +kernel
private theorem eq109 : fullUnion 1 pos109 = mask109 := (congrArg (fun a => fullMask 1 box714 ||| a) eq107).trans cached109
private noncomputable def box715 : List (Fin 29) := [3,7,10,13,18,19,26]
private noncomputable def box716 : List (Fin 29) := [1,4,10,16,20,23,28]
private noncomputable def box717 : List (Fin 29) := [1,6,10,16,21,23,26]
private noncomputable def box718 : List (Fin 29) := [3,6,11,14,17,23,24]
private noncomputable def box719 : List (Fin 29) := [1,6,11,15,19,24,26]
private noncomputable def box720 : List (Fin 29) := [3,6,7,11,17,24,28]
private noncomputable def box721 : List (Fin 29) := [3,7,10,15,19,20,24]
private noncomputable def box722 : List (Fin 29) := [3,5,7,16,20,23,26]
private noncomputable def box723 : List (Fin 29) := [1,6,12,17,19,22,26]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(29,box17),(29,box715),(203,box714),(29,box167),(145,box579),(116,box716),(58,box18),(29,box717),(29,box718),(29,box719),(87,box720),(29,box721),(29,box722),(29,box723)] [(29,box9)] 203
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box724 : List (Fin 29) := [2,5,11,16,18,20,24]
private noncomputable def pos111 := box724 :: pos109
private noncomputable def neg111 := box724 :: neg86
private noncomputable def mask111 := fullMask 1 box724 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box724 ||| a) eq109
private noncomputable def box725 : List (Fin 29) := [3,5,8,13,16,21,28]
private noncomputable def box726 : List (Fin 29) := [1,4,9,14,20,24,28]
private noncomputable def box727 : List (Fin 29) := [1,4,8,15,19,25,28]
private noncomputable def box728 : List (Fin 29) := [3,6,9,12,17,22,26]
private noncomputable def box729 : List (Fin 29) := [1,6,10,13,17,23,28]
private noncomputable def box730 : List (Fin 29) := [2,4,7,14,19,23,28]
private noncomputable def box731 : List (Fin 29) := [4,7,10,13,17,21,23]
private noncomputable def box732 : List (Fin 29) := [2,4,7,10,21,26,28]
private noncomputable def box733 : List (Fin 29) := [1,6,10,13,21,24,26]
private noncomputable def box734 : List (Fin 29) := [1,3,7,17,21,26,28]
private noncomputable def box735 : List (Fin 29) := [3,6,9,13,18,23,25]
private noncomputable def box736 : List (Fin 29) := [3,7,9,13,20,21,25]
private noncomputable def box737 : List (Fin 29) := [1,6,9,14,21,25,26]
private noncomputable def box738 : List (Fin 29) := [2,5,9,10,21,23,28]
private noncomputable def box739 : List (Fin 29) := [4,7,9,10,19,21,26]
private noncomputable def box740 : List (Fin 29) := [3,7,9,10,19,23,26]
private noncomputable def box741 : List (Fin 29) := [1,3,9,16,20,25,28]
private noncomputable def box742 : List (Fin 29) := [3,7,9,10,16,21,28]
private noncomputable def box743 : List (Fin 29) := [1,6,10,16,19,23,26]
private noncomputable def box744 : List (Fin 29) := [5,6,9,12,17,21,25]
private noncomputable def box745 : List (Fin 29) := [3,5,7,12,18,22,28]
private noncomputable def box746 : List (Fin 29) := [1,5,7,16,19,25,28]
private noncomputable def box747 : List (Fin 29) := [3,6,7,13,19,23,26]
private noncomputable def box748 : List (Fin 29) := [3,5,10,13,17,22,26]
private noncomputable def box749 : List (Fin 29) := [3,7,10,13,15,20,26]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(7685,box724),(58,box725),(754,box726),(2407,box727),(1653,box728),(2465,box18),(7685,box579),(1479,box729),(1305,box730),(1769,box731),(522,box732),(1711,box733),(1566,box734),(2262,box735),(1363,box736),(406,box737),(638,box738),(928,box739),(667,box740),(290,box741),(580,box742),(1189,box743),(609,box744),(203,box745),(348,box746),(841,box747),(609,box748),(58,box749)] [] 10150
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box750 : List (Fin 29) := [1,7,10,12,20,22,26]
private noncomputable def box751 : List (Fin 29) := [1,7,11,13,16,20,28]
private noncomputable def box752 : List (Fin 29) := [2,6,10,13,21,23,24]
private noncomputable def box753 : List (Fin 29) := [0,7,9,18,19,24,28]
private noncomputable def box754 : List (Fin 29) := [6,8,9,12,17,20,21]
private noncomputable def box755 : List (Fin 29) := [2,3,8,16,19,23,27]
private noncomputable def box756 : List (Fin 29) := [2,8,13,15,18,21,22]
private noncomputable def box757 : List (Fin 29) := [2,3,13,15,19,23,26]
private noncomputable def box758 : List (Fin 29) := [4,5,11,14,16,20,25]
private noncomputable def box759 : List (Fin 29) := [4,5,9,11,18,23,25]
private noncomputable def box760 : List (Fin 29) := [5,8,9,12,14,18,25]
private noncomputable def box761 : List (Fin 29) := [5,6,11,12,16,18,24]
private noncomputable def box762 : List (Fin 29) := [4,6,9,14,16,18,25]
private noncomputable def box763 : List (Fin 29) := [1,3,10,17,18,23,28]
private noncomputable def box764 : List (Fin 29) := [1,3,10,18,21,24,26]
private noncomputable def box765 : List (Fin 29) := [1,4,9,17,20,24,26]
private noncomputable def box766 : List (Fin 29) := [1,3,6,18,21,24,28]
private noncomputable def box767 : List (Fin 29) := [4,5,7,9,20,21,28]
private noncomputable def box768 : List (Fin 29) := [2,5,7,14,16,22,28]
private noncomputable def box769 : List (Fin 29) := [2,5,7,17,19,23,26]
private noncomputable def box770 : List (Fin 29) := [2,5,7,10,17,24,28]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(29725,box750),(28768,box751),(37381,box752),(7337,box753),(17719,box754),(7337,box755),(3277,box756),(35931,box757),(3712,box758),(10672,box759),(51243,box579),(3219,box760),(3451,box761),(46777,box18),(40977,box762),(7685,box763),(24534,box764),(8816,box765),(5829,box766),(16617,box767),(21112,box768),(6351,box769),(18009,box770)] [] 105357
private theorem checked113 : leaf113.checkCount tally 6 376740 mask111 pos111 neg86 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq111 checked113
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg86 := SignCertificate.splitExcludes box724 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg86 := SignCertificate.splitExcludes box714 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg86 := SignCertificate.splitExcludes box698 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg86 := SignCertificate.splitExcludes box676 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg86 := SignCertificate.splitExcludes box661 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg86 := SignCertificate.splitExcludes box645 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg86 := SignCertificate.splitExcludes box632 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg86 := SignCertificate.splitExcludes box621 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg86 := SignCertificate.splitExcludes box613 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg86 := SignCertificate.splitExcludes box606 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg86 := SignCertificate.splitExcludes box598 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg86 := SignCertificate.splitExcludes box583 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.splitExcludes box580 (by decide) ok89 ok88
private noncomputable def box771 : List (Fin 29) := [2,5,9,13,15,21,22]
private noncomputable def pos114 := box771 :: pos86
private noncomputable def neg114 := box771 :: seedNeg
private noncomputable def mask114 := fullMask 1 box771 ||| mask86
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box771 ||| a) eq86
private noncomputable def box772 : List (Fin 29) := [1,7,10,15,18,24,28]
private noncomputable def box773 : List (Fin 29) := [3,6,8,14,18,25,26]
private noncomputable def box774 : List (Fin 29) := [1,7,8,15,20,26,28]
private noncomputable def box775 : List (Fin 29) := [3,6,10,12,18,23,26]
private noncomputable def box776 : List (Fin 29) := [3,7,10,12,17,23,26]
private noncomputable def box777 : List (Fin 29) := [4,7,8,12,18,24,26]
private noncomputable def box778 : List (Fin 29) := [1,6,12,14,19,24,28]
private noncomputable def box779 : List (Fin 29) := [1,6,11,14,20,24,28]
private noncomputable def box780 : List (Fin 29) := [1,7,11,14,17,26,28]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(29,box772),(174,box18),(290,box771),(29,box773),(58,box17),(87,box774),(58,box775),(29,box776),(29,box19),(29,box777),(29,box778),(29,box779),(29,box780)] [(58,box9)] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask86 pos86 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos86 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq86 checked115
private noncomputable def box781 : List (Fin 29) := [1,3,10,15,17,20,22]
private noncomputable def pos116 := box781 :: pos114
private noncomputable def neg116 := box781 :: seedNeg
private noncomputable def mask116 := fullMask 1 box781 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box781 ||| a) eq114
private noncomputable def box782 : List (Fin 29) := [2,6,9,13,17,24,28]
private noncomputable def box783 : List (Fin 29) := [4,7,10,12,17,23,25]
private noncomputable def box784 : List (Fin 29) := [4,6,9,14,16,23,26]
private noncomputable def box785 : List (Fin 29) := [4,8,9,14,16,21,26]
private noncomputable def box786 : List (Fin 29) := [5,7,9,13,16,23,25]
private noncomputable def box787 : List (Fin 29) := [2,5,8,14,19,24,28]
private noncomputable def box788 : List (Fin 29) := [2,5,7,14,19,26,28]
private noncomputable def box789 : List (Fin 29) := [6,7,8,12,14,24,28]
private noncomputable def box790 : List (Fin 29) := [2,6,7,12,20,26,28]
private noncomputable def box791 : List (Fin 29) := [2,7,8,12,17,26,28]
private noncomputable def box792 : List (Fin 29) := [2,7,10,12,21,24,26]
private noncomputable def box793 : List (Fin 29) := [2,7,9,14,20,23,26]
private noncomputable def box794 : List (Fin 29) := [2,9,11,14,18,21,26]
private noncomputable def box795 : List (Fin 29) := [5,8,11,13,14,22,26]
private noncomputable def box796 : List (Fin 29) := [2,5,9,13,19,23,28]
private noncomputable def box797 : List (Fin 29) := [2,5,9,12,20,24,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(1189,box782),(493,box234),(4901,box18),(8381,box781),(116,box783),(116,box784),(1421,box785),(2697,box786),(1102,box787),(203,box788),(1653,box789),(1450,box790),(725,box791),(87,box792),(783,box793),(116,box794),(2320,box795),(1015,box796),(377,box797),(2813,box19)] [] 7714
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box798 : List (Fin 29) := [1,3,5,12,18,22,28]
private noncomputable def pos118 := box798 :: pos116
private noncomputable def neg118 := box798 :: seedNeg
private noncomputable def mask118 : Nat := unionDigits% 29 1 1 seedMask [0,5,10,13,17,25,28] [1,6,8,14,16,20,23] [1,5,7,10,14,21,28] [2,5,7,10,15,18,26] [0,8,12,14,15,22,27] [2,5,9,13,15,21,22] [1,3,10,15,17,20,22] [1,3,5,12,18,22,28]
private theorem cached118 : fullMask 1 box798 ||| mask116 = mask118 := by decide +kernel
private theorem eq118 : fullUnion 1 pos118 = mask118 := (congrArg (fun a => fullMask 1 box798 ||| a) eq116).trans cached118
private noncomputable def box799 : List (Fin 29) := [2,6,9,13,20,23,27]
private noncomputable def box800 : List (Fin 29) := [2,7,11,15,19,21,26]
private noncomputable def box801 : List (Fin 29) := [4,7,9,15,17,21,25]
private noncomputable def box802 : List (Fin 29) := [2,9,10,14,17,23,26]
private noncomputable def box803 : List (Fin 29) := [2,7,10,13,18,24,26]
private noncomputable def box804 : List (Fin 29) := [4,7,10,13,17,21,25]
private noncomputable def box805 : List (Fin 29) := [6,8,10,13,15,20,26]
private noncomputable def box806 : List (Fin 29) := [6,8,9,13,16,20,26]
private noncomputable def box807 : List (Fin 29) := [5,6,11,13,15,21,27]
private noncomputable def box808 : List (Fin 29) := [5,6,10,13,15,24,26]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(58,box799),(116,box18),(203,box798),(145,box17),(58,box800),(58,box801),(58,box802),(29,box803),(29,box804),(29,box805),(29,box806),(29,box83),(29,box807),(29,box808)] [(58,box9)] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box809 : List (Fin 29) := [2,7,10,12,13,16,23]
private noncomputable def pos120 := box809 :: pos118
private noncomputable def neg120 := box809 :: seedNeg
private noncomputable def mask120 := fullMask 1 box809 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box809 ||| a) eq118
private noncomputable def box810 : List (Fin 29) := [1,6,14,15,20,23,27]
private noncomputable def box811 : List (Fin 29) := [1,6,14,17,20,22,27]
private noncomputable def box812 : List (Fin 29) := [3,5,11,14,16,21,28]
private noncomputable def box813 : List (Fin 29) := [4,5,11,13,15,22,28]
private noncomputable def box814 : List (Fin 29) := [1,5,8,20,22,24,28]
private noncomputable def box815 : List (Fin 29) := [1,5,9,14,21,26,28]
private noncomputable def box816 : List (Fin 29) := [1,5,8,15,22,26,28]
private noncomputable def box817 : List (Fin 29) := [1,9,14,19,20,22,25]
private noncomputable def box818 : List (Fin 29) := [1,9,15,18,20,22,25]
private noncomputable def box819 : List (Fin 29) := [3,6,9,13,18,20,28]
private noncomputable def box820 : List (Fin 29) := [3,6,9,15,18,21,26]
private noncomputable def box821 : List (Fin 29) := [3,6,9,14,21,22,25]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box810),(174,box811),(1479,box18),(87,box812),(87,box813),(1885,box809),(1044,box814),(145,box815),(174,box816),(29,box817),(29,box818),(145,box17),(29,box819),(1305,box820),(87,box821)] [] 1624
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box822 : List (Fin 29) := [0,9,12,17,21,22,23]
private noncomputable def pos122 := box822 :: pos120
private noncomputable def neg122 := box822 :: seedNeg
private noncomputable def mask122 := fullMask 1 box822 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box822 ||| a) eq120
private noncomputable def box823 : List (Fin 29) := [1,3,6,14,18,24,26]
private noncomputable def pos123 := box823 :: pos120
private noncomputable def neg123 := box823 :: neg122
private noncomputable def mask123 := fullMask 1 box823 ||| mask120
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box823 ||| a) eq120
private noncomputable def box824 : List (Fin 29) := [2,5,9,14,20,23,27]
private noncomputable def box825 : List (Fin 29) := [2,8,10,13,16,22,28]
private noncomputable def box826 : List (Fin 29) := [5,7,11,13,16,20,25]
private noncomputable def box827 : List (Fin 29) := [5,7,9,12,16,20,27]
private noncomputable def box828 : List (Fin 29) := [2,7,11,13,19,21,27]
private noncomputable def box829 : List (Fin 29) := [5,8,10,11,16,19,28]
private noncomputable def box830 : List (Fin 29) := [4,7,10,11,15,21,28]
private noncomputable def box831 : List (Fin 29) := [5,7,8,11,19,20,28]
private noncomputable def box832 : List (Fin 29) := [4,8,11,13,15,19,27]
private noncomputable def box833 : List (Fin 29) := [2,8,11,15,16,20,28]
private noncomputable def box834 : List (Fin 29) := [2,5,8,13,21,23,28]
private noncomputable def box835 : List (Fin 29) := [4,7,10,12,15,20,28]
private noncomputable def box836 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def box837 : List (Fin 29) := [5,8,10,13,14,20,27]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(870,box18),(464,box824),(4321,box823),(841,box825),(2407,box822),(870,box826),(145,box827),(145,box828),(638,box829),(116,box830),(232,box831),(58,box832),(319,box833),(174,box834),(232,box796),(696,box835),(435,box836),(522,box837)] [(29,box9)] 3248
private theorem checked124 : leaf124.checkCount tally 6 376740 mask120 pos120 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos120 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq120 checked124
private noncomputable def box838 : List (Fin 29) := [1,4,5,10,13,27,28]
private noncomputable def pos125 := box838 :: pos123
private noncomputable def neg125 := box838 :: neg122
private noncomputable def mask125 := fullMask 1 box838 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box838 ||| a) eq123
private noncomputable def box839 : List (Fin 29) := [3,7,10,15,18,20,25]
private noncomputable def box840 : List (Fin 29) := [3,6,8,15,18,22,26]
private noncomputable def box841 : List (Fin 29) := [2,6,9,15,18,25,26]
private noncomputable def box842 : List (Fin 29) := [2,7,9,13,19,24,26]
private noncomputable def box843 : List (Fin 29) := [2,7,11,15,19,22,25]
private noncomputable def box844 : List (Fin 29) := [2,7,11,17,19,21,25]
private noncomputable def box845 : List (Fin 29) := [3,7,12,15,17,21,24]
private noncomputable def box846 : List (Fin 29) := [3,6,10,12,17,23,26]
private noncomputable def box847 : List (Fin 29) := [3,6,12,14,17,20,26]
private noncomputable def box848 : List (Fin 29) := [3,6,11,12,19,23,25]
private noncomputable def box849 : List (Fin 29) := [3,9,11,15,17,19,25]
private noncomputable def box850 : List (Fin 29) := [3,7,12,16,18,19,25]
private noncomputable def box851 : List (Fin 29) := [2,6,12,16,18,21,26]
private noncomputable def box852 : List (Fin 29) := [6,8,9,12,16,21,25]
private noncomputable def box853 : List (Fin 29) := [5,8,9,12,16,20,26]
private noncomputable def box854 : List (Fin 29) := [5,7,11,14,18,19,24]
private noncomputable def box855 : List (Fin 29) := [5,6,11,14,18,19,25]
private noncomputable def box856 : List (Fin 29) := [3,7,11,14,18,20,25]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(348,box839),(2378,box822),(4669,box838),(1566,box840),(2929,box17),(957,box841),(638,box842),(725,box843),(1102,box844),(551,box845),(58,box846),(696,box847),(58,box848),(522,box849),(319,box850),(435,box851),(812,box104),(29,box852),(145,box853),(435,box854),(58,box855),(551,box856)] [(638,box9)] 4669
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box857 : List (Fin 29) := [2,5,6,13,17,21,26]
private noncomputable def pos127 := box857 :: pos125
private noncomputable def neg127 := box857 :: neg122
private noncomputable def mask127 := fullMask 1 box857 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box857 ||| a) eq125
private noncomputable def box858 : List (Fin 29) := [1,7,9,14,21,23,28]
private noncomputable def box859 : List (Fin 29) := [4,6,8,11,15,23,28]
private noncomputable def box860 : List (Fin 29) := [4,7,11,12,15,21,26]
private noncomputable def box861 : List (Fin 29) := [1,9,10,15,18,22,28]
private noncomputable def box862 : List (Fin 29) := [1,8,10,15,19,23,27]
private noncomputable def box863 : List (Fin 29) := [3,5,9,12,15,25,28]
private noncomputable def box864 : List (Fin 29) := [1,9,12,13,16,26,28]
private noncomputable def box865 : List (Fin 29) := [1,4,11,14,23,25,28]
private noncomputable def box866 : List (Fin 29) := [1,4,10,14,22,26,28]
private noncomputable def box867 : List (Fin 29) := [1,4,10,16,23,24,28]
private noncomputable def box868 : List (Fin 29) := [3,7,11,13,15,22,26]
private noncomputable def box869 : List (Fin 29) := [1,5,10,15,20,24,28]
private noncomputable def box870 : List (Fin 29) := [4,8,10,11,13,23,28]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(87,box858),(725,box18),(58,box859),(29,box860),(1711,box857),(551,box822),(812,box17),(116,box861),(290,box862),(174,box863),(174,box864),(87,box865),(29,box866),(29,box867),(145,box868),(203,box869),(58,box870)] [(1073,box9)] 1015
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box871 : List (Fin 29) := [1,7,10,14,16,20,24]
private noncomputable def pos129 := box871 :: pos127
private noncomputable def neg129 := box871 :: neg122
private noncomputable def mask129 := fullMask 1 box871 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box871 ||| a) eq127
private noncomputable def box872 : List (Fin 29) := [2,6,12,13,19,22,26]
private noncomputable def box873 : List (Fin 29) := [3,6,8,12,15,23,28]
private noncomputable def box874 : List (Fin 29) := [3,5,9,14,18,23,26]
private noncomputable def box875 : List (Fin 29) := [3,5,9,13,20,22,26]
private noncomputable def box876 : List (Fin 29) := [2,5,10,15,18,22,27]
private noncomputable def box877 : List (Fin 29) := [2,5,12,15,18,21,27]
private noncomputable def box878 : List (Fin 29) := [4,5,9,13,18,22,26]
private noncomputable def box879 : List (Fin 29) := [2,6,8,13,17,24,28]
private noncomputable def box880 : List (Fin 29) := [2,5,9,15,19,21,28]
private noncomputable def box881 : List (Fin 29) := [2,4,8,12,20,26,28]
private noncomputable def box882 : List (Fin 29) := [3,6,8,13,18,23,26]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(406,box871),(29,box872),(290,box18),(174,box873),(29,box874),(116,box875),(87,box876),(29,box877),(58,box878),(116,box822),(29,box107),(87,box879),(87,box880),(58,box881),(87,box882)] [] 406
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box883 : List (Fin 29) := [3,5,8,12,15,20,24]
private noncomputable def pos131 := box883 :: pos129
private noncomputable def neg131 := box883 :: neg122
private noncomputable def mask131 := fullMask 1 box883 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box883 ||| a) eq129
private noncomputable def box884 : List (Fin 29) := [1,6,9,14,18,26,28]
private noncomputable def box885 : List (Fin 29) := [1,6,9,14,23,24,27]
private noncomputable def box886 : List (Fin 29) := [1,9,10,16,17,22,28]
private noncomputable def box887 : List (Fin 29) := [1,9,13,14,17,21,28]
private noncomputable def box888 : List (Fin 29) := [2,7,11,15,18,22,25]
private noncomputable def box889 : List (Fin 29) := [2,6,9,16,19,22,26]
private noncomputable def box890 : List (Fin 29) := [1,4,7,18,21,26,28]
private noncomputable def box891 : List (Fin 29) := [1,7,13,16,21,23,25]
private noncomputable def box892 : List (Fin 29) := [1,7,10,14,21,23,27]
private noncomputable def box893 : List (Fin 29) := [1,6,10,13,21,23,28]
private noncomputable def box894 : List (Fin 29) := [2,7,9,13,16,22,28]
private noncomputable def box895 : List (Fin 29) := [2,6,10,14,16,23,27]
private noncomputable def box896 : List (Fin 29) := [1,4,11,18,19,23,28]
private noncomputable def box897 : List (Fin 29) := [4,7,10,14,16,18,26]
private noncomputable def box898 : List (Fin 29) := [2,7,10,14,18,22,26]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(812,box884),(58,box885),(725,box822),(3335,box883),(2523,box18),(116,box886),(203,box887),(319,box671),(116,box888),(580,box889),(116,box890),(464,box891),(145,box892),(1189,box893),(667,box894),(522,box895),(145,box896),(377,box897),(1044,box898)] [] 3248
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box899 : List (Fin 29) := [1,3,8,15,18,21,28]
private noncomputable def pos133 := box899 :: pos131
private noncomputable def neg133 := box899 :: neg122
private noncomputable def mask133 := fullMask 1 box899 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box899 ||| a) eq131
private noncomputable def box900 : List (Fin 29) := [3,4,9,13,20,24,26]
private noncomputable def box901 : List (Fin 29) := [3,6,11,12,16,22,26]
private noncomputable def box902 : List (Fin 29) := [2,6,9,15,17,24,26]
private noncomputable def box903 : List (Fin 29) := [2,6,9,14,18,23,26]
private noncomputable def box904 : List (Fin 29) := [2,6,10,13,18,23,26]
private noncomputable def box905 : List (Fin 29) := [5,6,10,15,16,21,24]
private noncomputable def box906 : List (Fin 29) := [5,7,10,13,16,20,24]
private noncomputable def box907 : List (Fin 29) := [5,8,11,12,14,20,25]
private noncomputable def box908 : List (Fin 29) := [4,7,11,13,14,22,25]
private noncomputable def box909 : List (Fin 29) := [5,7,10,12,14,22,25]
private noncomputable def box910 : List (Fin 29) := [2,4,9,14,20,23,27]
private noncomputable def box911 : List (Fin 29) := [2,5,7,14,20,24,27]
private noncomputable def box912 : List (Fin 29) := [2,5,11,13,16,24,27]
private noncomputable def box913 : List (Fin 29) := [5,6,9,12,14,23,26]
private noncomputable def box914 : List (Fin 29) := [4,7,9,12,16,20,26]
private noncomputable def box915 : List (Fin 29) := [1,6,9,12,20,24,28]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(29,box900),(812,box18),(174,box19),(435,box822),(29,box901),(174,box902),(493,box903),(319,box904),(29,box905),(551,box906),(1363,box899),(58,box907),(261,box908),(290,box909),(87,box910),(87,box911),(261,box912),(145,box913),(232,box914),(58,box915)] [] 1421
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box916 : List (Fin 29) := [5,7,9,13,14,18,21]
private noncomputable def pos135 := box916 :: pos133
private noncomputable def neg135 := box916 :: neg122
private noncomputable def mask135 : Nat := unionDigits% 29 1 1 mask118 [2,7,10,12,13,16,23] [1,3,6,14,18,24,26] [1,4,5,10,13,27,28] [2,5,6,13,17,21,26] [1,7,10,14,16,20,24] [3,5,8,12,15,20,24] [1,3,8,15,18,21,28] [5,7,9,13,14,18,21]
private theorem cached135 : fullMask 1 box916 ||| mask133 = mask135 := by decide +kernel
private theorem eq135 : fullUnion 1 pos135 = mask135 := (congrArg (fun a => fullMask 1 box916 ||| a) eq133).trans cached135
private noncomputable def box917 : List (Fin 29) := [2,3,10,12,22,24,28]
private noncomputable def box918 : List (Fin 29) := [2,5,8,12,19,22,28]
private noncomputable def box919 : List (Fin 29) := [1,3,10,15,20,26,28]
private noncomputable def box920 : List (Fin 29) := [1,3,12,15,21,24,28]
private noncomputable def box921 : List (Fin 29) := [1,3,8,15,23,26,28]
private noncomputable def box922 : List (Fin 29) := [2,6,8,11,16,24,28]
private noncomputable def box923 : List (Fin 29) := [1,6,10,13,20,23,27]
private noncomputable def box924 : List (Fin 29) := [2,6,10,12,19,22,26]
private noncomputable def box925 : List (Fin 29) := [2,3,12,16,20,24,26]
private noncomputable def box926 : List (Fin 29) := [1,6,10,16,20,23,26]
private noncomputable def box927 : List (Fin 29) := [2,4,8,15,22,24,26]
private noncomputable def box928 : List (Fin 29) := [2,4,10,15,18,22,27]
private noncomputable def box929 : List (Fin 29) := [2,5,10,15,20,22,25]
private noncomputable def box930 : List (Fin 29) := [2,4,12,15,17,22,27]
private noncomputable def box931 : List (Fin 29) := [3,6,10,12,17,22,25]
private noncomputable def box932 : List (Fin 29) := [2,4,7,16,20,22,28]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(29,box917),(580,box916),(58,box822),(464,box18),(145,box17),(58,box918),(29,box919),(116,box920),(203,box921),(145,box922),(87,box923),(87,box924),(116,box925),(174,box926),(58,box927),(29,box928),(29,box929),(29,box930),(116,box931),(29,box932)] [(58,box9)] 609
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box933 : List (Fin 29) := [1,8,11,14,17,22,26]
private noncomputable def box934 : List (Fin 29) := [2,7,10,12,19,21,25]
private noncomputable def box935 : List (Fin 29) := [2,4,6,17,19,22,28]
private noncomputable def box936 : List (Fin 29) := [0,8,15,16,17,24,28]
private noncomputable def box937 : List (Fin 29) := [5,7,10,13,17,18,24]
private noncomputable def box938 : List (Fin 29) := [3,5,11,13,16,20,26]
private noncomputable def box939 : List (Fin 29) := [3,5,9,13,16,22,26]
private noncomputable def box940 : List (Fin 29) := [3,5,9,10,18,23,26]
private noncomputable def box941 : List (Fin 29) := [1,7,11,13,18,23,26]
private noncomputable def box942 : List (Fin 29) := [1,6,11,14,19,23,25]
private noncomputable def box943 : List (Fin 29) := [1,5,12,13,17,24,27]
private noncomputable def box944 : List (Fin 29) := [2,5,8,15,18,21,27]
private noncomputable def box945 : List (Fin 29) := [2,5,9,13,18,21,27]
private noncomputable def box946 : List (Fin 29) := [3,6,10,13,15,22,25]
private noncomputable def box947 : List (Fin 29) := [3,6,7,13,15,21,28]
private noncomputable def box948 : List (Fin 29) := [3,5,10,12,15,19,28]
private noncomputable def box949 : List (Fin 29) := [3,7,8,13,15,18,28]
private noncomputable def box950 : List (Fin 29) := [2,6,10,12,14,21,28]
private noncomputable def box951 : List (Fin 29) := [1,6,9,11,18,24,28]
private noncomputable def box952 : List (Fin 29) := [2,6,9,12,14,22,28]
private noncomputable def box953 : List (Fin 29) := [2,4,9,15,17,24,26]
private noncomputable def box954 : List (Fin 29) := [1,4,8,16,20,24,27]
private noncomputable def box955 : List (Fin 29) := [1,6,10,14,20,22,26]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(4147,box933),(55912,box934),(13862,box935),(18328,box936),(43790,box17),(26680,box937),(9541,box938),(53853,box939),(19720,box940),(42804,box941),(40020,box942),(3248,box943),(37352,box944),(84216,box18),(696,box945),(6612,box946),(39469,box947),(35670,box948),(21895,box949),(12905,box950),(40426,box822),(6032,box951),(38599,box952),(27434,box953),(61248,box954),(29261,box955)] [] 186760
private theorem checked137 : leaf137.checkCount tally 6 376740 mask135 pos135 neg122 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq135 checked137
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg122 := SignCertificate.splitExcludes box916 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg122 := SignCertificate.splitExcludes box899 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg122 := SignCertificate.splitExcludes box883 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg122 := SignCertificate.splitExcludes box871 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg122 := SignCertificate.splitExcludes box857 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg122 := SignCertificate.splitExcludes box838 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.splitExcludes box823 (by decide) ok125 ok124
private noncomputable def box956 : List (Fin 29) := [3,5,7,10,13,21,26]
private noncomputable def pos138 := box956 :: pos122
private noncomputable def neg138 := box956 :: seedNeg
private noncomputable def mask138 := fullMask 1 box956 ||| mask122
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box956 ||| a) eq122
private noncomputable def box957 : List (Fin 29) := [2,6,9,13,17,23,28]
private noncomputable def box958 : List (Fin 29) := [1,9,12,15,17,22,28]
private noncomputable def box959 : List (Fin 29) := [2,6,13,16,18,22,25]
private noncomputable def box960 : List (Fin 29) := [1,4,12,18,20,23,28]
private noncomputable def box961 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def box962 : List (Fin 29) := [2,4,9,14,18,24,28]
private noncomputable def box963 : List (Fin 29) := [2,5,9,15,18,22,28]
private noncomputable def box964 : List (Fin 29) := [1,6,12,16,19,23,27]
private noncomputable def box965 : List (Fin 29) := [1,6,12,15,20,23,27]
private noncomputable def box966 : List (Fin 29) := [2,9,13,14,18,21,25]
private noncomputable def box967 : List (Fin 29) := [2,8,11,16,18,21,25]
private noncomputable def box968 : List (Fin 29) := [1,6,9,16,18,25,28]
private noncomputable def box969 : List (Fin 29) := [1,6,9,16,21,24,27]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(232,box18),(464,box956),(29,box957),(319,box17),(145,box958),(29,box959),(58,box960),(87,box256),(58,box961),(58,box962),(87,box963),(116,box964),(29,box965),(29,box966),(29,box967),(29,box968),(29,box969)] [(145,box9)] 406
private theorem checked139 : leaf139.checkCount tally 6 376740 mask122 pos122 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos122 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq122 checked139
private noncomputable def box970 : List (Fin 29) := [3,7,9,12,15,18,21]
private noncomputable def pos140 := box970 :: pos138
private noncomputable def neg140 := box970 :: seedNeg
private noncomputable def mask140 := fullMask 1 box970 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box970 ||| a) eq138
private noncomputable def box971 : List (Fin 29) := [2,5,9,14,20,24,26]
private noncomputable def box972 : List (Fin 29) := [1,6,9,14,19,24,28]
private noncomputable def box973 : List (Fin 29) := [2,4,11,13,17,24,28]
private noncomputable def box974 : List (Fin 29) := [2,6,11,13,19,22,26]
private noncomputable def box975 : List (Fin 29) := [3,5,8,13,22,23,26]
private noncomputable def box976 : List (Fin 29) := [1,5,12,16,20,23,27]
private noncomputable def box977 : List (Fin 29) := [1,5,11,16,22,23,27]
private noncomputable def box978 : List (Fin 29) := [1,5,9,16,21,23,28]
private noncomputable def box979 : List (Fin 29) := [1,5,8,16,22,26,27]
private noncomputable def box980 : List (Fin 29) := [1,4,8,16,22,25,28]
private noncomputable def box981 : List (Fin 29) := [1,6,8,13,22,25,28]
private noncomputable def box982 : List (Fin 29) := [2,6,10,15,17,23,26]
private noncomputable def box983 : List (Fin 29) := [4,5,10,13,17,22,26]
private noncomputable def box984 : List (Fin 29) := [2,5,10,13,16,24,28]
private noncomputable def box985 : List (Fin 29) := [2,5,10,14,20,23,26]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(29,box971),(116,box972),(29,box19),(116,box17),(261,box18),(406,box970),(29,box973),(87,box974),(58,box879),(29,box975),(29,box976),(29,box977),(29,box978),(58,box979),(58,box980),(87,box981),(29,box982),(29,box983),(29,box984),(145,box985)] [] 406
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box986 : List (Fin 29) := [1,3,10,14,18,22,26]
private noncomputable def pos142 := box986 :: pos140
private noncomputable def neg142 := box986 :: seedNeg
private noncomputable def mask142 := fullMask 1 box986 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box986 ||| a) eq140
private noncomputable def box987 : List (Fin 29) := [5,7,12,13,15,20,25]
private noncomputable def box988 : List (Fin 29) := [4,6,8,13,15,23,27]
private noncomputable def box989 : List (Fin 29) := [2,6,10,13,16,23,27]
private noncomputable def box990 : List (Fin 29) := [2,5,8,13,20,23,27]
private noncomputable def box991 : List (Fin 29) := [2,7,9,13,19,21,27]
private noncomputable def box992 : List (Fin 29) := [2,7,9,13,17,21,28]
private noncomputable def box993 : List (Fin 29) := [4,6,9,12,15,21,28]
private noncomputable def box994 : List (Fin 29) := [4,6,9,15,16,22,25]
private noncomputable def box995 : List (Fin 29) := [5,6,9,12,16,19,28]
private noncomputable def box996 : List (Fin 29) := [5,6,9,13,17,21,25]
private noncomputable def box997 : List (Fin 29) := [2,5,7,12,21,24,28]
private noncomputable def box998 : List (Fin 29) := [2,5,8,11,20,24,28]
private noncomputable def box999 : List (Fin 29) := [2,5,8,12,19,23,28]
private noncomputable def box1000 : List (Fin 29) := [2,6,8,11,19,23,28]
private noncomputable def box1001 : List (Fin 29) := [5,7,11,12,16,20,25]
private noncomputable def box1002 : List (Fin 29) := [5,7,10,15,16,20,24]
private noncomputable def box1003 : List (Fin 29) := [2,6,8,12,17,24,28]
private noncomputable def box1004 : List (Fin 29) := [6,7,9,13,17,21,24]
private noncomputable def box1005 : List (Fin 29) := [3,6,7,13,16,24,28]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(4611,box17),(725,box987),(9541,box986),(522,box988),(1044,box989),(1218,box990),(1508,box991),(5249,box18),(1305,box992),(2842,box993),(638,box994),(638,box995),(812,box996),(1276,box997),(667,box998),(1885,box999),(261,box1000),(2117,box1001),(203,box1002),(377,box1003),(2117,box1004),(290,box1005)] [(319,box822)] 9541
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box1006 : List (Fin 29) := [1,3,7,10,16,26,28]
private noncomputable def pos144 := box1006 :: pos142
private noncomputable def neg144 := box1006 :: seedNeg
private noncomputable def mask144 := fullMask 1 box1006 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box1006 ||| a) eq142
private noncomputable def box1007 : List (Fin 29) := [2,6,13,15,19,22,24]
private noncomputable def box1008 : List (Fin 29) := [2,6,11,14,19,22,25]
private noncomputable def box1009 : List (Fin 29) := [2,6,12,15,17,22,25]
private noncomputable def box1010 : List (Fin 29) := [5,8,12,13,18,20,22]
private noncomputable def box1011 : List (Fin 29) := [4,9,12,13,18,21,22]
private noncomputable def box1012 : List (Fin 29) := [5,8,9,13,18,21,23]
private noncomputable def box1013 : List (Fin 29) := [5,6,9,13,15,20,27]
private noncomputable def box1014 : List (Fin 29) := [2,5,10,15,18,21,27]
private noncomputable def box1015 : List (Fin 29) := [4,8,12,14,15,20,24]
private noncomputable def box1016 : List (Fin 29) := [2,6,9,12,19,22,27]
private noncomputable def box1017 : List (Fin 29) := [2,5,11,13,18,22,27]
private noncomputable def box1018 : List (Fin 29) := [2,5,12,14,19,23,25]
private noncomputable def box1019 : List (Fin 29) := [5,9,11,13,15,22,23]
private noncomputable def box1020 : List (Fin 29) := [4,6,9,12,19,21,25]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(290,box18),(725,box17),(1015,box1006),(145,box1007),(87,box1008),(174,box1009),(29,box1010),(174,box1011),(116,box1012),(174,box1013),(261,box1014),(145,box1015),(29,box1016),(261,box1017),(58,box1018),(116,box1019),(406,box1020)] [] 1015
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box1021 : List (Fin 29) := [2,4,6,12,17,21,28]
private noncomputable def pos146 := box1021 :: pos144
private noncomputable def neg146 := box1021 :: seedNeg
private noncomputable def mask146 := fullMask 1 box1021 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box1021 ||| a) eq144
private noncomputable def box1022 : List (Fin 29) := [3,7,9,14,15,22,26]
private noncomputable def box1023 : List (Fin 29) := [5,7,10,13,15,18,26]
private noncomputable def box1024 : List (Fin 29) := [3,7,10,13,15,23,25]
private noncomputable def box1025 : List (Fin 29) := [3,8,10,13,15,22,25]
private noncomputable def box1026 : List (Fin 29) := [1,6,11,15,19,22,27]
private noncomputable def box1027 : List (Fin 29) := [1,7,10,13,18,24,27]
private noncomputable def box1028 : List (Fin 29) := [1,5,9,15,19,23,28]
private noncomputable def box1029 : List (Fin 29) := [5,8,9,12,15,20,25]
private noncomputable def box1030 : List (Fin 29) := [5,7,9,11,16,21,25]
private noncomputable def box1031 : List (Fin 29) := [1,5,10,15,22,25,26]
private noncomputable def box1032 : List (Fin 29) := [2,5,10,13,20,22,26]
private noncomputable def box1033 : List (Fin 29) := [3,6,9,13,18,21,25]
private noncomputable def box1034 : List (Fin 29) := [3,5,9,12,18,21,27]
private noncomputable def box1035 : List (Fin 29) := [3,7,9,12,16,20,27]
private noncomputable def box1036 : List (Fin 29) := [3,5,9,11,18,22,27]
private noncomputable def box1037 : List (Fin 29) := [1,9,11,15,18,22,26]
private noncomputable def box1038 : List (Fin 29) := [2,5,8,15,19,23,26]
private noncomputable def box1039 : List (Fin 29) := [3,7,9,12,18,20,26]
private noncomputable def box1040 : List (Fin 29) := [3,7,10,14,16,19,26]
private noncomputable def box1041 : List (Fin 29) := [1,7,11,13,19,25,26]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(174,box18),(493,box1021),(58,box1022),(435,box17),(29,box1023),(29,box1024),(116,box1025),(58,box1026),(174,box1027),(116,box1028),(29,box1029),(29,box1030),(58,box1031),(87,box1032),(58,box1033),(29,box1034),(29,box1035),(145,box1036),(87,box1037),(29,box1038),(29,box1039),(116,box1040),(116,box1041)] [] 609
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box1042 : List (Fin 29) := [2,8,9,14,16,21,26]
private noncomputable def box1043 : List (Fin 29) := [3,6,12,14,15,20,25]
private noncomputable def box1044 : List (Fin 29) := [3,6,8,12,13,24,28]
private noncomputable def box1045 : List (Fin 29) := [2,5,12,14,18,21,25]
private noncomputable def box1046 : List (Fin 29) := [2,5,11,14,19,21,25]
private noncomputable def box1047 : List (Fin 29) := [2,5,10,12,18,23,26]
private noncomputable def box1048 : List (Fin 29) := [1,3,8,17,21,24,28]
private noncomputable def box1049 : List (Fin 29) := [1,5,8,15,21,23,27]
private noncomputable def box1050 : List (Fin 29) := [1,7,8,15,18,22,28]
private noncomputable def box1051 : List (Fin 29) := [2,7,11,13,18,21,24]
private noncomputable def box1052 : List (Fin 29) := [3,7,10,14,16,20,24]
private noncomputable def box1053 : List (Fin 29) := [1,6,9,13,21,24,26]
private noncomputable def box1054 : List (Fin 29) := [4,7,9,12,15,22,24]
private noncomputable def box1055 : List (Fin 29) := [4,6,9,13,15,20,25]
private noncomputable def box1056 : List (Fin 29) := [3,6,9,13,18,19,26]
private noncomputable def box1057 : List (Fin 29) := [2,5,9,13,16,22,28]
private noncomputable def box1058 : List (Fin 29) := [3,5,8,13,16,22,27]
private noncomputable def box1059 : List (Fin 29) := [1,7,10,12,21,23,26]
private noncomputable def box1060 : List (Fin 29) := [2,4,9,12,20,22,28]
private noncomputable def box1061 : List (Fin 29) := [1,5,9,14,20,22,28]
private noncomputable def box1062 : List (Fin 29) := [2,6,8,14,20,21,26]
private noncomputable def box1063 : List (Fin 29) := [1,4,12,15,20,21,28]
private noncomputable def box1064 : List (Fin 29) := [1,6,10,12,19,22,28]
private noncomputable def box1065 : List (Fin 29) := [3,6,10,13,15,21,26]
private noncomputable def box1066 : List (Fin 29) := [3,6,7,12,15,23,28]
private noncomputable def box1067 : List (Fin 29) := [1,6,9,15,17,22,28]
private noncomputable def box1068 : List (Fin 29) := [3,6,9,11,15,21,28]
private noncomputable def leaf148 : SignCertificate.Tree 29 := .leaf [(30653,box1042),(11020,box1043),(3190,box1044),(14355,box1045),(9164,box1046),(100050,box1047),(180902,box18),(18473,box1048),(16849,box1049),(43181,box1050),(57855,box1051),(70035,box1052),(71630,box17),(13891,box1053),(17458,box1054),(37091,box1055),(37091,box1056),(25433,box1057),(54781,box1058),(33872,box1059),(1247,box1060),(31900,box1061),(13775,box1062),(15834,box1063),(25375,box1064),(23200,box1065),(30131,box1066),(53157,box1067),(4611,box1068)] [] 252532
private theorem checked148 : leaf148.checkCount tally 6 376740 mask146 pos146 seedNeg := by decide +kernel
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf148 thresholdOK eq146 checked148
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box1021 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.splitExcludes box1006 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box986 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box970 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box956 (by decide) ok140 ok139
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box822 (by decide) ok138 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box809 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box798 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box781 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos86 seedNeg := SignCertificate.splitExcludes box771 (by decide) ok116 ok115
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 seedNeg := SignCertificate.splitExcludes box579 (by decide) ok114 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 seedNeg := SignCertificate.splitExcludes box572 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 seedNeg := SignCertificate.splitExcludes box566 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box557 (by decide) ok82 ok81
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box20 (by decide) ok80 ok1

theorem region47 : SignCertificate.Excludes 28 6 [[3,5,7,10,14,18,22],[1,3,7,9,16,22,26],[2,6,8,10,14,20,23],[1,4,8,11,15,19,26],[0,4,7,11,22,25,28],[1,3,5,9,11,19,28],[2,5,8,11,14,18,22],[1,5,10,12,14,20,24],[0,5,8,10,20,24,28],[0,5,13,17,21,23,26],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,8,14,16,20,23,24],[0,4,11,17,19,25,27],[0,6,12,16,20,24,27]] := ok0

end MMSConjecture.N29K7
