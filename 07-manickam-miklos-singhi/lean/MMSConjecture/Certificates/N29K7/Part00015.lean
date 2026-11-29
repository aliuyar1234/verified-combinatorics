import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00009
import MMSConjecture.Certificates.N29K7.Part00010
import MMSConjecture.Certificates.N29K7.Part00012
import MMSConjecture.Certificates.N29K7.Part00014

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,5,8,12,15,22,24]
private noncomputable def box1 : List (Fin 29) := [1,4,11,12,15,20,23]
private noncomputable def box2 : List (Fin 29) := [2,4,6,12,15,20,26]
private noncomputable def box3 : List (Fin 29) := [2,4,5,12,14,23,27]
private noncomputable def box4 : List (Fin 29) := [3,5,6,12,13,15,24]
private noncomputable def box5 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box6 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box7 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box8 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8]
private noncomputable def box9 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def seedNeg : List (List (Fin 29)) := [box9]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [3,5,6,12,13,15,24] [2,4,5,12,14,23,27] [2,4,6,12,15,20,26] [1,4,11,12,15,20,23] [1,5,8,12,15,22,24]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box10 : List (Fin 29) := [0,4,12,14,19,24,26]
private noncomputable def pos0 := box10 :: seedPos
private noncomputable def neg0 := box10 :: seedNeg
private noncomputable def mask0 := fullMask 1 box10 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box10 ||| a) seedEq
private noncomputable def box11 : List (Fin 29) := [2,5,8,9,15,17,28]
private noncomputable def pos1 := box11 :: seedPos
private noncomputable def neg1 := box11 :: neg0
private noncomputable def mask1 := fullMask 1 box11 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box11 ||| a) seedEq
private noncomputable def box12 : List (Fin 29) := [6,12,13,18,21,22,23]
private noncomputable def box13 : List (Fin 29) := [3,6,11,15,18,23,27]
private noncomputable def box14 : List (Fin 29) := [3,6,11,13,22,23,27]
private noncomputable def box15 : List (Fin 29) := [3,7,10,17,18,22,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box11),(203,box10),(29,box12),(58,box13),(116,box14),(29,box15),(203,box9)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box16 : List (Fin 29) := [2,6,9,11,15,20,23]
private noncomputable def pos3 := box16 :: pos1
private noncomputable def neg3 := box16 :: neg0
private noncomputable def mask3 := fullMask 1 box16 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box16 ||| a) eq1
private noncomputable def box17 : List (Fin 29) := [3,5,8,14,20,27,28]
private noncomputable def box18 : List (Fin 29) := [4,5,8,13,22,25,28]
private noncomputable def box19 : List (Fin 29) := [3,5,12,13,17,27,28]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(174,box10),(232,box16),(232,box9),(116,box17),(29,box18),(58,box19)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box20 : List (Fin 29) := [1,4,8,13,17,20,26]
private noncomputable def pos5 := box20 :: pos3
private noncomputable def neg5 := box20 :: neg0
private noncomputable def mask5 := fullMask 1 box20 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box20 ||| a) eq3
private noncomputable def box21 : List (Fin 29) := [3,8,9,12,20,23,28]
private noncomputable def box22 : List (Fin 29) := [3,6,11,12,20,23,28]
private noncomputable def box23 : List (Fin 29) := [6,8,11,15,20,23,24]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(406,box20),(87,box10),(203,box9),(29,box21),(174,box22),(29,box23)] [(87,box5)] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box24 : List (Fin 29) := [0,8,10,15,18,20,26]
private noncomputable def pos7 := box24 :: pos5
private noncomputable def neg7 := box24 :: neg0
private noncomputable def mask7 := fullMask 1 box24 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box24 ||| a) eq5
private noncomputable def box25 : List (Fin 29) := [1,3,6,12,13,22,28]
private noncomputable def pos8 := box25 :: pos5
private noncomputable def neg8 := box25 :: neg7
private noncomputable def mask8 := fullMask 1 box25 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box25 ||| a) eq5
private noncomputable def box26 : List (Fin 29) := [5,8,11,15,17,23,25]
private noncomputable def box27 : List (Fin 29) := [5,8,9,13,17,24,27]
private noncomputable def box28 : List (Fin 29) := [4,5,11,14,20,23,27]
private noncomputable def box29 : List (Fin 29) := [4,5,9,15,21,24,27]
private noncomputable def box30 : List (Fin 29) := [2,8,9,17,22,23,27]
private noncomputable def box31 : List (Fin 29) := [5,7,14,17,19,22,24]
private noncomputable def box32 : List (Fin 29) := [4,9,11,16,17,20,27]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(58,box10),(203,box25),(174,box9),(145,box24),(29,box26),(29,box27),(29,box28),(87,box29),(29,box30),(29,box31),(29,box32)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box33 : List (Fin 29) := [1,2,5,12,19,23,27]
private noncomputable def pos10 := box33 :: pos8
private noncomputable def neg10 := box33 :: neg7
private noncomputable def mask10 := fullMask 1 box33 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box33 ||| a) eq8
private noncomputable def box34 : List (Fin 29) := [2,6,8,17,21,24,28]
private noncomputable def box35 : List (Fin 29) := [7,11,14,15,17,21,24]
private noncomputable def box36 : List (Fin 29) := [5,6,11,14,17,21,28]
private noncomputable def box37 : List (Fin 29) := [4,8,10,13,16,22,28]
private noncomputable def box38 : List (Fin 29) := [5,8,12,13,16,24,26]
private noncomputable def box39 : List (Fin 29) := [4,9,13,15,17,22,25]
private noncomputable def box40 : List (Fin 29) := [5,7,11,15,17,22,26]
private noncomputable def box41 : List (Fin 29) := [4,8,11,15,17,22,26]
private noncomputable def box42 : List (Fin 29) := [4,9,11,17,20,22,24]
private noncomputable def box43 : List (Fin 29) := [4,9,11,14,17,22,26]
private noncomputable def box44 : List (Fin 29) := [7,8,12,14,20,22,24]
private noncomputable def box45 : List (Fin 29) := [6,9,12,14,16,21,26]
private noncomputable def box46 : List (Fin 29) := [7,9,13,14,20,21,24]
private noncomputable def box47 : List (Fin 29) := [6,8,9,14,15,24,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(377,box34),(1537,box10),(435,box35),(3103,box36),(31465,box33),(2842,box37),(6757,box24),(17719,box9),(1218,box38),(4611,box39),(464,box40),(3190,box41),(1537,box42),(8613,box43),(1073,box44),(551,box45),(145,box46),(6873,box47)] [] 22330
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box48 : List (Fin 29) := [3,6,8,11,13,21,23]
private noncomputable def pos12 := box48 :: pos10
private noncomputable def neg12 := box48 :: neg7
private noncomputable def mask12 := fullMask 1 box48 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box48 ||| a) eq10
private noncomputable def box49 : List (Fin 29) := [3,5,7,18,21,25,28]
private noncomputable def box50 : List (Fin 29) := [4,7,13,16,19,20,26]
private noncomputable def box51 : List (Fin 29) := [2,6,11,16,19,22,28]
private noncomputable def box52 : List (Fin 29) := [2,5,9,15,20,25,28]
private noncomputable def box53 : List (Fin 29) := [2,5,10,16,21,25,27]
private noncomputable def box54 : List (Fin 29) := [2,5,12,16,17,26,28]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(29,box49),(1450,box10),(1798,box48),(29,box50),(493,box24),(87,box51),(957,box52),(29,box53),(551,box54),(1305,box9)] [] 1624
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box55 : List (Fin 29) := [0,6,11,15,19,20,25]
private noncomputable def pos14 := box55 :: pos12
private noncomputable def neg14 := box55 :: neg7
private noncomputable def mask14 := fullMask 1 box55 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box55 ||| a) eq12
private noncomputable def box56 : List (Fin 29) := [0,3,11,13,18,23,27]
private noncomputable def pos15 := box56 :: pos12
private noncomputable def neg15 := box56 :: neg14
private noncomputable def mask15 := fullMask 1 box56 ||| mask12
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box56 ||| a) eq12
private noncomputable def box57 : List (Fin 29) := [3,5,6,13,17,22,23]
private noncomputable def pos16 := box57 :: pos12
private noncomputable def neg16 := box57 :: neg15
private noncomputable def mask16 := fullMask 1 box57 ||| mask12
private theorem eq16 : fullUnion 1 pos16 = mask16 := congrArg (fun a => fullMask 1 box57 ||| a) eq12
private noncomputable def box58 : List (Fin 29) := [2,8,11,15,16,24,28]
private noncomputable def box59 : List (Fin 29) := [4,7,9,13,16,24,28]
private noncomputable def box60 : List (Fin 29) := [2,8,9,12,19,27,28]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(203,box57),(87,box56),(87,box24),(58,box58),(116,box9),(58,box55),(29,box59),(116,box60),(87,box10)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask12 pos12 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos12 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq12 checked17
private noncomputable def box61 : List (Fin 29) := [5,7,8,9,16,17,26]
private noncomputable def pos18 := box61 :: pos16
private noncomputable def neg18 := box61 :: neg15
private noncomputable def mask18 : Nat := unionDigits% 29 1 1 seedMask [2,5,8,9,15,17,28] [2,6,9,11,15,20,23] [1,4,8,13,17,20,26] [1,3,6,12,13,22,28] [1,2,5,12,19,23,27] [3,6,8,11,13,21,23] [3,5,6,13,17,22,23] [5,7,8,9,16,17,26]
private theorem cached18 : fullMask 1 box61 ||| mask16 = mask18 := by decide +kernel
private theorem eq18 : fullUnion 1 pos18 = mask18 := (congrArg (fun a => fullMask 1 box61 ||| a) eq16).trans cached18
private noncomputable def box62 : List (Fin 29) := [2,6,9,13,22,24,28]
private noncomputable def box63 : List (Fin 29) := [4,10,13,14,21,22,24]
private noncomputable def box64 : List (Fin 29) := [2,8,10,14,19,22,28]
private noncomputable def box65 : List (Fin 29) := [3,5,10,15,21,22,28]
private noncomputable def box66 : List (Fin 29) := [2,4,10,16,22,24,28]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(203,box56),(174,box61),(174,box55),(29,box9),(29,box62),(29,box63),(29,box64),(29,box65),(58,box10),(87,box66)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box67 : List (Fin 29) := [1,3,11,14,16,19,24]
private noncomputable def pos20 := box67 :: pos18
private noncomputable def neg20 := box67 :: neg15
private noncomputable def mask20 := fullMask 1 box67 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box67 ||| a) eq18
private noncomputable def box68 : List (Fin 29) := [2,8,10,12,21,23,28]
private noncomputable def box69 : List (Fin 29) := [2,5,7,16,22,27,28]
private noncomputable def box70 : List (Fin 29) := [2,6,7,15,22,26,28]
private noncomputable def box71 : List (Fin 29) := [5,6,8,13,21,25,27]
private noncomputable def box72 : List (Fin 29) := [5,6,8,13,17,26,28]
private noncomputable def box73 : List (Fin 29) := [5,7,8,12,21,23,28]
private noncomputable def box74 : List (Fin 29) := [4,6,8,11,21,26,28]
private noncomputable def box75 : List (Fin 29) := [4,6,9,13,22,23,27]
private noncomputable def box76 : List (Fin 29) := [5,6,9,12,19,26,27]
private noncomputable def box77 : List (Fin 29) := [5,6,10,12,19,22,28]
private noncomputable def box78 : List (Fin 29) := [2,6,9,12,20,26,28]
private noncomputable def box79 : List (Fin 29) := [5,6,9,10,22,27,28]
private noncomputable def box80 : List (Fin 29) := [2,5,9,13,20,26,28]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(29,box68),(290,box56),(7453,box67),(638,box69),(2610,box24),(493,box70),(2378,box9),(725,box71),(87,box72),(1769,box73),(58,box74),(2755,box75),(377,box76),(58,box77),(522,box78),(203,box79),(1421,box80)] [] 5278
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box81 : List (Fin 29) := [2,7,9,13,16,20,22]
private noncomputable def pos22 := box81 :: pos20
private noncomputable def neg22 := box81 :: neg15
private noncomputable def mask22 := fullMask 1 box81 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box81 ||| a) eq20
private noncomputable def box82 : List (Fin 29) := [4,5,8,12,21,26,28]
private noncomputable def box83 : List (Fin 29) := [1,5,10,17,19,26,28]
private noncomputable def box84 : List (Fin 29) := [5,6,8,15,17,24,28]
private noncomputable def box85 : List (Fin 29) := [4,6,10,15,18,24,26]
private noncomputable def box86 : List (Fin 29) := [4,6,8,12,21,24,28]
private noncomputable def box87 : List (Fin 29) := [4,6,9,15,17,25,27]
private noncomputable def box88 : List (Fin 29) := [4,6,10,12,19,24,27]
private noncomputable def box89 : List (Fin 29) := [1,5,9,17,21,25,28]
private noncomputable def box90 : List (Fin 29) := [4,5,8,16,22,24,27]
private noncomputable def box91 : List (Fin 29) := [3,6,8,14,21,25,27]
private noncomputable def box92 : List (Fin 29) := [1,5,10,14,21,26,28]
private noncomputable def box93 : List (Fin 29) := [4,5,10,14,17,24,28]
private noncomputable def box94 : List (Fin 29) := [3,5,8,12,22,26,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(58,box82),(522,box56),(290,box55),(812,box81),(58,box83),(174,box84),(58,box85),(29,box86),(116,box87),(116,box88),(232,box9),(145,box89),(29,box90),(29,box91),(29,box92),(58,box93),(348,box10),(261,box94)] [] 812
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box95 : List (Fin 29) := [2,6,8,12,15,21,26]
private noncomputable def pos24 := box95 :: pos22
private noncomputable def neg24 := box95 :: neg15
private noncomputable def mask24 := fullMask 1 box95 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box95 ||| a) eq22
private noncomputable def box96 : List (Fin 29) := [3,5,9,14,20,23,28]
private noncomputable def box97 : List (Fin 29) := [3,5,9,16,20,22,28]
private noncomputable def box98 : List (Fin 29) := [3,5,10,13,17,25,28]
private noncomputable def box99 : List (Fin 29) := [5,9,13,15,17,23,24]
private noncomputable def box100 : List (Fin 29) := [4,8,10,14,17,20,28]
private noncomputable def box101 : List (Fin 29) := [4,7,10,16,17,20,28]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(435,box56),(406,box95),(319,box9),(58,box55),(145,box96),(145,box97),(29,box98),(87,box99),(29,box100),(29,box101)] [] 406
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box102 : List (Fin 29) := [2,3,5,7,16,26,28]
private noncomputable def pos26 := box102 :: pos24
private noncomputable def neg26 := box102 :: neg15
private noncomputable def mask26 := fullMask 1 box102 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box102 ||| a) eq24
private noncomputable def box103 : List (Fin 29) := [8,9,12,15,17,21,24]
private noncomputable def box104 : List (Fin 29) := [4,10,13,14,19,22,24]
private noncomputable def box105 : List (Fin 29) := [5,9,12,14,18,22,24]
private noncomputable def box106 : List (Fin 29) := [5,9,13,15,21,22,23]
private noncomputable def box107 : List (Fin 29) := [9,10,13,14,17,21,24]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(174,box56),(203,box102),(58,box103),(29,box24),(116,box9),(87,box55),(29,box104),(87,box105),(29,box106),(29,box107)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box108 : List (Fin 29) := [2,5,7,12,17,24,26]
private noncomputable def pos28 := box108 :: pos26
private noncomputable def neg28 := box108 :: neg15
private noncomputable def mask28 := fullMask 1 box108 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box108 ||| a) eq26
private noncomputable def box109 : List (Fin 29) := [4,6,8,14,20,22,28]
private noncomputable def box110 : List (Fin 29) := [4,8,9,14,16,22,28]
private noncomputable def box111 : List (Fin 29) := [3,9,12,15,21,22,24]
private noncomputable def box112 : List (Fin 29) := [3,5,9,15,21,23,27]
private noncomputable def box113 : List (Fin 29) := [2,6,10,14,20,22,28]
private noncomputable def box114 : List (Fin 29) := [3,6,10,15,17,22,28]
private noncomputable def box115 : List (Fin 29) := [4,6,9,14,19,21,28]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(174,box56),(174,box108),(116,box9),(29,box24),(29,box109),(87,box55),(87,box110),(29,box111),(29,box112),(29,box113),(29,box114),(29,box115)] [] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box116 : List (Fin 29) := [2,5,9,15,17,21,24]
private noncomputable def pos30 := box116 :: pos28
private noncomputable def neg30 := box116 :: neg15
private noncomputable def mask30 := fullMask 1 box116 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box116 ||| a) eq28
private noncomputable def box117 : List (Fin 29) := [3,6,8,12,20,25,28]
private noncomputable def box118 : List (Fin 29) := [4,6,10,14,16,22,28]
private noncomputable def box119 : List (Fin 29) := [4,7,8,13,20,22,28]
private noncomputable def box120 : List (Fin 29) := [5,6,8,12,20,23,28]
private noncomputable def box121 : List (Fin 29) := [6,7,10,12,16,24,27]
private noncomputable def box122 : List (Fin 29) := [5,8,10,12,14,25,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(174,box56),(203,box116),(29,box24),(29,box55),(29,box117),(87,box9),(87,box10),(29,box118),(87,box119),(29,box120),(29,box121),(29,box122)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box123 : List (Fin 29) := [2,4,8,12,14,23,28]
private noncomputable def pos32 := box123 :: pos30
private noncomputable def neg32 := box123 :: neg15
private noncomputable def mask32 := fullMask 1 box123 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box123 ||| a) eq30
private noncomputable def box124 : List (Fin 29) := [5,7,10,14,17,22,26]
private noncomputable def box125 : List (Fin 29) := [4,5,9,16,21,22,27]
private noncomputable def box126 : List (Fin 29) := [4,8,13,16,17,22,24]
private noncomputable def box127 : List (Fin 29) := [3,7,12,15,17,22,26]
private noncomputable def box128 : List (Fin 29) := [3,6,13,16,17,21,27]
private noncomputable def box129 : List (Fin 29) := [3,6,9,16,20,24,26]
private noncomputable def box130 : List (Fin 29) := [3,6,9,13,21,23,27]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(493,box56),(1015,box123),(87,box124),(609,box55),(145,box24),(783,box9),(29,box112),(348,box125),(145,box126),(145,box127),(58,box128),(261,box129),(87,box130)] [] 1015
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box131 : List (Fin 29) := [5,8,9,12,14,17,24]
private noncomputable def pos34 := box131 :: pos32
private noncomputable def neg34 := box131 :: neg15
private noncomputable def mask34 : Nat := unionDigits% 29 1 1 mask18 [1,3,11,14,16,19,24] [2,7,9,13,16,20,22] [2,6,8,12,15,21,26] [2,3,5,7,16,26,28] [2,5,7,12,17,24,26] [2,5,9,15,17,21,24] [2,4,8,12,14,23,28] [5,8,9,12,14,17,24]
private theorem cached34 : fullMask 1 box131 ||| mask32 = mask34 := by decide +kernel
private theorem eq34 : fullUnion 1 pos34 = mask34 := (congrArg (fun a => fullMask 1 box131 ||| a) eq32).trans cached34
private noncomputable def box132 : List (Fin 29) := [3,5,10,15,21,23,26]
private noncomputable def box133 : List (Fin 29) := [2,6,10,13,20,22,28]
private noncomputable def box134 : List (Fin 29) := [2,4,7,16,21,27,28]
private noncomputable def box135 : List (Fin 29) := [3,4,6,17,22,26,28]
private noncomputable def box136 : List (Fin 29) := [4,6,9,15,21,22,26]
private noncomputable def box137 : List (Fin 29) := [4,6,7,16,22,23,27]
private noncomputable def box138 : List (Fin 29) := [2,5,7,18,21,24,28]
private noncomputable def box139 : List (Fin 29) := [2,5,8,15,22,26,27]
private noncomputable def box140 : List (Fin 29) := [2,5,7,14,23,25,28]
private noncomputable def box141 : List (Fin 29) := [2,4,8,14,21,26,28]
private noncomputable def box142 : List (Fin 29) := [4,5,10,16,20,22,26]
private noncomputable def box143 : List (Fin 29) := [2,4,9,15,21,24,28]
private noncomputable def box144 : List (Fin 29) := [2,5,10,16,19,22,28]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(2929,box131),(174,box10),(3219,box56),(145,box132),(2407,box55),(2987,box9),(232,box133),(319,box134),(696,box135),(232,box136),(493,box137),(58,box138),(29,box139),(203,box140),(1102,box141),(145,box142),(899,box143),(551,box144)] [] 4060
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box145 : List (Fin 29) := [2,5,9,12,16,21,28]
private noncomputable def pos36 := box145 :: pos34
private noncomputable def neg36 := box145 :: neg15
private noncomputable def mask36 := fullMask 1 box145 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box145 ||| a) eq34
private noncomputable def box146 : List (Fin 29) := [4,7,8,13,21,24,26]
private noncomputable def box147 : List (Fin 29) := [4,7,8,14,21,23,26]
private noncomputable def box148 : List (Fin 29) := [6,8,10,15,17,23,24]
private noncomputable def box149 : List (Fin 29) := [3,4,10,15,20,23,27]
private noncomputable def box150 : List (Fin 29) := [3,6,8,14,17,24,28]
private noncomputable def box151 : List (Fin 29) := [4,6,8,13,17,24,28]
private noncomputable def box152 : List (Fin 29) := [4,7,9,15,17,24,26]
private noncomputable def box153 : List (Fin 29) := [3,7,10,15,16,22,27]
private noncomputable def box154 : List (Fin 29) := [3,6,8,15,22,24,26]
private noncomputable def box155 : List (Fin 29) := [4,6,10,14,17,24,26]
private noncomputable def box156 : List (Fin 29) := [4,5,8,14,20,24,27]
private noncomputable def box157 : List (Fin 29) := [2,7,8,17,20,23,27]
private noncomputable def box158 : List (Fin 29) := [4,8,13,14,17,22,24]
private noncomputable def box159 : List (Fin 29) := [3,6,8,14,20,23,27]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(522,box56),(522,box9),(145,box24),(493,box55),(348,box10),(957,box145),(145,box146),(116,box147),(58,box148),(58,box149),(29,box150),(29,box151),(58,box152),(116,box153),(87,box154),(116,box155),(58,box156),(58,box157),(87,box158),(203,box159)] [] 1015
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box160 : List (Fin 29) := [1,4,7,9,19,25,28]
private noncomputable def pos38 := box160 :: pos36
private noncomputable def neg38 := box160 :: neg15
private noncomputable def mask38 := fullMask 1 box160 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box160 ||| a) eq36
private noncomputable def box161 : List (Fin 29) := [4,8,12,14,16,22,24]
private noncomputable def box162 : List (Fin 29) := [5,8,12,15,16,20,24]
private noncomputable def box163 : List (Fin 29) := [6,9,10,14,16,22,24]
private noncomputable def box164 : List (Fin 29) := [2,5,12,14,17,23,28]
private noncomputable def box165 : List (Fin 29) := [3,8,13,15,17,21,24]
private noncomputable def box166 : List (Fin 29) := [2,8,13,14,20,22,24]
private noncomputable def box167 : List (Fin 29) := [2,8,12,14,21,22,24]
private noncomputable def box168 : List (Fin 29) := [5,6,10,15,17,21,26]
private noncomputable def box169 : List (Fin 29) := [2,7,12,15,17,22,26]
private noncomputable def box170 : List (Fin 29) := [2,5,10,16,20,22,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(58,box55),(29,box24),(174,box56),(29,box161),(29,box162),(174,box160),(29,box163),(29,box164),(29,box165),(29,box166),(58,box167),(116,box168),(29,box169),(29,box170)] [] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box171 : List (Fin 29) := [4,7,8,9,17,22,28]
private noncomputable def pos40 := box171 :: pos38
private noncomputable def neg40 := box171 :: neg15
private noncomputable def mask40 := fullMask 1 box171 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box171 ||| a) eq38
private noncomputable def box172 : List (Fin 29) := [4,7,8,14,16,22,28]
private noncomputable def box173 : List (Fin 29) := [2,5,12,14,16,26,27]
private noncomputable def box174 : List (Fin 29) := [2,8,10,13,16,24,27]
private noncomputable def box175 : List (Fin 29) := [2,6,10,14,17,24,27]
private noncomputable def box176 : List (Fin 29) := [3,5,10,14,19,22,26]
private noncomputable def box177 : List (Fin 29) := [5,9,10,14,16,21,24]
private noncomputable def box178 : List (Fin 29) := [2,5,7,15,22,23,28]
private noncomputable def box179 : List (Fin 29) := [2,5,14,15,17,21,28]
private noncomputable def box180 : List (Fin 29) := [2,5,10,16,21,23,25]
private noncomputable def box181 : List (Fin 29) := [2,5,9,14,21,22,28]
private noncomputable def box182 : List (Fin 29) := [2,6,10,14,20,22,26]
private noncomputable def box183 : List (Fin 29) := [2,7,12,14,16,23,26]
private noncomputable def box184 : List (Fin 29) := [4,8,10,14,15,21,26]
private noncomputable def box185 : List (Fin 29) := [3,5,13,16,17,21,26]
private noncomputable def box186 : List (Fin 29) := [3,5,6,14,21,24,28]
private noncomputable def box187 : List (Fin 29) := [2,4,8,14,21,24,28]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(4756,box56),(638,box24),(1102,box10),(4582,box55),(290,box9),(261,box172),(4118,box171),(116,box173),(116,box174),(696,box175),(116,box176),(928,box177),(203,box178),(58,box179),(2349,box180),(638,box181),(348,box182),(812,box183),(203,box184),(812,box185),(58,box186),(348,box187)] [] 5684
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box188 : List (Fin 29) := [1,8,12,14,18,22,24]
private noncomputable def box189 : List (Fin 29) := [1,8,12,14,16,20,27]
private noncomputable def box190 : List (Fin 29) := [1,8,11,16,17,20,26]
private noncomputable def box191 : List (Fin 29) := [2,4,6,12,22,26,28]
private noncomputable def box192 : List (Fin 29) := [3,6,11,15,18,21,23]
private noncomputable def box193 : List (Fin 29) := [4,5,12,16,19,20,23]
private noncomputable def box194 : List (Fin 29) := [3,6,13,14,19,20,23]
private noncomputable def box195 : List (Fin 29) := [5,6,9,15,20,22,23]
private noncomputable def box196 : List (Fin 29) := [3,7,12,14,18,20,23]
private noncomputable def box197 : List (Fin 29) := [5,8,10,12,14,19,28]
private noncomputable def box198 : List (Fin 29) := [2,4,9,16,18,22,28]
private noncomputable def box199 : List (Fin 29) := [4,8,9,14,16,22,25]
private noncomputable def box200 : List (Fin 29) := [4,8,9,15,16,21,25]
private noncomputable def box201 : List (Fin 29) := [2,7,8,13,20,24,26]
private noncomputable def box202 : List (Fin 29) := [3,5,8,12,22,24,26]
private noncomputable def box203 : List (Fin 29) := [3,5,7,13,23,24,26]
private noncomputable def box204 : List (Fin 29) := [1,5,12,15,17,21,28]
private noncomputable def box205 : List (Fin 29) := [2,5,9,14,17,24,28]
private noncomputable def box206 : List (Fin 29) := [1,4,10,15,17,24,28]
private noncomputable def box207 : List (Fin 29) := [2,5,10,14,17,22,28]
private noncomputable def box208 : List (Fin 29) := [4,7,9,12,18,21,26]
private noncomputable def box209 : List (Fin 29) := [4,6,10,14,17,19,26]
private noncomputable def box210 : List (Fin 29) := [4,6,9,14,17,20,27]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(7482,box188),(13079,box189),(1160,box190),(18995,box191),(6670,box192),(116,box193),(957,box194),(13833,box195),(986,box196),(2552,box197),(1073,box198),(11426,box199),(6090,box200),(44399,box9),(21605,box201),(13949,box202),(696,box203),(54085,box56),(10527,box204),(25085,box205),(8526,box206),(10585,box207),(15428,box55),(9657,box208),(11281,box209),(10179,box210)] [] 77343
private theorem checked42 : leaf42.checkCount tally 6 376740 mask40 pos40 neg15 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq40 checked42
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg15 := SignCertificate.splitExcludes box171 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg15 := SignCertificate.splitExcludes box160 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg15 := SignCertificate.splitExcludes box145 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg15 := SignCertificate.splitExcludes box131 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg15 := SignCertificate.splitExcludes box123 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg15 := SignCertificate.splitExcludes box116 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg15 := SignCertificate.splitExcludes box108 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg15 := SignCertificate.splitExcludes box102 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg15 := SignCertificate.splitExcludes box95 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg15 := SignCertificate.splitExcludes box81 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg15 := SignCertificate.splitExcludes box67 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg15 := SignCertificate.splitExcludes box61 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos12 neg15 := SignCertificate.splitExcludes box57 (by decide) ok18 ok17
private noncomputable def box211 : List (Fin 29) := [2,4,9,12,14,22,27]
private noncomputable def pos43 := box211 :: pos15
private noncomputable def neg43 := box211 :: neg14
private noncomputable def mask43 : Nat := unionDigits% 29 1 1 seedMask [2,5,8,9,15,17,28] [2,6,9,11,15,20,23] [1,4,8,13,17,20,26] [1,3,6,12,13,22,28] [1,2,5,12,19,23,27] [3,6,8,11,13,21,23] [0,3,11,13,18,23,27] [2,4,9,12,14,22,27]
private theorem cached43 : fullMask 1 box211 ||| mask15 = mask43 := by decide +kernel
private theorem eq43 : fullUnion 1 pos43 = mask43 := (congrArg (fun a => fullMask 1 box211 ||| a) eq15).trans cached43
private noncomputable def box212 : List (Fin 29) := [3,5,8,15,20,24,28]
private noncomputable def box213 : List (Fin 29) := [3,7,13,17,22,23,24]
private noncomputable def box214 : List (Fin 29) := [4,7,8,16,17,23,28]
private noncomputable def box215 : List (Fin 29) := [3,6,8,13,20,24,28]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(58,box10),(261,box211),(145,box55),(203,box9),(58,box212),(29,box213),(29,box214),(58,box215)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask15 pos15 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos15 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq15 checked44
private noncomputable def box216 : List (Fin 29) := [1,3,4,12,16,24,28]
private noncomputable def pos45 := box216 :: pos43
private noncomputable def neg45 := box216 :: neg14
private noncomputable def mask45 := fullMask 1 box216 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box216 ||| a) eq43
private noncomputable def box217 : List (Fin 29) := [2,8,11,14,21,23,26]
private noncomputable def box218 : List (Fin 29) := [2,8,11,14,19,23,27]
private noncomputable def box219 : List (Fin 29) := [2,8,12,15,18,22,27]
private noncomputable def box220 : List (Fin 29) := [8,9,13,14,21,22,23]
private noncomputable def box221 : List (Fin 29) := [5,8,9,14,19,22,26]
private noncomputable def box222 : List (Fin 29) := [5,7,9,14,17,23,27]
private noncomputable def box223 : List (Fin 29) := [4,8,10,13,17,22,27]
private noncomputable def box224 : List (Fin 29) := [4,7,10,13,18,22,27]
private noncomputable def box225 : List (Fin 29) := [5,7,11,13,18,22,26]
private noncomputable def box226 : List (Fin 29) := [2,9,13,14,21,22,26]
private noncomputable def box227 : List (Fin 29) := [4,6,9,13,21,23,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(58,box217),(116,box218),(29,box219),(348,box9),(435,box55),(609,box216),(87,box220),(87,box221),(174,box222),(145,box24),(87,box223),(29,box224),(58,box225),(87,box226),(174,box227)] [] 609
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box228 : List (Fin 29) := [3,5,8,9,13,22,28]
private noncomputable def pos47 := box228 :: pos45
private noncomputable def neg47 := box228 :: neg14
private noncomputable def mask47 := fullMask 1 box228 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box228 ||| a) eq45
private noncomputable def box229 : List (Fin 29) := [2,8,11,16,17,23,27]
private noncomputable def box230 : List (Fin 29) := [4,7,11,15,21,23,24]
private noncomputable def box231 : List (Fin 29) := [2,7,13,16,17,23,27]
private noncomputable def box232 : List (Fin 29) := [2,6,12,17,18,23,27]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(174,box10),(203,box228),(58,box229),(116,box55),(145,box9),(29,box230),(29,box231),(87,box232)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box233 : List (Fin 29) := [3,5,7,13,16,22,23]
private noncomputable def pos49 := box233 :: pos47
private noncomputable def neg49 := box233 :: neg14
private noncomputable def mask49 := fullMask 1 box233 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box233 ||| a) eq47
private noncomputable def box234 : List (Fin 29) := [2,8,9,11,21,26,28]
private noncomputable def box235 : List (Fin 29) := [2,8,10,12,17,27,28]
private noncomputable def box236 : List (Fin 29) := [2,6,9,15,18,24,28]
private noncomputable def box237 : List (Fin 29) := [2,5,9,16,18,26,28]
private noncomputable def box238 : List (Fin 29) := [2,4,11,14,20,26,28]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(116,box234),(290,box10),(464,box233),(145,box9),(145,box24),(232,box55),(116,box235),(29,box236),(87,box237),(58,box238)] [] 406
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box239 : List (Fin 29) := [0,6,8,12,19,23,27]
private noncomputable def pos51 := box239 :: pos49
private noncomputable def neg51 := box239 :: neg14
private noncomputable def mask51 := fullMask 1 box239 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box239 ||| a) eq49
private noncomputable def box240 : List (Fin 29) := [2,5,10,14,16,18,24]
private noncomputable def pos52 := box240 :: pos49
private noncomputable def neg52 := box240 :: neg51
private noncomputable def mask52 := fullMask 1 box240 ||| mask49
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box240 ||| a) eq49
private noncomputable def box241 : List (Fin 29) := [3,6,10,15,20,23,26]
private noncomputable def box242 : List (Fin 29) := [3,8,9,16,20,22,26]
private noncomputable def box243 : List (Fin 29) := [3,7,9,19,20,22,26]
private noncomputable def box244 : List (Fin 29) := [2,3,10,17,22,26,28]
private noncomputable def box245 : List (Fin 29) := [3,4,8,16,21,25,28]
private noncomputable def box246 : List (Fin 29) := [1,4,11,17,20,26,28]
private noncomputable def box247 : List (Fin 29) := [3,9,11,13,17,22,27]
private noncomputable def box248 : List (Fin 29) := [3,4,9,13,21,27,28]
private noncomputable def box249 : List (Fin 29) := [4,7,9,13,17,22,28]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(58,box241),(783,box10),(1827,box240),(290,box242),(145,box243),(1769,box239),(435,box244),(58,box245),(116,box246),(986,box55),(232,box247),(174,box248),(696,box249)] [] 1827
private theorem checked53 : leaf53.checkCount tally 6 376740 mask49 pos49 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos49 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq49 checked53
private noncomputable def box250 : List (Fin 29) := [2,4,7,9,18,22,26]
private noncomputable def pos54 := box250 :: pos52
private noncomputable def neg54 := box250 :: neg51
private noncomputable def mask54 := fullMask 1 box250 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box250 ||| a) eq52
private noncomputable def box251 : List (Fin 29) := [3,8,11,13,16,22,28]
private noncomputable def box252 : List (Fin 29) := [3,7,10,13,17,23,28]
private noncomputable def box253 : List (Fin 29) := [1,8,12,16,17,23,28]
private noncomputable def box254 : List (Fin 29) := [5,9,13,14,17,21,24]
private noncomputable def box255 : List (Fin 29) := [3,5,10,15,17,24,28]
private noncomputable def box256 : List (Fin 29) := [3,8,10,14,17,21,28]
private noncomputable def box257 : List (Fin 29) := [1,9,13,16,17,24,27]
private noncomputable def box258 : List (Fin 29) := [3,9,13,14,16,23,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(116,box10),(232,box250),(58,box251),(29,box252),(203,box55),(58,box253),(29,box254),(29,box255),(29,box256),(29,box257),(29,box258)] [] 203
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box259 : List (Fin 29) := [3,5,9,10,16,18,28]
private noncomputable def pos56 := box259 :: pos54
private noncomputable def neg56 := box259 :: neg51
private noncomputable def mask56 := fullMask 1 box259 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box259 ||| a) eq54
private noncomputable def box260 : List (Fin 29) := [3,6,11,16,20,23,25]
private noncomputable def box261 : List (Fin 29) := [2,8,16,17,19,21,25]
private noncomputable def box262 : List (Fin 29) := [4,9,11,17,21,22,23]
private noncomputable def box263 : List (Fin 29) := [3,11,14,16,21,22,23]
private noncomputable def box264 : List (Fin 29) := [4,8,11,14,17,22,25]
private noncomputable def box265 : List (Fin 29) := [3,7,14,16,17,21,26]
private noncomputable def box266 : List (Fin 29) := [2,7,13,16,17,22,27]
private noncomputable def box267 : List (Fin 29) := [5,7,12,16,17,23,24]
private noncomputable def box268 : List (Fin 29) := [5,8,11,16,17,22,24]
private noncomputable def box269 : List (Fin 29) := [2,8,13,15,17,23,26]
private noncomputable def box270 : List (Fin 29) := [2,8,14,16,22,23,24]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(290,box260),(7714,box10),(8120,box259),(6525,box239),(232,box261),(406,box9),(7163,box55),(377,box262),(29,box263),(435,box264),(87,box265),(2407,box266),(174,box267),(232,box268),(725,box269),(406,box270)] [] 8526
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box271 : List (Fin 29) := [3,7,10,13,16,18,21]
private noncomputable def pos58 := box271 :: pos56
private noncomputable def neg58 := box271 :: neg51
private noncomputable def mask58 := fullMask 1 box271 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box271 ||| a) eq56
private noncomputable def box272 : List (Fin 29) := [2,5,11,17,21,24,26]
private noncomputable def box273 : List (Fin 29) := [2,5,9,14,21,24,28]
private noncomputable def box274 : List (Fin 29) := [1,4,9,17,23,25,28]
private noncomputable def box275 : List (Fin 29) := [2,5,11,14,17,26,28]
private noncomputable def box276 : List (Fin 29) := [2,5,9,15,21,25,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(87,box10),(232,box271),(29,box272),(145,box239),(58,box273),(87,box274),(58,box275),(29,box24),(58,box55),(58,box276)] [] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box277 : List (Fin 29) := [5,7,9,10,15,18,22]
private noncomputable def pos60 := box277 :: pos58
private noncomputable def neg60 := box277 :: neg51
private noncomputable def mask60 : Nat := unionDigits% 29 1 1 mask43 [1,3,4,12,16,24,28] [3,5,8,9,13,22,28] [3,5,7,13,16,22,23] [2,5,10,14,16,18,24] [2,4,7,9,18,22,26] [3,5,9,10,16,18,28] [3,7,10,13,16,18,21] [5,7,9,10,15,18,22]
private theorem cached60 : fullMask 1 box277 ||| mask58 = mask60 := by decide +kernel
private theorem eq60 : fullUnion 1 pos60 = mask60 := (congrArg (fun a => fullMask 1 box277 ||| a) eq58).trans cached60
private noncomputable def box278 : List (Fin 29) := [3,7,9,16,17,23,27]
private noncomputable def box279 : List (Fin 29) := [3,4,10,12,22,25,28]
private noncomputable def box280 : List (Fin 29) := [3,6,8,14,18,24,28]
private noncomputable def box281 : List (Fin 29) := [2,3,13,15,20,25,28]
private noncomputable def box282 : List (Fin 29) := [2,3,11,17,22,24,28]
private noncomputable def box283 : List (Fin 29) := [1,3,14,16,21,25,28]
private noncomputable def box284 : List (Fin 29) := [2,3,11,16,21,25,28]
private noncomputable def box285 : List (Fin 29) := [2,3,15,17,22,23,28]
private noncomputable def box286 : List (Fin 29) := [2,8,12,16,17,21,27]
private noncomputable def box287 : List (Fin 29) := [3,6,10,16,17,23,27]
private noncomputable def box288 : List (Fin 29) := [3,6,12,16,17,23,26]
private noncomputable def box289 : List (Fin 29) := [1,8,11,15,17,23,28]
private noncomputable def box290 : List (Fin 29) := [2,5,13,16,17,23,28]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(87,box278),(3973,box277),(116,box279),(3944,box10),(87,box280),(29,box281),(116,box282),(435,box283),(2726,box284),(2813,box239),(87,box285),(899,box286),(261,box287),(116,box288),(261,box289),(203,box290),(667,box55)] [] 4060
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box291 : List (Fin 29) := [2,6,9,11,13,20,26]
private noncomputable def pos62 := box291 :: pos60
private noncomputable def neg62 := box291 :: neg51
private noncomputable def mask62 := fullMask 1 box291 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box291 ||| a) eq60
private noncomputable def box292 : List (Fin 29) := [3,5,13,17,21,22,25]
private noncomputable def box293 : List (Fin 29) := [3,5,11,16,17,22,28]
private noncomputable def box294 : List (Fin 29) := [1,3,13,17,22,24,28]
private noncomputable def box295 : List (Fin 29) := [3,4,12,15,18,23,28]
private noncomputable def box296 : List (Fin 29) := [3,8,13,15,18,22,24]
private noncomputable def box297 : List (Fin 29) := [1,5,8,17,22,24,28]
private noncomputable def box298 : List (Fin 29) := [4,5,10,14,17,23,28]
private noncomputable def box299 : List (Fin 29) := [2,5,8,16,21,23,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(203,box291),(116,box10),(87,box239),(145,box9),(58,box292),(29,box293),(29,box294),(29,box295),(29,box296),(29,box297),(58,box298),(29,box299)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box300 : List (Fin 29) := [2,8,10,13,14,17,24]
private noncomputable def pos64 := box300 :: pos62
private noncomputable def neg64 := box300 :: neg51
private noncomputable def mask64 := fullMask 1 box300 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box300 ||| a) eq62
private noncomputable def box301 : List (Fin 29) := [3,5,12,15,18,22,27]
private noncomputable def box302 : List (Fin 29) := [1,5,11,17,21,22,28]
private noncomputable def box303 : List (Fin 29) := [1,4,9,15,22,25,28]
private noncomputable def box304 : List (Fin 29) := [3,4,9,16,20,23,28]
private noncomputable def box305 : List (Fin 29) := [2,4,7,17,20,26,28]
private noncomputable def box306 : List (Fin 29) := [3,4,7,18,22,26,27]
private noncomputable def box307 : List (Fin 29) := [4,5,11,13,17,23,28]
private noncomputable def box308 : List (Fin 29) := [4,5,7,12,20,26,28]
private noncomputable def box309 : List (Fin 29) := [3,5,9,18,21,22,27]
private noncomputable def box310 : List (Fin 29) := [3,5,11,16,21,22,26]
private noncomputable def box311 : List (Fin 29) := [3,5,7,16,21,23,28]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(58,box301),(29,box302),(145,box9),(203,box55),(377,box300),(116,box303),(203,box239),(29,box304),(29,box305),(58,box306),(29,box307),(29,box308),(116,box10),(87,box309),(29,box310),(145,box311)] [] 406
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box312 : List (Fin 29) := [1,2,9,10,14,26,27]
private noncomputable def pos66 := box312 :: pos64
private noncomputable def neg66 := box312 :: neg51
private noncomputable def mask66 := fullMask 1 box312 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box312 ||| a) eq64
private noncomputable def box313 : List (Fin 29) := [4,8,12,15,17,22,24]
private noncomputable def box314 : List (Fin 29) := [4,8,12,17,18,22,23]
private noncomputable def box315 : List (Fin 29) := [4,7,12,15,18,22,24]
private noncomputable def box316 : List (Fin 29) := [5,7,13,16,17,21,24]
private noncomputable def box317 : List (Fin 29) := [4,5,7,16,18,24,28]
private noncomputable def box318 : List (Fin 29) := [3,4,13,16,18,22,28]
private noncomputable def box319 : List (Fin 29) := [3,4,12,17,18,22,28]
private noncomputable def box320 : List (Fin 29) := [3,5,8,16,21,22,28]
private noncomputable def box321 : List (Fin 29) := [3,5,13,16,21,22,25]
private noncomputable def box322 : List (Fin 29) := [4,7,13,17,20,21,23]
private noncomputable def box323 : List (Fin 29) := [3,7,13,17,19,21,24]
private noncomputable def box324 : List (Fin 29) := [4,7,13,15,18,21,24]
private noncomputable def box325 : List (Fin 29) := [3,5,11,13,17,24,28]
private noncomputable def box326 : List (Fin 29) := [5,7,12,16,20,21,23]
private noncomputable def box327 : List (Fin 29) := [3,6,12,16,20,23,24]
private noncomputable def box328 : List (Fin 29) := [3,5,7,14,20,24,28]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(290,box239),(493,box55),(812,box312),(87,box313),(232,box314),(58,box315),(116,box296),(87,box316),(174,box317),(29,box318),(29,box319),(87,box320),(174,box321),(174,box322),(29,box323),(29,box324),(174,box325),(145,box9),(87,box326),(29,box327),(29,box328)] [] 812
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box329 : List (Fin 29) := [3,5,11,14,15,17,26]
private noncomputable def pos68 := box329 :: pos66
private noncomputable def neg68 := box329 :: neg51
private noncomputable def mask68 := fullMask 1 box329 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box329 ||| a) eq66
private noncomputable def box330 : List (Fin 29) := [2,5,12,19,20,23,25]
private noncomputable def box331 : List (Fin 29) := [2,6,7,15,20,24,28]
private noncomputable def box332 : List (Fin 29) := [2,8,10,17,18,22,26]
private noncomputable def box333 : List (Fin 29) := [4,8,9,18,20,22,24]
private noncomputable def box334 : List (Fin 29) := [3,4,10,16,20,22,28]
private noncomputable def box335 : List (Fin 29) := [2,4,9,17,22,24,27]
private noncomputable def box336 : List (Fin 29) := [2,4,9,14,21,24,28]
private noncomputable def box337 : List (Fin 29) := [2,10,12,15,20,22,24]
private noncomputable def box338 : List (Fin 29) := [4,9,11,13,19,22,24]
private noncomputable def box339 : List (Fin 29) := [2,5,9,12,22,24,28]
private noncomputable def box340 : List (Fin 29) := [3,4,9,13,21,24,28]
private noncomputable def box341 : List (Fin 29) := [4,8,9,13,18,20,28]
private noncomputable def box342 : List (Fin 29) := [2,4,12,15,20,22,28]
private noncomputable def box343 : List (Fin 29) := [2,3,9,18,20,25,28]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(58,box330),(174,box331),(6931,box329),(1508,box10),(9280,box239),(899,box332),(7598,box9),(232,box333),(464,box334),(1131,box335),(899,box336),(377,box337),(957,box338),(2349,box339),(1711,box340),(377,box341),(2059,box342),(1450,box55),(232,box343)] [] 9338
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box344 : List (Fin 29) := [2,3,5,14,22,24,26]
private noncomputable def pos70 := box344 :: pos68
private noncomputable def neg70 := box344 :: neg51
private noncomputable def mask70 := fullMask 1 box344 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box344 ||| a) eq68
private noncomputable def box345 : List (Fin 29) := [4,9,12,13,15,20,28]
private noncomputable def box346 : List (Fin 29) := [4,8,11,13,16,21,27]
private noncomputable def box347 : List (Fin 29) := [4,9,10,13,16,20,28]
private noncomputable def box348 : List (Fin 29) := [4,9,13,15,17,20,24]
private noncomputable def box349 : List (Fin 29) := [4,9,11,15,17,18,28]
private noncomputable def box350 : List (Fin 29) := [2,9,11,14,17,20,28]
private noncomputable def box351 : List (Fin 29) := [4,7,9,13,16,22,28]
private noncomputable def box352 : List (Fin 29) := [1,7,11,15,17,23,28]
private noncomputable def box353 : List (Fin 29) := [3,5,12,13,17,23,28]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(58,box55),(145,box9),(145,box239),(174,box344),(29,box345),(58,box346),(29,box347),(29,box348),(29,box24),(29,box349),(29,box350),(29,box351),(29,box352),(29,box353)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box354 : List (Fin 29) := [2,4,8,9,13,26,28]
private noncomputable def pos72 := box354 :: pos70
private noncomputable def neg72 := box354 :: neg51
private noncomputable def mask72 := fullMask 1 box354 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box354 ||| a) eq70
private noncomputable def box355 : List (Fin 29) := [2,5,7,14,21,24,28]
private noncomputable def box356 : List (Fin 29) := [1,5,11,17,21,24,26]
private noncomputable def box357 : List (Fin 29) := [3,9,11,14,18,22,24]
private noncomputable def box358 : List (Fin 29) := [2,5,10,15,17,23,28]
private noncomputable def box359 : List (Fin 29) := [3,5,10,14,17,23,28]
private noncomputable def box360 : List (Fin 29) := [3,5,14,16,20,23,24]
private noncomputable def box361 : List (Fin 29) := [3,5,12,15,17,22,27]
private noncomputable def box362 : List (Fin 29) := [3,5,14,17,21,22,24]
private noncomputable def box363 : List (Fin 29) := [4,5,11,13,17,22,28]
private noncomputable def box364 : List (Fin 29) := [2,7,12,16,20,22,24]
private noncomputable def box365 : List (Fin 29) := [4,7,12,15,17,21,24]
private noncomputable def box366 : List (Fin 29) := [2,6,11,14,17,23,27]
private noncomputable def box367 : List (Fin 29) := [4,11,13,14,17,21,23]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(29,box355),(87,box356),(986,box10),(2088,box55),(2233,box239),(3132,box9),(2668,box354),(1131,box357),(667,box358),(551,box359),(464,box360),(1363,box361),(754,box362),(348,box363),(667,box364),(145,box365),(232,box366),(116,box367)] [] 4263
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box368 : List (Fin 29) := [1,3,5,16,20,23,28]
private noncomputable def pos74 := box368 :: pos72
private noncomputable def neg74 := box368 :: neg51
private noncomputable def mask74 := fullMask 1 box368 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box368 ||| a) eq72
private noncomputable def box369 : List (Fin 29) := [2,4,11,14,18,24,28]
private noncomputable def box370 : List (Fin 29) := [3,5,10,12,17,24,28]
private noncomputable def box371 : List (Fin 29) := [4,9,10,14,15,22,26]
private noncomputable def box372 : List (Fin 29) := [4,9,10,13,15,21,27]
private noncomputable def box373 : List (Fin 29) := [2,7,12,14,17,22,26]
private noncomputable def box374 : List (Fin 29) := [2,9,12,14,17,22,25]
private noncomputable def box375 : List (Fin 29) := [2,8,11,13,18,22,26]
private noncomputable def box376 : List (Fin 29) := [4,7,11,14,18,21,24]
private noncomputable def box377 : List (Fin 29) := [4,9,11,15,17,19,25]
private noncomputable def box378 : List (Fin 29) := [3,7,9,13,17,21,28]
private noncomputable def box379 : List (Fin 29) := [4,7,9,13,15,24,27]
private noncomputable def box380 : List (Fin 29) := [3,6,9,13,18,21,28]
private noncomputable def box381 : List (Fin 29) := [4,6,9,15,17,22,26]
private noncomputable def box382 : List (Fin 29) := [4,6,9,13,17,22,27]
private noncomputable def box383 : List (Fin 29) := [5,8,10,14,17,19,26]
private noncomputable def box384 : List (Fin 29) := [2,8,9,13,17,24,27]
private noncomputable def box385 : List (Fin 29) := [2,5,10,14,18,24,27]
private noncomputable def box386 : List (Fin 29) := [3,7,10,14,17,22,26]
private noncomputable def box387 : List (Fin 29) := [4,7,10,13,17,21,26]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(116,box369),(87,box370),(319,box9),(638,box55),(145,box24),(841,box239),(1305,box368),(232,box371),(87,box372),(145,box373),(551,box374),(522,box375),(232,box376),(116,box377),(29,box378),(377,box379),(87,box380),(29,box381),(29,box382),(29,box383),(87,box384),(203,box385),(116,box386),(406,box387)] [] 1624
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box388 : List (Fin 29) := [2,5,11,13,18,21,26]
private noncomputable def pos76 := box388 :: pos74
private noncomputable def neg76 := box388 :: neg51
private noncomputable def mask76 : Nat := unionDigits% 29 1 1 mask60 [2,6,9,11,13,20,26] [2,8,10,13,14,17,24] [1,2,9,10,14,26,27] [3,5,11,14,15,17,26] [2,3,5,14,22,24,26] [2,4,8,9,13,26,28] [1,3,5,16,20,23,28] [2,5,11,13,18,21,26]
private theorem cached76 : fullMask 1 box388 ||| mask74 = mask76 := by decide +kernel
private theorem eq76 : fullUnion 1 pos76 = mask76 := (congrArg (fun a => fullMask 1 box388 ||| a) eq74).trans cached76
private noncomputable def box389 : List (Fin 29) := [3,7,9,13,15,23,28]
private noncomputable def box390 : List (Fin 29) := [3,7,13,14,16,22,25]
private noncomputable def box391 : List (Fin 29) := [4,7,10,15,17,21,24]
private noncomputable def box392 : List (Fin 29) := [3,5,9,13,17,23,28]
private noncomputable def box393 : List (Fin 29) := [3,5,9,15,17,22,28]
private noncomputable def box394 : List (Fin 29) := [3,7,11,15,17,22,24]
private noncomputable def box395 : List (Fin 29) := [3,8,10,16,17,22,24]
private noncomputable def box396 : List (Fin 29) := [4,8,11,14,16,22,24]
private noncomputable def box397 : List (Fin 29) := [2,5,10,15,17,24,27]
private noncomputable def box398 : List (Fin 29) := [2,5,8,14,20,24,27]
private noncomputable def box399 : List (Fin 29) := [1,4,9,14,20,25,28]
private noncomputable def box400 : List (Fin 29) := [3,4,10,14,17,24,28]
private noncomputable def box401 : List (Fin 29) := [2,4,10,15,20,23,27]
private noncomputable def box402 : List (Fin 29) := [1,7,10,14,17,22,28]
private noncomputable def box403 : List (Fin 29) := [4,7,9,13,17,20,27]
private noncomputable def box404 : List (Fin 29) := [2,7,9,15,16,22,28]
private noncomputable def box405 : List (Fin 29) := [3,6,9,14,16,24,27]
private noncomputable def box406 : List (Fin 29) := [3,7,10,15,17,22,25]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(986,box239),(899,box388),(58,box389),(87,box390),(58,box391),(522,box9),(522,box10),(203,box392),(261,box393),(319,box55),(145,box394),(348,box395),(58,box396),(29,box397),(29,box398),(406,box399),(116,box400),(174,box401),(87,box402),(87,box403),(290,box404),(116,box405),(87,box406)] [] 1421
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box407 : List (Fin 29) := [1,8,13,16,17,21,24]
private noncomputable def box408 : List (Fin 29) := [2,9,11,12,17,22,26]
private noncomputable def box409 : List (Fin 29) := [3,4,7,13,21,23,28]
private noncomputable def box410 : List (Fin 29) := [3,5,7,11,20,25,27]
private noncomputable def box411 : List (Fin 29) := [4,5,9,16,18,22,25]
private noncomputable def box412 : List (Fin 29) := [4,5,9,12,16,22,28]
private noncomputable def box413 : List (Fin 29) := [3,6,8,12,17,23,27]
private noncomputable def box414 : List (Fin 29) := [1,3,9,14,22,24,28]
private noncomputable def box415 : List (Fin 29) := [1,6,9,13,17,23,28]
private noncomputable def box416 : List (Fin 29) := [2,5,9,14,18,24,27]
private noncomputable def box417 : List (Fin 29) := [2,3,11,15,21,23,27]
private noncomputable def box418 : List (Fin 29) := [3,5,9,13,18,23,27]
private noncomputable def box419 : List (Fin 29) := [3,5,10,13,17,23,27]
private noncomputable def box420 : List (Fin 29) := [2,5,10,15,16,24,27]
private noncomputable def box421 : List (Fin 29) := [1,5,11,15,18,23,27]
private noncomputable def box422 : List (Fin 29) := [2,5,8,14,17,23,28]
private noncomputable def box423 : List (Fin 29) := [2,8,10,14,17,21,26]
private noncomputable def box424 : List (Fin 29) := [2,7,11,14,15,22,27]
private noncomputable def box425 : List (Fin 29) := [3,7,10,14,17,22,24]
private noncomputable def box426 : List (Fin 29) := [2,7,8,13,17,22,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(145,box407),(638,box408),(1450,box409),(348,box410),(435,box411),(1624,box412),(3306,box9),(2987,box10),(464,box413),(4437,box55),(377,box414),(812,box415),(783,box239),(870,box416),(754,box417),(1740,box418),(232,box419),(986,box420),(145,box421),(116,box422),(841,box423),(174,box424),(1131,box425),(2117,box426)] [] 6496
private theorem checked78 : leaf78.checkCount tally 6 376740 mask76 pos76 neg51 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq76 checked78
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg51 := SignCertificate.splitExcludes box388 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg51 := SignCertificate.splitExcludes box368 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg51 := SignCertificate.splitExcludes box354 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg51 := SignCertificate.splitExcludes box344 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg51 := SignCertificate.splitExcludes box329 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg51 := SignCertificate.splitExcludes box312 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg51 := SignCertificate.splitExcludes box300 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg51 := SignCertificate.splitExcludes box291 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg51 := SignCertificate.splitExcludes box277 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg51 := SignCertificate.splitExcludes box271 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg51 := SignCertificate.splitExcludes box259 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg51 := SignCertificate.splitExcludes box250 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.splitExcludes box240 (by decide) ok54 ok53
private noncomputable def box427 : List (Fin 29) := [2,5,8,10,16,18,28]
private noncomputable def pos79 := box427 :: pos51
private noncomputable def neg79 := box427 :: neg14
private noncomputable def mask79 := fullMask 1 box427 ||| mask51
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box427 ||| a) eq51
private noncomputable def box428 : List (Fin 29) := [3,12,13,17,19,22,23]
private noncomputable def box429 : List (Fin 29) := [5,7,12,13,17,21,26]
private noncomputable def box430 : List (Fin 29) := [1,7,13,16,21,22,27]
private noncomputable def box431 : List (Fin 29) := [3,8,9,16,17,23,27]
private noncomputable def box432 : List (Fin 29) := [3,7,9,13,21,23,27]
private noncomputable def box433 : List (Fin 29) := [3,7,14,17,18,23,24]
private noncomputable def box434 : List (Fin 29) := [3,6,11,15,17,23,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(377,box10),(406,box427),(29,box428),(29,box429),(29,box430),(58,box9),(348,box55),(87,box431),(232,box432),(29,box433),(29,box434),(29,box127)] [] 406
private theorem checked80 : leaf80.checkCount tally 6 376740 mask51 pos51 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos51 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq51 checked80
private noncomputable def box435 : List (Fin 29) := [2,7,9,13,16,18,22]
private noncomputable def pos81 := box435 :: pos79
private noncomputable def neg81 := box435 :: neg14
private noncomputable def mask81 := fullMask 1 box435 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box435 ||| a) eq79
private noncomputable def box436 : List (Fin 29) := [3,5,10,11,23,25,28]
private noncomputable def box437 : List (Fin 29) := [3,5,8,12,21,27,28]
private noncomputable def box438 : List (Fin 29) := [1,5,10,17,23,25,27]
private noncomputable def box439 : List (Fin 29) := [4,5,8,15,21,24,27]
private noncomputable def box440 : List (Fin 29) := [1,5,8,16,22,27,28]
private noncomputable def box441 : List (Fin 29) := [1,4,10,16,21,26,28]
private noncomputable def box442 : List (Fin 29) := [3,6,10,12,17,26,28]
private noncomputable def box443 : List (Fin 29) := [3,6,8,15,21,24,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(145,box10),(261,box435),(58,box436),(29,box437),(145,box55),(29,box438),(29,box439),(58,box440),(29,box441),(29,box442),(29,box443)] [] 203
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box444 : List (Fin 29) := [5,6,8,9,13,20,23]
private noncomputable def pos83 := box444 :: pos81
private noncomputable def neg83 := box444 :: neg14
private noncomputable def mask83 := fullMask 1 box444 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box444 ||| a) eq81
private noncomputable def box445 : List (Fin 29) := [2,7,11,15,17,22,28]
private noncomputable def box446 : List (Fin 29) := [2,3,12,16,22,24,28]
private noncomputable def box447 : List (Fin 29) := [2,3,11,18,19,27,28]
private noncomputable def box448 : List (Fin 29) := [2,3,11,15,21,26,28]
private noncomputable def box449 : List (Fin 29) := [2,3,13,17,23,25,27]
private noncomputable def box450 : List (Fin 29) := [2,3,14,17,21,26,27]
private noncomputable def box451 : List (Fin 29) := [1,9,11,16,17,23,28]
private noncomputable def box452 : List (Fin 29) := [3,4,10,16,17,27,28]
private noncomputable def box453 : List (Fin 29) := [3,5,13,15,17,22,28]
private noncomputable def box454 : List (Fin 29) := [2,9,11,15,17,22,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(696,box10),(725,box444),(116,box445),(116,box446),(29,box447),(290,box448),(29,box449),(145,box450),(87,box24),(696,box9),(58,box451),(116,box452),(87,box453),(87,box55),(87,box454)] [] 812
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box455 : List (Fin 29) := [1,3,8,10,14,24,28]
private noncomputable def pos85 := box455 :: pos83
private noncomputable def neg85 := box455 :: neg14
private noncomputable def mask85 : Nat := unionDigits% 29 1 1 mask43 [1,3,4,12,16,24,28] [3,5,8,9,13,22,28] [3,5,7,13,16,22,23] [0,6,8,12,19,23,27] [2,5,8,10,16,18,28] [2,7,9,13,16,18,22] [5,6,8,9,13,20,23] [1,3,8,10,14,24,28]
private theorem cached85 : fullMask 1 box455 ||| mask83 = mask85 := by decide +kernel
private theorem eq85 : fullUnion 1 pos85 = mask85 := (congrArg (fun a => fullMask 1 box455 ||| a) eq83).trans cached85
private noncomputable def box456 : List (Fin 29) := [5,8,9,13,17,22,27]
private noncomputable def box457 : List (Fin 29) := [4,7,9,13,18,23,27]
private noncomputable def box458 : List (Fin 29) := [2,7,12,16,17,22,27]
private noncomputable def box459 : List (Fin 29) := [2,4,12,17,21,23,27]
private noncomputable def box460 : List (Fin 29) := [2,5,11,17,21,23,26]
private noncomputable def box461 : List (Fin 29) := [5,9,13,16,17,21,23]
private noncomputable def box462 : List (Fin 29) := [4,7,10,13,18,22,26]
private noncomputable def box463 : List (Fin 29) := [3,5,13,16,18,23,26]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(58,box125),(203,box455),(87,box9),(203,box55),(29,box456),(58,box457),(29,box458),(29,box459),(58,box460),(29,box461),(29,box462),(29,box463)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box464 : List (Fin 29) := [2,3,5,7,16,27,28]
private noncomputable def pos87 := box464 :: pos85
private noncomputable def neg87 := box464 :: neg14
private noncomputable def mask87 := fullMask 1 box464 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box464 ||| a) eq85
private noncomputable def box465 : List (Fin 29) := [8,9,12,13,20,22,23]
private noncomputable def box466 : List (Fin 29) := [7,9,11,13,17,22,24]
private noncomputable def box467 : List (Fin 29) := [4,9,11,15,20,22,23]
private noncomputable def box468 : List (Fin 29) := [5,8,11,13,18,23,24]
private noncomputable def box469 : List (Fin 29) := [6,10,13,14,17,21,23]
private noncomputable def box470 : List (Fin 29) := [4,9,12,16,18,21,23]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(145,box10),(203,box464),(116,box55),(87,box9),(58,box465),(29,box466),(29,box467),(29,box468),(58,box469),(58,box24),(29,box470)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box471 : List (Fin 29) := [2,3,6,11,20,23,25]
private noncomputable def pos89 := box471 :: pos87
private noncomputable def neg89 := box471 :: neg14
private noncomputable def mask89 := fullMask 1 box471 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box471 ||| a) eq87
private noncomputable def box472 : List (Fin 29) := [5,9,11,14,16,18,28]
private noncomputable def box473 : List (Fin 29) := [5,8,9,15,17,19,28]
private noncomputable def box474 : List (Fin 29) := [5,9,10,13,15,22,27]
private noncomputable def box475 : List (Fin 29) := [5,7,12,13,15,22,27]
private noncomputable def box476 : List (Fin 29) := [5,7,9,13,17,21,28]
private noncomputable def box477 : List (Fin 29) := [4,7,9,14,16,22,28]
private noncomputable def box478 : List (Fin 29) := [4,8,9,13,16,22,28]
private noncomputable def box479 : List (Fin 29) := [1,8,12,16,17,22,28]
private noncomputable def box480 : List (Fin 29) := [5,8,9,14,17,22,26]
private noncomputable def box481 : List (Fin 29) := [4,5,13,15,16,24,27]
private noncomputable def box482 : List (Fin 29) := [5,9,12,15,17,22,23]
private noncomputable def box483 : List (Fin 29) := [5,9,13,15,17,19,24]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(1421,box471),(1102,box10),(725,box24),(609,box9),(87,box472),(174,box473),(87,box474),(116,box475),(551,box476),(145,box477),(58,box478),(406,box479),(87,box480),(116,box481),(58,box482),(145,box483)] [] 1421
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box484 : List (Fin 29) := [1,2,5,12,22,24,28]
private noncomputable def pos91 := box484 :: pos89
private noncomputable def neg91 := box484 :: neg14
private noncomputable def mask91 := fullMask 1 box484 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box484 ||| a) eq89
private noncomputable def box485 : List (Fin 29) := [4,8,9,14,17,23,26]
private noncomputable def box486 : List (Fin 29) := [3,8,11,13,17,21,27]
private noncomputable def box487 : List (Fin 29) := [4,8,10,13,16,23,26]
private noncomputable def box488 : List (Fin 29) := [3,7,9,14,19,23,26]
private noncomputable def box489 : List (Fin 29) := [6,8,10,14,16,19,27]
private noncomputable def box490 : List (Fin 29) := [4,9,13,14,17,18,27]
private noncomputable def box491 : List (Fin 29) := [4,8,12,16,18,21,23]
private noncomputable def box492 : List (Fin 29) := [4,9,12,15,18,21,23]
private noncomputable def box493 : List (Fin 29) := [3,8,10,14,16,22,27]
private noncomputable def box494 : List (Fin 29) := [3,7,9,15,17,23,27]
private noncomputable def box495 : List (Fin 29) := [3,7,10,14,17,23,26]
private noncomputable def box496 : List (Fin 29) := [4,7,9,13,17,23,27]
private noncomputable def box497 : List (Fin 29) := [5,8,13,14,17,20,24]
private noncomputable def box498 : List (Fin 29) := [4,6,9,16,18,21,27]
private noncomputable def box499 : List (Fin 29) := [4,8,11,14,16,21,26]
private noncomputable def box500 : List (Fin 29) := [4,8,9,14,16,21,28]
private noncomputable def box501 : List (Fin 29) := [3,9,12,14,16,21,26]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(290,box485),(4785,box484),(1276,box24),(3509,box55),(1363,box9),(1044,box486),(377,box487),(841,box488),(522,box489),(783,box490),(580,box491),(29,box492),(174,box493),(58,box494),(1160,box495),(1450,box496),(87,box497),(841,box498),(435,box499),(87,box500),(493,box501)] [] 4872
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box502 : List (Fin 29) := [2,5,8,11,17,22,27]
private noncomputable def pos93 := box502 :: pos91
private noncomputable def neg93 := box502 :: neg14
private noncomputable def mask93 := fullMask 1 box502 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box502 ||| a) eq91
private noncomputable def box503 : List (Fin 29) := [2,6,8,15,20,23,28]
private noncomputable def box504 : List (Fin 29) := [4,9,12,15,16,21,24]
private noncomputable def box505 : List (Fin 29) := [3,7,13,14,15,23,27]
private noncomputable def box506 : List (Fin 29) := [3,6,10,14,16,23,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(58,box503),(638,box502),(58,box24),(87,box55),(319,box9),(348,box10),(58,box504),(87,box505),(29,box506)] [] 406
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box507 : List (Fin 29) := [1,6,11,12,16,19,24]
private noncomputable def pos95 := box507 :: pos93
private noncomputable def neg95 := box507 :: neg14
private noncomputable def mask95 := fullMask 1 box507 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box507 ||| a) eq93
private noncomputable def box508 : List (Fin 29) := [3,4,9,15,17,27,28]
private noncomputable def box509 : List (Fin 29) := [3,4,10,14,18,25,28]
private noncomputable def box510 : List (Fin 29) := [3,4,9,18,22,23,27]
private noncomputable def box511 : List (Fin 29) := [4,5,9,13,20,22,28]
private noncomputable def box512 : List (Fin 29) := [3,5,9,14,21,23,27]
private noncomputable def box513 : List (Fin 29) := [2,4,7,15,22,26,28]
private noncomputable def box514 : List (Fin 29) := [2,3,8,19,23,25,28]
private noncomputable def box515 : List (Fin 29) := [2,4,8,13,23,27,28]
private noncomputable def box516 : List (Fin 29) := [4,5,8,14,17,25,28]
private noncomputable def box517 : List (Fin 29) := [3,5,8,17,20,22,28]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(377,box9),(1102,box507),(58,box508),(29,box509),(29,box510),(116,box511),(377,box24),(609,box512),(377,box513),(29,box514),(58,box10),(116,box515),(29,box516),(29,box517),(29,box359)] [] 812
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box518 : List (Fin 29) := [3,7,10,11,15,18,20]
private noncomputable def pos97 := box518 :: pos95
private noncomputable def neg97 := box518 :: neg14
private noncomputable def mask97 := fullMask 1 box518 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box518 ||| a) eq95
private noncomputable def box519 : List (Fin 29) := [1,4,8,17,22,25,28]
private noncomputable def box520 : List (Fin 29) := [5,8,9,12,17,22,27]
private noncomputable def box521 : List (Fin 29) := [2,6,9,13,20,23,28]
private noncomputable def box522 : List (Fin 29) := [1,6,13,16,17,25,27]
private noncomputable def box523 : List (Fin 29) := [1,8,13,16,17,22,27]
private noncomputable def box524 : List (Fin 29) := [2,6,8,17,22,23,27]
private noncomputable def box525 : List (Fin 29) := [2,5,9,15,23,25,26]
private noncomputable def box526 : List (Fin 29) := [1,5,9,16,20,24,28]
private noncomputable def box527 : List (Fin 29) := [1,5,13,15,21,23,27]
private noncomputable def box528 : List (Fin 29) := [1,5,9,14,21,25,28]
private noncomputable def box529 : List (Fin 29) := [2,5,8,13,21,25,28]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(203,box518),(174,box10),(29,box55),(29,box519),(29,box520),(58,box521),(29,box522),(29,box523),(87,box524),(29,box525),(29,box526),(29,box527),(58,box528),(29,box529)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box530 : List (Fin 29) := [1,3,7,15,18,21,27]
private noncomputable def pos99 := box530 :: pos97
private noncomputable def neg99 := box530 :: neg14
private noncomputable def mask99 := fullMask 1 box530 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box530 ||| a) eq97
private noncomputable def box531 : List (Fin 29) := [2,5,10,15,20,24,26]
private noncomputable def box532 : List (Fin 29) := [2,5,10,15,18,23,28]
private noncomputable def box533 : List (Fin 29) := [4,8,10,13,17,22,25]
private noncomputable def box534 : List (Fin 29) := [2,8,11,12,17,23,28]
private noncomputable def box535 : List (Fin 29) := [2,8,9,14,16,24,28]
private noncomputable def box536 : List (Fin 29) := [2,6,9,14,21,25,26]
private noncomputable def box537 : List (Fin 29) := [4,5,9,14,19,24,26]
private noncomputable def box538 : List (Fin 29) := [5,6,10,14,17,21,26]
private noncomputable def box539 : List (Fin 29) := [5,6,11,13,16,23,26]
private noncomputable def box540 : List (Fin 29) := [5,9,11,14,17,21,23]
private noncomputable def box541 : List (Fin 29) := [5,8,10,11,16,23,27]
private noncomputable def box542 : List (Fin 29) := [2,5,10,12,22,24,28]
private noncomputable def box543 : List (Fin 29) := [4,9,10,11,16,22,28]
private noncomputable def box544 : List (Fin 29) := [5,8,9,13,16,23,26]
private noncomputable def box545 : List (Fin 29) := [5,7,9,12,17,24,26]
private noncomputable def box546 : List (Fin 29) := [5,9,10,12,17,22,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(348,box531),(87,box532),(2552,box533),(261,box24),(2900,box55),(6293,box530),(1392,box534),(957,box535),(87,box536),(551,box537),(3132,box10),(580,box538),(580,box539),(986,box540),(2146,box521),(377,box541),(1276,box542),(58,box543),(725,box544),(29,box545),(754,box546)] [] 6293
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box547 : List (Fin 29) := [2,8,10,13,16,18,22]
private noncomputable def pos101 := box547 :: pos99
private noncomputable def neg101 := box547 :: neg14
private noncomputable def mask101 : Nat := unionDigits% 29 1 1 mask85 [2,3,5,7,16,27,28] [2,3,6,11,20,23,25] [1,2,5,12,22,24,28] [2,5,8,11,17,22,27] [1,6,11,12,16,19,24] [3,7,10,11,15,18,20] [1,3,7,15,18,21,27] [2,8,10,13,16,18,22]
private theorem cached101 : fullMask 1 box547 ||| mask99 = mask101 := by decide +kernel
private theorem eq101 : fullUnion 1 pos101 = mask101 := (congrArg (fun a => fullMask 1 box547 ||| a) eq99).trans cached101
private noncomputable def box548 : List (Fin 29) := [3,7,9,12,17,25,27]
private noncomputable def box549 : List (Fin 29) := [3,5,7,12,20,27,28]
private noncomputable def box550 : List (Fin 29) := [5,7,9,12,17,22,27]
private noncomputable def box551 : List (Fin 29) := [3,4,9,15,21,24,27]
private noncomputable def box552 : List (Fin 29) := [1,5,7,17,22,25,28]
private noncomputable def box553 : List (Fin 29) := [1,4,7,17,23,26,28]
private noncomputable def box554 : List (Fin 29) := [1,3,9,17,21,27,28]
private noncomputable def box555 : List (Fin 29) := [1,5,9,14,23,24,28]
private noncomputable def box556 : List (Fin 29) := [3,6,11,14,17,21,27]
private noncomputable def box557 : List (Fin 29) := [3,5,9,14,21,24,26]
private noncomputable def box558 : List (Fin 29) := [3,5,9,12,22,23,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(174,box10),(348,box55),(406,box547),(29,box548),(87,box549),(87,box550),(58,box551),(29,box552),(174,box553),(29,box554),(58,box555),(58,box556),(116,box557),(29,box558)] [] 406
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box559 : List (Fin 29) := [2,5,9,15,17,21,22]
private noncomputable def pos103 := box559 :: pos101
private noncomputable def neg103 := box559 :: neg14
private noncomputable def mask103 := fullMask 1 box559 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box559 ||| a) eq101
private noncomputable def box560 : List (Fin 29) := [3,6,10,12,16,24,28]
private noncomputable def box561 : List (Fin 29) := [3,7,8,13,18,23,28]
private noncomputable def box562 : List (Fin 29) := [3,7,10,11,19,24,27]
private noncomputable def box563 : List (Fin 29) := [1,6,8,14,20,25,28]
private noncomputable def box564 : List (Fin 29) := [3,6,8,12,23,24,27]
private noncomputable def box565 : List (Fin 29) := [1,8,11,13,16,25,28]
private noncomputable def box566 : List (Fin 29) := [1,6,11,13,20,25,27]
private noncomputable def box567 : List (Fin 29) := [3,7,11,13,16,22,27]
private noncomputable def box568 : List (Fin 29) := [3,6,7,13,18,25,28]
private noncomputable def box569 : List (Fin 29) := [3,7,8,10,20,26,28]
private noncomputable def box570 : List (Fin 29) := [3,6,10,13,16,23,28]
private noncomputable def box571 : List (Fin 29) := [1,4,8,16,20,27,28]
private noncomputable def box572 : List (Fin 29) := [1,3,10,14,23,27,28]
private noncomputable def box573 : List (Fin 29) := [3,7,10,12,18,22,27]
private noncomputable def box574 : List (Fin 29) := [4,6,8,11,20,25,27]
private noncomputable def box575 : List (Fin 29) := [4,7,10,11,18,23,27]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(464,box9),(580,box55),(928,box24),(3857,box559),(377,box560),(1102,box561),(2871,box10),(406,box562),(783,box563),(203,box564),(464,box565),(1189,box566),(464,box567),(290,box568),(58,box569),(348,box570),(232,box571),(203,box572),(406,box573),(87,box574),(667,box575)] [] 3857
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box576 : List (Fin 29) := [1,7,9,12,14,19,27]
private noncomputable def pos105 := box576 :: pos103
private noncomputable def neg105 := box576 :: neg14
private noncomputable def mask105 := fullMask 1 box576 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box576 ||| a) eq103
private noncomputable def box577 : List (Fin 29) := [3,5,8,17,22,23,26]
private noncomputable def box578 : List (Fin 29) := [3,6,10,13,18,23,26]
private noncomputable def box579 : List (Fin 29) := [2,5,13,17,18,24,25]
private noncomputable def box580 : List (Fin 29) := [4,5,13,17,18,22,24]
private noncomputable def box581 : List (Fin 29) := [2,5,12,15,17,22,28]
private noncomputable def box582 : List (Fin 29) := [2,5,9,16,18,23,28]
private noncomputable def box583 : List (Fin 29) := [2,4,8,15,21,24,28]
private noncomputable def box584 : List (Fin 29) := [2,5,11,14,21,23,26]
private noncomputable def box585 : List (Fin 29) := [3,4,11,17,21,22,26]
private noncomputable def box586 : List (Fin 29) := [3,6,11,15,17,21,26]
private noncomputable def box587 : List (Fin 29) := [3,5,10,13,17,23,28]
private noncomputable def box588 : List (Fin 29) := [2,5,11,16,17,24,27]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(145,box9),(232,box55),(377,box576),(58,box577),(145,box578),(29,box579),(58,box580),(58,box10),(29,box581),(29,box582),(232,box583),(58,box584),(58,box585),(29,box586),(116,box587),(29,box588)] [] 406
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box589 : List (Fin 29) := [1,2,7,13,17,26,28]
private noncomputable def pos107 := box589 :: pos105
private noncomputable def neg107 := box589 :: neg14
private noncomputable def mask107 := fullMask 1 box589 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box589 ||| a) eq105
private noncomputable def box590 : List (Fin 29) := [6,9,10,14,17,21,23]
private noncomputable def box591 : List (Fin 29) := [5,8,9,12,20,23,24]
private noncomputable def box592 : List (Fin 29) := [5,8,11,12,16,21,25]
private noncomputable def box593 : List (Fin 29) := [4,5,10,14,18,21,27]
private noncomputable def box594 : List (Fin 29) := [3,6,12,14,20,22,24]
private noncomputable def box595 : List (Fin 29) := [3,5,10,14,19,22,27]
private noncomputable def box596 : List (Fin 29) := [4,8,9,14,16,23,25]
private noncomputable def box597 : List (Fin 29) := [4,7,9,13,16,22,27]
private noncomputable def box598 : List (Fin 29) := [3,5,9,15,18,23,27]
private noncomputable def box599 : List (Fin 29) := [4,8,11,14,16,21,24]
private noncomputable def box600 : List (Fin 29) := [4,8,12,14,18,20,23]
private noncomputable def box601 : List (Fin 29) := [3,6,10,12,18,23,27]
private noncomputable def box602 : List (Fin 29) := [4,8,10,12,21,22,24]
private noncomputable def box603 : List (Fin 29) := [2,5,10,12,22,23,28]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(116,box590),(58,box24),(1305,box589),(174,box10),(290,box9),(1015,box55),(87,box591),(58,box592),(29,box593),(261,box594),(261,box595),(58,box596),(116,box597),(870,box598),(377,box599),(145,box600),(29,box601),(522,box602),(116,box603)] [] 1421
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box604 : List (Fin 29) := [1,4,9,13,18,22,28]
private noncomputable def pos109 := box604 :: pos107
private noncomputable def neg109 := box604 :: neg14
private noncomputable def mask109 := fullMask 1 box604 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box604 ||| a) eq107
private noncomputable def box605 : List (Fin 29) := [1,5,8,16,21,25,27]
private noncomputable def box606 : List (Fin 29) := [3,7,10,11,17,24,27]
private noncomputable def box607 : List (Fin 29) := [3,5,9,13,19,23,27]
private noncomputable def box608 : List (Fin 29) := [2,5,8,16,21,23,27]
private noncomputable def box609 : List (Fin 29) := [3,7,11,12,17,23,26]
private noncomputable def box610 : List (Fin 29) := [3,8,11,14,16,21,25]
private noncomputable def box611 : List (Fin 29) := [3,7,10,14,17,21,26]
private noncomputable def box612 : List (Fin 29) := [3,8,10,12,17,23,26]
private noncomputable def box613 : List (Fin 29) := [3,7,10,13,17,24,25]
private noncomputable def box614 : List (Fin 29) := [3,6,12,16,17,22,24]
private noncomputable def box615 : List (Fin 29) := [3,6,10,14,17,24,25]
private noncomputable def box616 : List (Fin 29) := [3,5,10,12,20,24,26]
private noncomputable def box617 : List (Fin 29) := [3,7,10,14,15,24,26]
private noncomputable def box618 : List (Fin 29) := [3,5,11,15,20,23,24]
private noncomputable def box619 : List (Fin 29) := [3,5,12,15,19,23,24]
private noncomputable def box620 : List (Fin 29) := [3,8,12,15,17,20,24]
private noncomputable def box621 : List (Fin 29) := [5,6,8,12,17,24,27]
private noncomputable def box622 : List (Fin 29) := [2,8,10,12,17,24,27]
private noncomputable def box623 : List (Fin 29) := [2,7,8,14,17,24,28]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(29,box605),(377,box606),(203,box9),(348,box10),(1885,box55),(2407,box604),(29,box607),(1334,box608),(29,box609),(87,box610),(783,box611),(116,box612),(754,box183),(58,box613),(29,box614),(174,box615),(203,box616),(203,box617),(58,box618),(116,box619),(174,box620),(348,box621),(319,box622),(29,box623)] [] 2436
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box624 : List (Fin 29) := [1,2,5,17,23,26,28]
private noncomputable def pos111 := box624 :: pos109
private noncomputable def neg111 := box624 :: neg14
private noncomputable def mask111 := fullMask 1 box624 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box624 ||| a) eq109
private noncomputable def box625 : List (Fin 29) := [1,6,9,15,20,22,28]
private noncomputable def box626 : List (Fin 29) := [4,5,11,16,17,22,24]
private noncomputable def box627 : List (Fin 29) := [4,7,8,12,20,22,25]
private noncomputable def box628 : List (Fin 29) := [3,8,11,12,18,23,24]
private noncomputable def box629 : List (Fin 29) := [3,8,9,13,16,21,27]
private noncomputable def box630 : List (Fin 29) := [5,7,10,12,18,20,24]
private noncomputable def box631 : List (Fin 29) := [2,9,10,14,19,22,24]
private noncomputable def box632 : List (Fin 29) := [2,7,12,14,18,22,24]
private noncomputable def box633 : List (Fin 29) := [4,6,9,13,15,22,27]
private noncomputable def box634 : List (Fin 29) := [4,7,8,12,15,22,28]
private noncomputable def box635 : List (Fin 29) := [4,7,10,11,14,22,28]
private noncomputable def box636 : List (Fin 29) := [3,8,10,14,17,21,24]
private noncomputable def box637 : List (Fin 29) := [4,7,10,13,19,22,23]
private noncomputable def box638 : List (Fin 29) := [4,8,10,13,17,20,24]
private noncomputable def box639 : List (Fin 29) := [4,9,10,14,17,20,23]
private noncomputable def box640 : List (Fin 29) := [3,7,9,13,18,20,27]
private noncomputable def box641 : List (Fin 29) := [4,6,9,12,18,20,27]
private noncomputable def box642 : List (Fin 29) := [2,5,10,14,18,23,27]
private noncomputable def box643 : List (Fin 29) := [3,5,11,13,16,23,27]
private noncomputable def box644 : List (Fin 29) := [4,5,9,12,16,23,28]
private noncomputable def box645 : List (Fin 29) := [3,8,12,13,18,22,23]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(29,box625),(2175,box626),(551,box627),(2175,box628),(46690,box624),(43442,box55),(1450,box24),(18560,box10),(22185,box9),(33582,box629),(8526,box630),(4118,box631),(14819,box632),(15602,box633),(5655,box634),(11977,box635),(14645,box636),(58,box637),(1160,box638),(1508,box639),(2407,box640),(7105,box641),(551,box642),(6409,box643),(1827,box644),(6960,box645)] [] 66178
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box646 : List (Fin 29) := [1,8,10,15,19,22,24]
private noncomputable def box647 : List (Fin 29) := [1,8,10,15,16,23,26]
private noncomputable def box648 : List (Fin 29) := [1,8,10,14,17,22,26]
private noncomputable def box649 : List (Fin 29) := [2,8,9,12,16,22,28]
private noncomputable def box650 : List (Fin 29) := [3,5,7,11,20,23,28]
private noncomputable def box651 : List (Fin 29) := [3,4,6,11,21,26,28]
private noncomputable def box652 : List (Fin 29) := [0,6,12,13,21,24,27]
private noncomputable def box653 : List (Fin 29) := [0,6,12,16,18,21,28]
private noncomputable def box654 : List (Fin 29) := [0,6,11,15,17,24,28]
private noncomputable def box655 : List (Fin 29) := [2,5,7,16,19,24,26]
private noncomputable def box656 : List (Fin 29) := [1,2,13,19,21,23,27]
private noncomputable def box657 : List (Fin 29) := [2,4,7,17,19,24,27]
private noncomputable def box658 : List (Fin 29) := [1,5,9,12,19,25,28]
private noncomputable def box659 : List (Fin 29) := [4,5,9,13,18,22,25]
private noncomputable def box660 : List (Fin 29) := [4,5,9,13,16,20,28]
private noncomputable def box661 : List (Fin 29) := [4,6,9,13,16,18,27]
private noncomputable def box662 : List (Fin 29) := [3,5,8,15,18,21,27]
private noncomputable def box663 : List (Fin 29) := [2,3,8,14,21,24,28]
private noncomputable def box664 : List (Fin 29) := [2,5,9,14,18,23,27]
private noncomputable def box665 : List (Fin 29) := [1,3,12,16,21,23,26]
private noncomputable def box666 : List (Fin 29) := [2,4,10,13,20,24,26]
private noncomputable def box667 : List (Fin 29) := [4,7,9,12,17,21,24]
private noncomputable def box668 : List (Fin 29) := [3,7,10,13,17,21,24]
private noncomputable def box669 : List (Fin 29) := [4,7,9,12,13,24,26]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(7424,box646),(2436,box647),(95990,box648),(38657,box649),(52316,box650),(3335,box651),(17690,box652),(3741,box653),(46458,box654),(6525,box655),(12905,box656),(24911,box657),(133081,box55),(8990,box658),(58899,box659),(2581,box660),(73805,box661),(11571,box662),(44892,box663),(60088,box664),(73225,box665),(12992,box666),(17980,box667),(15631,box668),(6467,box669)] [] 200970
private theorem checked113 : leaf113.checkCount tally 6 376740 mask111 pos111 neg14 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq111 checked113
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg14 := SignCertificate.splitExcludes box624 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg14 := SignCertificate.splitExcludes box604 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg14 := SignCertificate.splitExcludes box589 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg14 := SignCertificate.splitExcludes box576 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg14 := SignCertificate.splitExcludes box559 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg14 := SignCertificate.splitExcludes box547 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg14 := SignCertificate.splitExcludes box530 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg14 := SignCertificate.splitExcludes box518 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg14 := SignCertificate.splitExcludes box507 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg14 := SignCertificate.splitExcludes box502 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg14 := SignCertificate.splitExcludes box484 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg14 := SignCertificate.splitExcludes box471 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg14 := SignCertificate.splitExcludes box464 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg14 := SignCertificate.splitExcludes box455 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg14 := SignCertificate.splitExcludes box444 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg14 := SignCertificate.splitExcludes box435 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos51 neg14 := SignCertificate.splitExcludes box427 (by decide) ok81 ok80
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg14 := SignCertificate.splitExcludes box239 (by decide) ok79 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg14 := SignCertificate.splitExcludes box233 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg14 := SignCertificate.splitExcludes box228 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg14 := SignCertificate.splitExcludes box216 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos15 neg14 := SignCertificate.splitExcludes box211 (by decide) ok45 ok44
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.splitExcludes box56 (by decide) ok43 ok16
private noncomputable def box670 : List (Fin 29) := [3,5,6,13,16,22,23]
private noncomputable def pos114 := box670 :: pos14
private noncomputable def neg114 := box670 :: neg7
private noncomputable def mask114 : Nat := unionDigits% 29 1 1 seedMask [2,5,8,9,15,17,28] [2,6,9,11,15,20,23] [1,4,8,13,17,20,26] [1,3,6,12,13,22,28] [1,2,5,12,19,23,27] [3,6,8,11,13,21,23] [0,6,11,15,19,20,25] [3,5,6,13,16,22,23]
private theorem cached114 : fullMask 1 box670 ||| mask14 = mask114 := by decide +kernel
private theorem eq114 : fullUnion 1 pos114 = mask114 := (congrArg (fun a => fullMask 1 box670 ||| a) eq14).trans cached114
private noncomputable def box671 : List (Fin 29) := [2,8,10,11,20,26,28]
private noncomputable def box672 : List (Fin 29) := [2,6,10,14,17,25,28]
private noncomputable def box673 : List (Fin 29) := [2,4,9,15,21,26,28]
private noncomputable def box674 : List (Fin 29) := [2,6,9,15,17,27,28]
private noncomputable def box675 : List (Fin 29) := [2,8,9,12,19,25,28]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(232,box670),(145,box10),(58,box671),(116,box9),(145,box24),(29,box672),(29,box673),(29,box674),(58,box675)] [] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask14 pos14 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos14 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq14 checked115
private noncomputable def box676 : List (Fin 29) := [2,5,6,9,15,23,28]
private noncomputable def pos116 := box676 :: pos114
private noncomputable def neg116 := box676 :: neg7
private noncomputable def mask116 := fullMask 1 box676 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box676 ||| a) eq114
private noncomputable def box677 : List (Fin 29) := [3,8,11,13,18,22,27]
private noncomputable def box678 : List (Fin 29) := [3,8,12,15,17,21,27]
private noncomputable def box679 : List (Fin 29) := [4,13,14,16,17,22,24]
private noncomputable def box680 : List (Fin 29) := [3,9,13,16,17,20,27]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(203,box676),(174,box10),(29,box24),(145,box677),(203,box9),(29,box678),(29,box679),(29,box680)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 neg7 := SignCertificate.splitExcludes box676 (by decide) region9 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos14 neg7 := SignCertificate.splitExcludes box670 (by decide) ok116 ok115
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg7 := SignCertificate.splitExcludes box55 (by decide) ok114 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box48 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box33 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box25 (by decide) ok10 ok9
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box24 (by decide) region10 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box20 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box16 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box11 (by decide) ok3 ok2
private noncomputable def box681 : List (Fin 29) := [1,3,6,9,13,20,28]
private noncomputable def pos120 := box681 :: pos0
private noncomputable def neg120 := box681 :: seedNeg
private noncomputable def mask120 := fullMask 1 box681 ||| mask0
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box681 ||| a) eq0
private noncomputable def box682 : List (Fin 29) := [5,9,12,15,18,23,24]
private noncomputable def box683 : List (Fin 29) := [4,5,11,13,22,24,27]
private noncomputable def box684 : List (Fin 29) := [2,5,14,15,23,24,27]
private noncomputable def box685 : List (Fin 29) := [4,8,11,14,17,23,26]
private noncomputable def box686 : List (Fin 29) := [4,11,12,15,18,19,27]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(203,box681),(319,box9),(29,box682),(87,box683),(87,box684),(87,box685),(29,box686)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask0 pos0 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos0 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq0 checked121
private noncomputable def box687 : List (Fin 29) := [1,4,8,12,15,20,27]
private noncomputable def pos122 := box687 :: pos120
private noncomputable def neg122 := box687 :: seedNeg
private noncomputable def mask122 := fullMask 1 box687 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box687 ||| a) eq120
private noncomputable def box688 : List (Fin 29) := [2,9,15,18,19,23,25]
private noncomputable def box689 : List (Fin 29) := [3,6,15,18,19,24,25]
private noncomputable def box690 : List (Fin 29) := [5,9,12,14,19,23,24]
private noncomputable def box691 : List (Fin 29) := [3,6,11,14,21,24,26]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(29,box688),(406,box687),(203,box9),(29,box689),(29,box690),(145,box691)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box692 : List (Fin 29) := [0,5,9,14,20,24,27]
private noncomputable def pos124 := box692 :: pos122
private noncomputable def neg124 := box692 :: seedNeg
private noncomputable def mask124 := fullMask 1 box692 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box692 ||| a) eq122
private noncomputable def box693 : List (Fin 29) := [3,6,8,11,15,17,22]
private noncomputable def pos125 := box693 :: pos122
private noncomputable def neg125 := box693 :: neg124
private noncomputable def mask125 := fullMask 1 box693 ||| mask122
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box693 ||| a) eq122
private noncomputable def box694 : List (Fin 29) := [2,4,13,19,23,25,27]
private noncomputable def box695 : List (Fin 29) := [1,4,12,19,23,26,28]
private noncomputable def box696 : List (Fin 29) := [2,5,12,13,20,25,28]
private noncomputable def box697 : List (Fin 29) := [2,4,11,14,23,26,28]
private noncomputable def box698 : List (Fin 29) := [2,4,12,16,22,24,28]
private noncomputable def box699 : List (Fin 29) := [2,11,12,13,19,23,27]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(145,box692),(232,box693),(29,box694),(58,box695),(203,box9),(58,box696),(58,box697),(29,box698),(29,box699)] [] 203
private theorem checked126 : leaf126.checkCount tally 6 376740 mask122 pos122 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos122 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq122 checked126
private noncomputable def box700 : List (Fin 29) := [1,4,8,13,17,22,26]
private noncomputable def pos127 := box700 :: pos125
private noncomputable def neg127 := box700 :: neg124
private noncomputable def mask127 := fullMask 1 box700 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box700 ||| a) eq125
private noncomputable def box701 : List (Fin 29) := [3,8,10,15,18,20,28]
private noncomputable def box702 : List (Fin 29) := [3,6,11,12,19,23,28]
private noncomputable def box703 : List (Fin 29) := [6,10,13,15,19,20,24]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(174,box692),(29,box701),(319,box700),(174,box702),(203,box9),(29,box703)] [(87,box5)] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box704 : List (Fin 29) := [2,4,8,12,17,22,23]
private noncomputable def pos129 := box704 :: pos127
private noncomputable def neg129 := box704 :: neg124
private noncomputable def mask129 := fullMask 1 box704 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box704 ||| a) eq127
private noncomputable def box705 : List (Fin 29) := [4,6,7,15,19,25,28]
private noncomputable def box706 : List (Fin 29) := [5,8,11,15,16,19,28]
private noncomputable def box707 : List (Fin 29) := [3,8,13,15,18,19,28]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(29,box705),(580,box692),(29,box706),(696,box704),(377,box9),(116,box707)] [(145,box5)] 406
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg124 := SignCertificate.splitExcludes box704 (by decide) region12 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg124 := SignCertificate.splitExcludes box700 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.splitExcludes box693 (by decide) ok127 ok126
private noncomputable def box708 : List (Fin 29) := [1,6,9,11,14,19,23]
private noncomputable def pos132 := box708 :: pos124
private noncomputable def neg132 := box708 :: seedNeg
private noncomputable def mask132 := fullMask 1 box708 ||| mask124
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box708 ||| a) eq124
private noncomputable def box709 : List (Fin 29) := [2,5,8,15,21,26,28]
private noncomputable def box710 : List (Fin 29) := [3,5,12,13,20,26,27]
private noncomputable def box711 : List (Fin 29) := [3,4,13,15,22,25,27]
private noncomputable def box712 : List (Fin 29) := [3,4,8,15,21,27,28]
private noncomputable def box713 : List (Fin 29) := [2,4,12,17,20,24,28]
private noncomputable def box714 : List (Fin 29) := [3,5,12,16,20,22,27]
private noncomputable def box715 : List (Fin 29) := [3,5,13,16,17,26,27]
private noncomputable def box716 : List (Fin 29) := [3,5,8,13,21,25,28]
private noncomputable def box717 : List (Fin 29) := [4,5,8,17,23,24,27]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(58,box709),(261,box708),(203,box9),(29,box710),(58,box711),(29,box712),(87,box713),(29,box714),(29,box715),(29,box716),(29,box717)] [] 203
private theorem checked133 : leaf133.checkCount tally 6 376740 mask124 pos124 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos124 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq124 checked133
private theorem ok132 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box708 (by decide) region14 ok133
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box692 (by decide) ok132 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box687 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box681 (by decide) ok122 ok121
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box10 (by decide) ok120 ok1

theorem region15 : SignCertificate.Excludes 28 6 [[1,5,8,12,15,22,24],[1,4,11,12,15,20,23],[2,4,6,12,15,20,26],[2,4,5,12,14,23,27],[3,5,6,12,13,15,24],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,7,10,16,18,21,25]] := ok0

end MMSConjecture.N29K7
