import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00018

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [5,6,8,9,13,17,22]
private noncomputable def box1 : List (Fin 29) := [1,5,8,10,15,18,27]
private noncomputable def box2 : List (Fin 29) := [1,5,11,13,16,18,22]
private noncomputable def box3 : List (Fin 29) := [1,4,7,9,15,20,26]
private noncomputable def box4 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box5 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box6 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box7 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box8 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box9 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box10 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10]
private noncomputable def box11 : List (Fin 29) := [0,5,9,13,18,24,27]
private noncomputable def box12 : List (Fin 29) := [0,4,12,14,20,24,26]
private noncomputable def box13 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box11,box12,box13]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [1,5,11,13,16,18,22] [1,5,8,10,15,18,27] [5,6,8,9,13,17,22]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box14 : List (Fin 29) := [0,9,12,16,20,21,25]
private noncomputable def pos0 := box14 :: seedPos
private noncomputable def neg0 := box14 :: seedNeg
private noncomputable def mask0 := fullMask 1 box14 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box14 ||| a) seedEq
private noncomputable def box15 : List (Fin 29) := [3,6,7,11,17,19,22]
private noncomputable def pos1 := box15 :: seedPos
private noncomputable def neg1 := box15 :: neg0
private noncomputable def mask1 := fullMask 1 box15 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [2,9,11,15,16,23,28]
private noncomputable def box17 : List (Fin 29) := [2,5,8,16,20,25,28]
private noncomputable def box18 : List (Fin 29) := [2,5,8,15,20,26,28]
private noncomputable def box19 : List (Fin 29) := [2,8,9,15,18,23,28]
private noncomputable def box20 : List (Fin 29) := [2,8,10,14,16,25,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(116,box16),(87,box13),(464,box15),(29,box17),(116,box18),(261,box12),(87,box19),(261,box11),(203,box14),(58,box20)] [] 406
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box21 : List (Fin 29) := [2,3,10,11,16,21,23]
private noncomputable def pos3 := box21 :: pos1
private noncomputable def neg3 := box21 :: neg0
private noncomputable def mask3 := fullMask 1 box21 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box21 ||| a) eq1
private noncomputable def box22 : List (Fin 29) := [4,7,8,15,18,22,28]
private noncomputable def box23 : List (Fin 29) := [1,8,14,17,19,22,28]
private noncomputable def box24 : List (Fin 29) := [7,8,12,15,17,19,27]
private noncomputable def box25 : List (Fin 29) := [6,7,8,16,17,22,28]
private noncomputable def box26 : List (Fin 29) := [5,7,12,16,19,20,26]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(464,box21),(435,box11),(319,box12),(203,box22),(58,box23),(29,box24),(87,box25),(87,box26)] [] 406
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box27 : List (Fin 29) := [0,3,8,15,16,24,28]
private noncomputable def pos5 := box27 :: pos3
private noncomputable def neg5 := box27 :: neg0
private noncomputable def mask5 := fullMask 1 box27 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box27 ||| a) eq3
private noncomputable def box28 : List (Fin 29) := [4,7,10,12,14,19,21]
private noncomputable def pos6 := box28 :: pos3
private noncomputable def neg6 := box28 :: neg5
private noncomputable def mask6 := fullMask 1 box28 ||| mask3
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box28 ||| a) eq3
private noncomputable def box29 : List (Fin 29) := [2,6,11,18,22,23,26]
private noncomputable def box30 : List (Fin 29) := [2,6,11,17,20,24,26]
private noncomputable def box31 : List (Fin 29) := [2,6,13,15,21,22,27]
private noncomputable def box32 : List (Fin 29) := [2,6,11,16,19,23,27]
private noncomputable def box33 : List (Fin 29) := [2,9,12,14,17,23,27]
private noncomputable def box34 : List (Fin 29) := [2,6,11,16,17,23,28]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(754,box27),(870,box28),(638,box11),(609,box29),(29,box30),(29,box31),(58,box32),(87,box33),(58,box34),(87,box14),(145,box12)] [] 812
private theorem checked7 : leaf7.checkCount tally 6 376740 mask3 pos3 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos3 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq3 checked7
private noncomputable def box35 : List (Fin 29) := [4,5,6,11,13,18,26]
private noncomputable def pos8 := box35 :: pos6
private noncomputable def neg8 := box35 :: neg5
private noncomputable def mask8 := fullMask 1 box35 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box35 ||| a) eq6
private noncomputable def box36 : List (Fin 29) := [2,8,10,15,20,22,27]
private noncomputable def box37 : List (Fin 29) := [2,8,10,15,18,23,27]
private noncomputable def box38 : List (Fin 29) := [1,6,13,18,22,23,27]
private noncomputable def box39 : List (Fin 29) := [2,7,14,18,20,23,25]
private noncomputable def box40 : List (Fin 29) := [2,8,14,17,19,23,25]
private noncomputable def box41 : List (Fin 29) := [2,7,10,17,19,21,28]
private noncomputable def box42 : List (Fin 29) := [2,7,9,15,21,23,27]
private noncomputable def box43 : List (Fin 29) := [2,6,9,14,20,23,28]
private noncomputable def box44 : List (Fin 29) := [7,10,14,18,19,21,23]
private noncomputable def box45 : List (Fin 29) := [6,10,14,17,19,22,23]
private noncomputable def box46 : List (Fin 29) := [2,8,10,16,19,22,27]
private noncomputable def box47 : List (Fin 29) := [1,7,10,16,22,23,28]
private noncomputable def box48 : List (Fin 29) := [2,6,12,14,19,23,27]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(116,box36),(58,box37),(87,box38),(667,box27),(1015,box35),(58,box39),(145,box40),(812,box14),(348,box13),(203,box41),(174,box42),(29,box43),(87,box44),(58,box45),(29,box46),(116,box47),(203,box48)] [] 1015
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box49 : List (Fin 29) := [1,3,6,10,17,23,27]
private noncomputable def pos10 := box49 :: pos8
private noncomputable def neg10 := box49 :: neg5
private noncomputable def mask10 := fullMask 1 box49 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box49 ||| a) eq8
private noncomputable def box50 : List (Fin 29) := [5,11,12,13,16,22,26]
private noncomputable def box51 : List (Fin 29) := [5,8,12,14,19,20,26]
private noncomputable def box52 : List (Fin 29) := [5,9,11,14,19,20,26]
private noncomputable def box53 : List (Fin 29) := [2,8,13,15,19,22,26]
private noncomputable def box54 : List (Fin 29) := [5,8,11,14,15,21,28]
private noncomputable def box55 : List (Fin 29) := [2,7,13,14,18,21,28]
private noncomputable def box56 : List (Fin 29) := [5,7,13,15,19,20,26]
private noncomputable def box57 : List (Fin 29) := [5,7,11,14,17,22,26]
private noncomputable def box58 : List (Fin 29) := [4,9,12,14,18,22,25]
private noncomputable def box59 : List (Fin 29) := [5,8,13,14,17,22,25]
private noncomputable def box60 : List (Fin 29) := [5,9,13,15,19,21,24]
private noncomputable def box61 : List (Fin 29) := [5,11,13,14,19,20,25]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(1537,box49),(290,box27),(58,box50),(87,box51),(58,box52),(58,box12),(667,box14),(377,box53),(87,box54),(116,box55),(116,box56),(261,box57),(145,box58),(174,box59),(145,box60),(29,box61)] [] 1015
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box62 : List (Fin 29) := [2,3,6,14,16,20,25]
private noncomputable def pos12 := box62 :: pos10
private noncomputable def neg12 := box62 :: neg5
private noncomputable def mask12 := fullMask 1 box62 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box62 ||| a) eq10
private noncomputable def box63 : List (Fin 29) := [5,8,10,13,18,22,26]
private noncomputable def box64 : List (Fin 29) := [6,9,10,11,16,23,28]
private noncomputable def box65 : List (Fin 29) := [1,11,12,17,21,23,26]
private noncomputable def box66 : List (Fin 29) := [8,11,12,15,19,22,23]
private noncomputable def box67 : List (Fin 29) := [8,10,12,17,19,21,23]
private noncomputable def box68 : List (Fin 29) := [1,7,9,19,22,23,28]
private noncomputable def box69 : List (Fin 29) := [1,9,10,18,21,22,28]
private noncomputable def box70 : List (Fin 29) := [1,8,10,15,21,23,28]
private noncomputable def box71 : List (Fin 29) := [3,8,10,11,19,23,28]
private noncomputable def box72 : List (Fin 29) := [6,8,10,11,19,23,27]
private noncomputable def box73 : List (Fin 29) := [6,8,11,12,19,22,26]
private noncomputable def box74 : List (Fin 29) := [4,9,10,11,17,23,28]
private noncomputable def box75 : List (Fin 29) := [1,7,11,14,22,23,28]
private noncomputable def box76 : List (Fin 29) := [1,10,12,16,18,22,28]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(3161,box62),(29,box27),(29,box63),(29,box64),(406,box65),(2204,box11),(232,box66),(87,box67),(58,box68),(87,box69),(725,box70),(232,box71),(29,box72),(870,box73),(116,box74),(319,box75),(638,box76)] [] 2233
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box77 : List (Fin 29) := [1,4,10,13,18,21,25]
private noncomputable def pos14 := box77 :: pos12
private noncomputable def neg14 := box77 :: neg5
private noncomputable def mask14 := fullMask 1 box77 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box77 ||| a) eq12
private noncomputable def box78 : List (Fin 29) := [2,8,9,13,19,23,28]
private noncomputable def box79 : List (Fin 29) := [3,8,9,16,17,23,27]
private noncomputable def box80 : List (Fin 29) := [6,7,9,12,20,22,27]
private noncomputable def box81 : List (Fin 29) := [5,7,9,14,17,22,27]
private noncomputable def box82 : List (Fin 29) := [5,7,12,14,17,20,27]
private noncomputable def box83 : List (Fin 29) := [7,9,11,16,17,23,24]
private noncomputable def box84 : List (Fin 29) := [6,9,12,17,19,22,23]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(29,box78),(580,box27),(29,box14),(1189,box77),(29,box79),(348,box80),(58,box81),(174,box82),(29,box83),(58,box84)] [] 609
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box85 : List (Fin 29) := [4,6,10,11,14,20,23]
private noncomputable def pos16 := box85 :: pos14
private noncomputable def neg16 := box85 :: neg5
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [3,6,7,11,17,19,22] [2,3,10,11,16,21,23] [4,7,10,12,14,19,21] [4,5,6,11,13,18,26] [1,3,6,10,17,23,27] [2,3,6,14,16,20,25] [1,4,10,13,18,21,25] [4,6,10,11,14,20,23]
private theorem cached16 : fullMask 1 box85 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box85 ||| a) eq14).trans cached16
private noncomputable def box86 : List (Fin 29) := [2,7,12,16,20,22,26]
private noncomputable def box87 : List (Fin 29) := [3,7,14,15,17,22,26]
private noncomputable def box88 : List (Fin 29) := [1,10,14,19,21,22,26]
private noncomputable def box89 : List (Fin 29) := [1,7,12,17,19,22,28]
private noncomputable def box90 : List (Fin 29) := [2,13,15,17,18,22,25]
private noncomputable def box91 : List (Fin 29) := [2,5,15,16,19,25,26]
private noncomputable def box92 : List (Fin 29) := [2,9,12,18,19,21,26]
private noncomputable def box93 : List (Fin 29) := [3,7,12,15,19,21,26]
private noncomputable def box94 : List (Fin 29) := [2,7,14,17,18,21,27]
private noncomputable def box95 : List (Fin 29) := [2,8,13,16,18,22,26]
private noncomputable def box96 : List (Fin 29) := [2,8,15,18,19,22,25]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(1015,box86),(58,box87),(1392,box27),(1624,box85),(1479,box11),(58,box88),(232,box89),(29,box90),(145,box91),(58,box92),(87,box14),(174,box93),(145,box94),(116,box95),(116,box96)] [] 1624
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box97 : List (Fin 29) := [2,4,6,9,15,18,28]
private noncomputable def pos18 := box97 :: pos16
private noncomputable def neg18 := box97 :: neg5
private noncomputable def mask18 := fullMask 1 box97 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box97 ||| a) eq16
private noncomputable def box98 : List (Fin 29) := [1,8,12,17,19,23,27]
private noncomputable def box99 : List (Fin 29) := [7,11,14,16,17,22,23]
private noncomputable def box100 : List (Fin 29) := [3,8,10,17,19,23,25]
private noncomputable def box101 : List (Fin 29) := [3,8,11,15,17,22,26]
private noncomputable def box102 : List (Fin 29) := [1,8,12,18,22,23,26]
private noncomputable def box103 : List (Fin 29) := [1,7,13,19,22,23,26]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(348,box97),(58,box12),(145,box13),(58,box98),(29,box99),(174,box14),(29,box100),(29,box101),(87,box102),(29,box103)] [(145,box4)] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box104 : List (Fin 29) := [0,6,11,15,17,21,27]
private noncomputable def pos20 := box104 :: pos18
private noncomputable def neg20 := box104 :: neg5
private noncomputable def mask20 := fullMask 1 box104 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box104 ||| a) eq18
private noncomputable def box105 : List (Fin 29) := [0,8,12,14,18,20,26]
private noncomputable def pos21 := box105 :: pos18
private noncomputable def neg21 := box105 :: neg20
private noncomputable def mask21 := fullMask 1 box105 ||| mask18
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box105 ||| a) eq18
private noncomputable def box106 : List (Fin 29) := [2,5,7,12,19,23,25]
private noncomputable def pos22 := box106 :: pos18
private noncomputable def neg22 := box106 :: neg21
private noncomputable def mask22 := fullMask 1 box106 ||| mask18
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box106 ||| a) eq18
private noncomputable def box107 : List (Fin 29) := [2,7,9,17,21,22,27]
private noncomputable def box108 : List (Fin 29) := [4,8,9,13,18,22,27]
private noncomputable def box109 : List (Fin 29) := [4,9,10,14,17,22,26]
private noncomputable def box110 : List (Fin 29) := [3,9,10,11,20,22,28]
private noncomputable def box111 : List (Fin 29) := [4,10,11,18,19,21,24]
private noncomputable def box112 : List (Fin 29) := [4,9,14,18,19,20,24]
private noncomputable def box113 : List (Fin 29) := [4,6,9,18,19,21,27]
private noncomputable def box114 : List (Fin 29) := [4,6,9,13,21,22,27]
private noncomputable def box115 : List (Fin 29) := [4,8,10,13,19,22,26]
private noncomputable def box116 : List (Fin 29) := [3,6,10,13,18,22,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(116,box107),(1943,box27),(3045,box106),(435,box12),(232,box13),(2204,box104),(1276,box105),(290,box108),(1044,box109),(464,box110),(377,box111),(58,box112),(87,box113),(116,box114),(290,box115),(638,box116)] [] 3045
private theorem checked23 : leaf23.checkCount tally 6 376740 mask18 pos18 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos18 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq18 checked23
private noncomputable def box117 : List (Fin 29) := [2,7,11,12,19,21,23]
private noncomputable def pos24 := box117 :: pos22
private noncomputable def neg24 := box117 :: neg21
private noncomputable def mask24 := fullMask 1 box117 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box117 ||| a) eq22
private noncomputable def box118 : List (Fin 29) := [4,5,13,17,18,22,26]
private noncomputable def box119 : List (Fin 29) := [4,6,10,14,20,22,26]
private noncomputable def box120 : List (Fin 29) := [5,8,10,16,17,20,26]
private noncomputable def box121 : List (Fin 29) := [4,10,12,15,17,20,25]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(203,box27),(29,box118),(203,box117),(174,box11),(145,box119),(29,box104),(29,box120),(29,box121)] [] 203
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box122 : List (Fin 29) := [2,5,9,10,13,23,26]
private noncomputable def pos26 := box122 :: pos24
private noncomputable def neg26 := box122 :: neg21
private noncomputable def mask26 := fullMask 1 box122 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box122 ||| a) eq24
private noncomputable def box123 : List (Fin 29) := [4,8,12,13,19,22,25]
private noncomputable def box124 : List (Fin 29) := [1,7,11,14,21,22,28]
private noncomputable def box125 : List (Fin 29) := [4,7,12,16,19,22,24]
private noncomputable def box126 : List (Fin 29) := [4,7,14,17,18,20,25]
private noncomputable def box127 : List (Fin 29) := [3,7,12,18,19,21,25]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(58,box123),(145,box27),(29,box124),(203,box104),(203,box122),(29,box125),(87,box126),(58,box127),(29,box12)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box128 : List (Fin 29) := [1,6,9,11,13,20,27]
private noncomputable def pos28 := box128 :: pos26
private noncomputable def neg28 := box128 :: neg21
private noncomputable def mask28 := fullMask 1 box128 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box128 ||| a) eq26
private noncomputable def box129 : List (Fin 29) := [3,5,14,17,21,22,25]
private noncomputable def box130 : List (Fin 29) := [4,5,12,17,21,22,25]
private noncomputable def box131 : List (Fin 29) := [2,5,14,17,19,23,26]
private noncomputable def box132 : List (Fin 29) := [4,7,10,16,18,23,25]
private noncomputable def box133 : List (Fin 29) := [4,9,10,17,19,22,24]
private noncomputable def box134 : List (Fin 29) := [2,7,10,18,21,22,26]
private noncomputable def box135 : List (Fin 29) := [4,7,11,18,19,22,24]
private noncomputable def box136 : List (Fin 29) := [4,8,10,14,19,22,25]
private noncomputable def box137 : List (Fin 29) := [3,7,10,15,18,22,26]
private noncomputable def box138 : List (Fin 29) := [2,7,12,18,21,22,25]
private noncomputable def box139 : List (Fin 29) := [3,5,11,19,21,23,25]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(667,box27),(957,box128),(29,box129),(232,box130),(116,box105),(464,box131),(261,box132),(87,box133),(29,box134),(29,box12),(29,box135),(29,box136),(174,box137),(174,box138),(87,box139)] [] 812
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box140 : List (Fin 29) := [2,6,9,15,19,20,23]
private noncomputable def pos30 := box140 :: pos28
private noncomputable def neg30 := box140 :: neg21
private noncomputable def mask30 := fullMask 1 box140 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box140 ||| a) eq28
private noncomputable def box141 : List (Fin 29) := [5,7,9,11,17,22,28]
private noncomputable def box142 : List (Fin 29) := [3,7,11,12,16,22,28]
private noncomputable def box143 : List (Fin 29) := [4,7,11,12,17,22,27]
private noncomputable def box144 : List (Fin 29) := [4,8,11,13,17,21,26]
private noncomputable def box145 : List (Fin 29) := [4,7,8,13,17,22,28]
private noncomputable def box146 : List (Fin 29) := [3,7,11,14,18,22,26]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(116,box27),(232,box140),(29,box105),(116,box12),(29,box13),(145,box11),(58,box141),(29,box142),(29,box143),(29,box144),(29,box145),(29,box146)] [(29,box4)] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box147 : List (Fin 29) := [4,5,7,11,18,22,25]
private noncomputable def pos32 := box147 :: pos30
private noncomputable def neg32 := box147 :: neg21
private noncomputable def mask32 := fullMask 1 box147 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box147 ||| a) eq30
private noncomputable def box148 : List (Fin 29) := [2,9,13,16,17,21,26]
private noncomputable def box149 : List (Fin 29) := [2,6,10,13,19,22,28]
private noncomputable def box150 : List (Fin 29) := [2,9,12,17,20,23,24]
private noncomputable def box151 : List (Fin 29) := [2,7,10,16,20,23,26]
private noncomputable def box152 : List (Fin 29) := [3,8,9,13,20,23,26]
private noncomputable def box153 : List (Fin 29) := [2,8,10,14,17,23,27]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(116,box27),(203,box147),(29,box148),(116,box105),(58,box13),(87,box149),(116,box104),(29,box150),(29,box151),(29,box152),(29,box153)] [] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box154 : List (Fin 29) := [1,3,4,7,21,25,28]
private noncomputable def pos34 := box154 :: pos32
private noncomputable def neg34 := box154 :: neg21
private noncomputable def mask34 : Nat := unionDigits% 29 1 1 mask16 [2,4,6,9,15,18,28] [2,5,7,12,19,23,25] [2,7,11,12,19,21,23] [2,5,9,10,13,23,26] [1,6,9,11,13,20,27] [2,6,9,15,19,20,23] [4,5,7,11,18,22,25] [1,3,4,7,21,25,28]
private theorem cached34 : fullMask 1 box154 ||| mask32 = mask34 := by decide +kernel
private theorem eq34 : fullUnion 1 pos34 = mask34 := (congrArg (fun a => fullMask 1 box154 ||| a) eq32).trans cached34
private noncomputable def box155 : List (Fin 29) := [5,10,11,14,16,22,24]
private noncomputable def box156 : List (Fin 29) := [5,9,11,15,16,22,24]
private noncomputable def box157 : List (Fin 29) := [5,8,10,12,17,22,26]
private noncomputable def box158 : List (Fin 29) := [2,8,11,15,17,23,26]
private noncomputable def box159 : List (Fin 29) := [6,9,10,15,16,19,26]
private noncomputable def box160 : List (Fin 29) := [6,10,12,15,16,22,23]
private noncomputable def box161 : List (Fin 29) := [2,6,11,15,17,23,27]
private noncomputable def box162 : List (Fin 29) := [5,10,12,15,17,19,24]
private noncomputable def box163 : List (Fin 29) := [6,10,11,15,18,19,24]
private noncomputable def box164 : List (Fin 29) := [6,9,14,16,18,19,23]
private noncomputable def box165 : List (Fin 29) := [6,10,11,14,18,22,23]
private noncomputable def box166 : List (Fin 29) := [2,9,13,17,19,22,24]
private noncomputable def box167 : List (Fin 29) := [6,9,11,13,17,22,24]
private noncomputable def box168 : List (Fin 29) := [2,8,10,13,18,23,27]
private noncomputable def box169 : List (Fin 29) := [5,10,13,16,17,20,23]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(1218,box154),(957,box105),(493,box11),(58,box155),(290,box156),(29,box157),(58,box158),(174,box159),(203,box160),(319,box161),(232,box104),(87,box162),(58,box163),(29,box164),(174,box165),(203,box166),(29,box167),(174,box168),(261,box169)] [] 1218
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box170 : List (Fin 29) := [1,6,8,11,15,18,28]
private noncomputable def pos36 := box170 :: pos34
private noncomputable def neg36 := box170 :: neg21
private noncomputable def mask36 := fullMask 1 box170 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box170 ||| a) eq34
private noncomputable def box171 : List (Fin 29) := [4,7,10,16,17,23,25]
private noncomputable def box172 : List (Fin 29) := [2,7,12,17,19,22,25]
private noncomputable def box173 : List (Fin 29) := [2,5,12,16,20,22,26]
private noncomputable def box174 : List (Fin 29) := [3,7,9,14,20,22,26]
private noncomputable def box175 : List (Fin 29) := [4,7,10,13,17,22,26]
private noncomputable def box176 : List (Fin 29) := [4,9,12,15,19,21,23]
private noncomputable def box177 : List (Fin 29) := [3,5,12,16,20,23,25]
private noncomputable def box178 : List (Fin 29) := [2,4,12,17,21,23,26]
private noncomputable def box179 : List (Fin 29) := [4,9,12,14,16,20,25]
private noncomputable def box180 : List (Fin 29) := [2,5,13,18,20,23,25]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(203,box170),(58,box171),(58,box172),(116,box13),(58,box173),(87,box11),(58,box174),(29,box175),(29,box176),(29,box177),(58,box178),(29,box179),(29,box180)] [] 203
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box181 : List (Fin 29) := [2,6,10,11,14,22,26]
private noncomputable def pos38 := box181 :: pos36
private noncomputable def neg38 := box181 :: neg21
private noncomputable def mask38 := fullMask 1 box181 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box181 ||| a) eq36
private noncomputable def box182 : List (Fin 29) := [1,5,7,17,19,25,28]
private noncomputable def box183 : List (Fin 29) := [4,7,14,17,19,21,23]
private noncomputable def box184 : List (Fin 29) := [3,5,7,18,20,23,27]
private noncomputable def box185 : List (Fin 29) := [4,7,11,16,18,20,25]
private noncomputable def box186 : List (Fin 29) := [4,8,12,16,19,21,23]
private noncomputable def box187 : List (Fin 29) := [4,7,12,13,20,21,25]
private noncomputable def box188 : List (Fin 29) := [1,4,13,16,18,23,28]
private noncomputable def box189 : List (Fin 29) := [4,9,13,16,18,20,23]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box182),(58,box14),(116,box11),(29,box104),(145,box27),(203,box181),(29,box183),(58,box184),(29,box185),(58,box186),(29,box187),(29,box188),(29,box189)] [] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box190 : List (Fin 29) := [6,8,10,11,15,17,21]
private noncomputable def pos40 := box190 :: pos38
private noncomputable def neg40 := box190 :: neg21
private noncomputable def mask40 := fullMask 1 box190 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box190 ||| a) eq38
private noncomputable def box191 : List (Fin 29) := [2,4,7,16,21,23,28]
private noncomputable def box192 : List (Fin 29) := [1,5,7,14,20,25,28]
private noncomputable def box193 : List (Fin 29) := [2,3,13,18,22,23,26]
private noncomputable def box194 : List (Fin 29) := [1,4,12,15,20,22,28]
private noncomputable def box195 : List (Fin 29) := [1,3,11,19,20,23,28]
private noncomputable def box196 : List (Fin 29) := [3,7,11,14,19,22,25]
private noncomputable def box197 : List (Fin 29) := [1,7,13,18,19,23,25]
private noncomputable def box198 : List (Fin 29) := [3,6,7,18,20,22,27]
private noncomputable def box199 : List (Fin 29) := [2,6,12,14,18,23,26]
private noncomputable def box200 : List (Fin 29) := [2,4,12,16,20,23,26]
private noncomputable def box201 : List (Fin 29) := [2,5,7,18,22,23,27]
private noncomputable def box202 : List (Fin 29) := [2,7,12,17,19,20,26]
private noncomputable def box203 : List (Fin 29) := [3,5,12,14,19,20,27]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(754,box191),(203,box192),(493,box193),(1334,box11),(174,box13),(1856,box190),(29,box105),(174,box194),(58,box195),(1044,box12),(841,box27),(261,box196),(203,box197),(29,box198),(145,box199),(58,box200),(319,box201),(261,box202),(174,box203)] [] 2030
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box204 : List (Fin 29) := [1,4,6,10,17,25,28]
private noncomputable def pos42 := box204 :: pos40
private noncomputable def neg42 := box204 :: neg21
private noncomputable def mask42 := fullMask 1 box204 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box204 ||| a) eq40
private noncomputable def box205 : List (Fin 29) := [2,3,12,16,20,23,27]
private noncomputable def box206 : List (Fin 29) := [3,9,12,14,20,22,23]
private noncomputable def box207 : List (Fin 29) := [3,9,12,15,18,22,23]
private noncomputable def box208 : List (Fin 29) := [3,5,9,15,20,23,26]
private noncomputable def box209 : List (Fin 29) := [3,8,11,13,16,22,26]
private noncomputable def box210 : List (Fin 29) := [2,7,11,14,19,22,26]
private noncomputable def box211 : List (Fin 29) := [4,7,11,13,16,21,26]
private noncomputable def box212 : List (Fin 29) := [2,5,11,13,19,23,27]
private noncomputable def box213 : List (Fin 29) := [2,9,13,16,20,22,23]
private noncomputable def box214 : List (Fin 29) := [3,7,11,14,20,21,25]
private noncomputable def box215 : List (Fin 29) := [2,4,7,16,21,24,27]
private noncomputable def box216 : List (Fin 29) := [3,8,11,15,19,21,24]
private noncomputable def box217 : List (Fin 29) := [2,7,9,16,19,23,26]
private noncomputable def box218 : List (Fin 29) := [5,7,12,16,18,21,23]
private noncomputable def box219 : List (Fin 29) := [5,7,12,15,16,21,24]
private noncomputable def box220 : List (Fin 29) := [3,7,9,13,18,23,26]
private noncomputable def box221 : List (Fin 29) := [3,5,8,15,19,22,27]
private noncomputable def box222 : List (Fin 29) := [2,6,7,15,22,23,27]
private noncomputable def box223 : List (Fin 29) := [3,6,10,13,20,22,26]
private noncomputable def box224 : List (Fin 29) := [2,7,8,14,21,22,27]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(319,box205),(261,box206),(1856,box207),(261,box208),(957,box13),(3451,box11),(1218,box27),(1218,box104),(4930,box105),(9338,box204),(203,box209),(2668,box210),(812,box211),(2204,box212),(3306,box213),(1218,box214),(406,box215),(2233,box216),(1102,box217),(899,box218),(2291,box219),(319,box220),(1450,box221),(29,box222),(261,box223),(522,box224)] [] 10556
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box225 : List (Fin 29) := [1,8,11,12,20,22,26]
private noncomputable def pos44 := box225 :: pos42
private noncomputable def neg44 := box225 :: neg21
private noncomputable def mask44 := fullMask 1 box225 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box225 ||| a) eq42
private noncomputable def box226 : List (Fin 29) := [4,7,10,14,18,20,25]
private noncomputable def box227 : List (Fin 29) := [4,7,12,17,19,21,22]
private noncomputable def box228 : List (Fin 29) := [2,6,12,16,19,21,25]
private noncomputable def box229 : List (Fin 29) := [1,7,10,14,20,23,26]
private noncomputable def box230 : List (Fin 29) := [2,6,12,14,20,22,25]
private noncomputable def box231 : List (Fin 29) := [4,9,11,14,17,21,23]
private noncomputable def box232 : List (Fin 29) := [2,6,11,14,18,22,26]
private noncomputable def box233 : List (Fin 29) := [2,6,9,13,19,22,27]
private noncomputable def box234 : List (Fin 29) := [3,6,10,13,18,22,26]
private noncomputable def box235 : List (Fin 29) := [4,7,11,13,17,21,25]
private noncomputable def box236 : List (Fin 29) := [2,5,9,13,19,23,27]
private noncomputable def box237 : List (Fin 29) := [3,4,11,17,19,23,25]
private noncomputable def box238 : List (Fin 29) := [3,6,9,12,17,20,28]
private noncomputable def box239 : List (Fin 29) := [3,7,10,14,18,22,25]
private noncomputable def box240 : List (Fin 29) := [1,5,9,14,19,23,28]
private noncomputable def box241 : List (Fin 29) := [1,4,10,18,22,23,26]
private noncomputable def box242 : List (Fin 29) := [4,7,10,12,17,21,26]
private noncomputable def box243 : List (Fin 29) := [1,5,10,17,19,22,27]
private noncomputable def box244 : List (Fin 29) := [1,6,10,13,17,23,28]
private noncomputable def box245 : List (Fin 29) := [1,6,12,16,20,23,25]
private noncomputable def box246 : List (Fin 29) := [1,6,11,14,20,23,26]
private noncomputable def box247 : List (Fin 29) := [2,5,11,17,20,22,25]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(551,box11),(754,box226),(1682,box27),(551,box104),(232,box227),(435,box228),(116,box229),(174,box230),(551,box225),(87,box231),(290,box232),(87,box233),(232,box234),(290,box235),(1015,box236),(29,box237),(87,box238),(203,box239),(406,box240),(203,box241),(638,box242),(29,box243),(58,box244),(116,box245),(203,box246),(232,box247)] [] 2233
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box248 : List (Fin 29) := [1,5,11,15,16,24,26]
private noncomputable def box249 : List (Fin 29) := [1,5,10,17,19,23,25]
private noncomputable def box250 : List (Fin 29) := [1,5,6,18,21,22,27]
private noncomputable def box251 : List (Fin 29) := [7,10,11,12,17,20,21]
private noncomputable def box252 : List (Fin 29) := [4,10,12,15,16,19,20]
private noncomputable def box253 : List (Fin 29) := [7,8,13,14,15,18,21]
private noncomputable def box254 : List (Fin 29) := [0,5,12,15,21,24,25]
private noncomputable def box255 : List (Fin 29) := [0,5,12,17,21,22,26]
private noncomputable def box256 : List (Fin 29) := [0,5,13,14,19,22,27]
private noncomputable def box257 : List (Fin 29) := [0,5,13,15,21,23,25]
private noncomputable def box258 : List (Fin 29) := [0,5,13,16,20,23,25]
private noncomputable def box259 : List (Fin 29) := [0,5,14,15,17,22,27]
private noncomputable def box260 : List (Fin 29) := [3,4,7,9,18,24,28]
private noncomputable def box261 : List (Fin 29) := [3,4,8,12,13,24,28]
private noncomputable def box262 : List (Fin 29) := [2,4,8,9,23,24,27]
private noncomputable def box263 : List (Fin 29) := [1,2,7,13,20,26,28]
private noncomputable def box264 : List (Fin 29) := [1,2,6,14,20,26,28]
private noncomputable def box265 : List (Fin 29) := [0,2,8,17,20,26,28]
private noncomputable def box266 : List (Fin 29) := [3,8,11,14,16,17,25]
private noncomputable def box267 : List (Fin 29) := [2,7,8,10,16,22,28]
private noncomputable def box268 : List (Fin 29) := [3,6,8,11,15,22,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(27666,box248),(65279,box249),(25955,box250),(42717,box251),(33872,box252),(17545,box253),(6206,box254),(42369,box255),(28797,box256),(23751,box257),(10469,box258),(31204,box259),(37004,box260),(33379,box261),(54288,box262),(44602,box263),(11136,box264),(15747,box265),(69861,box266),(16675,box267),(18299,box268)] [] 158543
private theorem checked46 : leaf46.checkCount tally 6 376740 mask44 pos44 neg21 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq44 checked46
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg21 := SignCertificate.splitExcludes box225 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg21 := SignCertificate.splitExcludes box204 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg21 := SignCertificate.splitExcludes box190 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg21 := SignCertificate.splitExcludes box181 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg21 := SignCertificate.splitExcludes box170 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg21 := SignCertificate.splitExcludes box154 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg21 := SignCertificate.splitExcludes box147 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg21 := SignCertificate.splitExcludes box140 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg21 := SignCertificate.splitExcludes box128 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg21 := SignCertificate.splitExcludes box122 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg21 := SignCertificate.splitExcludes box117 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos18 neg21 := SignCertificate.splitExcludes box106 (by decide) ok24 ok23
private noncomputable def box269 : List (Fin 29) := [3,5,8,11,16,19,25]
private noncomputable def pos47 := box269 :: pos21
private noncomputable def neg47 := box269 :: neg20
private noncomputable def mask47 := fullMask 1 box269 ||| mask21
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box269 ||| a) eq21
private noncomputable def box270 : List (Fin 29) := [2,7,10,13,18,22,28]
private noncomputable def box271 : List (Fin 29) := [2,9,10,14,20,23,26]
private noncomputable def box272 : List (Fin 29) := [2,4,10,15,21,23,28]
private noncomputable def box273 : List (Fin 29) := [1,6,9,17,21,23,28]
private noncomputable def box274 : List (Fin 29) := [2,7,15,18,22,23,24]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(232,box269),(145,box104),(29,box11),(116,box12),(29,box13),(87,box270),(58,box271),(29,box272),(87,box273),(29,box274)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask21 pos21 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos21 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq21 checked48
private noncomputable def box275 : List (Fin 29) := [1,2,6,9,13,25,28]
private noncomputable def pos49 := box275 :: pos47
private noncomputable def neg49 := box275 :: neg20
private noncomputable def mask49 := fullMask 1 box275 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box275 ||| a) eq47
private noncomputable def box276 : List (Fin 29) := [5,9,11,14,18,22,24]
private noncomputable def box277 : List (Fin 29) := [5,9,11,17,19,22,23]
private noncomputable def box278 : List (Fin 29) := [5,8,15,16,18,20,24]
private noncomputable def box279 : List (Fin 29) := [4,5,8,17,19,23,27]
private noncomputable def box280 : List (Fin 29) := [3,7,8,14,19,23,27]
private noncomputable def box281 : List (Fin 29) := [3,8,10,15,18,22,26]
private noncomputable def box282 : List (Fin 29) := [3,7,10,16,18,22,26]
private noncomputable def box283 : List (Fin 29) := [4,8,10,14,18,21,26]
private noncomputable def box284 : List (Fin 29) := [5,8,12,16,20,22,23]
private noncomputable def box285 : List (Fin 29) := [5,12,14,17,18,20,23]
private noncomputable def box286 : List (Fin 29) := [4,8,12,15,18,22,24]
private noncomputable def box287 : List (Fin 29) := [3,7,11,18,20,23,24]
private noncomputable def box288 : List (Fin 29) := [3,8,11,17,20,22,24]
private noncomputable def box289 : List (Fin 29) := [3,10,12,17,19,21,24]
private noncomputable def box290 : List (Fin 29) := [3,5,11,16,19,23,26]
private noncomputable def box291 : List (Fin 29) := [4,9,14,17,19,21,23]
private noncomputable def box292 : List (Fin 29) := [3,5,10,16,19,22,27]
private noncomputable def box293 : List (Fin 29) := [7,10,12,16,19,20,23]
private noncomputable def box294 : List (Fin 29) := [3,7,10,14,19,22,26]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(87,box276),(2407,box277),(25578,box275),(10701,box12),(14877,box104),(4379,box278),(667,box279),(3857,box280),(870,box281),(4466,box282),(4292,box283),(4553,box284),(2117,box285),(5452,box286),(1508,box287),(1508,box288),(1943,box289),(5191,box290),(4466,box291),(6177,box292),(812,box293),(58,box294)] [] 25578
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box295 : List (Fin 29) := [3,7,10,12,15,20,23]
private noncomputable def pos51 := box295 :: pos49
private noncomputable def neg51 := box295 :: neg20
private noncomputable def mask51 := fullMask 1 box295 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box295 ||| a) eq49
private noncomputable def box296 : List (Fin 29) := [2,6,12,17,19,22,26]
private noncomputable def box297 : List (Fin 29) := [2,6,11,14,19,21,28]
private noncomputable def box298 : List (Fin 29) := [2,6,11,16,21,22,26]
private noncomputable def box299 : List (Fin 29) := [2,8,11,14,20,22,26]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(145,box27),(29,box12),(232,box295),(58,box296),(203,box11),(29,box297),(87,box298),(29,box104),(29,box299)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box300 : List (Fin 29) := [2,5,9,13,19,20,25]
private noncomputable def pos53 := box300 :: pos51
private noncomputable def neg53 := box300 :: neg20
private noncomputable def mask53 := fullMask 1 box300 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box300 ||| a) eq51
private noncomputable def box301 : List (Fin 29) := [4,7,12,14,20,23,24]
private noncomputable def box302 : List (Fin 29) := [4,7,9,12,21,23,26]
private noncomputable def box303 : List (Fin 29) := [3,7,10,14,18,23,26]
private noncomputable def box304 : List (Fin 29) := [4,8,10,12,18,23,26]
private noncomputable def box305 : List (Fin 29) := [3,7,10,12,17,22,28]
private noncomputable def box306 : List (Fin 29) := [1,6,10,14,21,23,28]
private noncomputable def box307 : List (Fin 29) := [3,6,8,14,18,22,28]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(116,box27),(203,box300),(203,box104),(29,box301),(29,box302),(58,box303),(58,box304),(58,box12),(29,box305),(29,box306),(29,box307)] [] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box308 : List (Fin 29) := [2,6,12,14,17,19,22]
private noncomputable def pos55 := box308 :: pos53
private noncomputable def neg55 := box308 :: neg20
private noncomputable def mask55 := fullMask 1 box308 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box308 ||| a) eq53
private noncomputable def box309 : List (Fin 29) := [4,7,10,11,20,24,26]
private noncomputable def box310 : List (Fin 29) := [1,8,11,16,21,23,26]
private noncomputable def box311 : List (Fin 29) := [4,7,9,10,19,23,28]
private noncomputable def box312 : List (Fin 29) := [3,4,9,11,21,25,28]
private noncomputable def box313 : List (Fin 29) := [4,7,10,14,19,21,26]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(145,box27),(261,box308),(203,box11),(58,box309),(116,box310),(29,box311),(29,box312),(58,box313)] [(58,box105)] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box314 : List (Fin 29) := [3,5,7,10,18,22,25]
private noncomputable def pos57 := box314 :: pos55
private noncomputable def neg57 := box314 :: neg20
private noncomputable def mask57 : Nat := unionDigits% 29 1 1 mask16 [2,4,6,9,15,18,28] [0,8,12,14,18,20,26] [3,5,8,11,16,19,25] [1,2,6,9,13,25,28] [3,7,10,12,15,20,23] [2,5,9,13,19,20,25] [2,6,12,14,17,19,22] [3,5,7,10,18,22,25]
private theorem cached57 : fullMask 1 box314 ||| mask55 = mask57 := by decide +kernel
private theorem eq57 : fullUnion 1 pos57 = mask57 := (congrArg (fun a => fullMask 1 box314 ||| a) eq55).trans cached57
private noncomputable def box315 : List (Fin 29) := [3,4,12,13,22,23,27]
private noncomputable def box316 : List (Fin 29) := [2,8,14,17,20,22,24]
private noncomputable def box317 : List (Fin 29) := [2,8,12,13,19,23,26]
private noncomputable def box318 : List (Fin 29) := [2,9,13,15,16,20,28]
private noncomputable def box319 : List (Fin 29) := [2,8,11,14,18,20,28]
private noncomputable def box320 : List (Fin 29) := [2,9,12,13,19,20,28]
private noncomputable def box321 : List (Fin 29) := [2,7,9,13,20,23,27]
private noncomputable def box322 : List (Fin 29) := [4,9,13,16,19,21,23]
private noncomputable def box323 : List (Fin 29) := [1,8,9,14,19,23,28]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(290,box27),(58,box315),(1247,box314),(1131,box104),(87,box316),(145,box11),(696,box12),(493,box317),(319,box318),(58,box319),(29,box320),(29,box321),(87,box322),(377,box323)] [] 1218
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box324 : List (Fin 29) := [1,4,9,12,18,20,27]
private noncomputable def pos59 := box324 :: pos57
private noncomputable def neg59 := box324 :: neg20
private noncomputable def mask59 := fullMask 1 box324 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box324 ||| a) eq57
private noncomputable def box325 : List (Fin 29) := [6,7,10,13,16,22,26]
private noncomputable def box326 : List (Fin 29) := [5,6,12,13,17,22,26]
private noncomputable def box327 : List (Fin 29) := [2,7,13,14,21,23,25]
private noncomputable def box328 : List (Fin 29) := [5,6,10,14,19,23,25]
private noncomputable def box329 : List (Fin 29) := [2,8,11,14,18,23,26]
private noncomputable def box330 : List (Fin 29) := [5,7,11,14,19,22,24]
private noncomputable def box331 : List (Fin 29) := [3,7,11,14,19,23,25]
private noncomputable def box332 : List (Fin 29) := [2,7,13,17,19,22,25]
private noncomputable def box333 : List (Fin 29) := [2,7,11,14,21,22,26]
private noncomputable def box334 : List (Fin 29) := [2,5,10,16,21,23,26]
private noncomputable def box335 : List (Fin 29) := [6,8,11,13,18,22,24]
private noncomputable def box336 : List (Fin 29) := [5,7,11,13,19,22,25]
private noncomputable def box337 : List (Fin 29) := [6,10,11,13,16,21,25]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(348,box27),(406,box324),(58,box325),(58,box326),(29,box327),(145,box328),(29,box329),(29,box330),(58,box104),(58,box331),(87,box332),(116,box333),(145,box334),(29,box335),(29,box336),(58,box337)] [] 406
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box338 : List (Fin 29) := [1,2,5,8,20,25,28]
private noncomputable def pos61 := box338 :: pos59
private noncomputable def neg61 := box338 :: neg20
private noncomputable def mask61 := fullMask 1 box338 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box338 ||| a) eq59
private noncomputable def box339 : List (Fin 29) := [7,10,13,16,17,21,22]
private noncomputable def box340 : List (Fin 29) := [1,5,10,16,21,22,28]
private noncomputable def box341 : List (Fin 29) := [3,6,10,14,18,23,26]
private noncomputable def box342 : List (Fin 29) := [3,10,11,13,19,22,25]
private noncomputable def box343 : List (Fin 29) := [4,8,12,15,17,19,26]
private noncomputable def box344 : List (Fin 29) := [6,9,12,13,16,19,26]
private noncomputable def box345 : List (Fin 29) := [4,9,12,13,16,19,27]
private noncomputable def box346 : List (Fin 29) := [3,9,12,15,19,21,24]
private noncomputable def box347 : List (Fin 29) := [4,9,12,16,18,22,23]
private noncomputable def box348 : List (Fin 29) := [4,9,13,16,18,21,23]
private noncomputable def box349 : List (Fin 29) := [3,7,13,15,19,22,24]
private noncomputable def box350 : List (Fin 29) := [7,10,12,14,17,19,24]
private noncomputable def box351 : List (Fin 29) := [2,9,10,13,19,23,26]
private noncomputable def box352 : List (Fin 29) := [4,10,11,14,17,22,24]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(319,box339),(174,box340),(261,box14),(14471,box104),(348,box27),(2929,box12),(3045,box11),(11745,box341),(261,box342),(20184,box338),(174,box343),(5336,box344),(3190,box345),(1566,box346),(7192,box347),(1247,box348),(6786,box349),(58,box350),(522,box351),(5974,box352)] [] 20706
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box353 : List (Fin 29) := [1,3,8,12,15,23,28]
private noncomputable def pos63 := box353 :: pos61
private noncomputable def neg63 := box353 :: neg20
private noncomputable def mask63 := fullMask 1 box353 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box353 ||| a) eq61
private noncomputable def box354 : List (Fin 29) := [2,4,11,17,20,22,27]
private noncomputable def box355 : List (Fin 29) := [4,9,11,14,17,19,26]
private noncomputable def box356 : List (Fin 29) := [2,6,10,16,20,22,26]
private noncomputable def box357 : List (Fin 29) := [4,7,11,15,18,21,25]
private noncomputable def box358 : List (Fin 29) := [5,7,11,14,16,22,25]
private noncomputable def box359 : List (Fin 29) := [5,7,13,14,18,20,25]
private noncomputable def box360 : List (Fin 29) := [4,5,14,17,18,22,25]
private noncomputable def box361 : List (Fin 29) := [4,8,11,14,20,21,24]
private noncomputable def box362 : List (Fin 29) := [4,8,12,14,19,21,24]
private noncomputable def box363 : List (Fin 29) := [4,6,13,17,19,21,24]
private noncomputable def box364 : List (Fin 29) := [4,7,10,14,19,22,25]
private noncomputable def box365 : List (Fin 29) := [2,6,10,14,19,24,26]
private noncomputable def box366 : List (Fin 29) := [2,5,9,16,20,24,26]
private noncomputable def box367 : List (Fin 29) := [2,10,11,17,19,21,25]
private noncomputable def box368 : List (Fin 29) := [2,5,9,14,21,25,26]
private noncomputable def box369 : List (Fin 29) := [2,9,11,17,20,21,25]
private noncomputable def box370 : List (Fin 29) := [2,7,11,17,19,21,26]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(145,box354),(145,box12),(5771,box11),(2610,box104),(1015,box355),(4002,box356),(8526,box353),(1595,box357),(29,box358),(1479,box359),(899,box360),(145,box361),(261,box362),(870,box363),(3451,box364),(1044,box365),(290,box366),(29,box367),(58,box368),(986,box369),(1972,box370)] [] 8526
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box371 : List (Fin 29) := [6,7,11,12,17,19,21]
private noncomputable def pos65 := box371 :: pos63
private noncomputable def neg65 := box371 :: neg20
private noncomputable def mask65 := fullMask 1 box371 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box371 ||| a) eq63
private noncomputable def box372 : List (Fin 29) := [2,4,9,17,20,23,27]
private noncomputable def box373 : List (Fin 29) := [2,5,10,14,21,22,27]
private noncomputable def box374 : List (Fin 29) := [1,9,10,14,21,23,26]
private noncomputable def box375 : List (Fin 29) := [2,8,9,13,20,23,26]
private noncomputable def box376 : List (Fin 29) := [2,8,10,14,17,23,26]
private noncomputable def box377 : List (Fin 29) := [2,5,9,17,20,23,26]
private noncomputable def box378 : List (Fin 29) := [2,4,13,17,22,23,25]
private noncomputable def box379 : List (Fin 29) := [2,4,11,17,20,23,26]
private noncomputable def box380 : List (Fin 29) := [2,4,11,14,20,23,27]
private noncomputable def box381 : List (Fin 29) := [4,6,10,13,18,22,26]
private noncomputable def box382 : List (Fin 29) := [3,9,10,13,20,22,25]
private noncomputable def box383 : List (Fin 29) := [1,4,10,16,21,23,28]
private noncomputable def box384 : List (Fin 29) := [2,4,10,15,20,23,27]
private noncomputable def box385 : List (Fin 29) := [4,7,10,13,16,22,26]
private noncomputable def box386 : List (Fin 29) := [2,4,10,14,22,25,26]
private noncomputable def box387 : List (Fin 29) := [4,8,10,16,21,22,23]
private noncomputable def box388 : List (Fin 29) := [3,8,10,14,19,22,25]
private noncomputable def box389 : List (Fin 29) := [1,5,9,14,22,23,28]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(232,box372),(2030,box11),(1595,box12),(3480,box27),(4147,box371),(725,box373),(203,box374),(58,box375),(464,box376),(1247,box377),(232,box378),(58,box379),(58,box380),(116,box381),(232,box382),(522,box383),(783,box384),(116,box385),(406,box386),(435,box13),(145,box387),(116,box388),(261,box389)] [] 4263
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box390 : List (Fin 29) := [1,10,11,15,17,21,23]
private noncomputable def pos67 := box390 :: pos65
private noncomputable def neg67 := box390 :: neg20
private noncomputable def mask67 := fullMask 1 box390 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box390 ||| a) eq65
private noncomputable def box391 : List (Fin 29) := [3,6,7,14,19,21,28]
private noncomputable def box392 : List (Fin 29) := [2,6,10,18,20,22,25]
private noncomputable def box393 : List (Fin 29) := [2,5,8,14,20,25,26]
private noncomputable def box394 : List (Fin 29) := [5,6,8,13,19,22,26]
private noncomputable def box395 : List (Fin 29) := [4,7,12,14,16,20,26]
private noncomputable def box396 : List (Fin 29) := [2,4,7,12,20,25,28]
private noncomputable def box397 : List (Fin 29) := [2,5,13,18,19,22,25]
private noncomputable def box398 : List (Fin 29) := [2,6,8,14,20,22,27]
private noncomputable def box399 : List (Fin 29) := [4,6,9,14,19,21,26]
private noncomputable def box400 : List (Fin 29) := [3,6,9,14,19,22,26]
private noncomputable def box401 : List (Fin 29) := [2,5,8,12,19,25,27]
private noncomputable def box402 : List (Fin 29) := [4,7,8,14,18,19,28]
private noncomputable def box403 : List (Fin 29) := [4,8,10,14,18,19,26]
private noncomputable def box404 : List (Fin 29) := [3,6,8,14,18,22,27]
private noncomputable def box405 : List (Fin 29) := [4,6,11,13,18,21,26]
private noncomputable def box406 : List (Fin 29) := [2,6,12,16,19,22,25]
private noncomputable def box407 : List (Fin 29) := [1,6,12,17,19,22,26]
private noncomputable def box408 : List (Fin 29) := [3,6,13,17,19,20,25]
private noncomputable def box409 : List (Fin 29) := [4,7,12,13,18,21,25]
private noncomputable def box410 : List (Fin 29) := [1,7,13,18,19,22,25]
private noncomputable def box411 : List (Fin 29) := [4,7,11,14,17,20,26]
private noncomputable def box412 : List (Fin 29) := [2,5,8,13,18,25,27]
private noncomputable def box413 : List (Fin 29) := [3,7,10,14,19,22,25]
private noncomputable def box414 : List (Fin 29) := [4,6,7,12,19,23,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(3770,box11),(2929,box27),(58,box391),(203,box392),(6090,box390),(377,box393),(870,box394),(1421,box395),(3683,box396),(609,box397),(725,box398),(29,box399),(2900,box400),(493,box401),(29,box402),(174,box403),(522,box404),(377,box405),(29,box406),(319,box407),(58,box408),(145,box409),(290,box410),(232,box411),(580,box412),(232,box413),(609,box414)] [] 6699
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box415 : List (Fin 29) := [4,9,12,17,19,20,22]
private noncomputable def box416 : List (Fin 29) := [4,6,9,12,14,21,28]
private noncomputable def box417 : List (Fin 29) := [2,5,10,14,19,23,26]
private noncomputable def box418 : List (Fin 29) := [1,5,10,15,21,23,26]
private noncomputable def box419 : List (Fin 29) := [3,7,10,14,19,21,25]
private noncomputable def box420 : List (Fin 29) := [3,6,9,14,20,22,25]
private noncomputable def box421 : List (Fin 29) := [3,6,8,14,20,23,25]
private noncomputable def box422 : List (Fin 29) := [2,7,9,14,20,23,25]
private noncomputable def box423 : List (Fin 29) := [2,5,8,12,20,22,28]
private noncomputable def box424 : List (Fin 29) := [3,5,7,12,19,22,28]
private noncomputable def box425 : List (Fin 29) := [2,7,10,12,18,23,26]
private noncomputable def box426 : List (Fin 29) := [4,7,8,12,18,22,26]
private noncomputable def box427 : List (Fin 29) := [1,4,13,17,19,23,26]
private noncomputable def box428 : List (Fin 29) := [2,4,13,16,19,23,25]
private noncomputable def box429 : List (Fin 29) := [2,4,12,17,19,23,25]
private noncomputable def box430 : List (Fin 29) := [4,8,11,13,17,20,25]
private noncomputable def box431 : List (Fin 29) := [1,6,10,13,18,22,28]
private noncomputable def box432 : List (Fin 29) := [4,6,11,14,18,22,24]
private noncomputable def box433 : List (Fin 29) := [2,5,9,16,20,22,26]
private noncomputable def box434 : List (Fin 29) := [1,7,9,12,20,22,28]
private noncomputable def box435 : List (Fin 29) := [1,4,11,16,19,23,27]
private noncomputable def box436 : List (Fin 29) := [1,7,12,16,20,22,25]
private noncomputable def box437 : List (Fin 29) := [4,7,9,12,16,22,26]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(754,box11),(870,box104),(899,box27),(87,box415),(261,box416),(377,box417),(58,box418),(638,box419),(116,box420),(116,box421),(58,box422),(261,box423),(58,box424),(551,box425),(58,box426),(290,box427),(87,box428),(87,box429),(493,box430),(203,box431),(174,box432),(87,box232),(319,box433),(145,box434),(203,box435),(232,box436),(87,box437)] [] 1827
private theorem checked69 : leaf69.checkCount tally 6 376740 mask67 pos67 neg20 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq67 checked69
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg20 := SignCertificate.splitExcludes box390 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg20 := SignCertificate.splitExcludes box371 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg20 := SignCertificate.splitExcludes box353 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg20 := SignCertificate.splitExcludes box338 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg20 := SignCertificate.splitExcludes box324 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg20 := SignCertificate.splitExcludes box314 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg20 := SignCertificate.splitExcludes box308 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg20 := SignCertificate.splitExcludes box300 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg20 := SignCertificate.splitExcludes box295 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg20 := SignCertificate.splitExcludes box275 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos21 neg20 := SignCertificate.splitExcludes box269 (by decide) ok49 ok48
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.splitExcludes box105 (by decide) ok47 ok22
private noncomputable def box438 : List (Fin 29) := [4,5,9,13,17,19,21]
private noncomputable def pos70 := box438 :: pos20
private noncomputable def neg70 := box438 :: neg5
private noncomputable def mask70 := fullMask 1 box438 ||| mask20
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box438 ||| a) eq20
private noncomputable def box439 : List (Fin 29) := [1,8,12,18,20,23,26]
private noncomputable def box440 : List (Fin 29) := [2,7,10,14,22,23,26]
private noncomputable def box441 : List (Fin 29) := [2,7,11,18,20,23,25]
private noncomputable def box442 : List (Fin 29) := [2,7,12,15,18,23,26]
private noncomputable def box443 : List (Fin 29) := [2,6,10,12,20,25,27]
private noncomputable def box444 : List (Fin 29) := [2,10,11,12,20,25,26]
private noncomputable def box445 : List (Fin 29) := [1,6,10,12,21,26,28]
private noncomputable def box446 : List (Fin 29) := [1,7,11,16,22,23,27]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(493,box27),(696,box438),(116,box439),(116,box13),(203,box11),(174,box440),(116,box441),(87,box442),(174,box443),(58,box444),(58,box12),(116,box445),(116,box446)] [] 609
private theorem checked71 : leaf71.checkCount tally 6 376740 mask20 pos20 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos20 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq20 checked71
private noncomputable def box447 : List (Fin 29) := [2,7,10,15,17,20,22]
private noncomputable def pos72 := box447 :: pos70
private noncomputable def neg72 := box447 :: neg5
private noncomputable def mask72 := fullMask 1 box447 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box447 ||| a) eq70
private noncomputable def box448 : List (Fin 29) := [5,6,8,11,20,23,28]
private noncomputable def box449 : List (Fin 29) := [3,6,8,13,18,23,28]
private noncomputable def box450 : List (Fin 29) := [4,6,11,12,19,21,28]
private noncomputable def box451 : List (Fin 29) := [3,6,10,12,17,23,28]
private noncomputable def box452 : List (Fin 29) := [4,6,11,14,18,22,26]
private noncomputable def box453 : List (Fin 29) := [3,8,11,12,19,23,26]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(87,box27),(232,box447),(116,box12),(203,box11),(29,box448),(29,box449),(29,box450),(29,box451),(58,box452),(29,box453)] [] 203
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box454 : List (Fin 29) := [1,5,9,13,18,20,26]
private noncomputable def pos74 := box454 :: pos72
private noncomputable def neg74 := box454 :: neg5
private noncomputable def mask74 := fullMask 1 box454 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box454 ||| a) eq72
private noncomputable def box455 : List (Fin 29) := [4,9,12,16,21,22,23]
private noncomputable def box456 : List (Fin 29) := [2,7,11,17,20,23,25]
private noncomputable def box457 : List (Fin 29) := [2,6,12,16,22,23,25]
private noncomputable def box458 : List (Fin 29) := [6,9,10,12,19,22,25]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(203,box27),(319,box454),(29,box455),(29,box456),(58,box457),(87,box143),(87,box331),(29,box458)] [] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box459 : List (Fin 29) := [2,5,6,8,14,23,27]
private noncomputable def pos76 := box459 :: pos74
private noncomputable def neg76 := box459 :: neg5
private noncomputable def mask76 := fullMask 1 box459 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box459 ||| a) eq74
private noncomputable def box460 : List (Fin 29) := [4,10,11,17,18,19,26]
private noncomputable def box461 : List (Fin 29) := [1,7,12,17,18,22,28]
private noncomputable def box462 : List (Fin 29) := [4,6,11,13,19,22,26]
private noncomputable def box463 : List (Fin 29) := [3,7,11,15,19,22,25]
private noncomputable def box464 : List (Fin 29) := [4,7,13,16,18,22,24]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(58,box460),(174,box27),(203,box459),(203,box14),(29,box461),(116,box462),(29,box463),(29,box464)] [] 203
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box465 : List (Fin 29) := [1,2,4,10,15,25,28]
private noncomputable def pos78 := box465 :: pos76
private noncomputable def neg78 := box465 :: neg5
private noncomputable def mask78 := fullMask 1 box465 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box465 ||| a) eq76
private noncomputable def box466 : List (Fin 29) := [8,11,12,17,19,21,22]
private noncomputable def box467 : List (Fin 29) := [3,7,8,14,20,22,27]
private noncomputable def box468 : List (Fin 29) := [7,11,13,16,17,20,23]
private noncomputable def box469 : List (Fin 29) := [6,7,14,17,20,21,23]
private noncomputable def box470 : List (Fin 29) := [3,7,12,17,19,20,26]
private noncomputable def box471 : List (Fin 29) := [6,8,12,16,18,22,23]
private noncomputable def box472 : List (Fin 29) := [5,8,11,15,18,21,24]
private noncomputable def box473 : List (Fin 29) := [5,8,12,16,20,21,23]
private noncomputable def box474 : List (Fin 29) := [3,8,12,14,17,21,26]
private noncomputable def box475 : List (Fin 29) := [3,6,11,17,19,21,26]
private noncomputable def box476 : List (Fin 29) := [3,7,11,15,17,21,27]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(29,box466),(609,box465),(551,box11),(29,box467),(116,box468),(145,box469),(58,box470),(261,box146),(290,box471),(58,box14),(58,box472),(58,box473),(116,box474),(116,box475),(29,box476)] [] 609
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box477 : List (Fin 29) := [1,4,8,11,15,21,28]
private noncomputable def pos80 := box477 :: pos78
private noncomputable def neg80 := box477 :: neg5
private noncomputable def mask80 : Nat := unionDigits% 29 1 1 mask16 [2,4,6,9,15,18,28] [0,6,11,15,17,21,27] [4,5,9,13,17,19,21] [2,7,10,15,17,20,22] [1,5,9,13,18,20,26] [2,5,6,8,14,23,27] [1,2,4,10,15,25,28] [1,4,8,11,15,21,28]
private theorem cached80 : fullMask 1 box477 ||| mask78 = mask80 := by decide +kernel
private theorem eq80 : fullUnion 1 pos80 = mask80 := (congrArg (fun a => fullMask 1 box477 ||| a) eq78).trans cached80
private noncomputable def box478 : List (Fin 29) := [2,7,12,16,19,23,25]
private noncomputable def box479 : List (Fin 29) := [3,6,12,15,19,22,25]
private noncomputable def box480 : List (Fin 29) := [3,6,10,14,20,22,26]
private noncomputable def box481 : List (Fin 29) := [3,10,13,14,17,20,26]
private noncomputable def box482 : List (Fin 29) := [3,6,11,15,17,23,26]
private noncomputable def box483 : List (Fin 29) := [7,10,13,16,17,20,23]
private noncomputable def box484 : List (Fin 29) := [2,7,10,17,20,22,26]
private noncomputable def box485 : List (Fin 29) := [2,6,13,16,19,23,25]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(203,box477),(203,box11),(116,box478),(58,box479),(87,box480),(29,box481),(29,box482),(29,box483),(58,box484),(29,box485)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box486 : List (Fin 29) := [1,4,12,14,20,21,23]
private noncomputable def pos82 := box486 :: pos80
private noncomputable def neg82 := box486 :: neg5
private noncomputable def mask82 := fullMask 1 box486 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box486 ||| a) eq80
private noncomputable def box487 : List (Fin 29) := [5,6,9,11,19,23,27]
private noncomputable def box488 : List (Fin 29) := [6,8,10,14,16,19,27]
private noncomputable def box489 : List (Fin 29) := [2,6,10,15,19,22,27]
private noncomputable def box490 : List (Fin 29) := [5,7,9,10,19,22,28]
private noncomputable def box491 : List (Fin 29) := [5,7,10,15,18,19,27]
private noncomputable def box492 : List (Fin 29) := [6,8,10,11,18,22,26]
private noncomputable def box493 : List (Fin 29) := [7,9,11,13,16,19,26]
private noncomputable def box494 : List (Fin 29) := [3,7,10,13,19,22,26]
private noncomputable def box495 : List (Fin 29) := [2,8,9,11,17,25,28]
private noncomputable def box496 : List (Fin 29) := [2,5,7,16,18,25,28]
private noncomputable def box497 : List (Fin 29) := [2,7,10,17,19,24,25]
private noncomputable def box498 : List (Fin 29) := [6,7,9,11,18,22,27]
private noncomputable def box499 : List (Fin 29) := [5,6,10,12,17,24,26]
private noncomputable def box500 : List (Fin 29) := [4,6,10,11,17,25,27]
private noncomputable def box501 : List (Fin 29) := [5,9,11,16,17,19,25]
private noncomputable def box502 : List (Fin 29) := [6,10,11,14,17,19,25]
private noncomputable def box503 : List (Fin 29) := [5,7,11,14,17,20,26]
private noncomputable def box504 : List (Fin 29) := [2,6,11,17,19,22,26]
private noncomputable def box505 : List (Fin 29) := [6,7,10,13,17,20,27]
private noncomputable def box506 : List (Fin 29) := [5,7,10,13,17,22,26]
private noncomputable def box507 : List (Fin 29) := [2,7,10,15,19,23,26]
private noncomputable def box508 : List (Fin 29) := [6,7,10,15,16,21,26]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(39092,box27),(1102,box487),(48778,box486),(1856,box488),(638,box489),(638,box490),(2697,box491),(3915,box492),(928,box493),(13079,box494),(7308,box495),(5133,box496),(30363,box11),(4814,box497),(10063,box498),(3393,box499),(3393,box500),(1769,box501),(4263,box502),(1334,box503),(18096,box504),(2059,box505),(5742,box506),(2291,box507),(3393,box508)] [] 52171
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box509 : List (Fin 29) := [2,6,9,11,13,18,27]
private noncomputable def pos84 := box509 :: pos82
private noncomputable def neg84 := box509 :: neg5
private noncomputable def mask84 := fullMask 1 box509 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box509 ||| a) eq82
private noncomputable def box510 : List (Fin 29) := [4,7,9,14,17,22,26]
private noncomputable def box511 : List (Fin 29) := [1,5,12,17,20,22,28]
private noncomputable def box512 : List (Fin 29) := [1,5,13,16,20,22,28]
private noncomputable def box513 : List (Fin 29) := [5,6,8,18,21,22,25]
private noncomputable def box514 : List (Fin 29) := [1,6,12,17,21,23,26]
private noncomputable def box515 : List (Fin 29) := [1,5,15,18,21,23,26]
private noncomputable def box516 : List (Fin 29) := [4,5,10,17,19,23,25]
private noncomputable def box517 : List (Fin 29) := [5,8,10,17,21,22,23]
private noncomputable def box518 : List (Fin 29) := [3,7,10,14,20,22,25]
private noncomputable def box519 : List (Fin 29) := [4,7,8,18,20,22,25]
private noncomputable def box520 : List (Fin 29) := [4,7,14,17,19,22,23]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(58,box510),(58,box511),(29,box512),(290,box27),(87,box14),(58,box513),(435,box509),(87,box514),(116,box515),(145,box12),(116,box516),(29,box517),(87,box518),(29,box519),(58,box520)] [] 406
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box521 : List (Fin 29) := [2,4,9,12,17,22,25]
private noncomputable def pos86 := box521 :: pos84
private noncomputable def neg86 := box521 :: neg5
private noncomputable def mask86 := fullMask 1 box521 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box521 ||| a) eq84
private noncomputable def box522 : List (Fin 29) := [6,7,10,14,17,20,26]
private noncomputable def box523 : List (Fin 29) := [1,7,11,18,20,21,28]
private noncomputable def box524 : List (Fin 29) := [1,6,11,18,21,23,26]
private noncomputable def box525 : List (Fin 29) := [1,8,11,16,20,23,26]
private noncomputable def box526 : List (Fin 29) := [5,6,8,14,20,21,27]
private noncomputable def box527 : List (Fin 29) := [1,7,13,14,19,23,27]
private noncomputable def box528 : List (Fin 29) := [1,7,11,13,19,23,28]
private noncomputable def box529 : List (Fin 29) := [1,6,10,14,20,23,28]
private noncomputable def box530 : List (Fin 29) := [1,10,12,16,19,21,27]
private noncomputable def box531 : List (Fin 29) := [6,9,11,15,19,20,23]
private noncomputable def box532 : List (Fin 29) := [5,10,11,16,19,20,23]
private noncomputable def box533 : List (Fin 29) := [3,7,11,13,20,21,26]
private noncomputable def box534 : List (Fin 29) := [3,7,11,14,18,21,26]
private noncomputable def box535 : List (Fin 29) := [5,6,10,14,18,20,27]
private noncomputable def box536 : List (Fin 29) := [5,6,11,15,18,20,26]
private noncomputable def box537 : List (Fin 29) := [5,7,10,13,17,21,26]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(319,box27),(406,box521),(29,box522),(29,box523),(87,box11),(116,box524),(29,box525),(58,box526),(145,box527),(29,box528),(29,box529),(29,box530),(29,box531),(29,box532),(29,box533),(58,box534),(87,box535),(58,box536),(87,box537)] [] 406
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box538 : List (Fin 29) := [2,6,10,12,14,21,26]
private noncomputable def pos88 := box538 :: pos86
private noncomputable def neg88 := box538 :: neg5
private noncomputable def mask88 := fullMask 1 box538 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box538 ||| a) eq86
private noncomputable def box539 : List (Fin 29) := [3,7,13,18,20,22,23]
private noncomputable def box540 : List (Fin 29) := [4,7,13,16,19,22,23]
private noncomputable def box541 : List (Fin 29) := [4,9,11,15,18,19,25]
private noncomputable def box542 : List (Fin 29) := [4,8,13,17,19,20,23]
private noncomputable def box543 : List (Fin 29) := [4,7,9,16,18,22,25]
private noncomputable def box544 : List (Fin 29) := [1,5,11,17,20,23,27]
private noncomputable def box545 : List (Fin 29) := [4,7,11,13,20,21,25]
private noncomputable def box546 : List (Fin 29) := [1,6,11,16,19,22,28]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(174,box27),(87,box11),(203,box538),(29,box539),(29,box540),(29,box541),(29,box542),(87,box543),(116,box544),(29,box545),(29,box546)] [] 203
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box547 : List (Fin 29) := [1,2,5,10,22,26,27]
private noncomputable def pos90 := box547 :: pos88
private noncomputable def neg90 := box547 :: neg5
private noncomputable def mask90 := fullMask 1 box547 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box547 ||| a) eq88
private noncomputable def box548 : List (Fin 29) := [7,11,12,15,17,20,22]
private noncomputable def box549 : List (Fin 29) := [6,7,10,15,18,19,26]
private noncomputable def box550 : List (Fin 29) := [5,7,10,16,18,19,26]
private noncomputable def box551 : List (Fin 29) := [4,9,12,15,18,21,23]
private noncomputable def box552 : List (Fin 29) := [4,7,13,16,19,21,23]
private noncomputable def box553 : List (Fin 29) := [3,8,13,14,18,20,25]
private noncomputable def box554 : List (Fin 29) := [3,6,12,16,19,21,25]
private noncomputable def box555 : List (Fin 29) := [6,8,12,14,17,21,23]
private noncomputable def box556 : List (Fin 29) := [5,7,9,12,19,23,25]
private noncomputable def box557 : List (Fin 29) := [6,9,12,14,17,20,23]
private noncomputable def box558 : List (Fin 29) := [5,7,11,15,17,20,25]
private noncomputable def box559 : List (Fin 29) := [6,10,12,13,18,20,23]
private noncomputable def box560 : List (Fin 29) := [6,7,12,14,16,20,25]
private noncomputable def box561 : List (Fin 29) := [1,6,11,18,20,21,28]
private noncomputable def box562 : List (Fin 29) := [6,9,12,16,18,20,22]
private noncomputable def box563 : List (Fin 29) := [4,9,11,14,18,19,25]
private noncomputable def box564 : List (Fin 29) := [2,9,14,17,18,21,24]
private noncomputable def box565 : List (Fin 29) := [5,7,9,11,18,20,28]
private noncomputable def box566 : List (Fin 29) := [5,7,12,13,17,21,25]
private noncomputable def box567 : List (Fin 29) := [4,7,11,13,19,21,25]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(3509,box548),(4640,box11),(1073,box12),(72268,box27),(348,box549),(3219,box550),(77981,box547),(5597,box551),(27956,box552),(6003,box553),(3364,box214),(986,box554),(4350,box555),(2117,box556),(25027,box557),(899,box558),(17574,box559),(9048,box560),(4640,box561),(4640,box14),(1131,box562),(29116,box563),(4640,box564),(5713,box565),(7569,box566),(18879,box567)] [] 82621
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box568 : List (Fin 29) := [1,4,9,15,19,22,26]
private noncomputable def pos92 := box568 :: pos90
private noncomputable def neg92 := box568 :: neg5
private noncomputable def mask92 := fullMask 1 box568 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box568 ||| a) eq90
private noncomputable def box569 : List (Fin 29) := [3,6,11,14,18,23,25]
private noncomputable def box570 : List (Fin 29) := [2,6,11,13,18,23,27]
private noncomputable def box571 : List (Fin 29) := [2,5,7,12,20,24,28]
private noncomputable def box572 : List (Fin 29) := [5,7,11,12,18,21,25]
private noncomputable def box573 : List (Fin 29) := [6,8,11,14,17,21,23]
private noncomputable def box574 : List (Fin 29) := [3,7,10,13,17,21,27]
private noncomputable def box575 : List (Fin 29) := [2,6,10,14,18,21,28]
private noncomputable def box576 : List (Fin 29) := [5,7,11,14,17,20,25]
private noncomputable def box577 : List (Fin 29) := [2,7,10,14,21,23,25]
private noncomputable def box578 : List (Fin 29) := [3,6,12,14,20,21,25]
private noncomputable def box579 : List (Fin 29) := [2,5,10,13,20,23,27]
private noncomputable def box580 : List (Fin 29) := [2,8,12,13,20,22,25]
private noncomputable def box581 : List (Fin 29) := [2,7,11,12,17,22,28]
private noncomputable def box582 : List (Fin 29) := [1,6,11,12,20,23,28]
private noncomputable def box583 : List (Fin 29) := [2,7,10,12,19,23,27]
private noncomputable def box584 : List (Fin 29) := [6,7,10,13,17,21,25]
private noncomputable def box585 : List (Fin 29) := [4,8,12,13,17,20,25]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(1073,box27),(1479,box568),(29,box569),(145,box199),(319,box570),(87,box571),(319,box572),(319,box573),(203,box574),(261,box575),(435,box576),(551,box11),(116,box577),(319,box578),(232,box579),(87,box580),(58,box581),(145,box582),(319,box583),(87,box584),(145,box585)] [] 1624
private theorem checked93 : leaf93.checkCount tally 6 376740 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box586 : List (Fin 29) := [2,6,10,12,19,21,26]
private noncomputable def pos94 := box586 :: pos92
private noncomputable def neg94 := box586 :: neg5
private noncomputable def mask94 := fullMask 1 box586 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box586 ||| a) eq92
private noncomputable def box587 : List (Fin 29) := [5,7,11,14,18,22,23]
private noncomputable def box588 : List (Fin 29) := [4,7,9,13,17,20,27]
private noncomputable def box589 : List (Fin 29) := [1,7,12,17,21,22,25]
private noncomputable def box590 : List (Fin 29) := [4,8,12,16,17,20,23]
private noncomputable def box591 : List (Fin 29) := [4,8,13,15,17,20,23]
private noncomputable def box592 : List (Fin 29) := [3,7,11,16,20,22,23]
private noncomputable def box593 : List (Fin 29) := [4,9,10,14,18,22,23]
private noncomputable def box594 : List (Fin 29) := [2,4,11,16,20,22,27]
private noncomputable def box595 : List (Fin 29) := [4,7,10,14,16,22,25]
private noncomputable def box596 : List (Fin 29) := [5,9,11,14,17,20,23]
private noncomputable def box597 : List (Fin 29) := [1,6,11,16,20,23,26]
private noncomputable def box598 : List (Fin 29) := [1,6,14,17,19,23,25]
private noncomputable def box599 : List (Fin 29) := [4,7,13,14,19,21,23]
private noncomputable def box600 : List (Fin 29) := [4,8,11,13,19,22,23]
private noncomputable def box601 : List (Fin 29) := [1,4,11,14,21,23,28]
private noncomputable def box602 : List (Fin 29) := [1,4,7,15,20,25,28]
private noncomputable def box603 : List (Fin 29) := [7,9,11,14,17,20,22]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(841,box27),(841,box586),(290,box587),(116,box12),(145,box588),(696,box11),(29,box589),(29,box590),(116,box591),(174,box592),(29,box593),(174,box594),(174,box595),(29,box596),(58,box597),(116,box598),(29,box599),(29,box600),(116,box601),(58,box602),(116,box603)] [] 1015
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box604 : List (Fin 29) := [4,7,11,12,15,19,26]
private noncomputable def pos96 := box604 :: pos94
private noncomputable def neg96 := box604 :: neg5
private noncomputable def mask96 : Nat := unionDigits% 29 1 1 mask80 [1,4,12,14,20,21,23] [2,6,9,11,13,18,27] [2,4,9,12,17,22,25] [2,6,10,12,14,21,26] [1,2,5,10,22,26,27] [1,4,9,15,19,22,26] [2,6,10,12,19,21,26] [4,7,11,12,15,19,26]
private theorem cached96 : fullMask 1 box604 ||| mask94 = mask96 := by decide +kernel
private theorem eq96 : fullUnion 1 pos96 = mask96 := (congrArg (fun a => fullMask 1 box604 ||| a) eq94).trans cached96
private noncomputable def box605 : List (Fin 29) := [1,9,10,16,21,22,25]
private noncomputable def box606 : List (Fin 29) := [1,4,6,13,20,26,28]
private noncomputable def box607 : List (Fin 29) := [1,6,10,14,19,23,27]
private noncomputable def box608 : List (Fin 29) := [1,7,12,16,18,22,26]
private noncomputable def box609 : List (Fin 29) := [2,4,9,17,21,23,26]
private noncomputable def box610 : List (Fin 29) := [1,6,8,12,20,25,27]
private noncomputable def box611 : List (Fin 29) := [2,6,10,17,19,22,26]
private noncomputable def box612 : List (Fin 29) := [3,6,10,14,18,22,25]
private noncomputable def box613 : List (Fin 29) := [1,5,10,17,21,23,26]
private noncomputable def box614 : List (Fin 29) := [2,5,9,12,20,22,28]
private noncomputable def box615 : List (Fin 29) := [5,8,11,13,16,20,23]
private noncomputable def box616 : List (Fin 29) := [2,10,11,14,17,21,25]
private noncomputable def box617 : List (Fin 29) := [1,5,7,13,21,25,27]
private noncomputable def box618 : List (Fin 29) := [4,7,9,11,16,21,27]
private noncomputable def box619 : List (Fin 29) := [2,4,7,17,20,22,28]
private noncomputable def box620 : List (Fin 29) := [1,6,11,18,20,22,26]
private noncomputable def box621 : List (Fin 29) := [2,8,12,17,19,21,23]
private noncomputable def box622 : List (Fin 29) := [1,7,11,16,20,22,26]
private noncomputable def box623 : List (Fin 29) := [2,9,12,14,18,20,25]
private noncomputable def box624 : List (Fin 29) := [6,9,12,13,16,19,22]
private noncomputable def box625 : List (Fin 29) := [3,7,11,13,17,20,26]
private noncomputable def box626 : List (Fin 29) := [3,9,11,13,16,20,25]
private noncomputable def box627 : List (Fin 29) := [4,9,11,14,16,20,23]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(203,box605),(2871,box27),(406,box606),(2001,box11),(1276,box607),(58,box608),(2001,box604),(725,box609),(319,box610),(87,box611),(1769,box612),(696,box613),(406,box614),(551,box615),(841,box616),(1218,box617),(58,box618),(1189,box619),(551,box620),(1131,box621),(145,box622),(493,box623),(464,box624),(203,box625),(29,box626),(493,box627)] [] 4872
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box628 : List (Fin 29) := [1,5,11,14,16,20,28]
private noncomputable def box629 : List (Fin 29) := [1,5,10,16,17,23,26]
private noncomputable def box630 : List (Fin 29) := [1,5,10,14,20,23,25]
private noncomputable def box631 : List (Fin 29) := [1,5,10,13,19,22,27]
private noncomputable def box632 : List (Fin 29) := [2,5,10,14,18,22,26]
private noncomputable def box633 : List (Fin 29) := [0,5,12,17,18,24,25]
private noncomputable def box634 : List (Fin 29) := [0,5,13,14,17,24,26]
private noncomputable def box635 : List (Fin 29) := [0,5,13,15,20,23,25]
private noncomputable def box636 : List (Fin 29) := [0,5,8,12,17,24,28]
private noncomputable def box637 : List (Fin 29) := [3,4,9,16,18,21,26]
private noncomputable def box638 : List (Fin 29) := [1,3,4,16,21,24,28]
private noncomputable def box639 : List (Fin 29) := [3,4,8,13,18,21,27]
private noncomputable def box640 : List (Fin 29) := [2,4,7,18,19,23,25]
private noncomputable def box641 : List (Fin 29) := [7,9,10,12,14,16,25]
private noncomputable def box642 : List (Fin 29) := [7,9,11,12,15,16,23]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(29,box628),(29,box629),(87,box630),(116,box631),(87,box632),(29,box633),(29,box634),(29,box635),(116,box636),(58,box637),(29,box638),(116,box639),(29,box640),(29,box641),(29,box642)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask96 pos96 neg5 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq96 checked98
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg5 := SignCertificate.splitExcludes box604 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg5 := SignCertificate.splitExcludes box586 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg5 := SignCertificate.splitExcludes box568 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg5 := SignCertificate.splitExcludes box547 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg5 := SignCertificate.splitExcludes box538 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg5 := SignCertificate.splitExcludes box521 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg5 := SignCertificate.splitExcludes box509 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg5 := SignCertificate.splitExcludes box486 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg5 := SignCertificate.splitExcludes box477 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg5 := SignCertificate.splitExcludes box465 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg5 := SignCertificate.splitExcludes box459 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg5 := SignCertificate.splitExcludes box454 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg5 := SignCertificate.splitExcludes box447 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos20 neg5 := SignCertificate.splitExcludes box438 (by decide) ok72 ok71
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg5 := SignCertificate.splitExcludes box104 (by decide) ok70 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg5 := SignCertificate.splitExcludes box97 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg5 := SignCertificate.splitExcludes box85 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg5 := SignCertificate.splitExcludes box77 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg5 := SignCertificate.splitExcludes box62 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg5 := SignCertificate.splitExcludes box49 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg5 := SignCertificate.splitExcludes box35 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.splitExcludes box28 (by decide) ok8 ok7
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box27 (by decide) region18 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box21 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box15 (by decide) ok3 ok2
private noncomputable def box643 : List (Fin 29) := [3,6,8,11,16,19,23]
private noncomputable def pos100 := box643 :: pos0
private noncomputable def neg100 := box643 :: seedNeg
private noncomputable def mask100 := fullMask 1 box643 ||| mask0
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box643 ||| a) eq0
private noncomputable def box644 : List (Fin 29) := [2,10,13,16,18,22,26]
private noncomputable def box645 : List (Fin 29) := [2,8,9,14,20,22,28]
private noncomputable def box646 : List (Fin 29) := [2,7,14,16,17,21,28]
private noncomputable def box647 : List (Fin 29) := [1,7,14,17,20,22,28]
private noncomputable def box648 : List (Fin 29) := [2,6,10,15,19,22,28]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(232,box643),(29,box644),(29,box645),(203,box11),(174,box12),(58,box646),(29,box647),(87,box648)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask0 pos0 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos0 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq0 checked101
private noncomputable def box649 : List (Fin 29) := [2,4,6,10,13,22,25]
private noncomputable def pos102 := box649 :: pos100
private noncomputable def neg102 := box649 :: seedNeg
private noncomputable def mask102 := fullMask 1 box649 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box649 ||| a) eq100
private noncomputable def box650 : List (Fin 29) := [1,8,12,15,19,23,28]
private noncomputable def box651 : List (Fin 29) := [1,10,15,17,20,21,28]
private noncomputable def box652 : List (Fin 29) := [3,8,14,17,19,20,26]
private noncomputable def box653 : List (Fin 29) := [3,8,11,16,18,20,27]
private noncomputable def box654 : List (Fin 29) := [8,9,15,17,19,21,23]
private noncomputable def box655 : List (Fin 29) := [3,7,12,16,19,21,26]
private noncomputable def box656 : List (Fin 29) := [1,7,11,17,19,23,28]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(290,box649),(58,box650),(174,box11),(116,box651),(29,box652),(29,box653),(29,box654),(29,box12),(58,box655),(29,box656)] [] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box657 : List (Fin 29) := [1,6,9,12,16,19,25]
private noncomputable def pos104 := box657 :: pos102
private noncomputable def neg104 := box657 :: seedNeg
private noncomputable def mask104 := fullMask 1 box657 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box657 ||| a) eq102
private noncomputable def box658 : List (Fin 29) := [2,4,11,15,21,23,28]
private noncomputable def box659 : List (Fin 29) := [4,5,11,15,17,23,27]
private noncomputable def box660 : List (Fin 29) := [7,8,14,16,21,22,23]
private noncomputable def box661 : List (Fin 29) := [2,5,8,17,22,23,28]
private noncomputable def box662 : List (Fin 29) := [3,5,8,18,21,22,28]
private noncomputable def box663 : List (Fin 29) := [3,5,12,15,21,23,26]
private noncomputable def box664 : List (Fin 29) := [3,6,8,14,21,22,28]
private noncomputable def box665 : List (Fin 29) := [4,7,8,15,18,23,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(261,box13),(1740,box657),(493,box658),(58,box659),(145,box660),(87,box661),(348,box662),(493,box11),(29,box663),(261,box12),(87,box664),(203,box665)] [] 1015
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box666 : List (Fin 29) := [0,5,6,13,20,23,28]
private noncomputable def pos106 := box666 :: pos104
private noncomputable def neg106 := box666 :: seedNeg
private noncomputable def mask106 := fullMask 1 box666 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box666 ||| a) eq104
private noncomputable def box667 : List (Fin 29) := [1,7,9,11,17,21,25]
private noncomputable def pos107 := box667 :: pos104
private noncomputable def neg107 := box667 :: neg106
private noncomputable def mask107 := fullMask 1 box667 ||| mask104
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box667 ||| a) eq104
private noncomputable def box668 : List (Fin 29) := [3,5,11,16,19,22,27]
private noncomputable def box669 : List (Fin 29) := [3,4,11,16,19,24,27]
private noncomputable def box670 : List (Fin 29) := [4,9,13,14,16,19,28]
private noncomputable def box671 : List (Fin 29) := [3,9,13,15,16,21,27]
private noncomputable def box672 : List (Fin 29) := [10,13,14,16,19,20,23]
private noncomputable def box673 : List (Fin 29) := [3,12,15,16,18,19,27]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(174,box666),(406,box667),(58,box668),(29,box669),(145,box12),(29,box13),(29,box670),(58,box671),(29,box672),(29,box673)] [(145,box14)] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask104 pos104 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos104 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq104 checked108
private noncomputable def box674 : List (Fin 29) := [2,7,10,15,16,20,22]
private noncomputable def pos109 := box674 :: pos107
private noncomputable def neg109 := box674 :: neg106
private noncomputable def mask109 := fullMask 1 box674 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box674 ||| a) eq107
private noncomputable def box675 : List (Fin 29) := [3,6,8,12,19,24,28]
private noncomputable def box676 : List (Fin 29) := [1,6,12,17,19,23,28]
private noncomputable def box677 : List (Fin 29) := [1,7,11,16,19,23,28]
private noncomputable def box678 : List (Fin 29) := [4,6,9,11,19,23,28]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(58,box666),(957,box674),(493,box12),(29,box13),(725,box11),(232,box675),(29,box676),(29,box677),(116,box678)] [(145,box14)] 609
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box679 : List (Fin 29) := [5,7,9,12,16,17,19]
private noncomputable def pos111 := box679 :: pos109
private noncomputable def neg111 := box679 :: neg106
private noncomputable def mask111 := fullMask 1 box679 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box679 ||| a) eq109
private noncomputable def box680 : List (Fin 29) := [2,7,10,11,18,25,28]
private noncomputable def box681 : List (Fin 29) := [2,4,8,13,22,25,28]
private noncomputable def box682 : List (Fin 29) := [2,6,10,17,22,23,26]
private noncomputable def box683 : List (Fin 29) := [2,4,9,16,22,23,28]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(29,box680),(203,box13),(232,box679),(58,box681),(116,box12),(87,box682),(29,box683),(87,box666)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box684 : List (Fin 29) := [4,7,9,12,16,17,22]
private noncomputable def pos113 := box684 :: pos111
private noncomputable def neg113 := box684 :: neg106
private noncomputable def mask113 : Nat := unionDigits% 29 1 1 seedMask [0,9,12,16,20,21,25] [3,6,8,11,16,19,23] [2,4,6,10,13,22,25] [1,6,9,12,16,19,25] [1,7,9,11,17,21,25] [2,7,10,15,16,20,22] [5,7,9,12,16,17,19] [4,7,9,12,16,17,22]
private theorem cached113 : fullMask 1 box684 ||| mask111 = mask113 := by decide +kernel
private theorem eq113 : fullUnion 1 pos113 = mask113 := (congrArg (fun a => fullMask 1 box684 ||| a) eq111).trans cached113
private noncomputable def box685 : List (Fin 29) := [2,5,14,15,19,25,26]
private noncomputable def box686 : List (Fin 29) := [2,8,11,15,19,20,28]
private noncomputable def box687 : List (Fin 29) := [2,8,14,18,19,21,26]
private noncomputable def box688 : List (Fin 29) := [2,7,10,16,19,24,26]
private noncomputable def box689 : List (Fin 29) := [2,9,11,14,19,23,26]
private noncomputable def box690 : List (Fin 29) := [1,8,10,14,18,24,28]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(290,box666),(464,box684),(406,box13),(58,box685),(58,box686),(29,box687),(203,box688),(29,box689),(29,box690),(29,box11),(87,box12),(29,box40)] [(29,box14)] 406
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box691 : List (Fin 29) := [1,4,11,14,16,21,25]
private noncomputable def pos115 := box691 :: pos113
private noncomputable def neg115 := box691 :: neg106
private noncomputable def mask115 := fullMask 1 box691 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box691 ||| a) eq113
private noncomputable def box692 : List (Fin 29) := [3,8,9,14,19,23,26]
private noncomputable def box693 : List (Fin 29) := [2,7,9,12,19,23,28]
private noncomputable def box694 : List (Fin 29) := [3,7,8,12,18,23,28]
private noncomputable def box695 : List (Fin 29) := [3,8,10,12,19,22,27]
private noncomputable def box696 : List (Fin 29) := [6,8,10,15,19,23,24]
private noncomputable def box697 : List (Fin 29) := [6,8,15,16,19,20,24]
private noncomputable def box698 : List (Fin 29) := [2,8,9,15,20,24,26]
private noncomputable def box699 : List (Fin 29) := [2,8,9,19,20,23,26]
private noncomputable def box700 : List (Fin 29) := [6,8,10,16,20,22,24]
private noncomputable def box701 : List (Fin 29) := [2,7,9,14,18,22,28]
private noncomputable def box702 : List (Fin 29) := [3,7,9,17,20,22,26]
private noncomputable def box703 : List (Fin 29) := [3,7,10,16,17,20,28]
private noncomputable def box704 : List (Fin 29) := [2,6,10,17,19,24,26]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(4669,box691),(1798,box11),(1595,box666),(638,box692),(290,box693),(232,box694),(1247,box695),(58,box696),(29,box697),(261,box698),(232,box699),(348,box700),(87,box701),(87,box702),(841,box703),(551,box704)] [(348,box14)] 3045
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box705 : List (Fin 29) := [1,4,6,10,14,20,28]
private noncomputable def pos117 := box705 :: pos115
private noncomputable def neg117 := box705 :: neg106
private noncomputable def mask117 := fullMask 1 box705 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box705 ||| a) eq115
private noncomputable def box706 : List (Fin 29) := [3,8,12,15,19,22,25]
private noncomputable def box707 : List (Fin 29) := [3,7,12,16,18,23,25]
private noncomputable def box708 : List (Fin 29) := [2,9,12,17,19,23,25]
private noncomputable def box709 : List (Fin 29) := [2,8,12,15,18,23,26]
private noncomputable def box710 : List (Fin 29) := [2,7,13,17,20,23,25]
private noncomputable def box711 : List (Fin 29) := [2,8,14,17,19,21,26]
private noncomputable def box712 : List (Fin 29) := [2,7,11,15,18,22,27]
private noncomputable def box713 : List (Fin 29) := [7,10,12,16,19,21,23]
private noncomputable def box714 : List (Fin 29) := [3,7,11,16,21,22,25]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(203,box705),(29,box706),(29,box707),(174,box11),(29,box708),(29,box12),(87,box101),(58,box709),(58,box710),(29,box711),(29,box712),(29,box713),(58,box714)] [] 203
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box715 : List (Fin 29) := [2,8,11,15,17,19,22]
private noncomputable def pos119 := box715 :: pos117
private noncomputable def neg119 := box715 :: neg106
private noncomputable def mask119 := fullMask 1 box715 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box715 ||| a) eq117
private noncomputable def box716 : List (Fin 29) := [4,7,10,14,16,24,26]
private noncomputable def box717 : List (Fin 29) := [4,7,9,12,18,25,26]
private noncomputable def box718 : List (Fin 29) := [3,7,12,13,16,21,28]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(145,box13),(174,box666),(232,box715),(29,box12),(58,box716),(116,box717),(58,box11),(29,box718)] [] 203
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box719 : List (Fin 29) := [1,4,7,15,19,21,25]
private noncomputable def pos121 := box719 :: pos119
private noncomputable def neg121 := box719 :: neg106
private noncomputable def mask121 := fullMask 1 box719 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box719 ||| a) eq119
private noncomputable def box720 : List (Fin 29) := [2,6,9,14,19,22,28]
private noncomputable def box721 : List (Fin 29) := [5,10,15,17,18,21,23]
private noncomputable def box722 : List (Fin 29) := [3,10,11,13,16,20,28]
private noncomputable def box723 : List (Fin 29) := [3,9,11,15,17,20,27]
private noncomputable def box724 : List (Fin 29) := [2,9,12,16,17,20,28]
private noncomputable def box725 : List (Fin 29) := [6,11,13,14,17,21,24]
private noncomputable def box726 : List (Fin 29) := [3,8,11,14,17,22,26]
private noncomputable def box727 : List (Fin 29) := [7,10,11,14,17,22,24]
private noncomputable def box728 : List (Fin 29) := [2,9,12,14,17,24,26]
private noncomputable def box729 : List (Fin 29) := [2,7,10,13,16,23,28]
private noncomputable def box730 : List (Fin 29) := [2,9,11,12,18,23,27]
private noncomputable def box731 : List (Fin 29) := [3,6,10,12,16,23,28]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(116,box720),(29,box721),(4379,box719),(319,box722),(580,box723),(87,box724),(2175,box11),(1073,box666),(29,box725),(1479,box726),(406,box727),(638,box728),(232,box729),(1044,box730),(870,box731)] [] 3248
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box732 : List (Fin 29) := [2,7,9,11,15,18,26]
private noncomputable def pos123 := box732 :: pos121
private noncomputable def neg123 := box732 :: neg106
private noncomputable def mask123 := fullMask 1 box732 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box732 ||| a) eq121
private noncomputable def box733 : List (Fin 29) := [4,7,12,16,17,22,25]
private noncomputable def box734 : List (Fin 29) := [1,6,12,17,19,22,28]
private noncomputable def box735 : List (Fin 29) := [4,10,14,16,19,20,24]
private noncomputable def box736 : List (Fin 29) := [1,8,13,17,19,22,27]
private noncomputable def box737 : List (Fin 29) := [3,8,12,17,19,21,25]
private noncomputable def box738 : List (Fin 29) := [3,5,14,17,19,23,25]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(174,box13),(174,box666),(203,box732),(145,box733),(29,box734),(29,box735),(29,box736),(29,box737),(29,box738)] [] 203
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box739 : List (Fin 29) := [1,3,9,12,19,21,26]
private noncomputable def pos125 := box739 :: pos123
private noncomputable def neg125 := box739 :: neg106
private noncomputable def mask125 := fullMask 1 box739 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box739 ||| a) eq123
private noncomputable def box740 : List (Fin 29) := [2,7,14,17,20,22,25]
private noncomputable def box741 : List (Fin 29) := [4,8,14,15,18,20,25]
private noncomputable def box742 : List (Fin 29) := [5,7,11,15,16,23,25]
private noncomputable def box743 : List (Fin 29) := [2,7,8,16,18,22,28]
private noncomputable def box744 : List (Fin 29) := [6,8,12,14,17,22,24]
private noncomputable def box745 : List (Fin 29) := [4,8,11,14,16,24,25]
private noncomputable def box746 : List (Fin 29) := [4,7,10,15,17,24,25]
private noncomputable def box747 : List (Fin 29) := [2,4,10,15,17,24,28]
private noncomputable def box748 : List (Fin 29) := [2,7,10,14,17,23,27]
private noncomputable def box749 : List (Fin 29) := [4,6,10,15,16,20,28]
private noncomputable def box750 : List (Fin 29) := [2,8,11,15,17,22,27]
private noncomputable def box751 : List (Fin 29) := [4,7,11,14,18,22,25]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(116,box740),(116,box741),(812,box739),(203,box742),(464,box666),(116,box743),(348,box11),(29,box744),(145,box745),(87,box746),(116,box747),(145,box748),(116,box749),(319,box750),(87,box286),(145,box751)] [] 812
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box752 : List (Fin 29) := [3,7,9,10,15,19,25]
private noncomputable def pos127 := box752 :: pos125
private noncomputable def neg127 := box752 :: neg106
private noncomputable def mask127 := fullMask 1 box752 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box752 ||| a) eq125
private noncomputable def box753 : List (Fin 29) := [2,6,14,16,18,21,27]
private noncomputable def box754 : List (Fin 29) := [2,8,13,16,17,21,27]
private noncomputable def box755 : List (Fin 29) := [8,11,14,17,18,21,22]
private noncomputable def box756 : List (Fin 29) := [2,7,11,16,18,23,26]
private noncomputable def box757 : List (Fin 29) := [1,8,16,18,20,22,26]
private noncomputable def box758 : List (Fin 29) := [1,7,12,17,18,23,27]
private noncomputable def box759 : List (Fin 29) := [4,10,15,17,18,21,23]
private noncomputable def box760 : List (Fin 29) := [4,8,11,16,18,22,24]
private noncomputable def box761 : List (Fin 29) := [1,7,11,17,18,22,28]
private noncomputable def box762 : List (Fin 29) := [2,6,10,17,18,22,27]
private noncomputable def box763 : List (Fin 29) := [2,5,15,16,21,22,26]
private noncomputable def box764 : List (Fin 29) := [2,4,12,17,18,22,28]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(783,box12),(1015,box752),(812,box666),(464,box750),(116,box753),(87,box754),(58,box755),(87,box756),(116,box757),(87,box758),(29,box759),(58,box760),(174,box11),(58,box761),(87,box762),(29,box763),(145,box764)] [] 1015
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box765 : List (Fin 29) := [1,3,8,12,16,22,27]
private noncomputable def pos129 := box765 :: pos127
private noncomputable def neg129 := box765 :: neg106
private noncomputable def mask129 : Nat := unionDigits% 29 1 1 mask113 [1,4,11,14,16,21,25] [1,4,6,10,14,20,28] [2,8,11,15,17,19,22] [1,4,7,15,19,21,25] [2,7,9,11,15,18,26] [1,3,9,12,19,21,26] [3,7,9,10,15,19,25] [1,3,8,12,16,22,27]
private theorem cached129 : fullMask 1 box765 ||| mask127 = mask129 := by decide +kernel
private theorem eq129 : fullUnion 1 pos129 = mask129 := (congrArg (fun a => fullMask 1 box765 ||| a) eq127).trans cached129
private noncomputable def box766 : List (Fin 29) := [5,8,11,15,18,20,25]
private noncomputable def box767 : List (Fin 29) := [7,9,11,16,18,19,25]
private noncomputable def box768 : List (Fin 29) := [2,9,11,17,18,24,25]
private noncomputable def box769 : List (Fin 29) := [2,7,11,15,17,25,26]
private noncomputable def box770 : List (Fin 29) := [2,7,11,14,18,24,26]
private noncomputable def box771 : List (Fin 29) := [2,7,10,15,17,21,28]
private noncomputable def box772 : List (Fin 29) := [5,7,13,15,18,21,24]
private noncomputable def box773 : List (Fin 29) := [4,7,10,16,17,21,26]
private noncomputable def box774 : List (Fin 29) := [4,8,10,15,19,21,25]
private noncomputable def box775 : List (Fin 29) := [5,7,11,17,19,21,24]
private noncomputable def box776 : List (Fin 29) := [2,10,11,15,17,23,26]
private noncomputable def box777 : List (Fin 29) := [2,6,11,17,18,23,26]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(928,box765),(87,box766),(232,box767),(58,box768),(580,box666),(29,box769),(232,box12),(145,box365),(232,box770),(116,box771),(116,box772),(58,box773),(406,box774),(29,box775),(29,box776),(87,box777)] [] 812
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box778 : List (Fin 29) := [2,4,7,11,17,22,26]
private noncomputable def pos131 := box778 :: pos129
private noncomputable def neg131 := box778 :: neg106
private noncomputable def mask131 := fullMask 1 box778 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box778 ||| a) eq129
private noncomputable def box779 : List (Fin 29) := [3,9,12,18,19,20,25]
private noncomputable def box780 : List (Fin 29) := [6,9,13,15,18,20,23]
private noncomputable def box781 : List (Fin 29) := [1,8,12,16,19,21,28]
private noncomputable def box782 : List (Fin 29) := [8,9,13,15,16,19,25]
private noncomputable def box783 : List (Fin 29) := [7,10,12,15,16,19,25]
private noncomputable def box784 : List (Fin 29) := [3,8,12,13,18,23,25]
private noncomputable def box785 : List (Fin 29) := [3,7,14,16,18,21,25]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(116,box13),(29,box779),(203,box778),(29,box780),(87,box11),(145,box666),(58,box781),(29,box782),(87,box783),(29,box784),(29,box785)] [] 203
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box786 : List (Fin 29) := [1,3,6,8,18,23,28]
private noncomputable def pos133 := box786 :: pos131
private noncomputable def neg133 := box786 :: neg106
private noncomputable def mask133 := fullMask 1 box786 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box786 ||| a) eq131
private noncomputable def box787 : List (Fin 29) := [2,7,10,16,20,22,26]
private noncomputable def box788 : List (Fin 29) := [6,7,11,13,17,20,26]
private noncomputable def box789 : List (Fin 29) := [2,10,13,14,20,21,26]
private noncomputable def box790 : List (Fin 29) := [2,5,14,16,19,21,27]
private noncomputable def box791 : List (Fin 29) := [2,9,10,15,17,22,27]
private noncomputable def box792 : List (Fin 29) := [2,8,12,15,17,21,27]
private noncomputable def box793 : List (Fin 29) := [7,11,15,16,17,21,22]
private noncomputable def box794 : List (Fin 29) := [5,10,12,13,16,21,25]
private noncomputable def box795 : List (Fin 29) := [5,7,11,15,16,22,25]
private noncomputable def box796 : List (Fin 29) := [4,7,10,13,17,20,27]
private noncomputable def box797 : List (Fin 29) := [4,7,10,15,19,21,25]
private noncomputable def box798 : List (Fin 29) := [4,10,11,16,17,20,25]
private noncomputable def box799 : List (Fin 29) := [4,9,11,14,17,21,25]
private noncomputable def box800 : List (Fin 29) := [2,10,14,16,19,21,25]
private noncomputable def box801 : List (Fin 29) := [5,9,12,15,17,19,25]
private noncomputable def box802 : List (Fin 29) := [4,7,13,15,17,21,25]
private noncomputable def box803 : List (Fin 29) := [2,10,13,15,18,21,26]
private noncomputable def box804 : List (Fin 29) := [2,7,11,13,19,22,27]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(870,box787),(3857,box786),(1595,box11),(145,box788),(2262,box12),(87,box789),(145,box790),(580,box791),(580,box792),(551,box793),(551,box794),(1102,box795),(203,box796),(58,box797),(290,box798),(1015,box799),(348,box800),(464,box801),(29,box802),(493,box803),(754,box804)] [] 3857
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box805 : List (Fin 29) := [1,2,7,9,16,25,28]
private noncomputable def pos135 := box805 :: pos133
private noncomputable def neg135 := box805 :: neg106
private noncomputable def mask135 := fullMask 1 box805 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box805 ||| a) eq133
private noncomputable def box806 : List (Fin 29) := [2,4,12,17,20,22,27]
private noncomputable def box807 : List (Fin 29) := [3,6,11,15,17,22,26]
private noncomputable def box808 : List (Fin 29) := [5,8,11,15,19,22,23]
private noncomputable def box809 : List (Fin 29) := [6,10,12,16,19,21,22]
private noncomputable def box810 : List (Fin 29) := [4,8,14,15,19,21,23]
private noncomputable def box811 : List (Fin 29) := [4,10,11,17,19,21,23]
private noncomputable def box812 : List (Fin 29) := [4,6,11,15,18,20,26]
private noncomputable def box813 : List (Fin 29) := [3,6,12,13,17,21,27]
private noncomputable def box814 : List (Fin 29) := [3,8,12,14,18,20,26]
private noncomputable def box815 : List (Fin 29) := [3,10,13,17,19,21,23]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(29,box806),(58,box807),(29,box666),(29,box13),(203,box805),(87,box808),(29,box809),(116,box11),(58,box810),(29,box811),(29,box812),(58,box12),(29,box813),(58,box814),(29,box815)] [(29,box4)] 203
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box816 : List (Fin 29) := [2,6,9,16,18,21,22]
private noncomputable def pos137 := box816 :: pos135
private noncomputable def neg137 := box816 :: neg106
private noncomputable def mask137 := fullMask 1 box816 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box816 ||| a) eq135
private noncomputable def box817 : List (Fin 29) := [3,8,10,11,17,21,28]
private noncomputable def box818 : List (Fin 29) := [3,7,8,11,17,23,28]
private noncomputable def box819 : List (Fin 29) := [1,4,13,15,17,25,28]
private noncomputable def box820 : List (Fin 29) := [1,5,10,14,17,25,28]
private noncomputable def box821 : List (Fin 29) := [5,8,12,15,17,19,25]
private noncomputable def box822 : List (Fin 29) := [1,8,10,14,17,25,27]
private noncomputable def box823 : List (Fin 29) := [1,8,12,14,16,25,27]
private noncomputable def box824 : List (Fin 29) := [3,7,11,12,15,23,27]
private noncomputable def box825 : List (Fin 29) := [3,7,11,13,17,19,28]
private noncomputable def box826 : List (Fin 29) := [1,8,10,15,19,25,26]
private noncomputable def box827 : List (Fin 29) := [1,8,11,14,19,25,26]
private noncomputable def box828 : List (Fin 29) := [4,8,11,16,17,20,25]
private noncomputable def box829 : List (Fin 29) := [1,5,10,12,19,25,28]
private noncomputable def box830 : List (Fin 29) := [3,8,10,15,17,23,25]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(232,box11),(232,box666),(58,box13),(638,box816),(435,box12),(87,box817),(29,box818),(58,box819),(58,box820),(29,box821),(58,box822),(29,box823),(232,box824),(87,box825),(116,box826),(58,box827),(116,box828),(58,box829),(87,box830)] [(174,box14)] 609
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box831 : List (Fin 29) := [3,9,11,15,16,18,21]
private noncomputable def pos139 := box831 :: pos137
private noncomputable def neg139 := box831 :: neg106
private noncomputable def mask139 := fullMask 1 box831 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box831 ||| a) eq137
private noncomputable def box832 : List (Fin 29) := [2,6,8,12,19,25,27]
private noncomputable def box833 : List (Fin 29) := [1,7,10,17,20,23,26]
private noncomputable def box834 : List (Fin 29) := [4,7,10,14,17,22,25]
private noncomputable def box835 : List (Fin 29) := [2,4,8,15,19,25,27]
private noncomputable def box836 : List (Fin 29) := [1,7,8,17,19,24,27]
private noncomputable def box837 : List (Fin 29) := [2,8,12,15,19,22,25]
private noncomputable def box838 : List (Fin 29) := [2,7,10,12,17,22,28]
private noncomputable def box839 : List (Fin 29) := [1,6,8,11,21,25,28]
private noncomputable def box840 : List (Fin 29) := [1,7,9,16,20,25,26]
private noncomputable def box841 : List (Fin 29) := [2,8,9,16,17,22,27]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(145,box11),(58,box13),(348,box831),(261,box666),(87,box832),(232,box12),(145,box833),(116,box834),(58,box835),(29,box836),(145,box837),(87,box838),(58,box839),(29,box840),(29,box841)] [(145,box14)] 406
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box842 : List (Fin 29) := [2,4,8,12,16,20,28]
private noncomputable def pos141 := box842 :: pos139
private noncomputable def neg141 := box842 :: neg106
private noncomputable def mask141 := fullMask 1 box842 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box842 ||| a) eq139
private noncomputable def box843 : List (Fin 29) := [1,8,14,16,18,22,26]
private noncomputable def box844 : List (Fin 29) := [1,7,12,18,19,22,26]
private noncomputable def box845 : List (Fin 29) := [3,6,10,14,18,23,25]
private noncomputable def box846 : List (Fin 29) := [1,6,11,15,21,23,26]
private noncomputable def box847 : List (Fin 29) := [1,7,14,17,19,23,25]
private noncomputable def box848 : List (Fin 29) := [3,7,11,15,19,21,25]
private noncomputable def box849 : List (Fin 29) := [3,7,14,17,19,22,23]
private noncomputable def box850 : List (Fin 29) := [1,7,10,16,19,22,27]
private noncomputable def box851 : List (Fin 29) := [4,7,10,13,17,22,25]
private noncomputable def box852 : List (Fin 29) := [6,10,11,14,17,19,24]
private noncomputable def box853 : List (Fin 29) := [3,7,11,14,17,21,26]
private noncomputable def box854 : List (Fin 29) := [3,9,10,15,17,22,25]
private noncomputable def box855 : List (Fin 29) := [2,7,11,17,19,22,25]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(319,box11),(377,box842),(29,box843),(29,box844),(29,box845),(232,box846),(87,box847),(87,box848),(29,box666),(29,box849),(29,box850),(87,box851),(29,box852),(29,box853),(58,box13),(87,box854),(87,box400),(29,box855)] [] 406
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box856 : List (Fin 29) := [2,3,11,15,17,23,26]
private noncomputable def pos143 := box856 :: pos141
private noncomputable def neg143 := box856 :: neg106
private noncomputable def mask143 := fullMask 1 box856 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box856 ||| a) eq141
private noncomputable def box857 : List (Fin 29) := [4,8,10,12,17,20,26]
private noncomputable def box858 : List (Fin 29) := [3,6,11,14,17,22,25]
private noncomputable def box859 : List (Fin 29) := [3,8,11,14,19,20,25]
private noncomputable def box860 : List (Fin 29) := [1,7,10,12,16,24,28]
private noncomputable def box861 : List (Fin 29) := [1,5,10,16,20,22,27]
private noncomputable def box862 : List (Fin 29) := [2,7,10,12,16,22,28]
private noncomputable def box863 : List (Fin 29) := [4,7,10,12,19,21,25]
private noncomputable def box864 : List (Fin 29) := [2,6,10,16,20,22,25]
private noncomputable def box865 : List (Fin 29) := [1,6,9,12,16,25,28]
private noncomputable def box866 : List (Fin 29) := [1,7,12,14,20,22,26]
private noncomputable def box867 : List (Fin 29) := [4,7,9,14,18,21,25]
private noncomputable def box868 : List (Fin 29) := [1,8,10,16,18,20,28]
private noncomputable def box869 : List (Fin 29) := [1,8,11,15,18,20,28]
private noncomputable def box870 : List (Fin 29) := [4,8,11,14,17,20,24]
private noncomputable def box871 : List (Fin 29) := [3,7,9,13,16,21,27]
private noncomputable def box872 : List (Fin 29) := [2,6,8,14,19,21,28]
private noncomputable def box873 : List (Fin 29) := [1,6,10,14,17,22,28]
private noncomputable def box874 : List (Fin 29) := [1,6,8,16,19,22,28]
private noncomputable def box875 : List (Fin 29) := [2,8,12,15,16,20,27]
private noncomputable def box876 : List (Fin 29) := [4,8,12,13,15,21,25]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(13572,box11),(4350,box666),(15138,box856),(232,box857),(58,box858),(957,box859),(1131,box860),(1885,box861),(377,box862),(8961,box863),(1334,box431),(2581,box864),(435,box865),(580,box12),(3538,box866),(3132,box867),(1160,box868),(290,box869),(3219,box870),(2349,box871),(696,box872),(841,box873),(8874,box874),(986,box13),(696,box875),(3364,box876)] [] 19488
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box877 : List (Fin 29) := [1,8,9,12,16,24,27]
private noncomputable def box878 : List (Fin 29) := [1,7,16,19,20,22,23]
private noncomputable def box879 : List (Fin 29) := [2,8,9,11,17,21,28]
private noncomputable def box880 : List (Fin 29) := [1,4,6,13,18,26,28]
private noncomputable def box881 : List (Fin 29) := [3,5,6,12,19,22,28]
private noncomputable def box882 : List (Fin 29) := [4,6,14,17,18,19,23]
private noncomputable def box883 : List (Fin 29) := [3,7,12,13,17,19,26]
private noncomputable def box884 : List (Fin 29) := [3,6,11,15,19,22,23]
private noncomputable def box885 : List (Fin 29) := [3,4,11,18,20,22,24]
private noncomputable def box886 : List (Fin 29) := [2,7,10,15,18,22,25]
private noncomputable def box887 : List (Fin 29) := [2,6,11,15,18,22,25]
private noncomputable def box888 : List (Fin 29) := [2,7,14,15,17,22,24]
private noncomputable def box889 : List (Fin 29) := [4,6,9,13,16,20,26]
private noncomputable def box890 : List (Fin 29) := [4,5,9,14,16,21,26]
private noncomputable def box891 : List (Fin 29) := [5,7,8,13,16,21,25]
private noncomputable def box892 : List (Fin 29) := [4,8,9,12,16,21,25]
private noncomputable def box893 : List (Fin 29) := [1,3,10,17,19,24,27]
private noncomputable def box894 : List (Fin 29) := [1,5,11,17,20,23,25]
private noncomputable def box895 : List (Fin 29) := [1,10,14,17,18,20,25]
private noncomputable def box896 : List (Fin 29) := [1,4,11,18,19,22,27]
private noncomputable def box897 : List (Fin 29) := [1,4,11,15,19,23,27]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(11339,box877),(1653,box878),(12122,box879),(2262,box880),(1682,box881),(1392,box882),(11397,box883),(2552,box884),(928,box885),(7337,box13),(18763,box886),(6844,box887),(493,box888),(1334,box889),(8352,box890),(5336,box891),(145,box892),(17226,box666),(4466,box893),(696,box894),(2726,box895),(377,box896),(8729,box12),(9773,box897)] [] 33292
private theorem checked145 : leaf145.checkCount tally 6 376740 mask143 pos143 neg106 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq143 checked145
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg106 := SignCertificate.splitExcludes box856 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg106 := SignCertificate.splitExcludes box842 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg106 := SignCertificate.splitExcludes box831 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg106 := SignCertificate.splitExcludes box816 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg106 := SignCertificate.splitExcludes box805 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg106 := SignCertificate.splitExcludes box786 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg106 := SignCertificate.splitExcludes box778 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg106 := SignCertificate.splitExcludes box765 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg106 := SignCertificate.splitExcludes box752 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg106 := SignCertificate.splitExcludes box739 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg106 := SignCertificate.splitExcludes box732 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg106 := SignCertificate.splitExcludes box719 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg106 := SignCertificate.splitExcludes box715 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg106 := SignCertificate.splitExcludes box705 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg106 := SignCertificate.splitExcludes box691 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg106 := SignCertificate.splitExcludes box684 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg106 := SignCertificate.splitExcludes box679 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg106 := SignCertificate.splitExcludes box674 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.splitExcludes box667 (by decide) ok109 ok108
private noncomputable def box898 : List (Fin 29) := [2,4,7,14,17,21,23]
private noncomputable def pos146 := box898 :: pos106
private noncomputable def neg146 := box898 :: seedNeg
private noncomputable def mask146 := fullMask 1 box898 ||| mask106
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box898 ||| a) eq106
private noncomputable def box899 : List (Fin 29) := [5,6,9,12,15,26,28]
private noncomputable def box900 : List (Fin 29) := [8,9,11,12,17,19,28]
private noncomputable def box901 : List (Fin 29) := [1,8,11,12,20,26,28]
private noncomputable def box902 : List (Fin 29) := [1,10,12,15,19,22,28]
private noncomputable def box903 : List (Fin 29) := [3,10,11,14,16,20,28]
private noncomputable def box904 : List (Fin 29) := [6,9,11,13,16,21,26]
private noncomputable def box905 : List (Fin 29) := [6,9,11,15,16,20,26]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(116,box13),(29,box899),(2059,box898),(29,box900),(1334,box11),(319,box12),(638,box901),(203,box902),(261,box903),(58,box904),(174,box905)] [(174,box666)] 1218
private theorem checked147 : leaf147.checkCount tally 6 376740 mask106 pos106 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos106 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq106 checked147
private noncomputable def box906 : List (Fin 29) := [3,7,10,12,16,17,19]
private noncomputable def pos148 := box906 :: pos146
private noncomputable def neg148 := box906 :: seedNeg
private noncomputable def mask148 := fullMask 1 box906 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box906 ||| a) eq146
private noncomputable def box907 : List (Fin 29) := [1,6,8,15,23,25,28]
private noncomputable def box908 : List (Fin 29) := [2,6,11,15,22,23,26]
private noncomputable def box909 : List (Fin 29) := [2,6,9,15,20,22,28]
private noncomputable def box910 : List (Fin 29) := [2,5,8,16,22,23,28]
private noncomputable def box911 : List (Fin 29) := [1,5,8,18,22,25,28]
private noncomputable def box912 : List (Fin 29) := [2,8,11,19,20,23,25]
private noncomputable def box913 : List (Fin 29) := [1,6,8,17,21,25,28]
private noncomputable def box914 : List (Fin 29) := [1,7,9,19,21,23,28]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(58,box13),(232,box906),(29,box907),(145,box11),(87,box908),(58,box909),(29,box910),(116,box12),(29,box911),(29,box912),(29,box913),(29,box914)] [(29,box14)] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box915 : List (Fin 29) := [2,4,6,12,17,21,25]
private noncomputable def pos150 := box915 :: pos148
private noncomputable def neg150 := box915 :: seedNeg
private noncomputable def mask150 : Nat := unionDigits% 29 1 1 seedMask [0,9,12,16,20,21,25] [3,6,8,11,16,19,23] [2,4,6,10,13,22,25] [1,6,9,12,16,19,25] [0,5,6,13,20,23,28] [2,4,7,14,17,21,23] [3,7,10,12,16,17,19] [2,4,6,12,17,21,25]
private theorem cached150 : fullMask 1 box915 ||| mask148 = mask150 := by decide +kernel
private theorem eq150 : fullUnion 1 pos150 = mask150 := (congrArg (fun a => fullMask 1 box915 ||| a) eq148).trans cached150
private noncomputable def box916 : List (Fin 29) := [1,8,11,16,20,22,28]
private noncomputable def box917 : List (Fin 29) := [1,9,11,14,19,23,28]
private noncomputable def box918 : List (Fin 29) := [1,8,10,15,20,23,28]
private noncomputable def box919 : List (Fin 29) := [3,9,11,15,16,23,26]
private noncomputable def box920 : List (Fin 29) := [7,8,11,15,16,20,26]
private noncomputable def box921 : List (Fin 29) := [7,10,14,16,19,20,23]
private noncomputable def box922 : List (Fin 29) := [1,7,13,16,19,22,28]
private noncomputable def box923 : List (Fin 29) := [3,8,13,16,18,20,26]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(290,box915),(58,box13),(145,box11),(29,box916),(87,box917),(58,box918),(29,box919),(58,box920),(29,box921),(29,box922),(29,box923)] [] 203
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box924 : List (Fin 29) := [1,4,6,12,15,19,28]
private noncomputable def pos152 := box924 :: pos150
private noncomputable def neg152 := box924 :: seedNeg
private noncomputable def mask152 := fullMask 1 box924 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box924 ||| a) eq150
private noncomputable def box925 : List (Fin 29) := [2,8,13,16,17,23,26]
private noncomputable def box926 : List (Fin 29) := [2,10,14,16,17,22,26]
private noncomputable def box927 : List (Fin 29) := [5,9,14,16,19,21,23]
private noncomputable def box928 : List (Fin 29) := [2,8,11,17,21,23,25]
private noncomputable def box929 : List (Fin 29) := [3,7,11,16,20,22,25]
private noncomputable def box930 : List (Fin 29) := [3,8,10,14,18,22,26]
private noncomputable def box931 : List (Fin 29) := [7,8,10,14,16,21,26]
private noncomputable def box932 : List (Fin 29) := [2,8,10,14,21,23,26]
private noncomputable def box933 : List (Fin 29) := [2,7,10,17,19,23,26]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(203,box924),(29,box13),(29,box925),(29,box926),(29,box927),(174,box11),(58,box928),(145,box929),(29,box930),(29,box931),(58,box932),(29,box933)] [] 203
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box934 : List (Fin 29) := [1,3,6,14,19,21,26]
private noncomputable def pos154 := box934 :: pos152
private noncomputable def neg154 := box934 :: seedNeg
private noncomputable def mask154 := fullMask 1 box934 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box934 ||| a) eq152
private noncomputable def box935 : List (Fin 29) := [2,8,11,14,16,22,28]
private noncomputable def box936 : List (Fin 29) := [7,11,12,14,16,20,25]
private noncomputable def box937 : List (Fin 29) := [6,8,11,12,20,22,25]
private noncomputable def box938 : List (Fin 29) := [4,8,10,15,17,23,25]
private noncomputable def box939 : List (Fin 29) := [2,9,11,12,17,23,28]
private noncomputable def box940 : List (Fin 29) := [8,10,12,16,17,22,23]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(609,box934),(406,box11),(58,box935),(116,box936),(87,box937),(203,box938),(145,box939),(58,box940)] [] 406
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box941 : List (Fin 29) := [1,2,8,11,19,23,26]
private noncomputable def pos156 := box941 :: pos154
private noncomputable def neg156 := box941 :: seedNeg
private noncomputable def mask156 := fullMask 1 box941 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box941 ||| a) eq154
private noncomputable def box942 : List (Fin 29) := [4,6,10,16,20,22,25]
private noncomputable def box943 : List (Fin 29) := [4,7,10,14,20,22,25]
private noncomputable def box944 : List (Fin 29) := [4,7,9,14,17,20,28]
private noncomputable def box945 : List (Fin 29) := [4,9,13,16,17,20,25]
private noncomputable def box946 : List (Fin 29) := [5,7,12,15,17,21,25]
private noncomputable def box947 : List (Fin 29) := [3,6,12,14,18,21,27]
private noncomputable def box948 : List (Fin 29) := [4,7,12,15,17,22,25]
private noncomputable def box949 : List (Fin 29) := [3,7,10,15,17,20,28]
private noncomputable def box950 : List (Fin 29) := [3,6,14,16,19,22,25]
private noncomputable def box951 : List (Fin 29) := [7,10,14,17,20,21,22]
private noncomputable def box952 : List (Fin 29) := [4,6,9,14,16,22,28]
private noncomputable def box953 : List (Fin 29) := [3,6,12,15,16,21,28]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(29,box13),(203,box941),(29,box942),(29,box943),(29,box944),(174,box11),(29,box945),(29,box946),(29,box947),(58,box948),(29,box949),(29,box950),(29,box951),(29,box952),(87,box953)] [] 203
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box954 : List (Fin 29) := [2,5,7,9,11,17,28]
private noncomputable def pos158 := box954 :: pos156
private noncomputable def neg158 := box954 :: seedNeg
private noncomputable def mask158 := fullMask 1 box954 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box954 ||| a) eq156
private noncomputable def box955 : List (Fin 29) := [5,8,13,15,19,22,23]
private noncomputable def box956 : List (Fin 29) := [4,12,15,16,18,21,23]
private noncomputable def box957 : List (Fin 29) := [3,8,15,17,19,20,25]
private noncomputable def box958 : List (Fin 29) := [1,13,17,18,19,22,26]
private noncomputable def box959 : List (Fin 29) := [6,8,13,17,18,21,23]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(174,box13),(203,box954),(174,box12),(145,box955),(29,box956),(29,box957),(29,box958),(29,box11),(29,box959)] [] 203
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box960 : List (Fin 29) := [5,7,8,11,16,17,21]
private noncomputable def pos160 := box960 :: pos158
private noncomputable def neg160 := box960 :: seedNeg
private noncomputable def mask160 := fullMask 1 box960 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box960 ||| a) eq158
private noncomputable def box961 : List (Fin 29) := [2,6,13,16,18,23,26]
private noncomputable def box962 : List (Fin 29) := [2,6,12,13,18,22,28]
private noncomputable def box963 : List (Fin 29) := [2,6,9,15,19,22,28]
private noncomputable def box964 : List (Fin 29) := [1,7,10,16,19,23,28]
private noncomputable def box965 : List (Fin 29) := [2,3,13,19,22,23,28]
private noncomputable def box966 : List (Fin 29) := [2,4,12,15,19,23,28]
private noncomputable def box967 : List (Fin 29) := [2,3,10,18,20,25,28]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(29,box961),(145,box13),(232,box960),(174,box12),(29,box962),(58,box963),(58,box11),(29,box964),(29,box965),(29,box966),(29,box967)] [] 203
private theorem checked161 : leaf161.checkCount tally 6 376740 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box968 : List (Fin 29) := [0,3,8,15,21,25,26]
private noncomputable def pos162 := box968 :: pos160
private noncomputable def neg162 := box968 :: seedNeg
private noncomputable def mask162 := fullMask 1 box968 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box968 ||| a) eq160
private noncomputable def box969 : List (Fin 29) := [2,4,11,16,19,20,22]
private noncomputable def pos163 := box969 :: pos160
private noncomputable def neg163 := box969 :: neg162
private noncomputable def mask163 := fullMask 1 box969 ||| mask160
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box969 ||| a) eq160
private noncomputable def box970 : List (Fin 29) := [6,8,10,14,17,21,25]
private noncomputable def box971 : List (Fin 29) := [1,6,13,14,17,25,28]
private noncomputable def box972 : List (Fin 29) := [6,7,11,12,17,22,26]
private noncomputable def box973 : List (Fin 29) := [5,7,10,12,17,20,28]
private noncomputable def box974 : List (Fin 29) := [5,7,10,12,14,23,28]
private noncomputable def box975 : List (Fin 29) := [1,9,12,15,17,23,28]
private noncomputable def leaf164 : SignCertificate.Tree 29 := .leaf [(174,box968),(232,box969),(58,box970),(29,box971),(203,box11),(29,box972),(29,box973),(87,box974),(58,box975)] [(58,box14)] 203
private theorem checked164 : leaf164.checkCount tally 6 376740 mask160 pos160 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 28 6 pos160 neg163 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf164 thresholdOK eq160 checked164
private noncomputable def box976 : List (Fin 29) := [2,7,10,12,17,22,23]
private noncomputable def pos165 := box976 :: pos163
private noncomputable def neg165 := box976 :: neg162
private noncomputable def mask165 := fullMask 1 box976 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box976 ||| a) eq163
private noncomputable def box977 : List (Fin 29) := [3,5,16,18,19,20,27]
private noncomputable def box978 : List (Fin 29) := [4,6,11,14,16,20,28]
private noncomputable def box979 : List (Fin 29) := [3,6,14,15,18,19,28]
private noncomputable def box980 : List (Fin 29) := [1,6,16,18,20,21,28]
private noncomputable def box981 : List (Fin 29) := [1,11,14,18,19,20,28]
private noncomputable def box982 : List (Fin 29) := [4,9,13,17,18,19,25]
private noncomputable def box983 : List (Fin 29) := [4,10,11,15,17,19,26]
private noncomputable def box984 : List (Fin 29) := [4,8,14,17,18,20,24]
private noncomputable def box985 : List (Fin 29) := [6,7,11,15,18,19,26]
private noncomputable def leaf166 : SignCertificate.Tree 29 := .leaf [(551,box968),(609,box976),(29,box977),(464,box978),(580,box11),(58,box979),(58,box980),(29,box981),(58,box982),(29,box983),(29,box984),(29,box985)] [] 609
private theorem checked166 : leaf166.checkCount tally 6 376740 mask163 pos163 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 28 6 pos163 neg165 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf166 thresholdOK eq163 checked166
private noncomputable def box986 : List (Fin 29) := [1,2,4,8,19,25,28]
private noncomputable def pos167 := box986 :: pos165
private noncomputable def neg167 := box986 :: neg162
private noncomputable def mask167 : Nat := unionDigits% 29 1 1 mask150 [1,4,6,12,15,19,28] [1,3,6,14,19,21,26] [1,2,8,11,19,23,26] [2,5,7,9,11,17,28] [5,7,8,11,16,17,21] [2,4,11,16,19,20,22] [2,7,10,12,17,22,23] [1,2,4,8,19,25,28]
private theorem cached167 : fullMask 1 box986 ||| mask165 = mask167 := by decide +kernel
private theorem eq167 : fullUnion 1 pos167 = mask167 := (congrArg (fun a => fullMask 1 box986 ||| a) eq165).trans cached167
private noncomputable def box987 : List (Fin 29) := [7,10,11,14,17,20,24]
private noncomputable def box988 : List (Fin 29) := [6,10,13,15,18,20,23]
private noncomputable def box989 : List (Fin 29) := [3,6,12,15,17,22,26]
private noncomputable def box990 : List (Fin 29) := [7,11,13,15,16,22,23]
private noncomputable def box991 : List (Fin 29) := [5,9,11,16,19,22,23]
private noncomputable def box992 : List (Fin 29) := [6,11,12,14,18,21,23]
private noncomputable def box993 : List (Fin 29) := [7,11,12,14,17,22,23]
private noncomputable def box994 : List (Fin 29) := [7,9,12,16,17,21,23]
private noncomputable def box995 : List (Fin 29) := [7,10,12,15,17,21,23]
private noncomputable def box996 : List (Fin 29) := [3,7,11,14,17,20,27]
private noncomputable def box997 : List (Fin 29) := [5,7,10,14,17,20,26]
private noncomputable def box998 : List (Fin 29) := [5,7,11,13,16,21,26]
private noncomputable def box999 : List (Fin 29) := [3,7,10,16,18,21,26]
private noncomputable def box1000 : List (Fin 29) := [6,7,11,14,16,20,26]
private noncomputable def box1001 : List (Fin 29) := [8,10,12,16,17,20,23]
private noncomputable def box1002 : List (Fin 29) := [7,11,14,16,19,20,22]
private noncomputable def box1003 : List (Fin 29) := [8,11,14,16,18,20,22]
private noncomputable def leaf168 : SignCertificate.Tree 29 := .leaf [(29,box968),(58,box12),(1827,box986),(29,box987),(435,box988),(899,box989),(87,box990),(725,box13),(1015,box11),(435,box991),(87,box992),(145,box993),(232,box994),(377,box995),(87,box996),(29,box997),(290,box998),(87,box999),(406,box1000),(29,box1001),(58,box1002),(203,box1003)] [] 1827
private theorem checked168 : leaf168.checkCount tally 6 376740 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 28 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box1004 : List (Fin 29) := [2,11,12,13,16,18,20]
private noncomputable def pos169 := box1004 :: pos167
private noncomputable def neg169 := box1004 :: neg162
private noncomputable def mask169 := fullMask 1 box1004 ||| mask167
private theorem eq169 : fullUnion 1 pos169 = mask169 := congrArg (fun a => fullMask 1 box1004 ||| a) eq167
private noncomputable def box1005 : List (Fin 29) := [1,6,7,17,23,24,28]
private noncomputable def box1006 : List (Fin 29) := [4,6,10,14,20,22,25]
private noncomputable def box1007 : List (Fin 29) := [1,6,9,18,22,23,27]
private noncomputable def box1008 : List (Fin 29) := [1,7,9,17,21,23,27]
private noncomputable def box1009 : List (Fin 29) := [1,6,10,16,21,22,28]
private noncomputable def box1010 : List (Fin 29) := [4,7,9,10,17,23,28]
private noncomputable def box1011 : List (Fin 29) := [4,5,9,16,22,23,25]
private noncomputable def box1012 : List (Fin 29) := [4,5,10,12,17,22,28]
private noncomputable def box1013 : List (Fin 29) := [6,7,10,12,20,22,25]
private noncomputable def box1014 : List (Fin 29) := [4,7,9,17,20,21,25]
private noncomputable def leaf170 : SignCertificate.Tree 29 := .leaf [(58,box1005),(203,box968),(232,box1004),(29,box1006),(145,box11),(29,box1007),(29,box1008),(58,box1009),(58,box1010),(29,box1011),(29,box1012),(29,box1013),(29,box1014)] [(116,box14)] 203
private theorem checked170 : leaf170.checkCount tally 6 376740 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 28 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1015 : List (Fin 29) := [2,4,10,12,14,17,28]
private noncomputable def pos171 := box1015 :: pos169
private noncomputable def neg171 := box1015 :: neg162
private noncomputable def mask171 := fullMask 1 box1015 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box1015 ||| a) eq169
private noncomputable def box1016 : List (Fin 29) := [7,10,11,15,19,20,23]
private noncomputable def box1017 : List (Fin 29) := [6,7,11,17,20,22,23]
private noncomputable def box1018 : List (Fin 29) := [6,11,14,16,19,20,22]
private noncomputable def box1019 : List (Fin 29) := [5,7,13,16,19,22,23]
private noncomputable def leaf172 : SignCertificate.Tree 29 := .leaf [(203,box968),(203,box1015),(203,box11),(29,box1016),(116,box1017),(29,box1018),(58,box1019)] [] 203
private theorem checked172 : leaf172.checkCount tally 6 376740 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 28 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1020 : List (Fin 29) := [2,5,9,13,17,20,25]
private noncomputable def pos173 := box1020 :: pos171
private noncomputable def neg173 := box1020 :: neg162
private noncomputable def mask173 := fullMask 1 box1020 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1020 ||| a) eq171
private noncomputable def box1021 : List (Fin 29) := [6,8,12,14,18,21,23]
private noncomputable def box1022 : List (Fin 29) := [5,7,12,16,19,22,23]
private noncomputable def box1023 : List (Fin 29) := [4,6,10,12,15,23,27]
private noncomputable def box1024 : List (Fin 29) := [4,9,11,16,19,22,23]
private noncomputable def box1025 : List (Fin 29) := [1,7,11,15,18,23,27]
private noncomputable def box1026 : List (Fin 29) := [1,7,11,16,19,21,28]
private noncomputable def box1027 : List (Fin 29) := [1,7,11,14,19,22,28]
private noncomputable def box1028 : List (Fin 29) := [4,6,8,12,18,21,28]
private noncomputable def box1029 : List (Fin 29) := [4,8,14,16,18,21,23]
private noncomputable def box1030 : List (Fin 29) := [4,8,12,17,18,22,23]
private noncomputable def box1031 : List (Fin 29) := [3,6,10,12,16,22,28]
private noncomputable def box1032 : List (Fin 29) := [4,8,10,12,16,22,26]
private noncomputable def box1033 : List (Fin 29) := [1,6,12,15,17,23,28]
private noncomputable def box1034 : List (Fin 29) := [6,8,10,16,19,22,23]
private noncomputable def leaf174 : SignCertificate.Tree 29 := .leaf [(232,box968),(29,box1021),(609,box1020),(58,box1022),(29,box1023),(58,box1024),(203,box1025),(232,box12),(319,box1026),(29,box1027),(174,box11),(203,box13),(29,box1028),(29,box1029),(87,box1030),(174,box1031),(145,box1032),(58,box1033),(58,box1034)] [(232,box14)] 609
private theorem checked174 : leaf174.checkCount tally 6 376740 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 28 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1035 : List (Fin 29) := [4,7,11,14,16,20,22]
private noncomputable def pos175 := box1035 :: pos173
private noncomputable def neg175 := box1035 :: neg162
private noncomputable def mask175 := fullMask 1 box1035 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1035 ||| a) eq173
private noncomputable def box1036 : List (Fin 29) := [2,8,10,12,19,21,28]
private noncomputable def box1037 : List (Fin 29) := [2,5,10,12,19,23,28]
private noncomputable def box1038 : List (Fin 29) := [2,3,12,17,19,23,28]
private noncomputable def box1039 : List (Fin 29) := [2,6,10,13,17,24,27]
private noncomputable def box1040 : List (Fin 29) := [5,6,10,14,17,19,27]
private noncomputable def box1041 : List (Fin 29) := [2,6,10,16,17,25,26]
private noncomputable def box1042 : List (Fin 29) := [1,6,12,15,18,23,27]
private noncomputable def box1043 : List (Fin 29) := [1,6,10,14,18,23,28]
private noncomputable def box1044 : List (Fin 29) := [1,6,11,15,17,23,28]
private noncomputable def box1045 : List (Fin 29) := [1,6,11,17,19,24,26]
private noncomputable def box1046 : List (Fin 29) := [2,6,13,17,19,21,26]
private noncomputable def box1047 : List (Fin 29) := [2,9,12,17,19,23,24]
private noncomputable def box1048 : List (Fin 29) := [5,9,10,16,17,19,25]
private noncomputable def box1049 : List (Fin 29) := [8,9,12,16,17,19,23]
private noncomputable def leaf176 : SignCertificate.Tree 29 := .leaf [(1044,box11),(1044,box968),(1218,box1035),(116,box1036),(638,box1037),(174,box1038),(116,box1039),(29,box1040),(87,box1041),(29,box1042),(145,box1043),(145,box1044),(29,box1045),(58,box1046),(29,box1047),(87,box1048),(58,box1049)] [] 1218
private theorem checked176 : leaf176.checkCount tally 6 376740 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 28 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1050 : List (Fin 29) := [2,7,10,15,19,20,24]
private noncomputable def pos177 := box1050 :: pos175
private noncomputable def neg177 := box1050 :: neg162
private noncomputable def mask177 := fullMask 1 box1050 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1050 ||| a) eq175
private noncomputable def box1051 : List (Fin 29) := [1,6,11,14,17,22,28]
private noncomputable def box1052 : List (Fin 29) := [1,7,12,13,18,21,28]
private noncomputable def box1053 : List (Fin 29) := [1,4,13,17,18,23,27]
private noncomputable def box1054 : List (Fin 29) := [3,5,9,13,17,21,28]
private noncomputable def box1055 : List (Fin 29) := [4,5,9,12,18,23,26]
private noncomputable def box1056 : List (Fin 29) := [5,6,10,12,17,21,26]
private noncomputable def box1057 : List (Fin 29) := [4,6,8,12,16,22,27]
private noncomputable def box1058 : List (Fin 29) := [4,9,11,13,16,21,25]
private noncomputable def box1059 : List (Fin 29) := [4,7,11,12,17,18,28]
private noncomputable def box1060 : List (Fin 29) := [4,8,12,14,18,19,25]
private noncomputable def box1061 : List (Fin 29) := [3,4,12,14,18,23,26]
private noncomputable def box1062 : List (Fin 29) := [2,4,11,13,17,23,28]
private noncomputable def box1063 : List (Fin 29) := [2,4,10,14,18,22,28]
private noncomputable def box1064 : List (Fin 29) := [1,5,11,14,19,23,27]
private noncomputable def box1065 : List (Fin 29) := [4,6,9,12,18,20,27]
private noncomputable def box1066 : List (Fin 29) := [1,6,10,12,18,23,28]
private noncomputable def box1067 : List (Fin 29) := [4,7,9,13,18,22,25]
private noncomputable def box1068 : List (Fin 29) := [3,6,11,14,17,23,25]
private noncomputable def box1069 : List (Fin 29) := [1,7,10,13,18,23,27]
private noncomputable def box1070 : List (Fin 29) := [3,5,11,13,18,22,26]
private noncomputable def box1071 : List (Fin 29) := [2,5,9,12,17,23,28]
private noncomputable def leaf178 : SignCertificate.Tree 29 := .leaf [(76444,box968),(7743,box12),(30711,box11),(85492,box1050),(58870,box1051),(7453,box1052),(2204,box1053),(12383,box1054),(4466,box1055),(3915,box1056),(36743,box1057),(14703,box1058),(406,box1059),(1711,box1060),(13717,box1061),(870,box1062),(1421,box1063),(27695,box1064),(5249,box1065),(16414,box189),(6380,box1066),(3857,box1067),(3741,box1068),(5394,box851),(12296,box1069),(8613,box1070),(27115,box1071)] [] 114898
private theorem checked178 : leaf178.checkCount tally 6 376740 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 28 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1072 : List (Fin 29) := [1,7,10,16,20,23,25]
private noncomputable def pos179 := box1072 :: pos177
private noncomputable def neg179 := box1072 :: neg162
private noncomputable def mask179 := fullMask 1 box1072 ||| mask177
private theorem eq179 : fullUnion 1 pos179 = mask179 := congrArg (fun a => fullMask 1 box1072 ||| a) eq177
private noncomputable def box1073 : List (Fin 29) := [3,7,11,13,19,21,25]
private noncomputable def box1074 : List (Fin 29) := [5,8,12,14,17,19,24]
private noncomputable def box1075 : List (Fin 29) := [1,6,10,13,17,22,28]
private noncomputable def box1076 : List (Fin 29) := [1,6,9,13,18,22,28]
private noncomputable def box1077 : List (Fin 29) := [1,6,9,14,17,22,28]
private noncomputable def box1078 : List (Fin 29) := [2,6,10,16,19,23,25]
private noncomputable def box1079 : List (Fin 29) := [2,5,11,16,19,23,25]
private noncomputable def box1080 : List (Fin 29) := [3,7,9,12,16,22,26]
private noncomputable def box1081 : List (Fin 29) := [3,8,10,12,18,20,26]
private noncomputable def box1082 : List (Fin 29) := [4,7,11,15,18,21,24]
private noncomputable def box1083 : List (Fin 29) := [2,4,10,15,16,22,28]
private noncomputable def box1084 : List (Fin 29) := [2,4,7,13,19,23,28]
private noncomputable def box1085 : List (Fin 29) := [2,5,11,14,19,22,26]
private noncomputable def box1086 : List (Fin 29) := [2,6,11,14,16,21,27]
private noncomputable def box1087 : List (Fin 29) := [1,6,11,16,18,21,27]
private noncomputable def box1088 : List (Fin 29) := [4,8,11,14,16,20,25]
private noncomputable def box1089 : List (Fin 29) := [2,5,8,11,17,23,28]
private noncomputable def box1090 : List (Fin 29) := [4,8,11,15,18,20,24]
private noncomputable def box1091 : List (Fin 29) := [3,6,10,12,17,20,27]
private noncomputable def box1092 : List (Fin 29) := [5,10,12,15,17,19,23]
private noncomputable def box1093 : List (Fin 29) := [2,6,9,12,18,22,27]
private noncomputable def box1094 : List (Fin 29) := [2,4,10,12,19,23,27]
private noncomputable def box1095 : List (Fin 29) := [4,9,12,15,17,21,23]
private noncomputable def box1096 : List (Fin 29) := [3,9,13,15,18,21,23]
private noncomputable def leaf180 : SignCertificate.Tree 29 := .leaf [(1131,box1073),(2175,box1074),(1653,box12),(580,box1075),(1160,box1076),(2523,box1077),(3712,box1072),(29,box1078),(58,box1079),(1334,box1080),(145,box1081),(4466,box968),(3625,box11),(725,box1082),(1595,box1083),(2842,box1084),(2146,box1085),(957,box1086),(1769,box1087),(58,box430),(290,box1088),(1044,box1089),(1566,box1090),(2320,box1091),(696,box1092),(406,box1093),(667,box1094),(348,box1095),(348,box1096)] [] 9744
private theorem checked180 : leaf180.checkCount tally 6 376740 mask177 pos177 neg179 := by decide +kernel
private theorem ok180 : SignCertificate.Excludes 28 6 pos177 neg179 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf180 thresholdOK eq177 checked180
private noncomputable def box1097 : List (Fin 29) := [1,3,6,9,21,23,28]
private noncomputable def box1098 : List (Fin 29) := [6,9,12,13,14,18,19]
private noncomputable def box1099 : List (Fin 29) := [6,10,11,12,13,17,21]
private noncomputable def box1100 : List (Fin 29) := [6,9,11,12,14,16,21]
private noncomputable def box1101 : List (Fin 29) := [0,5,6,11,22,24,26]
private noncomputable def box1102 : List (Fin 29) := [0,5,6,18,21,24,25]
private noncomputable def box1103 : List (Fin 29) := [0,4,13,15,17,20,27]
private noncomputable def box1104 : List (Fin 29) := [0,1,3,14,25,27,28]
private noncomputable def leaf181 : SignCertificate.Tree 29 := .leaf [(1711,box1097),(2059,box1098),(29,box1099),(232,box1100),(3509,box1101),(1247,box1102),(3741,box1103),(87,box1104)] [] 3045
private theorem checked181 : leaf181.checkCount tally 6 376740 mask179 pos179 neg162 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 28 6 pos179 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf181 thresholdOK eq179 checked181
private theorem ok179 : SignCertificate.Excludes 28 6 pos177 neg162 := SignCertificate.splitExcludes box1072 (by decide) ok181 ok180
private theorem ok177 : SignCertificate.Excludes 28 6 pos175 neg162 := SignCertificate.splitExcludes box1050 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 28 6 pos173 neg162 := SignCertificate.splitExcludes box1035 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 28 6 pos171 neg162 := SignCertificate.splitExcludes box1020 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 28 6 pos169 neg162 := SignCertificate.splitExcludes box1015 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 28 6 pos167 neg162 := SignCertificate.splitExcludes box1004 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 28 6 pos165 neg162 := SignCertificate.splitExcludes box986 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 28 6 pos163 neg162 := SignCertificate.splitExcludes box976 (by decide) ok167 ok166
private theorem ok163 : SignCertificate.Excludes 28 6 pos160 neg162 := SignCertificate.splitExcludes box969 (by decide) ok165 ok164
private noncomputable def box1105 : List (Fin 29) := [1,4,8,12,20,22,25]
private noncomputable def pos182 := box1105 :: pos162
private noncomputable def neg182 := box1105 :: seedNeg
private noncomputable def mask182 := fullMask 1 box1105 ||| mask162
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1105 ||| a) eq162
private noncomputable def box1106 : List (Fin 29) := [2,6,10,13,17,23,28]
private noncomputable def box1107 : List (Fin 29) := [3,11,14,15,17,19,26]
private noncomputable def box1108 : List (Fin 29) := [2,7,10,14,18,21,28]
private noncomputable def box1109 : List (Fin 29) := [2,6,10,15,18,21,28]
private noncomputable def box1110 : List (Fin 29) := [3,7,11,15,17,21,26]
private noncomputable def box1111 : List (Fin 29) := [5,6,11,15,16,19,28]
private noncomputable def box1112 : List (Fin 29) := [3,10,14,16,19,22,23]
private noncomputable def box1113 : List (Fin 29) := [3,6,13,15,16,23,26]
private noncomputable def box1114 : List (Fin 29) := [2,7,10,16,19,22,26]
private noncomputable def box1115 : List (Fin 29) := [2,7,11,14,16,22,28]
private noncomputable def leaf183 : SignCertificate.Tree 29 := .leaf [(58,box1106),(203,box1105),(29,box1107),(203,box11),(29,box1108),(58,box1109),(116,box1110),(29,box1111),(29,box1112),(29,box1113),(29,box1114),(29,box1115)] [] 203
private theorem checked183 : leaf183.checkCount tally 6 376740 mask162 pos162 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 28 6 pos162 neg182 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf183 thresholdOK eq162 checked183
private noncomputable def box1116 : List (Fin 29) := [1,3,6,15,19,23,26]
private noncomputable def pos184 := box1116 :: pos182
private noncomputable def neg184 := box1116 :: seedNeg
private noncomputable def mask184 : Nat := unionDigits% 29 1 1 mask150 [1,4,6,12,15,19,28] [1,3,6,14,19,21,26] [1,2,8,11,19,23,26] [2,5,7,9,11,17,28] [5,7,8,11,16,17,21] [0,3,8,15,21,25,26] [1,4,8,12,20,22,25] [1,3,6,15,19,23,26]
private theorem cached184 : fullMask 1 box1116 ||| mask182 = mask184 := by decide +kernel
private theorem eq184 : fullUnion 1 pos184 = mask184 := (congrArg (fun a => fullMask 1 box1116 ||| a) eq182).trans cached184
private noncomputable def box1117 : List (Fin 29) := [2,6,10,12,21,22,28]
private noncomputable def box1118 : List (Fin 29) := [4,10,11,13,17,21,25]
private noncomputable def box1119 : List (Fin 29) := [4,8,11,14,17,21,25]
private noncomputable def box1120 : List (Fin 29) := [2,7,10,14,16,22,28]
private noncomputable def box1121 : List (Fin 29) := [2,8,11,14,16,21,28]
private noncomputable def box1122 : List (Fin 29) := [4,7,10,12,17,20,28]
private noncomputable def box1123 : List (Fin 29) := [7,10,12,16,19,21,22]
private noncomputable def box1124 : List (Fin 29) := [2,8,11,16,20,22,25]
private noncomputable def leaf185 : SignCertificate.Tree 29 := .leaf [(29,box1117),(203,box1116),(203,box11),(29,box1118),(87,box1119),(58,box1120),(29,box1121),(87,box1122),(29,box1123),(87,box1124)] [] 203
private theorem checked185 : leaf185.checkCount tally 6 376740 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 28 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1125 : List (Fin 29) := [1,8,11,16,17,20,22]
private noncomputable def pos186 := box1125 :: pos184
private noncomputable def neg186 := box1125 :: seedNeg
private noncomputable def mask186 := fullMask 1 box1125 ||| mask184
private theorem eq186 : fullUnion 1 pos186 = mask186 := congrArg (fun a => fullMask 1 box1125 ||| a) eq184
private noncomputable def box1126 : List (Fin 29) := [2,6,9,15,20,25,26]
private noncomputable def box1127 : List (Fin 29) := [3,6,7,12,18,25,28]
private noncomputable def box1128 : List (Fin 29) := [6,7,10,13,18,21,25]
private noncomputable def box1129 : List (Fin 29) := [4,6,10,12,16,21,28]
private noncomputable def box1130 : List (Fin 29) := [4,7,10,15,16,21,26]
private noncomputable def box1131 : List (Fin 29) := [5,7,9,12,15,21,28]
private noncomputable def box1132 : List (Fin 29) := [3,6,10,15,20,23,25]
private noncomputable def box1133 : List (Fin 29) := [3,7,9,15,20,23,25]
private noncomputable def box1134 : List (Fin 29) := [2,6,7,14,19,25,28]
private noncomputable def leaf187 : SignCertificate.Tree 29 := .leaf [(29,box1126),(87,box13),(348,box1125),(145,box12),(174,box11),(58,box1127),(29,box1128),(29,box1129),(29,box1130),(29,box1131),(29,box1132),(29,box1133),(29,box1134)] [(203,box14)] 203
private theorem checked187 : leaf187.checkCount tally 6 376740 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 28 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1135 : List (Fin 29) := [4,7,8,12,15,19,23]
private noncomputable def pos188 := box1135 :: pos186
private noncomputable def neg188 := box1135 :: seedNeg
private noncomputable def mask188 := fullMask 1 box1135 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1135 ||| a) eq186
private noncomputable def box1136 : List (Fin 29) := [2,9,13,16,18,20,26]
private noncomputable def box1137 : List (Fin 29) := [1,6,11,15,20,22,28]
private noncomputable def box1138 : List (Fin 29) := [2,6,11,16,19,22,26]
private noncomputable def box1139 : List (Fin 29) := [2,10,14,16,17,22,25]
private noncomputable def box1140 : List (Fin 29) := [3,6,10,15,17,22,26]
private noncomputable def box1141 : List (Fin 29) := [2,6,11,14,17,21,28]
private noncomputable def leaf189 : SignCertificate.Tree 29 := .leaf [(174,box13),(203,box1135),(29,box1136),(174,box11),(29,box1137),(116,box1138),(29,box1139),(29,box1140),(29,box1141),(29,box12)] [] 203
private theorem checked189 : leaf189.checkCount tally 6 376740 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 28 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1142 : List (Fin 29) := [2,6,11,15,16,20,23]
private noncomputable def pos190 := box1142 :: pos188
private noncomputable def neg190 := box1142 :: seedNeg
private noncomputable def mask190 := fullMask 1 box1142 ||| mask188
private theorem eq190 : fullUnion 1 pos190 = mask190 := congrArg (fun a => fullMask 1 box1142 ||| a) eq188
private noncomputable def box1143 : List (Fin 29) := [4,6,8,12,17,22,28]
private noncomputable def box1144 : List (Fin 29) := [4,7,8,12,17,21,28]
private noncomputable def box1145 : List (Fin 29) := [1,6,10,18,19,22,28]
private noncomputable def box1146 : List (Fin 29) := [1,8,16,17,19,22,26]
private noncomputable def box1147 : List (Fin 29) := [3,7,9,14,18,22,26]
private noncomputable def box1148 : List (Fin 29) := [4,7,10,12,17,22,26]
private noncomputable def box1149 : List (Fin 29) := [3,8,10,12,18,22,26]
private noncomputable def box1150 : List (Fin 29) := [4,8,10,12,19,22,25]
private noncomputable def box1151 : List (Fin 29) := [3,7,8,17,19,22,26]
private noncomputable def leaf191 : SignCertificate.Tree 29 := .leaf [(406,box13),(841,box1142),(29,box1143),(290,box1144),(841,box11),(87,box1145),(116,box1146),(58,box1147),(87,box1148),(290,box12),(58,box1149),(116,box1150),(58,box413),(203,box1151)] [(29,box666),(87,box14)] 812
private theorem checked191 : leaf191.checkCount tally 6 376740 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 28 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf191 thresholdOK eq188 checked191
private noncomputable def box1152 : List (Fin 29) := [3,5,9,12,15,18,25]
private noncomputable def pos192 := box1152 :: pos190
private noncomputable def neg192 := box1152 :: seedNeg
private noncomputable def mask192 := fullMask 1 box1152 ||| mask190
private theorem eq192 : fullUnion 1 pos192 = mask192 := congrArg (fun a => fullMask 1 box1152 ||| a) eq190
private noncomputable def box1153 : List (Fin 29) := [1,7,11,16,21,23,26]
private noncomputable def box1154 : List (Fin 29) := [2,7,8,16,19,22,27]
private noncomputable def box1155 : List (Fin 29) := [2,6,7,16,18,23,28]
private noncomputable def box1156 : List (Fin 29) := [2,7,8,13,17,23,28]
private noncomputable def box1157 : List (Fin 29) := [1,6,11,17,20,22,27]
private noncomputable def box1158 : List (Fin 29) := [1,6,10,16,19,22,28]
private noncomputable def box1159 : List (Fin 29) := [4,8,11,16,20,22,23]
private noncomputable def box1160 : List (Fin 29) := [2,6,11,14,20,22,26]
private noncomputable def box1161 : List (Fin 29) := [2,6,11,15,19,22,26]
private noncomputable def box1162 : List (Fin 29) := [1,8,10,16,19,21,28]
private noncomputable def leaf193 : SignCertificate.Tree 29 := .leaf [(87,box13),(203,box1152),(58,box1153),(29,box1154),(29,box1155),(87,box1156),(58,box1157),(29,box11),(29,box1158),(29,box1159),(87,box12),(29,box1160),(29,box1161),(58,box1162)] [] 203
private theorem checked193 : leaf193.checkCount tally 6 376740 mask190 pos190 neg192 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 28 6 pos190 neg192 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf193 thresholdOK eq190 checked193
private noncomputable def box1163 : List (Fin 29) := [1,4,11,14,16,22,26]
private noncomputable def pos194 := box1163 :: pos192
private noncomputable def neg194 := box1163 :: seedNeg
private noncomputable def mask194 := fullMask 1 box1163 ||| mask192
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1163 ||| a) eq192
private noncomputable def box1164 : List (Fin 29) := [3,7,8,17,20,23,25]
private noncomputable def box1165 : List (Fin 29) := [2,6,8,15,19,21,28]
private noncomputable def box1166 : List (Fin 29) := [2,7,10,13,16,21,28]
private noncomputable def box1167 : List (Fin 29) := [3,7,10,11,18,20,28]
private noncomputable def box1168 : List (Fin 29) := [3,6,10,15,17,19,28]
private noncomputable def box1169 : List (Fin 29) := [2,9,12,16,19,21,25]
private noncomputable def box1170 : List (Fin 29) := [2,6,12,17,20,22,25]
private noncomputable def box1171 : List (Fin 29) := [6,8,12,15,17,21,23]
private noncomputable def box1172 : List (Fin 29) := [3,7,10,15,20,21,25]
private noncomputable def box1173 : List (Fin 29) := [2,6,8,12,18,23,28]
private noncomputable def leaf195 : SignCertificate.Tree 29 := .leaf [(58,box1164),(203,box11),(29,box1165),(29,box1166),(203,box1163),(29,box1167),(29,box1168),(29,box1169),(29,box1170),(29,box1171),(87,box1172),(87,box1173)] [] 203
private theorem checked195 : leaf195.checkCount tally 6 376740 mask192 pos192 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 28 6 pos192 neg194 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf195 thresholdOK eq192 checked195
private noncomputable def box1174 : List (Fin 29) := [1,6,10,16,20,22,23]
private noncomputable def pos196 := box1174 :: pos194
private noncomputable def neg196 := box1174 :: seedNeg
private noncomputable def mask196 := fullMask 1 box1174 ||| mask194
private theorem eq196 : fullUnion 1 pos196 = mask196 := congrArg (fun a => fullMask 1 box1174 ||| a) eq194
private noncomputable def box1175 : List (Fin 29) := [2,4,9,11,18,25,28]
private noncomputable def box1176 : List (Fin 29) := [3,5,8,14,17,21,28]
private noncomputable def box1177 : List (Fin 29) := [3,7,11,14,15,19,28]
private noncomputable def box1178 : List (Fin 29) := [2,9,12,15,19,21,25]
private noncomputable def box1179 : List (Fin 29) := [3,6,8,12,17,21,28]
private noncomputable def box1180 : List (Fin 29) := [3,7,11,12,17,19,28]
private noncomputable def box1181 : List (Fin 29) := [2,7,10,16,19,21,26]
private noncomputable def box1182 : List (Fin 29) := [3,7,8,11,19,25,26]
private noncomputable def box1183 : List (Fin 29) := [3,7,12,14,16,21,26]
private noncomputable def box1184 : List (Fin 29) := [2,6,8,11,16,25,28]
private noncomputable def box1185 : List (Fin 29) := [4,7,11,14,17,19,26]
private noncomputable def box1186 : List (Fin 29) := [2,8,11,15,16,23,26]
private noncomputable def box1187 : List (Fin 29) := [4,8,11,15,18,19,25]
private noncomputable def box1188 : List (Fin 29) := [3,8,10,13,17,21,26]
private noncomputable def box1189 : List (Fin 29) := [2,4,8,13,17,25,28]
private noncomputable def leaf197 : SignCertificate.Tree 29 := .leaf [(290,box1175),(551,box13),(3103,box11),(1624,box12),(3654,box1174),(696,box1176),(377,box1177),(1740,box1178),(1102,box1179),(145,box1180),(290,box1181),(29,box1182),(522,box1183),(522,box1184),(812,box1185),(145,box1186),(261,box1187),(232,box1188),(667,box1189)] [(1479,box14),(145,box666)] 3654
private theorem checked197 : leaf197.checkCount tally 6 376740 mask194 pos194 neg196 := by decide +kernel
private theorem ok197 : SignCertificate.Excludes 28 6 pos194 neg196 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf197 thresholdOK eq194 checked197
private noncomputable def box1190 : List (Fin 29) := [2,3,7,10,19,22,28]
private noncomputable def pos198 := box1190 :: pos196
private noncomputable def neg198 := box1190 :: seedNeg
private noncomputable def mask198 := fullMask 1 box1190 ||| mask196
private theorem eq198 : fullUnion 1 pos198 = mask198 := congrArg (fun a => fullMask 1 box1190 ||| a) eq196
private noncomputable def box1191 : List (Fin 29) := [1,6,11,15,17,24,27]
private noncomputable def box1192 : List (Fin 29) := [1,6,12,14,18,23,27]
private noncomputable def box1193 : List (Fin 29) := [1,6,11,14,19,23,27]
private noncomputable def box1194 : List (Fin 29) := [5,8,12,15,17,20,23]
private noncomputable def box1195 : List (Fin 29) := [5,9,12,14,16,21,23]
private noncomputable def box1196 : List (Fin 29) := [1,8,13,15,18,23,26]
private noncomputable def box1197 : List (Fin 29) := [1,8,12,16,18,23,26]
private noncomputable def box1198 : List (Fin 29) := [4,6,10,16,17,21,25]
private noncomputable def box1199 : List (Fin 29) := [1,8,14,16,20,23,25]
private noncomputable def box1200 : List (Fin 29) := [6,8,9,11,16,21,26]
private noncomputable def box1201 : List (Fin 29) := [6,8,11,13,15,20,25]
private noncomputable def box1202 : List (Fin 29) := [5,7,11,14,15,21,25]
private noncomputable def box1203 : List (Fin 29) := [1,9,13,15,17,21,27]
private noncomputable def leaf199 : SignCertificate.Tree 29 := .leaf [(203,box12),(406,box1190),(58,box1191),(232,box11),(29,box1192),(29,box1193),(87,box1194),(58,box1195),(116,box1196),(29,box1197),(203,box1198),(58,box1199),(58,box1200),(29,box1201),(29,box1202),(58,box1203)] [] 406
private theorem checked199 : leaf199.checkCount tally 6 376740 mask196 pos196 neg198 := by decide +kernel
private theorem ok199 : SignCertificate.Excludes 28 6 pos196 neg198 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf199 thresholdOK eq196 checked199
private noncomputable def box1204 : List (Fin 29) := [2,6,8,9,19,23,27]
private noncomputable def pos200 := box1204 :: pos198
private noncomputable def neg200 := box1204 :: seedNeg
private noncomputable def mask200 : Nat := unionDigits% 29 1 1 mask184 [1,8,11,16,17,20,22] [4,7,8,12,15,19,23] [2,6,11,15,16,20,23] [3,5,9,12,15,18,25] [1,4,11,14,16,22,26] [1,6,10,16,20,22,23] [2,3,7,10,19,22,28] [2,6,8,9,19,23,27]
private theorem cached200 : fullMask 1 box1204 ||| mask198 = mask200 := by decide +kernel
private theorem eq200 : fullUnion 1 pos200 = mask200 := (congrArg (fun a => fullMask 1 box1204 ||| a) eq198).trans cached200
private noncomputable def box1205 : List (Fin 29) := [2,5,11,15,17,23,26]
private noncomputable def box1206 : List (Fin 29) := [2,7,11,15,18,22,25]
private noncomputable def box1207 : List (Fin 29) := [2,7,10,15,19,22,25]
private noncomputable def box1208 : List (Fin 29) := [1,8,12,13,16,21,28]
private noncomputable def box1209 : List (Fin 29) := [1,7,11,13,17,21,28]
private noncomputable def box1210 : List (Fin 29) := [3,7,9,12,17,21,26]
private noncomputable def box1211 : List (Fin 29) := [1,9,11,13,16,21,28]
private noncomputable def box1212 : List (Fin 29) := [2,5,10,14,18,23,26]
private noncomputable def box1213 : List (Fin 29) := [2,5,10,14,16,21,28]
private noncomputable def box1214 : List (Fin 29) := [3,5,12,15,18,21,25]
private noncomputable def box1215 : List (Fin 29) := [1,7,10,15,18,20,28]
private noncomputable def box1216 : List (Fin 29) := [1,6,10,15,18,21,28]
private noncomputable def box1217 : List (Fin 29) := [2,5,11,16,18,22,26]
private noncomputable def box1218 : List (Fin 29) := [2,4,13,16,19,22,26]
private noncomputable def box1219 : List (Fin 29) := [4,9,13,15,18,19,22]
private noncomputable def box1220 : List (Fin 29) := [4,9,12,16,17,20,22]
private noncomputable def box1221 : List (Fin 29) := [4,8,13,16,17,20,22]
private noncomputable def box1222 : List (Fin 29) := [1,8,10,13,16,22,28]
private noncomputable def box1223 : List (Fin 29) := [4,7,10,15,17,19,25]
private noncomputable def box1224 : List (Fin 29) := [3,6,11,13,17,22,25]
private noncomputable def box1225 : List (Fin 29) := [1,6,11,15,18,22,27]
private noncomputable def box1226 : List (Fin 29) := [1,5,8,16,19,23,28]
private noncomputable def box1227 : List (Fin 29) := [4,7,10,14,16,20,25]
private noncomputable def leaf201 : SignCertificate.Tree 29 := .leaf [(3045,box1204),(1160,box11),(1711,box13),(3422,box12),(667,box1205),(1189,box1206),(29,box1207),(116,box1208),(1247,box1209),(1218,box1210),(29,box1211),(261,box1212),(377,box1213),(1044,box1214),(899,box1215),(551,box1216),(464,box1217),(261,box1218),(348,box1219),(493,box1220),(58,box1221),(754,box1222),(290,box1223),(2320,box1224),(377,box1225),(2320,box1226),(1421,box1227)] [] 6293
private theorem checked201 : leaf201.checkCount tally 6 376740 mask198 pos198 neg200 := by decide +kernel
private theorem ok201 : SignCertificate.Excludes 28 6 pos198 neg200 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf201 thresholdOK eq198 checked201
private noncomputable def box1228 : List (Fin 29) := [1,6,13,15,17,18,28]
private noncomputable def box1229 : List (Fin 29) := [1,6,12,16,19,21,26]
private noncomputable def box1230 : List (Fin 29) := [1,6,12,14,19,24,25]
private noncomputable def box1231 : List (Fin 29) := [1,3,12,16,17,24,27]
private noncomputable def box1232 : List (Fin 29) := [2,6,11,14,15,20,27]
private noncomputable def box1233 : List (Fin 29) := [4,8,9,10,15,21,26]
private noncomputable def box1234 : List (Fin 29) := [4,5,7,10,18,21,28]
private noncomputable def box1235 : List (Fin 29) := [4,5,8,10,16,25,26]
private noncomputable def box1236 : List (Fin 29) := [0,6,7,15,19,25,28]
private noncomputable def box1237 : List (Fin 29) := [0,5,14,16,19,25,26]
private noncomputable def box1238 : List (Fin 29) := [3,5,13,14,20,21,23]
private noncomputable def box1239 : List (Fin 29) := [3,8,11,13,18,20,23]
private noncomputable def box1240 : List (Fin 29) := [3,7,11,13,17,22,23]
private noncomputable def box1241 : List (Fin 29) := [0,2,9,18,22,25,28]
private noncomputable def box1242 : List (Fin 29) := [1,2,7,16,23,24,28]
private noncomputable def box1243 : List (Fin 29) := [1,2,10,16,19,24,28]
private noncomputable def box1244 : List (Fin 29) := [4,5,8,12,17,20,27]
private noncomputable def leaf202 : SignCertificate.Tree 29 := .leaf [(87,box1228),(1073,box1229),(928,box1230),(464,box1231),(1073,box1232),(2175,box1233),(377,box1234),(58,box1235),(609,box1236),(957,box1237),(638,box1238),(522,box1239),(2784,box1240),(1479,box1241),(493,box1242),(1218,box1243),(1508,box1244),(1218,box11)] [] 4263
private theorem checked202 : leaf202.checkCount tally 6 376740 mask200 pos200 seedNeg := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 28 6 pos200 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf202 thresholdOK eq200 checked202
private theorem ok200 : SignCertificate.Excludes 28 6 pos198 seedNeg := SignCertificate.splitExcludes box1204 (by decide) ok202 ok201
private theorem ok198 : SignCertificate.Excludes 28 6 pos196 seedNeg := SignCertificate.splitExcludes box1190 (by decide) ok200 ok199
private theorem ok196 : SignCertificate.Excludes 28 6 pos194 seedNeg := SignCertificate.splitExcludes box1174 (by decide) ok198 ok197
private theorem ok194 : SignCertificate.Excludes 28 6 pos192 seedNeg := SignCertificate.splitExcludes box1163 (by decide) ok196 ok195
private theorem ok192 : SignCertificate.Excludes 28 6 pos190 seedNeg := SignCertificate.splitExcludes box1152 (by decide) ok194 ok193
private theorem ok190 : SignCertificate.Excludes 28 6 pos188 seedNeg := SignCertificate.splitExcludes box1142 (by decide) ok192 ok191
private theorem ok188 : SignCertificate.Excludes 28 6 pos186 seedNeg := SignCertificate.splitExcludes box1135 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 28 6 pos184 seedNeg := SignCertificate.splitExcludes box1125 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 28 6 pos182 seedNeg := SignCertificate.splitExcludes box1116 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 28 6 pos162 seedNeg := SignCertificate.splitExcludes box1105 (by decide) ok184 ok183
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 seedNeg := SignCertificate.splitExcludes box968 (by decide) ok182 ok163
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 seedNeg := SignCertificate.splitExcludes box960 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 seedNeg := SignCertificate.splitExcludes box954 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 seedNeg := SignCertificate.splitExcludes box941 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 seedNeg := SignCertificate.splitExcludes box934 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box924 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box915 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.splitExcludes box906 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box898 (by decide) ok148 ok147
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box666 (by decide) ok146 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box657 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box649 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box643 (by decide) ok102 ok101
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box14 (by decide) ok100 ok1

theorem region19 : SignCertificate.Excludes 28 6 [[5,6,8,9,13,17,22],[1,5,8,10,15,18,27],[1,5,11,13,16,18,22],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,9,13,18,24,27],[0,4,12,14,20,24,26],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
