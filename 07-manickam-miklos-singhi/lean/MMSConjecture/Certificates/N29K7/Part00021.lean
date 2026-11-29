import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,4,7,13,21,25,27]
private noncomputable def box1 : List (Fin 29) := [1,6,8,11,15,21,25]
private noncomputable def box2 : List (Fin 29) := [2,5,8,9,13,18,26]
private noncomputable def box3 : List (Fin 29) := [1,3,8,13,18,21,23]
private noncomputable def box4 : List (Fin 29) := [0,5,9,13,18,24,27]
private noncomputable def box5 : List (Fin 29) := [5,6,8,9,13,17,22]
private noncomputable def box6 : List (Fin 29) := [1,5,8,10,15,18,27]
private noncomputable def box7 : List (Fin 29) := [1,5,11,13,16,18,22]
private noncomputable def box8 : List (Fin 29) := [1,4,7,9,15,20,26]
private noncomputable def box9 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box10 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box11 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box12 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box13 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box14 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box15 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15]
private noncomputable def box16 : List (Fin 29) := [0,8,12,16,20,21,25]
private noncomputable def box17 : List (Fin 29) := [0,4,12,14,20,24,26]
private noncomputable def box18 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box16,box17,box18]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [1,5,11,13,16,18,22] [1,5,8,10,15,18,27] [5,6,8,9,13,17,22] [0,5,9,13,18,24,27] [1,3,8,13,18,21,23] [2,5,8,9,13,18,26] [1,6,8,11,15,21,25] [0,4,7,13,21,25,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box19 : List (Fin 29) := [0,4,13,15,19,23,26]
private noncomputable def pos0 := box19 :: seedPos
private noncomputable def neg0 := box19 :: seedNeg
private noncomputable def mask0 := fullMask 1 box19 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [2,5,6,10,11,20,28]
private noncomputable def pos1 := box20 :: seedPos
private noncomputable def neg1 := box20 :: neg0
private noncomputable def mask1 := fullMask 1 box20 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box20 ||| a) seedEq
private noncomputable def box21 : List (Fin 29) := [7,8,14,16,18,19,25]
private noncomputable def box22 : List (Fin 29) := [5,7,9,16,18,24,25]
private noncomputable def box23 : List (Fin 29) := [3,8,14,17,18,23,24]
private noncomputable def box24 : List (Fin 29) := [3,7,9,14,17,24,27]
private noncomputable def box25 : List (Fin 29) := [3,7,9,15,18,22,27]
private noncomputable def box26 : List (Fin 29) := [1,8,13,17,18,25,27]
private noncomputable def box27 : List (Fin 29) := [3,8,12,14,18,23,25]
private noncomputable def box28 : List (Fin 29) := [3,9,13,17,18,22,24]
private noncomputable def box29 : List (Fin 29) := [1,9,13,17,18,24,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(29,box18),(406,box19),(435,box20),(29,box21),(29,box22),(290,box16),(29,box23),(145,box24),(116,box25),(29,box26),(29,box27),(58,box28),(87,box29)] [(29,box9)] 406
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box30 : List (Fin 29) := [1,4,7,11,14,23,27]
private noncomputable def pos3 := box30 :: pos1
private noncomputable def neg3 := box30 :: neg0
private noncomputable def mask3 := fullMask 1 box30 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box30 ||| a) eq1
private noncomputable def box31 : List (Fin 29) := [3,7,9,17,19,22,26]
private noncomputable def box32 : List (Fin 29) := [3,5,9,18,20,25,26]
private noncomputable def box33 : List (Fin 29) := [3,6,13,17,18,21,26]
private noncomputable def box34 : List (Fin 29) := [3,6,9,13,19,22,28]
private noncomputable def box35 : List (Fin 29) := [3,9,10,16,18,21,26]
private noncomputable def box36 : List (Fin 29) := [2,6,10,16,18,22,28]
private noncomputable def box37 : List (Fin 29) := [5,6,10,17,19,22,25]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(58,box18),(1015,box30),(551,box16),(29,box31),(58,box32),(87,box33),(174,box34),(232,box19),(203,box35),(203,box36),(145,box37)] [(232,box0)] 609
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box38 : List (Fin 29) := [2,5,7,11,16,18,28]
private noncomputable def pos5 := box38 :: pos3
private noncomputable def neg5 := box38 :: neg0
private noncomputable def mask5 := fullMask 1 box38 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box38 ||| a) eq3
private noncomputable def box39 : List (Fin 29) := [6,9,10,12,20,22,25]
private noncomputable def box40 : List (Fin 29) := [3,8,9,13,19,22,27]
private noncomputable def box41 : List (Fin 29) := [5,6,9,13,19,22,27]
private noncomputable def box42 : List (Fin 29) := [4,6,9,13,22,23,26]
private noncomputable def box43 : List (Fin 29) := [6,8,9,15,17,23,25]
private noncomputable def box44 : List (Fin 29) := [4,8,9,15,20,22,25]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(174,box18),(145,box19),(232,box38),(29,box39),(29,box40),(116,box16),(29,box41),(29,box42),(58,box43),(29,box44),(29,box17)] [(29,box9),(29,box0)] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box45 : List (Fin 29) := [0,9,13,15,18,19,23]
private noncomputable def pos7 := box45 :: pos5
private noncomputable def neg7 := box45 :: neg0
private noncomputable def mask7 := fullMask 1 box45 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box45 ||| a) eq5
private noncomputable def box46 : List (Fin 29) := [3,4,6,9,17,22,26]
private noncomputable def pos8 := box46 :: pos5
private noncomputable def neg8 := box46 :: neg7
private noncomputable def mask8 := fullMask 1 box46 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box46 ||| a) eq5
private noncomputable def box47 : List (Fin 29) := [2,6,8,15,19,25,28]
private noncomputable def box48 : List (Fin 29) := [2,7,11,14,16,24,28]
private noncomputable def box49 : List (Fin 29) := [2,7,10,13,18,23,28]
private noncomputable def box50 : List (Fin 29) := [2,8,11,12,16,27,28]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(87,box18),(232,box46),(145,box45),(58,box47),(116,box16),(58,box17),(58,box48),(58,box49),(29,box50)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box51 : List (Fin 29) := [2,7,9,11,17,20,22]
private noncomputable def pos10 := box51 :: pos8
private noncomputable def neg10 := box51 :: neg7
private noncomputable def mask10 := fullMask 1 box51 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box51 ||| a) eq8
private noncomputable def box52 : List (Fin 29) := [4,6,8,14,16,25,28]
private noncomputable def box53 : List (Fin 29) := [5,6,10,12,15,24,28]
private noncomputable def box54 : List (Fin 29) := [1,6,11,16,18,25,28]
private noncomputable def box55 : List (Fin 29) := [5,6,8,14,19,25,26]
private noncomputable def box56 : List (Fin 29) := [4,5,8,16,18,26,27]
private noncomputable def box57 : List (Fin 29) := [4,5,8,13,18,25,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(145,box18),(261,box51),(58,box52),(29,box53),(87,box54),(29,box55),(174,box19),(29,box56),(29,box57)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box58 : List (Fin 29) := [2,4,6,8,16,25,28]
private noncomputable def pos12 := box58 :: pos10
private noncomputable def neg12 := box58 :: neg7
private noncomputable def mask12 := fullMask 1 box58 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box58 ||| a) eq10
private noncomputable def box59 : List (Fin 29) := [7,9,11,12,17,20,26]
private noncomputable def box60 : List (Fin 29) := [5,7,12,16,19,22,23]
private noncomputable def box61 : List (Fin 29) := [3,5,10,17,21,22,26]
private noncomputable def box62 : List (Fin 29) := [3,7,12,15,20,22,24]
private noncomputable def box63 : List (Fin 29) := [5,7,10,11,20,22,27]
private noncomputable def box64 : List (Fin 29) := [5,7,12,14,15,22,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(232,box58),(145,box18),(203,box45),(29,box59),(29,box60),(58,box16),(29,box61),(29,box62),(58,box63),(29,box64),(29,box17)] [(29,box9)] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box65 : List (Fin 29) := [4,6,7,11,12,22,26]
private noncomputable def pos14 := box65 :: pos12
private noncomputable def neg14 := box65 :: neg7
private noncomputable def mask14 := fullMask 1 box65 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box65 ||| a) eq12
private noncomputable def box66 : List (Fin 29) := [3,8,13,14,17,21,25]
private noncomputable def box67 : List (Fin 29) := [4,5,8,15,17,24,28]
private noncomputable def box68 : List (Fin 29) := [2,5,12,16,17,25,27]
private noncomputable def box69 : List (Fin 29) := [2,8,14,16,17,20,27]
private noncomputable def box70 : List (Fin 29) := [2,5,8,16,20,24,28]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(406,box65),(377,box18),(435,box45),(29,box66),(29,box67),(58,box68),(58,box69),(290,box70)] [] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box71 : List (Fin 29) := [4,7,9,12,16,18,20]
private noncomputable def pos16 := box71 :: pos14
private noncomputable def neg16 := box71 :: neg7
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,5,6,10,11,20,28] [1,4,7,11,14,23,27] [2,5,7,11,16,18,28] [3,4,6,9,17,22,26] [2,7,9,11,17,20,22] [2,4,6,8,16,25,28] [4,6,7,11,12,22,26] [4,7,9,12,16,18,20]
private theorem cached16 : fullMask 1 box71 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box71 ||| a) eq14).trans cached16
private noncomputable def box72 : List (Fin 29) := [2,6,8,17,22,25,26]
private noncomputable def box73 : List (Fin 29) := [1,6,11,13,19,25,28]
private noncomputable def box74 : List (Fin 29) := [1,6,11,16,18,23,28]
private noncomputable def box75 : List (Fin 29) := [2,5,8,15,22,23,28]
private noncomputable def box76 : List (Fin 29) := [2,5,11,14,17,24,28]
private noncomputable def box77 : List (Fin 29) := [2,8,11,14,17,23,26]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(87,box72),(87,box73),(29,box74),(203,box18),(232,box71),(87,box19),(58,box75),(29,box76),(29,box77)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box78 : List (Fin 29) := [2,4,9,12,16,21,25]
private noncomputable def pos18 := box78 :: pos16
private noncomputable def neg18 := box78 :: neg7
private noncomputable def mask18 := fullMask 1 box78 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box78 ||| a) eq16
private noncomputable def box79 : List (Fin 29) := [6,7,10,11,17,21,28]
private noncomputable def box80 : List (Fin 29) := [5,7,8,11,18,23,28]
private noncomputable def box81 : List (Fin 29) := [1,7,8,16,20,24,28]
private noncomputable def box82 : List (Fin 29) := [5,6,8,15,19,20,28]
private noncomputable def box83 : List (Fin 29) := [4,7,8,14,20,22,26]
private noncomputable def box84 : List (Fin 29) := [5,6,8,14,18,22,27]
private noncomputable def box85 : List (Fin 29) := [1,6,11,15,20,23,27]
private noncomputable def box86 : List (Fin 29) := [1,6,11,14,19,23,28]
private noncomputable def box87 : List (Fin 29) := [3,6,11,14,18,20,27]
private noncomputable def box88 : List (Fin 29) := [1,6,8,16,19,26,28]
private noncomputable def box89 : List (Fin 29) := [1,7,11,15,18,24,27]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(145,box18),(29,box79),(551,box78),(145,box19),(116,box45),(58,box80),(174,box81),(29,box82),(58,box83),(29,box84),(29,box85),(58,box86),(116,box87),(58,box88),(87,box89)] [] 406
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box90 : List (Fin 29) := [4,5,8,11,17,20,25]
private noncomputable def pos20 := box90 :: pos18
private noncomputable def neg20 := box90 :: neg7
private noncomputable def mask20 := fullMask 1 box90 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box90 ||| a) eq18
private noncomputable def box91 : List (Fin 29) := [2,5,11,16,19,23,26]
private noncomputable def box92 : List (Fin 29) := [2,7,9,13,16,26,28]
private noncomputable def box93 : List (Fin 29) := [2,7,10,12,16,26,28]
private noncomputable def box94 : List (Fin 29) := [1,6,7,15,22,26,28]
private noncomputable def box95 : List (Fin 29) := [2,7,12,14,16,23,27]
private noncomputable def box96 : List (Fin 29) := [2,6,11,16,18,22,26]
private noncomputable def box97 : List (Fin 29) := [2,7,9,16,21,22,26]
private noncomputable def box98 : List (Fin 29) := [3,6,9,12,19,22,28]
private noncomputable def box99 : List (Fin 29) := [2,7,10,13,17,22,28]
private noncomputable def box100 : List (Fin 29) := [2,7,12,13,15,24,28]
private noncomputable def box101 : List (Fin 29) := [2,6,11,12,20,22,28]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(58,box91),(348,box18),(406,box90),(290,box45),(29,box92),(29,box93),(174,box94),(58,box95),(87,box96),(29,box97),(58,box98),(29,box99),(58,box100),(29,box101)] [] 406
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box102 : List (Fin 29) := [2,4,7,8,21,25,26]
private noncomputable def pos22 := box102 :: pos20
private noncomputable def neg22 := box102 :: neg7
private noncomputable def mask22 := fullMask 1 box102 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box102 ||| a) eq20
private noncomputable def box103 : List (Fin 29) := [5,6,10,12,17,22,27]
private noncomputable def box104 : List (Fin 29) := [2,6,10,12,20,22,28]
private noncomputable def box105 : List (Fin 29) := [1,6,12,16,17,22,28]
private noncomputable def box106 : List (Fin 29) := [3,5,10,12,17,24,28]
private noncomputable def box107 : List (Fin 29) := [5,7,10,12,16,20,28]
private noncomputable def box108 : List (Fin 29) := [4,5,11,14,17,20,28]
private noncomputable def box109 : List (Fin 29) := [3,6,11,13,17,20,28]
private noncomputable def box110 : List (Fin 29) := [1,5,11,16,19,24,27]
private noncomputable def box111 : List (Fin 29) := [1,6,11,12,19,25,28]
private noncomputable def box112 : List (Fin 29) := [3,6,11,14,16,22,27]
private noncomputable def box113 : List (Fin 29) := [5,9,12,14,16,20,24]
private noncomputable def box114 : List (Fin 29) := [4,9,11,14,16,20,25]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(522,box18),(1218,box45),(1189,box102),(261,box103),(29,box104),(348,box105),(203,box106),(145,box107),(87,box108),(319,box109),(348,box110),(87,box111),(174,box112),(145,box113),(58,box114)] [(87,box0)] 1218
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box115 : List (Fin 29) := [2,4,7,16,18,20,25]
private noncomputable def pos24 := box115 :: pos22
private noncomputable def neg24 := box115 :: neg7
private noncomputable def mask24 := fullMask 1 box115 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box115 ||| a) eq22
private noncomputable def box116 : List (Fin 29) := [3,6,11,14,16,23,26]
private noncomputable def box117 : List (Fin 29) := [5,8,11,12,15,22,26]
private noncomputable def box118 : List (Fin 29) := [1,6,10,12,21,24,28]
private noncomputable def box119 : List (Fin 29) := [5,6,9,12,20,23,26]
private noncomputable def box120 : List (Fin 29) := [1,9,11,13,17,22,28]
private noncomputable def box121 : List (Fin 29) := [1,6,9,11,22,27,28]
private noncomputable def box122 : List (Fin 29) := [1,6,10,15,17,24,28]
private noncomputable def box123 : List (Fin 29) := [1,6,8,14,19,26,28]
private noncomputable def box124 : List (Fin 29) := [1,8,12,13,17,22,28]
private noncomputable def box125 : List (Fin 29) := [5,8,9,11,17,23,27]
private noncomputable def box126 : List (Fin 29) := [5,6,10,13,16,23,26]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(145,box18),(87,box45),(232,box115),(29,box116),(87,box117),(29,box118),(29,box119),(29,box120),(29,box121),(29,box122),(29,box123),(58,box124),(29,box125),(29,box126)] [(29,box11)] 203
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box127 : List (Fin 29) := [2,6,8,9,17,22,28]
private noncomputable def pos26 := box127 :: pos24
private noncomputable def neg26 := box127 :: neg7
private noncomputable def mask26 := fullMask 1 box127 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box127 ||| a) eq24
private noncomputable def box128 : List (Fin 29) := [1,5,11,16,18,25,27]
private noncomputable def box129 : List (Fin 29) := [5,7,11,12,18,20,26]
private noncomputable def box130 : List (Fin 29) := [5,7,11,13,16,21,25]
private noncomputable def box131 : List (Fin 29) := [3,5,11,16,18,23,25]
private noncomputable def box132 : List (Fin 29) := [3,5,12,16,20,21,25]
private noncomputable def box133 : List (Fin 29) := [4,7,11,13,16,19,27]
private noncomputable def box134 : List (Fin 29) := [4,7,12,15,16,20,25]
private noncomputable def box135 : List (Fin 29) := [1,7,11,16,19,21,27]
private noncomputable def box136 : List (Fin 29) := [1,7,12,17,19,23,25]
private noncomputable def box137 : List (Fin 29) := [3,5,7,15,20,25,27]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(58,box128),(145,box19),(145,box17),(261,box18),(145,box45),(406,box127),(116,box129),(87,box130),(87,box131),(29,box132),(29,box133),(87,box134),(29,box135),(29,box136),(29,box137)] [] 406
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box138 : List (Fin 29) := [1,9,11,13,15,19,23]
private noncomputable def pos28 := box138 :: pos26
private noncomputable def neg28 := box138 :: neg7
private noncomputable def mask28 := fullMask 1 box138 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box138 ||| a) eq26
private noncomputable def box139 : List (Fin 29) := [4,6,7,17,19,23,26]
private noncomputable def box140 : List (Fin 29) := [2,6,8,12,21,25,27]
private noncomputable def box141 : List (Fin 29) := [2,6,8,16,18,22,28]
private noncomputable def box142 : List (Fin 29) := [3,6,8,16,17,21,28]
private noncomputable def box143 : List (Fin 29) := [3,6,8,15,18,24,26]
private noncomputable def box144 : List (Fin 29) := [2,5,7,15,21,25,27]
private noncomputable def box145 : List (Fin 29) := [5,7,11,12,17,21,25]
private noncomputable def box146 : List (Fin 29) := [3,5,7,15,20,22,28]
private noncomputable def box147 : List (Fin 29) := [5,7,9,12,17,22,26]
private noncomputable def box148 : List (Fin 29) := [2,4,6,16,22,25,28]
private noncomputable def box149 : List (Fin 29) := [4,6,10,12,18,22,26]
private noncomputable def box150 : List (Fin 29) := [4,6,10,16,17,21,25]
private noncomputable def box151 : List (Fin 29) := [4,7,8,12,18,25,26]
private noncomputable def box152 : List (Fin 29) := [2,5,8,16,18,25,27]
private noncomputable def box153 : List (Fin 29) := [5,7,10,12,17,20,26]
private noncomputable def box154 : List (Fin 29) := [1,6,7,17,19,25,28]
private noncomputable def box155 : List (Fin 29) := [2,5,7,13,20,25,28]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(29,box139),(348,box17),(783,box138),(29,box140),(348,box141),(58,box142),(29,box143),(464,box18),(116,box144),(29,box145),(261,box146),(29,box147),(87,box148),(87,box149),(116,box150),(145,box151),(203,box152),(145,box153),(29,box154),(29,box155)] [] 812
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box156 : List (Fin 29) := [2,5,6,16,20,22,26]
private noncomputable def pos30 := box156 :: pos28
private noncomputable def neg30 := box156 :: neg7
private noncomputable def mask30 := fullMask 1 box156 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box156 ||| a) eq28
private noncomputable def box157 : List (Fin 29) := [1,7,10,12,18,23,28]
private noncomputable def box158 : List (Fin 29) := [1,8,9,12,17,25,28]
private noncomputable def box159 : List (Fin 29) := [4,7,11,13,17,20,25]
private noncomputable def box160 : List (Fin 29) := [5,7,10,12,14,19,28]
private noncomputable def box161 : List (Fin 29) := [4,7,8,11,15,25,28]
private noncomputable def box162 : List (Fin 29) := [4,7,8,12,15,25,27]
private noncomputable def box163 : List (Fin 29) := [3,7,11,12,16,19,28]
private noncomputable def box164 : List (Fin 29) := [3,6,8,12,17,23,28]
private noncomputable def box165 : List (Fin 29) := [3,7,8,12,17,22,28]
private noncomputable def box166 : List (Fin 29) := [4,6,11,15,18,19,25]
private noncomputable def box167 : List (Fin 29) := [4,7,8,11,18,23,27]
private noncomputable def box168 : List (Fin 29) := [1,7,8,14,18,24,28]
private noncomputable def box169 : List (Fin 29) := [2,4,11,15,17,23,27]
private noncomputable def box170 : List (Fin 29) := [1,4,10,13,19,25,28]
private noncomputable def box171 : List (Fin 29) := [1,4,10,15,18,24,28]
private noncomputable def box172 : List (Fin 29) := [1,5,11,14,18,24,27]
private noncomputable def box173 : List (Fin 29) := [4,7,11,12,17,22,25]
private noncomputable def box174 : List (Fin 29) := [4,8,11,12,17,21,25]
private noncomputable def box175 : List (Fin 29) := [1,8,11,14,17,23,26]
private noncomputable def box176 : List (Fin 29) := [4,6,11,14,16,21,25]
private noncomputable def box177 : List (Fin 29) := [3,7,11,14,17,19,26]
private noncomputable def box178 : List (Fin 29) := [1,7,9,13,17,24,28]
private noncomputable def box179 : List (Fin 29) := [3,7,9,11,15,24,28]
private noncomputable def box180 : List (Fin 29) := [3,7,10,12,18,23,25]
private noncomputable def box181 : List (Fin 29) := [2,6,8,12,18,24,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(1276,box157),(2726,box158),(9889,box45),(10034,box18),(1682,box159),(13746,box156),(1015,box160),(261,box161),(2030,box162),(957,box163),(493,box164),(1305,box165),(87,box166),(1392,box167),(1305,box168),(1305,box169),(2668,box170),(232,box171),(667,box172),(377,box173),(4669,box174),(870,box175),(725,box176),(812,box177),(1189,box178),(1624,box179),(203,box180),(377,box181)] [] 15428
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box182 : List (Fin 29) := [1,8,11,12,17,21,28]
private noncomputable def box183 : List (Fin 29) := [1,8,10,14,17,21,27]
private noncomputable def box184 : List (Fin 29) := [2,3,9,11,20,26,28]
private noncomputable def box185 : List (Fin 29) := [1,7,10,13,16,22,28]
private noncomputable def box186 : List (Fin 29) := [1,4,7,11,22,27,28]
private noncomputable def box187 : List (Fin 29) := [1,4,7,13,22,25,28]
private noncomputable def box188 : List (Fin 29) := [2,5,12,14,17,21,26]
private noncomputable def box189 : List (Fin 29) := [5,7,9,12,17,21,25]
private noncomputable def box190 : List (Fin 29) := [2,5,10,12,20,24,26]
private noncomputable def box191 : List (Fin 29) := [2,5,11,12,18,25,26]
private noncomputable def box192 : List (Fin 29) := [2,6,11,12,19,22,26]
private noncomputable def box193 : List (Fin 29) := [4,6,11,13,16,20,25]
private noncomputable def box194 : List (Fin 29) := [4,6,10,14,16,20,25]
private noncomputable def box195 : List (Fin 29) := [3,5,11,14,18,21,25]
private noncomputable def box196 : List (Fin 29) := [2,6,10,11,18,22,28]
private noncomputable def box197 : List (Fin 29) := [1,5,8,14,18,24,28]
private noncomputable def box198 : List (Fin 29) := [2,5,8,12,17,25,28]
private noncomputable def box199 : List (Fin 29) := [2,6,8,15,17,23,27]
private noncomputable def box200 : List (Fin 29) := [3,7,9,16,17,19,26]
private noncomputable def box201 : List (Fin 29) := [3,7,9,13,18,20,26]
private noncomputable def box202 : List (Fin 29) := [1,4,8,16,20,23,28]
private noncomputable def box203 : List (Fin 29) := [1,7,11,16,19,20,26]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(1218,box182),(1508,box183),(29,box184),(5133,box19),(13833,box45),(6206,box185),(4495,box186),(1624,box187),(3074,box188),(13369,box189),(3886,box190),(1305,box191),(12528,box192),(3944,box193),(5510,box194),(9628,box195),(17574,box18),(1856,box196),(4118,box197),(1160,box198),(12702,box199),(3509,box200),(5800,box201),(15834,box202),(1537,box203)] [] 36540
private theorem checked32 : leaf32.checkCount tally 6 376740 mask30 pos30 neg7 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq30 checked32
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg7 := SignCertificate.splitExcludes box156 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg7 := SignCertificate.splitExcludes box138 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg7 := SignCertificate.splitExcludes box127 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg7 := SignCertificate.splitExcludes box115 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg7 := SignCertificate.splitExcludes box102 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg7 := SignCertificate.splitExcludes box90 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg7 := SignCertificate.splitExcludes box78 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg7 := SignCertificate.splitExcludes box71 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg7 := SignCertificate.splitExcludes box65 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box58 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box51 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box46 (by decide) ok10 ok9
private noncomputable def box204 : List (Fin 29) := [3,7,9,11,16,18,22]
private noncomputable def pos33 := box204 :: pos7
private noncomputable def neg33 := box204 :: neg0
private noncomputable def mask33 := fullMask 1 box204 ||| mask7
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box204 ||| a) eq7
private noncomputable def box205 : List (Fin 29) := [2,6,8,15,18,25,28]
private noncomputable def box206 : List (Fin 29) := [2,6,7,16,20,25,28]
private noncomputable def box207 : List (Fin 29) := [2,6,11,13,18,23,28]
private noncomputable def box208 : List (Fin 29) := [2,6,10,12,20,24,28]
private noncomputable def box209 : List (Fin 29) := [2,6,10,13,17,25,28]
private noncomputable def box210 : List (Fin 29) := [2,6,10,15,17,23,28]
private noncomputable def box211 : List (Fin 29) := [2,6,9,13,17,27,28]
private noncomputable def box212 : List (Fin 29) := [2,6,8,14,18,26,28]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(261,box18),(464,box204),(377,box19),(116,box17),(87,box205),(87,box206),(29,box207),(58,box208),(58,box209),(145,box16),(29,box210),(29,box211),(29,box212)] [(87,box45)] 406
private theorem checked34 : leaf34.checkCount tally 6 376740 mask7 pos7 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos7 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq7 checked34
private noncomputable def box213 : List (Fin 29) := [1,4,7,14,17,20,26]
private noncomputable def pos35 := box213 :: pos33
private noncomputable def neg35 := box213 :: neg0
private noncomputable def mask35 := fullMask 1 box213 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box213 ||| a) eq33
private noncomputable def box214 : List (Fin 29) := [2,8,11,13,18,21,28]
private noncomputable def box215 : List (Fin 29) := [5,8,11,13,16,22,25]
private noncomputable def box216 : List (Fin 29) := [6,9,10,13,18,22,24]
private noncomputable def box217 : List (Fin 29) := [3,5,11,12,18,23,28]
private noncomputable def box218 : List (Fin 29) := [4,6,9,11,18,23,28]
private noncomputable def box219 : List (Fin 29) := [3,9,10,13,19,23,25]
private noncomputable def box220 : List (Fin 29) := [2,6,10,12,19,24,28]
private noncomputable def box221 : List (Fin 29) := [3,6,9,11,19,24,28]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(87,box18),(319,box213),(29,box214),(58,box19),(116,box16),(29,box215),(29,box216),(29,box217),(58,box218),(58,box219),(58,box220),(29,box221)] [(58,box12)] 203
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box222 : List (Fin 29) := [1,3,7,10,13,24,28]
private noncomputable def pos37 := box222 :: pos35
private noncomputable def neg37 := box222 :: neg0
private noncomputable def mask37 := fullMask 1 box222 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box222 ||| a) eq35
private noncomputable def box223 : List (Fin 29) := [2,6,11,16,17,23,27]
private noncomputable def box224 : List (Fin 29) := [4,6,10,14,17,22,26]
private noncomputable def box225 : List (Fin 29) := [4,5,11,17,19,22,25]
private noncomputable def box226 : List (Fin 29) := [5,6,11,12,19,22,26]
private noncomputable def box227 : List (Fin 29) := [2,8,11,14,19,22,26]
private noncomputable def box228 : List (Fin 29) := [5,8,12,15,19,21,23]
private noncomputable def box229 : List (Fin 29) := [5,8,11,16,18,22,23]
private noncomputable def box230 : List (Fin 29) := [4,6,9,14,18,21,27]
private noncomputable def box231 : List (Fin 29) := [2,6,12,15,20,22,26]
private noncomputable def box232 : List (Fin 29) := [2,6,9,15,20,23,27]
private noncomputable def box233 : List (Fin 29) := [2,9,12,15,18,20,27]
private noncomputable def box234 : List (Fin 29) := [5,6,9,17,18,21,26]
private noncomputable def box235 : List (Fin 29) := [5,6,9,14,18,22,26]
private noncomputable def box236 : List (Fin 29) := [5,8,9,15,17,22,25]
private noncomputable def box237 : List (Fin 29) := [4,6,11,12,18,23,26]
private noncomputable def box238 : List (Fin 29) := [2,5,11,16,20,22,27]
private noncomputable def box239 : List (Fin 29) := [2,6,11,14,18,23,27]
private noncomputable def box240 : List (Fin 29) := [2,5,11,17,19,22,27]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(2842,box222),(1508,box16),(1334,box19),(493,box223),(116,box224),(725,box225),(58,box226),(319,box227),(116,box228),(290,box229),(609,box230),(290,box231),(145,box232),(812,box233),(609,box234),(58,box235),(609,box236),(58,box237),(87,box238),(406,box239),(290,box240)] [] 2842
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box241 : List (Fin 29) := [3,5,6,9,18,20,24]
private noncomputable def pos39 := box241 :: pos37
private noncomputable def neg39 := box241 :: neg0
private noncomputable def mask39 : Nat := unionDigits% 29 1 1 seedMask [2,5,6,10,11,20,28] [1,4,7,11,14,23,27] [2,5,7,11,16,18,28] [0,9,13,15,18,19,23] [3,7,9,11,16,18,22] [1,4,7,14,17,20,26] [1,3,7,10,13,24,28] [3,5,6,9,18,20,24]
private theorem cached39 : fullMask 1 box241 ||| mask37 = mask39 := by decide +kernel
private theorem eq39 : fullUnion 1 pos39 = mask39 := (congrArg (fun a => fullMask 1 box241 ||| a) eq37).trans cached39
private noncomputable def box242 : List (Fin 29) := [1,6,11,16,19,23,28]
private noncomputable def box243 : List (Fin 29) := [2,9,11,13,16,22,28]
private noncomputable def box244 : List (Fin 29) := [1,7,11,15,17,25,28]
private noncomputable def box245 : List (Fin 29) := [1,8,12,16,17,23,28]
private noncomputable def box246 : List (Fin 29) := [2,8,11,12,17,26,27]
private noncomputable def box247 : List (Fin 29) := [2,7,12,14,17,22,27]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(29,box242),(87,box18),(232,box241),(87,box243),(58,box244),(29,box245),(58,box16),(145,box19),(29,box246),(87,box247)] [] 203
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box248 : List (Fin 29) := [3,5,7,10,13,21,25]
private noncomputable def pos41 := box248 :: pos39
private noncomputable def neg41 := box248 :: neg0
private noncomputable def mask41 := fullMask 1 box248 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box248 ||| a) eq39
private noncomputable def box249 : List (Fin 29) := [2,6,11,15,16,23,28]
private noncomputable def box250 : List (Fin 29) := [1,6,11,15,19,23,28]
private noncomputable def box251 : List (Fin 29) := [2,8,15,16,17,20,27]
private noncomputable def box252 : List (Fin 29) := [2,6,9,16,18,22,28]
private noncomputable def box253 : List (Fin 29) := [2,8,9,15,17,22,28]
private noncomputable def box254 : List (Fin 29) := [2,8,9,17,18,22,27]
private noncomputable def box255 : List (Fin 29) := [6,10,12,15,17,19,24]
private noncomputable def box256 : List (Fin 29) := [1,8,11,16,18,24,27]
private noncomputable def box257 : List (Fin 29) := [1,7,12,16,18,24,27]
private noncomputable def box258 : List (Fin 29) := [1,7,11,15,18,23,28]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(29,box249),(638,box248),(348,box250),(87,box251),(116,box16),(203,box19),(406,box17),(145,box252),(58,box253),(290,box254),(58,box255),(116,box256),(29,box257),(29,box258)] [(29,box0)] 609
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box259 : List (Fin 29) := [4,6,9,12,14,18,22]
private noncomputable def pos43 := box259 :: pos41
private noncomputable def neg43 := box259 :: neg0
private noncomputable def mask43 := fullMask 1 box259 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box259 ||| a) eq41
private noncomputable def box260 : List (Fin 29) := [1,6,8,17,20,25,28]
private noncomputable def box261 : List (Fin 29) := [2,8,10,11,19,24,28]
private noncomputable def box262 : List (Fin 29) := [2,7,11,16,17,23,26]
private noncomputable def box263 : List (Fin 29) := [2,3,11,17,19,25,28]
private noncomputable def box264 : List (Fin 29) := [1,5,11,13,20,26,28]
private noncomputable def box265 : List (Fin 29) := [2,5,8,17,20,25,27]
private noncomputable def box266 : List (Fin 29) := [2,7,11,13,20,23,26]
private noncomputable def box267 : List (Fin 29) := [2,5,8,15,19,24,28]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(174,box18),(232,box259),(87,box19),(29,box16),(87,box260),(29,box261),(58,box262),(29,box263),(29,box264),(29,box265),(29,box266),(29,box267)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box268 : List (Fin 29) := [1,5,8,15,18,20,25]
private noncomputable def pos45 := box268 :: pos43
private noncomputable def neg45 := box268 :: neg0
private noncomputable def mask45 := fullMask 1 box268 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box268 ||| a) eq43
private noncomputable def box269 : List (Fin 29) := [2,6,9,14,20,23,27]
private noncomputable def box270 : List (Fin 29) := [2,6,9,14,17,24,28]
private noncomputable def box271 : List (Fin 29) := [2,6,10,13,19,23,27]
private noncomputable def box272 : List (Fin 29) := [3,6,10,14,17,22,27]
private noncomputable def box273 : List (Fin 29) := [3,6,11,14,17,20,28]
private noncomputable def box274 : List (Fin 29) := [3,8,11,13,16,23,26]
private noncomputable def box275 : List (Fin 29) := [4,7,9,13,17,23,26]
private noncomputable def box276 : List (Fin 29) := [2,7,11,12,18,22,28]
private noncomputable def box277 : List (Fin 29) := [2,6,11,12,17,24,28]
private noncomputable def box278 : List (Fin 29) := [3,7,11,12,15,23,28]
private noncomputable def box279 : List (Fin 29) := [4,7,10,12,16,22,27]
private noncomputable def box280 : List (Fin 29) := [2,6,12,14,17,21,28]
private noncomputable def box281 : List (Fin 29) := [4,6,9,12,17,22,28]
private noncomputable def box282 : List (Fin 29) := [6,9,11,13,17,21,24]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(87,box269),(87,box270),(29,box271),(145,box272),(609,box18),(58,box273),(1189,box268),(145,box274),(290,box275),(435,box276),(174,box277),(58,box278),(232,box279),(29,box280),(406,box19),(87,box281),(145,box282)] [] 1015
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box283 : List (Fin 29) := [2,6,8,9,17,22,25]
private noncomputable def pos47 := box283 :: pos45
private noncomputable def neg47 := box283 :: neg0
private noncomputable def mask47 := fullMask 1 box283 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box283 ||| a) eq45
private noncomputable def box284 : List (Fin 29) := [2,5,10,12,19,24,28]
private noncomputable def box285 : List (Fin 29) := [5,8,11,12,18,19,27]
private noncomputable def box286 : List (Fin 29) := [1,7,12,16,19,24,26]
private noncomputable def box287 : List (Fin 29) := [6,7,10,15,18,21,24]
private noncomputable def box288 : List (Fin 29) := [4,7,12,15,17,18,28]
private noncomputable def box289 : List (Fin 29) := [5,7,12,14,16,18,28]
private noncomputable def box290 : List (Fin 29) := [4,7,10,12,17,20,28]
private noncomputable def box291 : List (Fin 29) := [4,7,11,12,16,20,28]
private noncomputable def box292 : List (Fin 29) := [1,11,13,17,18,20,28]
private noncomputable def box293 : List (Fin 29) := [3,11,12,17,18,20,24]
private noncomputable def box294 : List (Fin 29) := [4,10,11,17,18,21,23]
private noncomputable def box295 : List (Fin 29) := [5,10,11,17,18,20,23]
private noncomputable def box296 : List (Fin 29) := [3,5,11,16,18,21,27]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(6322,box18),(348,box284),(29,box285),(1015,box286),(7772,box19),(8323,box283),(377,box287),(174,box288),(1131,box289),(580,box290),(4669,box291),(1421,box292),(261,box293),(116,box16),(116,box294),(435,box295),(1392,box296)] [] 8323
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box297 : List (Fin 29) := [1,3,9,13,18,20,26]
private noncomputable def pos49 := box297 :: pos47
private noncomputable def neg49 := box297 :: neg0
private noncomputable def mask49 := fullMask 1 box297 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box297 ||| a) eq47
private noncomputable def box298 : List (Fin 29) := [5,7,11,12,17,23,25]
private noncomputable def box299 : List (Fin 29) := [2,7,8,15,19,22,28]
private noncomputable def box300 : List (Fin 29) := [5,7,10,16,17,22,24]
private noncomputable def box301 : List (Fin 29) := [5,7,8,12,17,22,28]
private noncomputable def box302 : List (Fin 29) := [2,6,11,16,17,22,27]
private noncomputable def box303 : List (Fin 29) := [5,7,8,11,17,23,28]
private noncomputable def box304 : List (Fin 29) := [4,6,8,11,19,23,28]
private noncomputable def box305 : List (Fin 29) := [2,6,10,15,16,23,28]
private noncomputable def box306 : List (Fin 29) := [6,7,11,15,16,23,24]
private noncomputable def box307 : List (Fin 29) := [5,6,11,14,19,22,24]
private noncomputable def box308 : List (Fin 29) := [6,8,10,15,16,22,24]
private noncomputable def box309 : List (Fin 29) := [4,6,12,14,17,22,25]
private noncomputable def box310 : List (Fin 29) := [4,7,11,15,16,22,25]
private noncomputable def box311 : List (Fin 29) := [2,6,8,12,19,25,28]
private noncomputable def box312 : List (Fin 29) := [2,5,11,15,17,22,28]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(696,box18),(1508,box297),(464,box298),(174,box299),(87,box267),(406,box19),(319,box16),(261,box300),(145,box301),(232,box302),(145,box303),(29,box304),(290,box305),(87,box306),(203,box307),(87,box308),(58,box309),(145,box310),(435,box311),(116,box312)] [] 1421
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box313 : List (Fin 29) := [0,5,12,17,18,21,26]
private noncomputable def pos51 := box313 :: pos49
private noncomputable def neg51 := box313 :: neg0
private noncomputable def mask51 := fullMask 1 box313 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box313 ||| a) eq49
private noncomputable def box314 : List (Fin 29) := [3,7,9,11,14,20,24]
private noncomputable def pos52 := box314 :: pos49
private noncomputable def neg52 := box314 :: neg51
private noncomputable def mask52 := fullMask 1 box314 ||| mask49
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box314 ||| a) eq49
private noncomputable def box315 : List (Fin 29) := [1,6,8,16,21,24,28]
private noncomputable def box316 : List (Fin 29) := [2,6,10,13,18,22,28]
private noncomputable def box317 : List (Fin 29) := [2,8,10,13,16,25,27]
private noncomputable def box318 : List (Fin 29) := [4,6,8,12,17,23,28]
private noncomputable def box319 : List (Fin 29) := [4,6,8,14,17,23,27]
private noncomputable def box320 : List (Fin 29) := [4,5,10,13,17,23,27]
private noncomputable def box321 : List (Fin 29) := [2,8,10,15,19,24,25]
private noncomputable def box322 : List (Fin 29) := [2,4,8,16,19,25,28]
private noncomputable def box323 : List (Fin 29) := [2,5,8,16,19,23,28]
private noncomputable def box324 : List (Fin 29) := [2,6,12,15,17,22,27]
private noncomputable def box325 : List (Fin 29) := [1,6,10,16,22,23,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(870,box315),(464,box18),(2871,box314),(1392,box19),(2001,box313),(783,box316),(377,box317),(29,box318),(29,box319),(87,box320),(145,box321),(406,box322),(551,box323),(377,box324),(551,box325)] [] 2639
private theorem checked53 : leaf53.checkCount tally 6 376740 mask49 pos49 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos49 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq49 checked53
private noncomputable def box326 : List (Fin 29) := [4,6,8,11,16,20,25]
private noncomputable def pos54 := box326 :: pos52
private noncomputable def neg54 := box326 :: neg51
private noncomputable def mask54 := fullMask 1 box326 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box326 ||| a) eq52
private noncomputable def box327 : List (Fin 29) := [2,5,10,13,18,23,28]
private noncomputable def box328 : List (Fin 29) := [1,5,14,15,18,23,28]
private noncomputable def box329 : List (Fin 29) := [1,9,12,13,19,23,27]
private noncomputable def box330 : List (Fin 29) := [2,9,13,15,18,19,27]
private noncomputable def box331 : List (Fin 29) := [3,7,9,15,18,22,26]
private noncomputable def box332 : List (Fin 29) := [2,7,12,17,19,23,24]
private noncomputable def box333 : List (Fin 29) := [1,7,10,15,19,22,28]
private noncomputable def box334 : List (Fin 29) := [2,7,9,12,18,23,28]
private noncomputable def box335 : List (Fin 29) := [2,7,9,14,17,22,28]
private noncomputable def box336 : List (Fin 29) := [2,6,9,13,19,22,28]
private noncomputable def box337 : List (Fin 29) := [2,7,12,13,17,22,27]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(29,box327),(29,box328),(725,box18),(841,box326),(87,box329),(116,box330),(58,box331),(87,box332),(58,box333),(203,box334),(232,box335),(87,box336),(87,box337),(377,box19),(377,box313)] [(29,box0)] 812
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box338 : List (Fin 29) := [2,5,7,10,17,22,27]
private noncomputable def pos56 := box338 :: pos54
private noncomputable def neg56 := box338 :: neg51
private noncomputable def mask56 : Nat := unionDigits% 29 1 1 mask39 [3,5,7,10,13,21,25] [4,6,9,12,14,18,22] [1,5,8,15,18,20,25] [2,6,8,9,17,22,25] [1,3,9,13,18,20,26] [3,7,9,11,14,20,24] [4,6,8,11,16,20,25] [2,5,7,10,17,22,27]
private theorem cached56 : fullMask 1 box338 ||| mask54 = mask56 := by decide +kernel
private theorem eq56 : fullUnion 1 pos56 = mask56 := (congrArg (fun a => fullMask 1 box338 ||| a) eq54).trans cached56
private noncomputable def box339 : List (Fin 29) := [1,6,9,16,18,24,28]
private noncomputable def box340 : List (Fin 29) := [3,8,10,14,16,19,28]
private noncomputable def box341 : List (Fin 29) := [6,9,11,13,15,21,25]
private noncomputable def box342 : List (Fin 29) := [1,9,11,14,18,21,28]
private noncomputable def box343 : List (Fin 29) := [3,6,11,13,19,23,25]
private noncomputable def box344 : List (Fin 29) := [3,6,9,14,20,24,25]
private noncomputable def box345 : List (Fin 29) := [3,8,11,15,18,21,24]
private noncomputable def box346 : List (Fin 29) := [3,6,9,12,16,24,28]
private noncomputable def box347 : List (Fin 29) := [3,8,12,14,18,20,25]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(232,box338),(87,box16),(145,box19),(58,box17),(58,box339),(29,box340),(29,box341),(58,box342),(29,box343),(29,box344),(29,box345),(29,box346),(29,box347)] [] 203
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box348 : List (Fin 29) := [2,4,8,14,19,22,23]
private noncomputable def pos58 := box348 :: pos56
private noncomputable def neg58 := box348 :: neg51
private noncomputable def mask58 := fullMask 1 box348 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box348 ||| a) eq56
private noncomputable def box349 : List (Fin 29) := [1,5,11,16,20,25,26]
private noncomputable def box350 : List (Fin 29) := [1,6,10,12,19,25,28]
private noncomputable def box351 : List (Fin 29) := [1,7,10,12,18,25,28]
private noncomputable def box352 : List (Fin 29) := [1,7,9,11,19,27,28]
private noncomputable def box353 : List (Fin 29) := [3,7,11,13,15,20,28]
private noncomputable def box354 : List (Fin 29) := [1,6,9,15,17,25,28]
private noncomputable def box355 : List (Fin 29) := [3,6,9,13,16,25,27]
private noncomputable def box356 : List (Fin 29) := [3,7,9,13,15,25,27]
private noncomputable def box357 : List (Fin 29) := [1,7,9,12,20,24,28]
private noncomputable def box358 : List (Fin 29) := [1,7,10,13,17,24,28]
private noncomputable def box359 : List (Fin 29) := [1,6,9,13,20,24,28]
private noncomputable def box360 : List (Fin 29) := [6,9,11,13,15,20,25]
private noncomputable def box361 : List (Fin 29) := [5,7,11,14,16,18,27]
private noncomputable def box362 : List (Fin 29) := [6,7,9,12,16,20,28]
private noncomputable def box363 : List (Fin 29) := [3,6,11,15,18,20,26]
private noncomputable def box364 : List (Fin 29) := [6,9,11,12,16,18,27]
private noncomputable def box365 : List (Fin 29) := [3,6,10,11,16,24,28]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(638,box349),(899,box18),(2233,box348),(116,box350),(174,box351),(116,box352),(1334,box313),(58,box353),(116,box354),(319,box355),(435,box356),(87,box357),(783,box358),(203,box359),(435,box360),(261,box361),(319,box362),(261,box363),(203,box364),(261,box365)] [] 2233
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box366 : List (Fin 29) := [4,7,8,11,13,15,28]
private noncomputable def pos60 := box366 :: pos58
private noncomputable def neg60 := box366 :: neg51
private noncomputable def mask60 := fullMask 1 box366 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box366 ||| a) eq58
private noncomputable def box367 : List (Fin 29) := [1,5,11,15,19,22,28]
private noncomputable def box368 : List (Fin 29) := [3,8,9,14,19,22,25]
private noncomputable def box369 : List (Fin 29) := [2,6,11,16,19,22,25]
private noncomputable def box370 : List (Fin 29) := [2,6,10,16,19,23,25]
private noncomputable def box371 : List (Fin 29) := [3,7,9,16,20,23,24]
private noncomputable def box372 : List (Fin 29) := [2,6,9,17,19,20,28]
private noncomputable def box373 : List (Fin 29) := [2,8,13,17,19,20,24]
private noncomputable def box374 : List (Fin 29) := [1,8,9,18,20,23,26]
private noncomputable def box375 : List (Fin 29) := [2,7,9,13,20,22,27]
private noncomputable def box376 : List (Fin 29) := [2,6,9,14,18,23,27]
private noncomputable def box377 : List (Fin 29) := [1,6,12,17,20,23,25]
private noncomputable def box378 : List (Fin 29) := [1,6,13,19,20,22,25]
private noncomputable def box379 : List (Fin 29) := [1,6,11,15,20,23,26]
private noncomputable def box380 : List (Fin 29) := [1,4,9,16,20,24,28]
private noncomputable def box381 : List (Fin 29) := [3,5,9,16,20,24,25]
private noncomputable def box382 : List (Fin 29) := [3,5,8,15,20,22,27]
private noncomputable def box383 : List (Fin 29) := [3,5,9,15,18,22,27]
private noncomputable def box384 : List (Fin 29) := [1,9,11,16,20,22,25]
private noncomputable def box385 : List (Fin 29) := [1,5,10,17,20,23,27]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(551,box367),(8671,box313),(1218,box16),(8439,box366),(1131,box368),(6815,box18),(1537,box369),(4379,box370),(1450,box371),(1450,box372),(174,box373),(290,box374),(1479,box375),(2349,box376),(899,box377),(348,box378),(406,box379),(928,box380),(580,box17),(1421,box19),(1421,box381),(116,box382),(435,box383),(435,box384),(174,box385)] [] 11368
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box386 : List (Fin 29) := [2,4,6,8,16,26,28]
private noncomputable def pos62 := box386 :: pos60
private noncomputable def neg62 := box386 :: neg51
private noncomputable def mask62 := fullMask 1 box386 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box386 ||| a) eq60
private noncomputable def box387 : List (Fin 29) := [3,7,11,13,19,22,24]
private noncomputable def box388 : List (Fin 29) := [2,9,11,15,18,20,25]
private noncomputable def box389 : List (Fin 29) := [1,7,11,17,19,23,25]
private noncomputable def box390 : List (Fin 29) := [6,9,10,15,17,19,23]
private noncomputable def box391 : List (Fin 29) := [5,7,12,13,17,20,24]
private noncomputable def box392 : List (Fin 29) := [1,9,12,14,20,22,25]
private noncomputable def box393 : List (Fin 29) := [1,7,12,16,20,22,25]
private noncomputable def box394 : List (Fin 29) := [1,7,10,14,17,22,28]
private noncomputable def box395 : List (Fin 29) := [5,7,10,15,18,21,23]
private noncomputable def box396 : List (Fin 29) := [1,5,13,15,19,22,27]
private noncomputable def box397 : List (Fin 29) := [1,9,12,15,18,23,25]
private noncomputable def box398 : List (Fin 29) := [5,8,11,13,18,20,23]
private noncomputable def box399 : List (Fin 29) := [3,9,11,15,17,19,25]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(29,box19),(116,box18),(58,box313),(174,box386),(58,box387),(29,box388),(29,box389),(29,box390),(29,box391),(58,box392),(29,box393),(29,box394),(29,box395),(29,box396),(29,box397),(58,box398),(29,box399)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box400 : List (Fin 29) := [1,4,9,12,20,24,27]
private noncomputable def pos64 := box400 :: pos62
private noncomputable def neg64 := box400 :: neg51
private noncomputable def mask64 := fullMask 1 box400 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box400 ||| a) eq62
private noncomputable def box401 : List (Fin 29) := [3,7,11,16,17,19,25]
private noncomputable def box402 : List (Fin 29) := [5,8,11,14,17,20,22]
private noncomputable def box403 : List (Fin 29) := [1,6,8,14,19,23,28]
private noncomputable def box404 : List (Fin 29) := [2,6,10,11,19,22,28]
private noncomputable def box405 : List (Fin 29) := [2,6,8,13,19,22,28]
private noncomputable def box406 : List (Fin 29) := [2,5,8,11,19,25,28]
private noncomputable def box407 : List (Fin 29) := [5,7,10,13,16,20,25]
private noncomputable def box408 : List (Fin 29) := [5,7,10,15,16,22,23]
private noncomputable def box409 : List (Fin 29) := [1,7,10,14,16,22,28]
private noncomputable def box410 : List (Fin 29) := [2,6,9,15,18,20,28]
private noncomputable def box411 : List (Fin 29) := [2,6,10,15,18,23,25]
private noncomputable def box412 : List (Fin 29) := [2,7,11,15,17,21,25]
private noncomputable def box413 : List (Fin 29) := [2,5,11,14,18,22,26]
private noncomputable def box414 : List (Fin 29) := [3,7,9,13,16,23,26]
private noncomputable def box415 : List (Fin 29) := [2,6,11,15,16,22,26]
private noncomputable def box416 : List (Fin 29) := [3,7,11,13,18,20,25]
private noncomputable def box417 : List (Fin 29) := [3,6,9,14,19,22,25]
private noncomputable def box418 : List (Fin 29) := [4,7,9,13,17,22,25]
private noncomputable def box419 : List (Fin 29) := [1,7,8,15,18,23,28]
private noncomputable def box420 : List (Fin 29) := [2,6,8,15,18,23,27]
private noncomputable def box421 : List (Fin 29) := [2,4,8,16,18,23,28]
private noncomputable def box422 : List (Fin 29) := [3,7,8,13,17,22,27]
private noncomputable def box423 : List (Fin 29) := [3,6,8,13,15,23,28]
private noncomputable def box424 : List (Fin 29) := [1,6,10,13,18,22,28]
private noncomputable def box425 : List (Fin 29) := [6,8,10,13,16,19,24]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(16153,box313),(12267,box18),(21808,box400),(3074,box401),(6960,box402),(4292,box403),(1624,box404),(261,box405),(7801,box406),(4147,box407),(2378,box408),(6438,box409),(2001,box410),(2552,box411),(9541,box412),(522,box413),(6351,box414),(5394,box415),(3045,box416),(7482,box417),(9541,box19),(319,box418),(754,box419),(1972,box420),(6293,box421),(1914,box422),(3828,box423),(4669,box424),(3886,box425)] [] 37961
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box426 : List (Fin 29) := [1,7,11,13,18,20,27]
private noncomputable def box427 : List (Fin 29) := [1,7,11,12,18,22,27]
private noncomputable def box428 : List (Fin 29) := [1,7,10,16,19,23,24]
private noncomputable def box429 : List (Fin 29) := [1,7,10,15,17,22,26]
private noncomputable def box430 : List (Fin 29) := [2,7,9,12,18,21,27]
private noncomputable def box431 : List (Fin 29) := [3,6,12,14,17,19,24]
private noncomputable def box432 : List (Fin 29) := [2,5,10,15,16,19,28]
private noncomputable def box433 : List (Fin 29) := [0,6,10,17,18,23,28]
private noncomputable def box434 : List (Fin 29) := [0,6,10,18,21,24,26]
private noncomputable def box435 : List (Fin 29) := [0,6,11,14,18,23,28]
private noncomputable def box436 : List (Fin 29) := [4,5,9,13,16,22,26]
private noncomputable def box437 : List (Fin 29) := [4,5,12,13,15,22,25]
private noncomputable def box438 : List (Fin 29) := [3,4,13,15,21,22,23]
private noncomputable def box439 : List (Fin 29) := [5,7,8,14,17,20,25]
private noncomputable def box440 : List (Fin 29) := [2,6,8,11,16,25,28]
private noncomputable def box441 : List (Fin 29) := [2,7,8,16,19,22,25]
private noncomputable def box442 : List (Fin 29) := [2,5,8,11,17,25,28]
private noncomputable def box443 : List (Fin 29) := [1,3,6,15,22,25,28]
private noncomputable def box444 : List (Fin 29) := [4,8,9,16,18,20,22]
private noncomputable def box445 : List (Fin 29) := [6,9,11,12,17,19,21]
private noncomputable def box446 : List (Fin 29) := [4,8,9,11,18,20,26]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(17255,box426),(2407,box427),(26651,box428),(11919,box429),(31320,box430),(29841,box431),(12151,box432),(5771,box433),(2088,box434),(22997,box435),(27260,box436),(10904,box437),(1914,box438),(62234,box19),(5742,box439),(8787,box440),(24273,box441),(43036,box442),(26825,box443),(60987,box18),(14065,box444),(23258,box445),(23664,box446)] [] 119567
private theorem checked66 : leaf66.checkCount tally 6 376740 mask64 pos64 neg51 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq64 checked66
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg51 := SignCertificate.splitExcludes box400 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg51 := SignCertificate.splitExcludes box386 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg51 := SignCertificate.splitExcludes box366 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg51 := SignCertificate.splitExcludes box348 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg51 := SignCertificate.splitExcludes box338 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg51 := SignCertificate.splitExcludes box326 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.splitExcludes box314 (by decide) ok54 ok53
private noncomputable def box447 : List (Fin 29) := [1,2,6,11,17,26,28]
private noncomputable def pos67 := box447 :: pos51
private noncomputable def neg67 := box447 :: neg0
private noncomputable def mask67 := fullMask 1 box447 ||| mask51
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box447 ||| a) eq51
private noncomputable def box448 : List (Fin 29) := [4,8,12,14,16,20,25]
private noncomputable def box449 : List (Fin 29) := [5,8,11,13,16,22,24]
private noncomputable def box450 : List (Fin 29) := [5,9,10,15,18,21,23]
private noncomputable def box451 : List (Fin 29) := [4,7,9,14,18,22,25]
private noncomputable def box452 : List (Fin 29) := [5,9,13,15,18,19,23]
private noncomputable def box453 : List (Fin 29) := [5,8,12,14,18,19,24]
private noncomputable def box454 : List (Fin 29) := [3,7,10,13,16,22,27]
private noncomputable def box455 : List (Fin 29) := [4,7,10,15,19,21,24]
private noncomputable def box456 : List (Fin 29) := [3,5,9,13,19,23,27]
private noncomputable def box457 : List (Fin 29) := [3,7,10,15,20,22,24]
private noncomputable def box458 : List (Fin 29) := [5,8,12,16,17,20,23]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(58,box18),(203,box447),(29,box448),(29,box449),(29,box450),(58,box19),(87,box16),(87,box451),(29,box452),(29,box453),(29,box454),(29,box455),(58,box456),(58,box457),(29,box458)] [] 203
private theorem checked68 : leaf68.checkCount tally 6 376740 mask51 pos51 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos51 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq51 checked68
private noncomputable def box459 : List (Fin 29) := [4,6,7,9,16,17,28]
private noncomputable def pos69 := box459 :: pos67
private noncomputable def neg69 := box459 :: neg0
private noncomputable def mask69 : Nat := unionDigits% 29 1 1 mask39 [3,5,7,10,13,21,25] [4,6,9,12,14,18,22] [1,5,8,15,18,20,25] [2,6,8,9,17,22,25] [1,3,9,13,18,20,26] [0,5,12,17,18,21,26] [1,2,6,11,17,26,28] [4,6,7,9,16,17,28]
private theorem cached69 : fullMask 1 box459 ||| mask67 = mask69 := by decide +kernel
private theorem eq69 : fullUnion 1 pos69 = mask69 := (congrArg (fun a => fullMask 1 box459 ||| a) eq67).trans cached69
private noncomputable def box460 : List (Fin 29) := [2,7,11,12,19,22,27]
private noncomputable def box461 : List (Fin 29) := [2,8,11,12,18,22,27]
private noncomputable def box462 : List (Fin 29) := [2,5,12,18,20,22,25]
private noncomputable def box463 : List (Fin 29) := [2,8,11,13,19,23,25]
private noncomputable def box464 : List (Fin 29) := [2,8,11,15,18,22,25]
private noncomputable def box465 : List (Fin 29) := [3,6,11,12,18,23,26]
private noncomputable def box466 : List (Fin 29) := [2,5,10,18,20,22,26]
private noncomputable def box467 : List (Fin 29) := [3,5,11,13,20,22,26]
private noncomputable def box468 : List (Fin 29) := [2,7,10,13,20,22,26]
private noncomputable def box469 : List (Fin 29) := [1,7,11,13,20,22,28]
private noncomputable def box470 : List (Fin 29) := [5,9,11,12,17,20,25]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(1102,box18),(1160,box459),(899,box19),(116,box460),(174,box461),(435,box16),(232,box462),(290,box463),(319,box464),(29,box465),(29,box466),(87,box467),(58,box468),(58,box469),(116,box17),(116,box470)] [(174,box0)] 1218
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box471 : List (Fin 29) := [3,6,9,13,15,20,22]
private noncomputable def pos71 := box471 :: pos69
private noncomputable def neg71 := box471 :: neg0
private noncomputable def mask71 := fullMask 1 box471 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box471 ||| a) eq69
private noncomputable def box472 : List (Fin 29) := [1,7,10,17,19,24,26]
private noncomputable def box473 : List (Fin 29) := [5,7,8,12,18,23,26]
private noncomputable def box474 : List (Fin 29) := [1,5,10,15,18,25,28]
private noncomputable def box475 : List (Fin 29) := [1,5,10,16,18,24,28]
private noncomputable def box476 : List (Fin 29) := [2,5,8,12,19,25,28]
private noncomputable def box477 : List (Fin 29) := [2,7,11,16,17,21,26]
private noncomputable def box478 : List (Fin 29) := [1,8,10,17,18,21,28]
private noncomputable def box479 : List (Fin 29) := [2,6,11,16,18,23,25]
private noncomputable def box480 : List (Fin 29) := [1,7,11,15,18,23,27]
private noncomputable def box481 : List (Fin 29) := [5,8,10,11,18,23,25]
private noncomputable def box482 : List (Fin 29) := [2,8,11,12,17,25,26]
private noncomputable def box483 : List (Fin 29) := [2,5,8,14,17,25,28]
private noncomputable def box484 : List (Fin 29) := [4,7,8,11,17,23,28]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(290,box18),(609,box471),(87,box472),(29,box473),(58,box474),(116,box475),(348,box476),(116,box477),(174,box19),(29,box478),(29,box16),(29,box479),(319,box480),(29,box481),(87,box482),(29,box483),(116,box17),(29,box484)] [] 609
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box485 : List (Fin 29) := [2,7,9,11,16,22,24]
private noncomputable def pos73 := box485 :: pos71
private noncomputable def neg73 := box485 :: neg0
private noncomputable def mask73 := fullMask 1 box485 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box485 ||| a) eq71
private noncomputable def box486 : List (Fin 29) := [1,5,12,17,20,21,28]
private noncomputable def box487 : List (Fin 29) := [5,6,10,13,18,19,27]
private noncomputable def box488 : List (Fin 29) := [3,6,12,13,17,20,27]
private noncomputable def box489 : List (Fin 29) := [5,6,8,14,17,20,28]
private noncomputable def box490 : List (Fin 29) := [1,6,8,16,18,25,28]
private noncomputable def box491 : List (Fin 29) := [4,6,8,12,18,21,28]
private noncomputable def box492 : List (Fin 29) := [3,5,10,14,18,21,27]
private noncomputable def box493 : List (Fin 29) := [3,8,10,12,18,20,27]
private noncomputable def box494 : List (Fin 29) := [3,5,10,15,17,20,28]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(29,box486),(203,box485),(87,box18),(29,box16),(29,box17),(174,box19),(29,box487),(29,box488),(29,box489),(58,box490),(58,box491),(29,box492),(29,box493),(29,box494)] [] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box495 : List (Fin 29) := [1,6,8,12,13,23,28]
private noncomputable def pos75 := box495 :: pos73
private noncomputable def neg75 := box495 :: neg0
private noncomputable def mask75 := fullMask 1 box495 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box495 ||| a) eq73
private noncomputable def box496 : List (Fin 29) := [3,5,9,17,18,22,26]
private noncomputable def box497 : List (Fin 29) := [3,5,14,15,18,20,26]
private noncomputable def box498 : List (Fin 29) := [2,7,11,15,17,21,26]
private noncomputable def box499 : List (Fin 29) := [2,7,11,14,17,20,27]
private noncomputable def box500 : List (Fin 29) := [2,5,9,18,20,24,25]
private noncomputable def box501 : List (Fin 29) := [2,7,10,15,19,22,25]
private noncomputable def box502 : List (Fin 29) := [4,6,11,15,17,20,25]
private noncomputable def box503 : List (Fin 29) := [5,7,10,14,16,20,25]
private noncomputable def box504 : List (Fin 29) := [4,5,9,15,18,22,26]
private noncomputable def box505 : List (Fin 29) := [2,4,11,16,18,22,27]
private noncomputable def box506 : List (Fin 29) := [4,5,9,16,19,20,27]
private noncomputable def box507 : List (Fin 29) := [2,9,11,15,19,20,25]
private noncomputable def box508 : List (Fin 29) := [2,7,10,18,19,21,25]
private noncomputable def box509 : List (Fin 29) := [4,7,11,14,18,20,24]
private noncomputable def box510 : List (Fin 29) := [1,5,9,17,20,22,28]
private noncomputable def box511 : List (Fin 29) := [5,7,11,15,17,19,24]
private noncomputable def box512 : List (Fin 29) := [1,7,9,16,18,22,28]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(290,box19),(116,box16),(609,box18),(899,box495),(377,box496),(29,box497),(203,box498),(58,box499),(87,box500),(203,box501),(232,box502),(116,box503),(116,box504),(203,box505),(145,box506),(174,box507),(87,box508),(29,box509),(29,box510),(116,box511),(87,box512)] [] 1015
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box513 : List (Fin 29) := [1,8,11,15,17,21,23]
private noncomputable def pos77 := box513 :: pos75
private noncomputable def neg77 := box513 :: neg0
private noncomputable def mask77 := fullMask 1 box513 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box513 ||| a) eq75
private noncomputable def box514 : List (Fin 29) := [2,6,7,13,18,24,28]
private noncomputable def box515 : List (Fin 29) := [2,5,10,12,18,23,28]
private noncomputable def box516 : List (Fin 29) := [3,6,8,12,17,22,28]
private noncomputable def box517 : List (Fin 29) := [5,7,10,14,16,19,25]
private noncomputable def box518 : List (Fin 29) := [5,7,9,13,16,20,26]
private noncomputable def box519 : List (Fin 29) := [4,5,9,12,18,22,27]
private noncomputable def box520 : List (Fin 29) := [2,5,9,12,20,22,28]
private noncomputable def box521 : List (Fin 29) := [2,6,9,13,19,22,27]
private noncomputable def box522 : List (Fin 29) := [3,5,7,12,18,24,28]
private noncomputable def box523 : List (Fin 29) := [1,6,9,12,19,25,28]
private noncomputable def box524 : List (Fin 29) := [2,6,8,16,18,25,26]
private noncomputable def box525 : List (Fin 29) := [2,6,10,15,19,22,25]
private noncomputable def box526 : List (Fin 29) := [2,4,7,15,18,25,28]
private noncomputable def box527 : List (Fin 29) := [5,6,10,12,18,20,26]
private noncomputable def box528 : List (Fin 29) := [3,6,10,12,17,20,28]
private noncomputable def box529 : List (Fin 29) := [2,5,10,16,18,20,28]
private noncomputable def box530 : List (Fin 29) := [3,6,8,10,18,24,28]
private noncomputable def box531 : List (Fin 29) := [3,5,7,11,19,25,28]
private noncomputable def box532 : List (Fin 29) := [3,6,8,11,16,25,28]
private noncomputable def box533 : List (Fin 29) := [5,8,10,12,18,19,25]
private noncomputable def box534 : List (Fin 29) := [2,5,9,16,18,24,26]
private noncomputable def box535 : List (Fin 29) := [3,5,9,13,18,22,27]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(2639,box18),(2813,box17),(841,box19),(261,box514),(29,box515),(58,box516),(5423,box513),(841,box517),(1566,box518),(29,box519),(145,box520),(2233,box521),(435,box522),(870,box523),(174,box524),(667,box525),(2610,box526),(841,box527),(812,box528),(116,box529),(87,box530),(580,box531),(290,box532),(261,box533),(58,box534),(1392,box535)] [] 6293
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box536 : List (Fin 29) := [3,4,9,15,18,21,27]
private noncomputable def box537 : List (Fin 29) := [1,8,10,14,17,21,28]
private noncomputable def box538 : List (Fin 29) := [1,7,9,16,17,22,28]
private noncomputable def box539 : List (Fin 29) := [4,6,9,13,18,21,25]
private noncomputable def box540 : List (Fin 29) := [2,6,9,16,19,22,25]
private noncomputable def box541 : List (Fin 29) := [2,4,8,14,19,23,27]
private noncomputable def box542 : List (Fin 29) := [2,5,8,15,17,22,28]
private noncomputable def box543 : List (Fin 29) := [4,8,11,13,16,20,24]
private noncomputable def box544 : List (Fin 29) := [1,8,11,13,20,22,26]
private noncomputable def box545 : List (Fin 29) := [1,3,8,17,20,24,28]
private noncomputable def box546 : List (Fin 29) := [2,8,11,13,18,20,26]
private noncomputable def box547 : List (Fin 29) := [1,3,11,16,20,22,28]
private noncomputable def box548 : List (Fin 29) := [3,6,8,14,18,20,27]
private noncomputable def box549 : List (Fin 29) := [1,6,9,17,19,22,27]
private noncomputable def box550 : List (Fin 29) := [3,6,9,12,16,22,27]
private noncomputable def box551 : List (Fin 29) := [1,6,12,14,18,22,27]
private noncomputable def box552 : List (Fin 29) := [5,7,11,13,16,18,25]
private noncomputable def box553 : List (Fin 29) := [2,5,8,12,18,23,28]
private noncomputable def box554 : List (Fin 29) := [2,4,11,12,18,22,28]
private noncomputable def box555 : List (Fin 29) := [4,7,10,12,17,20,25]
private noncomputable def box556 : List (Fin 29) := [1,7,11,14,17,21,28]
private noncomputable def box557 : List (Fin 29) := [3,6,9,12,19,21,26]
private noncomputable def box558 : List (Fin 29) := [1,5,9,12,20,24,28]
private noncomputable def box559 : List (Fin 29) := [5,8,11,13,15,19,24]
private noncomputable def box560 : List (Fin 29) := [2,6,8,15,18,23,26]
private noncomputable def box561 : List (Fin 29) := [1,5,11,15,20,23,26]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(348,box536),(29,box17),(1276,box537),(5104,box538),(18966,box18),(1537,box539),(8729,box540),(2117,box541),(4118,box542),(2349,box543),(1798,box544),(1827,box545),(1305,box546),(1131,box547),(1653,box548),(2755,box549),(3364,box550),(1450,box551),(11658,box19),(9976,box552),(4379,box553),(2204,box554),(10411,box555),(5162,box556),(3364,box557),(5452,box558),(2030,box559),(7801,box560),(4698,box561)] [] 30653
private theorem checked79 : leaf79.checkCount tally 6 376740 mask77 pos77 neg0 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq77 checked79
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box513 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box495 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box485 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box471 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box459 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box447 (by decide) ok69 ok68
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box313 (by decide) ok67 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box297 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box283 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box268 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box259 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg0 := SignCertificate.splitExcludes box248 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg0 := SignCertificate.splitExcludes box241 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg0 := SignCertificate.splitExcludes box222 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg0 := SignCertificate.splitExcludes box213 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box204 (by decide) ok35 ok34
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box45 (by decide) ok33 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box38 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box30 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box20 (by decide) ok3 ok2
private noncomputable def box562 : List (Fin 29) := [1,4,6,10,16,23,27]
private noncomputable def pos80 := box562 :: pos0
private noncomputable def neg80 := box562 :: seedNeg
private noncomputable def mask80 := fullMask 1 box562 ||| mask0
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box562 ||| a) eq0
private noncomputable def box563 : List (Fin 29) := [3,8,14,18,19,21,24]
private noncomputable def box564 : List (Fin 29) := [3,9,12,15,18,19,27]
private noncomputable def box565 : List (Fin 29) := [3,8,9,15,19,22,26]
private noncomputable def box566 : List (Fin 29) := [5,8,9,14,15,21,28]
private noncomputable def box567 : List (Fin 29) := [3,7,11,15,19,22,25]
private noncomputable def box568 : List (Fin 29) := [2,7,11,14,18,21,28]
private noncomputable def box569 : List (Fin 29) := [5,9,11,14,18,19,26]
private noncomputable def box570 : List (Fin 29) := [3,8,12,14,18,22,25]
private noncomputable def box571 : List (Fin 29) := [2,9,11,13,18,21,28]
private noncomputable def box572 : List (Fin 29) := [3,9,10,13,15,22,28]
private noncomputable def box573 : List (Fin 29) := [2,9,12,15,18,22,26]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(1885,box562),(145,box18),(841,box16),(377,box17),(29,box563),(58,box564),(319,box565),(29,box566),(435,box567),(261,box568),(290,box569),(87,box570),(58,box571),(145,box572),(232,box573)] [(145,box0)] 1218
private theorem checked81 : leaf81.checkCount tally 6 376740 mask0 pos0 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos0 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq0 checked81
private noncomputable def box574 : List (Fin 29) := [1,7,11,13,16,18,23]
private noncomputable def pos82 := box574 :: pos80
private noncomputable def neg82 := box574 :: seedNeg
private noncomputable def mask82 := fullMask 1 box574 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box574 ||| a) eq80
private noncomputable def box575 : List (Fin 29) := [3,5,6,17,23,25,28]
private noncomputable def box576 : List (Fin 29) := [4,5,9,16,19,22,27]
private noncomputable def box577 : List (Fin 29) := [4,5,8,15,19,22,28]
private noncomputable def box578 : List (Fin 29) := [5,6,9,17,21,22,25]
private noncomputable def box579 : List (Fin 29) := [4,6,9,14,20,22,26]
private noncomputable def box580 : List (Fin 29) := [2,5,10,15,17,25,28]
private noncomputable def box581 : List (Fin 29) := [2,5,9,16,18,24,28]
private noncomputable def box582 : List (Fin 29) := [2,4,9,17,19,25,28]
private noncomputable def box583 : List (Fin 29) := [2,5,8,14,19,26,28]
private noncomputable def box584 : List (Fin 29) := [4,6,8,16,19,24,26]
private noncomputable def box585 : List (Fin 29) := [5,6,8,12,19,22,28]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(29,box575),(377,box18),(551,box574),(29,box576),(29,box577),(29,box578),(232,box579),(174,box17),(29,box580),(58,box581),(58,box582),(116,box583),(29,box584),(87,box585)] [(145,box19)] 406
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box586 : List (Fin 29) := [3,5,6,9,11,17,28]
private noncomputable def pos84 := box586 :: pos82
private noncomputable def neg84 := box586 :: seedNeg
private noncomputable def mask84 := fullMask 1 box586 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box586 ||| a) eq82
private noncomputable def box587 : List (Fin 29) := [2,8,10,16,19,23,26]
private noncomputable def box588 : List (Fin 29) := [2,7,15,16,18,22,26]
private noncomputable def box589 : List (Fin 29) := [2,7,13,15,19,22,26]
private noncomputable def box590 : List (Fin 29) := [7,8,12,15,18,22,23]
private noncomputable def box591 : List (Fin 29) := [2,7,14,17,19,23,25]
private noncomputable def box592 : List (Fin 29) := [2,7,12,15,17,23,27]
private noncomputable def box593 : List (Fin 29) := [1,9,13,16,19,23,27]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(116,box18),(203,box586),(29,box587),(29,box588),(58,box589),(29,box590),(87,box17),(145,box16),(58,box591),(29,box592),(58,box593)] [] 203
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box594 : List (Fin 29) := [2,5,7,13,15,18,26]
private noncomputable def pos86 := box594 :: pos84
private noncomputable def neg86 := box594 :: seedNeg
private noncomputable def mask86 := fullMask 1 box594 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box594 ||| a) eq84
private noncomputable def box595 : List (Fin 29) := [4,8,11,12,19,23,25]
private noncomputable def box596 : List (Fin 29) := [1,6,11,17,20,23,28]
private noncomputable def box597 : List (Fin 29) := [4,8,9,11,17,22,28]
private noncomputable def box598 : List (Fin 29) := [4,6,10,18,21,23,24]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(174,box18),(58,box595),(290,box594),(87,box596),(145,box16),(58,box597),(29,box598)] [] 203
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box599 : List (Fin 29) := [0,4,9,15,18,24,28]
private noncomputable def pos88 := box599 :: pos86
private noncomputable def neg88 := box599 :: seedNeg
private noncomputable def mask88 := fullMask 1 box599 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box599 ||| a) eq86
private noncomputable def box600 : List (Fin 29) := [1,4,7,13,18,22,26]
private noncomputable def pos89 := box600 :: pos86
private noncomputable def neg89 := box600 :: neg88
private noncomputable def mask89 := fullMask 1 box600 ||| mask86
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box600 ||| a) eq86
private noncomputable def box601 : List (Fin 29) := [3,6,10,12,17,23,28]
private noncomputable def box602 : List (Fin 29) := [6,8,10,15,17,20,25]
private noncomputable def box603 : List (Fin 29) := [5,9,11,13,15,19,28]
private noncomputable def box604 : List (Fin 29) := [3,10,11,15,16,19,28]
private noncomputable def box605 : List (Fin 29) := [5,8,10,14,16,23,25]
private noncomputable def box606 : List (Fin 29) := [4,6,11,16,17,23,25]
private noncomputable def box607 : List (Fin 29) := [3,6,11,15,17,20,28]
private noncomputable def box608 : List (Fin 29) := [2,6,11,15,17,25,27]
private noncomputable def box609 : List (Fin 29) := [4,6,9,12,16,23,28]
private noncomputable def box610 : List (Fin 29) := [5,9,11,14,17,21,24]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(348,box18),(1044,box600),(145,box601),(406,box16),(116,box602),(87,box603),(29,box604),(203,box599),(87,box605),(29,box606),(87,box607),(174,box608),(58,box609),(58,box610)] [(145,box19),(203,box0)] 609
private theorem checked90 : leaf90.checkCount tally 6 376740 mask86 pos86 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos86 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq86 checked90
private noncomputable def box611 : List (Fin 29) := [4,7,8,11,13,18,23]
private noncomputable def pos91 := box611 :: pos89
private noncomputable def neg91 := box611 :: neg88
private noncomputable def mask91 := fullMask 1 box611 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box611 ||| a) eq89
private noncomputable def box612 : List (Fin 29) := [2,6,12,14,17,22,28]
private noncomputable def box613 : List (Fin 29) := [2,6,9,15,19,22,28]
private noncomputable def box614 : List (Fin 29) := [2,6,9,17,18,22,28]
private noncomputable def box615 : List (Fin 29) := [1,8,16,17,19,22,27]
private noncomputable def box616 : List (Fin 29) := [2,6,16,17,18,21,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(406,box18),(464,box611),(116,box612),(377,box17),(29,box16),(29,box613),(232,box614),(29,box615),(29,box616),(29,box599)] [(58,box0)] 406
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box617 : List (Fin 29) := [2,6,8,13,17,20,23]
private noncomputable def pos93 := box617 :: pos91
private noncomputable def neg93 := box617 :: neg88
private noncomputable def mask93 : Nat := unionDigits% 29 1 1 seedMask [0,4,13,15,19,23,26] [1,4,6,10,16,23,27] [1,7,11,13,16,18,23] [3,5,6,9,11,17,28] [2,5,7,13,15,18,26] [1,4,7,13,18,22,26] [4,7,8,11,13,18,23] [2,6,8,13,17,20,23]
private theorem cached93 : fullMask 1 box617 ||| mask91 = mask93 := by decide +kernel
private theorem eq93 : fullUnion 1 pos93 = mask93 := (congrArg (fun a => fullMask 1 box617 ||| a) eq91).trans cached93
private noncomputable def box618 : List (Fin 29) := [5,7,11,14,19,20,25]
private noncomputable def box619 : List (Fin 29) := [5,7,10,12,18,22,26]
private noncomputable def box620 : List (Fin 29) := [4,7,12,15,16,22,25]
private noncomputable def box621 : List (Fin 29) := [5,7,12,13,16,21,26]
private noncomputable def box622 : List (Fin 29) := [3,7,12,15,16,22,26]
private noncomputable def box623 : List (Fin 29) := [5,9,11,15,16,19,26]
private noncomputable def box624 : List (Fin 29) := [1,7,12,16,19,22,28]
private noncomputable def box625 : List (Fin 29) := [1,11,15,16,18,22,27]
private noncomputable def box626 : List (Fin 29) := [1,9,12,17,19,22,27]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(725,box18),(29,box618),(522,box619),(812,box617),(783,box599),(87,box620),(58,box621),(87,box622),(145,box623),(29,box624),(58,box625),(29,box626)] [] 812
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box627 : List (Fin 29) := [3,7,8,11,16,19,22]
private noncomputable def pos95 := box627 :: pos93
private noncomputable def neg95 := box627 :: neg88
private noncomputable def mask95 := fullMask 1 box627 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box627 ||| a) eq93
private noncomputable def box628 : List (Fin 29) := [2,6,14,16,17,25,26]
private noncomputable def box629 : List (Fin 29) := [1,6,12,17,21,23,27]
private noncomputable def box630 : List (Fin 29) := [2,5,12,17,20,23,26]
private noncomputable def box631 : List (Fin 29) := [2,9,10,13,17,24,27]
private noncomputable def box632 : List (Fin 29) := [2,6,13,15,19,21,27]
private noncomputable def box633 : List (Fin 29) := [2,6,10,13,18,23,28]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(29,box628),(58,box629),(87,box18),(232,box627),(116,box599),(29,box630),(145,box17),(29,box631),(29,box632),(87,box633)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box634 : List (Fin 29) := [0,4,7,12,19,24,28]
private noncomputable def pos97 := box634 :: pos95
private noncomputable def neg97 := box634 :: neg88
private noncomputable def mask97 := fullMask 1 box634 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box634 ||| a) eq95
private noncomputable def box635 : List (Fin 29) := [2,4,6,13,17,22,26]
private noncomputable def pos98 := box635 :: pos95
private noncomputable def neg98 := box635 :: neg97
private noncomputable def mask98 := fullMask 1 box635 ||| mask95
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box635 ||| a) eq95
private noncomputable def box636 : List (Fin 29) := [7,10,11,15,18,20,23]
private noncomputable def box637 : List (Fin 29) := [1,8,11,14,18,23,28]
private noncomputable def box638 : List (Fin 29) := [8,9,11,15,16,19,25]
private noncomputable def box639 : List (Fin 29) := [6,9,11,16,19,20,23]
private noncomputable def box640 : List (Fin 29) := [5,7,9,11,18,23,27]
private noncomputable def box641 : List (Fin 29) := [5,8,10,14,15,20,27]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(290,box18),(522,box635),(203,box16),(87,box599),(203,box634),(58,box636),(116,box637),(116,box638),(87,box639),(29,box640),(58,box641)] [(87,box0)] 406
private theorem checked99 : leaf99.checkCount tally 6 376740 mask95 pos95 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos95 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq95 checked99
private noncomputable def box642 : List (Fin 29) := [2,5,9,11,15,22,26]
private noncomputable def pos100 := box642 :: pos98
private noncomputable def neg100 := box642 :: neg97
private noncomputable def mask100 := fullMask 1 box642 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box642 ||| a) eq98
private noncomputable def box643 : List (Fin 29) := [3,8,12,14,17,19,27]
private noncomputable def box644 : List (Fin 29) := [7,8,13,16,17,20,23]
private noncomputable def box645 : List (Fin 29) := [1,6,13,17,19,23,27]
private noncomputable def box646 : List (Fin 29) := [3,7,12,14,17,23,25]
private noncomputable def box647 : List (Fin 29) := [3,7,14,17,18,20,25]
private noncomputable def box648 : List (Fin 29) := [3,6,14,17,18,21,25]
private noncomputable def box649 : List (Fin 29) := [3,6,10,14,18,21,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(116,box599),(290,box634),(464,box642),(319,box16),(29,box643),(58,box644),(87,box645),(29,box646),(29,box647),(29,box648),(232,box649)] [] 406
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box650 : List (Fin 29) := [1,2,6,14,17,26,27]
private noncomputable def pos102 := box650 :: pos100
private noncomputable def neg102 := box650 :: neg97
private noncomputable def mask102 := fullMask 1 box650 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box650 ||| a) eq100
private noncomputable def box651 : List (Fin 29) := [5,8,12,15,18,20,23]
private noncomputable def box652 : List (Fin 29) := [5,8,10,16,19,21,23]
private noncomputable def box653 : List (Fin 29) := [5,8,10,14,16,21,25]
private noncomputable def box654 : List (Fin 29) := [3,9,10,15,18,21,25]
private noncomputable def box655 : List (Fin 29) := [3,6,11,13,16,21,28]
private noncomputable def box656 : List (Fin 29) := [3,5,11,13,20,22,27]
private noncomputable def box657 : List (Fin 29) := [5,9,11,13,20,22,23]
private noncomputable def box658 : List (Fin 29) := [3,9,11,13,18,22,25]
private noncomputable def box659 : List (Fin 29) := [7,9,13,15,16,20,23]
private noncomputable def box660 : List (Fin 29) := [4,8,10,15,16,22,25]
private noncomputable def box661 : List (Fin 29) := [3,10,13,15,18,22,23]
private noncomputable def box662 : List (Fin 29) := [4,9,11,15,18,22,23]
private noncomputable def box663 : List (Fin 29) := [3,7,11,14,20,21,25]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(29,box18),(58,box651),(377,box634),(406,box650),(174,box652),(87,box653),(58,box654),(29,box655),(29,box656),(58,box657),(203,box658),(58,box16),(29,box659),(29,box660),(29,box661),(58,box662),(29,box663)] [(58,box0)] 406
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box664 : List (Fin 29) := [2,5,9,13,18,20,25]
private noncomputable def pos104 := box664 :: pos102
private noncomputable def neg104 := box664 :: neg97
private noncomputable def mask104 := fullMask 1 box664 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box664 ||| a) eq102
private noncomputable def box665 : List (Fin 29) := [1,8,11,15,17,22,28]
private noncomputable def box666 : List (Fin 29) := [1,8,12,16,17,21,28]
private noncomputable def box667 : List (Fin 29) := [1,6,11,15,22,23,27]
private noncomputable def box668 : List (Fin 29) := [1,6,12,17,19,23,27]
private noncomputable def box669 : List (Fin 29) := [3,8,9,16,17,22,26]
private noncomputable def box670 : List (Fin 29) := [6,8,13,15,16,21,23]
private noncomputable def box671 : List (Fin 29) := [5,8,11,16,17,21,23]
private noncomputable def box672 : List (Fin 29) := [3,8,10,14,16,23,26]
private noncomputable def box673 : List (Fin 29) := [1,8,11,15,19,23,27]
private noncomputable def box674 : List (Fin 29) := [3,7,11,15,16,22,26]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(203,box18),(406,box664),(58,box665),(58,box666),(290,box634),(87,box667),(58,box668),(29,box669),(58,box670),(87,box671),(116,box224),(58,box672),(58,box673),(116,box674)] [] 406
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box675 : List (Fin 29) := [5,6,9,13,15,20,23]
private noncomputable def pos106 := box675 :: pos104
private noncomputable def neg106 := box675 :: neg97
private noncomputable def mask106 := fullMask 1 box675 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box675 ||| a) eq104
private noncomputable def box676 : List (Fin 29) := [2,8,11,16,17,22,26]
private noncomputable def box677 : List (Fin 29) := [2,7,11,16,18,22,26]
private noncomputable def box678 : List (Fin 29) := [1,6,14,16,18,21,28]
private noncomputable def box679 : List (Fin 29) := [4,8,10,15,17,18,27]
private noncomputable def box680 : List (Fin 29) := [3,8,12,16,17,18,27]
private noncomputable def box681 : List (Fin 29) := [1,11,14,17,18,23,25]
private noncomputable def box682 : List (Fin 29) := [1,8,12,17,19,22,26]
private noncomputable def box683 : List (Fin 29) := [2,5,16,17,19,22,26]
private noncomputable def box684 : List (Fin 29) := [2,10,13,17,18,20,25]
private noncomputable def box685 : List (Fin 29) := [3,8,11,15,18,20,25]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(348,box18),(377,box675),(348,box634),(145,box676),(203,box677),(29,box678),(29,box679),(29,box680),(29,box599),(29,box681),(29,box682),(29,box683),(29,box684),(29,box685)] [] 406
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box686 : List (Fin 29) := [2,5,9,13,16,21,27]
private noncomputable def pos108 := box686 :: pos106
private noncomputable def neg108 := box686 :: neg97
private noncomputable def mask108 := fullMask 1 box686 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box686 ||| a) eq106
private noncomputable def box687 : List (Fin 29) := [3,6,11,14,18,23,25]
private noncomputable def box688 : List (Fin 29) := [3,6,10,15,18,23,25]
private noncomputable def box689 : List (Fin 29) := [5,8,10,15,17,19,25]
private noncomputable def box690 : List (Fin 29) := [1,6,11,17,20,23,26]
private noncomputable def box691 : List (Fin 29) := [1,8,10,14,18,21,28]
private noncomputable def box692 : List (Fin 29) := [1,8,11,15,20,22,26]
private noncomputable def box693 : List (Fin 29) := [3,7,13,15,17,20,25]
private noncomputable def box694 : List (Fin 29) := [1,10,14,15,17,22,26]
private noncomputable def box695 : List (Fin 29) := [3,8,10,14,18,21,25]
private noncomputable def box696 : List (Fin 29) := [3,8,11,17,18,22,23]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(29,box17),(174,box634),(29,box687),(58,box688),(29,box689),(203,box686),(87,box690),(29,box691),(58,box692),(29,box693),(29,box694),(58,box695),(29,box696)] [] 203
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box697 : List (Fin 29) := [3,5,6,13,20,23,25]
private noncomputable def pos110 := box697 :: pos108
private noncomputable def neg110 := box697 :: neg97
private noncomputable def mask110 : Nat := unionDigits% 29 1 1 mask93 [3,7,8,11,16,19,22] [2,4,6,13,17,22,26] [2,5,9,11,15,22,26] [1,2,6,14,17,26,27] [2,5,9,13,18,20,25] [5,6,9,13,15,20,23] [2,5,9,13,16,21,27] [3,5,6,13,20,23,25]
private theorem cached110 : fullMask 1 box697 ||| mask108 = mask110 := by decide +kernel
private theorem eq110 : fullUnion 1 pos110 = mask110 := (congrArg (fun a => fullMask 1 box697 ||| a) eq108).trans cached110
private noncomputable def box698 : List (Fin 29) := [6,9,11,13,15,17,27]
private noncomputable def box699 : List (Fin 29) := [5,8,11,14,16,22,23]
private noncomputable def box700 : List (Fin 29) := [3,5,11,15,17,22,26]
private noncomputable def box701 : List (Fin 29) := [2,9,12,16,18,22,23]
private noncomputable def box702 : List (Fin 29) := [1,8,10,16,17,23,27]
private noncomputable def box703 : List (Fin 29) := [1,9,10,15,18,22,27]
private noncomputable def box704 : List (Fin 29) := [4,9,10,15,16,18,26]
private noncomputable def box705 : List (Fin 29) := [6,8,11,14,16,17,26]
private noncomputable def box706 : List (Fin 29) := [3,8,10,14,16,20,26]
private noncomputable def box707 : List (Fin 29) := [5,7,10,14,16,18,27]
private noncomputable def box708 : List (Fin 29) := [2,9,11,15,16,21,26]
private noncomputable def box709 : List (Fin 29) := [2,8,11,14,17,21,26]
private noncomputable def box710 : List (Fin 29) := [2,9,14,16,17,20,24]
private noncomputable def box711 : List (Fin 29) := [2,6,11,15,16,20,28]
private noncomputable def box712 : List (Fin 29) := [2,6,8,15,17,22,28]
private noncomputable def box713 : List (Fin 29) := [1,7,11,16,18,22,27]
private noncomputable def box714 : List (Fin 29) := [1,5,14,16,19,22,27]
private noncomputable def box715 : List (Fin 29) := [1,6,13,16,19,21,27]
private noncomputable def box716 : List (Fin 29) := [1,5,12,16,18,21,28]
private noncomputable def box717 : List (Fin 29) := [1,9,13,16,17,21,26]
private noncomputable def box718 : List (Fin 29) := [2,8,11,15,17,22,25]
private noncomputable def box719 : List (Fin 29) := [6,9,11,16,17,19,22]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(1044,box599),(3132,box16),(100746,box634),(10585,box18),(464,box698),(1421,box699),(94453,box697),(551,box700),(11658,box701),(7975,box702),(67251,box703),(13717,box704),(5133,box705),(9918,box706),(6061,box707),(7917,box708),(68237,box709),(3132,box710),(4872,box711),(1769,box712),(8700,box713),(5945,box714),(8526,box715),(7076,box716),(10034,box717),(17922,box718),(290,box719)] [] 115507
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box720 : List (Fin 29) := [1,9,13,16,19,22,23]
private noncomputable def box721 : List (Fin 29) := [2,9,11,13,17,19,27]
private noncomputable def box722 : List (Fin 29) := [5,7,8,13,17,20,27]
private noncomputable def box723 : List (Fin 29) := [2,6,10,15,17,23,26]
private noncomputable def box724 : List (Fin 29) := [3,6,9,15,18,23,25]
private noncomputable def box725 : List (Fin 29) := [3,5,10,15,18,23,25]
private noncomputable def box726 : List (Fin 29) := [2,9,10,15,18,20,25]
private noncomputable def box727 : List (Fin 29) := [4,6,10,15,20,22,23]
private noncomputable def box728 : List (Fin 29) := [2,6,11,14,17,22,26]
private noncomputable def box729 : List (Fin 29) := [1,6,9,14,18,22,28]
private noncomputable def box730 : List (Fin 29) := [5,6,9,13,18,21,26]
private noncomputable def box731 : List (Fin 29) := [3,7,11,13,16,20,26]
private noncomputable def box732 : List (Fin 29) := [3,8,12,15,18,20,22]
private noncomputable def box733 : List (Fin 29) := [3,8,10,13,16,20,26]
private noncomputable def box734 : List (Fin 29) := [2,8,12,16,18,20,23]
private noncomputable def box735 : List (Fin 29) := [1,5,9,16,21,23,27]
private noncomputable def box736 : List (Fin 29) := [3,8,11,15,17,20,23]
private noncomputable def box737 : List (Fin 29) := [2,8,10,15,17,21,25]
private noncomputable def box738 : List (Fin 29) := [1,6,10,17,18,22,27]
private noncomputable def box739 : List (Fin 29) := [6,8,11,13,15,18,25]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(696,box720),(6612,box721),(4843,box722),(29,box723),(928,box724),(15660,box725),(6496,box726),(1305,box727),(6293,box16),(8758,box18),(4466,box17),(45791,box634),(32567,box728),(5771,box729),(696,box730),(928,box731),(10237,box732),(12876,box733),(406,box734),(30363,box735),(2175,box736),(5452,box737),(986,box738),(9280,box739)] [] 51562
private theorem checked112 : leaf112.checkCount tally 6 376740 mask110 pos110 neg97 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq110 checked112
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 neg97 := SignCertificate.splitExcludes box697 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 neg97 := SignCertificate.splitExcludes box686 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 neg97 := SignCertificate.splitExcludes box675 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 neg97 := SignCertificate.splitExcludes box664 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 neg97 := SignCertificate.splitExcludes box650 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 neg97 := SignCertificate.splitExcludes box642 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.splitExcludes box635 (by decide) ok100 ok99
private noncomputable def box740 : List (Fin 29) := [2,7,10,13,16,19,22]
private noncomputable def pos113 := box740 :: pos97
private noncomputable def neg113 := box740 :: neg88
private noncomputable def mask113 := fullMask 1 box740 ||| mask97
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box740 ||| a) eq97
private noncomputable def box741 : List (Fin 29) := [5,6,11,12,18,22,26]
private noncomputable def box742 : List (Fin 29) := [5,6,8,17,20,23,25]
private noncomputable def box743 : List (Fin 29) := [4,6,8,12,20,23,27]
private noncomputable def box744 : List (Fin 29) := [4,6,8,15,17,23,27]
private noncomputable def box745 : List (Fin 29) := [3,5,9,15,21,23,26]
private noncomputable def box746 : List (Fin 29) := [3,6,8,11,17,26,28]
private noncomputable def box747 : List (Fin 29) := [3,6,9,11,18,23,28]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(116,box18),(203,box740),(145,box599),(29,box741),(29,box742),(29,box743),(58,box744),(58,box16),(87,box17),(29,box745),(29,box746),(29,box747)] [] 203
private theorem checked114 : leaf114.checkCount tally 6 376740 mask97 pos97 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos97 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq97 checked114
private noncomputable def box748 : List (Fin 29) := [1,3,7,11,17,21,28]
private noncomputable def pos115 := box748 :: pos113
private noncomputable def neg115 := box748 :: neg88
private noncomputable def mask115 := fullMask 1 box748 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box748 ||| a) eq113
private noncomputable def box749 : List (Fin 29) := [2,6,9,16,18,23,27]
private noncomputable def box750 : List (Fin 29) := [3,5,10,14,18,22,27]
private noncomputable def box751 : List (Fin 29) := [6,8,12,13,17,21,24]
private noncomputable def box752 : List (Fin 29) := [2,8,11,14,19,24,25]
private noncomputable def box753 : List (Fin 29) := [2,9,12,14,18,23,25]
private noncomputable def box754 : List (Fin 29) := [2,8,12,15,19,22,25]
private noncomputable def box755 : List (Fin 29) := [2,8,13,15,17,24,25]
private noncomputable def box756 : List (Fin 29) := [6,8,12,15,16,19,25]
private noncomputable def box757 : List (Fin 29) := [6,9,12,14,16,20,24]
private noncomputable def box758 : List (Fin 29) := [5,6,9,15,19,22,25]
private noncomputable def box759 : List (Fin 29) := [4,6,10,13,19,23,25]
private noncomputable def box760 : List (Fin 29) := [5,9,12,15,16,20,24]
private noncomputable def box761 : List (Fin 29) := [5,7,9,13,15,23,27]
private noncomputable def box762 : List (Fin 29) := [5,10,11,13,15,19,27]
private noncomputable def box763 : List (Fin 29) := [5,8,10,15,17,19,26]
private noncomputable def box764 : List (Fin 29) := [5,8,10,13,15,22,26]
private noncomputable def box765 : List (Fin 29) := [5,9,10,13,16,20,26]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(10817,box749),(2175,box750),(4031,box18),(638,box751),(18850,box748),(29,box752),(986,box753),(7018,box754),(232,box755),(1015,box756),(29,box757),(3219,box16),(232,box599),(11832,box17),(1160,box758),(5423,box759),(2059,box760),(1856,box761),(203,box762),(4234,box763),(1073,box764),(1943,box765)] [] 19082
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box766 : List (Fin 29) := [1,6,9,12,18,20,25]
private noncomputable def pos117 := box766 :: pos115
private noncomputable def neg117 := box766 :: neg88
private noncomputable def mask117 := fullMask 1 box766 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box766 ||| a) eq115
private noncomputable def box767 : List (Fin 29) := [5,8,11,14,19,22,23]
private noncomputable def box768 : List (Fin 29) := [4,5,11,14,16,22,27]
private noncomputable def box769 : List (Fin 29) := [3,5,11,16,17,23,26]
private noncomputable def box770 : List (Fin 29) := [4,7,8,15,17,23,26]
private noncomputable def box771 : List (Fin 29) := [2,7,12,13,17,23,27]
private noncomputable def box772 : List (Fin 29) := [2,8,11,14,15,22,28]
private noncomputable def box773 : List (Fin 29) := [2,7,8,16,17,23,28]
private noncomputable def box774 : List (Fin 29) := [2,5,14,15,21,22,26]
private noncomputable def box775 : List (Fin 29) := [3,5,7,15,19,23,28]
private noncomputable def box776 : List (Fin 29) := [4,5,8,15,19,22,27]
private noncomputable def box777 : List (Fin 29) := [4,6,8,13,17,22,28]
private noncomputable def box778 : List (Fin 29) := [4,7,8,13,16,22,28]
private noncomputable def box779 : List (Fin 29) := [5,8,13,15,17,21,23]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(5539,box18),(13833,box766),(638,box767),(812,box768),(4785,box769),(232,box770),(3944,box599),(551,box324),(1189,box771),(1508,box772),(2639,box773),(986,box774),(29,box775),(2262,box776),(116,box777),(2117,box778),(870,box17),(841,box779)] [] 10353
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box780 : List (Fin 29) := [1,5,6,10,19,23,27]
private noncomputable def pos119 := box780 :: pos117
private noncomputable def neg119 := box780 :: neg88
private noncomputable def mask119 := fullMask 1 box780 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box780 ||| a) eq117
private noncomputable def box781 : List (Fin 29) := [4,7,10,13,17,21,26]
private noncomputable def box782 : List (Fin 29) := [3,7,11,15,18,21,25]
private noncomputable def box783 : List (Fin 29) := [2,8,9,16,20,22,26]
private noncomputable def box784 : List (Fin 29) := [2,8,12,15,18,22,25]
private noncomputable def box785 : List (Fin 29) := [2,8,11,14,17,20,28]
private noncomputable def box786 : List (Fin 29) := [3,9,11,15,17,22,24]
private noncomputable def box787 : List (Fin 29) := [3,7,12,14,17,22,25]
private noncomputable def box788 : List (Fin 29) := [2,7,11,13,16,22,28]
private noncomputable def box789 : List (Fin 29) := [3,9,13,14,16,21,25]
private noncomputable def box790 : List (Fin 29) := [2,7,12,13,17,21,28]
private noncomputable def box791 : List (Fin 29) := [2,8,13,16,18,20,26]
private noncomputable def box792 : List (Fin 29) := [3,8,11,14,16,21,26]
private noncomputable def box793 : List (Fin 29) := [3,8,10,13,17,22,26]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(435,box780),(58,box781),(58,box782),(58,box783),(87,box16),(58,box784),(29,box785),(58,box786),(232,box599),(116,box787),(116,box17),(87,box788),(87,box789),(58,box790),(87,box791),(58,box792),(29,box793)] [(29,box4)] 406
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box794 : List (Fin 29) := [1,3,6,15,19,23,26]
private noncomputable def pos121 := box794 :: pos119
private noncomputable def neg121 := box794 :: neg88
private noncomputable def mask121 := fullMask 1 box794 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box794 ||| a) eq119
private noncomputable def box795 : List (Fin 29) := [2,8,9,12,17,23,28]
private noncomputable def box796 : List (Fin 29) := [4,10,11,12,14,20,28]
private noncomputable def box797 : List (Fin 29) := [2,8,10,14,18,20,28]
private noncomputable def box798 : List (Fin 29) := [5,9,11,14,16,19,25]
private noncomputable def box799 : List (Fin 29) := [4,8,11,14,17,20,25]
private noncomputable def box800 : List (Fin 29) := [5,8,11,14,17,20,24]
private noncomputable def box801 : List (Fin 29) := [5,9,10,13,17,20,25]
private noncomputable def box802 : List (Fin 29) := [2,9,12,13,16,22,27]
private noncomputable def box803 : List (Fin 29) := [2,8,11,13,18,20,28]
private noncomputable def box804 : List (Fin 29) := [4,7,10,13,14,21,28]
private noncomputable def box805 : List (Fin 29) := [2,7,11,13,17,23,27]
private noncomputable def box806 : List (Fin 29) := [2,6,11,14,17,21,28]
private noncomputable def box807 : List (Fin 29) := [5,8,11,13,17,18,27]
private noncomputable def box808 : List (Fin 29) := [5,10,11,12,17,22,24]
private noncomputable def box809 : List (Fin 29) := [4,5,10,14,18,22,26]
private noncomputable def box810 : List (Fin 29) := [5,7,9,13,18,22,25]
private noncomputable def box811 : List (Fin 29) := [2,5,11,13,19,22,28]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(3770,box18),(12267,box794),(145,box795),(3451,box599),(87,box796),(87,box797),(232,box798),(87,box799),(58,box800),(2059,box801),(1769,box802),(928,box803),(5278,box16),(2001,box804),(1044,box805),(1885,box806),(2958,box807),(1305,box808),(957,box17),(232,box809),(145,box451),(1740,box810),(957,box811)] [(3915,box19)] 9541
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box812 : List (Fin 29) := [2,5,7,11,17,22,26]
private noncomputable def pos123 := box812 :: pos121
private noncomputable def neg123 := box812 :: neg88
private noncomputable def mask123 : Nat := unionDigits% 29 1 1 mask93 [3,7,8,11,16,19,22] [0,4,7,12,19,24,28] [2,7,10,13,16,19,22] [1,3,7,11,17,21,28] [1,6,9,12,18,20,25] [1,5,6,10,19,23,27] [1,3,6,15,19,23,26] [2,5,7,11,17,22,26]
private theorem cached123 : fullMask 1 box812 ||| mask121 = mask123 := by decide +kernel
private theorem eq123 : fullUnion 1 pos123 = mask123 := (congrArg (fun a => fullMask 1 box812 ||| a) eq121).trans cached123
private noncomputable def box813 : List (Fin 29) := [4,7,10,13,16,20,27]
private noncomputable def box814 : List (Fin 29) := [4,10,14,16,18,19,23]
private noncomputable def box815 : List (Fin 29) := [6,9,12,13,19,20,23]
private noncomputable def box816 : List (Fin 29) := [1,6,12,14,19,23,28]
private noncomputable def box817 : List (Fin 29) := [3,6,12,15,16,19,28]
private noncomputable def box818 : List (Fin 29) := [5,10,13,14,15,19,25]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(116,box18),(29,box813),(145,box599),(261,box812),(29,box814),(58,box815),(116,box16),(29,box816),(29,box817),(29,box818)] [] 203
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box819 : List (Fin 29) := [5,7,9,11,16,17,22]
private noncomputable def pos125 := box819 :: pos123
private noncomputable def neg125 := box819 :: neg88
private noncomputable def mask125 := fullMask 1 box819 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box819 ||| a) eq123
private noncomputable def box820 : List (Fin 29) := [2,5,13,18,19,23,25]
private noncomputable def box821 : List (Fin 29) := [2,6,12,16,19,21,26]
private noncomputable def box822 : List (Fin 29) := [2,6,8,15,19,22,28]
private noncomputable def box823 : List (Fin 29) := [2,6,13,15,17,23,26]
private noncomputable def box824 : List (Fin 29) := [2,3,12,18,19,25,27]
private noncomputable def box825 : List (Fin 29) := [3,6,8,13,19,23,27]
private noncomputable def box826 : List (Fin 29) := [1,4,13,18,19,23,28]
private noncomputable def box827 : List (Fin 29) := [3,6,11,13,18,19,28]
private noncomputable def box828 : List (Fin 29) := [1,8,11,13,18,23,28]
private noncomputable def box829 : List (Fin 29) := [1,8,13,18,19,21,26]
private noncomputable def box830 : List (Fin 29) := [2,5,8,13,19,25,28]
private noncomputable def box831 : List (Fin 29) := [2,3,8,16,21,25,28]
private noncomputable def box832 : List (Fin 29) := [2,4,12,17,18,23,27]
private noncomputable def box833 : List (Fin 29) := [1,6,12,17,20,23,26]
private noncomputable def box834 : List (Fin 29) := [2,8,10,13,18,20,28]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(2900,box18),(3567,box819),(2465,box17),(116,box820),(29,box821),(986,box822),(551,box823),(29,box824),(348,box825),(812,box826),(29,box827),(58,box828),(116,box829),(261,box16),(986,box830),(145,box831),(174,box832),(290,box833),(435,box834)] [] 3451
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box835 : List (Fin 29) := [3,5,7,9,15,18,28]
private noncomputable def pos127 := box835 :: pos125
private noncomputable def neg127 := box835 :: neg88
private noncomputable def mask127 := fullMask 1 box835 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box835 ||| a) eq125
private noncomputable def box836 : List (Fin 29) := [4,10,11,14,16,20,24]
private noncomputable def box837 : List (Fin 29) := [1,8,12,17,20,22,25]
private noncomputable def box838 : List (Fin 29) := [1,6,11,16,22,23,26]
private noncomputable def box839 : List (Fin 29) := [1,10,11,17,20,22,25]
private noncomputable def box840 : List (Fin 29) := [2,8,11,13,19,20,27]
private noncomputable def box841 : List (Fin 29) := [2,8,12,13,19,23,25]
private noncomputable def box842 : List (Fin 29) := [2,9,11,13,19,21,26]
private noncomputable def box843 : List (Fin 29) := [2,6,10,13,18,23,27]
private noncomputable def box844 : List (Fin 29) := [2,8,11,14,19,22,25]
private noncomputable def box845 : List (Fin 29) := [2,6,11,16,17,21,27]
private noncomputable def box846 : List (Fin 29) := [1,6,13,17,19,23,26]
private noncomputable def box847 : List (Fin 29) := [1,8,15,16,19,22,25]
private noncomputable def box848 : List (Fin 29) := [2,6,13,17,19,23,24]
private noncomputable def box849 : List (Fin 29) := [4,8,10,16,17,19,25]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(116,box836),(1218,box835),(493,box837),(667,box18),(377,box17),(406,box838),(29,box839),(174,box16),(29,box840),(348,box841),(203,box842),(174,box843),(58,box844),(348,box845),(232,box846),(58,box847),(58,box848),(58,box849)] [] 1218
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box850 : List (Fin 29) := [2,5,8,17,19,20,23]
private noncomputable def pos129 := box850 :: pos127
private noncomputable def neg129 := box850 :: neg88
private noncomputable def mask129 := fullMask 1 box850 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box850 ||| a) eq127
private noncomputable def box851 : List (Fin 29) := [6,7,10,12,16,22,25]
private noncomputable def box852 : List (Fin 29) := [4,7,11,12,16,21,26]
private noncomputable def box853 : List (Fin 29) := [5,7,10,12,15,22,26]
private noncomputable def box854 : List (Fin 29) := [3,6,11,13,15,22,27]
private noncomputable def box855 : List (Fin 29) := [3,7,11,13,16,22,26]
private noncomputable def box856 : List (Fin 29) := [1,7,11,14,17,22,28]
private noncomputable def box857 : List (Fin 29) := [1,9,12,13,16,25,27]
private noncomputable def box858 : List (Fin 29) := [1,6,10,13,16,26,28]
private noncomputable def box859 : List (Fin 29) := [5,7,9,12,18,22,25]
private noncomputable def box860 : List (Fin 29) := [7,9,11,13,16,18,25]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(116,box599),(58,box17),(116,box18),(203,box850),(29,box851),(29,box852),(29,box853),(58,box854),(29,box855),(29,box856),(29,box857),(58,box858),(29,box859),(29,box860)] [] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box861 : List (Fin 29) := [1,5,11,15,19,21,25]
private noncomputable def pos131 := box861 :: pos129
private noncomputable def neg131 := box861 :: neg88
private noncomputable def mask131 := fullMask 1 box861 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box861 ||| a) eq129
private noncomputable def box862 : List (Fin 29) := [1,5,10,15,20,22,28]
private noncomputable def box863 : List (Fin 29) := [3,6,8,15,17,20,28]
private noncomputable def box864 : List (Fin 29) := [3,6,8,14,18,20,28]
private noncomputable def box865 : List (Fin 29) := [3,8,10,13,17,20,26]
private noncomputable def box866 : List (Fin 29) := [3,7,8,13,18,20,28]
private noncomputable def box867 : List (Fin 29) := [2,6,11,13,17,22,27]
private noncomputable def box868 : List (Fin 29) := [2,7,8,14,17,22,28]
private noncomputable def box869 : List (Fin 29) := [2,7,10,13,18,23,26]
private noncomputable def box870 : List (Fin 29) := [4,8,10,14,17,20,24]
private noncomputable def box871 : List (Fin 29) := [3,6,10,14,16,20,27]
private noncomputable def box872 : List (Fin 29) := [2,6,9,14,17,23,27]
private noncomputable def box873 : List (Fin 29) := [3,7,9,12,16,22,27]
private noncomputable def box874 : List (Fin 29) := [4,6,8,13,16,22,27]
private noncomputable def box875 : List (Fin 29) := [2,7,8,13,20,23,27]
private noncomputable def box876 : List (Fin 29) := [7,9,10,13,17,20,23]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(29,box862),(783,box861),(348,box599),(116,box18),(58,box863),(29,box864),(58,box865),(29,box866),(29,box867),(29,box868),(435,box869),(58,box870),(58,box871),(232,box872),(174,box873),(290,box516),(116,box874),(58,box16),(290,box17),(87,box875),(58,box876)] [] 812
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box877 : List (Fin 29) := [2,7,8,12,18,23,25]
private noncomputable def pos133 := box877 :: pos131
private noncomputable def neg133 := box877 :: neg88
private noncomputable def mask133 := fullMask 1 box877 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box877 ||| a) eq131
private noncomputable def box878 : List (Fin 29) := [4,9,11,14,15,21,23]
private noncomputable def box879 : List (Fin 29) := [3,5,10,14,16,21,27]
private noncomputable def box880 : List (Fin 29) := [4,6,10,13,17,19,26]
private noncomputable def box881 : List (Fin 29) := [5,6,9,13,16,22,25]
private noncomputable def box882 : List (Fin 29) := [4,6,9,13,17,20,26]
private noncomputable def box883 : List (Fin 29) := [1,8,11,15,16,20,28]
private noncomputable def box884 : List (Fin 29) := [2,6,11,13,16,20,28]
private noncomputable def box885 : List (Fin 29) := [1,6,11,14,17,22,28]
private noncomputable def box886 : List (Fin 29) := [1,5,11,16,20,21,28]
private noncomputable def box887 : List (Fin 29) := [3,5,11,13,17,22,26]
private noncomputable def box888 : List (Fin 29) := [5,9,11,13,17,20,22]
private noncomputable def box889 : List (Fin 29) := [1,5,13,17,19,22,27]
private noncomputable def box890 : List (Fin 29) := [3,6,9,14,19,20,26]
private noncomputable def box891 : List (Fin 29) := [2,6,9,16,19,22,26]
private noncomputable def box892 : List (Fin 29) := [1,7,14,16,19,21,26]
private noncomputable def box893 : List (Fin 29) := [1,7,10,15,16,22,28]
private noncomputable def box894 : List (Fin 29) := [1,6,10,15,19,23,27]
private noncomputable def box895 : List (Fin 29) := [3,5,11,14,16,22,26]
private noncomputable def box896 : List (Fin 29) := [1,6,11,16,19,22,27]
private noncomputable def box897 : List (Fin 29) := [3,5,9,15,20,22,25]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(145,box599),(29,box878),(58,box879),(348,box877),(87,box880),(29,box881),(87,box882),(58,box883),(29,box884),(58,box885),(58,box17),(203,box18),(87,box886),(58,box887),(29,box888),(87,box889),(29,box890),(29,box891),(29,box892),(29,box893),(29,box894),(29,box895),(29,box896),(29,box897)] [] 406
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box898 : List (Fin 29) := [1,7,12,17,18,23,25]
private noncomputable def box899 : List (Fin 29) := [1,7,12,14,20,23,25]
private noncomputable def box900 : List (Fin 29) := [2,7,9,14,16,21,27]
private noncomputable def box901 : List (Fin 29) := [6,8,9,11,13,21,26]
private noncomputable def box902 : List (Fin 29) := [4,6,11,17,18,20,22]
private noncomputable def box903 : List (Fin 29) := [1,5,10,15,19,21,28]
private noncomputable def box904 : List (Fin 29) := [1,2,8,18,19,26,28]
private noncomputable def box905 : List (Fin 29) := [2,5,9,15,17,25,26]
private noncomputable def box906 : List (Fin 29) := [4,5,9,15,18,20,25]
private noncomputable def box907 : List (Fin 29) := [3,5,11,16,19,22,23]
private noncomputable def box908 : List (Fin 29) := [2,3,6,11,23,25,28]
private noncomputable def box909 : List (Fin 29) := [3,6,11,15,18,21,23]
private noncomputable def box910 : List (Fin 29) := [3,5,7,15,21,23,25]
private noncomputable def box911 : List (Fin 29) := [3,5,7,11,20,23,27]
private noncomputable def box912 : List (Fin 29) := [2,5,11,13,18,19,28]
private noncomputable def box913 : List (Fin 29) := [5,7,11,13,15,19,24]
private noncomputable def box914 : List (Fin 29) := [2,8,13,15,17,19,24]
private noncomputable def box915 : List (Fin 29) := [2,6,10,13,15,22,27]
private noncomputable def box916 : List (Fin 29) := [1,8,10,13,17,19,28]
private noncomputable def box917 : List (Fin 29) := [4,6,8,12,16,22,26]
private noncomputable def box918 : List (Fin 29) := [5,6,9,12,16,21,25]
private noncomputable def box919 : List (Fin 29) := [3,7,9,13,16,22,25]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(11919,box898),(3625,box899),(12238,box900),(5307,box901),(7714,box902),(5278,box903),(8004,box904),(7511,box905),(10266,box599),(2842,box906),(16008,box17),(9599,box907),(4930,box908),(3973,box909),(1740,box910),(13195,box18),(9280,box911),(348,box912),(3915,box913),(1682,box914),(10353,box915),(16240,box916),(5597,box16),(8236,box917),(4553,box918),(2349,box919)] [] 45066
private theorem checked135 : leaf135.checkCount tally 6 376740 mask133 pos133 neg88 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq133 checked135
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg88 := SignCertificate.splitExcludes box877 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg88 := SignCertificate.splitExcludes box861 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg88 := SignCertificate.splitExcludes box850 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg88 := SignCertificate.splitExcludes box835 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg88 := SignCertificate.splitExcludes box819 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg88 := SignCertificate.splitExcludes box812 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg88 := SignCertificate.splitExcludes box794 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg88 := SignCertificate.splitExcludes box780 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg88 := SignCertificate.splitExcludes box766 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg88 := SignCertificate.splitExcludes box748 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos97 neg88 := SignCertificate.splitExcludes box740 (by decide) ok115 ok114
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg88 := SignCertificate.splitExcludes box634 (by decide) ok113 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg88 := SignCertificate.splitExcludes box627 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg88 := SignCertificate.splitExcludes box617 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg88 := SignCertificate.splitExcludes box611 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.splitExcludes box600 (by decide) ok91 ok90
private noncomputable def box920 : List (Fin 29) := [2,4,6,10,15,19,28]
private noncomputable def pos136 := box920 :: pos88
private noncomputable def neg136 := box920 :: seedNeg
private noncomputable def mask136 := fullMask 1 box920 ||| mask88
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box920 ||| a) eq88
private noncomputable def box921 : List (Fin 29) := [5,7,9,13,17,22,26]
private noncomputable def box922 : List (Fin 29) := [3,7,9,15,17,23,26]
private noncomputable def box923 : List (Fin 29) := [7,9,12,14,17,18,26]
private noncomputable def box924 : List (Fin 29) := [1,9,13,15,18,24,27]
private noncomputable def box925 : List (Fin 29) := [5,7,13,16,18,22,23]
private noncomputable def box926 : List (Fin 29) := [4,5,11,14,18,23,26]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(406,box920),(319,box18),(406,box16),(232,box921),(87,box922),(29,box923),(87,box924),(58,box925),(58,box926)] [] 406
private theorem checked137 : leaf137.checkCount tally 6 376740 mask88 pos88 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos88 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq88 checked137
private noncomputable def pos138 := box600 :: pos136
private noncomputable def neg138 := box600 :: seedNeg
private noncomputable def mask138 : Nat := unionDigits% 29 1 1 seedMask [0,4,13,15,19,23,26] [1,4,6,10,16,23,27] [1,7,11,13,16,18,23] [3,5,6,9,11,17,28] [2,5,7,13,15,18,26] [0,4,9,15,18,24,28] [2,4,6,10,15,19,28] [1,4,7,13,18,22,26]
private theorem cached138 : fullMask 1 box600 ||| mask136 = mask138 := by decide +kernel
private theorem eq138 : fullUnion 1 pos138 = mask138 := (congrArg (fun a => fullMask 1 box600 ||| a) eq136).trans cached138
private noncomputable def box927 : List (Fin 29) := [4,9,10,15,17,20,25]
private noncomputable def box928 : List (Fin 29) := [5,8,11,16,17,19,25]
private noncomputable def box929 : List (Fin 29) := [5,6,11,12,17,20,28]
private noncomputable def box930 : List (Fin 29) := [5,8,9,11,15,23,28]
private noncomputable def box931 : List (Fin 29) := [4,6,9,12,15,25,28]
private noncomputable def box932 : List (Fin 29) := [4,6,10,15,17,23,25]
private noncomputable def box933 : List (Fin 29) := [2,6,11,13,16,25,28]
private noncomputable def box934 : List (Fin 29) := [4,6,9,14,17,20,28]
private noncomputable def box935 : List (Fin 29) := [2,6,9,12,19,25,28]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(29,box927),(203,box18),(319,box600),(116,box16),(58,box928),(29,box929),(29,box930),(29,box931),(29,box932),(29,box933),(29,box253),(29,box934),(29,box935)] [(116,box0)] 203
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box936 : List (Fin 29) := [1,3,7,9,18,23,28]
private noncomputable def pos140 := box936 :: pos138
private noncomputable def neg140 := box936 :: seedNeg
private noncomputable def mask140 := fullMask 1 box936 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box936 ||| a) eq138
private noncomputable def box937 : List (Fin 29) := [5,6,12,16,17,22,24]
private noncomputable def box938 : List (Fin 29) := [5,6,12,14,17,21,25]
private noncomputable def box939 : List (Fin 29) := [2,8,12,16,18,22,25]
private noncomputable def box940 : List (Fin 29) := [5,8,11,15,17,19,25]
private noncomputable def box941 : List (Fin 29) := [2,6,11,16,19,21,27]
private noncomputable def box942 : List (Fin 29) := [2,8,11,15,17,21,27]
private noncomputable def box943 : List (Fin 29) := [4,6,10,13,17,21,27]
private noncomputable def box944 : List (Fin 29) := [2,9,11,15,19,22,25]
private noncomputable def box945 : List (Fin 29) := [5,6,10,13,16,21,27]
private noncomputable def box946 : List (Fin 29) := [2,8,10,15,19,22,26]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(203,box936),(174,box17),(29,box937),(29,box938),(29,box939),(58,box940),(29,box16),(29,box941),(58,box942),(29,box943),(58,box944),(87,box945),(29,box946)] [] 203
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box947 : List (Fin 29) := [2,7,9,13,16,19,22]
private noncomputable def pos142 := box947 :: pos140
private noncomputable def neg142 := box947 :: seedNeg
private noncomputable def mask142 := fullMask 1 box947 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box947 ||| a) eq140
private noncomputable def box948 : List (Fin 29) := [5,6,8,11,16,25,28]
private noncomputable def box949 : List (Fin 29) := [4,6,8,12,18,22,28]
private noncomputable def box950 : List (Fin 29) := [1,6,8,17,20,26,28]
private noncomputable def box951 : List (Fin 29) := [4,6,11,12,17,23,26]
private noncomputable def box952 : List (Fin 29) := [3,5,8,15,18,23,28]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(203,box18),(261,box947),(29,box948),(29,box949),(29,box950),(58,box951),(116,box17),(58,box54),(58,box952)] [] 203
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box953 : List (Fin 29) := [1,2,5,11,19,24,28]
private noncomputable def pos144 := box953 :: pos142
private noncomputable def neg144 := box953 :: seedNeg
private noncomputable def mask144 := fullMask 1 box953 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box953 ||| a) eq142
private noncomputable def box954 : List (Fin 29) := [4,6,9,14,17,22,26]
private noncomputable def box955 : List (Fin 29) := [3,8,9,14,17,22,26]
private noncomputable def box956 : List (Fin 29) := [4,7,9,14,16,22,26]
private noncomputable def box957 : List (Fin 29) := [4,7,13,16,17,18,27]
private noncomputable def box958 : List (Fin 29) := [6,9,10,13,17,18,27]
private noncomputable def box959 : List (Fin 29) := [5,7,13,14,18,22,23]
private noncomputable def box960 : List (Fin 29) := [4,10,13,15,17,20,23]
private noncomputable def box961 : List (Fin 29) := [3,7,11,14,18,20,26]
private noncomputable def box962 : List (Fin 29) := [3,6,10,12,17,23,27]
private noncomputable def box963 : List (Fin 29) := [4,6,10,13,15,23,27]
private noncomputable def box964 : List (Fin 29) := [4,7,9,13,18,21,26]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(87,box18),(29,box651),(203,box953),(29,box954),(58,box955),(58,box956),(29,box957),(29,box958),(58,box959),(29,box960),(29,box961),(116,box16),(29,box962),(29,box963),(29,box964)] [] 203
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box965 : List (Fin 29) := [1,5,11,15,17,19,24]
private noncomputable def pos146 := box965 :: pos144
private noncomputable def neg146 := box965 :: seedNeg
private noncomputable def mask146 := fullMask 1 box965 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box965 ||| a) eq144
private noncomputable def box966 : List (Fin 29) := [2,6,8,13,22,23,28]
private noncomputable def box967 : List (Fin 29) := [2,7,9,18,20,22,26]
private noncomputable def box968 : List (Fin 29) := [4,6,8,11,18,23,28]
private noncomputable def box969 : List (Fin 29) := [3,7,8,14,18,22,27]
private noncomputable def box970 : List (Fin 29) := [2,7,9,13,19,22,28]
private noncomputable def box971 : List (Fin 29) := [4,7,9,13,16,23,26]
private noncomputable def box972 : List (Fin 29) := [4,8,9,12,16,20,28]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(174,box18),(261,box965),(29,box149),(58,box966),(29,box967),(29,box16),(58,box968),(29,box969),(58,box970),(87,box971),(29,box972)] [] 203
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box973 : List (Fin 29) := [5,7,9,11,16,17,19]
private noncomputable def pos148 := box973 :: pos146
private noncomputable def neg148 := box973 :: seedNeg
private noncomputable def mask148 := fullMask 1 box973 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box973 ||| a) eq146
private noncomputable def box974 : List (Fin 29) := [2,6,8,17,21,24,26]
private noncomputable def box975 : List (Fin 29) := [2,6,8,15,21,23,27]
private noncomputable def box976 : List (Fin 29) := [2,6,8,13,19,24,28]
private noncomputable def box977 : List (Fin 29) := [2,7,8,15,18,23,28]
private noncomputable def box978 : List (Fin 29) := [1,4,13,17,22,23,28]
private noncomputable def box979 : List (Fin 29) := [1,8,13,18,21,23,25]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(29,box974),(58,box975),(174,box18),(203,box973),(145,box17),(58,box316),(29,box343),(29,box976),(29,box977),(58,box978),(29,box979)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box980 : List (Fin 29) := [3,4,6,10,13,22,25]
private noncomputable def pos150 := box980 :: pos148
private noncomputable def neg150 := box980 :: seedNeg
private noncomputable def mask150 := fullMask 1 box980 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box980 ||| a) eq148
private noncomputable def box981 : List (Fin 29) := [1,9,13,15,17,23,27]
private noncomputable def box982 : List (Fin 29) := [1,7,11,15,17,24,28]
private noncomputable def box983 : List (Fin 29) := [2,5,9,17,18,24,27]
private noncomputable def box984 : List (Fin 29) := [2,8,11,16,18,19,28]
private noncomputable def box985 : List (Fin 29) := [2,9,12,17,18,22,24]
private noncomputable def box986 : List (Fin 29) := [2,8,9,15,19,21,27]
private noncomputable def box987 : List (Fin 29) := [1,7,12,15,19,23,27]
private noncomputable def box988 : List (Fin 29) := [1,6,14,17,19,21,28]
private noncomputable def box989 : List (Fin 29) := [2,7,9,17,19,21,27]
private noncomputable def box990 : List (Fin 29) := [2,5,9,15,18,23,28]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(29,box18),(928,box980),(203,box981),(232,box17),(580,box16),(174,box982),(290,box983),(232,box984),(87,box985),(29,box986),(87,box987),(87,box988),(116,box989),(261,box250),(58,box990)] [(29,box0)] 812
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box991 : List (Fin 29) := [1,5,8,13,18,19,28]
private noncomputable def pos152 := box991 :: pos150
private noncomputable def neg152 := box991 :: seedNeg
private noncomputable def mask152 := fullMask 1 box991 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box991 ||| a) eq150
private noncomputable def box992 : List (Fin 29) := [2,7,11,12,16,23,28]
private noncomputable def box993 : List (Fin 29) := [2,9,12,15,17,22,25]
private noncomputable def box994 : List (Fin 29) := [4,6,11,15,16,22,25]
private noncomputable def box995 : List (Fin 29) := [6,7,9,12,17,23,25]
private noncomputable def box996 : List (Fin 29) := [3,7,11,16,17,23,24]
private noncomputable def box997 : List (Fin 29) := [4,7,12,16,18,21,23]
private noncomputable def box998 : List (Fin 29) := [2,7,9,16,22,23,25]
private noncomputable def box999 : List (Fin 29) := [2,7,11,15,17,21,27]
private noncomputable def box1000 : List (Fin 29) := [4,6,9,11,17,23,27]
private noncomputable def box1001 : List (Fin 29) := [4,7,9,11,17,22,27]
private noncomputable def box1002 : List (Fin 29) := [3,7,10,12,17,23,26]
private noncomputable def box1003 : List (Fin 29) := [3,7,10,15,17,22,25]
private noncomputable def box1004 : List (Fin 29) := [2,7,10,15,20,23,25]
private noncomputable def box1005 : List (Fin 29) := [2,6,11,16,20,21,26]
private noncomputable def box1006 : List (Fin 29) := [2,6,9,15,20,23,26]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(261,box18),(406,box991),(29,box992),(87,box993),(145,box994),(145,box17),(29,box995),(29,box996),(29,box997),(29,box998),(29,box999),(29,box1000),(87,box1001),(58,box1002),(58,box1003),(29,box1004),(58,box1005),(145,box1006),(29,box16)] [(29,box599)] 406
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1007 : List (Fin 29) := [3,6,8,10,16,21,23]
private noncomputable def pos154 := box1007 :: pos152
private noncomputable def neg154 := box1007 :: seedNeg
private noncomputable def mask154 : Nat := unionDigits% 29 1 1 mask138 [1,3,7,9,18,23,28] [2,7,9,13,16,19,22] [1,2,5,11,19,24,28] [1,5,11,15,17,19,24] [5,7,9,11,16,17,19] [3,4,6,10,13,22,25] [1,5,8,13,18,19,28] [3,6,8,10,16,21,23]
private theorem cached154 : fullMask 1 box1007 ||| mask152 = mask154 := by decide +kernel
private theorem eq154 : fullUnion 1 pos154 = mask154 := (congrArg (fun a => fullMask 1 box1007 ||| a) eq152).trans cached154
private noncomputable def box1008 : List (Fin 29) := [2,5,9,13,18,25,28]
private noncomputable def box1009 : List (Fin 29) := [2,7,12,15,18,22,25]
private noncomputable def box1010 : List (Fin 29) := [1,7,11,17,19,22,27]
private noncomputable def box1011 : List (Fin 29) := [1,8,11,15,19,22,27]
private noncomputable def box1012 : List (Fin 29) := [2,9,11,15,17,19,28]
private noncomputable def box1013 : List (Fin 29) := [1,5,12,15,18,25,28]
private noncomputable def box1014 : List (Fin 29) := [5,7,9,13,17,19,27]
private noncomputable def box1015 : List (Fin 29) := [2,7,11,14,17,21,27]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(116,box1008),(203,box1007),(29,box1009),(203,box17),(116,box1010),(29,box1011),(29,box1012),(58,box1013),(29,box1014),(29,box1015)] [] 203
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1016 : List (Fin 29) := [4,5,7,13,16,19,25]
private noncomputable def pos156 := box1016 :: pos154
private noncomputable def neg156 := box1016 :: seedNeg
private noncomputable def mask156 := fullMask 1 box1016 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box1016 ||| a) eq154
private noncomputable def box1017 : List (Fin 29) := [1,6,8,18,21,23,28]
private noncomputable def box1018 : List (Fin 29) := [2,8,11,15,18,20,26]
private noncomputable def box1019 : List (Fin 29) := [3,7,12,17,18,22,23]
private noncomputable def box1020 : List (Fin 29) := [1,6,12,16,17,23,28]
private noncomputable def box1021 : List (Fin 29) := [1,9,12,16,18,22,26]
private noncomputable def box1022 : List (Fin 29) := [2,6,10,12,18,22,28]
private noncomputable def box1023 : List (Fin 29) := [3,6,8,11,18,23,28]
private noncomputable def box1024 : List (Fin 29) := [2,7,9,12,18,22,28]
private noncomputable def box1025 : List (Fin 29) := [2,6,9,15,18,24,26]
private noncomputable def box1026 : List (Fin 29) := [1,9,11,15,20,22,26]
private noncomputable def box1027 : List (Fin 29) := [1,8,11,15,19,23,26]
private noncomputable def box1028 : List (Fin 29) := [1,8,9,17,22,23,26]
private noncomputable def box1029 : List (Fin 29) := [1,8,10,15,18,22,28]
private noncomputable def box1030 : List (Fin 29) := [2,6,9,13,17,23,28]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(58,box1017),(1537,box18),(1769,box1016),(261,box1018),(232,box16),(29,box1019),(145,box1020),(290,box1021),(435,box1022),(290,box85),(58,box1023),(435,box1024),(29,box1025),(58,box17),(232,box1026),(406,box1027),(174,box1028),(29,box1029),(464,box1030)] [(203,box0)] 1624
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1031 : List (Fin 29) := [1,3,6,11,15,27,28]
private noncomputable def pos158 := box1031 :: pos156
private noncomputable def neg158 := box1031 :: seedNeg
private noncomputable def mask158 := fullMask 1 box1031 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box1031 ||| a) eq156
private noncomputable def box1032 : List (Fin 29) := [5,8,10,15,17,20,23]
private noncomputable def box1033 : List (Fin 29) := [2,7,12,15,18,23,24]
private noncomputable def box1034 : List (Fin 29) := [2,7,11,16,18,21,25]
private noncomputable def box1035 : List (Fin 29) := [2,7,12,16,19,21,24]
private noncomputable def box1036 : List (Fin 29) := [2,7,9,17,19,22,25]
private noncomputable def box1037 : List (Fin 29) := [2,7,14,18,19,22,23]
private noncomputable def box1038 : List (Fin 29) := [5,7,8,13,17,22,26]
private noncomputable def box1039 : List (Fin 29) := [4,5,8,13,19,22,27]
private noncomputable def box1040 : List (Fin 29) := [5,8,10,13,18,21,23]
private noncomputable def box1041 : List (Fin 29) := [5,7,12,13,17,19,25]
private noncomputable def box1042 : List (Fin 29) := [4,8,9,15,16,18,28]
private noncomputable def box1043 : List (Fin 29) := [2,9,14,16,17,18,27]
private noncomputable def box1044 : List (Fin 29) := [5,9,12,15,16,19,23]
private noncomputable def box1045 : List (Fin 29) := [2,8,10,15,17,19,28]
private noncomputable def box1046 : List (Fin 29) := [2,8,14,16,17,19,26]
private noncomputable def box1047 : List (Fin 29) := [3,4,12,16,18,22,26]
private noncomputable def box1048 : List (Fin 29) := [4,6,10,15,16,22,25]
private noncomputable def box1049 : List (Fin 29) := [1,9,13,16,17,22,26]
private noncomputable def box1050 : List (Fin 29) := [5,7,13,16,18,20,22]
private noncomputable def box1051 : List (Fin 29) := [1,7,10,15,18,22,28]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(2320,box1032),(2465,box18),(28217,box1031),(26361,box17),(1914,box1033),(2639,box1034),(116,box1035),(22997,box1036),(377,box1037),(145,box1038),(87,box1039),(22098,box1040),(2030,box16),(406,box1041),(1450,box1042),(87,box1043),(4147,box1044),(725,box1045),(2001,box1046),(174,box1047),(2784,box1048),(2175,box1049),(1653,box1050),(464,box1051)] [] 30856
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1052 : List (Fin 29) := [2,6,8,12,17,23,25]
private noncomputable def pos160 := box1052 :: pos158
private noncomputable def neg160 := box1052 :: seedNeg
private noncomputable def mask160 := fullMask 1 box1052 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box1052 ||| a) eq158
private noncomputable def box1053 : List (Fin 29) := [1,5,10,15,19,23,28]
private noncomputable def box1054 : List (Fin 29) := [2,6,9,15,18,22,26]
private noncomputable def box1055 : List (Fin 29) := [4,6,11,13,16,19,27]
private noncomputable def box1056 : List (Fin 29) := [5,7,10,13,16,18,27]
private noncomputable def box1057 : List (Fin 29) := [4,8,9,11,15,20,28]
private noncomputable def box1058 : List (Fin 29) := [1,7,9,15,19,22,28]
private noncomputable def box1059 : List (Fin 29) := [1,9,11,15,19,21,26]
private noncomputable def box1060 : List (Fin 29) := [5,8,9,11,16,21,26]
private noncomputable def box1061 : List (Fin 29) := [3,5,10,16,19,20,26]
private noncomputable def box1062 : List (Fin 29) := [4,7,13,16,18,20,22]
private noncomputable def box1063 : List (Fin 29) := [1,7,11,15,18,22,27]
private noncomputable def box1064 : List (Fin 29) := [3,5,9,15,19,20,27]
private noncomputable def box1065 : List (Fin 29) := [1,5,13,16,19,21,28]
private noncomputable def box1066 : List (Fin 29) := [3,5,9,11,18,22,28]
private noncomputable def box1067 : List (Fin 29) := [3,5,9,13,16,22,28]
private noncomputable def box1068 : List (Fin 29) := [4,7,9,15,17,19,26]
private noncomputable def box1069 : List (Fin 29) := [4,7,9,11,15,21,28]
private noncomputable def box1070 : List (Fin 29) := [4,7,10,15,16,20,25]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(319,box1053),(1943,box18),(1914,box17),(145,box1054),(3538,box1052),(174,box1055),(522,box1056),(290,box1057),(667,box1058),(783,box1059),(29,box1060),(580,box1061),(551,box1062),(174,box529),(1189,box1063),(29,box1064),(899,box1065),(1189,box1066),(116,box1067),(406,box1068),(203,box1069),(319,box1070)] [] 3857
private theorem checked161 : leaf161.checkCount tally 6 376740 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box1071 : List (Fin 29) := [4,6,9,12,15,22,26]
private noncomputable def pos162 := box1071 :: pos160
private noncomputable def neg162 := box1071 :: seedNeg
private noncomputable def mask162 := fullMask 1 box1071 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1071 ||| a) eq160
private noncomputable def box1072 : List (Fin 29) := [2,5,7,17,18,22,28]
private noncomputable def box1073 : List (Fin 29) := [1,6,11,15,19,22,26]
private noncomputable def box1074 : List (Fin 29) := [5,8,10,12,16,18,25]
private noncomputable def box1075 : List (Fin 29) := [4,8,11,13,17,19,23]
private noncomputable def box1076 : List (Fin 29) := [1,5,9,18,20,23,26]
private noncomputable def box1077 : List (Fin 29) := [1,7,8,16,19,23,27]
private noncomputable def box1078 : List (Fin 29) := [1,6,9,12,18,25,28]
private noncomputable def box1079 : List (Fin 29) := [1,6,7,16,20,23,28]
private noncomputable def box1080 : List (Fin 29) := [2,6,11,15,18,21,25]
private noncomputable def box1081 : List (Fin 29) := [3,7,9,13,16,21,26]
private noncomputable def box1082 : List (Fin 29) := [2,6,8,13,17,23,28]
private noncomputable def box1083 : List (Fin 29) := [1,5,9,13,19,25,28]
private noncomputable def box1084 : List (Fin 29) := [2,5,10,16,19,22,25]
private noncomputable def box1085 : List (Fin 29) := [1,7,9,15,17,22,28]
private noncomputable def box1086 : List (Fin 29) := [2,7,11,13,18,20,26]
private noncomputable def box1087 : List (Fin 29) := [1,3,7,16,22,25,28]
private noncomputable def box1088 : List (Fin 29) := [1,5,11,15,19,22,27]
private noncomputable def box1089 : List (Fin 29) := [3,7,9,12,19,22,25]
private noncomputable def box1090 : List (Fin 29) := [4,7,9,12,15,18,28]
private noncomputable def box1091 : List (Fin 29) := [5,7,12,13,17,19,23]
private noncomputable def box1092 : List (Fin 29) := [2,6,8,12,19,22,28]
private noncomputable def box1093 : List (Fin 29) := [2,7,9,11,16,23,28]
private noncomputable def box1094 : List (Fin 29) := [2,6,9,13,18,22,27]
private noncomputable def box1095 : List (Fin 29) := [3,5,9,15,17,20,27]
private noncomputable def leaf163 : SignCertificate.Tree 29 := .leaf [(1363,box18),(145,box1072),(116,box1073),(638,box1074),(928,box1075),(1073,box17),(290,box1076),(232,box1077),(87,box1078),(406,box1079),(725,box1080),(348,box1081),(493,box1082),(203,box1083),(435,box1084),(464,box1085),(290,box1086),(319,box1087),(319,box1088),(29,box1089),(116,box1090),(29,box1091),(145,box1092),(58,box1093),(319,box1071),(145,box1094),(377,box1095)] [] 2436
private theorem checked163 : leaf163.checkCount tally 6 376740 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 28 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box1096 : List (Fin 29) := [1,2,12,16,18,21,24]
private noncomputable def box1097 : List (Fin 29) := [1,2,12,14,18,22,25]
private noncomputable def box1098 : List (Fin 29) := [1,7,11,12,13,17,27]
private noncomputable def box1099 : List (Fin 29) := [0,5,8,14,21,24,26]
private noncomputable def box1100 : List (Fin 29) := [0,5,8,16,20,23,26]
private noncomputable def box1101 : List (Fin 29) := [0,5,9,10,20,23,28]
private noncomputable def leaf164 : SignCertificate.Tree 29 := .leaf [(29,box1096),(203,box1097),(232,box1098),(174,box1099),(29,box1100),(174,box1101)] [] 203
private theorem checked164 : leaf164.checkCount tally 6 376740 mask162 pos162 seedNeg := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 28 6 pos162 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf164 thresholdOK eq162 checked164
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 seedNeg := SignCertificate.splitExcludes box1071 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 seedNeg := SignCertificate.splitExcludes box1052 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 seedNeg := SignCertificate.splitExcludes box1031 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 seedNeg := SignCertificate.splitExcludes box1016 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 seedNeg := SignCertificate.splitExcludes box1007 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box991 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box980 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 seedNeg := SignCertificate.splitExcludes box973 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 seedNeg := SignCertificate.splitExcludes box965 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.splitExcludes box953 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box947 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box936 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box600 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos88 seedNeg := SignCertificate.splitExcludes box920 (by decide) ok138 ok137
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 seedNeg := SignCertificate.splitExcludes box599 (by decide) ok136 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 seedNeg := SignCertificate.splitExcludes box594 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 seedNeg := SignCertificate.splitExcludes box586 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 seedNeg := SignCertificate.splitExcludes box574 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box562 (by decide) ok82 ok81
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box19 (by decide) ok80 ok1

theorem region21 : SignCertificate.Excludes 28 6 [[0,4,7,13,21,25,27],[1,6,8,11,15,21,25],[2,5,8,9,13,18,26],[1,3,8,13,18,21,23],[0,5,9,13,18,24,27],[5,6,8,9,13,17,22],[1,5,8,10,15,18,27],[1,5,11,13,16,18,22],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,8,12,16,20,21,25],[0,4,12,14,20,24,26],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
