import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00011

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,4,8,12,17,22,23]
private noncomputable def box1 : List (Fin 29) := [1,4,8,13,17,22,26]
private noncomputable def box2 : List (Fin 29) := [3,6,8,11,15,17,22]
private noncomputable def box3 : List (Fin 29) := [1,4,8,12,15,20,27]
private noncomputable def box4 : List (Fin 29) := [1,3,6,9,13,20,28]
private noncomputable def box5 : List (Fin 29) := [0,4,12,14,19,24,26]
private noncomputable def box6 : List (Fin 29) := [1,5,8,12,15,22,24]
private noncomputable def box7 : List (Fin 29) := [1,4,11,12,15,20,23]
private noncomputable def box8 : List (Fin 29) := [2,4,6,12,15,20,26]
private noncomputable def box9 : List (Fin 29) := [2,4,5,12,14,23,27]
private noncomputable def box10 : List (Fin 29) := [3,5,6,12,13,15,24]
private noncomputable def box11 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box12 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box13 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box14 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 29) := [0,5,9,14,20,24,27]
private noncomputable def box16 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def seedNeg : List (List (Fin 29)) := [box15,box16]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [3,5,6,12,13,15,24] [2,4,5,12,14,23,27] [2,4,6,12,15,20,26] [1,4,11,12,15,20,23] [1,5,8,12,15,22,24] [0,4,12,14,19,24,26] [1,3,6,9,13,20,28] [1,4,8,12,15,20,27] [3,6,8,11,15,17,22] [1,4,8,13,17,22,26] [2,4,8,12,17,22,23]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box17 : List (Fin 29) := [0,5,11,14,15,20,28]
private noncomputable def pos0 := box17 :: seedPos
private noncomputable def neg0 := box17 :: seedNeg
private noncomputable def mask0 := fullMask 1 box17 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 29) := [1,6,11,12,15,19,22]
private noncomputable def pos1 := box18 :: seedPos
private noncomputable def neg1 := box18 :: neg0
private noncomputable def mask1 := fullMask 1 box18 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [3,4,10,14,21,25,28]
private noncomputable def box20 : List (Fin 29) := [3,4,8,15,22,27,28]
private noncomputable def box21 : List (Fin 29) := [3,4,8,16,24,25,28]
private noncomputable def box22 : List (Fin 29) := [4,8,9,15,18,23,26]
private noncomputable def box23 : List (Fin 29) := [3,4,9,14,23,25,28]
private noncomputable def box24 : List (Fin 29) := [2,4,9,16,23,25,28]
private noncomputable def box25 : List (Fin 29) := [3,5,9,13,18,26,28]
private noncomputable def box26 : List (Fin 29) := [4,5,9,13,21,26,27]
private noncomputable def box27 : List (Fin 29) := [4,5,8,14,18,26,28]
private noncomputable def box28 : List (Fin 29) := [3,5,8,17,21,26,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(435,box15),(870,box18),(116,box19),(87,box20),(261,box21),(493,box16),(29,box22),(29,box23),(29,box24),(58,box25),(29,box26),(29,box27),(58,box28)] [] 609
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box29 : List (Fin 29) := [2,3,6,12,15,22,28]
private noncomputable def pos3 := box29 :: pos1
private noncomputable def neg3 := box29 :: neg0
private noncomputable def mask3 := fullMask 1 box29 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box29 ||| a) eq1
private noncomputable def box30 : List (Fin 29) := [5,8,12,13,17,20,27]
private noncomputable def box31 : List (Fin 29) := [4,10,13,14,20,22,24]
private noncomputable def box32 : List (Fin 29) := [4,7,10,13,19,23,26]
private noncomputable def box33 : List (Fin 29) := [3,5,13,16,20,24,26]
private noncomputable def box34 : List (Fin 29) := [4,5,13,16,17,24,27]
private noncomputable def box35 : List (Fin 29) := [4,11,13,14,17,20,26]
private noncomputable def box36 : List (Fin 29) := [4,7,13,16,18,20,26]
private noncomputable def box37 : List (Fin 29) := [4,9,12,16,17,19,27]
private noncomputable def box38 : List (Fin 29) := [4,8,13,14,17,23,25]
private noncomputable def box39 : List (Fin 29) := [3,8,11,15,17,23,26]
private noncomputable def box40 : List (Fin 29) := [5,9,13,16,17,22,24]
private noncomputable def box41 : List (Fin 29) := [5,8,10,17,19,23,24]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(1827,box29),(1508,box15),(2146,box16),(29,box30),(29,box31),(1015,box32),(29,box33),(29,box34),(174,box35),(58,box36),(261,box37),(116,box38),(116,box39),(58,box40),(174,box41)] [] 1827
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box42 : List (Fin 29) := [2,3,8,12,17,23,27]
private noncomputable def pos5 := box42 :: pos3
private noncomputable def neg5 := box42 :: neg0
private noncomputable def mask5 := fullMask 1 box42 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box42 ||| a) eq3
private noncomputable def box43 : List (Fin 29) := [4,6,9,18,21,22,26]
private noncomputable def box44 : List (Fin 29) := [3,6,12,13,22,24,26]
private noncomputable def box45 : List (Fin 29) := [5,6,12,13,21,22,26]
private noncomputable def box46 : List (Fin 29) := [5,6,10,13,20,24,26]
private noncomputable def box47 : List (Fin 29) := [4,9,13,14,19,22,24]
private noncomputable def box48 : List (Fin 29) := [4,6,9,15,19,24,26]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(29,box15),(145,box17),(232,box42),(29,box43),(232,box16),(29,box44),(29,box45),(29,box46),(29,box47),(58,box48)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box49 : List (Fin 29) := [3,4,6,12,19,22,24]
private noncomputable def pos7 := box49 :: pos5
private noncomputable def neg7 := box49 :: neg0
private noncomputable def mask7 := fullMask 1 box49 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box49 ||| a) eq5
private noncomputable def box50 : List (Fin 29) := [5,8,9,13,17,25,26]
private noncomputable def box51 : List (Fin 29) := [2,9,10,14,17,26,27]
private noncomputable def box52 : List (Fin 29) := [2,9,11,13,17,23,28]
private noncomputable def box53 : List (Fin 29) := [2,8,9,13,20,23,28]
private noncomputable def box54 : List (Fin 29) := [2,8,9,17,19,23,27]
private noncomputable def box55 : List (Fin 29) := [2,8,10,13,22,23,27]
private noncomputable def box56 : List (Fin 29) := [2,8,12,14,17,24,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(58,box15),(203,box49),(145,box17),(203,box16),(29,box50),(29,box51),(29,box52),(29,box53),(29,box54),(29,box55),(58,box56)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box57 : List (Fin 29) := [0,7,10,12,17,22,27]
private noncomputable def pos9 := box57 :: pos7
private noncomputable def neg9 := box57 :: neg0
private noncomputable def mask9 := fullMask 1 box57 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box57 ||| a) eq7
private noncomputable def box58 : List (Fin 29) := [0,5,10,13,19,25,26]
private noncomputable def pos10 := box58 :: pos7
private noncomputable def neg10 := box58 :: neg9
private noncomputable def mask10 := fullMask 1 box58 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box58 ||| a) eq7
private noncomputable def box59 : List (Fin 29) := [2,6,8,9,18,22,24]
private noncomputable def pos11 := box59 :: pos7
private noncomputable def neg11 := box59 :: neg10
private noncomputable def mask11 := fullMask 1 box59 ||| mask7
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box59 ||| a) eq7
private noncomputable def box60 : List (Fin 29) := [3,4,12,16,20,26,27]
private noncomputable def box61 : List (Fin 29) := [3,4,13,15,21,25,27]
private noncomputable def box62 : List (Fin 29) := [3,4,15,16,19,26,27]
private noncomputable def box63 : List (Fin 29) := [4,10,13,17,19,21,23]
private noncomputable def box64 : List (Fin 29) := [4,5,13,16,17,23,27]
private noncomputable def box65 : List (Fin 29) := [3,4,15,20,23,24,26]
private noncomputable def box66 : List (Fin 29) := [3,9,13,14,16,23,26]
private noncomputable def box67 : List (Fin 29) := [3,7,13,14,17,23,26]
private noncomputable def box68 : List (Fin 29) := [3,10,12,16,17,20,26]
private noncomputable def box69 : List (Fin 29) := [2,4,13,17,21,23,28]
private noncomputable def box70 : List (Fin 29) := [4,9,13,15,17,19,26]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(3422,box58),(6612,box17),(9744,box59),(3074,box60),(1508,box61),(406,box62),(87,box63),(116,box64),(4843,box57),(203,box65),(1276,box66),(290,box67),(58,box68),(5017,box16),(3335,box69),(1218,box70)] [] 9947
private theorem checked12 : leaf12.checkCount tally 6 376740 mask7 pos7 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos7 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq7 checked12
private noncomputable def box71 : List (Fin 29) := [0,6,9,15,21,23,25]
private noncomputable def pos13 := box71 :: pos11
private noncomputable def neg13 := box71 :: neg10
private noncomputable def mask13 := fullMask 1 box71 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box71 ||| a) eq11
private noncomputable def box72 : List (Fin 29) := [2,3,6,9,23,24,27]
private noncomputable def pos14 := box72 :: pos11
private noncomputable def neg14 := box72 :: neg13
private noncomputable def mask14 := fullMask 1 box72 ||| mask11
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box72 ||| a) eq11
private noncomputable def box73 : List (Fin 29) := [3,7,14,16,17,21,26]
private noncomputable def box74 : List (Fin 29) := [4,9,12,16,17,19,26]
private noncomputable def box75 : List (Fin 29) := [4,8,12,16,18,19,26]
private noncomputable def box76 : List (Fin 29) := [4,6,11,14,19,22,26]
private noncomputable def box77 : List (Fin 29) := [4,8,11,13,19,22,25]
private noncomputable def box78 : List (Fin 29) := [4,8,13,17,20,22,23]
private noncomputable def box79 : List (Fin 29) := [5,8,12,15,17,22,24]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(29,box73),(377,box72),(58,box57),(406,box16),(377,box17),(87,box74),(29,box75),(29,box76),(232,box77),(29,box78),(29,box79)] [] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask11 pos11 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos11 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq11 checked15
private noncomputable def box80 : List (Fin 29) := [3,4,8,12,13,19,28]
private noncomputable def pos16 := box80 :: pos14
private noncomputable def neg16 := box80 :: neg13
private noncomputable def mask16 := fullMask 1 box80 ||| mask14
private theorem eq16 : fullUnion 1 pos16 = mask16 := congrArg (fun a => fullMask 1 box80 ||| a) eq14
private noncomputable def box81 : List (Fin 29) := [3,11,15,16,17,22,24]
private noncomputable def box82 : List (Fin 29) := [4,6,10,16,17,23,26]
private noncomputable def box83 : List (Fin 29) := [2,6,13,16,19,23,26]
private noncomputable def box84 : List (Fin 29) := [2,6,13,17,20,22,26]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(203,box16),(29,box17),(174,box80),(116,box71),(174,box15),(29,box81),(29,box82),(29,box83),(29,box84),(29,box57)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box85 : List (Fin 29) := [3,4,11,14,17,19,24]
private noncomputable def pos18 := box85 :: pos16
private noncomputable def neg18 := box85 :: neg13
private noncomputable def mask18 : Nat := unionDigits% 29 1 1 seedMask [1,6,11,12,15,19,22] [2,3,6,12,15,22,28] [2,3,8,12,17,23,27] [3,4,6,12,19,22,24] [2,6,8,9,18,22,24] [2,3,6,9,23,24,27] [3,4,8,12,13,19,28] [3,4,11,14,17,19,24]
private theorem cached18 : fullMask 1 box85 ||| mask16 = mask18 := by decide +kernel
private theorem eq18 : fullUnion 1 pos18 = mask18 := (congrArg (fun a => fullMask 1 box85 ||| a) eq16).trans cached18
private noncomputable def box86 : List (Fin 29) := [2,5,8,13,22,27,28]
private noncomputable def box87 : List (Fin 29) := [2,7,8,15,18,25,28]
private noncomputable def box88 : List (Fin 29) := [2,7,8,13,19,26,28]
private noncomputable def box89 : List (Fin 29) := [2,7,8,16,22,24,27]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(232,box85),(87,box58),(29,box86),(87,box17),(145,box57),(203,box71),(29,box87),(58,box88),(29,box89)] [(58,box5)] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box90 : List (Fin 29) := [3,7,8,10,17,19,23]
private noncomputable def pos20 := box90 :: pos18
private noncomputable def neg20 := box90 :: neg13
private noncomputable def mask20 := fullMask 1 box90 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box90 ||| a) eq18
private noncomputable def box91 : List (Fin 29) := [2,4,12,16,21,25,27]
private noncomputable def box92 : List (Fin 29) := [2,4,13,16,22,24,27]
private noncomputable def box93 : List (Fin 29) := [2,6,9,16,18,25,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(232,box90),(87,box71),(29,box16),(87,box58),(203,box17),(87,box91),(87,box92),(29,box93)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box94 : List (Fin 29) := [2,3,8,12,13,26,27]
private noncomputable def pos22 := box94 :: pos20
private noncomputable def neg22 := box94 :: neg13
private noncomputable def mask22 := fullMask 1 box94 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box94 ||| a) eq20
private noncomputable def box95 : List (Fin 29) := [4,7,14,16,17,22,24]
private noncomputable def box96 : List (Fin 29) := [4,7,10,18,19,22,24]
private noncomputable def box97 : List (Fin 29) := [2,9,13,16,19,23,24]
private noncomputable def box98 : List (Fin 29) := [5,12,15,17,18,19,23]
private noncomputable def box99 : List (Fin 29) := [4,6,10,13,17,22,27]
private noncomputable def box100 : List (Fin 29) := [4,6,9,15,19,22,26]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(377,box94),(406,box17),(319,box71),(58,box95),(87,box16),(290,box96),(58,box97),(29,box98),(29,box99),(29,box100)] [] 406
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box101 : List (Fin 29) := [3,4,8,13,19,24,26]
private noncomputable def pos24 := box101 :: pos22
private noncomputable def neg24 := box101 :: neg13
private noncomputable def mask24 := fullMask 1 box101 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box101 ||| a) eq22
private noncomputable def box102 : List (Fin 29) := [2,6,10,18,20,21,27]
private noncomputable def box103 : List (Fin 29) := [2,6,12,14,18,23,27]
private noncomputable def box104 : List (Fin 29) := [4,5,9,12,18,24,28]
private noncomputable def box105 : List (Fin 29) := [6,8,9,17,18,22,24]
private noncomputable def box106 : List (Fin 29) := [3,9,14,18,19,21,23]
private noncomputable def box107 : List (Fin 29) := [4,9,14,17,18,20,23]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(29,box102),(174,box103),(29,box104),(754,box101),(580,box57),(551,box71),(783,box17),(319,box16),(58,box105),(58,box106),(29,box107)] [] 812
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box108 : List (Fin 29) := [4,6,8,9,12,21,26]
private noncomputable def pos26 := box108 :: pos24
private noncomputable def neg26 := box108 :: neg13
private noncomputable def mask26 := fullMask 1 box108 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box108 ||| a) eq24
private noncomputable def box109 : List (Fin 29) := [2,4,13,18,20,23,27]
private noncomputable def box110 : List (Fin 29) := [3,9,13,14,17,23,24]
private noncomputable def box111 : List (Fin 29) := [3,6,13,17,19,23,24]
private noncomputable def box112 : List (Fin 29) := [2,3,16,18,22,24,27]
private noncomputable def box113 : List (Fin 29) := [2,8,13,15,19,23,24]
private noncomputable def box114 : List (Fin 29) := [2,3,13,16,19,25,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(174,box108),(145,box16),(174,box17),(29,box109),(29,box110),(29,box111),(116,box112),(58,box57),(29,box58),(29,box113),(29,box114)] [] 203
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box115 : List (Fin 29) := [1,3,6,15,20,21,28]
private noncomputable def pos28 := box115 :: pos26
private noncomputable def neg28 := box115 :: neg13
private noncomputable def mask28 := fullMask 1 box115 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box115 ||| a) eq26
private noncomputable def box116 : List (Fin 29) := [2,5,9,16,19,24,27]
private noncomputable def box117 : List (Fin 29) := [2,7,11,14,17,24,26]
private noncomputable def box118 : List (Fin 29) := [2,8,11,14,18,23,25]
private noncomputable def box119 : List (Fin 29) := [4,8,10,13,18,23,24]
private noncomputable def box120 : List (Fin 29) := [4,7,9,13,19,23,25]
private noncomputable def box121 : List (Fin 29) := [4,7,9,12,16,23,27]
private noncomputable def box122 : List (Fin 29) := [4,6,9,14,16,23,27]
private noncomputable def box123 : List (Fin 29) := [4,6,9,15,17,23,26]
private noncomputable def box124 : List (Fin 29) := [5,6,9,13,18,23,26]
private noncomputable def box125 : List (Fin 29) := [4,9,11,13,17,21,24]
private noncomputable def box126 : List (Fin 29) := [2,9,11,16,18,23,24]
private noncomputable def box127 : List (Fin 29) := [2,8,12,16,18,22,24]
private noncomputable def box128 : List (Fin 29) := [4,8,9,14,16,22,26]
private noncomputable def box129 : List (Fin 29) := [4,7,9,14,17,24,25]
private noncomputable def box130 : List (Fin 29) := [4,7,12,14,17,19,26]
private noncomputable def box131 : List (Fin 29) := [3,5,9,16,18,23,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(1015,box116),(667,box17),(2639,box57),(58,box16),(4205,box115),(522,box117),(2494,box58),(1537,box118),(1102,box119),(638,box120),(145,box121),(406,box122),(232,box123),(29,box124),(609,box125),(116,box126),(1363,box127),(870,box128),(145,box129),(725,box130),(667,box131)] [] 4872
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box132 : List (Fin 29) := [2,4,10,12,16,20,27]
private noncomputable def pos30 := box132 :: pos28
private noncomputable def neg30 := box132 :: neg13
private noncomputable def mask30 := fullMask 1 box132 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box132 ||| a) eq28
private noncomputable def box133 : List (Fin 29) := [4,7,8,14,18,24,26]
private noncomputable def box134 : List (Fin 29) := [3,8,9,13,18,22,26]
private noncomputable def box135 : List (Fin 29) := [3,8,14,17,18,19,24]
private noncomputable def box136 : List (Fin 29) := [1,7,8,15,19,24,28]
private noncomputable def box137 : List (Fin 29) := [2,7,8,13,19,23,28]
private noncomputable def box138 : List (Fin 29) := [3,6,12,13,18,22,26]
private noncomputable def box139 : List (Fin 29) := [3,8,11,14,18,21,24]
private noncomputable def box140 : List (Fin 29) := [3,5,7,17,18,24,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(29,box16),(29,box57),(29,box133),(58,box58),(174,box71),(87,box17),(174,box132),(29,box134),(29,box135),(29,box136),(29,box137),(29,box138),(58,box139),(58,box140)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box141 : List (Fin 29) := [3,6,9,11,14,20,25]
private noncomputable def pos32 := box141 :: pos30
private noncomputable def neg32 := box141 :: neg13
private noncomputable def mask32 := fullMask 1 box141 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box141 ||| a) eq30
private noncomputable def box142 : List (Fin 29) := [1,5,11,18,19,23,27]
private noncomputable def box143 : List (Fin 29) := [2,6,9,16,19,23,26]
private noncomputable def box144 : List (Fin 29) := [2,7,12,16,18,22,24]
private noncomputable def box145 : List (Fin 29) := [2,4,8,16,21,24,28]
private noncomputable def box146 : List (Fin 29) := [4,8,12,15,18,19,23]
private noncomputable def box147 : List (Fin 29) := [3,8,13,16,18,19,24]
private noncomputable def box148 : List (Fin 29) := [1,4,15,19,22,24,26]
private noncomputable def box149 : List (Fin 29) := [2,4,12,17,19,24,27]
private noncomputable def box150 : List (Fin 29) := [2,5,8,17,22,23,27]
private noncomputable def box151 : List (Fin 29) := [1,5,12,17,22,23,26]
private noncomputable def box152 : List (Fin 29) := [2,8,13,17,18,22,23]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(290,box142),(377,box17),(58,box143),(580,box57),(957,box141),(87,box144),(638,box145),(145,box146),(58,box147),(174,box148),(58,box149),(348,box16),(232,box58),(87,box150),(29,box151),(87,box152)] [] 1015
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box153 : List (Fin 29) := [1,7,9,13,17,22,24]
private noncomputable def pos34 := box153 :: pos32
private noncomputable def neg34 := box153 :: neg13
private noncomputable def mask34 : Nat := unionDigits% 29 1 1 mask18 [3,7,8,10,17,19,23] [2,3,8,12,13,26,27] [3,4,8,13,19,24,26] [4,6,8,9,12,21,26] [1,3,6,15,20,21,28] [2,4,10,12,16,20,27] [3,6,9,11,14,20,25] [1,7,9,13,17,22,24]
private theorem cached34 : fullMask 1 box153 ||| mask32 = mask34 := by decide +kernel
private theorem eq34 : fullUnion 1 pos34 = mask34 := (congrArg (fun a => fullMask 1 box153 ||| a) eq32).trans cached34
private noncomputable def box154 : List (Fin 29) := [3,5,6,12,22,26,28]
private noncomputable def box155 : List (Fin 29) := [5,10,12,15,16,17,25]
private noncomputable def box156 : List (Fin 29) := [4,6,10,15,17,20,26]
private noncomputable def box157 : List (Fin 29) := [3,6,12,16,17,20,26]
private noncomputable def box158 : List (Fin 29) := [4,8,11,12,18,20,25]
private noncomputable def box159 : List (Fin 29) := [3,4,8,16,21,26,27]
private noncomputable def box160 : List (Fin 29) := [3,4,12,16,19,23,27]
private noncomputable def box161 : List (Fin 29) := [3,6,11,12,18,22,27]
private noncomputable def box162 : List (Fin 29) := [2,5,8,12,18,26,28]
private noncomputable def box163 : List (Fin 29) := [2,6,11,14,18,23,26]
private noncomputable def box164 : List (Fin 29) := [2,6,8,16,19,23,27]
private noncomputable def box165 : List (Fin 29) := [2,4,10,12,20,26,28]
private noncomputable def box166 : List (Fin 29) := [2,4,8,12,21,27,28]
private noncomputable def box167 : List (Fin 29) := [2,6,10,12,19,24,27]
private noncomputable def box168 : List (Fin 29) := [3,6,10,14,19,21,26]
private noncomputable def box169 : List (Fin 29) := [3,8,10,12,19,23,25]
private noncomputable def box170 : List (Fin 29) := [3,4,8,15,19,25,28]
private noncomputable def box171 : List (Fin 29) := [3,5,12,16,18,23,25]
private noncomputable def box172 : List (Fin 29) := [2,4,8,18,21,25,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(6264,box154),(2088,box155),(7018,box58),(7018,box71),(64728,box17),(23258,box16),(87986,box153),(4060,box156),(870,box157),(7424,box158),(11020,box159),(24853,box160),(3915,box161),(2465,box162),(19401,box163),(20474,box164),(17922,box165),(1624,box166),(7018,box167),(25984,box168),(7656,box169),(2001,box170),(12441,box171),(26100,box172)] [] 95004
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box173 : List (Fin 29) := [4,8,12,13,14,17,23]
private noncomputable def pos36 := box173 :: pos34
private noncomputable def neg36 := box173 :: neg13
private noncomputable def mask36 := fullMask 1 box173 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box173 ||| a) eq34
private noncomputable def box174 : List (Fin 29) := [2,3,8,16,22,24,28]
private noncomputable def box175 : List (Fin 29) := [2,5,9,16,19,22,27]
private noncomputable def box176 : List (Fin 29) := [3,6,9,15,19,21,26]
private noncomputable def box177 : List (Fin 29) := [2,4,9,16,21,24,27]
private noncomputable def box178 : List (Fin 29) := [1,4,11,19,20,23,27]
private noncomputable def box179 : List (Fin 29) := [2,5,9,11,19,24,28]
private noncomputable def box180 : List (Fin 29) := [2,6,9,16,18,23,26]
private noncomputable def box181 : List (Fin 29) := [3,7,11,16,18,20,24]
private noncomputable def box182 : List (Fin 29) := [2,6,8,18,19,24,26]
private noncomputable def box183 : List (Fin 29) := [2,3,6,19,21,26,28]
private noncomputable def box184 : List (Fin 29) := [1,3,13,18,20,24,27]
private noncomputable def box185 : List (Fin 29) := [2,4,8,17,22,24,27]
private noncomputable def box186 : List (Fin 29) := [2,4,6,18,20,25,28]
private noncomputable def box187 : List (Fin 29) := [3,6,8,11,20,22,28]
private noncomputable def box188 : List (Fin 29) := [1,3,7,18,22,25,28]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(87,box174),(290,box57),(290,box17),(261,box58),(87,box16),(174,box71),(319,box173),(29,box175),(145,box176),(145,box177),(29,box178),(29,box179),(87,box180),(174,box181),(58,box182),(58,box183),(29,box184),(87,box185),(29,box186),(58,box187),(58,box188)] [] 609
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box189 : List (Fin 29) := [1,8,9,19,22,23,24]
private noncomputable def box190 : List (Fin 29) := [1,8,9,16,17,24,26]
private noncomputable def box191 : List (Fin 29) := [2,8,9,14,18,23,25]
private noncomputable def box192 : List (Fin 29) := [2,5,12,16,18,23,24]
private noncomputable def box193 : List (Fin 29) := [1,8,11,15,18,21,25]
private noncomputable def box194 : List (Fin 29) := [1,8,11,13,19,21,26]
private noncomputable def box195 : List (Fin 29) := [2,4,6,16,18,25,28]
private noncomputable def box196 : List (Fin 29) := [2,4,6,11,21,26,28]
private noncomputable def box197 : List (Fin 29) := [1,6,9,18,19,22,26]
private noncomputable def box198 : List (Fin 29) := [1,4,6,12,22,26,28]
private noncomputable def box199 : List (Fin 29) := [1,4,6,18,19,25,28]
private noncomputable def box200 : List (Fin 29) := [2,4,6,14,22,24,28]
private noncomputable def box201 : List (Fin 29) := [3,4,13,17,19,21,25]
private noncomputable def box202 : List (Fin 29) := [3,4,12,17,20,23,24]
private noncomputable def box203 : List (Fin 29) := [3,6,9,15,19,23,24]
private noncomputable def box204 : List (Fin 29) := [3,6,9,17,19,21,24]
private noncomputable def box205 : List (Fin 29) := [2,7,9,14,16,21,27]
private noncomputable def box206 : List (Fin 29) := [4,8,9,12,15,22,26]
private noncomputable def box207 : List (Fin 29) := [4,8,9,14,16,20,25]
private noncomputable def box208 : List (Fin 29) := [3,7,8,13,16,22,27]
private noncomputable def box209 : List (Fin 29) := [3,7,9,12,16,21,27]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(87,box189),(290,box190),(1276,box191),(1276,box192),(1015,box193),(1305,box194),(1827,box58),(2784,box57),(2987,box17),(1073,box195),(783,box196),(725,box197),(435,box198),(725,box199),(87,box200),(29,box201),(2088,box202),(1363,box203),(899,box204),(1595,box205),(725,box206),(145,box207),(1247,box208),(464,box209)] [] 6090
private theorem checked38 : leaf38.checkCount tally 6 376740 mask36 pos36 neg13 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq36 checked38
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg13 := SignCertificate.splitExcludes box173 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg13 := SignCertificate.splitExcludes box153 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg13 := SignCertificate.splitExcludes box141 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg13 := SignCertificate.splitExcludes box132 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg13 := SignCertificate.splitExcludes box115 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg13 := SignCertificate.splitExcludes box108 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg13 := SignCertificate.splitExcludes box101 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg13 := SignCertificate.splitExcludes box94 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg13 := SignCertificate.splitExcludes box90 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg13 := SignCertificate.splitExcludes box85 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg13 := SignCertificate.splitExcludes box80 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.splitExcludes box72 (by decide) ok16 ok15
private noncomputable def box210 : List (Fin 29) := [2,6,9,14,16,20,23]
private noncomputable def pos39 := box210 :: pos13
private noncomputable def neg39 := box210 :: neg10
private noncomputable def mask39 := fullMask 1 box210 ||| mask13
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box210 ||| a) eq13
private noncomputable def box211 : List (Fin 29) := [3,7,8,17,22,24,26]
private noncomputable def box212 : List (Fin 29) := [3,4,8,17,20,25,28]
private noncomputable def box213 : List (Fin 29) := [3,4,8,14,24,25,28]
private noncomputable def box214 : List (Fin 29) := [3,4,8,19,24,26,27]
private noncomputable def box215 : List (Fin 29) := [1,4,13,17,21,24,28]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(58,box17),(29,box16),(145,box58),(290,box210),(174,box57),(29,box211),(29,box212),(58,box213),(29,box214),(58,box215)] [(58,box71)] 203
private theorem checked40 : leaf40.checkCount tally 6 376740 mask13 pos13 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos13 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq13 checked40
private noncomputable def box216 : List (Fin 29) := [2,4,11,12,13,23,26]
private noncomputable def pos41 := box216 :: pos39
private noncomputable def neg41 := box216 :: neg10
private noncomputable def mask41 : Nat := unionDigits% 29 1 1 seedMask [1,6,11,12,15,19,22] [2,3,6,12,15,22,28] [2,3,8,12,17,23,27] [3,4,6,12,19,22,24] [2,6,8,9,18,22,24] [0,6,9,15,21,23,25] [2,6,9,14,16,20,23] [2,4,11,12,13,23,26]
private theorem cached41 : fullMask 1 box216 ||| mask39 = mask41 := by decide +kernel
private theorem eq41 : fullUnion 1 pos41 = mask41 := (congrArg (fun a => fullMask 1 box216 ||| a) eq39).trans cached41
private noncomputable def box217 : List (Fin 29) := [5,8,12,14,17,22,24]
private noncomputable def box218 : List (Fin 29) := [3,5,9,15,19,22,28]
private noncomputable def box219 : List (Fin 29) := [3,6,8,16,19,22,28]
private noncomputable def box220 : List (Fin 29) := [3,8,14,15,17,19,27]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(203,box16),(29,box217),(29,box17),(203,box216),(174,box15),(29,box218),(145,box219),(29,box220)] [] 203
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box221 : List (Fin 29) := [3,4,8,9,17,24,26]
private noncomputable def pos43 := box221 :: pos41
private noncomputable def neg43 := box221 :: neg10
private noncomputable def mask43 := fullMask 1 box221 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box221 ||| a) eq41
private noncomputable def box222 : List (Fin 29) := [2,6,13,20,22,23,25]
private noncomputable def box223 : List (Fin 29) := [2,9,12,13,19,22,27]
private noncomputable def box224 : List (Fin 29) := [2,6,11,15,19,23,27]
private noncomputable def box225 : List (Fin 29) := [6,12,13,17,18,19,23]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(203,box221),(203,box17),(87,box222),(116,box16),(87,box57),(29,box223),(87,box224),(29,box225)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box226 : List (Fin 29) := [2,4,9,16,19,21,24]
private noncomputable def pos45 := box226 :: pos43
private noncomputable def neg45 := box226 :: neg10
private noncomputable def mask45 := fullMask 1 box226 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box226 ||| a) eq43
private noncomputable def box227 : List (Fin 29) := [3,8,11,14,18,23,25]
private noncomputable def box228 : List (Fin 29) := [3,7,8,14,18,25,27]
private noncomputable def box229 : List (Fin 29) := [3,6,12,15,18,23,26]
private noncomputable def box230 : List (Fin 29) := [3,6,13,15,18,22,26]
private noncomputable def box231 : List (Fin 29) := [3,6,8,13,20,23,28]
private noncomputable def box232 : List (Fin 29) := [5,6,8,13,17,23,28]
private noncomputable def box233 : List (Fin 29) := [1,6,8,13,23,26,28]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(29,box227),(145,box57),(116,box17),(87,box58),(203,box226),(58,box228),(58,box229),(29,box230),(29,box231),(29,box232),(29,box233),(29,box16)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box234 : List (Fin 29) := [1,2,5,9,19,26,28]
private noncomputable def pos47 := box234 :: pos45
private noncomputable def neg47 := box234 :: neg10
private noncomputable def mask47 := fullMask 1 box234 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box234 ||| a) eq45
private noncomputable def box235 : List (Fin 29) := [2,6,11,13,20,24,27]
private noncomputable def box236 : List (Fin 29) := [3,6,14,16,18,23,25]
private noncomputable def box237 : List (Fin 29) := [4,8,11,14,16,20,26]
private noncomputable def box238 : List (Fin 29) := [4,8,11,15,17,20,25]
private noncomputable def box239 : List (Fin 29) := [4,6,13,16,19,23,24]
private noncomputable def box240 : List (Fin 29) := [3,9,11,14,16,20,27]
private noncomputable def box241 : List (Fin 29) := [3,8,11,15,20,23,24]
private noncomputable def box242 : List (Fin 29) := [3,6,11,14,19,21,27]
private noncomputable def box243 : List (Fin 29) := [3,10,11,14,20,23,24]
private noncomputable def box244 : List (Fin 29) := [4,8,12,14,17,22,24]
private noncomputable def box245 : List (Fin 29) := [4,6,13,14,15,23,27]
private noncomputable def box246 : List (Fin 29) := [3,6,13,15,18,20,27]
private noncomputable def box247 : List (Fin 29) := [4,11,13,15,17,21,23]
private noncomputable def box248 : List (Fin 29) := [4,6,11,15,19,22,25]
private noncomputable def box249 : List (Fin 29) := [3,6,11,15,17,22,27]
private noncomputable def box250 : List (Fin 29) := [3,6,12,13,18,22,27]
private noncomputable def box251 : List (Fin 29) := [3,8,13,14,20,23,24]
private noncomputable def box252 : List (Fin 29) := [3,6,11,13,20,24,26]
private noncomputable def box253 : List (Fin 29) := [6,8,12,13,16,20,25]
private noncomputable def box254 : List (Fin 29) := [3,6,12,16,19,23,25]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(174,box235),(87,box236),(174,box17),(6322,box234),(29,box237),(406,box238),(1653,box57),(435,box239),(174,box240),(1943,box241),(4843,box16),(580,box242),(435,box243),(2668,box244),(1653,box245),(319,box246),(1073,box247),(232,box248),(696,box249),(1247,box250),(696,box251),(145,box252),(754,box253),(174,box254)] [] 6496
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box255 : List (Fin 29) := [1,2,6,13,23,24,27]
private noncomputable def pos49 := box255 :: pos47
private noncomputable def neg49 := box255 :: neg10
private noncomputable def mask49 := fullMask 1 box255 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box255 ||| a) eq47
private noncomputable def box256 : List (Fin 29) := [3,9,11,13,17,21,26]
private noncomputable def box257 : List (Fin 29) := [4,8,12,13,17,19,26]
private noncomputable def box258 : List (Fin 29) := [4,6,8,12,19,22,28]
private noncomputable def box259 : List (Fin 29) := [5,8,9,11,21,22,26]
private noncomputable def box260 : List (Fin 29) := [4,7,9,12,18,21,27]
private noncomputable def box261 : List (Fin 29) := [3,8,9,15,19,22,26]
private noncomputable def box262 : List (Fin 29) := [3,7,9,16,19,22,26]
private noncomputable def box263 : List (Fin 29) := [4,5,9,18,19,20,28]
private noncomputable def box264 : List (Fin 29) := [4,9,11,16,18,21,23]
private noncomputable def box265 : List (Fin 29) := [3,8,12,15,17,21,25]
private noncomputable def box266 : List (Fin 29) := [3,8,11,15,17,22,25]
private noncomputable def box267 : List (Fin 29) := [5,8,10,12,17,20,26]
private noncomputable def box268 : List (Fin 29) := [4,8,11,12,18,20,26]
private noncomputable def box269 : List (Fin 29) := [4,8,10,12,17,22,26]
private noncomputable def box270 : List (Fin 29) := [5,9,10,14,19,20,24]
private noncomputable def box271 : List (Fin 29) := [3,9,12,15,17,22,24]
private noncomputable def box272 : List (Fin 29) := [4,8,12,14,19,22,23]
private noncomputable def box273 : List (Fin 29) := [4,9,11,14,18,19,25]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(1827,box17),(87,box256),(203,box257),(1392,box16),(2262,box255),(174,box258),(29,box259),(174,box260),(232,box261),(870,box262),(435,box263),(87,box264),(667,box265),(29,box266),(87,box267),(29,box268),(899,box269),(58,box270),(116,box271),(87,box272),(348,box273)] [] 2436
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box274 : List (Fin 29) := [4,7,9,11,13,16,20]
private noncomputable def pos51 := box274 :: pos49
private noncomputable def neg51 := box274 :: neg10
private noncomputable def mask51 := fullMask 1 box274 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box274 ||| a) eq49
private noncomputable def box275 : List (Fin 29) := [1,6,8,18,22,23,28]
private noncomputable def box276 : List (Fin 29) := [1,3,15,19,23,25,27]
private noncomputable def box277 : List (Fin 29) := [2,3,15,18,22,24,27]
private noncomputable def box278 : List (Fin 29) := [2,6,8,15,22,24,27]
private noncomputable def box279 : List (Fin 29) := [2,3,12,16,21,24,28]
private noncomputable def box280 : List (Fin 29) := [2,6,12,17,19,22,26]
private noncomputable def box281 : List (Fin 29) := [1,6,11,17,20,23,27]
private noncomputable def box282 : List (Fin 29) := [3,6,8,17,20,24,26]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(87,box275),(203,box274),(29,box16),(145,box58),(58,box17),(29,box57),(29,box276),(87,box277),(29,box278),(58,box279),(29,box280),(29,box281),(29,box282)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box283 : List (Fin 29) := [2,4,6,13,19,22,28]
private noncomputable def pos53 := box283 :: pos51
private noncomputable def neg53 := box283 :: neg10
private noncomputable def mask53 := fullMask 1 box283 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box283 ||| a) eq51
private noncomputable def box284 : List (Fin 29) := [3,8,11,15,17,19,26]
private noncomputable def box285 : List (Fin 29) := [3,8,9,14,17,23,26]
private noncomputable def box286 : List (Fin 29) := [3,8,11,14,18,23,24]
private noncomputable def box287 : List (Fin 29) := [3,5,12,15,18,23,26]
private noncomputable def box288 : List (Fin 29) := [4,8,11,12,16,21,26]
private noncomputable def box289 : List (Fin 29) := [3,8,12,15,16,21,25]
private noncomputable def box290 : List (Fin 29) := [3,6,11,15,17,22,26]
private noncomputable def box291 : List (Fin 29) := [2,9,12,15,20,23,24]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(174,box283),(29,box17),(116,box15),(29,box58),(145,box16),(87,box57),(29,box284),(58,box285),(29,box286),(29,box287),(29,box288),(29,box289),(29,box290),(29,box291)] [] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box292 : List (Fin 29) := [4,6,9,12,15,19,24]
private noncomputable def pos55 := box292 :: pos53
private noncomputable def neg55 := box292 :: neg10
private noncomputable def mask55 := fullMask 1 box292 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box292 ||| a) eq53
private noncomputable def box293 : List (Fin 29) := [1,3,8,19,22,26,28]
private noncomputable def box294 : List (Fin 29) := [2,3,8,17,21,26,28]
private noncomputable def box295 : List (Fin 29) := [2,3,10,20,22,23,28]
private noncomputable def box296 : List (Fin 29) := [2,3,12,17,20,23,28]
private noncomputable def box297 : List (Fin 29) := [3,5,8,14,22,23,27]
private noncomputable def box298 : List (Fin 29) := [3,6,8,13,20,23,27]
private noncomputable def box299 : List (Fin 29) := [2,4,13,18,22,23,26]
private noncomputable def box300 : List (Fin 29) := [2,8,13,14,17,22,25]
private noncomputable def box301 : List (Fin 29) := [2,8,11,14,17,21,26]
private noncomputable def box302 : List (Fin 29) := [2,3,11,17,21,25,27]
private noncomputable def box303 : List (Fin 29) := [2,3,13,17,21,24,27]
private noncomputable def box304 : List (Fin 29) := [2,6,9,14,20,23,27]
private noncomputable def box305 : List (Fin 29) := [2,8,9,13,18,23,27]
private noncomputable def box306 : List (Fin 29) := [1,3,13,18,21,23,28]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(522,box57),(377,box58),(1102,box16),(783,box17),(174,box15),(1305,box292),(174,box293),(435,box294),(58,box295),(58,box296),(290,box297),(261,box298),(319,box299),(58,box300),(319,box301),(87,box302),(145,box303),(58,box304),(87,box305),(116,box306)] [] 1624
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box307 : List (Fin 29) := [1,2,9,15,19,24,28]
private noncomputable def pos57 := box307 :: pos55
private noncomputable def neg57 := box307 :: neg10
private noncomputable def mask57 : Nat := unionDigits% 29 1 1 mask41 [3,4,8,9,17,24,26] [2,4,9,16,19,21,24] [1,2,5,9,19,26,28] [1,2,6,13,23,24,27] [4,7,9,11,13,16,20] [2,4,6,13,19,22,28] [4,6,9,12,15,19,24] [1,2,9,15,19,24,28]
private theorem cached57 : fullMask 1 box307 ||| mask55 = mask57 := by decide +kernel
private theorem eq57 : fullUnion 1 pos57 = mask57 := (congrArg (fun a => fullMask 1 box307 ||| a) eq55).trans cached57
private noncomputable def box308 : List (Fin 29) := [3,4,9,16,21,23,27]
private noncomputable def box309 : List (Fin 29) := [4,7,11,13,18,21,24]
private noncomputable def box310 : List (Fin 29) := [3,7,9,13,17,23,26]
private noncomputable def box311 : List (Fin 29) := [3,6,12,14,17,20,26]
private noncomputable def box312 : List (Fin 29) := [3,6,8,13,18,23,27]
private noncomputable def box313 : List (Fin 29) := [4,8,12,14,16,21,23]
private noncomputable def box314 : List (Fin 29) := [2,5,12,16,20,23,25]
private noncomputable def box315 : List (Fin 29) := [2,4,13,17,20,23,26]
private noncomputable def box316 : List (Fin 29) := [2,8,12,17,20,21,23]
private noncomputable def box317 : List (Fin 29) := [4,5,10,14,20,23,25]
private noncomputable def box318 : List (Fin 29) := [4,6,9,14,17,22,26]
private noncomputable def box319 : List (Fin 29) := [4,7,8,14,17,22,26]
private noncomputable def box320 : List (Fin 29) := [3,5,8,17,20,23,26]
private noncomputable def box321 : List (Fin 29) := [4,6,8,12,19,22,27]
private noncomputable def box322 : List (Fin 29) := [3,5,11,13,16,23,27]
private noncomputable def box323 : List (Fin 29) := [3,8,11,13,16,21,25]
private noncomputable def box324 : List (Fin 29) := [4,5,10,14,17,23,26]
private noncomputable def box325 : List (Fin 29) := [4,6,8,13,20,23,26]
private noncomputable def box326 : List (Fin 29) := [3,6,11,14,17,21,26]
private noncomputable def box327 : List (Fin 29) := [4,6,12,13,17,22,25]
private noncomputable def box328 : List (Fin 29) := [3,5,11,14,18,22,26]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(2146,box308),(7047,box15),(29319,box16),(23519,box57),(13137,box17),(6090,box309),(46748,box307),(725,box310),(6119,box311),(10237,box312),(870,box313),(9106,box314),(2436,box315),(1595,box316),(1276,box317),(3219,box318),(232,box319),(2755,box320),(13137,box321),(3799,box322),(14645,box323),(8526,box324),(16414,box325),(5220,box326),(5539,box327),(14239,box328)] [] 59885
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box329 : List (Fin 29) := [2,5,8,16,19,23,27]
private noncomputable def box330 : List (Fin 29) := [2,3,12,19,21,23,26]
private noncomputable def box331 : List (Fin 29) := [1,4,12,18,21,23,26]
private noncomputable def box332 : List (Fin 29) := [2,6,9,14,19,21,27]
private noncomputable def box333 : List (Fin 29) := [2,6,9,12,16,23,28]
private noncomputable def box334 : List (Fin 29) := [1,6,9,13,20,24,27]
private noncomputable def box335 : List (Fin 29) := [3,7,9,14,18,21,25]
private noncomputable def box336 : List (Fin 29) := [3,6,9,14,17,22,26]
private noncomputable def box337 : List (Fin 29) := [2,8,9,16,18,22,25]
private noncomputable def box338 : List (Fin 29) := [3,8,11,13,17,21,23]
private noncomputable def box339 : List (Fin 29) := [3,8,11,15,17,19,23]
private noncomputable def box340 : List (Fin 29) := [3,8,10,13,17,19,25]
private noncomputable def box341 : List (Fin 29) := [2,8,11,16,17,20,24]
private noncomputable def box342 : List (Fin 29) := [4,6,8,13,19,24,25]
private noncomputable def box343 : List (Fin 29) := [3,4,9,14,22,23,27]
private noncomputable def box344 : List (Fin 29) := [2,4,9,12,22,24,28]
private noncomputable def box345 : List (Fin 29) := [1,3,12,16,22,24,27]
private noncomputable def box346 : List (Fin 29) := [1,4,9,15,21,24,28]
private noncomputable def box347 : List (Fin 29) := [4,6,8,13,16,24,26]
private noncomputable def box348 : List (Fin 29) := [2,7,12,13,16,20,26]
private noncomputable def box349 : List (Fin 29) := [2,6,9,12,20,22,27]
private noncomputable def box350 : List (Fin 29) := [2,4,7,18,22,24,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(1218,box329),(2436,box57),(7163,box17),(1247,box330),(2378,box331),(2581,box58),(174,box332),(2146,box333),(1769,box334),(928,box335),(2378,box336),(348,box337),(1073,box338),(2581,box339),(2001,box340),(493,box341),(1160,box342),(319,box343),(435,box344),(435,box345),(1218,box346),(2088,box347),(3944,box16),(290,box348),(1247,box349),(3364,box350)] [] 10962
private theorem checked59 : leaf59.checkCount tally 6 376740 mask57 pos57 neg10 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq57 checked59
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg10 := SignCertificate.splitExcludes box307 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg10 := SignCertificate.splitExcludes box292 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg10 := SignCertificate.splitExcludes box283 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg10 := SignCertificate.splitExcludes box274 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg10 := SignCertificate.splitExcludes box255 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg10 := SignCertificate.splitExcludes box234 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg10 := SignCertificate.splitExcludes box226 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg10 := SignCertificate.splitExcludes box221 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg10 := SignCertificate.splitExcludes box216 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos13 neg10 := SignCertificate.splitExcludes box210 (by decide) ok41 ok40
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg10 := SignCertificate.splitExcludes box71 (by decide) ok39 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.splitExcludes box59 (by decide) ok13 ok12
private noncomputable def box351 : List (Fin 29) := [2,4,6,16,19,21,26]
private noncomputable def pos60 := box351 :: pos10
private noncomputable def neg60 := box351 :: neg9
private noncomputable def mask60 := fullMask 1 box351 ||| mask10
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box351 ||| a) eq10
private noncomputable def box352 : List (Fin 29) := [3,8,9,13,17,22,28]
private noncomputable def box353 : List (Fin 29) := [5,9,12,13,18,23,24]
private noncomputable def box354 : List (Fin 29) := [3,9,12,13,19,24,25]
private noncomputable def box355 : List (Fin 29) := [3,7,12,13,23,24,25]
private noncomputable def box356 : List (Fin 29) := [3,8,11,14,18,24,25]
private noncomputable def box357 : List (Fin 29) := [3,8,9,15,22,24,25]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(29,box15),(58,box16),(203,box351),(58,box352),(174,box57),(145,box17),(29,box353),(29,box354),(29,box355),(29,box356),(58,box357)] [] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask10 pos10 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos10 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq10 checked61
private noncomputable def box358 : List (Fin 29) := [3,6,8,9,17,19,24]
private noncomputable def pos62 := box358 :: pos60
private noncomputable def neg62 := box358 :: neg9
private noncomputable def mask62 := fullMask 1 box358 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box358 ||| a) eq60
private noncomputable def box359 : List (Fin 29) := [2,7,13,17,18,22,26]
private noncomputable def box360 : List (Fin 29) := [1,4,13,21,22,26,27]
private noncomputable def box361 : List (Fin 29) := [3,4,13,18,22,25,26]
private noncomputable def box362 : List (Fin 29) := [2,4,12,16,22,25,27]
private noncomputable def box363 : List (Fin 29) := [2,7,12,16,21,23,25]
private noncomputable def box364 : List (Fin 29) := [2,9,12,13,21,23,26]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(29,box359),(116,box57),(406,box17),(406,box358),(145,box360),(58,box361),(145,box362),(87,box363),(116,box364),(174,box16)] [] 406
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box365 : List (Fin 29) := [3,5,6,13,15,19,26]
private noncomputable def pos64 := box365 :: pos62
private noncomputable def neg64 := box365 :: neg9
private noncomputable def mask64 : Nat := unionDigits% 29 1 1 seedMask [1,6,11,12,15,19,22] [2,3,6,12,15,22,28] [2,3,8,12,17,23,27] [3,4,6,12,19,22,24] [0,5,10,13,19,25,26] [2,4,6,16,19,21,26] [3,6,8,9,17,19,24] [3,5,6,13,15,19,26]
private theorem cached64 : fullMask 1 box365 ||| mask62 = mask64 := by decide +kernel
private theorem eq64 : fullUnion 1 pos64 = mask64 := (congrArg (fun a => fullMask 1 box365 ||| a) eq62).trans cached64
private noncomputable def box366 : List (Fin 29) := [2,4,12,14,21,24,28]
private noncomputable def box367 : List (Fin 29) := [2,4,9,16,23,24,28]
private noncomputable def box368 : List (Fin 29) := [2,4,10,18,22,23,28]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(464,box365),(203,box15),(29,box17),(232,box57),(464,box16),(174,box366),(29,box367),(145,box368)] [(58,box58)] 406
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box369 : List (Fin 29) := [2,3,11,15,17,19,24]
private noncomputable def pos66 := box369 :: pos64
private noncomputable def neg66 := box369 :: neg9
private noncomputable def mask66 := fullMask 1 box369 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box369 ||| a) eq64
private noncomputable def box370 : List (Fin 29) := [4,8,9,12,21,23,26]
private noncomputable def box371 : List (Fin 29) := [1,6,8,14,22,26,28]
private noncomputable def box372 : List (Fin 29) := [5,6,9,13,22,23,26]
private noncomputable def box373 : List (Fin 29) := [4,6,8,13,16,26,28]
private noncomputable def box374 : List (Fin 29) := [4,6,8,13,20,22,28]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(87,box16),(87,box15),(232,box369),(58,box370),(116,box57),(58,box17),(58,box371),(58,box372),(29,box373),(58,box374)] [] 203
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box375 : List (Fin 29) := [2,3,5,9,14,26,28]
private noncomputable def pos68 := box375 :: pos66
private noncomputable def neg68 := box375 :: neg9
private noncomputable def mask68 := fullMask 1 box375 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box375 ||| a) eq66
private noncomputable def box376 : List (Fin 29) := [4,6,13,18,19,22,24]
private noncomputable def box377 : List (Fin 29) := [2,6,13,15,20,23,26]
private noncomputable def box378 : List (Fin 29) := [4,9,12,15,18,20,24]
private noncomputable def box379 : List (Fin 29) := [4,8,11,15,17,23,24]
private noncomputable def box380 : List (Fin 29) := [4,6,13,15,20,21,25]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(174,box375),(203,box16),(174,box57),(29,box15),(29,box17),(116,box376),(58,box377),(29,box378),(29,box379),(29,box380)] [(29,box58)] 203
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box381 : List (Fin 29) := [2,4,9,14,19,22,24]
private noncomputable def pos70 := box381 :: pos68
private noncomputable def neg70 := box381 :: neg9
private noncomputable def mask70 := fullMask 1 box381 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box381 ||| a) eq68
private noncomputable def box382 : List (Fin 29) := [3,6,8,13,17,26,28]
private noncomputable def box383 : List (Fin 29) := [3,6,8,13,21,25,27]
private noncomputable def box384 : List (Fin 29) := [3,6,12,13,19,25,26]
private noncomputable def box385 : List (Fin 29) := [5,6,10,13,18,23,26]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(145,box16),(145,box17),(116,box57),(232,box381),(58,box382),(87,box383),(29,box384),(29,box385)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box386 : List (Fin 29) := [1,2,3,17,23,24,27]
private noncomputable def pos72 := box386 :: pos70
private noncomputable def neg72 := box386 :: neg9
private noncomputable def mask72 := fullMask 1 box386 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box386 ||| a) eq70
private noncomputable def box387 : List (Fin 29) := [4,7,10,13,18,21,26]
private noncomputable def box388 : List (Fin 29) := [4,8,10,12,18,22,26]
private noncomputable def box389 : List (Fin 29) := [4,8,11,13,16,21,26]
private noncomputable def box390 : List (Fin 29) := [4,8,9,12,16,23,27]
private noncomputable def box391 : List (Fin 29) := [5,7,12,16,19,21,23]
private noncomputable def box392 : List (Fin 29) := [6,7,9,13,17,22,26]
private noncomputable def box393 : List (Fin 29) := [6,8,9,13,18,22,25]
private noncomputable def box394 : List (Fin 29) := [4,6,12,15,19,20,26]
private noncomputable def box395 : List (Fin 29) := [4,7,9,12,19,24,26]
private noncomputable def box396 : List (Fin 29) := [4,6,9,12,18,24,27]
private noncomputable def box397 : List (Fin 29) := [6,9,11,12,16,19,27]
private noncomputable def box398 : List (Fin 29) := [5,6,12,13,19,21,26]
private noncomputable def box399 : List (Fin 29) := [3,6,9,12,18,23,28]
private noncomputable def box400 : List (Fin 29) := [4,9,12,14,16,19,26]
private noncomputable def box401 : List (Fin 29) := [4,6,8,12,20,22,28]
private noncomputable def box402 : List (Fin 29) := [4,7,11,15,18,22,24]
private noncomputable def box403 : List (Fin 29) := [5,6,12,16,19,22,24]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(2523,box386),(2784,box17),(551,box387),(899,box388),(580,box389),(87,box390),(203,box391),(522,box392),(1450,box393),(1682,box16),(232,box394),(58,box395),(319,box396),(116,box397),(29,box398),(232,box399),(261,box400),(29,box401),(29,box402),(116,box403)] [(87,box58)] 3045
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box404 : List (Fin 29) := [3,4,6,9,19,24,27]
private noncomputable def pos74 := box404 :: pos72
private noncomputable def neg74 := box404 :: neg9
private noncomputable def mask74 := fullMask 1 box404 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box404 ||| a) eq72
private noncomputable def box405 : List (Fin 29) := [2,7,13,14,22,23,25]
private noncomputable def box406 : List (Fin 29) := [2,9,12,13,20,22,26]
private noncomputable def box407 : List (Fin 29) := [5,8,12,13,21,22,23]
private noncomputable def box408 : List (Fin 29) := [2,7,12,16,17,23,26]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(174,box17),(203,box404),(29,box57),(203,box16),(58,box405),(58,box406),(29,box407),(87,box408)] [] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box409 : List (Fin 29) := [1,3,6,14,21,23,27]
private noncomputable def pos76 := box409 :: pos74
private noncomputable def neg76 := box409 :: neg9
private noncomputable def mask76 := fullMask 1 box409 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box409 ||| a) eq74
private noncomputable def box410 : List (Fin 29) := [4,8,9,12,17,23,26]
private noncomputable def box411 : List (Fin 29) := [2,9,10,13,19,24,26]
private noncomputable def box412 : List (Fin 29) := [2,7,9,11,20,24,28]
private noncomputable def box413 : List (Fin 29) := [4,7,10,13,18,20,26]
private noncomputable def box414 : List (Fin 29) := [2,5,9,13,19,25,28]
private noncomputable def box415 : List (Fin 29) := [4,8,9,13,18,23,25]
private noncomputable def box416 : List (Fin 29) := [5,8,11,12,19,22,24]
private noncomputable def box417 : List (Fin 29) := [2,9,12,17,19,22,24]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(145,box17),(203,box409),(87,box257),(145,box16),(58,box410),(29,box411),(29,box412),(29,box413),(29,box414),(29,box415),(29,box416),(29,box417)] [] 203
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box418 : List (Fin 29) := [1,3,5,8,21,25,28]
private noncomputable def pos78 := box418 :: pos76
private noncomputable def neg78 := box418 :: neg9
private noncomputable def mask78 := fullMask 1 box418 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box418 ||| a) eq76
private noncomputable def box419 : List (Fin 29) := [3,4,13,16,19,24,27]
private noncomputable def box420 : List (Fin 29) := [4,6,10,13,17,23,26]
private noncomputable def box421 : List (Fin 29) := [4,6,13,15,18,22,24]
private noncomputable def box422 : List (Fin 29) := [3,9,11,16,19,20,24]
private noncomputable def box423 : List (Fin 29) := [4,8,13,14,19,20,23]
private noncomputable def box424 : List (Fin 29) := [4,9,12,14,16,20,24]
private noncomputable def box425 : List (Fin 29) := [4,9,11,13,19,20,24]
private noncomputable def box426 : List (Fin 29) := [3,9,11,14,18,19,26]
private noncomputable def box427 : List (Fin 29) := [2,9,13,14,18,20,26]
private noncomputable def box428 : List (Fin 29) := [3,9,11,15,17,19,26]
private noncomputable def box429 : List (Fin 29) := [2,9,14,17,18,19,26]
private noncomputable def box430 : List (Fin 29) := [2,6,10,16,20,23,26]
private noncomputable def box431 : List (Fin 29) := [2,6,12,16,19,22,26]
private noncomputable def box432 : List (Fin 29) := [2,6,11,14,18,23,27]
private noncomputable def box433 : List (Fin 29) := [2,6,9,16,19,23,27]
private noncomputable def box434 : List (Fin 29) := [2,7,11,15,17,23,26]
private noncomputable def box435 : List (Fin 29) := [2,9,11,14,17,22,26]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(1044,box419),(4727,box16),(10266,box418),(609,box15),(7859,box57),(2929,box17),(145,box420),(5858,box421),(145,box422),(609,box423),(2900,box424),(2639,box425),(261,box426),(2900,box427),(1479,box428),(174,box429),(464,box430),(2436,box431),(2204,box432),(1479,box433),(2929,box434),(609,box435)] [] 13195
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box436 : List (Fin 29) := [2,6,8,12,14,21,26]
private noncomputable def pos80 := box436 :: pos78
private noncomputable def neg80 := box436 :: neg9
private noncomputable def mask80 : Nat := unionDigits% 29 1 1 mask64 [2,3,11,15,17,19,24] [2,3,5,9,14,26,28] [2,4,9,14,19,22,24] [1,2,3,17,23,24,27] [3,4,6,9,19,24,27] [1,3,6,14,21,23,27] [1,3,5,8,21,25,28] [2,6,8,12,14,21,26]
private theorem cached80 : fullMask 1 box436 ||| mask78 = mask80 := by decide +kernel
private theorem eq80 : fullUnion 1 pos80 = mask80 := (congrArg (fun a => fullMask 1 box436 ||| a) eq78).trans cached80
private noncomputable def box437 : List (Fin 29) := [3,4,12,16,19,24,27]
private noncomputable def box438 : List (Fin 29) := [3,4,10,15,19,23,28]
private noncomputable def box439 : List (Fin 29) := [4,8,11,13,19,20,24]
private noncomputable def box440 : List (Fin 29) := [1,3,13,18,22,24,28]
private noncomputable def box441 : List (Fin 29) := [4,8,9,13,17,23,25]
private noncomputable def box442 : List (Fin 29) := [3,5,12,13,19,23,27]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(203,box436),(174,box16),(29,box57),(58,box17),(116,box15),(29,box437),(116,box438),(29,box439),(29,box440),(29,box441),(29,box442)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box443 : List (Fin 29) := [1,2,6,15,16,26,28]
private noncomputable def pos82 := box443 :: pos80
private noncomputable def neg82 := box443 :: neg9
private noncomputable def mask82 := fullMask 1 box443 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box443 ||| a) eq80
private noncomputable def box444 : List (Fin 29) := [4,8,9,13,18,21,25]
private noncomputable def box445 : List (Fin 29) := [3,7,11,14,19,23,24]
private noncomputable def box446 : List (Fin 29) := [4,8,11,14,17,21,23]
private noncomputable def box447 : List (Fin 29) := [4,8,10,16,19,20,23]
private noncomputable def box448 : List (Fin 29) := [4,9,10,14,18,21,23]
private noncomputable def box449 : List (Fin 29) := [3,9,11,13,18,20,25]
private noncomputable def box450 : List (Fin 29) := [4,8,11,12,18,22,24]
private noncomputable def box451 : List (Fin 29) := [3,5,11,17,19,24,25]
private noncomputable def box452 : List (Fin 29) := [5,8,11,12,18,19,25]
private noncomputable def box453 : List (Fin 29) := [3,7,12,16,19,22,23]
private noncomputable def box454 : List (Fin 29) := [4,8,12,13,18,21,23]
private noncomputable def box455 : List (Fin 29) := [3,7,10,13,20,22,25]
private noncomputable def box456 : List (Fin 29) := [3,8,10,13,18,22,25]
private noncomputable def box457 : List (Fin 29) := [4,9,11,13,18,21,23]
private noncomputable def box458 : List (Fin 29) := [3,5,11,14,19,22,27]
private noncomputable def box459 : List (Fin 29) := [3,5,10,17,19,21,27]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(116,box57),(58,box16),(58,box444),(406,box443),(58,box445),(232,box15),(58,box446),(29,box447),(29,box448),(29,box449),(58,box450),(58,box451),(58,box452),(58,box453),(116,box454),(116,box455),(29,box456),(58,box457),(29,box458),(29,box459)] [] 406
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box460 : List (Fin 29) := [4,7,8,12,15,17,21]
private noncomputable def pos84 := box460 :: pos82
private noncomputable def neg84 := box460 :: neg9
private noncomputable def mask84 := fullMask 1 box460 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box460 ||| a) eq82
private noncomputable def box461 : List (Fin 29) := [2,3,9,15,22,26,28]
private noncomputable def box462 : List (Fin 29) := [3,6,10,14,17,23,26]
private noncomputable def box463 : List (Fin 29) := [3,6,9,14,18,25,26]
private noncomputable def box464 : List (Fin 29) := [3,6,11,13,20,23,25]
private noncomputable def box465 : List (Fin 29) := [2,6,11,17,19,23,25]
private noncomputable def box466 : List (Fin 29) := [1,3,13,16,22,24,28]
private noncomputable def box467 : List (Fin 29) := [1,3,9,19,23,25,28]
private noncomputable def box468 : List (Fin 29) := [2,9,11,13,18,23,25]
private noncomputable def box469 : List (Fin 29) := [2,7,11,13,18,24,26]
private noncomputable def box470 : List (Fin 29) := [1,9,11,13,21,24,26]
private noncomputable def box471 : List (Fin 29) := [2,6,11,13,20,25,26]
private noncomputable def box472 : List (Fin 29) := [2,9,10,13,19,22,26]
private noncomputable def box473 : List (Fin 29) := [1,4,10,19,22,25,27]
private noncomputable def box474 : List (Fin 29) := [1,4,10,17,22,26,27]
private noncomputable def box475 : List (Fin 29) := [1,3,13,18,22,26,27]
private noncomputable def box476 : List (Fin 29) := [1,4,10,13,22,26,28]
private noncomputable def box477 : List (Fin 29) := [2,6,10,13,18,24,27]
private noncomputable def box478 : List (Fin 29) := [2,6,10,16,19,23,26]
private noncomputable def box479 : List (Fin 29) := [1,5,11,18,22,25,26]
private noncomputable def box480 : List (Fin 29) := [1,3,11,16,22,25,28]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(870,box57),(4234,box17),(11107,box460),(29,box461),(1392,box462),(203,box463),(986,box464),(3045,box465),(3277,box466),(6148,box15),(3045,box467),(203,box468),(58,box469),(58,box470),(609,box471),(2291,box472),(290,box473),(377,box474),(1856,box475),(203,box476),(2436,box477),(3306,box478),(1595,box479),(1189,box480),(812,box16)] [] 11977
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box481 : List (Fin 29) := [3,4,13,15,17,19,23]
private noncomputable def pos86 := box481 :: pos84
private noncomputable def neg86 := box481 :: neg9
private noncomputable def mask86 := fullMask 1 box481 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box481 ||| a) eq84
private noncomputable def box482 : List (Fin 29) := [3,7,8,14,20,23,26]
private noncomputable def box483 : List (Fin 29) := [4,6,9,13,16,25,26]
private noncomputable def box484 : List (Fin 29) := [4,6,9,11,20,24,26]
private noncomputable def box485 : List (Fin 29) := [2,3,8,18,21,26,28]
private noncomputable def box486 : List (Fin 29) := [2,6,11,12,22,25,26]
private noncomputable def box487 : List (Fin 29) := [2,5,8,12,22,24,28]
private noncomputable def box488 : List (Fin 29) := [2,6,8,13,21,25,27]
private noncomputable def box489 : List (Fin 29) := [2,6,8,12,23,26,27]
private noncomputable def box490 : List (Fin 29) := [2,6,8,11,21,24,28]
private noncomputable def box491 : List (Fin 29) := [4,6,9,12,21,22,26]
private noncomputable def box492 : List (Fin 29) := [2,8,9,16,18,22,26]
private noncomputable def box493 : List (Fin 29) := [2,8,9,14,19,23,26]
private noncomputable def box494 : List (Fin 29) := [1,6,8,11,24,26,28]
private noncomputable def box495 : List (Fin 29) := [3,6,9,13,19,24,26]
private noncomputable def box496 : List (Fin 29) := [1,6,9,12,19,26,28]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(58,box482),(290,box15),(232,box17),(261,box57),(348,box16),(493,box481),(58,box483),(29,box484),(29,box485),(145,box486),(87,box487),(29,box488),(29,box489),(174,box490),(29,box491),(87,box492),(29,box493),(29,box494),(29,box495),(58,box496)] [] 609
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box497 : List (Fin 29) := [2,6,8,15,19,22,24]
private noncomputable def pos88 := box497 :: pos86
private noncomputable def neg88 := box497 :: neg9
private noncomputable def mask88 := fullMask 1 box497 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box497 ||| a) eq86
private noncomputable def box498 : List (Fin 29) := [4,6,9,13,17,20,27]
private noncomputable def box499 : List (Fin 29) := [3,4,9,12,20,24,28]
private noncomputable def box500 : List (Fin 29) := [3,8,9,12,17,23,26]
private noncomputable def box501 : List (Fin 29) := [3,5,11,13,17,23,27]
private noncomputable def box502 : List (Fin 29) := [2,4,12,13,21,25,27]
private noncomputable def box503 : List (Fin 29) := [2,4,9,13,19,25,28]
private noncomputable def box504 : List (Fin 29) := [1,4,12,18,21,23,27]
private noncomputable def box505 : List (Fin 29) := [1,4,14,18,21,24,26]
private noncomputable def box506 : List (Fin 29) := [3,4,8,13,18,26,28]
private noncomputable def box507 : List (Fin 29) := [1,4,13,18,21,25,26]
private noncomputable def box508 : List (Fin 29) := [4,6,10,13,17,21,26]
private noncomputable def box509 : List (Fin 29) := [4,6,9,12,17,24,26]
private noncomputable def box510 : List (Fin 29) := [4,6,9,14,18,22,25]
private noncomputable def box511 : List (Fin 29) := [3,7,9,13,16,24,26]
private noncomputable def box512 : List (Fin 29) := [3,6,9,13,19,23,26]
private noncomputable def box513 : List (Fin 29) := [3,4,11,13,20,25,27]
private noncomputable def box514 : List (Fin 29) := [3,4,11,18,20,23,26]
private noncomputable def box515 : List (Fin 29) := [3,4,12,16,18,23,27]
private noncomputable def box516 : List (Fin 29) := [3,4,9,16,23,25,26]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(5945,box16),(7743,box17),(290,box498),(7018,box497),(203,box499),(3132,box500),(2175,box501),(1740,box502),(2204,box503),(841,box504),(4466,box57),(1798,box505),(812,box506),(87,box507),(551,box508),(348,box509),(377,box510),(551,box511),(2378,box512),(1044,box15),(174,box513),(870,box514),(232,box515),(435,box516)] [] 10962
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box517 : List (Fin 29) := [3,5,7,13,19,23,27]
private noncomputable def pos90 := box517 :: pos88
private noncomputable def neg90 := box517 :: neg9
private noncomputable def mask90 := fullMask 1 box517 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box517 ||| a) eq88
private noncomputable def box518 : List (Fin 29) := [2,6,9,12,20,23,27]
private noncomputable def box519 : List (Fin 29) := [4,6,9,13,16,22,26]
private noncomputable def box520 : List (Fin 29) := [3,6,9,14,18,22,26]
private noncomputable def box521 : List (Fin 29) := [2,8,11,15,17,22,24]
private noncomputable def box522 : List (Fin 29) := [3,6,8,12,19,23,27]
private noncomputable def box523 : List (Fin 29) := [2,4,8,12,22,24,28]
private noncomputable def box524 : List (Fin 29) := [2,4,9,12,20,24,28]
private noncomputable def box525 : List (Fin 29) := [2,4,12,17,19,24,26]
private noncomputable def box526 : List (Fin 29) := [2,8,11,13,16,23,25]
private noncomputable def box527 : List (Fin 29) := [3,8,9,13,17,22,25]
private noncomputable def box528 : List (Fin 29) := [2,6,10,15,20,23,25]
private noncomputable def box529 : List (Fin 29) := [2,6,9,13,21,24,26]
private noncomputable def box530 : List (Fin 29) := [2,4,13,17,19,23,26]
private noncomputable def box531 : List (Fin 29) := [1,6,9,12,19,23,28]
private noncomputable def box532 : List (Fin 29) := [4,8,10,12,15,23,24]
private noncomputable def box533 : List (Fin 29) := [2,4,9,18,22,24,26]
private noncomputable def box534 : List (Fin 29) := [1,4,9,17,22,24,27]
private noncomputable def box535 : List (Fin 29) := [3,8,10,13,16,19,26]
private noncomputable def box536 : List (Fin 29) := [3,6,9,12,20,23,26]
private noncomputable def box537 : List (Fin 29) := [4,8,9,13,18,20,24]
private noncomputable def box538 : List (Fin 29) := [3,8,11,13,17,20,24]
private noncomputable def box539 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def box540 : List (Fin 29) := [2,4,8,17,21,24,27]
private noncomputable def box541 : List (Fin 29) := [2,6,12,13,18,23,26]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(6670,box17),(5887,box16),(87,box518),(638,box519),(1247,box520),(435,box521),(2842,box522),(783,box57),(1247,box517),(957,box523),(145,box524),(1131,box525),(609,box526),(986,box527),(87,box528),(1421,box529),(1421,box530),(145,box531),(377,box532),(174,box533),(2349,box534),(783,box535),(609,box536),(116,box537),(203,box538),(348,box539),(609,box540),(493,box541)] [] 7917
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box542 : List (Fin 29) := [1,5,11,12,17,25,27]
private noncomputable def box543 : List (Fin 29) := [1,5,10,17,20,21,26]
private noncomputable def box544 : List (Fin 29) := [1,5,10,16,19,20,27]
private noncomputable def box545 : List (Fin 29) := [2,5,8,15,18,19,28]
private noncomputable def box546 : List (Fin 29) := [0,10,14,16,17,22,23]
private noncomputable def box547 : List (Fin 29) := [4,6,8,11,18,23,25]
private noncomputable def box548 : List (Fin 29) := [2,7,9,16,20,21,23]
private noncomputable def box549 : List (Fin 29) := [0,2,8,14,25,26,28]
private noncomputable def box550 : List (Fin 29) := [0,2,9,14,21,27,28]
private noncomputable def box551 : List (Fin 29) := [0,2,9,13,24,26,28]
private noncomputable def box552 : List (Fin 29) := [0,2,9,13,22,27,28]
private noncomputable def box553 : List (Fin 29) := [0,3,8,13,21,27,28]
private noncomputable def box554 : List (Fin 29) := [3,8,11,14,15,18,22]
private noncomputable def box555 : List (Fin 29) := [4,7,12,13,15,18,22]
private noncomputable def box556 : List (Fin 29) := [3,6,11,13,16,21,24]
private noncomputable def box557 : List (Fin 29) := [0,5,6,17,22,24,28]
private noncomputable def box558 : List (Fin 29) := [2,4,6,17,22,24,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(1943,box542),(6931,box543),(8149,box544),(348,box545),(348,box546),(8845,box547),(348,box548),(5249,box549),(1479,box550),(2639,box551),(1595,box552),(87,box553),(10266,box554),(2900,box555),(6583,box556),(4031,box557),(2175,box558)] [] 15428
private theorem checked92 : leaf92.checkCount tally 6 376740 mask90 pos90 neg9 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq90 checked92
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg9 := SignCertificate.splitExcludes box517 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg9 := SignCertificate.splitExcludes box497 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg9 := SignCertificate.splitExcludes box481 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg9 := SignCertificate.splitExcludes box460 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg9 := SignCertificate.splitExcludes box443 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg9 := SignCertificate.splitExcludes box436 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg9 := SignCertificate.splitExcludes box418 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg9 := SignCertificate.splitExcludes box409 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg9 := SignCertificate.splitExcludes box404 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg9 := SignCertificate.splitExcludes box386 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg9 := SignCertificate.splitExcludes box381 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg9 := SignCertificate.splitExcludes box375 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg9 := SignCertificate.splitExcludes box369 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg9 := SignCertificate.splitExcludes box365 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg9 := SignCertificate.splitExcludes box358 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box351 (by decide) ok62 ok61
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box58 (by decide) ok60 ok11
private noncomputable def box559 : List (Fin 29) := [3,4,11,13,17,19,23]
private noncomputable def pos93 := box559 :: pos9
private noncomputable def neg93 := box559 :: neg0
private noncomputable def mask93 := fullMask 1 box559 ||| mask9
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box559 ||| a) eq9
private noncomputable def box560 : List (Fin 29) := [2,8,9,15,21,25,26]
private noncomputable def box561 : List (Fin 29) := [6,7,12,14,15,23,26]
private noncomputable def box562 : List (Fin 29) := [2,6,8,12,22,26,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(29,box560),(29,box561),(203,box559),(58,box17),(174,box15),(203,box16),(145,box562)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask9 pos9 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos9 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq9 checked94
private noncomputable def box563 : List (Fin 29) := [1,2,5,9,20,24,28]
private noncomputable def pos95 := box563 :: pos93
private noncomputable def neg95 := box563 :: neg0
private noncomputable def mask95 := fullMask 1 box563 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box563 ||| a) eq93
private noncomputable def box564 : List (Fin 29) := [4,11,12,14,17,19,26]
private noncomputable def box565 : List (Fin 29) := [4,6,11,13,19,23,26]
private noncomputable def box566 : List (Fin 29) := [4,6,12,14,17,23,26]
private noncomputable def box567 : List (Fin 29) := [3,8,11,13,17,22,27]
private noncomputable def box568 : List (Fin 29) := [3,6,12,14,17,23,27]
private noncomputable def box569 : List (Fin 29) := [4,8,10,14,15,23,27]
private noncomputable def box570 : List (Fin 29) := [6,8,12,15,18,22,23]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(203,box563),(203,box16),(58,box564),(29,box565),(29,box566),(87,box567),(29,box568),(87,box569),(87,box230),(29,box570)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box571 : List (Fin 29) := [2,4,8,12,13,22,28]
private noncomputable def pos97 := box571 :: pos95
private noncomputable def neg97 := box571 :: neg0
private noncomputable def mask97 : Nat := unionDigits% 29 1 1 seedMask [1,6,11,12,15,19,22] [2,3,6,12,15,22,28] [2,3,8,12,17,23,27] [3,4,6,12,19,22,24] [0,7,10,12,17,22,27] [3,4,11,13,17,19,23] [1,2,5,9,20,24,28] [2,4,8,12,13,22,28]
private theorem cached97 : fullMask 1 box571 ||| mask95 = mask97 := by decide +kernel
private theorem eq97 : fullUnion 1 pos97 = mask97 := (congrArg (fun a => fullMask 1 box571 ||| a) eq95).trans cached97
private noncomputable def box572 : List (Fin 29) := [3,6,13,15,17,23,26]
private noncomputable def box573 : List (Fin 29) := [3,6,11,15,18,23,26]
private noncomputable def box574 : List (Fin 29) := [3,9,12,15,17,19,27]
private noncomputable def box575 : List (Fin 29) := [5,9,12,17,18,19,24]
private noncomputable def box576 : List (Fin 29) := [3,6,10,15,17,23,27]
private noncomputable def box577 : List (Fin 29) := [4,9,13,16,17,20,24]
private noncomputable def box578 : List (Fin 29) := [2,5,15,17,18,23,27]
private noncomputable def box579 : List (Fin 29) := [2,6,11,16,19,24,26]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(551,box571),(58,box17),(493,box15),(667,box16),(116,box572),(406,box573),(29,box574),(29,box575),(58,box576),(58,box577),(29,box578),(29,box579)] [] 609
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box580 : List (Fin 29) := [1,2,4,12,17,26,28]
private noncomputable def pos99 := box580 :: pos97
private noncomputable def neg99 := box580 :: neg0
private noncomputable def mask99 := fullMask 1 box580 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box580 ||| a) eq97
private noncomputable def box581 : List (Fin 29) := [4,7,11,13,15,23,27]
private noncomputable def box582 : List (Fin 29) := [5,8,11,14,19,20,24]
private noncomputable def box583 : List (Fin 29) := [4,6,9,13,19,22,27]
private noncomputable def box584 : List (Fin 29) := [3,6,10,13,21,22,27]
private noncomputable def box585 : List (Fin 29) := [3,8,11,14,22,23,24]
private noncomputable def box586 : List (Fin 29) := [3,8,13,15,18,22,24]
private noncomputable def box587 : List (Fin 29) := [6,9,12,13,15,22,25]
private noncomputable def box588 : List (Fin 29) := [3,6,10,14,19,23,26]
private noncomputable def box589 : List (Fin 29) := [6,8,12,15,19,20,23]
private noncomputable def box590 : List (Fin 29) := [5,6,11,15,20,23,24]
private noncomputable def box591 : List (Fin 29) := [3,7,11,14,16,22,27]
private noncomputable def box592 : List (Fin 29) := [5,9,11,13,16,21,25]
private noncomputable def box593 : List (Fin 29) := [5,9,11,14,16,23,24]
private noncomputable def box594 : List (Fin 29) := [5,9,11,14,19,22,23]
private noncomputable def box595 : List (Fin 29) := [5,8,11,15,19,22,23]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(609,box580),(319,box15),(493,box16),(87,box581),(116,box582),(116,box583),(29,box242),(29,box584),(58,box585),(261,box586),(58,box587),(203,box588),(145,box589),(29,box590),(29,box591),(58,box592),(29,box593),(29,box594),(29,box595)] [(203,box5)] 609
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box596 : List (Fin 29) := [2,4,6,12,19,24,27]
private noncomputable def pos101 := box596 :: pos99
private noncomputable def neg101 := box596 :: neg0
private noncomputable def mask101 := fullMask 1 box596 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box596 ||| a) eq99
private noncomputable def box597 : List (Fin 29) := [4,8,9,14,17,22,26]
private noncomputable def box598 : List (Fin 29) := [6,9,12,13,19,22,23]
private noncomputable def box599 : List (Fin 29) := [3,8,9,13,20,23,26]
private noncomputable def box600 : List (Fin 29) := [2,9,15,16,17,22,25]
private noncomputable def box601 : List (Fin 29) := [3,7,12,14,16,23,26]
private noncomputable def box602 : List (Fin 29) := [3,9,14,16,17,21,24]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(377,box596),(406,box16),(406,box17),(29,box597),(29,box598),(290,box599),(29,box600),(87,box601),(29,box602)] [] 406
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box603 : List (Fin 29) := [1,2,10,16,19,22,25]
private noncomputable def pos103 := box603 :: pos101
private noncomputable def neg103 := box603 :: neg0
private noncomputable def mask103 := fullMask 1 box603 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box603 ||| a) eq101
private noncomputable def box604 : List (Fin 29) := [3,7,8,12,20,23,28]
private noncomputable def box605 : List (Fin 29) := [3,7,8,13,20,24,27]
private noncomputable def box606 : List (Fin 29) := [4,7,8,13,17,24,27]
private noncomputable def box607 : List (Fin 29) := [4,7,8,13,20,24,26]
private noncomputable def box608 : List (Fin 29) := [6,7,9,13,17,21,26]
private noncomputable def box609 : List (Fin 29) := [4,8,11,13,18,22,24]
private noncomputable def box610 : List (Fin 29) := [4,6,10,12,18,23,27]
private noncomputable def box611 : List (Fin 29) := [4,8,12,13,17,23,24]
private noncomputable def box612 : List (Fin 29) := [3,6,9,16,18,23,26]
private noncomputable def box613 : List (Fin 29) := [4,7,12,15,18,20,24]
private noncomputable def box614 : List (Fin 29) := [3,6,9,17,18,21,27]
private noncomputable def box615 : List (Fin 29) := [6,8,9,12,18,21,26]
private noncomputable def box616 : List (Fin 29) := [3,7,9,13,20,23,26]
private noncomputable def box617 : List (Fin 29) := [4,8,9,12,17,24,26]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(580,box17),(609,box603),(29,box604),(174,box605),(116,box606),(116,box607),(58,box608),(29,box15),(29,box609),(203,box610),(29,box611),(232,box612),(29,box613),(87,box614),(29,box615),(87,box616),(87,box617)] [] 609
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box618 : List (Fin 29) := [1,2,4,19,23,24,27]
private noncomputable def pos105 := box618 :: pos103
private noncomputable def neg105 := box618 :: neg0
private noncomputable def mask105 := fullMask 1 box618 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box618 ||| a) eq103
private noncomputable def box619 : List (Fin 29) := [6,8,9,12,17,21,26]
private noncomputable def box620 : List (Fin 29) := [5,8,9,12,17,22,26]
private noncomputable def box621 : List (Fin 29) := [4,8,9,12,18,22,26]
private noncomputable def box622 : List (Fin 29) := [3,7,11,13,16,22,27]
private noncomputable def box623 : List (Fin 29) := [6,9,12,13,18,19,24]
private noncomputable def box624 : List (Fin 29) := [5,8,11,13,17,21,24]
private noncomputable def box625 : List (Fin 29) := [3,8,12,13,19,21,25]
private noncomputable def box626 : List (Fin 29) := [3,6,10,13,17,24,27]
private noncomputable def box627 : List (Fin 29) := [3,6,12,14,18,24,25]
private noncomputable def box628 : List (Fin 29) := [3,8,9,13,18,23,26]
private noncomputable def box629 : List (Fin 29) := [3,7,10,13,17,24,26]
private noncomputable def box630 : List (Fin 29) := [3,9,12,13,17,20,26]
private noncomputable def box631 : List (Fin 29) := [3,8,10,14,16,22,26]
private noncomputable def box632 : List (Fin 29) := [5,7,9,13,16,22,26]
private noncomputable def box633 : List (Fin 29) := [3,6,10,14,19,22,26]
private noncomputable def box634 : List (Fin 29) := [4,7,9,13,17,22,26]
private noncomputable def box635 : List (Fin 29) := [6,8,12,15,16,19,24]
private noncomputable def box636 : List (Fin 29) := [6,8,10,12,16,22,25]
private noncomputable def box637 : List (Fin 29) := [6,8,12,13,17,18,26]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(16240,box17),(16559,box618),(4292,box619),(1044,box620),(116,box621),(10121,box16),(1392,box622),(1479,box623),(754,box624),(3103,box625),(319,box626),(2088,box627),(783,box628),(2030,box399),(261,box629),(2030,box630),(3190,box631),(232,box632),(1421,box633),(6264,box634),(377,box635),(2958,box636),(1653,box637),(1653,box290)] [(4669,box5)] 18270
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box638 : List (Fin 29) := [1,6,9,12,16,22,25]
private noncomputable def pos107 := box638 :: pos105
private noncomputable def neg107 := box638 :: neg0
private noncomputable def mask107 := fullMask 1 box638 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box638 ||| a) eq105
private noncomputable def box639 : List (Fin 29) := [3,4,8,18,20,24,28]
private noncomputable def box640 : List (Fin 29) := [3,4,11,17,19,24,27]
private noncomputable def box641 : List (Fin 29) := [2,4,14,18,19,24,27]
private noncomputable def box642 : List (Fin 29) := [3,4,13,17,18,24,27]
private noncomputable def box643 : List (Fin 29) := [3,5,8,15,21,23,27]
private noncomputable def box644 : List (Fin 29) := [4,8,10,13,19,21,24]
private noncomputable def box645 : List (Fin 29) := [3,8,11,13,17,21,26]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(667,box638),(261,box17),(145,box16),(145,box639),(29,box640),(145,box641),(29,box642),(145,box643),(58,box644),(58,box645)] [] 406
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box646 : List (Fin 29) := [3,4,8,12,17,22,27]
private noncomputable def pos109 := box646 :: pos107
private noncomputable def neg109 := box646 :: neg0
private noncomputable def mask109 := fullMask 1 box646 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box646 ||| a) eq107
private noncomputable def box647 : List (Fin 29) := [1,6,9,15,20,24,28]
private noncomputable def box648 : List (Fin 29) := [1,6,9,16,19,24,28]
private noncomputable def box649 : List (Fin 29) := [2,6,9,17,20,23,26]
private noncomputable def box650 : List (Fin 29) := [2,6,11,13,21,24,26]
private noncomputable def box651 : List (Fin 29) := [5,8,9,13,18,23,24]
private noncomputable def box652 : List (Fin 29) := [2,7,12,13,19,23,26]
private noncomputable def box653 : List (Fin 29) := [3,6,9,14,19,23,26]
private noncomputable def box654 : List (Fin 29) := [2,6,12,15,19,24,25]
private noncomputable def box655 : List (Fin 29) := [2,8,9,15,19,23,26]
private noncomputable def box656 : List (Fin 29) := [4,8,9,14,19,22,24]
private noncomputable def box657 : List (Fin 29) := [2,6,12,18,21,23,24]
private noncomputable def box658 : List (Fin 29) := [2,9,10,13,19,23,26]
private noncomputable def box659 : List (Fin 29) := [2,6,9,13,18,24,28]
private noncomputable def box660 : List (Fin 29) := [1,5,12,18,23,24,26]
private noncomputable def box661 : List (Fin 29) := [4,6,9,13,17,24,26]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(145,box647),(319,box648),(2755,box646),(2262,box17),(2726,box16),(348,box649),(783,box650),(145,box651),(377,box652),(464,box653),(319,box654),(319,box655),(29,box656),(261,box657),(319,box658),(319,box659),(290,box15),(348,box660),(87,box661)] [] 3045
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box662 : List (Fin 29) := [1,3,6,9,21,26,28]
private noncomputable def pos111 := box662 :: pos109
private noncomputable def neg111 := box662 :: neg0
private noncomputable def mask111 := fullMask 1 box662 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box662 ||| a) eq109
private noncomputable def box663 : List (Fin 29) := [4,8,12,14,17,20,23]
private noncomputable def box664 : List (Fin 29) := [4,8,11,14,17,19,24]
private noncomputable def box665 : List (Fin 29) := [4,8,11,13,17,20,24]
private noncomputable def box666 : List (Fin 29) := [4,7,12,13,15,23,25]
private noncomputable def box667 : List (Fin 29) := [2,5,11,15,19,22,27]
private noncomputable def box668 : List (Fin 29) := [2,6,13,14,17,22,27]
private noncomputable def box669 : List (Fin 29) := [2,10,12,14,18,22,24]
private noncomputable def box670 : List (Fin 29) := [3,8,13,14,16,19,26]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(29,box17),(174,box16),(174,box662),(29,box663),(29,box664),(116,box665),(29,box666),(145,box667),(29,box15),(29,box668),(29,box669),(29,box670)] [] 203
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box671 : List (Fin 29) := [4,7,9,12,13,19,23]
private noncomputable def pos113 := box671 :: pos111
private noncomputable def neg113 := box671 :: neg0
private noncomputable def mask113 : Nat := unionDigits% 29 1 1 mask97 [1,2,4,12,17,26,28] [2,4,6,12,19,24,27] [1,2,10,16,19,22,25] [1,2,4,19,23,24,27] [1,6,9,12,16,22,25] [3,4,8,12,17,22,27] [1,3,6,9,21,26,28] [4,7,9,12,13,19,23]
private theorem cached113 : fullMask 1 box671 ||| mask111 = mask113 := by decide +kernel
private theorem eq113 : fullUnion 1 pos113 = mask113 := (congrArg (fun a => fullMask 1 box671 ||| a) eq111).trans cached113
private noncomputable def box672 : List (Fin 29) := [2,5,6,18,21,25,28]
private noncomputable def box673 : List (Fin 29) := [2,4,14,18,19,24,26]
private noncomputable def box674 : List (Fin 29) := [1,5,13,17,21,23,26]
private noncomputable def box675 : List (Fin 29) := [1,3,10,16,21,26,28]
private noncomputable def box676 : List (Fin 29) := [1,3,14,17,22,25,27]
private noncomputable def box677 : List (Fin 29) := [2,3,8,15,22,27,28]
private noncomputable def box678 : List (Fin 29) := [2,6,8,16,20,24,26]
private noncomputable def box679 : List (Fin 29) := [3,6,8,15,19,23,26]
private noncomputable def box680 : List (Fin 29) := [3,6,11,15,18,22,24]
private noncomputable def box681 : List (Fin 29) := [1,6,11,17,18,23,27]
private noncomputable def box682 : List (Fin 29) := [2,6,10,16,17,24,26]
private noncomputable def box683 : List (Fin 29) := [2,6,10,15,18,21,27]
private noncomputable def box684 : List (Fin 29) := [1,4,12,17,21,24,27]
private noncomputable def box685 : List (Fin 29) := [1,3,12,19,22,25,27]
private noncomputable def box686 : List (Fin 29) := [1,5,8,17,22,26,27]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(2378,box672),(261,box673),(23867,box671),(638,box674),(6235,box675),(16182,box17),(12180,box16),(4234,box302),(6322,box676),(870,box303),(1392,box677),(10382,box678),(986,box679),(5075,box680),(696,box681),(4118,box682),(3422,box15),(2552,box683),(2059,box684),(1073,box685),(3567,box686)] [] 26187
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box687 : List (Fin 29) := [4,7,9,10,16,21,25]
private noncomputable def pos115 := box687 :: pos113
private noncomputable def neg115 := box687 :: neg0
private noncomputable def mask115 := fullMask 1 box687 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box687 ||| a) eq113
private noncomputable def box688 : List (Fin 29) := [3,6,8,13,19,22,27]
private noncomputable def box689 : List (Fin 29) := [3,6,8,14,19,22,26]
private noncomputable def box690 : List (Fin 29) := [2,8,12,13,19,22,24]
private noncomputable def box691 : List (Fin 29) := [1,4,13,19,20,24,26]
private noncomputable def box692 : List (Fin 29) := [1,3,12,17,22,24,27]
private noncomputable def box693 : List (Fin 29) := [2,7,8,14,18,23,27]
private noncomputable def box694 : List (Fin 29) := [2,6,8,16,19,23,26]
private noncomputable def box695 : List (Fin 29) := [2,5,9,15,18,23,27]
private noncomputable def box696 : List (Fin 29) := [2,6,11,13,18,23,26]
private noncomputable def box697 : List (Fin 29) := [3,8,9,12,18,22,26]
private noncomputable def box698 : List (Fin 29) := [2,9,12,13,18,19,26]
private noncomputable def box699 : List (Fin 29) := [3,8,9,13,17,23,25]
private noncomputable def box700 : List (Fin 29) := [1,3,13,18,19,23,28]
private noncomputable def box701 : List (Fin 29) := [1,5,9,18,19,24,27]
private noncomputable def box702 : List (Fin 29) := [4,6,9,14,18,23,24]
private noncomputable def box703 : List (Fin 29) := [4,8,12,13,17,19,24]
private noncomputable def box704 : List (Fin 29) := [2,6,8,14,18,24,27]
private noncomputable def box705 : List (Fin 29) := [3,8,10,13,17,23,24]
private noncomputable def box706 : List (Fin 29) := [1,6,9,13,18,24,28]
private noncomputable def box707 : List (Fin 29) := [4,6,8,14,18,21,26]
private noncomputable def box708 : List (Fin 29) := [2,6,8,15,19,24,26]
private noncomputable def box709 : List (Fin 29) := [1,4,8,18,22,26,27]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(5481,box687),(6438,box17),(1537,box16),(1363,box688),(87,box689),(899,box690),(870,box691),(4263,box692),(290,box693),(2581,box694),(638,box695),(2407,box696),(290,box697),(145,box698),(290,box699),(725,box700),(232,box701),(87,box702),(174,box703),(116,box704),(290,box705),(145,box706),(290,box707),(232,box708),(406,box709)] [] 7308
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box710 : List (Fin 29) := [1,9,10,13,19,24,25]
private noncomputable def box711 : List (Fin 29) := [1,9,10,12,20,23,26]
private noncomputable def box712 : List (Fin 29) := [1,8,14,16,18,20,23]
private noncomputable def box713 : List (Fin 29) := [1,9,11,13,16,21,27]
private noncomputable def box714 : List (Fin 29) := [3,5,7,15,19,23,26]
private noncomputable def box715 : List (Fin 29) := [3,5,7,16,20,24,25]
private noncomputable def box716 : List (Fin 29) := [2,4,7,16,21,24,27]
private noncomputable def box717 : List (Fin 29) := [5,8,10,12,17,19,24]
private noncomputable def box718 : List (Fin 29) := [2,4,9,13,19,23,28]
private noncomputable def box719 : List (Fin 29) := [2,4,9,14,18,23,28]
private noncomputable def box720 : List (Fin 29) := [3,9,12,14,17,19,22]
private noncomputable def box721 : List (Fin 29) := [1,6,9,13,22,24,26]
private noncomputable def box722 : List (Fin 29) := [1,4,12,15,22,23,26]
private noncomputable def box723 : List (Fin 29) := [2,6,11,15,17,19,26]
private noncomputable def box724 : List (Fin 29) := [3,6,8,12,19,24,26]
private noncomputable def box725 : List (Fin 29) := [2,6,11,12,19,22,26]
private noncomputable def box726 : List (Fin 29) := [2,6,10,13,17,23,26]
private noncomputable def box727 : List (Fin 29) := [3,6,8,13,17,22,27]
private noncomputable def box728 : List (Fin 29) := [3,6,10,13,17,23,25]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(493,box710),(580,box711),(261,box712),(1276,box713),(725,box714),(725,box715),(1624,box716),(116,box717),(2697,box17),(2523,box16),(464,box718),(1102,box719),(232,box720),(116,box721),(580,box722),(232,box723),(1189,box724),(812,box725),(29,box726),(1363,box727),(522,box728)] [] 4263
private theorem checked117 : leaf117.checkCount tally 6 376740 mask115 pos115 neg0 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq115 checked117
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg0 := SignCertificate.splitExcludes box687 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg0 := SignCertificate.splitExcludes box671 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg0 := SignCertificate.splitExcludes box662 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg0 := SignCertificate.splitExcludes box646 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg0 := SignCertificate.splitExcludes box638 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg0 := SignCertificate.splitExcludes box618 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg0 := SignCertificate.splitExcludes box603 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg0 := SignCertificate.splitExcludes box596 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg0 := SignCertificate.splitExcludes box580 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg0 := SignCertificate.splitExcludes box571 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.splitExcludes box563 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box559 (by decide) ok95 ok94
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box57 (by decide) ok93 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box49 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box42 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box29 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box18 (by decide) ok3 ok2
private noncomputable def box729 : List (Fin 29) := [2,6,9,12,14,18,23]
private noncomputable def pos118 := box729 :: pos0
private noncomputable def neg118 := box729 :: seedNeg
private noncomputable def mask118 := fullMask 1 box729 ||| mask0
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box729 ||| a) eq0
private noncomputable def box730 : List (Fin 29) := [3,4,8,15,22,26,28]
private noncomputable def box731 : List (Fin 29) := [1,4,12,17,21,27,28]
private noncomputable def box732 : List (Fin 29) := [1,4,11,17,22,26,28]
private noncomputable def box733 : List (Fin 29) := [4,5,8,13,20,25,28]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(174,box15),(290,box729),(116,box730),(174,box16),(29,box731),(29,box732),(29,box733)] [] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask0 pos0 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos0 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq0 checked119
private noncomputable def box734 : List (Fin 29) := [3,4,6,12,13,19,28]
private noncomputable def pos120 := box734 :: pos118
private noncomputable def neg120 := box734 :: seedNeg
private noncomputable def mask120 := fullMask 1 box734 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box734 ||| a) eq118
private noncomputable def box735 : List (Fin 29) := [2,8,13,16,17,22,27]
private noncomputable def box736 : List (Fin 29) := [2,8,11,14,22,23,26]
private noncomputable def box737 : List (Fin 29) := [2,10,14,16,17,23,26]
private noncomputable def box738 : List (Fin 29) := [4,9,13,16,17,23,24]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box735),(174,box15),(232,box16),(203,box734),(145,box736),(29,box737),(29,box738)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box739 : List (Fin 29) := [1,2,4,9,15,26,28]
private noncomputable def pos122 := box739 :: pos120
private noncomputable def neg122 := box739 :: seedNeg
private noncomputable def mask122 := fullMask 1 box739 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box739 ||| a) eq120
private noncomputable def box740 : List (Fin 29) := [5,8,12,13,17,23,25]
private noncomputable def box741 : List (Fin 29) := [6,8,12,13,19,23,24]
private noncomputable def box742 : List (Fin 29) := [5,8,12,17,20,22,23]
private noncomputable def box743 : List (Fin 29) := [5,9,12,17,20,21,23]
private noncomputable def box744 : List (Fin 29) := [3,6,13,14,17,23,27]
private noncomputable def box745 : List (Fin 29) := [3,6,11,14,19,22,27]
private noncomputable def box746 : List (Fin 29) := [3,8,13,16,20,22,24]
private noncomputable def box747 : List (Fin 29) := [5,8,13,17,18,20,24]
private noncomputable def box748 : List (Fin 29) := [6,11,12,14,20,22,23]
private noncomputable def box749 : List (Fin 29) := [5,9,12,14,17,23,24]
private noncomputable def box750 : List (Fin 29) := [5,10,11,14,19,21,24]
private noncomputable def box751 : List (Fin 29) := [3,6,11,12,20,24,27]
private noncomputable def box752 : List (Fin 29) := [3,7,12,13,17,23,27]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(58,box15),(406,box739),(58,box740),(348,box16),(87,box741),(87,box742),(29,box743),(29,box744),(232,box745),(58,box746),(116,box747),(29,box748),(29,box749),(29,box750),(29,box751),(58,box752)] [] 406
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box753 : List (Fin 29) := [0,6,11,13,17,22,27]
private noncomputable def pos124 := box753 :: pos122
private noncomputable def neg124 := box753 :: seedNeg
private noncomputable def mask124 := fullMask 1 box753 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box753 ||| a) eq122
private noncomputable def box754 : List (Fin 29) := [2,4,8,14,19,20,24]
private noncomputable def pos125 := box754 :: pos122
private noncomputable def neg125 := box754 :: neg124
private noncomputable def mask125 := fullMask 1 box754 ||| mask122
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box754 ||| a) eq122
private noncomputable def box755 : List (Fin 29) := [4,9,11,14,15,22,27]
private noncomputable def box756 : List (Fin 29) := [3,5,9,12,20,25,28]
private noncomputable def box757 : List (Fin 29) := [3,10,11,12,15,25,28]
private noncomputable def box758 : List (Fin 29) := [3,5,9,14,17,26,28]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(29,box15),(261,box754),(203,box753),(29,box755),(203,box16),(87,box756),(29,box757),(29,box758)] [(29,box11)] 203
private theorem checked126 : leaf126.checkCount tally 6 376740 mask122 pos122 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos122 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq122 checked126
private noncomputable def box759 : List (Fin 29) := [1,3,5,8,20,24,28]
private noncomputable def pos127 := box759 :: pos125
private noncomputable def neg127 := box759 :: neg124
private noncomputable def mask127 := fullMask 1 box759 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box759 ||| a) eq125
private noncomputable def box760 : List (Fin 29) := [7,10,11,14,15,21,26]
private noncomputable def box761 : List (Fin 29) := [8,9,11,14,15,21,26]
private noncomputable def box762 : List (Fin 29) := [4,11,13,15,19,22,23]
private noncomputable def box763 : List (Fin 29) := [4,7,9,14,18,23,26]
private noncomputable def box764 : List (Fin 29) := [2,10,12,14,18,23,26]
private noncomputable def box765 : List (Fin 29) := [4,8,13,15,18,19,26]
private noncomputable def box766 : List (Fin 29) := [4,8,12,15,16,23,25]
private noncomputable def box767 : List (Fin 29) := [4,9,11,15,17,21,25]
private noncomputable def box768 : List (Fin 29) := [4,9,12,15,16,20,26]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(406,box759),(290,box16),(406,box753),(29,box760),(29,box761),(58,box762),(87,box763),(116,box764),(116,box765),(87,box766),(29,box767),(29,box768)] [] 406
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box769 : List (Fin 29) := [2,4,8,12,19,22,26]
private noncomputable def pos129 := box769 :: pos127
private noncomputable def neg129 := box769 :: neg124
private noncomputable def mask129 := fullMask 1 box769 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box769 ||| a) eq127
private noncomputable def box770 : List (Fin 29) := [3,7,11,14,17,20,28]
private noncomputable def box771 : List (Fin 29) := [5,9,12,16,17,20,24]
private noncomputable def box772 : List (Fin 29) := [3,5,10,14,17,24,28]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(261,box15),(377,box753),(406,box16),(667,box769),(58,box770),(58,box771),(87,box772)] [(232,box11)] 406
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box773 : List (Fin 29) := [1,3,6,11,18,22,28]
private noncomputable def pos131 := box773 :: pos129
private noncomputable def neg131 := box773 :: neg124
private noncomputable def mask131 : Nat := unionDigits% 29 1 1 seedMask [0,5,11,14,15,20,28] [2,6,9,12,14,18,23] [3,4,6,12,13,19,28] [1,2,4,9,15,26,28] [2,4,8,14,19,20,24] [1,3,5,8,20,24,28] [2,4,8,12,19,22,26] [1,3,6,11,18,22,28]
private theorem cached131 : fullMask 1 box773 ||| mask129 = mask131 := by decide +kernel
private theorem eq131 : fullUnion 1 pos131 = mask131 := (congrArg (fun a => fullMask 1 box773 ||| a) eq129).trans cached131
private noncomputable def box774 : List (Fin 29) := [2,9,14,15,17,22,26]
private noncomputable def box775 : List (Fin 29) := [4,8,12,13,15,24,26]
private noncomputable def box776 : List (Fin 29) := [4,8,12,14,15,23,26]
private noncomputable def box777 : List (Fin 29) := [5,8,11,13,17,19,27]
private noncomputable def box778 : List (Fin 29) := [4,8,11,13,17,23,25]
private noncomputable def box779 : List (Fin 29) := [4,8,13,15,19,20,24]
private noncomputable def box780 : List (Fin 29) := [4,7,11,15,17,20,26]
private noncomputable def box781 : List (Fin 29) := [4,8,11,14,17,20,26]
private noncomputable def box782 : List (Fin 29) := [5,8,12,15,16,19,26]
private noncomputable def box783 : List (Fin 29) := [2,5,13,15,20,23,27]
private noncomputable def box784 : List (Fin 29) := [2,5,15,17,21,23,26]
private noncomputable def box785 : List (Fin 29) := [4,7,10,13,17,23,26]
private noncomputable def box786 : List (Fin 29) := [4,9,10,13,17,21,26]
private noncomputable def box787 : List (Fin 29) := [4,8,12,15,17,22,24]
private noncomputable def box788 : List (Fin 29) := [2,8,12,16,17,23,26]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(1015,box773),(812,box16),(725,box15),(116,box774),(145,box775),(203,box776),(29,box777),(145,box753),(203,box778),(58,box779),(29,box780),(87,box781),(116,box782),(116,box783),(29,box784),(29,box785),(174,box786),(87,box787),(87,box788)] [] 1015
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box789 : List (Fin 29) := [1,7,10,12,16,18,22]
private noncomputable def pos133 := box789 :: pos131
private noncomputable def neg133 := box789 :: neg124
private noncomputable def mask133 := fullMask 1 box789 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box789 ||| a) eq131
private noncomputable def box790 : List (Fin 29) := [4,5,6,15,25,26,28]
private noncomputable def box791 : List (Fin 29) := [3,5,6,20,24,25,28]
private noncomputable def box792 : List (Fin 29) := [4,5,12,16,20,23,25]
private noncomputable def box793 : List (Fin 29) := [3,4,9,14,21,25,28]
private noncomputable def box794 : List (Fin 29) := [1,4,14,15,22,25,28]
private noncomputable def box795 : List (Fin 29) := [2,4,11,15,21,24,28]
private noncomputable def box796 : List (Fin 29) := [3,4,8,16,21,25,28]
private noncomputable def box797 : List (Fin 29) := [3,4,8,14,23,26,28]
private noncomputable def box798 : List (Fin 29) := [3,6,13,15,19,21,26]
private noncomputable def box799 : List (Fin 29) := [2,6,12,15,19,25,26]
private noncomputable def box800 : List (Fin 29) := [4,6,8,15,20,25,26]
private noncomputable def box801 : List (Fin 29) := [2,6,10,18,21,23,26]
private noncomputable def box802 : List (Fin 29) := [2,4,9,16,20,26,28]
private noncomputable def box803 : List (Fin 29) := [2,6,11,14,21,25,26]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(116,box790),(87,box791),(29,box792),(2030,box789),(232,box753),(1189,box15),(174,box793),(29,box794),(203,box795),(493,box796),(261,box797),(290,box798),(261,box799),(116,box573),(58,box800),(145,box801),(58,box802),(116,box803)] [] 1421
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box804 : List (Fin 29) := [3,6,8,11,12,19,26]
private noncomputable def pos135 := box804 :: pos133
private noncomputable def neg135 := box804 :: neg124
private noncomputable def mask135 := fullMask 1 box804 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box804 ||| a) eq133
private noncomputable def box805 : List (Fin 29) := [2,4,13,15,22,23,28]
private noncomputable def box806 : List (Fin 29) := [2,4,15,17,20,24,27]
private noncomputable def box807 : List (Fin 29) := [2,5,14,16,17,23,28]
private noncomputable def box808 : List (Fin 29) := [4,10,14,16,17,21,23]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(203,box804),(174,box15),(29,box753),(203,box16),(145,box805),(29,box806),(29,box807),(29,box808)] [] 203
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box809 : List (Fin 29) := [2,4,12,14,15,19,24]
private noncomputable def pos137 := box809 :: pos135
private noncomputable def neg137 := box809 :: neg124
private noncomputable def mask137 := fullMask 1 box809 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box809 ||| a) eq135
private noncomputable def box810 : List (Fin 29) := [1,7,9,16,20,23,28]
private noncomputable def box811 : List (Fin 29) := [1,6,9,13,21,26,28]
private noncomputable def box812 : List (Fin 29) := [1,5,8,17,22,25,28]
private noncomputable def box813 : List (Fin 29) := [3,5,8,11,23,26,28]
private noncomputable def box814 : List (Fin 29) := [5,6,9,13,20,23,26]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(580,box809),(406,box16),(116,box810),(87,box811),(261,box753),(145,box15),(58,box812),(232,box813),(58,box814)] [(174,box5),(87,box17)] 406
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box815 : List (Fin 29) := [0,9,12,15,18,19,24]
private noncomputable def pos139 := box815 :: pos137
private noncomputable def neg139 := box815 :: neg124
private noncomputable def mask139 := fullMask 1 box815 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box815 ||| a) eq137
private noncomputable def box816 : List (Fin 29) := [1,3,7,10,20,25,26]
private noncomputable def pos140 := box816 :: pos137
private noncomputable def neg140 := box816 :: neg139
private noncomputable def mask140 := fullMask 1 box816 ||| mask137
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box816 ||| a) eq137
private noncomputable def box817 : List (Fin 29) := [2,6,13,16,17,21,28]
private noncomputable def box818 : List (Fin 29) := [2,5,10,16,20,22,28]
private noncomputable def box819 : List (Fin 29) := [5,6,9,12,16,23,28]
private noncomputable def box820 : List (Fin 29) := [4,7,8,14,16,23,28]
private noncomputable def box821 : List (Fin 29) := [4,8,13,16,18,21,23]
private noncomputable def box822 : List (Fin 29) := [5,8,13,15,17,21,23]
private noncomputable def box823 : List (Fin 29) := [4,5,8,14,19,23,28]
private noncomputable def box824 : List (Fin 29) := [2,4,12,16,19,24,28]
private noncomputable def box825 : List (Fin 29) := [4,6,11,13,16,21,28]
private noncomputable def box826 : List (Fin 29) := [4,5,12,15,16,22,28]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(29,box817),(58,box818),(406,box816),(319,box753),(87,box15),(290,box815),(29,box819),(58,box820),(116,box821),(58,box822),(116,box823),(29,box824),(29,box825),(58,box826)] [] 406
private theorem checked141 : leaf141.checkCount tally 6 376740 mask137 pos137 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos137 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq137 checked141
private noncomputable def box827 : List (Fin 29) := [2,3,5,8,23,26,28]
private noncomputable def pos142 := box827 :: pos140
private noncomputable def neg142 := box827 :: neg139
private noncomputable def mask142 := fullMask 1 box827 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box827 ||| a) eq140
private noncomputable def box828 : List (Fin 29) := [4,7,11,14,17,20,26]
private noncomputable def box829 : List (Fin 29) := [4,6,10,14,16,22,27]
private noncomputable def box830 : List (Fin 29) := [4,7,12,13,17,22,25]
private noncomputable def box831 : List (Fin 29) := [4,7,12,14,20,21,24]
private noncomputable def box832 : List (Fin 29) := [3,10,14,15,16,21,25]
private noncomputable def box833 : List (Fin 29) := [4,9,13,15,19,20,23]
private noncomputable def box834 : List (Fin 29) := [4,8,10,14,17,21,25]
private noncomputable def box835 : List (Fin 29) := [4,6,11,14,16,20,28]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(174,box827),(29,box15),(145,box753),(116,box16),(145,box815),(29,box828),(29,box829),(29,box830),(29,box831),(29,box832),(29,box833),(29,box834),(29,box835)] [] 203
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box836 : List (Fin 29) := [3,4,5,8,20,24,28]
private noncomputable def pos144 := box836 :: pos142
private noncomputable def neg144 := box836 :: neg139
private noncomputable def mask144 := fullMask 1 box836 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box836 ||| a) eq142
private noncomputable def box837 : List (Fin 29) := [2,6,10,15,21,23,26]
private noncomputable def box838 : List (Fin 29) := [5,8,9,14,16,21,26]
private noncomputable def box839 : List (Fin 29) := [7,9,11,14,16,22,23]
private noncomputable def box840 : List (Fin 29) := [3,9,11,14,16,23,25]
private noncomputable def box841 : List (Fin 29) := [3,7,13,14,16,22,26]
private noncomputable def box842 : List (Fin 29) := [2,12,13,14,16,23,26]
private noncomputable def box843 : List (Fin 29) := [2,8,11,14,18,23,26]
private noncomputable def box844 : List (Fin 29) := [2,7,9,14,19,23,27]
private noncomputable def box845 : List (Fin 29) := [2,8,10,14,16,22,28]
private noncomputable def box846 : List (Fin 29) := [4,7,10,13,14,23,28]
private noncomputable def box847 : List (Fin 29) := [4,8,14,15,17,21,23]
private noncomputable def box848 : List (Fin 29) := [4,9,10,14,15,22,26]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(522,box837),(1537,box836),(986,box16),(1450,box753),(986,box815),(29,box838),(58,box839),(58,box840),(29,box841),(493,box842),(203,box843),(174,box844),(58,box845),(29,box846),(87,box847),(29,box848)] [] 1624
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box849 : List (Fin 29) := [1,2,8,13,18,23,28]
private noncomputable def pos146 := box849 :: pos144
private noncomputable def neg146 := box849 :: neg139
private noncomputable def mask146 := fullMask 1 box849 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box849 ||| a) eq144
private noncomputable def box850 : List (Fin 29) := [4,7,10,12,16,24,26]
private noncomputable def box851 : List (Fin 29) := [4,8,10,12,17,21,26]
private noncomputable def box852 : List (Fin 29) := [3,6,11,15,18,21,26]
private noncomputable def box853 : List (Fin 29) := [4,6,12,15,16,21,26]
private noncomputable def box854 : List (Fin 29) := [3,5,12,15,20,24,25]
private noncomputable def box855 : List (Fin 29) := [5,7,11,12,17,22,25]
private noncomputable def box856 : List (Fin 29) := [4,7,11,15,17,20,25]
private noncomputable def box857 : List (Fin 29) := [4,7,10,14,17,21,25]
private noncomputable def box858 : List (Fin 29) := [3,6,11,16,18,22,25]
private noncomputable def box859 : List (Fin 29) := [3,5,9,16,20,22,27]
private noncomputable def box860 : List (Fin 29) := [3,6,10,15,18,22,26]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(203,box849),(29,box815),(87,box15),(29,box16),(58,box753),(58,box850),(29,box851),(58,box852),(29,box853),(29,box854),(29,box855),(29,box856),(58,box857),(29,box858),(58,box859),(29,box860)] [] 203
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box861 : List (Fin 29) := [4,6,8,9,14,19,24]
private noncomputable def pos148 := box861 :: pos146
private noncomputable def neg148 := box861 :: neg139
private noncomputable def mask148 : Nat := unionDigits% 29 1 1 mask131 [1,7,10,12,16,18,22] [3,6,8,11,12,19,26] [2,4,12,14,15,19,24] [1,3,7,10,20,25,26] [2,3,5,8,23,26,28] [3,4,5,8,20,24,28] [1,2,8,13,18,23,28] [4,6,8,9,14,19,24]
private theorem cached148 : fullMask 1 box861 ||| mask146 = mask148 := by decide +kernel
private theorem eq148 : fullUnion 1 pos148 = mask148 := (congrArg (fun a => fullMask 1 box861 ||| a) eq146).trans cached148
private noncomputable def box862 : List (Fin 29) := [2,5,13,16,19,23,26]
private noncomputable def box863 : List (Fin 29) := [1,3,11,16,23,26,28]
private noncomputable def box864 : List (Fin 29) := [1,3,11,18,22,25,28]
private noncomputable def box865 : List (Fin 29) := [3,5,10,13,17,23,28]
private noncomputable def box866 : List (Fin 29) := [3,5,12,14,19,23,26]
private noncomputable def box867 : List (Fin 29) := [2,5,12,15,20,22,27]
private noncomputable def box868 : List (Fin 29) := [2,3,11,15,21,26,28]
private noncomputable def box869 : List (Fin 29) := [2,4,12,15,20,23,28]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(58,box862),(29,box15),(145,box16),(116,box753),(29,box815),(174,box861),(58,box863),(29,box864),(29,box865),(29,box866),(58,box867),(58,box868),(29,box869)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box870 : List (Fin 29) := [2,4,11,13,16,22,26]
private noncomputable def pos150 := box870 :: pos148
private noncomputable def neg150 := box870 :: neg139
private noncomputable def mask150 := fullMask 1 box870 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box870 ||| a) eq148
private noncomputable def box871 : List (Fin 29) := [3,7,8,15,17,21,28]
private noncomputable def box872 : List (Fin 29) := [3,7,10,13,15,22,28]
private noncomputable def box873 : List (Fin 29) := [3,6,8,12,19,23,28]
private noncomputable def box874 : List (Fin 29) := [5,6,8,15,20,23,25]
private noncomputable def box875 : List (Fin 29) := [3,6,8,15,19,21,28]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(203,box870),(29,box753),(174,box15),(58,box815),(145,box16),(29,box871),(29,box872),(116,box873),(29,box874),(29,box875)] [] 203
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box876 : List (Fin 29) := [2,5,6,13,14,23,27]
private noncomputable def pos152 := box876 :: pos150
private noncomputable def neg152 := box876 :: neg139
private noncomputable def mask152 := fullMask 1 box876 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box876 ||| a) eq150
private noncomputable def box877 : List (Fin 29) := [3,4,8,15,18,26,28]
private noncomputable def box878 : List (Fin 29) := [3,4,8,17,22,24,27]
private noncomputable def box879 : List (Fin 29) := [3,4,9,14,20,24,28]
private noncomputable def box880 : List (Fin 29) := [4,8,11,12,15,22,26]
private noncomputable def box881 : List (Fin 29) := [1,3,11,17,21,25,28]
private noncomputable def box882 : List (Fin 29) := [3,8,11,12,17,22,26]
private noncomputable def box883 : List (Fin 29) := [4,8,9,11,18,20,28]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(232,box16),(116,box815),(29,box877),(29,box878),(58,box879),(58,box880),(203,box876),(58,box881),(29,box882),(29,box883)] [] 203
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box884 : List (Fin 29) := [2,3,5,11,22,26,28]
private noncomputable def pos154 := box884 :: pos152
private noncomputable def neg154 := box884 :: neg139
private noncomputable def mask154 := fullMask 1 box884 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box884 ||| a) eq152
private noncomputable def box885 : List (Fin 29) := [4,6,8,13,15,24,28]
private noncomputable def box886 : List (Fin 29) := [4,7,9,12,15,23,27]
private noncomputable def box887 : List (Fin 29) := [2,6,8,14,20,24,27]
private noncomputable def box888 : List (Fin 29) := [3,6,8,14,19,22,27]
private noncomputable def box889 : List (Fin 29) := [4,8,10,14,16,20,25]
private noncomputable def box890 : List (Fin 29) := [4,6,9,15,17,21,26]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(29,box15),(87,box753),(116,box815),(174,box16),(29,box885),(174,box884),(87,box663),(29,box886),(29,box887),(29,box888),(29,box889),(29,box890)] [] 203
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box891 : List (Fin 29) := [3,5,8,10,12,22,28]
private noncomputable def pos156 := box891 :: pos154
private noncomputable def neg156 := box891 :: neg139
private noncomputable def mask156 := fullMask 1 box891 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box891 ||| a) eq154
private noncomputable def box892 : List (Fin 29) := [2,6,9,16,20,22,26]
private noncomputable def box893 : List (Fin 29) := [2,4,7,16,20,26,28]
private noncomputable def box894 : List (Fin 29) := [3,6,13,14,17,20,26]
private noncomputable def box895 : List (Fin 29) := [2,6,13,14,19,23,25]
private noncomputable def box896 : List (Fin 29) := [3,4,14,17,20,23,25]
private noncomputable def box897 : List (Fin 29) := [1,4,14,16,20,24,27]
private noncomputable def box898 : List (Fin 29) := [2,4,11,15,20,24,27]
private noncomputable def box899 : List (Fin 29) := [1,4,13,15,20,26,27]
private noncomputable def box900 : List (Fin 29) := [2,4,13,17,21,23,26]
private noncomputable def box901 : List (Fin 29) := [1,7,14,15,17,23,26]
private noncomputable def box902 : List (Fin 29) := [1,4,15,17,20,23,27]
private noncomputable def box903 : List (Fin 29) := [4,7,8,15,19,20,26]
private noncomputable def box904 : List (Fin 29) := [4,7,9,15,17,19,26]
private noncomputable def box905 : List (Fin 29) := [2,4,8,15,19,26,28]
private noncomputable def box906 : List (Fin 29) := [3,6,9,15,18,23,25]
private noncomputable def box907 : List (Fin 29) := [3,7,9,14,17,21,26]
private noncomputable def box908 : List (Fin 29) := [2,6,9,14,20,24,26]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(1189,box15),(2001,box815),(2349,box753),(4292,box891),(348,box892),(435,box893),(3741,box16),(319,box894),(1073,box895),(29,box896),(957,box897),(580,box898),(29,box899),(1537,box900),(319,box901),(377,box902),(435,box903),(348,box904),(754,box905),(638,box906),(203,box907),(754,box908)] [] 5481
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box909 : List (Fin 29) := [4,7,10,12,15,17,23]
private noncomputable def pos158 := box909 :: pos156
private noncomputable def neg158 := box909 :: neg139
private noncomputable def mask158 := fullMask 1 box909 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box909 ||| a) eq156
private noncomputable def box910 : List (Fin 29) := [2,5,8,13,19,25,28]
private noncomputable def box911 : List (Fin 29) := [3,5,8,17,19,23,26]
private noncomputable def box912 : List (Fin 29) := [1,4,8,16,20,26,28]
private noncomputable def box913 : List (Fin 29) := [2,6,9,16,19,22,26]
private noncomputable def box914 : List (Fin 29) := [3,6,11,13,19,21,25]
private noncomputable def box915 : List (Fin 29) := [2,3,8,16,21,26,28]
private noncomputable def box916 : List (Fin 29) := [2,3,13,18,22,24,26]
private noncomputable def box917 : List (Fin 29) := [1,3,11,16,21,24,28]
private noncomputable def box918 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box919 : List (Fin 29) := [3,6,9,14,19,22,25]
private noncomputable def box920 : List (Fin 29) := [1,3,12,18,21,23,28]
private noncomputable def box921 : List (Fin 29) := [2,6,12,14,19,21,26]
private noncomputable def box922 : List (Fin 29) := [2,8,11,13,18,22,25]
private noncomputable def box923 : List (Fin 29) := [1,3,11,18,20,24,28]
private noncomputable def box924 : List (Fin 29) := [1,5,11,19,20,23,26]
private noncomputable def box925 : List (Fin 29) := [2,5,11,19,20,21,26]
private noncomputable def box926 : List (Fin 29) := [2,6,11,15,18,21,26]
private noncomputable def box927 : List (Fin 29) := [1,6,13,15,19,22,26]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(783,box15),(435,box753),(435,box16),(29,box815),(319,box910),(1015,box909),(29,box911),(203,box912),(116,box913),(58,box914),(348,box915),(145,box916),(116,box917),(29,box918),(290,box919),(87,box920),(116,box921),(87,box922),(145,box923),(58,box924),(29,box925),(29,box926),(145,box927)] [] 1218
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box928 : List (Fin 29) := [2,5,8,16,20,23,25]
private noncomputable def pos160 := box928 :: pos158
private noncomputable def neg160 := box928 :: neg139
private noncomputable def mask160 := fullMask 1 box928 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box928 ||| a) eq158
private noncomputable def box929 : List (Fin 29) := [2,6,7,12,19,25,28]
private noncomputable def box930 : List (Fin 29) := [3,7,8,12,18,23,26]
private noncomputable def box931 : List (Fin 29) := [4,6,11,14,16,19,26]
private noncomputable def box932 : List (Fin 29) := [1,4,8,15,22,24,28]
private noncomputable def box933 : List (Fin 29) := [1,5,8,14,19,25,28]
private noncomputable def box934 : List (Fin 29) := [2,7,11,14,16,22,26]
private noncomputable def box935 : List (Fin 29) := [3,8,11,13,15,20,26]
private noncomputable def box936 : List (Fin 29) := [2,3,10,15,18,25,28]
private noncomputable def box937 : List (Fin 29) := [3,5,9,15,19,21,26]
private noncomputable def box938 : List (Fin 29) := [1,4,10,15,20,23,28]
private noncomputable def box939 : List (Fin 29) := [3,5,10,12,16,23,28]
private noncomputable def box940 : List (Fin 29) := [2,4,12,15,19,21,28]
private noncomputable def box941 : List (Fin 29) := [3,8,10,12,19,21,24]
private noncomputable def box942 : List (Fin 29) := [4,7,10,12,15,20,27]
private noncomputable def box943 : List (Fin 29) := [2,4,9,16,19,24,27]
private noncomputable def box944 : List (Fin 29) := [2,7,10,14,17,21,26]
private noncomputable def box945 : List (Fin 29) := [2,4,8,14,21,26,27]
private noncomputable def box946 : List (Fin 29) := [3,6,9,13,18,21,26]
private noncomputable def box947 : List (Fin 29) := [2,4,10,13,18,25,28]
private noncomputable def box948 : List (Fin 29) := [3,6,10,13,18,21,25]
private noncomputable def box949 : List (Fin 29) := [3,4,7,14,19,25,28]
private noncomputable def box950 : List (Fin 29) := [1,4,10,14,20,24,28]
private noncomputable def box951 : List (Fin 29) := [1,4,9,14,21,24,28]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(1856,box929),(15950,box930),(2378,box931),(4408,box932),(1740,box933),(49010,box753),(32741,box928),(24360,box815),(8584,box16),(5858,box934),(2030,box935),(1015,box936),(16762,box937),(2552,box938),(8033,box939),(1044,box940),(928,box941),(7105,box942),(1682,box943),(11397,box944),(1479,box945),(3422,box946),(2204,box947),(2610,box948),(8526,box949),(14848,box950),(13050,box951)] [] 59276
private theorem checked161 : leaf161.checkCount tally 6 376740 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box952 : List (Fin 29) := [1,5,10,13,19,21,27]
private noncomputable def box953 : List (Fin 29) := [1,5,10,12,16,23,28]
private noncomputable def box954 : List (Fin 29) := [1,5,6,11,21,26,28]
private noncomputable def box955 : List (Fin 29) := [2,5,10,13,18,23,26]
private noncomputable def box956 : List (Fin 29) := [0,6,8,13,17,24,28]
private noncomputable def box957 : List (Fin 29) := [0,6,8,15,18,24,27]
private noncomputable def box958 : List (Fin 29) := [0,6,9,11,18,24,28]
private noncomputable def box959 : List (Fin 29) := [3,4,9,15,18,19,27]
private noncomputable def box960 : List (Fin 29) := [2,4,13,17,18,20,25]
private noncomputable def box961 : List (Fin 29) := [2,3,4,19,22,25,28]
private noncomputable def box962 : List (Fin 29) := [3,4,13,15,16,22,25]
private noncomputable def box963 : List (Fin 29) := [7,8,9,12,15,20,21]
private noncomputable def box964 : List (Fin 29) := [7,9,11,12,14,17,22]
private noncomputable def box965 : List (Fin 29) := [0,3,14,17,20,25,26]
private noncomputable def box966 : List (Fin 29) := [1,3,11,17,21,22,26]
private noncomputable def leaf162 : SignCertificate.Tree 29 := .leaf [(3886,box952),(1363,box953),(957,box954),(4118,box955),(1160,box956),(3654,box957),(1972,box958),(377,box959),(1334,box960),(2465,box961),(2987,box962),(3103,box963),(2581,box964),(1131,box965),(1711,box966)] [] 7917
private theorem checked162 : leaf162.checkCount tally 6 376740 mask160 pos160 neg139 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf162 thresholdOK eq160 checked162
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 neg139 := SignCertificate.splitExcludes box928 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 neg139 := SignCertificate.splitExcludes box909 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 neg139 := SignCertificate.splitExcludes box891 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 neg139 := SignCertificate.splitExcludes box884 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 neg139 := SignCertificate.splitExcludes box876 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 neg139 := SignCertificate.splitExcludes box870 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 neg139 := SignCertificate.splitExcludes box861 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 neg139 := SignCertificate.splitExcludes box849 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 neg139 := SignCertificate.splitExcludes box836 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 neg139 := SignCertificate.splitExcludes box827 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.splitExcludes box816 (by decide) ok142 ok141
private noncomputable def box967 : List (Fin 29) := [2,4,8,12,15,22,28]
private noncomputable def pos163 := box967 :: pos139
private noncomputable def neg163 := box967 :: neg124
private noncomputable def mask163 := fullMask 1 box967 ||| mask139
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box967 ||| a) eq139
private noncomputable def box968 : List (Fin 29) := [3,6,10,18,19,21,26]
private noncomputable def box969 : List (Fin 29) := [5,8,9,15,17,21,25]
private noncomputable def box970 : List (Fin 29) := [5,7,12,15,18,20,24]
private noncomputable def box971 : List (Fin 29) := [3,6,13,16,20,23,24]
private noncomputable def box972 : List (Fin 29) := [1,9,14,15,19,23,26]
private noncomputable def box973 : List (Fin 29) := [3,6,11,13,19,23,26]
private noncomputable def box974 : List (Fin 29) := [3,6,14,16,19,20,26]
private noncomputable def box975 : List (Fin 29) := [3,11,14,15,17,19,26]
private noncomputable def box976 : List (Fin 29) := [3,5,14,16,17,24,26]
private noncomputable def leaf164 : SignCertificate.Tree 29 := .leaf [(29,box968),(58,box969),(203,box753),(812,box15),(1015,box967),(87,box970),(58,box971),(29,box972),(986,box16),(667,box973),(58,box974),(145,box975),(58,box976)] [] 1015
private theorem checked164 : leaf164.checkCount tally 6 376740 mask139 pos139 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 28 6 pos139 neg163 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf164 thresholdOK eq139 checked164
private noncomputable def box977 : List (Fin 29) := [3,5,9,12,14,19,26]
private noncomputable def pos165 := box977 :: pos163
private noncomputable def neg165 := box977 :: neg124
private noncomputable def mask165 := fullMask 1 box977 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box977 ||| a) eq163
private noncomputable def box978 : List (Fin 29) := [2,4,8,19,21,24,28]
private noncomputable def box979 : List (Fin 29) := [2,4,12,13,23,24,28]
private noncomputable def box980 : List (Fin 29) := [2,7,12,14,15,24,28]
private noncomputable def box981 : List (Fin 29) := [6,8,13,14,15,22,24]
private noncomputable def box982 : List (Fin 29) := [4,7,12,15,19,20,24]
private noncomputable def leaf166 : SignCertificate.Tree 29 := .leaf [(406,box977),(406,box753),(406,box16),(290,box978),(58,box869),(29,box979),(29,box980),(29,box981),(29,box982)] [] 406
private theorem checked166 : leaf166.checkCount tally 6 376740 mask163 pos163 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 28 6 pos163 neg165 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf166 thresholdOK eq163 checked166
private noncomputable def box983 : List (Fin 29) := [1,3,6,10,16,25,28]
private noncomputable def pos167 := box983 :: pos165
private noncomputable def neg167 := box983 :: neg124
private noncomputable def mask167 := fullMask 1 box983 ||| mask165
private theorem eq167 : fullUnion 1 pos167 = mask167 := congrArg (fun a => fullMask 1 box983 ||| a) eq165
private noncomputable def box984 : List (Fin 29) := [4,9,13,15,17,20,23]
private noncomputable def box985 : List (Fin 29) := [4,9,12,14,17,20,24]
private noncomputable def box986 : List (Fin 29) := [2,9,14,15,19,22,24]
private noncomputable def box987 : List (Fin 29) := [4,7,9,12,19,22,26]
private noncomputable def box988 : List (Fin 29) := [4,8,12,14,18,22,23]
private noncomputable def box989 : List (Fin 29) := [5,8,12,15,17,19,24]
private noncomputable def box990 : List (Fin 29) := [2,8,12,13,18,21,27]
private noncomputable def box991 : List (Fin 29) := [2,8,11,13,19,21,27]
private noncomputable def box992 : List (Fin 29) := [2,5,13,15,20,23,26]
private noncomputable def box993 : List (Fin 29) := [4,7,11,15,19,22,23]
private noncomputable def box994 : List (Fin 29) := [4,7,11,14,17,22,24]
private noncomputable def box995 : List (Fin 29) := [2,8,15,17,19,21,24]
private noncomputable def box996 : List (Fin 29) := [2,8,12,18,19,22,24]
private noncomputable def leaf168 : SignCertificate.Tree 29 := .leaf [(406,box983),(174,box16),(29,box753),(203,box15),(58,box984),(29,box985),(29,box986),(87,box987),(116,box988),(58,box989),(87,box990),(87,box991),(145,box992),(87,box993),(29,box994),(29,box995),(29,box996)] [] 406
private theorem checked168 : leaf168.checkCount tally 6 376740 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 28 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box997 : List (Fin 29) := [1,3,8,12,19,23,28]
private noncomputable def pos169 := box997 :: pos167
private noncomputable def neg169 := box997 :: neg124
private noncomputable def mask169 : Nat := unionDigits% 29 1 1 mask131 [1,7,10,12,16,18,22] [3,6,8,11,12,19,26] [2,4,12,14,15,19,24] [0,9,12,15,18,19,24] [2,4,8,12,15,22,28] [3,5,9,12,14,19,26] [1,3,6,10,16,25,28] [1,3,8,12,19,23,28]
private theorem cached169 : fullMask 1 box997 ||| mask167 = mask169 := by decide +kernel
private theorem eq169 : fullUnion 1 pos169 = mask169 := (congrArg (fun a => fullMask 1 box997 ||| a) eq167).trans cached169
private noncomputable def box998 : List (Fin 29) := [2,5,10,15,21,24,26]
private noncomputable def box999 : List (Fin 29) := [2,5,10,15,17,24,28]
private noncomputable def box1000 : List (Fin 29) := [2,5,10,14,19,24,27]
private noncomputable def box1001 : List (Fin 29) := [2,5,11,17,21,24,25]
private noncomputable def box1002 : List (Fin 29) := [5,8,9,15,16,20,26]
private noncomputable def box1003 : List (Fin 29) := [4,5,12,14,18,22,26]
private noncomputable def box1004 : List (Fin 29) := [4,7,11,14,15,22,26]
private noncomputable def box1005 : List (Fin 29) := [4,6,9,15,18,21,26]
private noncomputable def box1006 : List (Fin 29) := [4,6,10,14,17,21,26]
private noncomputable def box1007 : List (Fin 29) := [2,6,11,14,18,25,26]
private noncomputable def box1008 : List (Fin 29) := [2,6,11,15,20,24,25]
private noncomputable def box1009 : List (Fin 29) := [5,6,10,15,17,20,26]
private noncomputable def box1010 : List (Fin 29) := [5,6,11,15,18,20,25]
private noncomputable def box1011 : List (Fin 29) := [4,5,12,15,17,22,26]
private noncomputable def box1012 : List (Fin 29) := [3,6,9,16,17,24,26]
private noncomputable def box1013 : List (Fin 29) := [4,5,10,16,17,23,26]
private noncomputable def box1014 : List (Fin 29) := [4,9,11,14,15,20,26]
private noncomputable def box1015 : List (Fin 29) := [4,9,12,15,16,20,24]
private noncomputable def leaf170 : SignCertificate.Tree 29 := .leaf [(58,box998),(29,box999),(29,box1000),(29,box1001),(29,box1002),(986,box997),(493,box15),(493,box753),(725,box16),(87,box1003),(174,box1004),(87,box1005),(116,box1006),(58,box1007),(145,box1008),(29,box1009),(58,box1010),(145,box1011),(116,box634),(29,box1012),(29,box1013),(58,box1014),(203,box1015)] [] 1015
private theorem checked170 : leaf170.checkCount tally 6 376740 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 28 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1016 : List (Fin 29) := [1,2,5,15,20,26,28]
private noncomputable def pos171 := box1016 :: pos169
private noncomputable def neg171 := box1016 :: neg124
private noncomputable def mask171 := fullMask 1 box1016 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box1016 ||| a) eq169
private noncomputable def box1017 : List (Fin 29) := [4,7,12,14,18,21,23]
private noncomputable def box1018 : List (Fin 29) := [3,8,11,12,18,23,25]
private noncomputable def box1019 : List (Fin 29) := [4,7,9,11,16,23,27]
private noncomputable def box1020 : List (Fin 29) := [4,8,12,15,17,19,24]
private noncomputable def box1021 : List (Fin 29) := [3,7,9,12,16,23,28]
private noncomputable def box1022 : List (Fin 29) := [3,6,10,14,19,23,25]
private noncomputable def box1023 : List (Fin 29) := [4,9,10,13,17,21,24]
private noncomputable def box1024 : List (Fin 29) := [4,8,10,13,17,22,24]
private noncomputable def box1025 : List (Fin 29) := [3,9,12,14,17,21,24]
private noncomputable def box1026 : List (Fin 29) := [4,8,10,14,16,22,24]
private noncomputable def box1027 : List (Fin 29) := [5,8,10,14,19,20,23]
private noncomputable def box1028 : List (Fin 29) := [3,8,9,12,16,24,27]
private noncomputable def box1029 : List (Fin 29) := [3,6,9,14,19,21,27]
private noncomputable def box1030 : List (Fin 29) := [4,6,8,12,19,23,27]
private noncomputable def box1031 : List (Fin 29) := [3,8,11,13,18,23,24]
private noncomputable def box1032 : List (Fin 29) := [4,9,12,14,16,19,25]
private noncomputable def box1033 : List (Fin 29) := [4,7,9,14,19,22,24]
private noncomputable def leaf172 : SignCertificate.Tree 29 := .leaf [(29,box1017),(232,box753),(232,box16),(377,box1016),(58,box1018),(29,box1019),(29,box1020),(29,box1021),(29,box134),(58,box1022),(29,box1023),(29,box1024),(87,box1025),(29,box1026),(29,box1027),(29,box1028),(29,box1029),(87,box1030),(87,box1031),(58,box1032),(87,box1033)] [] 406
private theorem checked172 : leaf172.checkCount tally 6 376740 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 28 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1034 : List (Fin 29) := [2,4,8,9,15,26,28]
private noncomputable def pos173 := box1034 :: pos171
private noncomputable def neg173 := box1034 :: neg124
private noncomputable def mask173 := fullMask 1 box1034 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1034 ||| a) eq171
private noncomputable def box1035 : List (Fin 29) := [3,11,12,13,18,20,24]
private noncomputable def box1036 : List (Fin 29) := [4,9,12,13,17,20,23]
private noncomputable def box1037 : List (Fin 29) := [3,6,12,14,18,23,24]
private noncomputable def box1038 : List (Fin 29) := [3,5,12,16,20,22,24]
private noncomputable def box1039 : List (Fin 29) := [3,5,11,18,20,22,24]
private noncomputable def box1040 : List (Fin 29) := [3,5,12,14,20,22,25]
private noncomputable def box1041 : List (Fin 29) := [2,5,13,14,18,21,28]
private noncomputable def box1042 : List (Fin 29) := [3,8,11,17,19,20,23]
private noncomputable def box1043 : List (Fin 29) := [5,8,13,14,16,19,23]
private noncomputable def box1044 : List (Fin 29) := [1,7,13,14,19,23,26]
private noncomputable def box1045 : List (Fin 29) := [3,5,14,15,19,23,24]
private noncomputable def leaf174 : SignCertificate.Tree 29 := .leaf [(87,box15),(551,box16),(522,box753),(58,box1035),(58,box1036),(551,box1034),(87,box1037),(29,box1038),(290,box1039),(58,box1040),(58,box1041),(29,box1042),(29,box1043),(58,box1044),(58,box1045)] [] 609
private theorem checked174 : leaf174.checkCount tally 6 376740 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 28 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1046 : List (Fin 29) := [4,7,8,10,15,21,23]
private noncomputable def pos175 := box1046 :: pos173
private noncomputable def neg175 := box1046 :: neg124
private noncomputable def mask175 := fullMask 1 box1046 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1046 ||| a) eq173
private noncomputable def box1047 : List (Fin 29) := [2,3,13,17,19,23,28]
private noncomputable def box1048 : List (Fin 29) := [4,6,12,14,18,19,25]
private noncomputable def box1049 : List (Fin 29) := [2,5,9,12,19,25,28]
private noncomputable def box1050 : List (Fin 29) := [2,6,9,15,18,23,26]
private noncomputable def box1051 : List (Fin 29) := [3,8,9,14,17,20,26]
private noncomputable def box1052 : List (Fin 29) := [1,3,12,16,20,25,28]
private noncomputable def box1053 : List (Fin 29) := [1,5,13,16,19,24,26]
private noncomputable def box1054 : List (Fin 29) := [2,8,11,12,18,22,26]
private noncomputable def box1055 : List (Fin 29) := [2,5,12,14,19,23,26]
private noncomputable def box1056 : List (Fin 29) := [1,4,11,16,19,24,28]
private noncomputable def box1057 : List (Fin 29) := [2,4,9,16,19,24,28]
private noncomputable def box1058 : List (Fin 29) := [2,5,13,16,19,22,25]
private noncomputable def box1059 : List (Fin 29) := [1,5,9,15,19,24,28]
private noncomputable def leaf176 : SignCertificate.Tree 29 := .leaf [(58,box1047),(290,box753),(116,box15),(116,box16),(290,box1046),(29,box1048),(29,box1049),(87,box1050),(87,box1051),(203,box1052),(29,box1053),(29,box1054),(116,box1055),(58,box328),(29,box1056),(58,box1057),(29,box1058),(29,box1059)] [] 406
private theorem checked176 : leaf176.checkCount tally 6 376740 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 28 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1060 : List (Fin 29) := [4,7,9,12,15,20,26]
private noncomputable def pos177 := box1060 :: pos175
private noncomputable def neg177 := box1060 :: neg124
private noncomputable def mask177 := fullMask 1 box1060 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1060 ||| a) eq175
private noncomputable def box1061 : List (Fin 29) := [3,6,11,13,19,20,25]
private noncomputable def box1062 : List (Fin 29) := [1,6,12,14,16,22,28]
private noncomputable def box1063 : List (Fin 29) := [1,6,9,14,17,23,28]
private noncomputable def box1064 : List (Fin 29) := [1,5,12,15,19,24,26]
private noncomputable def box1065 : List (Fin 29) := [2,4,12,15,20,23,26]
private noncomputable def box1066 : List (Fin 29) := [4,8,12,13,16,19,24]
private noncomputable def box1067 : List (Fin 29) := [2,4,8,15,21,23,28]
private noncomputable def box1068 : List (Fin 29) := [2,4,8,14,21,24,28]
private noncomputable def box1069 : List (Fin 29) := [3,5,9,15,18,23,25]
private noncomputable def box1070 : List (Fin 29) := [3,5,8,12,18,23,28]
private noncomputable def box1071 : List (Fin 29) := [2,5,8,14,18,23,28]
private noncomputable def box1072 : List (Fin 29) := [2,4,10,14,19,23,28]
private noncomputable def box1073 : List (Fin 29) := [1,3,9,16,22,24,28]
private noncomputable def box1074 : List (Fin 29) := [3,4,12,16,19,21,26]
private noncomputable def box1075 : List (Fin 29) := [2,8,11,14,16,19,27]
private noncomputable def box1076 : List (Fin 29) := [2,6,10,15,19,21,25]
private noncomputable def box1077 : List (Fin 29) := [3,8,9,13,19,20,25]
private noncomputable def box1078 : List (Fin 29) := [2,7,9,12,19,23,26]
private noncomputable def box1079 : List (Fin 29) := [3,5,9,13,19,23,26]
private noncomputable def box1080 : List (Fin 29) := [1,3,12,16,20,25,27]
private noncomputable def box1081 : List (Fin 29) := [3,8,11,12,17,20,25]
private noncomputable def box1082 : List (Fin 29) := [3,5,8,14,19,24,26]
private noncomputable def leaf178 : SignCertificate.Tree 29 := .leaf [(1363,box1061),(31813,box16),(11252,box15),(696,box1062),(1769,box1063),(40136,box753),(6960,box1064),(7308,box1065),(2378,box1066),(6728,box1067),(1479,box1068),(19401,box1060),(3567,box1069),(4292,box1070),(13717,box1071),(12151,box1072),(12557,box1073),(3944,box1074),(406,box1075),(9425,box1076),(6844,box538),(986,box1077),(2175,box1078),(1682,box1079),(1595,box1080),(4640,box1081),(11919,box1082)] [] 53389
private theorem checked178 : leaf178.checkCount tally 6 376740 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 28 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1083 : List (Fin 29) := [1,6,8,10,17,24,28]
private noncomputable def box1084 : List (Fin 29) := [1,6,7,19,20,21,26]
private noncomputable def box1085 : List (Fin 29) := [1,6,7,15,19,23,26]
private noncomputable def box1086 : List (Fin 29) := [1,5,9,15,17,20,28]
private noncomputable def box1087 : List (Fin 29) := [2,6,7,12,20,23,26]
private noncomputable def box1088 : List (Fin 29) := [0,6,7,15,20,23,28]
private noncomputable def box1089 : List (Fin 29) := [0,6,7,16,21,23,27]
private noncomputable def box1090 : List (Fin 29) := [0,6,8,11,21,24,28]
private noncomputable def box1091 : List (Fin 29) := [0,6,8,14,18,26,27]
private noncomputable def box1092 : List (Fin 29) := [2,4,12,14,17,22,26]
private noncomputable def box1093 : List (Fin 29) := [3,4,12,13,18,21,25]
private noncomputable def box1094 : List (Fin 29) := [3,4,10,13,19,22,25]
private noncomputable def box1095 : List (Fin 29) := [3,4,9,14,19,22,25]
private noncomputable def box1096 : List (Fin 29) := [8,9,11,13,14,16,22]
private noncomputable def box1097 : List (Fin 29) := [6,10,11,13,16,18,19]
private noncomputable def box1098 : List (Fin 29) := [2,3,10,15,18,22,27]
private noncomputable def box1099 : List (Fin 29) := [0,2,10,16,23,25,27]
private noncomputable def leaf179 : SignCertificate.Tree 29 := .leaf [(1305,box1083),(348,box1084),(203,box1085),(2813,box1086),(1160,box1087),(348,box1088),(3016,box1089),(203,box1090),(551,box1091),(2407,box1092),(1102,box1093),(1798,box1094),(1218,box1095),(1247,box1096),(522,box1097),(551,box1098),(551,box1099)] [] 4669
private theorem checked179 : leaf179.checkCount tally 6 376740 mask177 pos177 neg124 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 28 6 pos177 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf179 thresholdOK eq177 checked179
private theorem ok177 : SignCertificate.Excludes 28 6 pos175 neg124 := SignCertificate.splitExcludes box1060 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 28 6 pos173 neg124 := SignCertificate.splitExcludes box1046 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 28 6 pos171 neg124 := SignCertificate.splitExcludes box1034 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 28 6 pos169 neg124 := SignCertificate.splitExcludes box1016 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 28 6 pos167 neg124 := SignCertificate.splitExcludes box997 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 28 6 pos165 neg124 := SignCertificate.splitExcludes box983 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 28 6 pos163 neg124 := SignCertificate.splitExcludes box977 (by decide) ok167 ok166
private theorem ok163 : SignCertificate.Excludes 28 6 pos139 neg124 := SignCertificate.splitExcludes box967 (by decide) ok165 ok164
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg124 := SignCertificate.splitExcludes box815 (by decide) ok163 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg124 := SignCertificate.splitExcludes box809 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg124 := SignCertificate.splitExcludes box804 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg124 := SignCertificate.splitExcludes box789 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg124 := SignCertificate.splitExcludes box773 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg124 := SignCertificate.splitExcludes box769 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg124 := SignCertificate.splitExcludes box759 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.splitExcludes box754 (by decide) ok127 ok126
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box753 (by decide) region11 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box739 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box734 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box729 (by decide) ok120 ok119
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box17 (by decide) ok118 ok1

theorem region12 : SignCertificate.Excludes 28 6 [[2,4,8,12,17,22,23],[1,4,8,13,17,22,26],[3,6,8,11,15,17,22],[1,4,8,12,15,20,27],[1,3,6,9,13,20,28],[0,4,12,14,19,24,26],[1,5,8,12,15,22,24],[1,4,11,12,15,20,23],[2,4,6,12,15,20,26],[2,4,5,12,14,23,27],[3,5,6,12,13,15,24],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,9,14,20,24,27],[0,7,10,16,18,21,25]] := ok0

end MMSConjecture.N29K7
