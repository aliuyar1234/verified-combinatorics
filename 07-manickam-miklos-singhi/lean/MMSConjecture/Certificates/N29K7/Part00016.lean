import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,4,8,12,18,22,25]
private noncomputable def box1 : List (Fin 29) := [0,3,6,11,21,26,27]
private noncomputable def box2 : List (Fin 29) := [1,6,10,12,16,18,25]
private noncomputable def box3 : List (Fin 29) := [0,4,10,12,14,22,28]
private noncomputable def box4 : List (Fin 29) := [4,7,8,12,16,17,22]
private noncomputable def box5 : List (Fin 29) := [1,5,7,11,16,21,26]
private noncomputable def box6 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box7 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box8 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box9 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box10 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box11 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11]
private noncomputable def box12 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box13 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box12,box13]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [1,5,7,11,16,21,26] [4,7,8,12,16,17,22] [0,4,10,12,14,22,28] [1,6,10,12,16,18,25] [0,3,6,11,21,26,27] [1,4,8,12,18,22,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box14 : List (Fin 29) := [0,9,12,16,17,20,25]
private noncomputable def pos0 := box14 :: seedPos
private noncomputable def neg0 := box14 :: seedNeg
private noncomputable def mask0 := fullMask 1 box14 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box14 ||| a) seedEq
private noncomputable def box15 : List (Fin 29) := [4,5,7,11,16,21,26]
private noncomputable def pos1 := box15 :: seedPos
private noncomputable def neg1 := box15 :: neg0
private noncomputable def mask1 := fullMask 1 box15 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [3,8,11,14,20,24,25]
private noncomputable def box17 : List (Fin 29) := [3,8,12,14,19,23,25]
private noncomputable def box18 : List (Fin 29) := [3,8,12,13,18,20,28]
private noncomputable def box19 : List (Fin 29) := [3,8,13,14,18,20,27]
private noncomputable def box20 : List (Fin 29) := [2,6,12,13,20,24,27]
private noncomputable def box21 : List (Fin 29) := [3,8,12,15,18,23,25]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(377,box12),(638,box15),(261,box14),(261,box13),(87,box16),(29,box17),(29,box18),(29,box19),(29,box20),(29,box21)] [(58,box1),(29,box8)] 406
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box22 : List (Fin 29) := [1,3,6,13,18,23,26]
private noncomputable def pos3 := box22 :: pos1
private noncomputable def neg3 := box22 :: neg0
private noncomputable def mask3 := fullMask 1 box22 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box22 ||| a) eq1
private noncomputable def box23 : List (Fin 29) := [5,8,11,14,15,22,27]
private noncomputable def box24 : List (Fin 29) := [5,9,11,16,19,21,24]
private noncomputable def box25 : List (Fin 29) := [5,8,10,12,16,22,28]
private noncomputable def box26 : List (Fin 29) := [4,8,10,12,18,21,28]
private noncomputable def box27 : List (Fin 29) := [5,7,10,11,19,22,28]
private noncomputable def box28 : List (Fin 29) := [4,8,11,15,20,21,25]
private noncomputable def box29 : List (Fin 29) := [7,8,11,15,17,21,25]
private noncomputable def box30 : List (Fin 29) := [3,8,10,14,17,22,27]
private noncomputable def box31 : List (Fin 29) := [2,5,10,15,21,22,28]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(319,box22),(58,box23),(58,box12),(145,box14),(29,box24),(29,box25),(29,box26),(58,box27),(29,box28),(29,box29),(29,box30),(29,box31)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box32 : List (Fin 29) := [2,5,6,8,13,23,28]
private noncomputable def pos5 := box32 :: pos3
private noncomputable def neg5 := box32 :: neg0
private noncomputable def mask5 := fullMask 1 box32 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box32 ||| a) eq3
private noncomputable def box33 : List (Fin 29) := [4,6,14,16,18,21,26]
private noncomputable def box34 : List (Fin 29) := [5,7,13,16,19,21,24]
private noncomputable def box35 : List (Fin 29) := [6,7,11,15,18,19,27]
private noncomputable def box36 : List (Fin 29) := [4,8,11,16,19,22,24]
private noncomputable def box37 : List (Fin 29) := [3,7,11,15,19,22,26]
private noncomputable def box38 : List (Fin 29) := [4,7,10,15,18,22,26]
private noncomputable def box39 : List (Fin 29) := [3,7,11,16,18,22,26]
private noncomputable def box40 : List (Fin 29) := [3,8,13,17,18,19,27]
private noncomputable def box41 : List (Fin 29) := [4,5,13,17,19,22,26]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(348,box32),(58,box12),(406,box14),(348,box13),(29,box33),(29,box34),(29,box35),(29,box36),(203,box37),(116,box38),(29,box39),(29,box40),(29,box41)] [] 406
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box42 : List (Fin 29) := [4,6,8,12,16,20,25]
private noncomputable def pos7 := box42 :: pos5
private noncomputable def neg7 := box42 :: neg0
private noncomputable def mask7 := fullMask 1 box42 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box42 ||| a) eq5
private noncomputable def box43 : List (Fin 29) := [3,10,13,15,18,22,24]
private noncomputable def box44 : List (Fin 29) := [3,5,11,17,18,22,27]
private noncomputable def box45 : List (Fin 29) := [1,7,12,17,18,24,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(203,box12),(377,box42),(145,box13),(29,box43),(29,box44),(29,box45),(29,box14)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box46 : List (Fin 29) := [0,5,13,16,18,22,25]
private noncomputable def pos9 := box46 :: pos7
private noncomputable def neg9 := box46 :: neg0
private noncomputable def mask9 := fullMask 1 box46 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box46 ||| a) eq7
private noncomputable def box47 : List (Fin 29) := [3,7,10,11,14,20,24]
private noncomputable def pos10 := box47 :: pos7
private noncomputable def neg10 := box47 :: neg9
private noncomputable def mask10 := fullMask 1 box47 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box47 ||| a) eq7
private noncomputable def box48 : List (Fin 29) := [1,6,9,16,21,26,27]
private noncomputable def box49 : List (Fin 29) := [4,5,8,13,17,27,28]
private noncomputable def box50 : List (Fin 29) := [2,6,8,17,19,25,27]
private noncomputable def box51 : List (Fin 29) := [2,5,8,18,21,24,27]
private noncomputable def box52 : List (Fin 29) := [2,5,8,16,21,25,27]
private noncomputable def box53 : List (Fin 29) := [4,5,8,16,21,23,27]
private noncomputable def box54 : List (Fin 29) := [4,6,8,12,19,24,28]
private noncomputable def box55 : List (Fin 29) := [4,6,8,17,19,21,28]
private noncomputable def box56 : List (Fin 29) := [3,4,8,17,22,25,27]
private noncomputable def box57 : List (Fin 29) := [4,6,11,12,17,25,27]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(319,box48),(1102,box12),(1769,box47),(58,box49),(1363,box46),(58,box50),(58,box51),(203,box52),(319,box53),(145,box54),(116,box55),(58,box56),(261,box57),(58,box13)] [] 1421
private theorem checked11 : leaf11.checkCount tally 6 376740 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box58 : List (Fin 29) := [6,7,8,11,13,17,26]
private noncomputable def pos12 := box58 :: pos10
private noncomputable def neg12 := box58 :: neg9
private noncomputable def mask12 := fullMask 1 box58 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box58 ||| a) eq10
private noncomputable def box59 : List (Fin 29) := [4,5,11,16,20,22,26]
private noncomputable def box60 : List (Fin 29) := [4,5,12,15,17,22,27]
private noncomputable def box61 : List (Fin 29) := [4,6,12,17,20,22,24]
private noncomputable def box62 : List (Fin 29) := [4,7,12,15,19,22,24]
private noncomputable def box63 : List (Fin 29) := [4,8,12,16,20,22,23]
private noncomputable def box64 : List (Fin 29) := [3,5,10,12,19,23,28]
private noncomputable def box65 : List (Fin 29) := [2,4,11,12,21,25,28]
private noncomputable def box66 : List (Fin 29) := [4,5,12,15,20,24,25]
private noncomputable def box67 : List (Fin 29) := [4,5,12,16,19,24,25]
private noncomputable def box68 : List (Fin 29) := [3,5,12,17,20,23,25]
private noncomputable def box69 : List (Fin 29) := [4,7,10,15,20,22,25]
private noncomputable def box70 : List (Fin 29) := [4,5,10,18,21,22,26]
private noncomputable def box71 : List (Fin 29) := [4,5,10,16,20,21,27]
private noncomputable def box72 : List (Fin 29) := [3,4,9,18,21,23,27]
private noncomputable def box73 : List (Fin 29) := [3,4,8,17,20,23,28]
private noncomputable def box74 : List (Fin 29) := [2,4,12,19,20,21,28]
private noncomputable def box75 : List (Fin 29) := [3,4,12,17,19,22,27]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(6757,box12),(7801,box58),(986,box59),(899,box60),(3712,box46),(1131,box61),(232,box62),(522,box63),(6380,box13),(406,box64),(609,box65),(116,box66),(580,box67),(2030,box14),(986,box68),(899,box69),(145,box70),(1102,box71),(145,box72),(609,box73),(551,box74),(406,box75)] [] 8932
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box76 : List (Fin 29) := [1,2,7,11,15,24,28]
private noncomputable def pos14 := box76 :: pos12
private noncomputable def neg14 := box76 :: neg9
private noncomputable def mask14 := fullMask 1 box76 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box76 ||| a) eq12
private noncomputable def box77 : List (Fin 29) := [4,8,9,13,19,21,27]
private noncomputable def box78 : List (Fin 29) := [3,5,10,16,20,23,26]
private noncomputable def box79 : List (Fin 29) := [3,6,10,16,19,22,26]
private noncomputable def box80 : List (Fin 29) := [3,6,10,14,20,23,26]
private noncomputable def box81 : List (Fin 29) := [4,6,10,14,18,23,26]
private noncomputable def box82 : List (Fin 29) := [4,6,12,14,19,21,26]
private noncomputable def box83 : List (Fin 29) := [6,8,12,16,18,21,23]
private noncomputable def box84 : List (Fin 29) := [5,8,12,16,19,21,23]
private noncomputable def box85 : List (Fin 29) := [3,5,9,18,19,22,27]
private noncomputable def box86 : List (Fin 29) := [3,8,9,12,20,23,27]
private noncomputable def box87 : List (Fin 29) := [3,8,10,14,17,21,27]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(406,box76),(290,box46),(116,box14),(116,box77),(29,box78),(87,box79),(145,box80),(29,box81),(116,box82),(29,box83),(29,box84),(58,box85),(116,box86),(116,box87)] [] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box88 : List (Fin 29) := [1,5,10,14,17,20,24]
private noncomputable def pos16 := box88 :: pos14
private noncomputable def neg16 := box88 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [4,5,7,11,16,21,26] [1,3,6,13,18,23,26] [2,5,6,8,13,23,28] [4,6,8,12,16,20,25] [3,7,10,11,14,20,24] [6,7,8,11,13,17,26] [1,2,7,11,15,24,28] [1,5,10,14,17,20,24]
private theorem cached16 : fullMask 1 box88 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box88 ||| a) eq14).trans cached16
private noncomputable def box89 : List (Fin 29) := [4,7,9,12,21,22,27]
private noncomputable def box90 : List (Fin 29) := [2,6,8,13,21,25,27]
private noncomputable def box91 : List (Fin 29) := [4,8,12,14,16,21,26]
private noncomputable def box92 : List (Fin 29) := [4,6,8,16,21,23,26]
private noncomputable def box93 : List (Fin 29) := [3,7,11,14,16,25,26]
private noncomputable def box94 : List (Fin 29) := [4,7,11,13,18,22,26]
private noncomputable def box95 : List (Fin 29) := [2,7,12,13,18,22,27]
private noncomputable def box96 : List (Fin 29) := [3,6,11,13,18,22,27]
private noncomputable def box97 : List (Fin 29) := [4,7,11,12,18,22,27]
private noncomputable def box98 : List (Fin 29) := [4,6,8,12,21,24,27]
private noncomputable def box99 : List (Fin 29) := [3,8,11,13,18,22,26]
private noncomputable def box100 : List (Fin 29) := [3,7,11,12,19,25,26]
private noncomputable def box101 : List (Fin 29) := [3,7,8,13,16,25,28]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(174,box12),(232,box88),(29,box89),(29,box90),(29,box46),(29,box91),(29,box92),(29,box93),(29,box94),(29,box95),(29,box96),(29,box97),(58,box98),(29,box99),(29,box100),(29,box101)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box102 : List (Fin 29) := [2,6,8,11,15,18,28]
private noncomputable def pos18 := box102 :: pos16
private noncomputable def neg18 := box102 :: neg9
private noncomputable def mask18 := fullMask 1 box102 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box102 ||| a) eq16
private noncomputable def box103 : List (Fin 29) := [4,6,12,14,17,22,26]
private noncomputable def box104 : List (Fin 29) := [3,5,9,17,20,23,26]
private noncomputable def box105 : List (Fin 29) := [4,7,9,13,19,23,26]
private noncomputable def box106 : List (Fin 29) := [4,7,12,16,19,21,24]
private noncomputable def box107 : List (Fin 29) := [4,7,10,12,20,23,26]
private noncomputable def box108 : List (Fin 29) := [1,7,9,17,21,23,27]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(29,box103),(203,box102),(145,box46),(58,box14),(174,box13),(58,box104),(58,box105),(29,box106),(58,box107),(29,box108)] [] 203
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box109 : List (Fin 29) := [1,4,12,14,18,20,22]
private noncomputable def pos20 := box109 :: pos18
private noncomputable def neg20 := box109 :: neg9
private noncomputable def mask20 := fullMask 1 box109 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box109 ||| a) eq18
private noncomputable def box110 : List (Fin 29) := [3,6,8,13,19,24,27]
private noncomputable def box111 : List (Fin 29) := [3,7,10,13,17,25,26]
private noncomputable def box112 : List (Fin 29) := [4,7,10,13,16,25,26]
private noncomputable def box113 : List (Fin 29) := [4,7,11,13,17,24,25]
private noncomputable def box114 : List (Fin 29) := [4,7,10,15,16,21,27]
private noncomputable def box115 : List (Fin 29) := [5,8,10,11,16,24,27]
private noncomputable def box116 : List (Fin 29) := [5,7,10,11,16,26,27]
private noncomputable def box117 : List (Fin 29) := [3,8,11,14,17,21,26]
private noncomputable def box118 : List (Fin 29) := [6,7,11,14,16,21,26]
private noncomputable def box119 : List (Fin 29) := [5,6,11,17,20,21,24]
private noncomputable def box120 : List (Fin 29) := [5,6,10,11,21,25,26]
private noncomputable def box121 : List (Fin 29) := [2,6,11,15,17,25,26]
private noncomputable def box122 : List (Fin 29) := [3,6,11,14,17,23,26]
private noncomputable def box123 : List (Fin 29) := [5,6,9,11,16,25,28]
private noncomputable def box124 : List (Fin 29) := [5,6,8,13,17,25,27]
private noncomputable def box125 : List (Fin 29) := [3,7,8,15,17,24,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(3016,box12),(1015,box110),(812,box111),(406,box112),(464,box113),(3045,box109),(87,box114),(522,box115),(232,box116),(348,box117),(232,box118),(203,box119),(957,box120),(29,box121),(29,box122),(29,box123),(348,box124),(29,box13),(812,box125)] [] 3045
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box126 : List (Fin 29) := [1,3,7,14,16,24,27]
private noncomputable def pos22 := box126 :: pos20
private noncomputable def neg22 := box126 :: neg9
private noncomputable def mask22 := fullMask 1 box126 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box126 ||| a) eq20
private noncomputable def box127 : List (Fin 29) := [6,8,10,12,19,22,25]
private noncomputable def box128 : List (Fin 29) := [3,5,10,13,20,21,28]
private noncomputable def box129 : List (Fin 29) := [5,6,10,16,18,22,25]
private noncomputable def box130 : List (Fin 29) := [5,6,10,13,20,23,25]
private noncomputable def box131 : List (Fin 29) := [5,6,11,12,20,22,26]
private noncomputable def box132 : List (Fin 29) := [5,8,11,15,18,21,23]
private noncomputable def box133 : List (Fin 29) := [3,6,12,16,19,21,25]
private noncomputable def box134 : List (Fin 29) := [4,6,11,15,19,21,25]
private noncomputable def box135 : List (Fin 29) := [3,8,10,12,17,21,28]
private noncomputable def box136 : List (Fin 29) := [4,8,11,13,17,22,25]
private noncomputable def box137 : List (Fin 29) := [4,8,10,13,18,21,26]
private noncomputable def box138 : List (Fin 29) := [4,8,10,11,18,21,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(464,box12),(58,box127),(609,box126),(58,box128),(29,box129),(58,box130),(116,box46),(319,box131),(87,box132),(29,box133),(58,box134),(174,box14),(29,box135),(87,box136),(290,box137),(58,box138)] [] 609
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box139 : List (Fin 29) := [3,5,7,13,18,21,26]
private noncomputable def pos24 := box139 :: pos22
private noncomputable def neg24 := box139 :: neg9
private noncomputable def mask24 := fullMask 1 box139 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box139 ||| a) eq22
private noncomputable def box140 : List (Fin 29) := [4,8,10,12,16,22,27]
private noncomputable def box141 : List (Fin 29) := [1,8,11,14,19,22,27]
private noncomputable def box142 : List (Fin 29) := [6,8,12,14,16,21,24]
private noncomputable def box143 : List (Fin 29) := [6,8,11,14,17,22,23]
private noncomputable def box144 : List (Fin 29) := [2,6,8,11,20,25,28]
private noncomputable def box145 : List (Fin 29) := [4,8,12,15,16,22,24]
private noncomputable def box146 : List (Fin 29) := [4,6,11,12,16,24,27]
private noncomputable def box147 : List (Fin 29) := [4,6,8,11,21,24,27]
private noncomputable def box148 : List (Fin 29) := [6,8,11,13,17,20,25]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(377,box12),(406,box139),(232,box14),(29,box140),(29,box141),(174,box13),(29,box142),(29,box143),(29,box144),(29,box145),(87,box146),(87,box147),(145,box148)] [] 406
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box149 : List (Fin 29) := [4,8,10,12,14,20,24]
private noncomputable def pos26 := box149 :: pos24
private noncomputable def neg26 := box149 :: neg9
private noncomputable def mask26 := fullMask 1 box149 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box149 ||| a) eq24
private noncomputable def box150 : List (Fin 29) := [3,7,11,14,17,21,26]
private noncomputable def box151 : List (Fin 29) := [3,4,11,17,19,21,27]
private noncomputable def box152 : List (Fin 29) := [3,6,9,16,18,21,27]
private noncomputable def box153 : List (Fin 29) := [3,7,9,12,19,24,26]
private noncomputable def box154 : List (Fin 29) := [3,6,8,13,17,26,27]
private noncomputable def box155 : List (Fin 29) := [2,6,7,11,21,25,28]
private noncomputable def box156 : List (Fin 29) := [4,6,10,11,17,24,27]
private noncomputable def box157 : List (Fin 29) := [3,6,8,11,20,25,27]
private noncomputable def box158 : List (Fin 29) := [3,7,9,11,19,23,27]
private noncomputable def box159 : List (Fin 29) := [1,6,10,17,21,23,26]
private noncomputable def box160 : List (Fin 29) := [3,6,11,13,19,22,26]
private noncomputable def box161 : List (Fin 29) := [1,6,12,17,19,21,27]
private noncomputable def box162 : List (Fin 29) := [1,6,11,13,18,26,27]
private noncomputable def box163 : List (Fin 29) := [1,6,9,13,20,26,27]
private noncomputable def box164 : List (Fin 29) := [1,6,9,15,19,24,27]
private noncomputable def box165 : List (Fin 29) := [1,5,9,11,21,26,28]
private noncomputable def box166 : List (Fin 29) := [3,6,7,12,17,26,28]
private noncomputable def box167 : List (Fin 29) := [1,5,7,17,22,26,27]
private noncomputable def box168 : List (Fin 29) := [4,5,7,12,21,26,27]
private noncomputable def box169 : List (Fin 29) := [2,6,11,13,17,23,27]
private noncomputable def box170 : List (Fin 29) := [3,6,7,17,19,23,27]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(88044,box12),(86188,box46),(105502,box149),(44718,box150),(6235,box151),(20735,box152),(1189,box153),(3393,box154),(22707,box155),(1798,box156),(7163,box13),(9454,box157),(754,box158),(9657,box159),(6351,box160),(783,box161),(11426,box162),(3393,box163),(2697,box164),(1537,box165),(6061,box166),(25810,box167),(4814,box168),(7598,box169),(12296,box170)] [] 118349
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box171 : List (Fin 29) := [1,4,8,14,21,23,26]
private noncomputable def pos28 := box171 :: pos26
private noncomputable def neg28 := box171 :: neg9
private noncomputable def mask28 := fullMask 1 box171 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box171 ||| a) eq26
private noncomputable def box172 : List (Fin 29) := [3,7,11,13,18,22,25]
private noncomputable def box173 : List (Fin 29) := [3,7,10,14,17,20,27]
private noncomputable def box174 : List (Fin 29) := [2,7,10,15,16,22,27]
private noncomputable def box175 : List (Fin 29) := [5,7,10,12,16,21,27]
private noncomputable def box176 : List (Fin 29) := [6,7,11,13,18,20,25]
private noncomputable def box177 : List (Fin 29) := [2,7,11,12,16,24,27]
private noncomputable def box178 : List (Fin 29) := [3,5,8,11,18,24,28]
private noncomputable def box179 : List (Fin 29) := [2,5,9,12,19,24,27]
private noncomputable def box180 : List (Fin 29) := [3,6,10,12,17,21,28]
private noncomputable def box181 : List (Fin 29) := [3,6,10,11,17,22,28]
private noncomputable def box182 : List (Fin 29) := [2,6,10,13,18,24,26]
private noncomputable def box183 : List (Fin 29) := [3,7,11,13,16,19,28]
private noncomputable def box184 : List (Fin 29) := [4,7,11,15,17,20,25]
private noncomputable def box185 : List (Fin 29) := [3,6,10,13,17,20,28]
private noncomputable def box186 : List (Fin 29) := [1,6,10,15,19,24,26]
private noncomputable def box187 : List (Fin 29) := [3,6,8,11,19,24,27]
private noncomputable def box188 : List (Fin 29) := [6,7,11,15,16,20,25]
private noncomputable def box189 : List (Fin 29) := [5,7,9,11,15,24,27]
private noncomputable def box190 : List (Fin 29) := [5,7,12,15,18,19,24]
private noncomputable def box191 : List (Fin 29) := [2,7,11,13,16,22,27]
private noncomputable def box192 : List (Fin 29) := [3,6,10,15,18,20,27]
private noncomputable def box193 : List (Fin 29) := [3,7,10,12,15,22,28]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(2987,box12),(58,box172),(7482,box171),(3393,box46),(1044,box173),(29,box174),(145,box175),(1508,box176),(116,box177),(609,box178),(2958,box179),(899,box180),(2146,box181),(2436,box14),(290,box182),(174,box183),(1044,box184),(957,box185),(754,box186),(435,box187),(87,box188),(203,box189),(1218,box190),(2146,box191),(1450,box192),(754,box193)] [] 8526
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box194 : List (Fin 29) := [3,4,8,11,17,25,28]
private noncomputable def box195 : List (Fin 29) := [4,5,11,14,18,21,26]
private noncomputable def box196 : List (Fin 29) := [3,8,9,14,16,20,27]
private noncomputable def box197 : List (Fin 29) := [3,6,9,15,16,21,27]
private noncomputable def box198 : List (Fin 29) := [2,5,8,12,20,24,27]
private noncomputable def box199 : List (Fin 29) := [1,6,8,18,21,24,26]
private noncomputable def box200 : List (Fin 29) := [1,6,10,12,18,25,27]
private noncomputable def box201 : List (Fin 29) := [4,8,10,13,17,21,25]
private noncomputable def box202 : List (Fin 29) := [3,8,10,13,18,20,26]
private noncomputable def box203 : List (Fin 29) := [3,7,10,13,18,21,26]
private noncomputable def box204 : List (Fin 29) := [4,7,10,15,17,21,24]
private noncomputable def box205 : List (Fin 29) := [3,4,10,13,20,24,26]
private noncomputable def box206 : List (Fin 29) := [4,8,11,12,16,21,26]
private noncomputable def box207 : List (Fin 29) := [1,8,12,14,17,20,27]
private noncomputable def box208 : List (Fin 29) := [1,6,10,13,17,22,28]
private noncomputable def box209 : List (Fin 29) := [1,6,8,13,18,24,28]
private noncomputable def box210 : List (Fin 29) := [1,7,11,14,16,21,28]
private noncomputable def box211 : List (Fin 29) := [1,6,11,14,18,20,28]
private noncomputable def box212 : List (Fin 29) := [4,6,8,10,20,23,27]
private noncomputable def box213 : List (Fin 29) := [4,6,9,11,19,23,26]
private noncomputable def box214 : List (Fin 29) := [3,6,9,11,17,23,27]
private noncomputable def box215 : List (Fin 29) := [3,7,9,13,17,22,26]
private noncomputable def box216 : List (Fin 29) := [1,7,11,14,19,22,26]
private noncomputable def box217 : List (Fin 29) := [3,7,12,14,16,21,25]
private noncomputable def box218 : List (Fin 29) := [3,6,12,14,17,20,26]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(1914,box194),(1102,box195),(1044,box196),(899,box197),(8555,box198),(348,box199),(13166,box12),(2639,box200),(12064,box46),(1479,box201),(1450,box13),(696,box202),(1073,box203),(7656,box204),(2088,box205),(2813,box206),(174,box207),(1566,box208),(1624,box209),(1276,box210),(2175,box211),(3074,box212),(1595,box213),(3886,box214),(1131,box215),(6960,box216),(3625,box217),(3915,box218)] [] 21721
private theorem checked30 : leaf30.checkCount tally 6 376740 mask28 pos28 neg9 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq28 checked30
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg9 := SignCertificate.splitExcludes box171 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg9 := SignCertificate.splitExcludes box149 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg9 := SignCertificate.splitExcludes box139 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg9 := SignCertificate.splitExcludes box126 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg9 := SignCertificate.splitExcludes box109 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg9 := SignCertificate.splitExcludes box102 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg9 := SignCertificate.splitExcludes box88 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg9 := SignCertificate.splitExcludes box76 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box58 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box47 (by decide) ok12 ok11
private noncomputable def box219 : List (Fin 29) := [1,6,11,14,17,20,22]
private noncomputable def pos31 := box219 :: pos9
private noncomputable def neg31 := box219 :: neg0
private noncomputable def mask31 := fullMask 1 box219 ||| mask9
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box219 ||| a) eq9
private noncomputable def box220 : List (Fin 29) := [3,5,8,12,21,24,28]
private noncomputable def box221 : List (Fin 29) := [4,8,10,13,16,25,26]
private noncomputable def box222 : List (Fin 29) := [4,7,10,13,18,23,26]
private noncomputable def box223 : List (Fin 29) := [4,5,8,12,18,26,28]
private noncomputable def box224 : List (Fin 29) := [5,6,8,13,18,25,27]
private noncomputable def box225 : List (Fin 29) := [4,7,12,13,16,24,26]
private noncomputable def box226 : List (Fin 29) := [5,7,10,12,18,24,26]
private noncomputable def box227 : List (Fin 29) := [3,4,8,16,21,25,27]
private noncomputable def box228 : List (Fin 29) := [3,5,9,13,19,25,27]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(145,box12),(261,box219),(29,box220),(58,box221),(29,box222),(58,box13),(29,box223),(29,box224),(29,box225),(58,box226),(58,box227),(58,box228)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask9 pos9 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos9 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq9 checked32
private noncomputable def box229 : List (Fin 29) := [3,4,6,14,17,21,25]
private noncomputable def pos33 := box229 :: pos31
private noncomputable def neg33 := box229 :: neg0
private noncomputable def mask33 := fullMask 1 box229 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box229 ||| a) eq31
private noncomputable def box230 : List (Fin 29) := [1,7,11,13,22,24,27]
private noncomputable def box231 : List (Fin 29) := [1,8,11,13,20,24,27]
private noncomputable def box232 : List (Fin 29) := [7,10,11,12,19,23,24]
private noncomputable def box233 : List (Fin 29) := [5,8,11,13,16,22,26]
private noncomputable def box234 : List (Fin 29) := [5,8,10,12,18,22,26]
private noncomputable def box235 : List (Fin 29) := [2,8,10,12,18,24,27]
private noncomputable def box236 : List (Fin 29) := [5,8,10,12,16,20,28]
private noncomputable def box237 : List (Fin 29) := [6,7,10,13,16,21,27]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(174,box12),(261,box229),(58,box230),(87,box231),(87,box14),(29,box232),(29,box233),(29,box234),(29,box235),(29,box236),(29,box237)] [] 203
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box238 : List (Fin 29) := [1,5,8,14,17,20,26]
private noncomputable def pos35 := box238 :: pos33
private noncomputable def neg35 := box238 :: neg0
private noncomputable def mask35 : Nat := unionDigits% 29 1 1 seedMask [4,5,7,11,16,21,26] [1,3,6,13,18,23,26] [2,5,6,8,13,23,28] [4,6,8,12,16,20,25] [0,5,13,16,18,22,25] [1,6,11,14,17,20,22] [3,4,6,14,17,21,25] [1,5,8,14,17,20,26]
private theorem cached35 : fullMask 1 box238 ||| mask33 = mask35 := by decide +kernel
private theorem eq35 : fullUnion 1 pos35 = mask35 := (congrArg (fun a => fullMask 1 box238 ||| a) eq33).trans cached35
private noncomputable def box239 : List (Fin 29) := [2,6,9,12,22,24,27]
private noncomputable def box240 : List (Fin 29) := [2,6,10,11,18,25,28]
private noncomputable def box241 : List (Fin 29) := [3,6,12,15,21,22,25]
private noncomputable def box242 : List (Fin 29) := [4,7,12,15,18,23,24]
private noncomputable def box243 : List (Fin 29) := [3,7,12,13,19,24,25]
private noncomputable def box244 : List (Fin 29) := [4,7,11,12,16,21,28]
private noncomputable def box245 : List (Fin 29) := [4,7,11,13,21,22,25]
private noncomputable def box246 : List (Fin 29) := [4,8,11,15,16,24,25]
private noncomputable def box247 : List (Fin 29) := [4,9,11,13,18,22,25]
private noncomputable def box248 : List (Fin 29) := [4,6,10,13,16,24,27]
private noncomputable def box249 : List (Fin 29) := [3,7,9,12,16,24,28]
private noncomputable def box250 : List (Fin 29) := [3,6,9,12,19,24,27]
private noncomputable def box251 : List (Fin 29) := [4,7,10,13,16,22,27]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(29,box239),(290,box240),(261,box241),(1450,box12),(2291,box238),(580,box242),(29,box243),(58,box244),(870,box245),(58,box246),(290,box14),(435,box13),(232,box247),(116,box248),(522,box96),(232,box249),(551,box250),(261,box251)] [(145,box8)] 2030
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box252 : List (Fin 29) := [4,7,11,12,16,18,22]
private noncomputable def pos37 := box252 :: pos35
private noncomputable def neg37 := box252 :: neg0
private noncomputable def mask37 := fullMask 1 box252 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box252 ||| a) eq35
private noncomputable def box253 : List (Fin 29) := [3,5,10,14,20,24,26]
private noncomputable def box254 : List (Fin 29) := [1,5,8,15,20,25,28]
private noncomputable def box255 : List (Fin 29) := [1,6,8,13,20,26,28]
private noncomputable def box256 : List (Fin 29) := [4,6,8,16,20,24,26]
private noncomputable def box257 : List (Fin 29) := [5,6,10,14,17,24,26]
private noncomputable def box258 : List (Fin 29) := [1,6,13,17,20,24,26]
private noncomputable def box259 : List (Fin 29) := [3,5,9,15,20,25,26]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(87,box90),(319,box12),(493,box252),(319,box13),(29,box253),(29,box254),(58,box255),(145,box256),(58,box257),(29,box14),(58,box258),(58,box259)] [] 406
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box260 : List (Fin 29) := [1,3,7,10,18,21,28]
private noncomputable def pos39 := box260 :: pos37
private noncomputable def neg39 := box260 :: neg0
private noncomputable def mask39 := fullMask 1 box260 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box260 ||| a) eq37
private noncomputable def box261 : List (Fin 29) := [4,5,12,13,20,23,26]
private noncomputable def box262 : List (Fin 29) := [2,6,8,14,19,24,27]
private noncomputable def box263 : List (Fin 29) := [2,6,8,15,20,23,27]
private noncomputable def box264 : List (Fin 29) := [2,5,8,14,21,24,27]
private noncomputable def box265 : List (Fin 29) := [3,6,9,15,19,23,26]
private noncomputable def box266 : List (Fin 29) := [5,8,9,14,16,23,26]
private noncomputable def box267 : List (Fin 29) := [5,6,11,15,19,23,24]
private noncomputable def box268 : List (Fin 29) := [5,6,11,15,16,23,26]
private noncomputable def box269 : List (Fin 29) := [2,8,11,14,19,22,26]
private noncomputable def box270 : List (Fin 29) := [2,5,14,15,19,23,26]
private noncomputable def box271 : List (Fin 29) := [3,5,13,15,19,22,26]
private noncomputable def box272 : List (Fin 29) := [2,6,12,13,19,22,27]
private noncomputable def box273 : List (Fin 29) := [3,5,11,13,18,23,27]
private noncomputable def box274 : List (Fin 29) := [4,8,11,13,15,24,26]
private noncomputable def box275 : List (Fin 29) := [3,8,11,13,17,23,26]
private noncomputable def box276 : List (Fin 29) := [4,5,11,13,17,23,27]
private noncomputable def box277 : List (Fin 29) := [4,6,11,14,17,23,26]
private noncomputable def box278 : List (Fin 29) := [4,6,11,13,21,23,25]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(116,box261),(4466,box260),(3770,box14),(696,box13),(812,box262),(580,box263),(1102,box264),(232,box265),(464,box266),(638,box267),(232,box268),(261,box269),(783,box270),(783,box271),(928,box272),(29,box273),(1218,box274),(29,box275),(319,box276),(348,box277),(696,box278)] [] 4466
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box279 : List (Fin 29) := [1,2,6,13,18,23,28]
private noncomputable def pos41 := box279 :: pos39
private noncomputable def neg41 := box279 :: neg0
private noncomputable def mask41 := fullMask 1 box279 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box279 ||| a) eq39
private noncomputable def box280 : List (Fin 29) := [5,7,12,15,16,20,26]
private noncomputable def box281 : List (Fin 29) := [4,5,8,11,22,25,27]
private noncomputable def box282 : List (Fin 29) := [3,5,9,11,20,25,27]
private noncomputable def box283 : List (Fin 29) := [4,5,11,16,18,22,26]
private noncomputable def box284 : List (Fin 29) := [4,8,11,15,18,21,24]
private noncomputable def box285 : List (Fin 29) := [5,7,8,15,19,24,25]
private noncomputable def box286 : List (Fin 29) := [3,6,8,15,19,22,27]
private noncomputable def box287 : List (Fin 29) := [4,7,9,15,19,21,26]
private noncomputable def box288 : List (Fin 29) := [5,8,10,12,17,22,26]
private noncomputable def box289 : List (Fin 29) := [3,7,11,14,17,22,26]
private noncomputable def box290 : List (Fin 29) := [5,8,11,15,17,20,25]
private noncomputable def box291 : List (Fin 29) := [4,8,11,14,16,21,26]
private noncomputable def box292 : List (Fin 29) := [3,7,10,15,19,22,25]
private noncomputable def box293 : List (Fin 29) := [5,8,9,11,19,23,26]
private noncomputable def box294 : List (Fin 29) := [4,6,8,11,20,24,27]
private noncomputable def box295 : List (Fin 29) := [5,7,10,11,18,24,26]
private noncomputable def box296 : List (Fin 29) := [5,7,9,11,16,24,27]
private noncomputable def box297 : List (Fin 29) := [3,4,8,15,20,24,27]
private noncomputable def box298 : List (Fin 29) := [4,5,9,14,19,22,27]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(1218,box279),(261,box280),(667,box14),(551,box13),(87,box281),(58,box282),(29,box283),(319,box284),(29,box285),(29,box286),(145,box287),(290,box288),(203,box289),(58,box290),(203,box291),(319,box292),(29,box293),(116,box294),(58,box295),(58,box296),(58,box297),(261,box298)] [] 1218
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box299 : List (Fin 29) := [1,5,8,11,16,24,27]
private noncomputable def pos43 := box299 :: pos41
private noncomputable def neg43 := box299 :: neg0
private noncomputable def mask43 := fullMask 1 box299 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box299 ||| a) eq41
private noncomputable def box300 : List (Fin 29) := [3,7,13,14,17,21,26]
private noncomputable def box301 : List (Fin 29) := [4,5,10,18,20,22,25]
private noncomputable def box302 : List (Fin 29) := [3,6,10,13,17,21,28]
private noncomputable def box303 : List (Fin 29) := [3,7,10,15,18,21,26]
private noncomputable def box304 : List (Fin 29) := [4,6,11,13,18,22,26]
private noncomputable def box305 : List (Fin 29) := [4,6,12,14,18,21,26]
private noncomputable def box306 : List (Fin 29) := [3,7,12,14,20,21,25]
private noncomputable def box307 : List (Fin 29) := [4,7,13,17,19,21,23]
private noncomputable def box308 : List (Fin 29) := [3,7,10,14,20,22,25]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(174,box12),(203,box299),(29,box300),(29,box301),(29,box302),(29,box303),(58,box14),(87,box304),(58,box305),(29,box306),(29,box307),(87,box308)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box309 : List (Fin 29) := [5,7,10,11,15,17,24]
private noncomputable def pos45 := box309 :: pos43
private noncomputable def neg45 := box309 :: neg0
private noncomputable def mask45 := fullMask 1 box309 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box309 ||| a) eq43
private noncomputable def box310 : List (Fin 29) := [1,8,12,14,20,22,26]
private noncomputable def box311 : List (Fin 29) := [3,4,13,17,20,21,26]
private noncomputable def box312 : List (Fin 29) := [1,4,13,18,20,24,26]
private noncomputable def box313 : List (Fin 29) := [3,6,12,13,20,22,25]
private noncomputable def box314 : List (Fin 29) := [1,4,8,18,22,25,27]
private noncomputable def box315 : List (Fin 29) := [2,6,11,13,21,22,26]
private noncomputable def box316 : List (Fin 29) := [4,6,8,13,19,22,27]
private noncomputable def box317 : List (Fin 29) := [4,6,8,16,18,23,26]
private noncomputable def box318 : List (Fin 29) := [3,6,9,14,18,21,27]
private noncomputable def box319 : List (Fin 29) := [3,6,8,14,18,21,28]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(174,box12),(203,box309),(58,box310),(87,box13),(29,box311),(58,box312),(29,box313),(29,box314),(29,box315),(58,box316),(29,box317),(29,box318),(29,box319)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box320 : List (Fin 29) := [1,7,10,13,19,21,24]
private noncomputable def pos47 := box320 :: pos45
private noncomputable def neg47 := box320 :: neg0
private noncomputable def mask47 := fullMask 1 box320 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box320 ||| a) eq45
private noncomputable def box321 : List (Fin 29) := [2,4,8,14,20,25,27]
private noncomputable def box322 : List (Fin 29) := [3,5,11,14,18,22,26]
private noncomputable def box323 : List (Fin 29) := [3,4,11,12,18,25,27]
private noncomputable def box324 : List (Fin 29) := [4,8,11,13,17,18,27]
private noncomputable def box325 : List (Fin 29) := [3,5,8,12,17,24,28]
private noncomputable def box326 : List (Fin 29) := [4,5,8,12,15,26,28]
private noncomputable def box327 : List (Fin 29) := [4,8,11,12,16,20,27]
private noncomputable def box328 : List (Fin 29) := [4,6,10,12,16,23,27]
private noncomputable def box329 : List (Fin 29) := [3,5,11,15,16,22,27]
private noncomputable def box330 : List (Fin 29) := [2,5,8,12,18,25,28]
private noncomputable def box331 : List (Fin 29) := [1,8,12,14,17,22,27]
private noncomputable def box332 : List (Fin 29) := [5,6,8,12,18,23,27]
private noncomputable def box333 : List (Fin 29) := [2,6,12,13,18,21,27]
private noncomputable def box334 : List (Fin 29) := [4,6,9,12,18,22,27]
private noncomputable def box335 : List (Fin 29) := [4,6,8,13,16,22,28]
private noncomputable def box336 : List (Fin 29) := [1,4,6,16,22,26,28]
private noncomputable def box337 : List (Fin 29) := [4,6,8,15,17,25,26]
private noncomputable def box338 : List (Fin 29) := [3,5,10,14,17,22,27]
private noncomputable def box339 : List (Fin 29) := [1,5,12,17,18,23,27]
private noncomputable def box340 : List (Fin 29) := [2,5,11,14,17,23,27]
private noncomputable def box341 : List (Fin 29) := [3,6,7,16,18,23,27]
private noncomputable def box342 : List (Fin 29) := [3,6,8,12,17,23,28]
private noncomputable def box343 : List (Fin 29) := [2,6,9,16,18,21,27]
private noncomputable def box344 : List (Fin 29) := [4,6,11,14,16,22,26]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(1363,box321),(6148,box12),(5307,box322),(696,box323),(29,box324),(9570,box320),(406,box325),(116,box326),(1015,box327),(261,box328),(1160,box329),(1537,box330),(406,box331),(551,box332),(3828,box14),(232,box333),(812,box334),(1131,box335),(754,box336),(3538,box337),(145,box338),(986,box13),(232,box339),(1508,box340),(1392,box341),(870,box342),(174,box343),(1247,box344)] [] 10962
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box345 : List (Fin 29) := [5,8,10,14,16,18,22]
private noncomputable def pos49 := box345 :: pos47
private noncomputable def neg49 := box345 :: neg0
private noncomputable def mask49 := fullMask 1 box345 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box345 ||| a) eq47
private noncomputable def box346 : List (Fin 29) := [4,7,9,11,18,23,26]
private noncomputable def box347 : List (Fin 29) := [1,5,10,13,21,24,27]
private noncomputable def box348 : List (Fin 29) := [4,6,8,13,21,24,25]
private noncomputable def box349 : List (Fin 29) := [4,6,11,14,17,20,26]
private noncomputable def box350 : List (Fin 29) := [2,5,7,13,20,25,27]
private noncomputable def box351 : List (Fin 29) := [3,6,7,11,20,25,27]
private noncomputable def box352 : List (Fin 29) := [3,7,12,13,17,22,25]
private noncomputable def box353 : List (Fin 29) := [1,4,11,16,21,24,26]
private noncomputable def box354 : List (Fin 29) := [2,4,7,18,22,24,26]
private noncomputable def box355 : List (Fin 29) := [1,4,9,17,22,25,26]
private noncomputable def box356 : List (Fin 29) := [3,6,8,13,18,25,26]
private noncomputable def box357 : List (Fin 29) := [3,7,9,13,18,20,27]
private noncomputable def box358 : List (Fin 29) := [4,6,12,13,18,20,26]
private noncomputable def box359 : List (Fin 29) := [1,6,8,12,21,24,28]
private noncomputable def box360 : List (Fin 29) := [1,6,7,12,21,25,28]
private noncomputable def box361 : List (Fin 29) := [1,6,12,13,20,25,26]
private noncomputable def box362 : List (Fin 29) := [1,7,12,15,17,24,26]
private noncomputable def box363 : List (Fin 29) := [3,6,10,13,17,21,27]
private noncomputable def box364 : List (Fin 29) := [1,4,11,15,20,23,27]
private noncomputable def box365 : List (Fin 29) := [3,7,8,12,19,24,26]
private noncomputable def box366 : List (Fin 29) := [3,5,7,13,19,24,27]
private noncomputable def box367 : List (Fin 29) := [3,5,7,12,21,24,27]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(36975,box12),(2262,box346),(7627,box13),(899,box347),(32538,box345),(1102,box348),(6728,box349),(9599,box350),(5017,box351),(13630,box352),(19749,box353),(319,box354),(406,box355),(2175,box356),(928,box357),(8671,box358),(3248,box359),(6670,box360),(1972,box361),(6322,box14),(2262,box362),(5829,box363),(5481,box187),(7656,box364),(2349,box365),(2088,box366),(1769,box367)] [] 46893
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box368 : List (Fin 29) := [2,8,11,15,18,20,25]
private noncomputable def box369 : List (Fin 29) := [3,6,7,13,19,22,27]
private noncomputable def box370 : List (Fin 29) := [4,5,8,14,19,22,26]
private noncomputable def box371 : List (Fin 29) := [4,5,10,14,15,24,26]
private noncomputable def box372 : List (Fin 29) := [4,5,11,13,19,23,24]
private noncomputable def box373 : List (Fin 29) := [0,4,8,16,22,24,28]
private noncomputable def box374 : List (Fin 29) := [1,6,8,16,21,23,26]
private noncomputable def box375 : List (Fin 29) := [1,6,12,16,18,24,25]
private noncomputable def box376 : List (Fin 29) := [1,8,11,13,18,23,26]
private noncomputable def box377 : List (Fin 29) := [1,8,13,16,17,20,26]
private noncomputable def box378 : List (Fin 29) := [1,6,12,15,17,23,26]
private noncomputable def box379 : List (Fin 29) := [1,7,12,16,18,21,26]
private noncomputable def box380 : List (Fin 29) := [5,6,11,13,17,21,25]
private noncomputable def box381 : List (Fin 29) := [4,7,12,13,16,21,25]
private noncomputable def box382 : List (Fin 29) := [2,7,9,14,16,21,27]
private noncomputable def box383 : List (Fin 29) := [5,7,9,14,16,22,25]
private noncomputable def box384 : List (Fin 29) := [5,7,9,12,14,21,27]
private noncomputable def box385 : List (Fin 29) := [4,5,7,10,20,24,27]
private noncomputable def box386 : List (Fin 29) := [3,5,10,11,18,22,27]
private noncomputable def box387 : List (Fin 29) := [4,7,10,12,17,22,25]
private noncomputable def box388 : List (Fin 29) := [3,6,8,11,20,23,26]
private noncomputable def box389 : List (Fin 29) := [3,6,12,13,17,20,26]
private noncomputable def box390 : List (Fin 29) := [3,4,9,12,20,24,26]
private noncomputable def box391 : List (Fin 29) := [1,5,8,14,18,24,28]
private noncomputable def box392 : List (Fin 29) := [1,4,8,14,20,23,28]
private noncomputable def box393 : List (Fin 29) := [4,6,11,14,18,21,24]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(121713,box368),(117827,box369),(50953,box370),(66265,box371),(43558,box372),(47415,box373),(496335,box12),(164923,box13),(30334,box374),(141230,box375),(33611,box376),(201318,box377),(24360,box378),(112897,box379),(156716,box380),(33524,box381),(90625,box382),(51330,box383),(61973,box384),(36337,box385),(236988,box386),(204160,box387),(58406,box388),(122119,box389),(8410,box390),(4553,box391),(160370,box392),(57681,box393)] [] 708673
private theorem checked51 : leaf51.checkCount tally 6 376740 mask49 pos49 neg0 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq49 checked51
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box345 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box320 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box309 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box299 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg0 := SignCertificate.splitExcludes box279 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg0 := SignCertificate.splitExcludes box260 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg0 := SignCertificate.splitExcludes box252 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg0 := SignCertificate.splitExcludes box238 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg0 := SignCertificate.splitExcludes box229 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box219 (by decide) ok33 ok32
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box46 (by decide) ok31 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box42 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box32 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box22 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box15 (by decide) ok3 ok2
private noncomputable def box394 : List (Fin 29) := [3,6,7,11,13,19,24]
private noncomputable def pos52 := box394 :: pos0
private noncomputable def neg52 := box394 :: seedNeg
private noncomputable def mask52 := fullMask 1 box394 ||| mask0
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box394 ||| a) eq0
private noncomputable def box395 : List (Fin 29) := [4,5,11,15,18,22,27]
private noncomputable def box396 : List (Fin 29) := [4,9,10,14,17,22,26]
private noncomputable def box397 : List (Fin 29) := [1,10,12,18,21,24,26]
private noncomputable def box398 : List (Fin 29) := [1,8,17,18,22,23,26]
private noncomputable def box399 : List (Fin 29) := [1,5,13,17,18,26,28]
private noncomputable def box400 : List (Fin 29) := [1,9,15,17,18,22,28]
private noncomputable def box401 : List (Fin 29) := [1,9,16,17,20,22,27]
private noncomputable def box402 : List (Fin 29) := [2,9,13,17,18,22,26]
private noncomputable def box403 : List (Fin 29) := [1,11,14,17,21,23,26]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(725,box12),(319,box395),(87,box396),(1479,box394),(29,box397),(87,box398),(667,box13),(174,box399),(116,box400),(29,box401),(290,box402),(203,box403)] [] 1015
private theorem checked53 : leaf53.checkCount tally 6 376740 mask0 pos0 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos0 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq0 checked53
private noncomputable def box404 : List (Fin 29) := [2,5,6,13,16,20,24]
private noncomputable def pos54 := box404 :: pos52
private noncomputable def neg54 := box404 :: seedNeg
private noncomputable def mask54 := fullMask 1 box404 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box404 ||| a) eq52
private noncomputable def box405 : List (Fin 29) := [1,9,12,18,21,24,26]
private noncomputable def box406 : List (Fin 29) := [1,8,12,17,18,26,27]
private noncomputable def box407 : List (Fin 29) := [8,10,11,12,17,22,26]
private noncomputable def box408 : List (Fin 29) := [4,8,10,12,18,22,27]
private noncomputable def box409 : List (Fin 29) := [1,10,11,17,19,22,28]
private noncomputable def box410 : List (Fin 29) := [1,10,14,18,19,22,27]
private noncomputable def box411 : List (Fin 29) := [1,8,12,15,21,22,28]
private noncomputable def box412 : List (Fin 29) := [1,9,11,16,21,23,27]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(1247,box404),(725,box12),(58,box405),(232,box406),(406,box13),(435,box407),(58,box408),(58,box409),(29,box410),(29,box411),(87,box412)] [] 812
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box413 : List (Fin 29) := [1,5,7,10,13,22,27]
private noncomputable def pos56 := box413 :: pos54
private noncomputable def neg56 := box413 :: seedNeg
private noncomputable def mask56 := fullMask 1 box413 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box413 ||| a) eq54
private noncomputable def box414 : List (Fin 29) := [3,6,12,16,17,24,26]
private noncomputable def box415 : List (Fin 29) := [3,6,10,14,19,24,26]
private noncomputable def box416 : List (Fin 29) := [4,11,14,15,18,20,25]
private noncomputable def box417 : List (Fin 29) := [4,8,12,16,18,21,25]
private noncomputable def box418 : List (Fin 29) := [4,6,16,17,20,21,25]
private noncomputable def box419 : List (Fin 29) := [3,7,11,14,17,24,26]
private noncomputable def box420 : List (Fin 29) := [5,8,11,14,18,20,26]
private noncomputable def box421 : List (Fin 29) := [3,11,14,17,20,21,24]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(203,box12),(203,box413),(58,box414),(87,box415),(29,box416),(145,box417),(29,box418),(29,box419),(29,box420),(29,box421)] [] 203
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box422 : List (Fin 29) := [0,5,9,15,18,20,28]
private noncomputable def pos58 := box422 :: pos56
private noncomputable def neg58 := box422 :: seedNeg
private noncomputable def mask58 := fullMask 1 box422 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box422 ||| a) eq56
private noncomputable def box423 : List (Fin 29) := [2,4,8,12,16,19,26]
private noncomputable def pos59 := box423 :: pos56
private noncomputable def neg59 := box423 :: neg58
private noncomputable def mask59 := fullMask 1 box423 ||| mask56
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box423 ||| a) eq56
private noncomputable def box424 : List (Fin 29) := [2,7,12,17,21,23,25]
private noncomputable def box425 : List (Fin 29) := [1,6,13,17,22,23,27]
private noncomputable def box426 : List (Fin 29) := [6,10,11,14,20,21,24]
private noncomputable def box427 : List (Fin 29) := [6,7,11,14,17,23,25]
private noncomputable def box428 : List (Fin 29) := [5,10,12,13,17,22,25]
private noncomputable def box429 : List (Fin 29) := [6,7,10,13,20,23,25]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(29,box424),(29,box425),(29,box426),(203,box423),(58,box427),(203,box422),(174,box13),(29,box428),(87,box429)] [] 203
private theorem checked60 : leaf60.checkCount tally 6 376740 mask56 pos56 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos56 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq56 checked60
private noncomputable def box430 : List (Fin 29) := [2,5,7,11,12,23,26]
private noncomputable def pos61 := box430 :: pos59
private noncomputable def neg61 := box430 :: neg58
private noncomputable def mask61 := fullMask 1 box430 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box430 ||| a) eq59
private noncomputable def box431 : List (Fin 29) := [4,6,15,17,19,21,25]
private noncomputable def box432 : List (Fin 29) := [1,10,13,17,19,22,27]
private noncomputable def box433 : List (Fin 29) := [4,8,11,16,17,22,25]
private noncomputable def box434 : List (Fin 29) := [3,8,12,16,18,22,25]
private noncomputable def box435 : List (Fin 29) := [4,8,14,17,18,20,25]
private noncomputable def box436 : List (Fin 29) := [4,8,13,16,19,21,24]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(29,box12),(203,box430),(29,box431),(145,box13),(174,box422),(58,box432),(87,box433),(58,box434),(29,box435),(29,box436)] [] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box437 : List (Fin 29) := [4,6,8,12,16,20,23]
private noncomputable def pos63 := box437 :: pos61
private noncomputable def neg63 := box437 :: neg58
private noncomputable def mask63 := fullMask 1 box437 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box437 ||| a) eq61
private noncomputable def box438 : List (Fin 29) := [1,11,15,17,18,25,26]
private noncomputable def box439 : List (Fin 29) := [2,7,11,16,18,22,27]
private noncomputable def box440 : List (Fin 29) := [3,7,12,16,18,21,26]
private noncomputable def box441 : List (Fin 29) := [5,9,13,14,18,19,26]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(174,box12),(348,box437),(174,box13),(29,box438),(29,box422),(29,box439),(29,box440),(29,box441)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box442 : List (Fin 29) := [1,5,7,14,17,19,26]
private noncomputable def pos65 := box442 :: pos63
private noncomputable def neg65 := box442 :: neg58
private noncomputable def mask65 : Nat := unionDigits% 29 1 1 seedMask [0,9,12,16,17,20,25] [3,6,7,11,13,19,24] [2,5,6,13,16,20,24] [1,5,7,10,13,22,27] [2,4,8,12,16,19,26] [2,5,7,11,12,23,26] [4,6,8,12,16,20,23] [1,5,7,14,17,19,26]
private theorem cached65 : fullMask 1 box442 ||| mask63 = mask65 := by decide +kernel
private theorem eq65 : fullUnion 1 pos65 = mask65 := (congrArg (fun a => fullMask 1 box442 ||| a) eq63).trans cached65
private noncomputable def box443 : List (Fin 29) := [4,6,10,12,16,24,28]
private noncomputable def box444 : List (Fin 29) := [3,8,11,13,22,23,25]
private noncomputable def box445 : List (Fin 29) := [4,8,11,13,20,22,25]
private noncomputable def box446 : List (Fin 29) := [4,6,11,12,17,24,27]
private noncomputable def box447 : List (Fin 29) := [6,8,12,13,17,22,25]
private noncomputable def box448 : List (Fin 29) := [3,6,11,12,18,22,28]
private noncomputable def box449 : List (Fin 29) := [4,8,12,16,18,22,24]
private noncomputable def box450 : List (Fin 29) := [3,6,10,13,18,23,27]
private noncomputable def box451 : List (Fin 29) := [4,9,12,15,17,21,25]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(145,box12),(261,box442),(29,box443),(29,box444),(116,box445),(29,box446),(116,box13),(29,box447),(29,box448),(29,box449),(29,box408),(29,box450),(29,box451)] [(58,box8)] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box452 : List (Fin 29) := [2,4,9,13,17,19,22]
private noncomputable def pos67 := box452 :: pos65
private noncomputable def neg67 := box452 :: neg58
private noncomputable def mask67 := fullMask 1 box452 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box452 ||| a) eq65
private noncomputable def box453 : List (Fin 29) := [4,7,11,14,16,24,26]
private noncomputable def box454 : List (Fin 29) := [4,7,11,15,16,23,26]
private noncomputable def box455 : List (Fin 29) := [1,6,12,14,21,25,27]
private noncomputable def box456 : List (Fin 29) := [3,7,8,12,20,23,28]
private noncomputable def box457 : List (Fin 29) := [4,7,8,12,21,24,27]
private noncomputable def box458 : List (Fin 29) := [1,6,8,14,23,25,28]
private noncomputable def box459 : List (Fin 29) := [1,6,8,16,20,25,28]
private noncomputable def box460 : List (Fin 29) := [1,7,8,15,20,25,28]
private noncomputable def box461 : List (Fin 29) := [1,7,12,17,20,25,26]
private noncomputable def box462 : List (Fin 29) := [1,8,12,16,18,24,27]
private noncomputable def box463 : List (Fin 29) := [1,8,12,16,21,24,26]
private noncomputable def box464 : List (Fin 29) := [1,8,12,15,21,25,26]
private noncomputable def box465 : List (Fin 29) := [5,7,11,12,16,23,27]
private noncomputable def box466 : List (Fin 29) := [6,7,10,12,17,25,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(29,box453),(319,box454),(1247,box452),(319,box422),(87,box455),(696,box13),(87,box456),(29,box457),(261,box458),(290,box459),(58,box460),(29,box461),(87,box462),(174,box463),(29,box464),(116,box465),(348,box466)] [] 1015
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box467 : List (Fin 29) := [4,6,8,12,16,17,26]
private noncomputable def pos69 := box467 :: pos67
private noncomputable def neg69 := box467 :: neg58
private noncomputable def mask69 := fullMask 1 box467 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box467 ||| a) eq67
private noncomputable def box468 : List (Fin 29) := [7,10,12,13,18,20,25]
private noncomputable def box469 : List (Fin 29) := [4,5,13,17,19,23,25]
private noncomputable def box470 : List (Fin 29) := [7,11,13,18,20,21,22]
private noncomputable def box471 : List (Fin 29) := [5,7,11,13,20,22,25]
private noncomputable def box472 : List (Fin 29) := [5,7,11,14,18,22,25]
private noncomputable def box473 : List (Fin 29) := [4,9,11,17,19,20,25]
private noncomputable def box474 : List (Fin 29) := [1,10,11,17,20,22,27]
private noncomputable def box475 : List (Fin 29) := [2,7,13,18,20,22,25]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(725,box12),(58,box468),(841,box467),(58,box469),(812,box13),(87,box470),(406,box471),(145,box472),(29,box473),(29,box474),(87,box422),(116,box475)] [(29,box1)] 812
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box476 : List (Fin 29) := [1,3,6,16,19,21,25]
private noncomputable def pos71 := box476 :: pos69
private noncomputable def neg71 := box476 :: neg58
private noncomputable def mask71 := fullMask 1 box476 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box476 ||| a) eq69
private noncomputable def box477 : List (Fin 29) := [6,9,11,14,15,20,27]
private noncomputable def box478 : List (Fin 29) := [2,10,11,13,18,22,27]
private noncomputable def box479 : List (Fin 29) := [4,10,11,14,15,24,26]
private noncomputable def box480 : List (Fin 29) := [5,8,11,12,17,23,26]
private noncomputable def box481 : List (Fin 29) := [5,8,12,13,14,24,27]
private noncomputable def box482 : List (Fin 29) := [2,9,12,14,17,24,26]
private noncomputable def box483 : List (Fin 29) := [6,7,10,12,14,24,28]
private noncomputable def box484 : List (Fin 29) := [6,8,11,14,17,23,24]
private noncomputable def box485 : List (Fin 29) := [4,7,10,12,17,23,27]
private noncomputable def box486 : List (Fin 29) := [4,8,11,13,17,22,26]
private noncomputable def box487 : List (Fin 29) := [2,9,10,13,17,24,27]
private noncomputable def box488 : List (Fin 29) := [2,8,11,13,17,24,27]
private noncomputable def box489 : List (Fin 29) := [4,8,11,14,15,22,27]
private noncomputable def box490 : List (Fin 29) := [5,7,11,14,15,22,27]
private noncomputable def box491 : List (Fin 29) := [6,8,10,14,15,24,26]
private noncomputable def box492 : List (Fin 29) := [5,8,12,14,18,22,24]
private noncomputable def box493 : List (Fin 29) := [2,7,10,13,18,24,27]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(3712,box12),(10266,box476),(551,box477),(1711,box222),(1682,box13),(1798,box478),(3741,box422),(261,box479),(2349,box480),(1682,box481),(1102,box482),(1682,box483),(174,box484),(1189,box485),(2552,box486),(29,box487),(609,box488),(609,box489),(232,box490),(29,box491),(1131,box492),(754,box493)] [] 9135
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box494 : List (Fin 29) := [2,4,6,9,12,18,28]
private noncomputable def pos73 := box494 :: pos71
private noncomputable def neg73 := box494 :: neg58
private noncomputable def mask73 := fullMask 1 box494 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box494 ||| a) eq71
private noncomputable def box495 : List (Fin 29) := [1,8,13,16,20,23,26]
private noncomputable def box496 : List (Fin 29) := [7,11,14,16,17,20,23]
private noncomputable def box497 : List (Fin 29) := [5,8,11,15,17,21,25]
private noncomputable def box498 : List (Fin 29) := [1,11,15,17,19,22,26]
private noncomputable def box499 : List (Fin 29) := [1,8,14,17,19,23,26]
private noncomputable def box500 : List (Fin 29) := [5,7,12,17,18,20,25]
private noncomputable def box501 : List (Fin 29) := [5,7,13,15,17,21,25]
private noncomputable def box502 : List (Fin 29) := [5,7,11,13,19,22,25]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(203,box494),(203,box13),(116,box495),(29,box496),(29,box497),(29,box498),(58,box499),(29,box500),(29,box501),(116,box502)] [] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box503 : List (Fin 29) := [5,7,11,12,13,18,22]
private noncomputable def pos75 := box503 :: pos73
private noncomputable def neg75 := box503 :: neg58
private noncomputable def mask75 := fullMask 1 box503 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box503 ||| a) eq73
private noncomputable def box504 : List (Fin 29) := [4,8,13,14,17,20,26]
private noncomputable def box505 : List (Fin 29) := [4,6,8,16,19,25,26]
private noncomputable def box506 : List (Fin 29) := [4,6,12,13,17,24,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(203,box12),(232,box503),(203,box13),(29,box504),(145,box505),(29,box506)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box507 : List (Fin 29) := [1,2,9,14,17,23,25]
private noncomputable def pos77 := box507 :: pos75
private noncomputable def neg77 := box507 :: neg58
private noncomputable def mask77 := fullMask 1 box507 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box507 ||| a) eq75
private noncomputable def box508 : List (Fin 29) := [4,7,8,13,19,21,28]
private noncomputable def box509 : List (Fin 29) := [4,7,8,15,18,22,27]
private noncomputable def box510 : List (Fin 29) := [6,7,8,13,19,22,27]
private noncomputable def box511 : List (Fin 29) := [4,7,12,16,18,22,24]
private noncomputable def box512 : List (Fin 29) := [4,7,11,15,20,22,24]
private noncomputable def box513 : List (Fin 29) := [5,6,11,12,16,24,27]
private noncomputable def box514 : List (Fin 29) := [3,6,12,13,19,21,27]
private noncomputable def box515 : List (Fin 29) := [3,6,11,13,20,21,27]
private noncomputable def box516 : List (Fin 29) := [3,6,8,12,22,24,27]
private noncomputable def box517 : List (Fin 29) := [3,7,11,14,19,21,26]
private noncomputable def box518 : List (Fin 29) := [4,8,11,12,19,22,26]
private noncomputable def box519 : List (Fin 29) := [4,7,12,14,16,22,26]
private noncomputable def box520 : List (Fin 29) := [3,6,8,16,20,24,26]
private noncomputable def box521 : List (Fin 29) := [4,7,11,13,18,20,27]
private noncomputable def box522 : List (Fin 29) := [5,7,10,13,19,21,26]
private noncomputable def box523 : List (Fin 29) := [4,6,8,13,16,24,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(1856,box507),(29,box508),(1363,box422),(87,box509),(145,box510),(232,box511),(29,box512),(29,box513),(261,box514),(203,box515),(464,box516),(493,box13),(232,box517),(551,box518),(319,box519),(116,box520),(145,box521),(609,box522),(435,box523)] [(29,box14)] 1827
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box524 : List (Fin 29) := [1,3,6,12,18,24,27]
private noncomputable def pos79 := box524 :: pos77
private noncomputable def neg79 := box524 :: neg58
private noncomputable def mask79 := fullMask 1 box524 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box524 ||| a) eq77
private noncomputable def box525 : List (Fin 29) := [4,8,13,14,17,21,25]
private noncomputable def box526 : List (Fin 29) := [5,8,10,14,16,22,26]
private noncomputable def box527 : List (Fin 29) := [5,7,10,15,17,21,26]
private noncomputable def box528 : List (Fin 29) := [4,7,11,13,20,22,25]
private noncomputable def box529 : List (Fin 29) := [5,10,11,13,17,20,26]
private noncomputable def box530 : List (Fin 29) := [2,7,13,14,19,22,26]
private noncomputable def box531 : List (Fin 29) := [4,8,11,16,17,21,25]
private noncomputable def box532 : List (Fin 29) := [7,10,11,14,19,21,23]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(174,box12),(58,box525),(203,box524),(87,box526),(58,box527),(87,box528),(29,box529),(29,box422),(29,box530),(58,box531),(29,box532)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box533 : List (Fin 29) := [4,6,8,12,17,20,25]
private noncomputable def pos81 := box533 :: pos79
private noncomputable def neg81 := box533 :: neg58
private noncomputable def mask81 : Nat := unionDigits% 29 1 1 mask65 [2,4,9,13,17,19,22] [4,6,8,12,16,17,26] [1,3,6,16,19,21,25] [2,4,6,9,12,18,28] [5,7,11,12,13,18,22] [1,2,9,14,17,23,25] [1,3,6,12,18,24,27] [4,6,8,12,17,20,25]
private theorem cached81 : fullMask 1 box533 ||| mask79 = mask81 := by decide +kernel
private theorem eq81 : fullUnion 1 pos81 = mask81 := (congrArg (fun a => fullMask 1 box533 ||| a) eq79).trans cached81
private noncomputable def box534 : List (Fin 29) := [1,5,13,16,20,23,27]
private noncomputable def box535 : List (Fin 29) := [3,5,10,13,18,24,27]
private noncomputable def box536 : List (Fin 29) := [3,9,11,14,16,22,26]
private noncomputable def box537 : List (Fin 29) := [2,7,11,16,18,22,26]
private noncomputable def box538 : List (Fin 29) := [5,7,11,13,16,22,26]
private noncomputable def box539 : List (Fin 29) := [7,11,13,14,17,19,24]
private noncomputable def box540 : List (Fin 29) := [1,7,13,17,19,23,26]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(29,box534),(145,box12),(203,box533),(29,box535),(145,box13),(29,box536),(58,box537),(58,box422),(87,box538),(29,box539),(29,box540)] [] 203
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box541 : List (Fin 29) := [2,4,7,12,17,23,26]
private noncomputable def pos83 := box541 :: pos81
private noncomputable def neg83 := box541 :: neg58
private noncomputable def mask83 := fullMask 1 box541 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box541 ||| a) eq81
private noncomputable def box542 : List (Fin 29) := [6,8,10,13,18,21,25]
private noncomputable def box543 : List (Fin 29) := [1,8,10,16,20,22,27]
private noncomputable def box544 : List (Fin 29) := [6,10,13,14,16,19,25]
private noncomputable def box545 : List (Fin 29) := [3,8,13,15,18,21,24]
private noncomputable def box546 : List (Fin 29) := [5,8,11,15,16,21,25]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(203,box541),(116,box542),(29,box543),(203,box422),(174,box13),(58,box544),(29,box545),(29,box546)] [] 203
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box547 : List (Fin 29) := [1,5,10,12,16,20,27]
private noncomputable def pos85 := box547 :: pos83
private noncomputable def neg85 := box547 :: neg58
private noncomputable def mask85 := fullMask 1 box547 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box547 ||| a) eq83
private noncomputable def box548 : List (Fin 29) := [3,6,13,14,17,22,26]
private noncomputable def box549 : List (Fin 29) := [3,7,11,14,18,21,26]
private noncomputable def box550 : List (Fin 29) := [4,6,8,17,21,24,25]
private noncomputable def box551 : List (Fin 29) := [3,7,8,13,23,24,26]
private noncomputable def box552 : List (Fin 29) := [3,7,12,14,18,22,25]
private noncomputable def box553 : List (Fin 29) := [3,8,12,14,18,22,24]
private noncomputable def box554 : List (Fin 29) := [4,6,7,17,21,24,26]
private noncomputable def box555 : List (Fin 29) := [6,7,11,13,19,22,24]
private noncomputable def box556 : List (Fin 29) := [4,6,10,14,18,22,26]
private noncomputable def box557 : List (Fin 29) := [2,7,11,13,18,24,26]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(377,box12),(406,box547),(58,box548),(174,box549),(203,box550),(58,box551),(116,box136),(87,box552),(29,box553),(29,box554),(29,box555),(29,box422),(58,box556),(29,box557)] [] 406
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box558 : List (Fin 29) := [1,7,11,15,17,18,23]
private noncomputable def pos87 := box558 :: pos85
private noncomputable def neg87 := box558 :: neg58
private noncomputable def mask87 := fullMask 1 box558 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box558 ||| a) eq85
private noncomputable def box559 : List (Fin 29) := [2,5,7,12,20,25,28]
private noncomputable def box560 : List (Fin 29) := [3,6,9,13,19,22,27]
private noncomputable def box561 : List (Fin 29) := [2,6,9,13,22,25,26]
private noncomputable def box562 : List (Fin 29) := [4,5,10,14,20,22,26]
private noncomputable def box563 : List (Fin 29) := [3,4,8,11,21,25,28]
private noncomputable def box564 : List (Fin 29) := [4,6,11,13,16,25,26]
private noncomputable def box565 : List (Fin 29) := [4,8,10,12,20,21,26]
private noncomputable def box566 : List (Fin 29) := [4,7,12,14,16,22,25]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(58,box559),(261,box558),(145,box13),(58,box560),(87,box561),(116,box422),(29,box562),(29,box563),(58,box564),(29,box565),(29,box566)] [(58,box14)] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box567 : List (Fin 29) := [1,5,8,11,17,24,27]
private noncomputable def pos89 := box567 :: pos87
private noncomputable def neg89 := box567 :: neg58
private noncomputable def mask89 := fullMask 1 box567 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box567 ||| a) eq87
private noncomputable def box568 : List (Fin 29) := [3,6,13,16,18,20,26]
private noncomputable def box569 : List (Fin 29) := [4,6,10,16,19,21,25]
private noncomputable def box570 : List (Fin 29) := [2,7,12,14,20,22,25]
private noncomputable def box571 : List (Fin 29) := [3,6,10,13,20,22,26]
private noncomputable def box572 : List (Fin 29) := [4,7,12,16,18,22,23]
private noncomputable def box573 : List (Fin 29) := [4,7,11,14,18,21,25]
private noncomputable def box574 : List (Fin 29) := [3,10,13,14,16,21,25]
private noncomputable def box575 : List (Fin 29) := [4,9,12,13,15,21,26]
private noncomputable def box576 : List (Fin 29) := [3,6,14,15,16,22,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(174,box12),(203,box567),(29,box568),(29,box569),(29,box570),(116,box571),(29,box572),(116,box573),(29,box574),(29,box575),(29,box576),(29,box422)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box577 : List (Fin 29) := [1,7,10,11,18,21,26]
private noncomputable def pos91 := box577 :: pos89
private noncomputable def neg91 := box577 :: neg58
private noncomputable def mask91 := fullMask 1 box577 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box577 ||| a) eq89
private noncomputable def box578 : List (Fin 29) := [4,6,12,13,17,24,25]
private noncomputable def box579 : List (Fin 29) := [3,5,13,14,19,22,25]
private noncomputable def box580 : List (Fin 29) := [4,5,8,16,17,24,27]
private noncomputable def box581 : List (Fin 29) := [3,5,12,16,17,22,26]
private noncomputable def box582 : List (Fin 29) := [3,8,12,14,16,20,26]
private noncomputable def box583 : List (Fin 29) := [3,4,8,16,19,24,27]
private noncomputable def box584 : List (Fin 29) := [3,8,11,14,16,22,25]
private noncomputable def box585 : List (Fin 29) := [3,6,12,15,17,22,25]
private noncomputable def box586 : List (Fin 29) := [3,5,9,14,17,24,27]
private noncomputable def box587 : List (Fin 29) := [3,6,8,13,19,23,27]
private noncomputable def box588 : List (Fin 29) := [3,6,7,13,20,24,27]
private noncomputable def box589 : List (Fin 29) := [2,6,8,14,20,23,27]
private noncomputable def box590 : List (Fin 29) := [5,6,12,14,16,22,25]
private noncomputable def box591 : List (Fin 29) := [4,6,10,13,16,22,27]
private noncomputable def box592 : List (Fin 29) := [2,5,12,16,20,22,25]
private noncomputable def box593 : List (Fin 29) := [3,5,8,13,17,23,28]
private noncomputable def box594 : List (Fin 29) := [3,4,6,13,22,24,28]
private noncomputable def box595 : List (Fin 29) := [4,8,13,14,17,20,24]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(2146,box12),(2929,box577),(870,box578),(754,box579),(725,box422),(290,box13),(870,box580),(58,box581),(58,box582),(232,box583),(551,box584),(522,box585),(174,box586),(116,box587),(116,box588),(667,box589),(116,box590),(580,box591),(232,box592),(116,box593),(58,box594),(435,box595)] [] 3045
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box596 : List (Fin 29) := [3,6,7,10,16,22,27]
private noncomputable def pos93 := box596 :: pos91
private noncomputable def neg93 := box596 :: neg58
private noncomputable def mask93 := fullMask 1 box596 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box596 ||| a) eq91
private noncomputable def box597 : List (Fin 29) := [1,4,11,13,17,26,28]
private noncomputable def box598 : List (Fin 29) := [4,7,11,13,18,22,24]
private noncomputable def box599 : List (Fin 29) := [1,6,12,14,19,25,26]
private noncomputable def box600 : List (Fin 29) := [2,8,12,17,18,21,24]
private noncomputable def box601 : List (Fin 29) := [1,5,13,17,20,24,25]
private noncomputable def box602 : List (Fin 29) := [2,5,12,13,18,23,27]
private noncomputable def box603 : List (Fin 29) := [2,8,12,15,18,20,26]
private noncomputable def box604 : List (Fin 29) := [1,9,12,13,20,23,26]
private noncomputable def box605 : List (Fin 29) := [1,5,12,14,22,24,26]
private noncomputable def box606 : List (Fin 29) := [1,5,11,16,20,24,26]
private noncomputable def box607 : List (Fin 29) := [1,5,11,17,21,23,26]
private noncomputable def box608 : List (Fin 29) := [1,7,12,14,20,23,26]
private noncomputable def box609 : List (Fin 29) := [4,8,10,13,18,21,25]
private noncomputable def box610 : List (Fin 29) := [3,8,12,14,17,21,24]
private noncomputable def box611 : List (Fin 29) := [4,8,11,14,17,21,24]
private noncomputable def box612 : List (Fin 29) := [2,4,12,14,20,24,26]
private noncomputable def box613 : List (Fin 29) := [3,8,11,13,18,20,26]
private noncomputable def box614 : List (Fin 29) := [4,8,13,14,17,18,26]
private noncomputable def box615 : List (Fin 29) := [4,8,12,14,17,19,25]
private noncomputable def box616 : List (Fin 29) := [2,9,12,13,18,21,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(87,box597),(116,box13),(1073,box12),(464,box422),(29,box598),(1421,box596),(203,box599),(58,box600),(464,box601),(87,box602),(87,box603),(58,box604),(203,box605),(203,box606),(203,box607),(174,box608),(609,box609),(87,box610),(348,box611),(116,box612),(58,box613),(29,box614),(348,box615),(203,box616)] [] 1624
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box617 : List (Fin 29) := [1,4,8,16,21,24,26]
private noncomputable def pos95 := box617 :: pos93
private noncomputable def neg95 := box617 :: neg58
private noncomputable def mask95 := fullMask 1 box617 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box617 ||| a) eq93
private noncomputable def box618 : List (Fin 29) := [4,8,11,12,17,19,27]
private noncomputable def box619 : List (Fin 29) := [5,7,12,13,17,19,25]
private noncomputable def box620 : List (Fin 29) := [3,6,10,14,18,22,25]
private noncomputable def box621 : List (Fin 29) := [2,7,11,14,18,22,25]
private noncomputable def box622 : List (Fin 29) := [2,6,11,14,18,23,25]
private noncomputable def box623 : List (Fin 29) := [3,6,10,12,20,22,26]
private noncomputable def box624 : List (Fin 29) := [2,6,10,13,20,22,26]
private noncomputable def box625 : List (Fin 29) := [3,6,10,13,16,22,27]
private noncomputable def box626 : List (Fin 29) := [4,6,9,12,17,23,27]
private noncomputable def box627 : List (Fin 29) := [4,7,10,13,15,22,26]
private noncomputable def box628 : List (Fin 29) := [5,7,11,13,18,20,24]
private noncomputable def box629 : List (Fin 29) := [4,8,12,14,17,20,23]
private noncomputable def box630 : List (Fin 29) := [3,7,10,12,20,22,25]
private noncomputable def box631 : List (Fin 29) := [6,8,11,13,17,20,23]
private noncomputable def box632 : List (Fin 29) := [6,8,10,12,17,20,25]
private noncomputable def box633 : List (Fin 29) := [3,8,11,13,17,20,26]
private noncomputable def box634 : List (Fin 29) := [3,7,11,12,17,21,27]
private noncomputable def box635 : List (Fin 29) := [1,4,7,12,22,25,28]
private noncomputable def box636 : List (Fin 29) := [1,5,11,12,17,25,28]
private noncomputable def box637 : List (Fin 29) := [2,5,11,14,19,22,26]
private noncomputable def box638 : List (Fin 29) := [1,6,10,14,19,23,27]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(841,box12),(841,box422),(464,box13),(29,box618),(1189,box617),(609,box619),(29,box620),(348,box621),(435,box622),(87,box623),(29,box624),(638,box625),(145,box626),(145,box627),(174,box628),(174,box629),(58,box630),(58,box631),(203,box632),(174,box633),(377,box634),(116,box635),(29,box636),(174,box637),(174,box638),(29,box349)] [] 1827
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box639 : List (Fin 29) := [1,7,10,14,19,24,25]
private noncomputable def box640 : List (Fin 29) := [1,7,10,13,17,25,26]
private noncomputable def box641 : List (Fin 29) := [1,7,10,12,20,22,27]
private noncomputable def box642 : List (Fin 29) := [1,11,12,16,17,20,25]
private noncomputable def box643 : List (Fin 29) := [3,4,5,17,19,25,27]
private noncomputable def box644 : List (Fin 29) := [3,4,6,11,17,24,28]
private noncomputable def box645 : List (Fin 29) := [2,5,6,11,14,27,28]
private noncomputable def box646 : List (Fin 29) := [0,2,6,15,22,27,28]
private noncomputable def box647 : List (Fin 29) := [4,7,9,14,18,20,23]
private noncomputable def box648 : List (Fin 29) := [6,8,9,15,18,19,21]
private noncomputable def box649 : List (Fin 29) := [0,5,13,15,20,24,26]
private noncomputable def box650 : List (Fin 29) := [0,5,12,16,21,23,26]
private noncomputable def box651 : List (Fin 29) := [4,5,11,14,16,21,24]
private noncomputable def box652 : List (Fin 29) := [0,5,10,16,22,25,26]
private noncomputable def box653 : List (Fin 29) := [3,4,10,13,16,25,26]
private noncomputable def box654 : List (Fin 29) := [2,3,13,16,18,21,26]
private noncomputable def box655 : List (Fin 29) := [2,3,11,17,20,21,26]
private noncomputable def box656 : List (Fin 29) := [7,8,11,13,15,18,22]
private noncomputable def box657 : List (Fin 29) := [3,6,11,13,15,22,25]
private noncomputable def box658 : List (Fin 29) := [2,8,12,13,15,22,24]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(5104,box639),(6757,box640),(13311,box641),(2436,box642),(5017,box643),(11600,box644),(5452,box645),(87,box646),(10121,box647),(7018,box648),(8149,box649),(7018,box650),(87,box651),(1885,box652),(783,box653),(10469,box12),(6438,box654),(319,box655),(4031,box656),(3451,box657),(4843,box658)] [] 27608
private theorem checked97 : leaf97.checkCount tally 6 376740 mask95 pos95 neg58 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq95 checked97
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg58 := SignCertificate.splitExcludes box617 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg58 := SignCertificate.splitExcludes box596 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg58 := SignCertificate.splitExcludes box577 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg58 := SignCertificate.splitExcludes box567 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg58 := SignCertificate.splitExcludes box558 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg58 := SignCertificate.splitExcludes box547 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg58 := SignCertificate.splitExcludes box541 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg58 := SignCertificate.splitExcludes box533 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg58 := SignCertificate.splitExcludes box524 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg58 := SignCertificate.splitExcludes box507 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg58 := SignCertificate.splitExcludes box503 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg58 := SignCertificate.splitExcludes box494 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg58 := SignCertificate.splitExcludes box476 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg58 := SignCertificate.splitExcludes box467 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg58 := SignCertificate.splitExcludes box452 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg58 := SignCertificate.splitExcludes box442 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg58 := SignCertificate.splitExcludes box437 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg58 := SignCertificate.splitExcludes box430 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.splitExcludes box423 (by decide) ok61 ok60
private noncomputable def box659 : List (Fin 29) := [4,6,11,13,15,18,20]
private noncomputable def pos98 := box659 :: pos58
private noncomputable def neg98 := box659 :: seedNeg
private noncomputable def mask98 := fullMask 1 box659 ||| mask58
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box659 ||| a) eq58
private noncomputable def box660 : List (Fin 29) := [4,5,8,16,22,25,26]
private noncomputable def box661 : List (Fin 29) := [1,7,12,17,22,24,26]
private noncomputable def box662 : List (Fin 29) := [1,6,8,16,22,25,28]
private noncomputable def box663 : List (Fin 29) := [5,7,8,12,17,23,28]
private noncomputable def box664 : List (Fin 29) := [5,7,9,12,19,24,26]
private noncomputable def box665 : List (Fin 29) := [7,8,9,12,21,22,26]
private noncomputable def box666 : List (Fin 29) := [5,8,9,12,18,24,26]
private noncomputable def box667 : List (Fin 29) := [1,5,8,17,22,26,28]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(203,box12),(261,box659),(58,box660),(29,box661),(203,box13),(29,box662),(29,box663),(29,box664),(29,box665),(29,box666),(29,box667)] [(87,box422)] 203
private theorem checked99 : leaf99.checkCount tally 6 376740 mask58 pos58 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos58 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq58 checked99
private noncomputable def box668 : List (Fin 29) := [1,3,10,13,16,21,26]
private noncomputable def pos100 := box668 :: pos98
private noncomputable def neg100 := box668 :: seedNeg
private noncomputable def mask100 := fullMask 1 box668 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box668 ||| a) eq98
private noncomputable def box669 : List (Fin 29) := [5,6,12,15,18,22,25]
private noncomputable def box670 : List (Fin 29) := [5,7,8,18,20,24,25]
private noncomputable def box671 : List (Fin 29) := [6,7,11,17,19,20,25]
private noncomputable def box672 : List (Fin 29) := [5,7,12,16,19,20,25]
private noncomputable def box673 : List (Fin 29) := [5,6,7,14,20,24,27]
private noncomputable def box674 : List (Fin 29) := [6,8,11,14,18,22,24]
private noncomputable def box675 : List (Fin 29) := [5,7,9,12,18,22,27]
private noncomputable def box676 : List (Fin 29) := [4,7,8,12,19,22,28]
private noncomputable def box677 : List (Fin 29) := [4,7,8,14,19,22,27]
private noncomputable def box678 : List (Fin 29) := [6,7,12,13,18,22,25]
private noncomputable def box679 : List (Fin 29) := [5,6,8,14,17,24,27]
private noncomputable def box680 : List (Fin 29) := [5,8,11,16,18,20,25]
private noncomputable def box681 : List (Fin 29) := [4,6,8,12,20,24,27]
private noncomputable def box682 : List (Fin 29) := [4,7,11,17,20,22,24]
private noncomputable def box683 : List (Fin 29) := [4,7,10,14,18,24,25]
private noncomputable def box684 : List (Fin 29) := [4,7,12,14,17,23,25]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(1421,box12),(348,box669),(1827,box668),(58,box670),(203,box671),(87,box672),(87,box673),(174,box674),(203,box13),(319,box675),(203,box676),(58,box677),(58,box678),(348,box679),(377,box680),(406,box681),(58,box682),(290,box683),(203,box684)] [] 1624
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box685 : List (Fin 29) := [0,5,8,14,18,23,27]
private noncomputable def pos102 := box685 :: pos100
private noncomputable def neg102 := box685 :: seedNeg
private noncomputable def mask102 : Nat := unionDigits% 29 1 1 seedMask [0,9,12,16,17,20,25] [3,6,7,11,13,19,24] [2,5,6,13,16,20,24] [1,5,7,10,13,22,27] [0,5,9,15,18,20,28] [4,6,11,13,15,18,20] [1,3,10,13,16,21,26] [0,5,8,14,18,23,27]
private theorem cached102 : fullMask 1 box685 ||| mask100 = mask102 := by decide +kernel
private theorem eq102 : fullUnion 1 pos102 = mask102 := (congrArg (fun a => fullMask 1 box685 ||| a) eq100).trans cached102
private noncomputable def box686 : List (Fin 29) := [1,7,10,13,17,20,24]
private noncomputable def pos103 := box686 :: pos100
private noncomputable def neg103 := box686 :: neg102
private noncomputable def mask103 : Nat := unionDigits% 29 1 1 seedMask [0,9,12,16,17,20,25] [3,6,7,11,13,19,24] [2,5,6,13,16,20,24] [1,5,7,10,13,22,27] [0,5,9,15,18,20,28] [4,6,11,13,15,18,20] [1,3,10,13,16,21,26] [1,7,10,13,17,20,24]
private theorem cached103 : fullMask 1 box686 ||| mask100 = mask103 := by decide +kernel
private theorem eq103 : fullUnion 1 pos103 = mask103 := (congrArg (fun a => fullMask 1 box686 ||| a) eq100).trans cached103
private noncomputable def box687 : List (Fin 29) := [3,6,12,14,18,21,27]
private noncomputable def box688 : List (Fin 29) := [4,9,12,14,16,21,26]
private noncomputable def box689 : List (Fin 29) := [3,4,13,15,21,24,26]
private noncomputable def box690 : List (Fin 29) := [3,4,11,16,22,24,26]
private noncomputable def box691 : List (Fin 29) := [4,5,12,15,19,22,26]
private noncomputable def box692 : List (Fin 29) := [3,5,11,16,21,22,26]
private noncomputable def box693 : List (Fin 29) := [4,6,9,11,16,25,28]
private noncomputable def box694 : List (Fin 29) := [3,4,8,14,19,25,28]
private noncomputable def box695 : List (Fin 29) := [4,6,9,16,19,22,26]
private noncomputable def box696 : List (Fin 29) := [4,6,11,12,19,22,27]
private noncomputable def box697 : List (Fin 29) := [3,6,9,12,18,26,27]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(493,box12),(145,box687),(464,box685),(1131,box686),(58,box688),(29,box689),(145,box690),(58,box691),(406,box692),(290,box693),(29,box694),(58,box695),(145,box696),(58,box697)] [(145,box14)] 812
private theorem checked104 : leaf104.checkCount tally 6 376740 mask100 pos100 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos100 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq100 checked104
private noncomputable def box698 : List (Fin 29) := [3,6,10,11,13,21,26]
private noncomputable def pos105 := box698 :: pos103
private noncomputable def neg105 := box698 :: neg102
private noncomputable def mask105 := fullMask 1 box698 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box698 ||| a) eq103
private noncomputable def box699 : List (Fin 29) := [4,7,13,15,17,22,25]
private noncomputable def box700 : List (Fin 29) := [1,7,16,17,20,22,27]
private noncomputable def box701 : List (Fin 29) := [3,6,11,17,20,22,25]
private noncomputable def box702 : List (Fin 29) := [4,11,12,14,19,20,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(203,box12),(232,box698),(203,box685),(58,box699),(29,box700),(116,box701),(29,box702)] [(29,box1)] 203
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box703 : List (Fin 29) := [1,5,11,15,17,20,25]
private noncomputable def pos107 := box703 :: pos105
private noncomputable def neg107 := box703 :: neg102
private noncomputable def mask107 := fullMask 1 box703 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box703 ||| a) eq105
private noncomputable def box704 : List (Fin 29) := [4,8,9,12,16,22,28]
private noncomputable def box705 : List (Fin 29) := [4,6,10,12,18,21,28]
private noncomputable def box706 : List (Fin 29) := [2,7,8,12,21,23,28]
private noncomputable def box707 : List (Fin 29) := [2,7,10,13,21,24,26]
private noncomputable def box708 : List (Fin 29) := [3,7,10,13,16,22,28]
private noncomputable def box709 : List (Fin 29) := [3,7,9,13,19,24,26]
private noncomputable def box710 : List (Fin 29) := [4,7,9,12,20,23,26]
private noncomputable def box711 : List (Fin 29) := [3,8,12,13,18,22,26]
private noncomputable def box712 : List (Fin 29) := [4,7,10,13,19,22,26]
private noncomputable def box713 : List (Fin 29) := [2,4,12,13,18,24,28]
private noncomputable def box714 : List (Fin 29) := [4,9,12,13,21,22,24]
private noncomputable def box715 : List (Fin 29) := [4,7,9,12,17,22,28]
private noncomputable def box716 : List (Fin 29) := [4,7,9,13,18,24,26]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(986,box12),(3799,box703),(1247,box13),(1392,box685),(870,box704),(290,box705),(116,box706),(58,box707),(261,box708),(870,box709),(145,box710),(261,box711),(783,box712),(29,box713),(319,box714),(87,box715),(58,box716),(58,box511)] [(696,box14)] 2639
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box717 : List (Fin 29) := [5,7,11,13,16,17,21]
private noncomputable def pos109 := box717 :: pos107
private noncomputable def neg109 := box717 :: neg102
private noncomputable def mask109 := fullMask 1 box717 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box717 ||| a) eq107
private noncomputable def box718 : List (Fin 29) := [4,6,10,12,18,25,26]
private noncomputable def box719 : List (Fin 29) := [2,6,8,18,20,25,26]
private noncomputable def box720 : List (Fin 29) := [4,7,11,12,19,22,26]
private noncomputable def box721 : List (Fin 29) := [4,6,8,18,20,22,26]
private noncomputable def box722 : List (Fin 29) := [4,10,12,15,17,20,25]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(261,box12),(87,box718),(203,box717),(116,box13),(29,box719),(87,box685),(29,box720),(58,box721),(29,box722)] [(58,box422)] 203
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box723 : List (Fin 29) := [2,4,6,11,13,20,28]
private noncomputable def pos111 := box723 :: pos109
private noncomputable def neg111 := box723 :: neg102
private noncomputable def mask111 := fullMask 1 box723 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box723 ||| a) eq109
private noncomputable def box724 : List (Fin 29) := [3,10,12,16,18,21,24]
private noncomputable def box725 : List (Fin 29) := [3,10,12,14,17,22,25]
private noncomputable def box726 : List (Fin 29) := [3,7,14,16,17,22,25]
private noncomputable def box727 : List (Fin 29) := [3,7,10,15,20,22,25]
private noncomputable def box728 : List (Fin 29) := [1,9,14,16,20,22,26]
private noncomputable def box729 : List (Fin 29) := [1,8,10,16,20,25,26]
private noncomputable def box730 : List (Fin 29) := [4,7,10,16,17,21,26]
private noncomputable def box731 : List (Fin 29) := [1,9,13,15,19,23,26]
private noncomputable def box732 : List (Fin 29) := [1,9,12,17,18,24,26]
private noncomputable def box733 : List (Fin 29) := [1,9,11,15,19,25,26]
private noncomputable def box734 : List (Fin 29) := [6,9,10,16,17,20,25]
private noncomputable def box735 : List (Fin 29) := [3,7,12,16,19,22,24]
private noncomputable def box736 : List (Fin 29) := [1,9,14,17,19,24,25]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(609,box723),(551,box685),(29,box724),(58,box725),(58,box726),(232,box727),(87,box728),(58,box729),(58,box730),(58,box731),(290,box732),(58,box733),(87,box734),(174,box735),(58,box736),(58,box13)] [] 609
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box737 : List (Fin 29) := [3,4,7,12,17,22,26]
private noncomputable def pos113 := box737 :: pos111
private noncomputable def neg113 := box737 :: neg102
private noncomputable def mask113 := fullMask 1 box737 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box737 ||| a) eq111
private noncomputable def box738 : List (Fin 29) := [3,7,12,13,20,21,26]
private noncomputable def box739 : List (Fin 29) := [7,10,12,17,19,20,22]
private noncomputable def box740 : List (Fin 29) := [5,11,15,16,19,20,22]
private noncomputable def box741 : List (Fin 29) := [6,9,11,13,16,21,25]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(29,box134),(203,box685),(203,box12),(29,box738),(174,box737),(29,box739),(29,box740),(145,box741)] [] 203
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box742 : List (Fin 29) := [4,7,10,12,16,20,25]
private noncomputable def pos115 := box742 :: pos113
private noncomputable def neg115 := box742 :: neg102
private noncomputable def mask115 := fullMask 1 box742 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box742 ||| a) eq113
private noncomputable def box743 : List (Fin 29) := [3,6,11,13,17,22,27]
private noncomputable def box744 : List (Fin 29) := [1,6,12,13,21,22,28]
private noncomputable def box745 : List (Fin 29) := [1,9,11,16,21,22,26]
private noncomputable def box746 : List (Fin 29) := [1,7,12,13,22,24,26]
private noncomputable def box747 : List (Fin 29) := [3,6,11,13,20,22,26]
private noncomputable def box748 : List (Fin 29) := [2,7,13,17,19,22,24]
private noncomputable def box749 : List (Fin 29) := [4,5,13,16,17,22,26]
private noncomputable def box750 : List (Fin 29) := [5,6,11,13,17,22,26]
private noncomputable def box751 : List (Fin 29) := [3,9,13,16,17,21,24]
private noncomputable def box752 : List (Fin 29) := [3,6,14,16,18,21,25]
private noncomputable def box753 : List (Fin 29) := [3,6,13,17,20,21,24]
private noncomputable def box754 : List (Fin 29) := [3,5,14,17,18,21,26]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(783,box12),(754,box742),(116,box743),(696,box685),(29,box744),(87,box745),(29,box746),(377,box747),(29,box748),(58,box749),(87,box750),(29,box751),(58,box752),(58,box753),(116,box117),(58,box754)] [] 812
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box755 : List (Fin 29) := [1,5,10,12,18,24,26]
private noncomputable def pos117 := box755 :: pos115
private noncomputable def neg117 := box755 :: neg102
private noncomputable def mask117 := fullMask 1 box755 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box755 ||| a) eq115
private noncomputable def box756 : List (Fin 29) := [4,6,8,15,20,22,25]
private noncomputable def box757 : List (Fin 29) := [3,6,7,13,19,21,28]
private noncomputable def box758 : List (Fin 29) := [3,7,9,14,17,21,27]
private noncomputable def box759 : List (Fin 29) := [4,7,10,13,16,21,27]
private noncomputable def box760 : List (Fin 29) := [3,8,11,13,16,20,27]
private noncomputable def box761 : List (Fin 29) := [1,6,13,17,20,22,25]
private noncomputable def box762 : List (Fin 29) := [4,7,11,14,17,22,25]
private noncomputable def box763 : List (Fin 29) := [4,7,13,16,17,20,25]
private noncomputable def box764 : List (Fin 29) := [2,6,8,16,21,22,26]
private noncomputable def box765 : List (Fin 29) := [3,6,10,16,19,21,25]
private noncomputable def box766 : List (Fin 29) := [2,6,11,14,21,22,25]
private noncomputable def box767 : List (Fin 29) := [4,6,9,14,17,21,27]
private noncomputable def box768 : List (Fin 29) := [1,4,8,13,17,26,28]
private noncomputable def box769 : List (Fin 29) := [3,6,12,15,20,21,24]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(319,box12),(58,box756),(58,box757),(319,box755),(58,box758),(58,box759),(174,box760),(87,box685),(58,box761),(203,box762),(29,box763),(58,box764),(29,box765),(29,box766),(29,box767),(29,box768),(87,box769)] [] 406
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box770 : List (Fin 29) := [1,8,11,12,15,22,28]
private noncomputable def box771 : List (Fin 29) := [1,8,10,16,19,21,26]
private noncomputable def box772 : List (Fin 29) := [1,8,10,14,15,21,28]
private noncomputable def box773 : List (Fin 29) := [1,8,12,13,21,22,25]
private noncomputable def box774 : List (Fin 29) := [2,8,11,12,18,22,26]
private noncomputable def box775 : List (Fin 29) := [4,6,7,15,18,22,26]
private noncomputable def box776 : List (Fin 29) := [4,6,7,16,20,22,24]
private noncomputable def box777 : List (Fin 29) := [2,4,7,15,20,24,26]
private noncomputable def box778 : List (Fin 29) := [0,5,13,15,20,22,28]
private noncomputable def box779 : List (Fin 29) := [2,3,6,13,17,26,28]
private noncomputable def box780 : List (Fin 29) := [3,6,13,17,18,21,22]
private noncomputable def box781 : List (Fin 29) := [2,3,6,14,17,25,28]
private noncomputable def box782 : List (Fin 29) := [3,8,10,11,17,20,27]
private noncomputable def box783 : List (Fin 29) := [7,10,11,13,16,17,25]
private noncomputable def box784 : List (Fin 29) := [2,4,7,12,18,23,28]
private noncomputable def box785 : List (Fin 29) := [3,4,6,11,19,23,28]
private noncomputable def box786 : List (Fin 29) := [3,6,12,15,17,21,24]
private noncomputable def box787 : List (Fin 29) := [1,5,12,16,20,22,25]
private noncomputable def box788 : List (Fin 29) := [4,9,12,15,17,19,22]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(3480,box770),(11194,box771),(6177,box772),(10295,box773),(3596,box774),(319,box775),(1856,box776),(19546,box777),(725,box778),(5539,box779),(8033,box780),(348,box781),(6525,box782),(15602,box783),(696,box13),(2871,box784),(15254,box785),(32973,box685),(5800,box12),(3799,box786),(11542,box787),(348,box788)] [] 40194
private theorem checked119 : leaf119.checkCount tally 6 376740 mask117 pos117 neg102 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq117 checked119
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg102 := SignCertificate.splitExcludes box755 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg102 := SignCertificate.splitExcludes box742 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg102 := SignCertificate.splitExcludes box737 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg102 := SignCertificate.splitExcludes box723 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg102 := SignCertificate.splitExcludes box717 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg102 := SignCertificate.splitExcludes box703 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg102 := SignCertificate.splitExcludes box698 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.splitExcludes box686 (by decide) ok105 ok104
private noncomputable def box789 : List (Fin 29) := [4,6,11,12,16,18,22]
private noncomputable def pos120 := box789 :: pos102
private noncomputable def neg120 := box789 :: seedNeg
private noncomputable def mask120 := fullMask 1 box789 ||| mask102
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box789 ||| a) eq102
private noncomputable def box790 : List (Fin 29) := [4,8,10,13,17,22,26]
private noncomputable def box791 : List (Fin 29) := [4,7,8,14,19,24,26]
private noncomputable def box792 : List (Fin 29) := [6,7,8,13,20,23,26]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(203,box12),(29,box790),(261,box789),(116,box791),(29,box792),(203,box13)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask102 pos102 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos102 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq102 checked121
private noncomputable def box793 : List (Fin 29) := [3,5,7,10,13,17,27]
private noncomputable def pos122 := box793 :: pos120
private noncomputable def neg122 := box793 :: seedNeg
private noncomputable def mask122 := fullMask 1 box793 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box793 ||| a) eq120
private noncomputable def box794 : List (Fin 29) := [1,6,12,18,22,24,26]
private noncomputable def box795 : List (Fin 29) := [1,8,14,19,21,22,26]
private noncomputable def box796 : List (Fin 29) := [6,8,10,14,16,21,26]
private noncomputable def box797 : List (Fin 29) := [3,6,11,16,21,22,25]
private noncomputable def box798 : List (Fin 29) := [3,6,12,16,19,22,25]
private noncomputable def box799 : List (Fin 29) := [4,8,11,14,18,21,25]
private noncomputable def box800 : List (Fin 29) := [1,11,14,16,21,24,25]
private noncomputable def box801 : List (Fin 29) := [1,8,14,16,19,24,26]
private noncomputable def box802 : List (Fin 29) := [4,11,12,16,19,20,24]
private noncomputable def box803 : List (Fin 29) := [6,10,11,12,20,21,25]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(406,box12),(406,box793),(203,box794),(58,box795),(29,box796),(29,box797),(116,box798),(203,box799),(29,box800),(116,box801),(58,box802),(29,box803)] [] 406
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box804 : List (Fin 29) := [1,7,10,13,16,20,25]
private noncomputable def pos124 := box804 :: pos122
private noncomputable def neg124 := box804 :: seedNeg
private noncomputable def mask124 := fullMask 1 box804 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box804 ||| a) eq122
private noncomputable def box805 : List (Fin 29) := [4,5,8,12,18,24,28]
private noncomputable def box806 : List (Fin 29) := [4,6,8,12,19,24,27]
private noncomputable def box807 : List (Fin 29) := [4,6,11,15,17,22,26]
private noncomputable def box808 : List (Fin 29) := [3,6,12,14,17,23,26]
private noncomputable def box809 : List (Fin 29) := [3,6,12,16,17,22,26]
private noncomputable def box810 : List (Fin 29) := [5,6,12,17,18,23,24]
private noncomputable def box811 : List (Fin 29) := [3,5,11,16,18,23,26]
private noncomputable def box812 : List (Fin 29) := [5,6,8,14,19,22,27]
private noncomputable def box813 : List (Fin 29) := [5,6,9,14,18,21,27]
private noncomputable def box814 : List (Fin 29) := [4,5,9,18,21,22,26]
private noncomputable def box815 : List (Fin 29) := [4,5,8,17,21,22,27]
private noncomputable def box816 : List (Fin 29) := [5,8,12,15,17,21,24]
private noncomputable def box817 : List (Fin 29) := [4,5,12,15,18,21,27]
private noncomputable def box818 : List (Fin 29) := [4,8,9,12,18,22,27]
private noncomputable def box819 : List (Fin 29) := [4,8,12,16,18,21,24]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(5046,box12),(8352,box804),(1653,box805),(1044,box806),(3045,box13),(928,box807),(638,box808),(2291,box809),(290,box810),(725,box811),(609,box812),(754,box813),(1508,box814),(87,box815),(348,box288),(348,box816),(145,box61),(377,box817),(783,box818),(174,box819)] [(1392,box14)] 6699
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box820 : List (Fin 29) := [1,3,8,14,17,24,25]
private noncomputable def pos126 := box820 :: pos124
private noncomputable def neg126 := box820 :: seedNeg
private noncomputable def mask126 := fullMask 1 box820 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box820 ||| a) eq124
private noncomputable def box821 : List (Fin 29) := [3,6,11,15,18,22,26]
private noncomputable def box822 : List (Fin 29) := [5,7,11,12,16,22,27]
private noncomputable def box823 : List (Fin 29) := [5,6,10,13,18,21,27]
private noncomputable def box824 : List (Fin 29) := [3,5,12,16,18,21,27]
private noncomputable def box825 : List (Fin 29) := [4,6,9,16,20,21,26]
private noncomputable def box826 : List (Fin 29) := [4,7,10,12,19,21,27]
private noncomputable def box827 : List (Fin 29) := [4,9,11,13,16,22,26]
private noncomputable def box828 : List (Fin 29) := [5,6,12,13,19,21,26]
private noncomputable def box829 : List (Fin 29) := [6,11,13,16,19,21,22]
private noncomputable def box830 : List (Fin 29) := [5,7,10,12,18,22,26]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(58,box821),(406,box820),(406,box12),(116,box822),(87,box823),(29,box824),(116,box521),(87,box825),(58,box826),(58,box827),(87,box828),(58,box829),(116,box830)] [] 406
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box831 : List (Fin 29) := [1,3,5,14,20,21,27]
private noncomputable def pos128 := box831 :: pos126
private noncomputable def neg128 := box831 :: seedNeg
private noncomputable def mask128 := fullMask 1 box831 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box831 ||| a) eq126
private noncomputable def box832 : List (Fin 29) := [4,8,11,12,17,22,26]
private noncomputable def box833 : List (Fin 29) := [6,7,10,13,17,24,25]
private noncomputable def box834 : List (Fin 29) := [4,7,11,13,18,23,25]
private noncomputable def box835 : List (Fin 29) := [8,12,14,15,17,18,25]
private noncomputable def box836 : List (Fin 29) := [8,10,13,15,16,18,26]
private noncomputable def box837 : List (Fin 29) := [7,11,13,15,16,18,26]
private noncomputable def box838 : List (Fin 29) := [5,8,10,15,18,22,24]
private noncomputable def box839 : List (Fin 29) := [4,7,12,17,18,20,25]
private noncomputable def box840 : List (Fin 29) := [4,6,11,15,18,22,25]
private noncomputable def box841 : List (Fin 29) := [6,10,12,15,17,18,26]
private noncomputable def box842 : List (Fin 29) := [6,7,10,12,16,24,26]
private noncomputable def box843 : List (Fin 29) := [4,8,11,13,18,22,25]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(609,box12),(609,box831),(261,box832),(232,box833),(87,box834),(29,box835),(29,box836),(58,box837),(87,box838),(29,box839),(29,box840),(58,box841),(203,box842),(203,box843)] [] 609
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box844 : List (Fin 29) := [3,5,7,12,17,21,25]
private noncomputable def pos130 := box844 :: pos128
private noncomputable def neg130 := box844 :: seedNeg
private noncomputable def mask130 := fullMask 1 box844 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box844 ||| a) eq128
private noncomputable def box845 : List (Fin 29) := [4,9,12,15,19,20,24]
private noncomputable def box846 : List (Fin 29) := [1,6,11,14,20,26,27]
private noncomputable def box847 : List (Fin 29) := [1,9,13,14,18,24,27]
private noncomputable def box848 : List (Fin 29) := [1,9,11,16,20,22,27]
private noncomputable def box849 : List (Fin 29) := [7,11,13,14,16,20,24]
private noncomputable def box850 : List (Fin 29) := [6,9,10,14,16,20,26]
private noncomputable def box851 : List (Fin 29) := [1,8,11,16,18,24,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(29,box845),(203,box12),(319,box844),(29,box846),(29,box847),(29,box848),(29,box849),(58,box850),(58,box851),(58,box13)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box852 : List (Fin 29) := [1,5,10,13,14,20,27]
private noncomputable def pos132 := box852 :: pos130
private noncomputable def neg132 := box852 :: seedNeg
private noncomputable def mask132 := fullMask 1 box852 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box852 ||| a) eq130
private noncomputable def box853 : List (Fin 29) := [3,8,11,12,17,24,26]
private noncomputable def box854 : List (Fin 29) := [3,7,8,17,20,22,26]
private noncomputable def box855 : List (Fin 29) := [3,7,12,16,18,21,25]
private noncomputable def box856 : List (Fin 29) := [3,5,8,16,21,24,26]
private noncomputable def box857 : List (Fin 29) := [4,7,8,12,21,24,26]
private noncomputable def box858 : List (Fin 29) := [6,7,10,16,17,23,24]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(203,box12),(203,box852),(58,box853),(58,box854),(58,box855),(29,box856),(145,box840),(58,box857),(29,box858)] [] 203
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box859 : List (Fin 29) := [4,6,8,13,16,20,24]
private noncomputable def pos134 := box859 :: pos132
private noncomputable def neg134 := box859 :: seedNeg
private noncomputable def mask134 : Nat := unionDigits% 29 1 1 mask102 [4,6,11,12,16,18,22] [3,5,7,10,13,17,27] [1,7,10,13,16,20,25] [1,3,8,14,17,24,25] [1,3,5,14,20,21,27] [3,5,7,12,17,21,25] [1,5,10,13,14,20,27] [4,6,8,13,16,20,24]
private theorem cached134 : fullMask 1 box859 ||| mask132 = mask134 := by decide +kernel
private theorem eq134 : fullUnion 1 pos134 = mask134 := (congrArg (fun a => fullMask 1 box859 ||| a) eq132).trans cached134
private noncomputable def box860 : List (Fin 29) := [1,7,11,12,18,25,28]
private noncomputable def box861 : List (Fin 29) := [1,7,12,18,21,22,26]
private noncomputable def box862 : List (Fin 29) := [3,5,11,17,18,22,26]
private noncomputable def box863 : List (Fin 29) := [5,9,11,12,17,22,25]
private noncomputable def box864 : List (Fin 29) := [4,9,10,12,17,22,26]
private noncomputable def box865 : List (Fin 29) := [5,7,12,14,17,19,26]
private noncomputable def box866 : List (Fin 29) := [1,10,12,17,18,23,26]
private noncomputable def box867 : List (Fin 29) := [4,7,10,12,17,23,26]
private noncomputable def box868 : List (Fin 29) := [4,7,11,12,17,21,27]
private noncomputable def box869 : List (Fin 29) := [5,7,11,12,15,22,27]
private noncomputable def box870 : List (Fin 29) := [2,6,11,14,18,22,27]
private noncomputable def box871 : List (Fin 29) := [1,9,11,17,18,25,26]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(348,box12),(435,box859),(261,box13),(58,box860),(87,box861),(145,box862),(29,box863),(29,box864),(58,box865),(29,box866),(29,box867),(29,box868),(58,box869),(58,box870),(29,box871)] [] 406
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box872 : List (Fin 29) := [1,5,12,16,18,20,24]
private noncomputable def pos136 := box872 :: pos134
private noncomputable def neg136 := box872 :: seedNeg
private noncomputable def mask136 := fullMask 1 box872 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box872 ||| a) eq134
private noncomputable def box873 : List (Fin 29) := [4,8,10,13,17,21,26]
private noncomputable def box874 : List (Fin 29) := [6,7,11,13,14,22,27]
private noncomputable def box875 : List (Fin 29) := [3,6,8,14,21,23,26]
private noncomputable def box876 : List (Fin 29) := [3,6,8,11,15,26,28]
private noncomputable def box877 : List (Fin 29) := [6,7,9,11,17,22,27]
private noncomputable def box878 : List (Fin 29) := [4,7,9,12,17,22,27]
private noncomputable def box879 : List (Fin 29) := [4,7,10,13,17,22,26]
private noncomputable def box880 : List (Fin 29) := [6,7,9,13,19,22,25]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(174,box12),(87,box873),(232,box872),(29,box874),(58,box762),(87,box13),(29,box875),(29,box157),(58,box876),(29,box877),(29,box878),(29,box879),(29,box880)] [(29,box14),(29,box422)] 203
private theorem checked137 : leaf137.checkCount tally 6 376740 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box881 : List (Fin 29) := [1,4,7,11,18,25,27]
private noncomputable def pos138 := box881 :: pos136
private noncomputable def neg138 := box881 :: seedNeg
private noncomputable def mask138 := fullMask 1 box881 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box881 ||| a) eq136
private noncomputable def box882 : List (Fin 29) := [5,7,13,16,19,20,23]
private noncomputable def box883 : List (Fin 29) := [5,8,12,14,17,20,24]
private noncomputable def box884 : List (Fin 29) := [3,6,10,15,17,22,26]
private noncomputable def box885 : List (Fin 29) := [3,8,11,13,16,22,26]
private noncomputable def box886 : List (Fin 29) := [4,8,10,14,20,21,24]
private noncomputable def box887 : List (Fin 29) := [3,6,10,13,16,21,28]
private noncomputable def box888 : List (Fin 29) := [2,6,10,14,20,22,26]
private noncomputable def box889 : List (Fin 29) := [6,9,12,13,16,21,24]
private noncomputable def box890 : List (Fin 29) := [3,6,10,16,18,21,26]
private noncomputable def box891 : List (Fin 29) := [1,6,13,17,21,22,26]
private noncomputable def box892 : List (Fin 29) := [3,5,10,17,21,22,25]
private noncomputable def box893 : List (Fin 29) := [5,6,11,13,16,22,26]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(174,box12),(174,box881),(29,box882),(116,box883),(29,box884),(58,box885),(29,box13),(29,box886),(29,box887),(29,box888),(29,box889),(29,box890),(29,box891),(29,box892),(29,box893)] [] 203
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box894 : List (Fin 29) := [1,5,7,9,14,25,28]
private noncomputable def pos140 := box894 :: pos138
private noncomputable def neg140 := box894 :: seedNeg
private noncomputable def mask140 := fullMask 1 box894 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box894 ||| a) eq138
private noncomputable def box895 : List (Fin 29) := [4,6,8,15,18,22,26]
private noncomputable def box896 : List (Fin 29) := [1,6,11,16,20,23,26]
private noncomputable def box897 : List (Fin 29) := [1,6,12,17,20,22,26]
private noncomputable def box898 : List (Fin 29) := [3,6,12,14,17,21,26]
private noncomputable def box899 : List (Fin 29) := [3,8,10,12,18,21,26]
private noncomputable def box900 : List (Fin 29) := [5,8,11,13,17,19,25]
private noncomputable def box901 : List (Fin 29) := [2,7,11,13,18,22,26]
private noncomputable def box902 : List (Fin 29) := [4,7,12,16,18,20,24]
private noncomputable def box903 : List (Fin 29) := [3,6,11,15,19,22,24]
private noncomputable def box904 : List (Fin 29) := [4,8,12,15,17,21,23]
private noncomputable def box905 : List (Fin 29) := [2,4,12,17,19,22,26]
private noncomputable def box906 : List (Fin 29) := [3,6,10,13,17,23,26]
private noncomputable def box907 : List (Fin 29) := [4,8,13,15,18,20,23]
private noncomputable def box908 : List (Fin 29) := [2,6,12,15,18,20,27]
private noncomputable def box909 : List (Fin 29) := [2,6,10,13,18,22,27]
private noncomputable def box910 : List (Fin 29) := [4,8,11,13,16,20,26]
private noncomputable def box911 : List (Fin 29) := [3,7,11,17,18,20,25]
private noncomputable def box912 : List (Fin 29) := [5,8,11,16,17,18,25]
private noncomputable def box913 : List (Fin 29) := [2,6,12,17,18,22,25]
private noncomputable def box914 : List (Fin 29) := [5,7,12,16,18,20,23]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(2001,box894),(1044,box12),(174,box895),(551,box896),(493,box897),(87,box898),(2001,box13),(203,box899),(812,box900),(290,box901),(464,box902),(580,box903),(754,box904),(609,box905),(58,box906),(464,box907),(203,box908),(841,box909),(580,box910),(116,box911),(58,box912),(58,box913),(174,box914)] [] 3045
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box915 : List (Fin 29) := [5,8,11,13,17,20,22]
private noncomputable def pos142 := box915 :: pos140
private noncomputable def neg142 := box915 :: seedNeg
private noncomputable def mask142 := fullMask 1 box915 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box915 ||| a) eq140
private noncomputable def box916 : List (Fin 29) := [4,7,9,12,16,22,26]
private noncomputable def box917 : List (Fin 29) := [1,7,12,14,18,24,26]
private noncomputable def box918 : List (Fin 29) := [1,7,11,14,18,25,26]
private noncomputable def box919 : List (Fin 29) := [4,8,11,13,17,18,26]
private noncomputable def box920 : List (Fin 29) := [1,6,11,16,20,22,26]
private noncomputable def box921 : List (Fin 29) := [5,7,11,14,16,19,25]
private noncomputable def box922 : List (Fin 29) := [3,6,7,12,18,25,27]
private noncomputable def box923 : List (Fin 29) := [2,4,7,13,18,25,28]
private noncomputable def box924 : List (Fin 29) := [2,4,7,16,20,24,27]
private noncomputable def box925 : List (Fin 29) := [2,6,12,15,17,21,26]
private noncomputable def box926 : List (Fin 29) := [3,5,11,16,17,21,26]
private noncomputable def box927 : List (Fin 29) := [4,6,8,12,18,23,26]
private noncomputable def box928 : List (Fin 29) := [5,7,10,12,16,20,26]
private noncomputable def box929 : List (Fin 29) := [4,6,8,12,15,24,27]
private noncomputable def box930 : List (Fin 29) := [1,4,11,16,19,24,27]
private noncomputable def box931 : List (Fin 29) := [4,6,12,14,16,22,25]
private noncomputable def box932 : List (Fin 29) := [1,4,8,14,20,25,28]
private noncomputable def box933 : List (Fin 29) := [3,6,10,16,18,21,25]
private noncomputable def box934 : List (Fin 29) := [4,7,11,12,18,21,25]
private noncomputable def box935 : List (Fin 29) := [4,6,10,14,18,21,25]
private noncomputable def box936 : List (Fin 29) := [1,7,12,16,17,24,26]
private noncomputable def box937 : List (Fin 29) := [5,7,9,14,16,18,27]
private noncomputable def box938 : List (Fin 29) := [4,5,8,13,18,22,27]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(16095,box12),(3161,box916),(11571,box13),(1740,box917),(841,box918),(1740,box919),(1392,box920),(2842,box921),(9135,box915),(2117,box922),(2697,box923),(493,box924),(203,box925),(2320,box926),(3393,box927),(3190,box928),(3190,box929),(4147,box761),(551,box930),(435,box601),(319,box931),(696,box932),(3480,box933),(667,box934),(1247,box935),(1508,box936),(232,box937),(1334,box938)] [] 19488
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box939 : List (Fin 29) := [1,5,9,14,17,21,28]
private noncomputable def box940 : List (Fin 29) := [1,5,9,13,17,24,27]
private noncomputable def box941 : List (Fin 29) := [1,5,9,11,21,24,26]
private noncomputable def box942 : List (Fin 29) := [1,5,9,10,20,25,27]
private noncomputable def box943 : List (Fin 29) := [1,7,8,14,19,22,26]
private noncomputable def box944 : List (Fin 29) := [2,5,7,16,17,22,26]
private noncomputable def box945 : List (Fin 29) := [0,5,12,16,19,22,27]
private noncomputable def box946 : List (Fin 29) := [0,5,12,18,19,24,25]
private noncomputable def box947 : List (Fin 29) := [0,5,13,15,21,23,25]
private noncomputable def box948 : List (Fin 29) := [0,5,13,17,18,23,26]
private noncomputable def box949 : List (Fin 29) := [0,3,14,17,19,21,28]
private noncomputable def box950 : List (Fin 29) := [2,4,10,13,18,23,25]
private noncomputable def box951 : List (Fin 29) := [3,4,10,11,15,24,26]
private noncomputable def box952 : List (Fin 29) := [3,4,9,11,12,24,28]
private noncomputable def box953 : List (Fin 29) := [8,11,13,16,17,18,19]
private noncomputable def box954 : List (Fin 29) := [8,12,13,15,17,18,19]
private noncomputable def box955 : List (Fin 29) := [7,9,11,16,17,19,20]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(725,box939),(87,box940),(87,box941),(435,box942),(1160,box943),(1015,box944),(522,box945),(261,box946),(783,box947),(29,box948),(435,box949),(551,box950),(725,box951),(870,box952),(203,box953),(377,box954),(145,box955)] [] 2030
private theorem checked144 : leaf144.checkCount tally 6 376740 mask142 pos142 seedNeg := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq142 checked144
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 seedNeg := SignCertificate.splitExcludes box915 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.splitExcludes box894 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box881 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos134 seedNeg := SignCertificate.splitExcludes box872 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box859 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box852 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box844 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box831 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box820 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box804 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box793 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box789 (by decide) ok122 ok121
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box685 (by decide) ok120 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box668 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos58 seedNeg := SignCertificate.splitExcludes box659 (by decide) ok100 ok99
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 seedNeg := SignCertificate.splitExcludes box422 (by decide) ok98 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 seedNeg := SignCertificate.splitExcludes box413 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 seedNeg := SignCertificate.splitExcludes box404 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box394 (by decide) ok54 ok53
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box14 (by decide) ok52 ok1

theorem region16 : SignCertificate.Excludes 28 6 [[1,4,8,12,18,22,25],[0,3,6,11,21,26,27],[1,6,10,12,16,18,25],[0,4,10,12,14,22,28],[4,7,8,12,16,17,22],[1,5,7,11,16,21,26],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,2,9,15,19,23,28],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
