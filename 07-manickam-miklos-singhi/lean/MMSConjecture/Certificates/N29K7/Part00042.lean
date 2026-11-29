import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,3,10,14,15,19,25]
private noncomputable def box1 : List (Fin 29) := [0,2,9,18,22,24,28]
private noncomputable def box2 : List (Fin 29) := [0,7,9,11,18,24,28]
private noncomputable def box3 : List (Fin 29) := [0,4,7,16,23,24,27]
private noncomputable def box4 : List (Fin 29) := [2,6,8,10,14,19,24]
private noncomputable def box5 : List (Fin 29) := [1,3,7,11,16,22,25]
private noncomputable def box6 : List (Fin 29) := [2,6,8,11,15,18,20]
private noncomputable def box7 : List (Fin 29) := [3,7,8,10,12,15,19]
private noncomputable def box8 : List (Fin 29) := [3,4,7,10,14,16,22]
private noncomputable def box9 : List (Fin 29) := [0,9,10,14,15,23,27]
private noncomputable def box10 : List (Fin 29) := [1,4,8,11,14,19,27]
private noncomputable def box11 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def box12 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box13 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box14 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box15 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box16 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box17 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box18 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box19 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18,box19]
private noncomputable def box20 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box20]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [0,3,8,11,20,26,28] [1,4,8,11,14,19,27] [0,9,10,14,15,23,27] [3,4,7,10,14,16,22] [3,7,8,10,12,15,19] [2,6,8,11,15,18,20] [1,3,7,11,16,22,25] [2,6,8,10,14,19,24] [0,4,7,16,23,24,27] [0,7,9,11,18,24,28] [0,2,9,18,22,24,28] [1,3,10,14,15,19,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box21 : List (Fin 29) := [0,3,13,14,18,25,28]
private noncomputable def pos0 := box21 :: seedPos
private noncomputable def neg0 := box21 :: seedNeg
private noncomputable def mask0 := fullMask 1 box21 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box21 ||| a) seedEq
private noncomputable def box22 : List (Fin 29) := [2,5,8,11,16,21,23]
private noncomputable def pos1 := box22 :: seedPos
private noncomputable def neg1 := box22 :: neg0
private noncomputable def mask1 := fullMask 1 box22 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box22 ||| a) seedEq
private noncomputable def box23 : List (Fin 29) := [1,7,10,17,20,25,27]
private noncomputable def box24 : List (Fin 29) := [1,10,13,17,20,22,26]
private noncomputable def box25 : List (Fin 29) := [1,7,13,15,19,24,27]
private noncomputable def box26 : List (Fin 29) := [6,8,10,13,15,20,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(145,box23),(232,box21),(406,box22),(29,box24),(29,box25),(29,box26)] [(29,box1)] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box27 : List (Fin 29) := [1,5,9,15,17,20,22]
private noncomputable def pos3 := box27 :: pos1
private noncomputable def neg3 := box27 :: neg0
private noncomputable def mask3 := fullMask 1 box27 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box27 ||| a) eq1
private noncomputable def box28 : List (Fin 29) := [2,7,10,12,19,24,27]
private noncomputable def box29 : List (Fin 29) := [4,6,8,13,19,24,26]
private noncomputable def box30 : List (Fin 29) := [5,6,8,12,20,24,26]
private noncomputable def box31 : List (Fin 29) := [2,8,10,11,23,25,27]
private noncomputable def box32 : List (Fin 29) := [4,7,8,11,19,24,27]
private noncomputable def box33 : List (Fin 29) := [3,6,8,12,19,25,27]
private noncomputable def box34 : List (Fin 29) := [4,7,11,12,16,23,26]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(116,box28),(406,box21),(609,box27),(29,box29),(58,box30),(87,box31),(145,box32),(58,box33),(174,box34)] [] 406
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box35 : List (Fin 29) := [1,5,6,9,15,22,27]
private noncomputable def pos5 := box35 :: pos3
private noncomputable def neg5 := box35 :: neg0
private noncomputable def mask5 := fullMask 1 box35 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box35 ||| a) eq3
private noncomputable def box36 : List (Fin 29) := [4,10,11,12,17,20,26]
private noncomputable def box37 : List (Fin 29) := [4,8,11,12,19,21,25]
private noncomputable def box38 : List (Fin 29) := [3,10,12,16,19,20,24]
private noncomputable def box39 : List (Fin 29) := [2,4,8,19,20,24,28]
private noncomputable def box40 : List (Fin 29) := [2,4,14,17,20,24,26]
private noncomputable def box41 : List (Fin 29) := [2,8,12,15,18,21,26]
private noncomputable def box42 : List (Fin 29) := [4,8,11,14,18,21,24]
private noncomputable def box43 : List (Fin 29) := [2,8,11,15,19,23,25]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(116,box21),(261,box35),(58,box36),(29,box37),(87,box20),(87,box38),(29,box39),(29,box40),(29,box41),(58,box42),(58,box43)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box44 : List (Fin 29) := [1,5,7,9,19,22,26]
private noncomputable def pos7 := box44 :: pos5
private noncomputable def neg7 := box44 :: neg0
private noncomputable def mask7 := fullMask 1 box44 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box44 ||| a) eq5
private noncomputable def box45 : List (Fin 29) := [5,8,11,13,17,21,24]
private noncomputable def box46 : List (Fin 29) := [4,8,11,15,17,21,24]
private noncomputable def box47 : List (Fin 29) := [6,9,10,15,17,20,24]
private noncomputable def box48 : List (Fin 29) := [2,6,12,16,17,22,27]
private noncomputable def box49 : List (Fin 29) := [4,11,14,16,17,20,23]
private noncomputable def box50 : List (Fin 29) := [2,10,12,15,17,20,27]
private noncomputable def box51 : List (Fin 29) := [4,11,12,14,16,21,24]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(406,box21),(696,box44),(29,box45),(87,box46),(29,box47),(58,box48),(58,box49),(58,box50),(261,box51)] [] 406
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box52 : List (Fin 29) := [0,9,14,15,16,20,25]
private noncomputable def pos9 := box52 :: pos7
private noncomputable def neg9 := box52 :: neg0
private noncomputable def mask9 := fullMask 1 box52 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box52 ||| a) eq7
private noncomputable def box53 : List (Fin 29) := [3,4,6,8,12,21,28]
private noncomputable def pos10 := box53 :: pos7
private noncomputable def neg10 := box53 :: neg9
private noncomputable def mask10 := fullMask 1 box53 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box53 ||| a) eq7
private noncomputable def box54 : List (Fin 29) := [7,10,11,15,16,19,24]
private noncomputable def box55 : List (Fin 29) := [1,8,11,17,19,23,27]
private noncomputable def box56 : List (Fin 29) := [1,9,11,16,18,24,27]
private noncomputable def box57 : List (Fin 29) := [2,5,11,16,19,24,26]
private noncomputable def box58 : List (Fin 29) := [1,5,11,20,22,24,27]
private noncomputable def box59 : List (Fin 29) := [1,7,11,18,21,24,26]
private noncomputable def box60 : List (Fin 29) := [1,7,10,19,22,23,27]
private noncomputable def box61 : List (Fin 29) := [2,7,10,16,19,22,26]
private noncomputable def box62 : List (Fin 29) := [2,7,10,13,18,23,27]
private noncomputable def box63 : List (Fin 29) := [2,7,11,13,17,23,27]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(1334,box53),(58,box54),(203,box55),(203,box56),(1218,box52),(464,box57),(116,box58),(522,box20),(174,box59),(116,box60),(174,box61),(261,box62),(116,box63),(203,box28)] [(116,box11)] 1218
private theorem checked11 : leaf11.checkCount tally 6 376740 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box64 : List (Fin 29) := [2,4,7,10,13,23,27]
private noncomputable def pos12 := box64 :: pos10
private noncomputable def neg12 := box64 :: neg9
private noncomputable def mask12 := fullMask 1 box64 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box64 ||| a) eq10
private noncomputable def box65 : List (Fin 29) := [5,7,8,14,19,22,25]
private noncomputable def box66 : List (Fin 29) := [1,5,12,17,19,23,28]
private noncomputable def box67 : List (Fin 29) := [3,5,8,12,18,24,28]
private noncomputable def box68 : List (Fin 29) := [1,6,11,18,22,24,26]
private noncomputable def box69 : List (Fin 29) := [1,7,12,15,19,22,28]
private noncomputable def box70 : List (Fin 29) := [5,6,10,12,18,21,26]
private noncomputable def box71 : List (Fin 29) := [1,6,15,17,18,22,28]
private noncomputable def box72 : List (Fin 29) := [1,6,11,16,21,22,28]
private noncomputable def box73 : List (Fin 29) := [3,8,11,12,18,21,26]
private noncomputable def box74 : List (Fin 29) := [3,6,12,17,18,22,24]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(29,box65),(116,box66),(203,box67),(812,box52),(812,box64),(203,box68),(29,box69),(58,box70),(29,box71),(232,box72),(116,box73),(87,box74)] [(203,box9)] 609
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box75 : List (Fin 29) := [1,4,9,12,17,21,26]
private noncomputable def pos14 := box75 :: pos12
private noncomputable def neg14 := box75 :: neg9
private noncomputable def mask14 := fullMask 1 box75 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box75 ||| a) eq12
private noncomputable def box76 : List (Fin 29) := [5,7,8,10,21,24,27]
private noncomputable def box77 : List (Fin 29) := [4,7,8,11,19,23,27]
private noncomputable def box78 : List (Fin 29) := [5,7,8,11,17,22,28]
private noncomputable def box79 : List (Fin 29) := [5,7,8,10,17,24,28]
private noncomputable def box80 : List (Fin 29) := [2,7,8,14,19,24,27]
private noncomputable def box81 : List (Fin 29) := [2,8,11,16,19,23,24]
private noncomputable def box82 : List (Fin 29) := [6,7,8,15,20,23,24]
private noncomputable def box83 : List (Fin 29) := [6,7,8,16,20,22,24]
private noncomputable def box84 : List (Fin 29) := [3,7,10,11,19,22,27]
private noncomputable def box85 : List (Fin 29) := [3,6,11,15,19,22,24]
private noncomputable def box86 : List (Fin 29) := [2,5,7,16,20,24,28]
private noncomputable def box87 : List (Fin 29) := [2,6,7,16,21,23,28]
private noncomputable def box88 : List (Fin 29) := [3,6,8,13,18,23,27]
private noncomputable def box89 : List (Fin 29) := [5,6,8,11,20,23,27]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(1392,box21),(3654,box75),(29,box76),(609,box77),(87,box78),(174,box79),(145,box80),(1247,box52),(493,box81),(406,box82),(29,box83),(174,box84),(841,box85),(522,box86),(464,box87),(232,box88),(435,box89)] [] 2639
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box90 : List (Fin 29) := [1,4,6,11,18,24,28]
private noncomputable def pos16 := box90 :: pos14
private noncomputable def neg16 := box90 :: neg9
private noncomputable def mask16 : Nat := unionDigits% 29 1 1 seedMask [2,5,8,11,16,21,23] [1,5,9,15,17,20,22] [1,5,6,9,15,22,27] [1,5,7,9,19,22,26] [3,4,6,8,12,21,28] [2,4,7,10,13,23,27] [1,4,9,12,17,21,26] [1,4,6,11,18,24,28]
private theorem cached16 : fullMask 1 box90 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box90 ||| a) eq14).trans cached16
private noncomputable def box91 : List (Fin 29) := [3,8,10,12,17,22,26]
private noncomputable def box92 : List (Fin 29) := [3,7,9,12,18,23,26]
private noncomputable def box93 : List (Fin 29) := [3,8,9,12,18,21,27]
private noncomputable def box94 : List (Fin 29) := [5,7,10,15,18,21,23]
private noncomputable def box95 : List (Fin 29) := [2,7,10,13,19,22,27]
private noncomputable def box96 : List (Fin 29) := [3,7,8,13,19,23,26]
private noncomputable def box97 : List (Fin 29) := [3,7,8,13,17,23,27]
private noncomputable def box98 : List (Fin 29) := [2,8,10,12,20,22,27]
private noncomputable def box99 : List (Fin 29) := [3,6,9,12,19,22,27]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(58,box91),(290,box90),(203,box52),(87,box20),(29,box92),(29,box93),(29,box94),(58,box95),(29,box96),(29,box97),(58,box98),(29,box99)] [(87,box2)] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box100 : List (Fin 29) := [1,4,6,17,21,22,24]
private noncomputable def pos18 := box100 :: pos16
private noncomputable def neg18 := box100 :: neg9
private noncomputable def mask18 := fullMask 1 box100 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box100 ||| a) eq16
private noncomputable def box101 : List (Fin 29) := [3,8,10,13,16,20,26]
private noncomputable def box102 : List (Fin 29) := [2,6,10,12,16,25,28]
private noncomputable def box103 : List (Fin 29) := [2,8,9,11,20,23,28]
private noncomputable def box104 : List (Fin 29) := [4,8,10,12,15,19,27]
private noncomputable def box105 : List (Fin 29) := [6,7,11,12,15,19,26]
private noncomputable def box106 : List (Fin 29) := [3,9,11,12,15,19,28]
private noncomputable def box107 : List (Fin 29) := [2,7,10,12,20,22,27]
private noncomputable def box108 : List (Fin 29) := [2,7,11,12,19,22,27]
private noncomputable def box109 : List (Fin 29) := [3,7,8,11,18,23,28]
private noncomputable def box110 : List (Fin 29) := [2,5,8,15,19,23,28]
private noncomputable def box111 : List (Fin 29) := [3,5,8,12,19,23,28]
private noncomputable def box112 : List (Fin 29) := [3,7,9,11,16,25,27]
private noncomputable def box113 : List (Fin 29) := [5,8,9,11,16,20,27]
private noncomputable def box114 : List (Fin 29) := [2,7,10,13,18,23,26]
private noncomputable def box115 : List (Fin 29) := [5,8,10,11,15,20,27]
private noncomputable def box116 : List (Fin 29) := [2,5,11,12,19,26,27]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(725,box21),(1624,box100),(87,box101),(116,box102),(899,box52),(58,box103),(435,box104),(58,box105),(145,box106),(116,box107),(58,box108),(290,box109),(29,box110),(261,box111),(116,box112),(406,box113),(812,box114),(58,box115),(435,box116)] [] 1624
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box117 : List (Fin 29) := [1,2,5,18,19,24,28]
private noncomputable def pos20 := box117 :: pos18
private noncomputable def neg20 := box117 :: neg9
private noncomputable def mask20 := fullMask 1 box117 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box117 ||| a) eq18
private noncomputable def box118 : List (Fin 29) := [4,8,10,11,15,21,27]
private noncomputable def box119 : List (Fin 29) := [3,8,10,12,16,21,26]
private noncomputable def box120 : List (Fin 29) := [3,6,11,12,16,21,27]
private noncomputable def box121 : List (Fin 29) := [3,7,9,13,16,21,27]
private noncomputable def box122 : List (Fin 29) := [3,6,8,14,21,23,25]
private noncomputable def box123 : List (Fin 29) := [6,8,11,12,13,23,26]
private noncomputable def box124 : List (Fin 29) := [4,7,10,11,17,23,25]
private noncomputable def box125 : List (Fin 29) := [3,7,10,13,14,23,27]
private noncomputable def box126 : List (Fin 29) := [4,8,11,13,16,22,23]
private noncomputable def box127 : List (Fin 29) := [4,7,10,13,18,22,23]
private noncomputable def box128 : List (Fin 29) := [3,7,11,12,15,23,26]
private noncomputable def box129 : List (Fin 29) := [3,6,10,12,21,22,25]
private noncomputable def box130 : List (Fin 29) := [3,6,11,13,17,22,25]
private noncomputable def box131 : List (Fin 29) := [3,7,10,11,17,22,27]
private noncomputable def box132 : List (Fin 29) := [3,7,8,13,19,22,26]
private noncomputable def box133 : List (Fin 29) := [3,7,11,12,17,22,25]
private noncomputable def box134 : List (Fin 29) := [4,6,8,12,17,22,27]
private noncomputable def box135 : List (Fin 29) := [3,6,9,12,17,22,27]
private noncomputable def box136 : List (Fin 29) := [6,7,9,11,14,23,27]
private noncomputable def box137 : List (Fin 29) := [4,7,11,12,14,22,26]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(2262,box118),(1247,box119),(493,box120),(493,box121),(4901,box52),(7308,box117),(87,box122),(812,box123),(2407,box20),(1653,box124),(928,box125),(174,box126),(870,box127),(145,box128),(319,box129),(87,box130),(29,box131),(1537,box132),(261,box133),(1189,box134),(1682,box135),(232,box136),(1160,box137)] [] 7308
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box138 : List (Fin 29) := [4,6,9,10,15,16,22]
private noncomputable def pos22 := box138 :: pos20
private noncomputable def neg22 := box138 :: neg9
private noncomputable def mask22 := fullMask 1 box138 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box138 ||| a) eq20
private noncomputable def box139 : List (Fin 29) := [3,5,8,12,21,23,27]
private noncomputable def box140 : List (Fin 29) := [2,7,11,17,20,21,24]
private noncomputable def box141 : List (Fin 29) := [1,5,8,21,23,26,27]
private noncomputable def box142 : List (Fin 29) := [2,7,8,15,19,24,26]
private noncomputable def box143 : List (Fin 29) := [2,5,8,13,20,24,28]
private noncomputable def box144 : List (Fin 29) := [1,7,11,14,20,23,27]
private noncomputable def box145 : List (Fin 29) := [2,7,11,12,18,24,26]
private noncomputable def box146 : List (Fin 29) := [2,8,11,12,20,23,25]
private noncomputable def box147 : List (Fin 29) := [2,5,8,12,20,25,28]
private noncomputable def box148 : List (Fin 29) := [1,5,12,17,19,24,27]
private noncomputable def box149 : List (Fin 29) := [2,8,10,12,19,21,27]
private noncomputable def box150 : List (Fin 29) := [1,3,12,19,20,26,28]
private noncomputable def box151 : List (Fin 29) := [1,7,11,18,21,24,25]
private noncomputable def box152 : List (Fin 29) := [1,7,11,16,20,23,26]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(116,box139),(609,box21),(812,box138),(203,box140),(116,box141),(232,box142),(29,box143),(174,box144),(29,box145),(87,box146),(87,box147),(261,box148),(145,box149),(203,box20),(87,box150),(29,box151),(145,box152)] [] 812
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box153 : List (Fin 29) := [1,7,11,12,16,21,24]
private noncomputable def pos24 := box153 :: pos22
private noncomputable def neg24 := box153 :: neg9
private noncomputable def mask24 := fullMask 1 box153 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box153 ||| a) eq22
private noncomputable def box154 : List (Fin 29) := [2,5,10,14,19,22,27]
private noncomputable def box155 : List (Fin 29) := [2,5,9,14,19,23,27]
private noncomputable def box156 : List (Fin 29) := [3,6,9,15,17,20,26]
private noncomputable def box157 : List (Fin 29) := [4,6,9,10,21,22,27]
private noncomputable def box158 : List (Fin 29) := [2,4,10,17,20,22,27]
private noncomputable def box159 : List (Fin 29) := [3,5,8,10,19,26,28]
private noncomputable def box160 : List (Fin 29) := [4,6,8,10,18,25,27]
private noncomputable def box161 : List (Fin 29) := [4,6,8,13,17,19,28]
private noncomputable def box162 : List (Fin 29) := [5,6,8,10,18,22,28]
private noncomputable def box163 : List (Fin 29) := [2,6,8,14,18,22,28]
private noncomputable def box164 : List (Fin 29) := [4,6,8,12,19,20,27]
private noncomputable def box165 : List (Fin 29) := [3,5,9,13,19,22,26]
private noncomputable def box166 : List (Fin 29) := [3,5,8,15,18,23,26]
private noncomputable def box167 : List (Fin 29) := [2,6,9,15,18,23,26]
private noncomputable def box168 : List (Fin 29) := [4,5,8,15,19,20,27]
private noncomputable def box169 : List (Fin 29) := [4,5,8,10,21,23,28]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(870,box21),(1624,box153),(58,box154),(290,box20),(261,box155),(174,box156),(464,box52),(29,box157),(638,box158),(232,box159),(290,box160),(58,box161),(116,box162),(87,box163),(290,box164),(116,box165),(232,box166),(580,box167),(58,box168),(261,box169)] [] 1624
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box170 : List (Fin 29) := [1,3,8,15,19,22,28]
private noncomputable def pos26 := box170 :: pos24
private noncomputable def neg26 := box170 :: neg9
private noncomputable def mask26 := fullMask 1 box170 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box170 ||| a) eq24
private noncomputable def box171 : List (Fin 29) := [1,6,12,13,20,24,27]
private noncomputable def box172 : List (Fin 29) := [2,5,10,14,18,23,26]
private noncomputable def box173 : List (Fin 29) := [4,5,7,12,18,24,27]
private noncomputable def box174 : List (Fin 29) := [4,6,10,13,18,20,24]
private noncomputable def box175 : List (Fin 29) := [2,6,9,12,18,24,27]
private noncomputable def box176 : List (Fin 29) := [2,7,9,13,17,22,27]
private noncomputable def box177 : List (Fin 29) := [2,6,11,13,18,24,25]
private noncomputable def box178 : List (Fin 29) := [4,8,11,12,16,20,24]
private noncomputable def box179 : List (Fin 29) := [2,5,9,12,21,23,27]
private noncomputable def box180 : List (Fin 29) := [5,7,11,12,16,20,24]
private noncomputable def box181 : List (Fin 29) := [4,7,10,12,14,20,27]
private noncomputable def box182 : List (Fin 29) := [5,7,9,11,14,21,27]
private noncomputable def box183 : List (Fin 29) := [5,7,8,11,14,24,27]
private noncomputable def box184 : List (Fin 29) := [4,7,10,11,17,21,25]
private noncomputable def box185 : List (Fin 29) := [4,6,7,11,18,24,27]
private noncomputable def box186 : List (Fin 29) := [2,6,9,12,20,24,26]
private noncomputable def box187 : List (Fin 29) := [5,7,11,12,13,23,26]
private noncomputable def box188 : List (Fin 29) := [2,5,11,13,19,23,26]
private noncomputable def box189 : List (Fin 29) := [2,6,10,12,18,23,27]
private noncomputable def box190 : List (Fin 29) := [4,6,11,12,17,23,24]
private noncomputable def box191 : List (Fin 29) := [2,6,11,13,16,22,27]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(87,box21),(1160,box20),(986,box52),(87,box171),(2146,box170),(522,box172),(116,box173),(203,box174),(783,box175),(29,box176),(203,box177),(58,box178),(29,box179),(58,box180),(522,box181),(87,box182),(29,box183),(957,box184),(290,box185),(319,box186),(145,box187),(87,box188),(29,box189),(87,box190),(232,box191)] [] 2233
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box192 : List (Fin 29) := [4,6,8,10,17,22,24]
private noncomputable def pos28 := box192 :: pos26
private noncomputable def neg28 := box192 :: neg9
private noncomputable def mask28 := fullMask 1 box192 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box192 ||| a) eq26
private noncomputable def box193 : List (Fin 29) := [1,5,12,16,20,22,27]
private noncomputable def box194 : List (Fin 29) := [2,4,11,17,20,21,26]
private noncomputable def box195 : List (Fin 29) := [2,6,7,15,20,21,28]
private noncomputable def box196 : List (Fin 29) := [2,7,12,13,16,21,26]
private noncomputable def box197 : List (Fin 29) := [3,5,8,11,19,21,28]
private noncomputable def box198 : List (Fin 29) := [3,5,9,11,17,21,28]
private noncomputable def box199 : List (Fin 29) := [1,7,11,15,19,23,26]
private noncomputable def box200 : List (Fin 29) := [2,5,7,15,19,24,27]
private noncomputable def box201 : List (Fin 29) := [2,6,9,14,19,21,26]
private noncomputable def box202 : List (Fin 29) := [2,6,9,12,19,23,26]
private noncomputable def box203 : List (Fin 29) := [1,6,12,16,19,21,27]
private noncomputable def box204 : List (Fin 29) := [3,5,9,11,20,21,27]
private noncomputable def box205 : List (Fin 29) := [2,4,9,16,21,23,26]
private noncomputable def box206 : List (Fin 29) := [2,5,10,11,20,24,27]
private noncomputable def box207 : List (Fin 29) := [3,5,10,12,15,21,28]
private noncomputable def box208 : List (Fin 29) := [2,4,11,13,19,23,27]
private noncomputable def box209 : List (Fin 29) := [2,4,9,13,20,24,27]
private noncomputable def box210 : List (Fin 29) := [1,7,12,16,18,21,27]
private noncomputable def box211 : List (Fin 29) := [2,7,8,12,21,23,26]
private noncomputable def box212 : List (Fin 29) := [2,5,9,12,17,23,28]
private noncomputable def box213 : List (Fin 29) := [4,5,9,12,18,20,26]
private noncomputable def box214 : List (Fin 29) := [2,5,10,13,18,23,26]
private noncomputable def box215 : List (Fin 29) := [2,7,11,14,19,21,24]
private noncomputable def box216 : List (Fin 29) := [2,5,10,12,20,22,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(841,box193),(1856,box52),(3219,box21),(3915,box192),(261,box194),(58,box195),(551,box196),(870,box197),(29,box198),(2552,box199),(348,box200),(203,box201),(464,box202),(435,box203),(928,box204),(145,box205),(232,box206),(29,box207),(174,box208),(551,box209),(1247,box210),(290,box211),(870,box212),(29,box213),(580,box214),(29,box215),(319,box216)] [] 5075
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box217 : List (Fin 29) := [1,8,10,11,21,22,28]
private noncomputable def box218 : List (Fin 29) := [1,8,9,18,20,22,25]
private noncomputable def box219 : List (Fin 29) := [1,8,10,14,18,22,26]
private noncomputable def box220 : List (Fin 29) := [2,6,11,15,17,20,24]
private noncomputable def box221 : List (Fin 29) := [3,4,5,16,20,24,28]
private noncomputable def box222 : List (Fin 29) := [3,4,5,12,22,25,28]
private noncomputable def box223 : List (Fin 29) := [1,4,5,19,22,27,28]
private noncomputable def box224 : List (Fin 29) := [0,7,10,15,23,24,28]
private noncomputable def box225 : List (Fin 29) := [3,4,11,17,19,21,23]
private noncomputable def box226 : List (Fin 29) := [3,4,10,17,21,22,23]
private noncomputable def box227 : List (Fin 29) := [4,7,10,11,13,19,27]
private noncomputable def box228 : List (Fin 29) := [2,7,8,12,16,24,26]
private noncomputable def box229 : List (Fin 29) := [3,7,8,12,16,20,26]
private noncomputable def box230 : List (Fin 29) := [1,6,8,13,21,24,27]
private noncomputable def box231 : List (Fin 29) := [3,5,10,12,17,19,26]
private noncomputable def box232 : List (Fin 29) := [1,5,10,13,16,25,28]
private noncomputable def box233 : List (Fin 29) := [2,7,9,11,14,22,28]
private noncomputable def box234 : List (Fin 29) := [2,6,7,12,18,23,27]
private noncomputable def box235 : List (Fin 29) := [2,6,9,11,15,22,28]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(203,box217),(1160,box218),(1305,box219),(783,box220),(1073,box221),(232,box222),(754,box223),(551,box224),(2784,box225),(290,box226),(754,box227),(1247,box228),(203,box229),(3190,box230),(3016,box231),(1537,box20),(696,box232),(1131,box21),(4089,box52),(1943,box233),(2610,box234),(725,box235)] [] 7308
private theorem checked30 : leaf30.checkCount tally 6 376740 mask28 pos28 neg9 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq28 checked30
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg9 := SignCertificate.splitExcludes box192 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg9 := SignCertificate.splitExcludes box170 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg9 := SignCertificate.splitExcludes box153 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 neg9 := SignCertificate.splitExcludes box138 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg9 := SignCertificate.splitExcludes box117 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg9 := SignCertificate.splitExcludes box100 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg9 := SignCertificate.splitExcludes box90 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg9 := SignCertificate.splitExcludes box75 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box64 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box53 (by decide) ok12 ok11
private noncomputable def box236 : List (Fin 29) := [4,6,9,10,12,16,23]
private noncomputable def pos31 := box236 :: pos9
private noncomputable def neg31 := box236 :: neg0
private noncomputable def mask31 := fullMask 1 box236 ||| mask9
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box236 ||| a) eq9
private noncomputable def box237 : List (Fin 29) := [2,5,8,17,20,24,27]
private noncomputable def box238 : List (Fin 29) := [2,7,11,15,19,21,26]
private noncomputable def box239 : List (Fin 29) := [1,8,11,18,20,22,27]
private noncomputable def box240 : List (Fin 29) := [1,7,10,15,22,24,27]
private noncomputable def box241 : List (Fin 29) := [1,8,13,15,20,24,26]
private noncomputable def box242 : List (Fin 29) := [2,7,9,14,19,22,27]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(609,box21),(696,box236),(232,box237),(261,box238),(319,box239),(290,box20),(145,box240),(58,box241),(116,box242)] [(203,box9)] 609
private theorem checked32 : leaf32.checkCount tally 6 376740 mask9 pos9 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos9 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq9 checked32
private noncomputable def box243 : List (Fin 29) := [1,4,7,14,19,22,24]
private noncomputable def pos33 := box243 :: pos31
private noncomputable def neg33 := box243 :: neg0
private noncomputable def mask33 := fullMask 1 box243 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box243 ||| a) eq31
private noncomputable def box244 : List (Fin 29) := [5,8,9,12,16,20,27]
private noncomputable def box245 : List (Fin 29) := [5,8,10,11,16,21,27]
private noncomputable def box246 : List (Fin 29) := [6,8,10,11,17,21,26]
private noncomputable def box247 : List (Fin 29) := [2,8,11,16,17,20,27]
private noncomputable def box248 : List (Fin 29) := [3,6,9,12,17,23,27]
private noncomputable def box249 : List (Fin 29) := [2,6,11,12,20,23,27]
private noncomputable def box250 : List (Fin 29) := [2,6,10,12,17,23,28]
private noncomputable def box251 : List (Fin 29) := [5,7,10,12,16,21,26]
private noncomputable def box252 : List (Fin 29) := [2,9,10,16,18,21,26]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(174,box21),(58,box244),(261,box243),(29,box245),(29,box20),(87,box246),(29,box247),(29,box248),(58,box249),(29,box250),(29,box251),(29,box252)] [] 203
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box253 : List (Fin 29) := [2,4,7,10,11,21,27]
private noncomputable def pos35 := box253 :: pos33
private noncomputable def neg35 := box253 :: neg0
private noncomputable def mask35 : Nat := unionDigits% 29 1 1 seedMask [2,5,8,11,16,21,23] [1,5,9,15,17,20,22] [1,5,6,9,15,22,27] [1,5,7,9,19,22,26] [0,9,14,15,16,20,25] [4,6,9,10,12,16,23] [1,4,7,14,19,22,24] [2,4,7,10,11,21,27]
private theorem cached35 : fullMask 1 box253 ||| mask33 = mask35 := by decide +kernel
private theorem eq35 : fullUnion 1 pos35 = mask35 := (congrArg (fun a => fullMask 1 box253 ||| a) eq33).trans cached35
private noncomputable def box254 : List (Fin 29) := [5,7,9,14,19,22,24]
private noncomputable def box255 : List (Fin 29) := [1,9,15,16,19,22,26]
private noncomputable def box256 : List (Fin 29) := [3,6,13,15,18,23,24]
private noncomputable def box257 : List (Fin 29) := [5,6,9,16,20,22,24]
private noncomputable def box258 : List (Fin 29) := [5,6,12,15,19,20,24]
private noncomputable def box259 : List (Fin 29) := [1,6,14,18,20,23,26]
private noncomputable def box260 : List (Fin 29) := [1,9,14,17,19,24,25]
private noncomputable def box261 : List (Fin 29) := [1,8,9,17,19,23,28]
private noncomputable def box262 : List (Fin 29) := [1,8,16,17,20,23,25]
private noncomputable def box263 : List (Fin 29) := [1,8,14,16,18,24,26]
private noncomputable def box264 : List (Fin 29) := [5,8,9,17,19,20,24]
private noncomputable def box265 : List (Fin 29) := [3,8,12,16,18,20,24]
private noncomputable def box266 : List (Fin 29) := [3,6,9,15,16,20,28]
private noncomputable def box267 : List (Fin 29) := [5,9,11,15,17,20,23]
private noncomputable def box268 : List (Fin 29) := [6,8,9,15,16,19,26]
private noncomputable def box269 : List (Fin 29) := [6,9,12,15,16,20,23]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(1798,box21),(3799,box253),(145,box254),(551,box255),(116,box256),(348,box257),(899,box258),(1247,box20),(348,box259),(667,box260),(348,box261),(580,box262),(551,box263),(87,box264),(232,box265),(145,box266),(116,box267),(348,box268),(290,box269)] [] 3045
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box270 : List (Fin 29) := [2,4,7,9,12,18,28]
private noncomputable def pos37 := box270 :: pos35
private noncomputable def neg37 := box270 :: neg0
private noncomputable def mask37 := fullMask 1 box270 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box270 ||| a) eq35
private noncomputable def box271 : List (Fin 29) := [6,7,11,14,16,19,25]
private noncomputable def box272 : List (Fin 29) := [1,11,14,15,20,24,25]
private noncomputable def box273 : List (Fin 29) := [1,10,12,16,20,24,25]
private noncomputable def box274 : List (Fin 29) := [3,7,11,13,16,20,27]
private noncomputable def box275 : List (Fin 29) := [1,6,11,16,21,23,27]
private noncomputable def box276 : List (Fin 29) := [3,6,10,15,18,22,25]
private noncomputable def box277 : List (Fin 29) := [1,8,11,14,20,23,27]
private noncomputable def box278 : List (Fin 29) := [1,8,10,16,19,24,27]
private noncomputable def box279 : List (Fin 29) := [1,7,13,15,20,22,27]
private noncomputable def box280 : List (Fin 29) := [3,6,11,15,20,22,24]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(203,box270),(203,box20),(29,box271),(29,box272),(29,box273),(58,box274),(29,box275),(116,box276),(29,box277),(58,box278),(29,box279),(29,box280)] [] 203
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box281 : List (Fin 29) := [4,5,7,12,15,19,21]
private noncomputable def pos39 := box281 :: pos37
private noncomputable def neg39 := box281 :: neg0
private noncomputable def mask39 := fullMask 1 box281 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box281 ||| a) eq37
private noncomputable def box282 : List (Fin 29) := [1,8,10,17,19,23,27]
private noncomputable def box283 : List (Fin 29) := [1,6,10,17,20,24,27]
private noncomputable def box284 : List (Fin 29) := [2,6,10,16,17,24,26]
private noncomputable def box285 : List (Fin 29) := [2,8,9,15,17,22,27]
private noncomputable def box286 : List (Fin 29) := [2,8,9,11,22,24,27]
private noncomputable def box287 : List (Fin 29) := [1,8,11,16,20,23,26]
private noncomputable def box288 : List (Fin 29) := [2,6,10,11,20,23,28]
private noncomputable def box289 : List (Fin 29) := [1,9,10,18,21,23,26]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(203,box21),(232,box281),(29,box282),(58,box283),(58,box284),(29,box285),(29,box20),(87,box286),(87,box287),(29,box288),(29,box289)] [(29,box12)] 203
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box290 : List (Fin 29) := [1,2,8,15,19,22,27]
private noncomputable def pos41 := box290 :: pos39
private noncomputable def neg41 := box290 :: neg0
private noncomputable def mask41 := fullMask 1 box290 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box290 ||| a) eq39
private noncomputable def box291 : List (Fin 29) := [4,7,10,11,16,24,26]
private noncomputable def box292 : List (Fin 29) := [4,7,10,12,16,21,26]
private noncomputable def box293 : List (Fin 29) := [5,7,10,11,17,21,26]
private noncomputable def box294 : List (Fin 29) := [5,6,10,12,17,23,25]
private noncomputable def box295 : List (Fin 29) := [3,6,9,11,16,23,28]
private noncomputable def box296 : List (Fin 29) := [4,9,10,12,18,20,25]
private noncomputable def box297 : List (Fin 29) := [5,8,10,12,18,21,24]
private noncomputable def box298 : List (Fin 29) := [4,6,10,12,16,20,28]
private noncomputable def box299 : List (Fin 29) := [3,9,11,16,17,20,24]
private noncomputable def box300 : List (Fin 29) := [5,7,9,12,16,21,26]
private noncomputable def box301 : List (Fin 29) := [4,6,9,12,16,24,26]
private noncomputable def box302 : List (Fin 29) := [4,7,11,14,18,20,24]
private noncomputable def box303 : List (Fin 29) := [4,7,10,16,18,20,24]
private noncomputable def box304 : List (Fin 29) := [4,7,10,12,18,21,25]
private noncomputable def box305 : List (Fin 29) := [6,8,10,12,17,21,24]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(493,box21),(812,box290),(29,box291),(29,box292),(145,box293),(203,box294),(290,box295),(58,box296),(29,box297),(29,box298),(29,box299),(319,box20),(116,box300),(174,box301),(319,box302),(116,box303),(58,box304),(116,box305)] [] 812
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box306 : List (Fin 29) := [1,4,7,12,16,20,28]
private noncomputable def pos43 := box306 :: pos41
private noncomputable def neg43 := box306 :: neg0
private noncomputable def mask43 := fullMask 1 box306 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box306 ||| a) eq41
private noncomputable def box307 : List (Fin 29) := [2,8,10,15,18,22,25]
private noncomputable def box308 : List (Fin 29) := [2,8,10,14,19,22,25]
private noncomputable def box309 : List (Fin 29) := [3,6,9,11,18,23,27]
private noncomputable def box310 : List (Fin 29) := [3,9,12,15,18,19,24]
private noncomputable def box311 : List (Fin 29) := [6,8,11,13,15,19,25]
private noncomputable def box312 : List (Fin 29) := [3,6,10,14,15,22,27]
private noncomputable def box313 : List (Fin 29) := [2,7,11,13,15,24,27]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(203,box306),(203,box20),(87,box307),(87,box308),(145,box309),(29,box310),(29,box311),(29,box312),(29,box313)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box314 : List (Fin 29) := [3,5,8,10,16,20,24]
private noncomputable def pos45 := box314 :: pos43
private noncomputable def neg45 := box314 :: neg0
private noncomputable def mask45 := fullMask 1 box314 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box314 ||| a) eq43
private noncomputable def box315 : List (Fin 29) := [1,6,11,17,21,22,27]
private noncomputable def box316 : List (Fin 29) := [1,7,11,17,19,22,27]
private noncomputable def box317 : List (Fin 29) := [2,7,11,12,15,23,28]
private noncomputable def box318 : List (Fin 29) := [2,6,9,15,20,22,26]
private noncomputable def box319 : List (Fin 29) := [1,6,12,19,21,22,26]
private noncomputable def box320 : List (Fin 29) := [1,9,12,14,19,23,26]
private noncomputable def box321 : List (Fin 29) := [2,7,9,12,18,23,27]
private noncomputable def box322 : List (Fin 29) := [1,6,13,15,21,22,27]
private noncomputable def box323 : List (Fin 29) := [2,6,11,15,17,22,26]
private noncomputable def box324 : List (Fin 29) := [2,7,11,14,17,21,26]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(174,box21),(232,box314),(29,box315),(58,box316),(29,box317),(29,box318),(29,box319),(29,box20),(58,box320),(87,box321),(29,box322),(29,box323),(29,box324)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box325 : List (Fin 29) := [2,3,6,8,14,24,28]
private noncomputable def pos47 := box325 :: pos45
private noncomputable def neg47 := box325 :: neg0
private noncomputable def mask47 := fullMask 1 box325 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box325 ||| a) eq45
private noncomputable def box326 : List (Fin 29) := [7,9,12,15,16,19,22]
private noncomputable def box327 : List (Fin 29) := [1,9,13,16,19,20,27]
private noncomputable def box328 : List (Fin 29) := [1,9,11,15,18,22,27]
private noncomputable def box329 : List (Fin 29) := [1,9,11,16,19,22,26]
private noncomputable def box330 : List (Fin 29) := [4,7,10,12,18,20,25]
private noncomputable def box331 : List (Fin 29) := [4,9,11,14,15,19,25]
private noncomputable def box332 : List (Fin 29) := [4,6,11,15,16,20,25]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(29,box326),(203,box325),(203,box20),(29,box327),(58,box328),(116,box329),(145,box330),(29,box331),(29,box332)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box333 : List (Fin 29) := [0,1,7,14,22,27,28]
private noncomputable def pos49 := box333 :: pos47
private noncomputable def neg49 := box333 :: neg0
private noncomputable def mask49 := fullMask 1 box333 ||| mask47
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box333 ||| a) eq47
private noncomputable def box334 : List (Fin 29) := [4,6,9,15,19,21,24]
private noncomputable def box335 : List (Fin 29) := [5,8,10,13,16,21,23]
private noncomputable def box336 : List (Fin 29) := [4,8,10,12,16,20,25]
private noncomputable def box337 : List (Fin 29) := [3,6,11,14,17,19,26]
private noncomputable def box338 : List (Fin 29) := [3,5,11,15,18,20,26]
private noncomputable def box339 : List (Fin 29) := [3,8,12,15,17,20,23]
private noncomputable def box340 : List (Fin 29) := [3,8,11,13,17,21,24]
private noncomputable def box341 : List (Fin 29) := [3,9,11,13,17,20,24]
private noncomputable def box342 : List (Fin 29) := [2,5,11,15,17,23,26]
private noncomputable def box343 : List (Fin 29) := [2,5,12,15,18,23,25]
private noncomputable def box344 : List (Fin 29) := [2,5,12,13,18,23,26]
private noncomputable def box345 : List (Fin 29) := [2,6,11,12,18,23,26]
private noncomputable def box346 : List (Fin 29) := [3,5,10,12,18,23,26]
private noncomputable def box347 : List (Fin 29) := [2,6,9,16,19,23,25]
private noncomputable def box348 : List (Fin 29) := [4,7,9,13,17,19,26]
private noncomputable def box349 : List (Fin 29) := [2,5,10,17,19,23,25]
private noncomputable def box350 : List (Fin 29) := [4,8,10,13,16,19,25]
private noncomputable def box351 : List (Fin 29) := [5,8,11,12,18,19,24]
private noncomputable def box352 : List (Fin 29) := [3,6,10,13,18,21,25]
private noncomputable def box353 : List (Fin 29) := [2,8,10,13,17,21,26]
private noncomputable def box354 : List (Fin 29) := [3,8,10,16,17,20,24]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(1218,box333),(638,box334),(116,box335),(406,box336),(116,box337),(319,box338),(58,box339),(87,box340),(348,box341),(116,box342),(348,box343),(116,box344),(174,box345),(58,box346),(145,box347),(87,box348),(87,box349),(87,box350),(58,box351),(145,box352),(232,box353),(87,box354)] [] 1218
private theorem checked50 : leaf50.checkCount tally 6 376740 mask47 pos47 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos47 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq47 checked50
private noncomputable def box355 : List (Fin 29) := [1,7,11,14,16,20,24]
private noncomputable def pos51 := box355 :: pos49
private noncomputable def neg51 := box355 :: neg0
private noncomputable def mask51 : Nat := unionDigits% 29 1 1 mask35 [2,4,7,9,12,18,28] [4,5,7,12,15,19,21] [1,2,8,15,19,22,27] [1,4,7,12,16,20,28] [3,5,8,10,16,20,24] [2,3,6,8,14,24,28] [0,1,7,14,22,27,28] [1,7,11,14,16,20,24]
private theorem cached51 : fullMask 1 box355 ||| mask49 = mask51 := by decide +kernel
private theorem eq51 : fullUnion 1 pos51 = mask51 := (congrArg (fun a => fullMask 1 box355 ||| a) eq49).trans cached51
private noncomputable def box356 : List (Fin 29) := [4,6,9,10,18,23,27]
private noncomputable def box357 : List (Fin 29) := [4,8,9,10,19,21,27]
private noncomputable def box358 : List (Fin 29) := [3,6,8,12,19,23,26]
private noncomputable def box359 : List (Fin 29) := [3,7,9,12,18,22,25]
private noncomputable def box360 : List (Fin 29) := [2,6,10,12,18,22,27]
private noncomputable def box361 : List (Fin 29) := [4,6,8,12,16,22,27]
private noncomputable def box362 : List (Fin 29) := [4,5,8,12,19,22,27]
private noncomputable def box363 : List (Fin 29) := [3,5,8,16,19,22,26]
private noncomputable def box364 : List (Fin 29) := [2,6,9,18,19,22,25]
private noncomputable def box365 : List (Fin 29) := [2,5,10,15,19,22,26]
private noncomputable def box366 : List (Fin 29) := [2,5,9,17,21,23,25]
private noncomputable def box367 : List (Fin 29) := [4,6,9,12,17,21,26]
private noncomputable def box368 : List (Fin 29) := [3,6,8,10,19,23,28]
private noncomputable def box369 : List (Fin 29) := [4,6,8,10,17,23,28]
private noncomputable def box370 : List (Fin 29) := [2,4,8,16,19,25,27]
private noncomputable def box371 : List (Fin 29) := [2,4,8,17,22,25,26]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(29,box356),(261,box357),(725,box21),(1015,box355),(58,box358),(29,box359),(145,box360),(290,box20),(145,box361),(58,box362),(29,box363),(87,box364),(290,box365),(29,box366),(319,box179),(261,box367),(174,box368),(116,box369),(58,box370),(87,box371)] [] 1015
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box372 : List (Fin 29) := [0,4,12,16,19,22,26]
private noncomputable def pos53 := box372 :: pos51
private noncomputable def neg53 := box372 :: neg0
private noncomputable def mask53 := fullMask 1 box372 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box372 ||| a) eq51
private noncomputable def box373 : List (Fin 29) := [2,5,11,14,18,23,25]
private noncomputable def box374 : List (Fin 29) := [3,8,10,14,18,21,23]
private noncomputable def box375 : List (Fin 29) := [4,8,9,11,14,21,27]
private noncomputable def box376 : List (Fin 29) := [3,7,10,13,18,21,24]
private noncomputable def box377 : List (Fin 29) := [3,7,8,11,15,24,27]
private noncomputable def box378 : List (Fin 29) := [1,5,10,13,19,24,28]
private noncomputable def box379 : List (Fin 29) := [1,6,10,15,17,23,28]
private noncomputable def box380 : List (Fin 29) := [1,5,9,14,19,24,28]
private noncomputable def box381 : List (Fin 29) := [1,5,8,13,20,25,28]
private noncomputable def box382 : List (Fin 29) := [3,7,9,12,17,22,25]
private noncomputable def box383 : List (Fin 29) := [3,5,9,14,17,20,27]
private noncomputable def box384 : List (Fin 29) := [6,7,9,11,17,20,25]
private noncomputable def box385 : List (Fin 29) := [5,7,9,14,17,21,23]
private noncomputable def box386 : List (Fin 29) := [2,8,11,13,16,21,26]
private noncomputable def box387 : List (Fin 29) := [2,7,11,14,17,20,26]
private noncomputable def box388 : List (Fin 29) := [2,8,9,14,20,21,25]
private noncomputable def box389 : List (Fin 29) := [2,8,10,15,17,21,25]
private noncomputable def box390 : List (Fin 29) := [2,6,8,11,19,24,27]
private noncomputable def box391 : List (Fin 29) := [1,6,10,13,20,24,27]
private noncomputable def box392 : List (Fin 29) := [2,6,9,13,18,21,27]
private noncomputable def box393 : List (Fin 29) := [2,6,11,14,19,21,25]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(29,box21),(3828,box372),(1189,box373),(319,box374),(29,box375),(1044,box376),(1595,box377),(203,box378),(1885,box379),(783,box380),(957,box381),(319,box382),(551,box383),(377,box384),(174,box385),(29,box386),(174,box387),(348,box388),(377,box389),(203,box390),(29,box391),(1276,box392),(261,box393)] [] 3857
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box394 : List (Fin 29) := [2,6,9,11,15,21,27]
private noncomputable def pos55 := box394 :: pos53
private noncomputable def neg55 := box394 :: neg0
private noncomputable def mask55 := fullMask 1 box394 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box394 ||| a) eq53
private noncomputable def box395 : List (Fin 29) := [1,5,10,16,20,24,26]
private noncomputable def box396 : List (Fin 29) := [4,7,8,12,15,22,26]
private noncomputable def box397 : List (Fin 29) := [4,7,10,11,17,19,26]
private noncomputable def box398 : List (Fin 29) := [3,7,12,15,18,19,23]
private noncomputable def box399 : List (Fin 29) := [1,4,12,16,19,24,27]
private noncomputable def box400 : List (Fin 29) := [1,4,9,17,19,24,28]
private noncomputable def box401 : List (Fin 29) := [4,8,10,12,18,20,23]
private noncomputable def box402 : List (Fin 29) := [4,7,8,16,19,22,23]
private noncomputable def box403 : List (Fin 29) := [1,7,8,16,20,23,27]
private noncomputable def box404 : List (Fin 29) := [3,6,11,12,19,22,24]
private noncomputable def box405 : List (Fin 29) := [4,7,12,16,17,19,22]
private noncomputable def box406 : List (Fin 29) := [4,8,11,14,17,19,22]
private noncomputable def box407 : List (Fin 29) := [1,6,11,16,20,22,26]
private noncomputable def box408 : List (Fin 29) := [1,7,12,15,19,22,26]
private noncomputable def box409 : List (Fin 29) := [4,7,8,12,17,22,25]
private noncomputable def box410 : List (Fin 29) := [2,5,8,12,19,22,28]
private noncomputable def box411 : List (Fin 29) := [3,7,8,12,16,23,26]
private noncomputable def box412 : List (Fin 29) := [3,6,7,13,19,22,26]
private noncomputable def box413 : List (Fin 29) := [1,7,8,13,19,24,28]
private noncomputable def box414 : List (Fin 29) := [4,7,10,13,17,21,23]
private noncomputable def box415 : List (Fin 29) := [3,6,10,13,17,23,24]
private noncomputable def box416 : List (Fin 29) := [2,7,10,14,19,22,24]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(14906,box395),(17023,box21),(261,box396),(232,box397),(20851,box394),(3944,box398),(348,box399),(3509,box400),(6003,box401),(1914,box402),(7337,box20),(3161,box403),(1305,box404),(2436,box405),(1682,box406),(290,box407),(435,box408),(7337,box409),(2117,box410),(174,box411),(725,box412),(1711,box413),(638,box414),(1189,box415),(1392,box416)] [] 24360
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box417 : List (Fin 29) := [1,8,10,13,19,21,27]
private noncomputable def box418 : List (Fin 29) := [1,8,10,12,17,25,26]
private noncomputable def box419 : List (Fin 29) := [1,8,10,11,19,22,28]
private noncomputable def box420 : List (Fin 29) := [1,8,9,18,19,22,25]
private noncomputable def box421 : List (Fin 29) := [1,5,7,14,17,25,28]
private noncomputable def box422 : List (Fin 29) := [5,6,10,11,17,22,23]
private noncomputable def box423 : List (Fin 29) := [3,4,14,16,17,20,24]
private noncomputable def box424 : List (Fin 29) := [3,4,12,16,18,21,23]
private noncomputable def box425 : List (Fin 29) := [2,6,12,13,17,22,24]
private noncomputable def box426 : List (Fin 29) := [0,6,15,17,21,23,26]
private noncomputable def box427 : List (Fin 29) := [0,6,16,17,19,25,26]
private noncomputable def box428 : List (Fin 29) := [0,7,8,16,23,25,28]
private noncomputable def box429 : List (Fin 29) := [0,7,9,16,22,26,27]
private noncomputable def box430 : List (Fin 29) := [5,6,8,11,15,20,27]
private noncomputable def box431 : List (Fin 29) := [2,6,8,15,18,20,27]
private noncomputable def box432 : List (Fin 29) := [3,6,8,11,17,21,27]
private noncomputable def box433 : List (Fin 29) := [3,6,9,11,19,20,26]
private noncomputable def box434 : List (Fin 29) := [2,4,7,15,18,24,26]
private noncomputable def box435 : List (Fin 29) := [2,4,10,13,17,23,26]
private noncomputable def box436 : List (Fin 29) := [2,4,9,15,18,23,25]
private noncomputable def box437 : List (Fin 29) := [1,9,11,16,20,21,24]
private noncomputable def box438 : List (Fin 29) := [5,8,9,12,16,17,24]
private noncomputable def box439 : List (Fin 29) := [1,5,9,12,20,24,27]
private noncomputable def box440 : List (Fin 29) := [5,7,9,12,16,21,22]
private noncomputable def box441 : List (Fin 29) := [4,7,9,12,16,21,23]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(201086,box417),(202333,box418),(285128,box419),(6670,box420),(86536,box421),(454169,box422),(74559,box423),(282373,box424),(167968,box425),(132211,box426),(14558,box427),(25143,box428),(224895,box429),(299222,box430),(376217,box431),(8120,box432),(31755,box433),(536964,box434),(263465,box435),(1009374,box21),(61567,box436),(327787,box437),(2262,box438),(296641,box439),(267351,box440),(187253,box441)] [] 1406181
private theorem checked57 : leaf57.checkCount tally 6 376740 mask55 pos55 neg0 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq55 checked57
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box394 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box372 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box355 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box333 (by decide) ok51 ok50
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box325 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box314 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg0 := SignCertificate.splitExcludes box306 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg0 := SignCertificate.splitExcludes box290 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg0 := SignCertificate.splitExcludes box281 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg0 := SignCertificate.splitExcludes box270 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg0 := SignCertificate.splitExcludes box253 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg0 := SignCertificate.splitExcludes box243 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box236 (by decide) ok33 ok32
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box52 (by decide) ok31 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box44 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box35 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box27 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box22 (by decide) ok3 ok2
private noncomputable def box442 : List (Fin 29) := [2,3,6,9,14,16,28]
private noncomputable def pos58 := box442 :: pos0
private noncomputable def neg58 := box442 :: seedNeg
private noncomputable def mask58 := fullMask 1 box442 ||| mask0
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box442 ||| a) eq0
private noncomputable def box443 : List (Fin 29) := [1,7,10,16,22,24,27]
private noncomputable def box444 : List (Fin 29) := [4,7,11,12,18,22,25]
private noncomputable def box445 : List (Fin 29) := [6,8,10,12,17,21,25]
private noncomputable def box446 : List (Fin 29) := [1,9,11,17,20,22,27]
private noncomputable def box447 : List (Fin 29) := [1,6,12,17,19,24,27]
private noncomputable def box448 : List (Fin 29) := [1,7,11,15,20,24,27]
private noncomputable def box449 : List (Fin 29) := [4,8,10,14,18,20,25]
private noncomputable def box450 : List (Fin 29) := [4,8,12,15,17,20,24]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(29,box443),(203,box20),(203,box442),(87,box444),(29,box445),(29,box446),(58,box447),(87,box448),(87,box449),(29,box450)] [] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask0 pos0 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos0 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq0 checked59
private noncomputable def box451 : List (Fin 29) := [1,4,9,12,18,19,22]
private noncomputable def pos60 := box451 :: pos58
private noncomputable def neg60 := box451 :: seedNeg
private noncomputable def mask60 := fullMask 1 box451 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box451 ||| a) eq58
private noncomputable def box452 : List (Fin 29) := [2,7,8,16,19,23,27]
private noncomputable def box453 : List (Fin 29) := [3,6,8,14,15,27,28]
private noncomputable def box454 : List (Fin 29) := [5,7,10,14,16,22,25]
private noncomputable def box455 : List (Fin 29) := [3,7,8,11,17,25,28]
private noncomputable def box456 : List (Fin 29) := [2,7,11,13,16,25,27]
private noncomputable def box457 : List (Fin 29) := [3,7,9,11,16,24,28]
private noncomputable def box458 : List (Fin 29) := [3,8,10,11,15,25,28]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(29,box452),(203,box20),(290,box451),(87,box453),(29,box454),(29,box455),(87,box456),(29,box457),(58,box458)] [] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box459 : List (Fin 29) := [2,4,7,11,15,20,25]
private noncomputable def pos62 := box459 :: pos60
private noncomputable def neg62 := box459 :: seedNeg
private noncomputable def mask62 := fullMask 1 box459 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box459 ||| a) eq60
private noncomputable def box460 : List (Fin 29) := [3,9,11,13,16,19,28]
private noncomputable def box461 : List (Fin 29) := [6,9,12,14,17,19,24]
private noncomputable def box462 : List (Fin 29) := [1,6,14,16,19,22,28]
private noncomputable def box463 : List (Fin 29) := [1,8,10,14,19,24,28]
private noncomputable def box464 : List (Fin 29) := [1,7,10,17,18,24,28]
private noncomputable def box465 : List (Fin 29) := [1,9,10,17,19,24,27]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(203,box20),(29,box460),(377,box459),(29,box461),(29,box462),(87,box463),(58,box464),(29,box465)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box466 : List (Fin 29) := [1,4,6,8,11,24,28]
private noncomputable def pos64 := box466 :: pos62
private noncomputable def neg64 := box466 :: seedNeg
private noncomputable def mask64 := fullMask 1 box466 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box466 ||| a) eq62
private noncomputable def box467 : List (Fin 29) := [2,9,14,17,18,19,27]
private noncomputable def box468 : List (Fin 29) := [2,8,12,16,17,20,27]
private noncomputable def box469 : List (Fin 29) := [2,7,13,15,18,20,27]
private noncomputable def box470 : List (Fin 29) := [3,8,10,14,17,22,25]
private noncomputable def box471 : List (Fin 29) := [3,9,13,16,18,19,25]
private noncomputable def box472 : List (Fin 29) := [6,10,12,15,19,20,22]
private noncomputable def box473 : List (Fin 29) := [3,7,12,15,18,20,25]
private noncomputable def box474 : List (Fin 29) := [2,7,12,15,19,22,25]
private noncomputable def box475 : List (Fin 29) := [3,9,10,14,16,20,27]
private noncomputable def box476 : List (Fin 29) := [3,6,11,13,16,22,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(406,box20),(406,box466),(58,box467),(58,box468),(58,box469),(87,box470),(58,box471),(58,box472),(29,box473),(232,box474),(203,box475),(29,box476)] [] 406
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box477 : List (Fin 29) := [0,8,12,16,19,22,24]
private noncomputable def pos66 := box477 :: pos64
private noncomputable def neg66 := box477 :: seedNeg
private noncomputable def mask66 := fullMask 1 box477 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box477 ||| a) eq64
private noncomputable def box478 : List (Fin 29) := [3,5,7,10,15,18,25]
private noncomputable def pos67 := box478 :: pos64
private noncomputable def neg67 := box478 :: neg66
private noncomputable def mask67 := fullMask 1 box478 ||| mask64
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box478 ||| a) eq64
private noncomputable def box479 : List (Fin 29) := [1,4,13,17,21,24,28]
private noncomputable def box480 : List (Fin 29) := [1,6,13,14,20,25,27]
private noncomputable def box481 : List (Fin 29) := [2,9,13,14,17,20,27]
private noncomputable def box482 : List (Fin 29) := [2,6,11,14,17,21,28]
private noncomputable def box483 : List (Fin 29) := [1,9,11,14,20,23,27]
private noncomputable def box484 : List (Fin 29) := [2,4,9,13,21,25,28]
private noncomputable def box485 : List (Fin 29) := [2,4,12,14,19,23,28]
private noncomputable def box486 : List (Fin 29) := [2,4,11,17,20,23,27]
private noncomputable def box487 : List (Fin 29) := [1,4,9,17,23,27,28]
private noncomputable def box488 : List (Fin 29) := [1,4,11,17,20,26,28]
private noncomputable def box489 : List (Fin 29) := [2,6,9,14,21,22,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(145,box20),(696,box478),(58,box479),(551,box477),(58,box249),(116,box480),(29,box481),(145,box482),(203,box483),(203,box484),(58,box485),(58,box486),(87,box487),(58,box488),(58,box489)] [] 609
private theorem checked68 : leaf68.checkCount tally 6 376740 mask64 pos64 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos64 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq64 checked68
private noncomputable def box490 : List (Fin 29) := [3,4,7,10,14,18,28]
private noncomputable def pos69 := box490 :: pos67
private noncomputable def neg69 := box490 :: neg66
private noncomputable def mask69 := fullMask 1 box490 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box490 ||| a) eq67
private noncomputable def box491 : List (Fin 29) := [2,6,11,15,18,22,26]
private noncomputable def box492 : List (Fin 29) := [2,5,9,13,20,25,27]
private noncomputable def box493 : List (Fin 29) := [2,8,11,15,20,21,25]
private noncomputable def box494 : List (Fin 29) := [1,6,11,15,19,25,27]
private noncomputable def box495 : List (Fin 29) := [2,9,11,15,17,23,25]
private noncomputable def box496 : List (Fin 29) := [2,6,9,14,17,25,27]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(29,box491),(145,box20),(232,box490),(203,box477),(87,box492),(29,box493),(87,box494),(29,box495),(29,box496)] [(29,box21)] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box497 : List (Fin 29) := [2,4,7,10,14,23,27]
private noncomputable def pos71 := box497 :: pos69
private noncomputable def neg71 := box497 :: neg66
private noncomputable def mask71 : Nat := unionDigits% 29 1 1 seedMask [0,3,13,14,18,25,28] [2,3,6,9,14,16,28] [1,4,9,12,18,19,22] [2,4,7,11,15,20,25] [1,4,6,8,11,24,28] [3,5,7,10,15,18,25] [3,4,7,10,14,18,28] [2,4,7,10,14,23,27]
private theorem cached71 : fullMask 1 box497 ||| mask69 = mask71 := by decide +kernel
private theorem eq71 : fullUnion 1 pos71 = mask71 := (congrArg (fun a => fullMask 1 box497 ||| a) eq69).trans cached71
private noncomputable def box498 : List (Fin 29) := [1,6,15,17,21,22,26]
private noncomputable def box499 : List (Fin 29) := [1,6,12,16,18,24,27]
private noncomputable def box500 : List (Fin 29) := [3,7,11,15,18,20,25]
private noncomputable def box501 : List (Fin 29) := [3,7,11,13,18,20,26]
private noncomputable def box502 : List (Fin 29) := [1,6,13,17,19,21,28]
private noncomputable def box503 : List (Fin 29) := [1,6,9,15,20,24,28]
private noncomputable def box504 : List (Fin 29) := [1,5,9,18,20,24,28]
private noncomputable def box505 : List (Fin 29) := [3,6,9,16,18,20,27]
private noncomputable def box506 : List (Fin 29) := [5,8,9,14,17,18,28]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(29,box498),(87,box499),(348,box20),(696,box497),(87,box500),(29,box501),(377,box477),(29,box502),(145,box503),(116,box504),(29,box505),(29,box506)] [(319,box3)] 406
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box507 : List (Fin 29) := [3,6,9,10,12,17,25]
private noncomputable def pos73 := box507 :: pos71
private noncomputable def neg73 := box507 :: neg66
private noncomputable def mask73 := fullMask 1 box507 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box507 ||| a) eq71
private noncomputable def box508 : List (Fin 29) := [2,6,8,14,20,23,27]
private noncomputable def box509 : List (Fin 29) := [2,7,12,15,18,20,26]
private noncomputable def box510 : List (Fin 29) := [1,4,13,15,21,24,28]
private noncomputable def box511 : List (Fin 29) := [1,4,15,18,20,24,27]
private noncomputable def box512 : List (Fin 29) := [1,5,8,16,20,26,28]
private noncomputable def box513 : List (Fin 29) := [2,7,8,15,20,22,27]
private noncomputable def box514 : List (Fin 29) := [1,7,11,14,19,22,28]
private noncomputable def box515 : List (Fin 29) := [1,7,11,16,19,21,28]
private noncomputable def box516 : List (Fin 29) := [2,4,11,15,19,22,28]
private noncomputable def box517 : List (Fin 29) := [2,5,8,16,19,24,27]
private noncomputable def box518 : List (Fin 29) := [1,5,11,15,20,23,28]
private noncomputable def box519 : List (Fin 29) := [2,5,7,15,18,27,28]
private noncomputable def box520 : List (Fin 29) := [1,6,11,15,20,23,27]
private noncomputable def box521 : List (Fin 29) := [2,4,7,15,23,25,28]
private noncomputable def box522 : List (Fin 29) := [2,4,14,16,18,23,27]
private noncomputable def box523 : List (Fin 29) := [1,7,13,16,19,21,27]
private noncomputable def box524 : List (Fin 29) := [2,4,11,14,20,24,27]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(174,box508),(29,box509),(1479,box20),(2784,box507),(580,box510),(87,box511),(522,box512),(493,box513),(261,box514),(145,box515),(551,box516),(1131,box477),(116,box517),(116,box518),(203,box519),(493,box520),(58,box521),(290,box522),(232,box523),(522,box524)] [(174,box9)] 2436
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box525 : List (Fin 29) := [1,4,6,10,15,26,28]
private noncomputable def pos75 := box525 :: pos73
private noncomputable def neg75 := box525 :: neg66
private noncomputable def mask75 := fullMask 1 box525 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box525 ||| a) eq73
private noncomputable def box526 : List (Fin 29) := [2,5,13,17,19,20,27]
private noncomputable def box527 : List (Fin 29) := [2,8,9,13,20,21,27]
private noncomputable def box528 : List (Fin 29) := [3,9,11,14,19,21,23]
private noncomputable def box529 : List (Fin 29) := [3,7,11,13,17,20,26]
private noncomputable def box530 : List (Fin 29) := [3,7,12,13,17,21,25]
private noncomputable def box531 : List (Fin 29) := [3,5,13,16,18,21,25]
private noncomputable def box532 : List (Fin 29) := [3,7,11,14,18,21,24]
private noncomputable def box533 : List (Fin 29) := [2,5,11,14,18,22,27]
private noncomputable def box534 : List (Fin 29) := [2,7,9,14,18,22,27]
private noncomputable def box535 : List (Fin 29) := [2,7,9,13,18,23,27]
private noncomputable def box536 : List (Fin 29) := [2,7,15,17,18,20,25]
private noncomputable def box537 : List (Fin 29) := [2,7,11,15,19,21,25]
private noncomputable def box538 : List (Fin 29) := [5,7,9,13,17,21,25]
private noncomputable def box539 : List (Fin 29) := [3,5,9,17,19,23,25]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(87,box526),(609,box525),(609,box477),(87,box527),(87,box528),(58,box529),(116,box530),(29,box531),(174,box532),(261,box533),(87,box534),(29,box535),(29,box536),(29,box537),(87,box538),(145,box539)] [] 609
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box540 : List (Fin 29) := [1,3,6,14,18,23,28]
private noncomputable def pos77 := box540 :: pos75
private noncomputable def neg77 := box540 :: neg66
private noncomputable def mask77 := fullMask 1 box540 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box540 ||| a) eq75
private noncomputable def box541 : List (Fin 29) := [2,5,11,14,19,21,27]
private noncomputable def box542 : List (Fin 29) := [2,5,11,13,18,23,27]
private noncomputable def box543 : List (Fin 29) := [4,8,9,10,17,25,27]
private noncomputable def box544 : List (Fin 29) := [1,6,11,15,17,24,28]
private noncomputable def box545 : List (Fin 29) := [5,7,9,13,16,21,25]
private noncomputable def box546 : List (Fin 29) := [4,8,10,13,15,20,26]
private noncomputable def box547 : List (Fin 29) := [2,9,11,13,17,21,26]
private noncomputable def box548 : List (Fin 29) := [5,7,9,12,17,20,26]
private noncomputable def box549 : List (Fin 29) := [3,5,9,11,20,25,27]
private noncomputable def box550 : List (Fin 29) := [4,5,8,11,20,25,27]
private noncomputable def box551 : List (Fin 29) := [2,7,9,11,20,25,27]
private noncomputable def box552 : List (Fin 29) := [2,5,10,13,20,22,27]
private noncomputable def box553 : List (Fin 29) := [4,7,11,13,16,20,25]
private noncomputable def box554 : List (Fin 29) := [4,7,10,13,15,21,26]
private noncomputable def box555 : List (Fin 29) := [4,7,10,13,16,21,25]
private noncomputable def box556 : List (Fin 29) := [4,9,10,12,17,20,25]
private noncomputable def box557 : List (Fin 29) := [4,5,10,14,17,20,27]
private noncomputable def box558 : List (Fin 29) := [4,7,9,11,16,23,27]
private noncomputable def box559 : List (Fin 29) := [4,5,9,14,17,22,26]
private noncomputable def box560 : List (Fin 29) := [2,5,10,14,17,24,27]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(2523,box541),(58,box542),(87,box543),(58,box544),(2523,box20),(11484,box477),(13949,box540),(783,box545),(1682,box546),(2465,box547),(870,box293),(290,box548),(58,box549),(754,box550),(6003,box551),(667,box552),(986,box553),(4321,box554),(522,box555),(2233,box556),(1334,box557),(232,box558),(1856,box559),(2291,box560)] [] 14007
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box561 : List (Fin 29) := [1,4,8,10,19,24,26]
private noncomputable def pos79 := box561 :: pos77
private noncomputable def neg79 := box561 :: neg66
private noncomputable def mask79 := fullMask 1 box561 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box561 ||| a) eq77
private noncomputable def box562 : List (Fin 29) := [2,7,11,14,18,21,25]
private noncomputable def box563 : List (Fin 29) := [2,7,12,15,18,20,25]
private noncomputable def box564 : List (Fin 29) := [4,6,7,12,18,22,28]
private noncomputable def box565 : List (Fin 29) := [3,7,9,12,15,22,28]
private noncomputable def box566 : List (Fin 29) := [3,6,9,14,17,20,27]
private noncomputable def box567 : List (Fin 29) := [3,6,9,14,15,23,27]
private noncomputable def box568 : List (Fin 29) := [3,6,9,15,17,22,25]
private noncomputable def box569 : List (Fin 29) := [3,7,11,14,16,18,28]
private noncomputable def box570 : List (Fin 29) := [5,7,10,13,15,18,27]
private noncomputable def box571 : List (Fin 29) := [3,6,11,13,15,20,28]
private noncomputable def box572 : List (Fin 29) := [2,6,11,15,16,20,28]
private noncomputable def box573 : List (Fin 29) := [2,6,11,13,16,21,28]
private noncomputable def box574 : List (Fin 29) := [2,6,12,13,16,22,27]
private noncomputable def box575 : List (Fin 29) := [2,5,9,14,18,22,28]
private noncomputable def box576 : List (Fin 29) := [3,6,11,12,15,23,27]
private noncomputable def box577 : List (Fin 29) := [2,6,12,15,17,22,25]
private noncomputable def box578 : List (Fin 29) := [3,5,7,15,18,23,28]
private noncomputable def box579 : List (Fin 29) := [5,7,11,13,17,20,23]
private noncomputable def box580 : List (Fin 29) := [5,6,12,14,16,22,23]
private noncomputable def box581 : List (Fin 29) := [3,7,12,15,18,20,23]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(3045,box561),(1740,box20),(1305,box477),(841,box562),(261,box563),(29,box564),(319,box565),(522,box566),(377,box567),(58,box568),(725,box569),(145,box570),(377,box571),(261,box572),(464,box573),(174,box574),(464,box575),(87,box576),(580,box577),(406,box578),(145,box579),(116,box580),(174,box581)] [] 3045
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box582 : List (Fin 29) := [3,5,7,9,17,20,26]
private noncomputable def pos81 := box582 :: pos79
private noncomputable def neg81 := box582 :: neg66
private noncomputable def mask81 := fullMask 1 box582 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box582 ||| a) eq79
private noncomputable def box583 : List (Fin 29) := [2,4,14,15,18,22,27]
private noncomputable def box584 : List (Fin 29) := [1,6,11,14,18,23,28]
private noncomputable def box585 : List (Fin 29) := [2,6,11,13,15,23,28]
private noncomputable def box586 : List (Fin 29) := [1,4,13,15,19,25,28]
private noncomputable def box587 : List (Fin 29) := [1,10,13,15,19,21,25]
private noncomputable def box588 : List (Fin 29) := [4,7,11,12,15,21,25]
private noncomputable def box589 : List (Fin 29) := [4,8,9,13,15,21,25]
private noncomputable def box590 : List (Fin 29) := [3,6,11,13,15,21,27]
private noncomputable def box591 : List (Fin 29) := [1,4,11,14,23,25,28]
private noncomputable def box592 : List (Fin 29) := [2,6,11,14,15,24,27]
private noncomputable def box593 : List (Fin 29) := [2,4,10,14,18,24,28]
private noncomputable def box594 : List (Fin 29) := [2,6,10,13,16,23,27]
private noncomputable def box595 : List (Fin 29) := [1,4,10,15,21,26,28]
private noncomputable def box596 : List (Fin 29) := [2,6,10,13,18,21,27]
private noncomputable def box597 : List (Fin 29) := [1,8,10,15,18,23,27]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(58,box583),(87,box584),(377,box477),(377,box582),(29,box585),(29,box586),(58,box587),(29,box588),(29,box589),(29,box590),(29,box20),(174,box591),(58,box592),(58,box593),(29,box594),(29,box595),(174,box596),(29,box597)] [] 406
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box598 : List (Fin 29) := [2,6,7,11,15,23,26]
private noncomputable def pos83 := box598 :: pos81
private noncomputable def neg83 := box598 :: neg66
private noncomputable def mask83 := fullMask 1 box598 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box598 ||| a) eq81
private noncomputable def box599 : List (Fin 29) := [4,5,10,14,17,21,25]
private noncomputable def box600 : List (Fin 29) := [4,5,9,14,18,21,25]
private noncomputable def box601 : List (Fin 29) := [1,5,10,14,18,26,28]
private noncomputable def box602 : List (Fin 29) := [3,5,10,13,17,21,27]
private noncomputable def box603 : List (Fin 29) := [3,4,10,14,18,21,28]
private noncomputable def box604 : List (Fin 29) := [1,4,9,18,20,25,28]
private noncomputable def box605 : List (Fin 29) := [1,9,12,14,17,20,28]
private noncomputable def box606 : List (Fin 29) := [1,10,12,14,18,20,27]
private noncomputable def box607 : List (Fin 29) := [1,4,14,17,19,24,27]
private noncomputable def box608 : List (Fin 29) := [3,4,9,14,18,24,27]
private noncomputable def box609 : List (Fin 29) := [1,5,9,14,21,24,28]
private noncomputable def box610 : List (Fin 29) := [3,5,12,14,19,20,25]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(406,box477),(406,box598),(29,box599),(29,box600),(29,box601),(261,box602),(58,box603),(203,box604),(87,box605),(29,box606),(29,box607),(58,box608),(29,box609),(29,box610)] [] 406
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box611 : List (Fin 29) := [1,4,11,15,18,20,25]
private noncomputable def pos85 := box611 :: pos83
private noncomputable def neg85 := box611 :: neg66
private noncomputable def mask85 := fullMask 1 box611 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box611 ||| a) eq83
private noncomputable def box612 : List (Fin 29) := [1,6,7,14,22,26,28]
private noncomputable def box613 : List (Fin 29) := [2,7,10,12,19,20,27]
private noncomputable def box614 : List (Fin 29) := [2,5,9,12,18,23,28]
private noncomputable def box615 : List (Fin 29) := [2,5,9,14,17,24,27]
private noncomputable def box616 : List (Fin 29) := [3,7,9,11,15,23,28]
private noncomputable def box617 : List (Fin 29) := [3,7,8,14,17,21,26]
private noncomputable def box618 : List (Fin 29) := [4,7,9,10,14,25,28]
private noncomputable def box619 : List (Fin 29) := [2,6,9,13,17,23,27]
private noncomputable def box620 : List (Fin 29) := [2,6,10,13,17,23,26]
private noncomputable def box621 : List (Fin 29) := [2,6,10,14,16,21,27]
private noncomputable def box622 : List (Fin 29) := [1,7,10,13,19,24,27]
private noncomputable def box623 : List (Fin 29) := [3,5,7,12,20,23,28]
private noncomputable def box624 : List (Fin 29) := [3,6,7,10,21,26,28]
private noncomputable def box625 : List (Fin 29) := [3,5,10,13,14,24,28]
private noncomputable def box626 : List (Fin 29) := [2,5,7,13,21,26,27]
private noncomputable def box627 : List (Fin 29) := [3,5,8,10,19,27,28]
private noncomputable def box628 : List (Fin 29) := [3,5,8,14,19,22,26]
private noncomputable def box629 : List (Fin 29) := [5,7,9,13,14,20,26]
private noncomputable def box630 : List (Fin 29) := [3,7,9,12,17,20,27]
private noncomputable def box631 : List (Fin 29) := [3,5,9,13,17,21,27]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(232,box612),(58,box613),(1624,box477),(609,box20),(1972,box611),(290,box614),(203,box615),(261,box616),(116,box617),(261,box618),(870,box619),(145,box620),(609,box621),(29,box622),(58,box623),(638,box624),(377,box625),(58,box626),(116,box627),(377,box628),(58,box629),(203,box630),(87,box631)] [] 2233
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box632 : List (Fin 29) := [3,6,10,12,16,18,23]
private noncomputable def pos87 := box632 :: pos85
private noncomputable def neg87 := box632 :: neg66
private noncomputable def mask87 : Nat := unionDigits% 29 1 1 mask71 [3,6,9,10,12,17,25] [1,4,6,10,15,26,28] [1,3,6,14,18,23,28] [1,4,8,10,19,24,26] [3,5,7,9,17,20,26] [2,6,7,11,15,23,26] [1,4,11,15,18,20,25] [3,6,10,12,16,18,23]
private theorem cached87 : fullMask 1 box632 ||| mask85 = mask87 := by decide +kernel
private theorem eq87 : fullUnion 1 pos87 = mask87 := (congrArg (fun a => fullMask 1 box632 ||| a) eq85).trans cached87
private noncomputable def box633 : List (Fin 29) := [1,4,8,15,21,26,28]
private noncomputable def box634 : List (Fin 29) := [2,4,9,15,20,22,27]
private noncomputable def box635 : List (Fin 29) := [1,5,11,14,19,24,27]
private noncomputable def box636 : List (Fin 29) := [1,7,9,11,20,25,28]
private noncomputable def box637 : List (Fin 29) := [1,6,10,14,17,26,27]
private noncomputable def box638 : List (Fin 29) := [2,6,9,14,15,25,27]
private noncomputable def box639 : List (Fin 29) := [2,4,7,14,19,25,28]
private noncomputable def box640 : List (Fin 29) := [4,7,9,11,15,20,27]
private noncomputable def box641 : List (Fin 29) := [2,5,11,14,18,20,27]
private noncomputable def box642 : List (Fin 29) := [2,4,8,13,21,25,27]
private noncomputable def box643 : List (Fin 29) := [2,8,11,14,15,20,26]
private noncomputable def box644 : List (Fin 29) := [2,5,11,14,15,24,27]
private noncomputable def box645 : List (Fin 29) := [2,5,8,11,19,25,28]
private noncomputable def box646 : List (Fin 29) := [2,5,9,14,18,21,27]
private noncomputable def box647 : List (Fin 29) := [2,5,9,15,18,22,26]
private noncomputable def box648 : List (Fin 29) := [3,7,9,11,17,22,26]
private noncomputable def box649 : List (Fin 29) := [3,7,10,13,15,20,25]
private noncomputable def box650 : List (Fin 29) := [3,5,9,11,17,22,28]
private noncomputable def box651 : List (Fin 29) := [1,6,11,14,19,22,27]
private noncomputable def box652 : List (Fin 29) := [1,8,11,13,17,22,27]
private noncomputable def box653 : List (Fin 29) := [2,6,10,14,17,22,25]
private noncomputable def box654 : List (Fin 29) := [2,6,11,14,17,21,25]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(1276,box633),(2929,box632),(696,box634),(2030,box477),(841,box635),(1189,box636),(145,box637),(319,box638),(1827,box20),(1218,box639),(551,box640),(145,box641),(116,box642),(87,box643),(87,box644),(145,box645),(551,box646),(232,box647),(290,box648),(609,box649),(29,box650),(203,box651),(203,box652),(174,box653),(87,box654)] [] 3857
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box655 : List (Fin 29) := [1,8,10,15,17,21,26]
private noncomputable def box656 : List (Fin 29) := [1,8,10,14,18,23,25]
private noncomputable def box657 : List (Fin 29) := [1,8,10,13,18,22,26]
private noncomputable def box658 : List (Fin 29) := [2,7,9,12,19,20,26]
private noncomputable def box659 : List (Fin 29) := [3,4,6,15,18,25,27]
private noncomputable def box660 : List (Fin 29) := [0,7,10,17,20,26,27]
private noncomputable def box661 : List (Fin 29) := [3,5,9,14,17,21,25]
private noncomputable def box662 : List (Fin 29) := [3,5,10,13,17,21,25]
private noncomputable def box663 : List (Fin 29) := [2,3,10,14,20,23,27]
private noncomputable def box664 : List (Fin 29) := [4,6,9,12,15,20,26]
private noncomputable def box665 : List (Fin 29) := [4,6,11,12,16,18,26]
private noncomputable def box666 : List (Fin 29) := [1,6,12,14,17,21,27]
private noncomputable def box667 : List (Fin 29) := [1,6,7,15,20,23,28]
private noncomputable def box668 : List (Fin 29) := [1,7,11,14,15,23,27]
private noncomputable def box669 : List (Fin 29) := [1,7,12,14,16,20,27]
private noncomputable def box670 : List (Fin 29) := [1,6,7,14,21,23,28]
private noncomputable def box671 : List (Fin 29) := [1,7,9,13,17,23,27]
private noncomputable def box672 : List (Fin 29) := [2,5,10,13,17,20,27]
private noncomputable def box673 : List (Fin 29) := [4,5,10,11,18,21,25]
private noncomputable def box674 : List (Fin 29) := [2,5,11,13,18,22,25]
private noncomputable def box675 : List (Fin 29) := [2,4,9,11,17,25,28]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(58,box655),(87,box656),(58,box657),(145,box658),(406,box659),(145,box660),(435,box661),(696,box662),(290,box663),(290,box664),(87,box665),(1682,box477),(87,box666),(580,box667),(493,box668),(58,box669),(377,box670),(29,box671),(319,box672),(174,box673),(203,box674),(870,box675)] [] 1827
private theorem checked89 : leaf89.checkCount tally 6 376740 mask87 pos87 neg66 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq87 checked89
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg66 := SignCertificate.splitExcludes box632 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg66 := SignCertificate.splitExcludes box611 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg66 := SignCertificate.splitExcludes box598 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg66 := SignCertificate.splitExcludes box582 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg66 := SignCertificate.splitExcludes box561 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg66 := SignCertificate.splitExcludes box540 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg66 := SignCertificate.splitExcludes box525 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg66 := SignCertificate.splitExcludes box507 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg66 := SignCertificate.splitExcludes box497 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg66 := SignCertificate.splitExcludes box490 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.splitExcludes box478 (by decide) ok69 ok68
private noncomputable def box676 : List (Fin 29) := [0,4,12,18,22,24,25]
private noncomputable def pos90 := box676 :: pos66
private noncomputable def neg90 := box676 :: seedNeg
private noncomputable def mask90 := fullMask 1 box676 ||| mask66
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box676 ||| a) eq66
private noncomputable def box677 : List (Fin 29) := [1,3,6,11,19,20,28]
private noncomputable def pos91 := box677 :: pos66
private noncomputable def neg91 := box677 :: neg90
private noncomputable def mask91 := fullMask 1 box677 ||| mask66
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box677 ||| a) eq66
private noncomputable def box678 : List (Fin 29) := [2,6,10,14,18,24,26]
private noncomputable def box679 : List (Fin 29) := [5,8,9,12,16,24,25]
private noncomputable def box680 : List (Fin 29) := [4,7,9,14,16,23,25]
private noncomputable def box681 : List (Fin 29) := [2,8,10,13,17,22,27]
private noncomputable def box682 : List (Fin 29) := [2,8,10,15,17,22,26]
private noncomputable def box683 : List (Fin 29) := [2,6,11,15,16,23,27]
private noncomputable def box684 : List (Fin 29) := [2,9,11,13,16,22,27]
private noncomputable def box685 : List (Fin 29) := [2,8,12,14,15,24,27]
private noncomputable def box686 : List (Fin 29) := [4,7,9,12,16,21,27]
private noncomputable def box687 : List (Fin 29) := [2,8,9,15,18,21,27]
private noncomputable def box688 : List (Fin 29) := [2,9,12,14,16,21,27]
private noncomputable def box689 : List (Fin 29) := [4,8,13,15,16,18,26]
private noncomputable def box690 : List (Fin 29) := [5,7,10,14,17,18,27]
private noncomputable def box691 : List (Fin 29) := [5,7,9,13,14,23,27]
private noncomputable def box692 : List (Fin 29) := [6,9,10,14,16,18,26]
private noncomputable def box693 : List (Fin 29) := [5,8,10,14,16,21,24]
private noncomputable def box694 : List (Fin 29) := [5,7,10,13,15,21,26]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(116,box678),(1450,box676),(174,box679),(1015,box680),(2639,box677),(609,box681),(1189,box20),(551,box682),(145,box683),(29,box684),(522,box685),(87,box686),(319,box687),(348,box688),(87,box689),(290,box690),(290,box691),(377,box692),(377,box693),(319,box694)] [] 2639
private theorem checked92 : leaf92.checkCount tally 6 376740 mask66 pos66 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos66 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq66 checked92
private noncomputable def box695 : List (Fin 29) := [3,7,9,11,13,17,21]
private noncomputable def pos93 := box695 :: pos91
private noncomputable def neg93 := box695 :: neg90
private noncomputable def mask93 : Nat := unionDigits% 29 1 1 seedMask [0,3,13,14,18,25,28] [2,3,6,9,14,16,28] [1,4,9,12,18,19,22] [2,4,7,11,15,20,25] [1,4,6,8,11,24,28] [0,8,12,16,19,22,24] [1,3,6,11,19,20,28] [3,7,9,11,13,17,21]
private theorem cached93 : fullMask 1 box695 ||| mask91 = mask93 := by decide +kernel
private theorem eq93 : fullUnion 1 pos93 = mask93 := (congrArg (fun a => fullMask 1 box695 ||| a) eq91).trans cached93
private noncomputable def box696 : List (Fin 29) := [2,6,9,14,20,23,26]
private noncomputable def box697 : List (Fin 29) := [1,5,8,14,23,27,28]
private noncomputable def box698 : List (Fin 29) := [1,5,15,16,20,23,27]
private noncomputable def box699 : List (Fin 29) := [2,6,8,14,16,26,28]
private noncomputable def box700 : List (Fin 29) := [2,5,14,15,19,20,28]
private noncomputable def box701 : List (Fin 29) := [2,6,10,15,19,20,28]
private noncomputable def box702 : List (Fin 29) := [5,6,8,10,18,26,27]
private noncomputable def box703 : List (Fin 29) := [1,6,10,16,20,24,27]
private noncomputable def box704 : List (Fin 29) := [2,5,10,15,19,24,26]
private noncomputable def box705 : List (Fin 29) := [1,6,10,13,19,26,28]
private noncomputable def box706 : List (Fin 29) := [1,8,10,15,19,24,27]
private noncomputable def box707 : List (Fin 29) := [1,6,10,15,20,23,28]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(145,box696),(1073,box676),(1363,box695),(145,box697),(435,box698),(319,box517),(377,box699),(116,box700),(232,box701),(29,box702),(87,box703),(29,box704),(145,box705),(203,box706),(145,box20),(203,box707)] [] 1218
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box708 : List (Fin 29) := [1,3,6,12,14,23,28]
private noncomputable def pos95 := box708 :: pos93
private noncomputable def neg95 := box708 :: neg90
private noncomputable def mask95 := fullMask 1 box708 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box708 ||| a) eq93
private noncomputable def box709 : List (Fin 29) := [2,8,10,17,19,21,25]
private noncomputable def box710 : List (Fin 29) := [2,7,9,15,18,21,27]
private noncomputable def box711 : List (Fin 29) := [2,8,10,15,18,20,27]
private noncomputable def box712 : List (Fin 29) := [4,7,9,16,17,20,25]
private noncomputable def box713 : List (Fin 29) := [4,7,10,11,19,20,27]
private noncomputable def box714 : List (Fin 29) := [5,7,11,14,16,19,25]
private noncomputable def box715 : List (Fin 29) := [8,9,11,15,17,20,22]
private noncomputable def box716 : List (Fin 29) := [2,6,9,16,19,22,26]
private noncomputable def box717 : List (Fin 29) := [4,7,9,11,16,22,27]
private noncomputable def box718 : List (Fin 29) := [4,9,10,11,16,22,26]
private noncomputable def box719 : List (Fin 29) := [5,8,9,11,18,21,26]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(87,box676),(203,box708),(29,box709),(29,box710),(116,box711),(29,box712),(29,box713),(58,box714),(29,box715),(116,box20),(29,box716),(29,box717),(29,box718),(29,box719)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box720 : List (Fin 29) := [1,6,9,11,15,19,28]
private noncomputable def pos97 := box720 :: pos95
private noncomputable def neg97 := box720 :: neg90
private noncomputable def mask97 := fullMask 1 box720 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box720 ||| a) eq95
private noncomputable def box721 : List (Fin 29) := [2,5,13,16,17,23,26]
private noncomputable def box722 : List (Fin 29) := [2,5,12,16,19,23,25]
private noncomputable def box723 : List (Fin 29) := [2,5,12,15,16,24,27]
private noncomputable def box724 : List (Fin 29) := [3,8,9,16,20,21,24]
private noncomputable def box725 : List (Fin 29) := [4,5,8,13,18,22,27]
private noncomputable def box726 : List (Fin 29) := [5,7,10,15,17,21,23]
private noncomputable def box727 : List (Fin 29) := [3,7,10,13,16,20,27]
private noncomputable def box728 : List (Fin 29) := [3,6,10,13,16,21,27]
private noncomputable def box729 : List (Fin 29) := [3,6,10,15,16,21,26]
private noncomputable def box730 : List (Fin 29) := [2,6,10,16,17,21,27]
private noncomputable def box731 : List (Fin 29) := [3,7,8,14,17,21,27]
private noncomputable def box732 : List (Fin 29) := [2,5,10,13,21,24,26]
private noncomputable def box733 : List (Fin 29) := [2,5,10,14,20,23,26]
private noncomputable def box734 : List (Fin 29) := [3,6,8,13,18,23,26]
private noncomputable def box735 : List (Fin 29) := [2,7,8,15,20,23,26]
private noncomputable def box736 : List (Fin 29) := [5,8,11,13,16,20,24]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(174,box721),(29,box722),(29,box723),(1189,box676),(29,box724),(1392,box720),(29,box725),(29,box726),(261,box727),(87,box728),(29,box729),(174,box730),(203,box20),(638,box731),(29,box732),(580,box733),(174,box734),(29,box735),(116,box736)] [(174,box2)] 1218
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box737 : List (Fin 29) := [2,7,10,13,15,17,21]
private noncomputable def pos99 := box737 :: pos97
private noncomputable def neg99 := box737 :: neg90
private noncomputable def mask99 := fullMask 1 box737 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box737 ||| a) eq97
private noncomputable def box738 : List (Fin 29) := [3,5,8,11,19,25,27]
private noncomputable def box739 : List (Fin 29) := [1,6,8,14,20,26,28]
private noncomputable def box740 : List (Fin 29) := [3,5,9,14,16,21,28]
private noncomputable def box741 : List (Fin 29) := [1,6,11,16,19,23,27]
private noncomputable def box742 : List (Fin 29) := [3,8,9,11,20,22,26]
private noncomputable def box743 : List (Fin 29) := [5,7,9,11,17,20,27]
private noncomputable def box744 : List (Fin 29) := [3,5,9,15,19,20,27]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(203,box676),(203,box737),(58,box738),(116,box739),(87,box740),(87,box741),(29,box742),(29,box743),(29,box744)] [] 203
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box745 : List (Fin 29) := [1,7,10,13,15,19,26]
private noncomputable def pos101 := box745 :: pos99
private noncomputable def neg101 := box745 :: neg90
private noncomputable def mask101 := fullMask 1 box745 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box745 ||| a) eq99
private noncomputable def box746 : List (Fin 29) := [2,5,9,17,19,21,27]
private noncomputable def box747 : List (Fin 29) := [2,6,9,14,17,23,27]
private noncomputable def box748 : List (Fin 29) := [3,6,8,11,17,23,28]
private noncomputable def box749 : List (Fin 29) := [3,8,10,11,17,21,27]
private noncomputable def box750 : List (Fin 29) := [2,6,9,15,18,21,27]
private noncomputable def box751 : List (Fin 29) := [3,6,9,14,16,20,28]
private noncomputable def box752 : List (Fin 29) := [2,5,9,15,18,21,28]
private noncomputable def box753 : List (Fin 29) := [5,6,11,15,17,21,23]
private noncomputable def box754 : List (Fin 29) := [2,5,8,14,19,23,27]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(29,box746),(203,box676),(232,box745),(29,box747),(87,box748),(29,box749),(29,box750),(58,box740),(29,box751),(29,box752),(29,box753),(58,box754)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box755 : List (Fin 29) := [3,5,7,9,11,19,28]
private noncomputable def pos103 := box755 :: pos101
private noncomputable def neg103 := box755 :: neg90
private noncomputable def mask103 := fullMask 1 box755 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box755 ||| a) eq101
private noncomputable def box756 : List (Fin 29) := [2,7,10,14,17,22,26]
private noncomputable def box757 : List (Fin 29) := [2,9,14,15,17,20,25]
private noncomputable def box758 : List (Fin 29) := [2,10,13,15,17,20,25]
private noncomputable def box759 : List (Fin 29) := [1,8,13,15,19,21,27]
private noncomputable def box760 : List (Fin 29) := [1,7,13,15,18,22,27]
private noncomputable def box761 : List (Fin 29) := [1,8,14,16,20,21,26]
private noncomputable def box762 : List (Fin 29) := [1,8,12,16,18,23,26]
private noncomputable def box763 : List (Fin 29) := [2,6,13,14,16,23,26]
private noncomputable def box764 : List (Fin 29) := [2,6,13,15,16,21,27]
private noncomputable def box765 : List (Fin 29) := [1,4,12,17,20,24,27]
private noncomputable def box766 : List (Fin 29) := [1,6,10,15,19,24,27]
private noncomputable def box767 : List (Fin 29) := [4,7,10,15,17,21,23]
private noncomputable def box768 : List (Fin 29) := [2,6,10,14,16,23,27]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(145,box676),(29,box756),(29,box757),(29,box758),(58,box20),(203,box755),(29,box759),(29,box760),(58,box761),(29,box762),(29,box763),(29,box764),(29,box765),(29,box766),(29,box767),(58,box768)] [] 203
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box769 : List (Fin 29) := [2,3,9,12,16,22,24]
private noncomputable def pos105 := box769 :: pos103
private noncomputable def neg105 := box769 :: neg90
private noncomputable def mask105 := fullMask 1 box769 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box769 ||| a) eq103
private noncomputable def box770 : List (Fin 29) := [1,6,9,15,19,23,28]
private noncomputable def box771 : List (Fin 29) := [5,6,9,13,17,20,25]
private noncomputable def box772 : List (Fin 29) := [3,7,10,14,17,19,27]
private noncomputable def box773 : List (Fin 29) := [1,5,8,15,19,26,28]
private noncomputable def box774 : List (Fin 29) := [6,7,10,11,15,20,27]
private noncomputable def box775 : List (Fin 29) := [4,7,10,11,16,20,27]
private noncomputable def box776 : List (Fin 29) := [4,8,10,11,18,19,27]
private noncomputable def box777 : List (Fin 29) := [4,7,10,11,18,20,26]
private noncomputable def box778 : List (Fin 29) := [1,7,11,18,19,21,27]
private noncomputable def box779 : List (Fin 29) := [4,7,8,14,18,20,25]
private noncomputable def box780 : List (Fin 29) := [1,8,11,15,18,21,28]
private noncomputable def box781 : List (Fin 29) := [1,8,13,16,18,20,28]
private noncomputable def box782 : List (Fin 29) := [1,4,10,15,18,27,28]
private noncomputable def box783 : List (Fin 29) := [1,4,10,14,19,27,28]
private noncomputable def box784 : List (Fin 29) := [4,6,11,14,15,20,26]
private noncomputable def box785 : List (Fin 29) := [4,6,10,14,15,19,28]
private noncomputable def box786 : List (Fin 29) := [1,5,11,14,18,24,28]
private noncomputable def box787 : List (Fin 29) := [1,6,8,14,19,25,28]
private noncomputable def box788 : List (Fin 29) := [4,7,11,13,15,19,27]
private noncomputable def box789 : List (Fin 29) := [1,7,11,15,18,23,27]
private noncomputable def box790 : List (Fin 29) := [1,5,11,15,20,23,27]
private noncomputable def box791 : List (Fin 29) := [2,8,11,15,19,20,25]
private noncomputable def box792 : List (Fin 29) := [2,7,11,14,17,20,27]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(1189,box770),(1740,box676),(551,box771),(1740,box772),(12673,box769),(87,box773),(12673,box20),(4727,box774),(1421,box775),(1102,box776),(1305,box777),(348,box778),(3509,box779),(1392,box780),(319,box781),(3045,box782),(174,box783),(348,box784),(899,box785),(609,box786),(6699,box787),(870,box788),(58,box789),(493,box790),(1305,box791),(435,box792)] [] 14413
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box793 : List (Fin 29) := [1,6,10,13,14,20,28]
private noncomputable def pos107 := box793 :: pos105
private noncomputable def neg107 := box793 :: neg90
private noncomputable def mask107 := fullMask 1 box793 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box793 ||| a) eq105
private noncomputable def box794 : List (Fin 29) := [3,7,8,11,16,24,27]
private noncomputable def box795 : List (Fin 29) := [2,5,8,15,19,23,26]
private noncomputable def box796 : List (Fin 29) := [3,5,8,15,19,21,26]
private noncomputable def box797 : List (Fin 29) := [3,7,11,15,16,19,26]
private noncomputable def box798 : List (Fin 29) := [3,7,11,16,17,21,23]
private noncomputable def box799 : List (Fin 29) := [2,5,11,15,17,21,27]
private noncomputable def box800 : List (Fin 29) := [2,8,9,16,17,21,26]
private noncomputable def box801 : List (Fin 29) := [2,7,9,11,19,23,27]
private noncomputable def box802 : List (Fin 29) := [4,7,9,15,17,19,25]
private noncomputable def box803 : List (Fin 29) := [2,6,9,15,17,21,27]
private noncomputable def box804 : List (Fin 29) := [3,5,8,12,17,23,27]
private noncomputable def box805 : List (Fin 29) := [3,5,9,14,18,21,26]
private noncomputable def box806 : List (Fin 29) := [3,8,9,11,16,22,27]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(29,box20),(174,box676),(203,box793),(29,box794),(58,box795),(29,box796),(29,box797),(29,box798),(29,box799),(29,box800),(58,box801),(29,box802),(29,box803),(29,box804),(29,box805),(29,box806)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box807 : List (Fin 29) := [2,4,6,14,16,19,27]
private noncomputable def pos109 := box807 :: pos107
private noncomputable def neg109 := box807 :: neg90
private noncomputable def mask109 : Nat := unionDigits% 29 1 1 mask93 [1,3,6,12,14,23,28] [1,6,9,11,15,19,28] [2,7,10,13,15,17,21] [1,7,10,13,15,19,26] [3,5,7,9,11,19,28] [2,3,9,12,16,22,24] [1,6,10,13,14,20,28] [2,4,6,14,16,19,27]
private theorem cached109 : fullMask 1 box807 ||| mask107 = mask109 := by decide +kernel
private theorem eq109 : fullUnion 1 pos109 = mask109 := (congrArg (fun a => fullMask 1 box807 ||| a) eq107).trans cached109
private noncomputable def box808 : List (Fin 29) := [3,7,11,15,18,20,23]
private noncomputable def box809 : List (Fin 29) := [3,6,10,12,16,22,26]
private noncomputable def box810 : List (Fin 29) := [1,7,10,12,21,23,28]
private noncomputable def box811 : List (Fin 29) := [3,8,11,12,15,24,25]
private noncomputable def box812 : List (Fin 29) := [3,8,10,11,17,23,25]
private noncomputable def box813 : List (Fin 29) := [1,7,9,15,20,24,26]
private noncomputable def box814 : List (Fin 29) := [3,8,9,11,17,20,28]
private noncomputable def box815 : List (Fin 29) := [1,9,10,15,20,22,26]
private noncomputable def box816 : List (Fin 29) := [5,7,9,12,15,20,26]
private noncomputable def box817 : List (Fin 29) := [7,8,9,11,15,20,26]
private noncomputable def box818 : List (Fin 29) := [3,6,11,13,18,20,25]
private noncomputable def box819 : List (Fin 29) := [3,7,10,11,19,22,25]
private noncomputable def box820 : List (Fin 29) := [1,7,11,13,17,24,28]
private noncomputable def box821 : List (Fin 29) := [3,7,8,13,17,21,26]
private noncomputable def box822 : List (Fin 29) := [1,9,12,15,18,23,25]
private noncomputable def box823 : List (Fin 29) := [1,9,11,15,21,22,25]
private noncomputable def box824 : List (Fin 29) := [3,8,9,13,15,20,28]
private noncomputable def box825 : List (Fin 29) := [1,8,11,14,18,24,26]
private noncomputable def box826 : List (Fin 29) := [1,7,11,15,18,24,26]
private noncomputable def box827 : List (Fin 29) := [2,7,9,11,18,22,28]
private noncomputable def box828 : List (Fin 29) := [1,8,10,14,18,22,28]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(17748,box676),(12499,box20),(725,box808),(232,box809),(30015,box807),(10382,box810),(1247,box811),(6235,box812),(1450,box813),(6902,box814),(7308,box815),(232,box816),(4089,box817),(2146,box818),(232,box819),(3074,box820),(1537,box821),(3596,box376),(406,box822),(2233,box823),(7395,box824),(580,box825),(2552,box826),(232,box827),(2262,box828)] [] 30247
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box829 : List (Fin 29) := [1,7,8,9,16,24,26]
private noncomputable def pos111 := box829 :: pos109
private noncomputable def neg111 := box829 :: neg90
private noncomputable def mask111 := fullMask 1 box829 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box829 ||| a) eq109
private noncomputable def box830 : List (Fin 29) := [2,6,10,12,18,21,28]
private noncomputable def box831 : List (Fin 29) := [2,4,10,14,19,22,27]
private noncomputable def box832 : List (Fin 29) := [3,6,11,14,15,21,26]
private noncomputable def box833 : List (Fin 29) := [3,6,12,14,15,22,25]
private noncomputable def box834 : List (Fin 29) := [3,6,11,15,17,19,25]
private noncomputable def box835 : List (Fin 29) := [3,7,10,15,19,20,23]
private noncomputable def box836 : List (Fin 29) := [3,6,8,12,18,20,28]
private noncomputable def box837 : List (Fin 29) := [2,5,11,14,18,20,28]
private noncomputable def box838 : List (Fin 29) := [2,6,12,15,16,20,28]
private noncomputable def box839 : List (Fin 29) := [3,9,12,14,16,20,23]
private noncomputable def box840 : List (Fin 29) := [2,3,12,15,18,23,28]
private noncomputable def box841 : List (Fin 29) := [1,5,13,15,19,21,28]
private noncomputable def box842 : List (Fin 29) := [3,7,10,11,15,21,28]
private noncomputable def box843 : List (Fin 29) := [3,6,9,13,15,21,28]
private noncomputable def box844 : List (Fin 29) := [3,8,10,13,15,19,28]
private noncomputable def box845 : List (Fin 29) := [4,6,10,12,15,20,27]
private noncomputable def box846 : List (Fin 29) := [4,6,10,11,15,20,28]
private noncomputable def box847 : List (Fin 29) := [3,6,11,13,17,20,25]
private noncomputable def box848 : List (Fin 29) := [1,4,12,14,20,23,28]
private noncomputable def box849 : List (Fin 29) := [4,8,12,13,16,19,23]
private noncomputable def box850 : List (Fin 29) := [2,4,11,14,18,22,27]
private noncomputable def box851 : List (Fin 29) := [1,6,11,15,19,22,27]
private noncomputable def box852 : List (Fin 29) := [3,8,12,15,17,19,23]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(15776,box20),(9599,box676),(20822,box829),(5307,box830),(9135,box831),(377,box832),(2349,box833),(3973,box834),(3567,box835),(1073,box836),(7453,box837),(667,box838),(3770,box839),(725,box840),(2146,box841),(986,box842),(783,box843),(2146,box844),(348,box845),(3886,box846),(4408,box847),(203,box848),(116,box849),(2088,box850),(2204,box851),(1218,box852)] [] 25375
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box853 : List (Fin 29) := [1,5,8,11,19,23,27]
private noncomputable def pos113 := box853 :: pos111
private noncomputable def neg113 := box853 :: neg90
private noncomputable def mask113 := fullMask 1 box853 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box853 ||| a) eq111
private noncomputable def box854 : List (Fin 29) := [1,5,13,16,17,22,28]
private noncomputable def box855 : List (Fin 29) := [2,6,11,14,17,21,26]
private noncomputable def box856 : List (Fin 29) := [3,7,13,14,16,21,23]
private noncomputable def box857 : List (Fin 29) := [2,7,9,15,17,21,26]
private noncomputable def box858 : List (Fin 29) := [2,6,10,14,16,21,28]
private noncomputable def box859 : List (Fin 29) := [2,7,10,14,17,21,26]
private noncomputable def box860 : List (Fin 29) := [3,6,10,12,17,20,26]
private noncomputable def box861 : List (Fin 29) := [3,7,9,12,16,20,27]
private noncomputable def box862 : List (Fin 29) := [3,7,10,13,16,18,28]
private noncomputable def box863 : List (Fin 29) := [3,6,10,13,15,20,28]
private noncomputable def box864 : List (Fin 29) := [3,7,9,13,15,20,28]
private noncomputable def box865 : List (Fin 29) := [6,9,10,13,15,17,25]
private noncomputable def box866 : List (Fin 29) := [4,7,11,14,16,17,26]
private noncomputable def box867 : List (Fin 29) := [4,7,9,14,16,17,28]
private noncomputable def box868 : List (Fin 29) := [2,6,13,15,16,20,27]
private noncomputable def box869 : List (Fin 29) := [3,6,9,14,16,19,28]
private noncomputable def box870 : List (Fin 29) := [2,9,12,15,16,20,25]
private noncomputable def box871 : List (Fin 29) := [1,9,13,16,18,20,26]
private noncomputable def box872 : List (Fin 29) := [3,6,10,14,15,21,26]
private noncomputable def box873 : List (Fin 29) := [3,8,10,14,16,20,24]
private noncomputable def box874 : List (Fin 29) := [2,8,10,14,16,22,26]
private noncomputable def box875 : List (Fin 29) := [1,7,9,15,18,22,28]
private noncomputable def box876 : List (Fin 29) := [1,9,12,14,16,22,28]
private noncomputable def box877 : List (Fin 29) := [6,9,12,14,15,18,22]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(174,box854),(5278,box676),(319,box855),(174,box856),(1740,box857),(1856,box858),(986,box859),(609,box20),(5104,box853),(1276,box860),(116,box861),(58,box862),(551,box863),(1972,box864),(174,box865),(464,box866),(145,box867),(667,box868),(783,box869),(290,box870),(261,box871),(203,box872),(754,box873),(29,box874),(232,box875),(116,box876),(58,box877)] [] 5887
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box878 : List (Fin 29) := [1,9,11,15,17,20,27]
private noncomputable def box879 : List (Fin 29) := [1,9,11,14,18,22,25]
private noncomputable def box880 : List (Fin 29) := [4,8,10,13,15,19,23]
private noncomputable def box881 : List (Fin 29) := [1,5,11,16,19,22,26]
private noncomputable def box882 : List (Fin 29) := [2,5,11,13,18,21,26]
private noncomputable def box883 : List (Fin 29) := [3,6,7,12,16,21,28]
private noncomputable def box884 : List (Fin 29) := [3,7,10,12,17,19,25]
private noncomputable def box885 : List (Fin 29) := [3,6,9,12,18,20,25]
private noncomputable def box886 : List (Fin 29) := [2,5,9,12,16,23,28]
private noncomputable def box887 : List (Fin 29) := [1,6,10,14,20,21,28]
private noncomputable def box888 : List (Fin 29) := [4,6,8,11,14,21,27]
private noncomputable def box889 : List (Fin 29) := [4,7,8,11,14,21,26]
private noncomputable def box890 : List (Fin 29) := [4,7,9,11,14,19,27]
private noncomputable def box891 : List (Fin 29) := [1,6,8,16,18,23,28]
private noncomputable def box892 : List (Fin 29) := [1,7,10,14,18,23,27]
private noncomputable def box893 : List (Fin 29) := [1,6,9,15,19,23,27]
private noncomputable def box894 : List (Fin 29) := [3,7,10,14,16,19,24]
private noncomputable def box895 : List (Fin 29) := [3,7,9,13,16,20,25]
private noncomputable def box896 : List (Fin 29) := [1,3,8,15,20,26,28]
private noncomputable def box897 : List (Fin 29) := [2,7,9,11,16,22,28]
private noncomputable def box898 : List (Fin 29) := [2,6,8,11,17,23,28]
private noncomputable def box899 : List (Fin 29) := [2,6,8,13,17,22,27]
private noncomputable def box900 : List (Fin 29) := [5,8,10,11,14,18,25]
private noncomputable def box901 : List (Fin 29) := [4,7,10,11,15,19,25]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(1624,box878),(261,box879),(319,box880),(377,box881),(1479,box882),(4872,box676),(3857,box20),(29,box883),(754,box884),(377,box885),(2697,box886),(1885,box887),(1392,box888),(87,box889),(696,box890),(58,box891),(1131,box431),(232,box892),(1363,box893),(3857,box894),(783,box895),(2929,box896),(928,box897),(203,box898),(2291,box899),(319,box900),(1363,box901)] [] 8729
private theorem checked115 : leaf115.checkCount tally 6 376740 mask113 pos113 neg90 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq113 checked115
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg90 := SignCertificate.splitExcludes box853 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg90 := SignCertificate.splitExcludes box829 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg90 := SignCertificate.splitExcludes box807 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg90 := SignCertificate.splitExcludes box793 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg90 := SignCertificate.splitExcludes box769 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg90 := SignCertificate.splitExcludes box755 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg90 := SignCertificate.splitExcludes box745 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg90 := SignCertificate.splitExcludes box737 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg90 := SignCertificate.splitExcludes box720 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg90 := SignCertificate.splitExcludes box708 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg90 := SignCertificate.splitExcludes box695 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos66 neg90 := SignCertificate.splitExcludes box677 (by decide) ok93 ok92
private noncomputable def box902 : List (Fin 29) := [2,6,8,11,14,18,25]
private noncomputable def pos116 := box902 :: pos90
private noncomputable def neg116 := box902 :: seedNeg
private noncomputable def mask116 : Nat := unionDigits% 29 1 1 seedMask [0,3,13,14,18,25,28] [2,3,6,9,14,16,28] [1,4,9,12,18,19,22] [2,4,7,11,15,20,25] [1,4,6,8,11,24,28] [0,8,12,16,19,22,24] [0,4,12,18,22,24,25] [2,6,8,11,14,18,25]
private theorem cached116 : fullMask 1 box902 ||| mask90 = mask116 := by decide +kernel
private theorem eq116 : fullUnion 1 pos116 = mask116 := (congrArg (fun a => fullMask 1 box902 ||| a) eq90).trans cached116
private noncomputable def box903 : List (Fin 29) := [1,4,12,16,21,24,28]
private noncomputable def box904 : List (Fin 29) := [3,7,10,15,19,21,24]
private noncomputable def box905 : List (Fin 29) := [3,4,9,15,18,22,28]
private noncomputable def box906 : List (Fin 29) := [1,4,14,18,20,23,28]
private noncomputable def box907 : List (Fin 29) := [4,9,10,16,19,20,23]
private noncomputable def box908 : List (Fin 29) := [1,8,10,17,20,22,27]
private noncomputable def box909 : List (Fin 29) := [1,9,10,16,18,22,28]
private noncomputable def box910 : List (Fin 29) := [1,7,10,15,19,24,27]
private noncomputable def box911 : List (Fin 29) := [1,4,10,18,23,24,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(406,box20),(145,box903),(667,box902),(29,box904),(145,box905),(29,box906),(29,box907),(29,box908),(58,box909),(116,box910),(29,box911)] [] 406
private theorem checked117 : leaf117.checkCount tally 6 376740 mask90 pos90 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos90 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq90 checked117
private noncomputable def box912 : List (Fin 29) := [1,3,6,7,18,24,28]
private noncomputable def pos118 := box912 :: pos116
private noncomputable def neg118 := box912 :: seedNeg
private noncomputable def mask118 := fullMask 1 box912 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box912 ||| a) eq116
private noncomputable def box913 : List (Fin 29) := [4,9,11,14,16,19,25]
private noncomputable def box914 : List (Fin 29) := [4,10,11,14,15,20,25]
private noncomputable def box915 : List (Fin 29) := [2,7,10,12,19,22,27]
private noncomputable def box916 : List (Fin 29) := [2,6,12,15,16,22,27]
private noncomputable def box917 : List (Fin 29) := [2,8,10,14,16,22,27]
private noncomputable def box918 : List (Fin 29) := [8,10,12,15,16,20,22]
private noncomputable def box919 : List (Fin 29) := [2,9,13,15,19,20,25]
private noncomputable def box920 : List (Fin 29) := [2,8,11,15,19,21,25]
private noncomputable def box921 : List (Fin 29) := [4,8,10,12,15,20,27]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(203,box20),(116,box913),(29,box914),(203,box912),(87,box915),(29,box916),(29,box917),(29,box918),(29,box919),(29,box920),(58,box921)] [] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box922 : List (Fin 29) := [2,7,9,11,15,18,22]
private noncomputable def pos120 := box922 :: pos118
private noncomputable def neg120 := box922 :: seedNeg
private noncomputable def mask120 := fullMask 1 box922 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box922 ||| a) eq118
private noncomputable def box923 : List (Fin 29) := [3,4,8,14,20,24,27]
private noncomputable def box924 : List (Fin 29) := [1,4,8,15,25,27,28]
private noncomputable def box925 : List (Fin 29) := [3,4,8,12,19,25,28]
private noncomputable def box926 : List (Fin 29) := [3,6,10,13,16,20,28]
private noncomputable def box927 : List (Fin 29) := [1,4,9,16,24,25,28]
private noncomputable def box928 : List (Fin 29) := [1,6,10,17,19,24,27]
private noncomputable def box929 : List (Fin 29) := [4,6,10,14,18,20,25]
private noncomputable def box930 : List (Fin 29) := [1,6,12,14,20,24,27]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(203,box20),(261,box922),(29,box923),(58,box924),(58,box925),(58,box926),(29,box927),(29,box928),(29,box929),(87,box930)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box931 : List (Fin 29) := [1,3,9,10,18,22,27]
private noncomputable def pos122 := box931 :: pos120
private noncomputable def neg122 := box931 :: seedNeg
private noncomputable def mask122 := fullMask 1 box931 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box931 ||| a) eq120
private noncomputable def box932 : List (Fin 29) := [4,7,12,15,16,20,24]
private noncomputable def box933 : List (Fin 29) := [5,8,12,14,15,19,25]
private noncomputable def box934 : List (Fin 29) := [2,7,11,15,16,20,28]
private noncomputable def box935 : List (Fin 29) := [4,6,11,14,15,24,25]
private noncomputable def box936 : List (Fin 29) := [2,6,8,12,19,23,28]
private noncomputable def box937 : List (Fin 29) := [2,4,8,15,19,24,28]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(203,box20),(203,box931),(29,box932),(58,box933),(116,box553),(58,box934),(29,box935),(116,box936),(29,box937)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box938 : List (Fin 29) := [2,4,8,9,14,24,25]
private noncomputable def pos124 := box938 :: pos122
private noncomputable def neg124 := box938 :: seedNeg
private noncomputable def mask124 := fullMask 1 box938 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box938 ||| a) eq122
private noncomputable def box939 : List (Fin 29) := [1,7,10,15,19,22,28]
private noncomputable def box940 : List (Fin 29) := [1,6,12,16,18,22,28]
private noncomputable def box941 : List (Fin 29) := [3,6,11,12,18,20,27]
private noncomputable def box942 : List (Fin 29) := [1,9,14,15,18,20,28]
private noncomputable def box943 : List (Fin 29) := [6,10,11,15,16,20,22]
private noncomputable def box944 : List (Fin 29) := [3,7,11,13,16,19,27]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(203,box20),(203,box938),(145,box939),(29,box940),(145,box941),(29,box942),(29,box943),(58,box944)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box945 : List (Fin 29) := [1,4,10,14,16,20,25]
private noncomputable def pos126 := box945 :: pos124
private noncomputable def neg126 := box945 :: seedNeg
private noncomputable def mask126 := fullMask 1 box945 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box945 ||| a) eq124
private noncomputable def box946 : List (Fin 29) := [2,5,11,13,19,22,27]
private noncomputable def box947 : List (Fin 29) := [3,6,8,11,18,24,27]
private noncomputable def box948 : List (Fin 29) := [3,7,9,12,15,21,28]
private noncomputable def box949 : List (Fin 29) := [3,8,9,12,17,19,28]
private noncomputable def box950 : List (Fin 29) := [2,6,9,13,18,21,28]
private noncomputable def box951 : List (Fin 29) := [2,7,9,12,19,21,28]
private noncomputable def box952 : List (Fin 29) := [2,7,11,14,15,24,27]
private noncomputable def box953 : List (Fin 29) := [7,8,11,14,15,19,24]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(29,box946),(203,box20),(203,box945),(145,box947),(29,box948),(29,box949),(29,box950),(116,box951),(29,box952),(29,box953)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box954 : List (Fin 29) := [1,4,8,14,19,22,24]
private noncomputable def pos128 := box954 :: pos126
private noncomputable def neg128 := box954 :: seedNeg
private noncomputable def mask128 := fullMask 1 box954 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box954 ||| a) eq126
private noncomputable def box955 : List (Fin 29) := [2,6,9,11,17,25,28]
private noncomputable def box956 : List (Fin 29) := [2,6,11,15,18,20,27]
private noncomputable def box957 : List (Fin 29) := [3,7,10,12,16,20,27]
private noncomputable def box958 : List (Fin 29) := [2,9,11,12,15,25,27]
private noncomputable def box959 : List (Fin 29) := [6,9,11,12,15,19,25]
private noncomputable def box960 : List (Fin 29) := [2,6,9,13,15,25,28]
private noncomputable def box961 : List (Fin 29) := [3,7,10,14,16,18,28]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(203,box954),(203,box20),(116,box955),(29,box956),(145,box957),(29,box958),(29,box959),(29,box960),(58,box961)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box962 : List (Fin 29) := [2,4,7,12,16,22,25]
private noncomputable def pos130 := box962 :: pos128
private noncomputable def neg130 := box962 :: seedNeg
private noncomputable def mask130 := fullMask 1 box962 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box962 ||| a) eq128
private noncomputable def box963 : List (Fin 29) := [5,8,11,14,15,20,23]
private noncomputable def box964 : List (Fin 29) := [1,6,10,14,18,24,28]
private noncomputable def box965 : List (Fin 29) := [6,8,10,11,19,20,24]
private noncomputable def box966 : List (Fin 29) := [1,9,11,16,19,20,28]
private noncomputable def box967 : List (Fin 29) := [3,6,9,11,18,20,28]
private noncomputable def box968 : List (Fin 29) := [3,8,10,13,15,19,27]
private noncomputable def box969 : List (Fin 29) := [1,7,9,15,20,24,27]
private noncomputable def box970 : List (Fin 29) := [1,9,11,13,18,24,27]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(609,box962),(29,box963),(609,box20),(232,box964),(58,box965),(87,box966),(290,box967),(319,box968),(145,box969),(29,box970),(116,box789)] [] 609
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box971 : List (Fin 29) := [3,7,9,12,14,18,20]
private noncomputable def pos132 := box971 :: pos130
private noncomputable def neg132 := box971 :: seedNeg
private noncomputable def mask132 : Nat := unionDigits% 29 1 1 mask116 [1,3,6,7,18,24,28] [2,7,9,11,15,18,22] [1,3,9,10,18,22,27] [2,4,8,9,14,24,25] [1,4,10,14,16,20,25] [1,4,8,14,19,22,24] [2,4,7,12,16,22,25] [3,7,9,12,14,18,20]
private theorem cached132 : fullMask 1 box971 ||| mask130 = mask132 := by decide +kernel
private theorem eq132 : fullUnion 1 pos132 = mask132 := (congrArg (fun a => fullMask 1 box971 ||| a) eq130).trans cached132
private noncomputable def box972 : List (Fin 29) := [1,6,8,15,22,25,27]
private noncomputable def box973 : List (Fin 29) := [1,4,11,16,19,25,28]
private noncomputable def box974 : List (Fin 29) := [1,4,10,15,21,25,28]
private noncomputable def box975 : List (Fin 29) := [1,8,10,15,16,24,28]
private noncomputable def box976 : List (Fin 29) := [2,6,10,11,19,24,27]
private noncomputable def box977 : List (Fin 29) := [4,6,8,11,15,24,27]
private noncomputable def box978 : List (Fin 29) := [2,4,8,14,19,24,28]
private noncomputable def box979 : List (Fin 29) := [2,8,9,15,16,22,27]
private noncomputable def box980 : List (Fin 29) := [2,6,11,14,20,22,25]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(203,box971),(58,box972),(203,box20),(58,box973),(58,box974),(29,box975),(87,box976),(29,box977),(58,box978),(29,box979),(29,box980)] [] 203
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box981 : List (Fin 29) := [2,4,7,12,14,20,28]
private noncomputable def pos134 := box981 :: pos132
private noncomputable def neg134 := box981 :: seedNeg
private noncomputable def mask134 := fullMask 1 box981 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box981 ||| a) eq132
private noncomputable def box982 : List (Fin 29) := [1,8,10,15,19,22,27]
private noncomputable def box983 : List (Fin 29) := [3,8,10,14,17,19,25]
private noncomputable def box984 : List (Fin 29) := [3,6,9,15,16,24,25]
private noncomputable def box985 : List (Fin 29) := [1,9,11,16,19,24,25]
private noncomputable def box986 : List (Fin 29) := [3,6,9,16,18,22,24]
private noncomputable def box987 : List (Fin 29) := [3,6,8,11,18,22,27]
private noncomputable def box988 : List (Fin 29) := [1,8,9,15,18,24,27]
private noncomputable def box989 : List (Fin 29) := [3,6,10,11,16,22,27]
private noncomputable def box990 : List (Fin 29) := [5,6,10,11,17,22,25]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(203,box20),(203,box981),(58,box982),(58,box983),(29,box984),(87,box985),(29,box986),(29,box987),(58,box988),(58,box989),(29,box990)] [] 203
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private noncomputable def box991 : List (Fin 29) := [1,2,7,15,19,25,28]
private noncomputable def pos136 := box991 :: pos134
private noncomputable def neg136 := box991 :: seedNeg
private noncomputable def mask136 := fullMask 1 box991 ||| mask134
private theorem eq136 : fullUnion 1 pos136 = mask136 := congrArg (fun a => fullMask 1 box991 ||| a) eq134
private noncomputable def box992 : List (Fin 29) := [4,8,10,11,16,22,24]
private noncomputable def box993 : List (Fin 29) := [7,9,10,11,15,20,24]
private noncomputable def box994 : List (Fin 29) := [3,6,10,11,18,20,27]
private noncomputable def box995 : List (Fin 29) := [3,10,11,14,18,20,22]
private noncomputable def box996 : List (Fin 29) := [4,6,9,11,17,20,26]
private noncomputable def box997 : List (Fin 29) := [4,6,9,12,15,21,26]
private noncomputable def box998 : List (Fin 29) := [4,7,8,14,18,20,24]
private noncomputable def box999 : List (Fin 29) := [1,9,11,12,18,22,28]
private noncomputable def box1000 : List (Fin 29) := [4,9,10,12,14,18,27]
private noncomputable def box1001 : List (Fin 29) := [5,7,9,14,16,18,25]
private noncomputable def box1002 : List (Fin 29) := [5,7,11,12,16,18,25]
private noncomputable def box1003 : List (Fin 29) := [5,9,10,12,15,18,25]
private noncomputable def box1004 : List (Fin 29) := [3,6,9,12,18,22,25]
private noncomputable def box1005 : List (Fin 29) := [2,6,9,12,19,22,27]
private noncomputable def box1006 : List (Fin 29) := [4,6,9,12,18,21,24]
private noncomputable def box1007 : List (Fin 29) := [3,6,11,12,14,22,27]
private noncomputable def box1008 : List (Fin 29) := [3,6,8,12,16,22,27]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(1073,box992),(116,box993),(232,box994),(290,box995),(4466,box991),(1363,box996),(261,box997),(4872,box20),(2726,box873),(145,box998),(406,box999),(1218,box1000),(29,box1001),(116,box1002),(29,box1003),(232,box1004),(406,box1005),(812,box1006),(464,box1007),(928,box1008)] [] 4872
private theorem checked137 : leaf137.checkCount tally 6 376740 mask134 pos134 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos134 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq134 checked137
private noncomputable def box1009 : List (Fin 29) := [2,4,9,12,16,24,27]
private noncomputable def pos138 := box1009 :: pos136
private noncomputable def neg138 := box1009 :: seedNeg
private noncomputable def mask138 := fullMask 1 box1009 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box1009 ||| a) eq136
private noncomputable def box1010 : List (Fin 29) := [3,6,8,11,15,21,28]
private noncomputable def box1011 : List (Fin 29) := [3,7,9,15,16,19,25]
private noncomputable def box1012 : List (Fin 29) := [3,6,8,14,18,20,25]
private noncomputable def box1013 : List (Fin 29) := [3,7,10,11,18,20,25]
private noncomputable def box1014 : List (Fin 29) := [1,7,10,14,19,20,28]
private noncomputable def box1015 : List (Fin 29) := [1,8,11,14,18,20,27]
private noncomputable def box1016 : List (Fin 29) := [3,8,10,11,15,19,27]
private noncomputable def box1017 : List (Fin 29) := [1,7,8,15,19,22,28]
private noncomputable def box1018 : List (Fin 29) := [2,8,11,15,18,19,24]
private noncomputable def box1019 : List (Fin 29) := [4,6,10,11,18,19,25]
private noncomputable def box1020 : List (Fin 29) := [3,6,10,14,16,20,24]
private noncomputable def box1021 : List (Fin 29) := [3,6,11,13,15,22,24]
private noncomputable def box1022 : List (Fin 29) := [1,6,11,12,19,22,28]
private noncomputable def box1023 : List (Fin 29) := [2,5,10,15,18,22,25]
private noncomputable def box1024 : List (Fin 29) := [1,6,10,13,18,22,28]
private noncomputable def box1025 : List (Fin 29) := [1,8,11,14,15,22,28]
private noncomputable def box1026 : List (Fin 29) := [3,6,9,11,15,21,27]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(812,box20),(29,box1010),(696,box1009),(58,box1011),(261,box1012),(232,box1013),(174,box1014),(29,box1015),(29,box1016),(290,box1017),(29,box1018),(116,box1019),(58,box1020),(29,box1021),(116,box1022),(87,box1023),(58,box649),(58,box1024),(145,box1025),(58,box1026)] [] 812
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box1027 : List (Fin 29) := [1,7,10,13,16,22,27]
private noncomputable def box1028 : List (Fin 29) := [1,7,10,12,16,24,27]
private noncomputable def box1029 : List (Fin 29) := [1,7,10,11,16,23,28]
private noncomputable def box1030 : List (Fin 29) := [1,7,9,16,19,20,26]
private noncomputable def box1031 : List (Fin 29) := [2,6,8,9,22,23,27]
private noncomputable def box1032 : List (Fin 29) := [2,3,5,13,24,26,28]
private noncomputable def box1033 : List (Fin 29) := [2,3,4,18,23,27,28]
private noncomputable def box1034 : List (Fin 29) := [4,5,8,11,15,21,25]
private noncomputable def box1035 : List (Fin 29) := [4,5,8,12,15,20,25]
private noncomputable def box1036 : List (Fin 29) := [2,7,11,15,18,19,22]
private noncomputable def box1037 : List (Fin 29) := [0,7,10,19,20,23,28]
private noncomputable def box1038 : List (Fin 29) := [0,7,11,14,20,25,28]
private noncomputable def box1039 : List (Fin 29) := [3,6,9,12,16,18,26]
private noncomputable def box1040 : List (Fin 29) := [1,6,10,14,17,22,26]
private noncomputable def box1041 : List (Fin 29) := [2,6,10,14,17,21,23]
private noncomputable def box1042 : List (Fin 29) := [3,4,8,13,19,23,25]
private noncomputable def box1043 : List (Fin 29) := [3,8,9,13,15,20,23]
private noncomputable def box1044 : List (Fin 29) := [3,4,8,14,20,23,24]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(377,box1027),(58,box1028),(319,box1029),(203,box1030),(87,box1031),(29,box1032),(406,box1033),(261,box1034),(377,box1035),(493,box1036),(232,box1037),(435,box1038),(464,box1039),(464,box1040),(406,box1041),(754,box20),(348,box1042),(145,box1043),(29,box1044)] [] 1421
private theorem checked140 : leaf140.checkCount tally 6 376740 mask138 pos138 seedNeg := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq138 checked140
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 seedNeg := SignCertificate.splitExcludes box1009 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos134 seedNeg := SignCertificate.splitExcludes box991 (by decide) ok138 ok137
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 seedNeg := SignCertificate.splitExcludes box981 (by decide) ok136 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box971 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box962 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box954 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box945 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box938 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box931 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box922 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box912 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos90 seedNeg := SignCertificate.splitExcludes box902 (by decide) ok118 ok117
private theorem ok90 : SignCertificate.Excludes 28 6 pos66 seedNeg := SignCertificate.splitExcludes box676 (by decide) ok116 ok91
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 seedNeg := SignCertificate.splitExcludes box477 (by decide) ok90 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 seedNeg := SignCertificate.splitExcludes box466 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 seedNeg := SignCertificate.splitExcludes box459 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 seedNeg := SignCertificate.splitExcludes box451 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box442 (by decide) ok60 ok59
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box21 (by decide) ok58 ok1

theorem region42 : SignCertificate.Excludes 28 6 [[1,3,10,14,15,19,25],[0,2,9,18,22,24,28],[0,7,9,11,18,24,28],[0,4,7,16,23,24,27],[2,6,8,10,14,19,24],[1,3,7,11,16,22,25],[2,6,8,11,15,18,20],[3,7,8,10,12,15,19],[3,4,7,10,14,16,22],[0,9,10,14,15,23,27],[1,4,8,11,14,19,27],[0,3,8,11,20,26,28],[0,4,12,14,18,20,28],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
