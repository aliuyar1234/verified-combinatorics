import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,5,8,14,17,19,21]
private noncomputable def box1 : List (Fin 29) := [3,6,8,12,13,15,20]
private noncomputable def box2 : List (Fin 29) := [1,6,12,13,16,18,23]
private noncomputable def box3 : List (Fin 29) := [1,3,5,9,11,19,28]
private noncomputable def box4 : List (Fin 29) := [2,5,8,11,14,18,22]
private noncomputable def box5 : List (Fin 29) := [1,5,10,12,14,20,24]
private noncomputable def box6 : List (Fin 29) := [0,5,8,10,20,24,28]
private noncomputable def box7 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def box8 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box9 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box10 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box11 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box12 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box13 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box14 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14]
private noncomputable def box15 : List (Fin 29) := [0,4,7,11,22,25,28]
private noncomputable def box16 : List (Fin 29) := [0,6,12,16,20,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box15,box16]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,5,13,17,21,23,26] [0,5,8,10,20,24,28] [1,5,10,12,14,20,24] [2,5,8,11,14,18,22] [1,3,5,9,11,19,28] [1,6,12,13,16,18,23] [3,6,8,12,13,15,20] [2,5,8,14,17,19,21]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box17 : List (Fin 29) := [0,3,9,15,18,25,28]
private noncomputable def pos0 := box17 :: seedPos
private noncomputable def neg0 := box17 :: seedNeg
private noncomputable def mask0 := fullMask 1 box17 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 29) := [1,4,7,10,14,17,27]
private noncomputable def pos1 := box18 :: seedPos
private noncomputable def neg1 := box18 :: neg0
private noncomputable def mask1 := fullMask 1 box18 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [5,10,12,16,19,21,23]
private noncomputable def box20 : List (Fin 29) := [5,6,11,17,21,23,24]
private noncomputable def box21 : List (Fin 29) := [4,6,13,16,21,23,24]
private noncomputable def box22 : List (Fin 29) := [2,9,11,13,19,24,26]
private noncomputable def box23 : List (Fin 29) := [6,8,12,16,19,22,23]
private noncomputable def box24 : List (Fin 29) := [2,6,11,16,19,24,26]
private noncomputable def box25 : List (Fin 29) := [2,6,12,18,21,22,26]
private noncomputable def box26 : List (Fin 29) := [2,6,13,18,20,22,26]
private noncomputable def box27 : List (Fin 29) := [3,8,11,13,19,21,26]
private noncomputable def box28 : List (Fin 29) := [5,8,11,15,19,21,24]
private noncomputable def box29 : List (Fin 29) := [5,8,12,13,20,22,24]
private noncomputable def box30 : List (Fin 29) := [2,8,12,16,20,21,26]
private noncomputable def box31 : List (Fin 29) := [3,9,12,15,20,22,24]
private noncomputable def box32 : List (Fin 29) := [2,11,13,19,22,23,24]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(1015,box17),(290,box19),(1421,box18),(87,box20),(348,box21),(116,box22),(203,box23),(174,box24),(58,box25),(551,box26),(116,box27),(116,box28),(174,box29),(406,box15),(406,box30),(290,box31),(116,box32)] [] 1421
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box33 : List (Fin 29) := [1,4,6,12,19,21,26]
private noncomputable def pos3 := box33 :: pos1
private noncomputable def neg3 := box33 :: neg0
private noncomputable def mask3 := fullMask 1 box33 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box33 ||| a) eq1
private noncomputable def box34 : List (Fin 29) := [7,10,11,14,16,23,24]
private noncomputable def box35 : List (Fin 29) := [7,10,13,16,17,21,23]
private noncomputable def box36 : List (Fin 29) := [5,9,11,14,17,22,24]
private noncomputable def box37 : List (Fin 29) := [2,8,10,15,17,23,27]
private noncomputable def box38 : List (Fin 29) := [8,11,12,14,17,20,24]
private noncomputable def box39 : List (Fin 29) := [7,8,14,16,17,20,24]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(348,box33),(203,box17),(87,box34),(29,box35),(58,box36),(58,box37),(29,box38),(29,box39)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box40 : List (Fin 29) := [1,5,8,15,18,20,24]
private noncomputable def pos5 := box40 :: pos3
private noncomputable def neg5 := box40 :: neg0
private noncomputable def mask5 := fullMask 1 box40 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box40 ||| a) eq3
private noncomputable def box41 : List (Fin 29) := [4,9,11,13,14,23,27]
private noncomputable def box42 : List (Fin 29) := [3,8,10,13,17,23,26]
private noncomputable def box43 : List (Fin 29) := [3,10,12,13,17,21,26]
private noncomputable def box44 : List (Fin 29) := [2,7,11,14,17,23,27]
private noncomputable def box45 : List (Fin 29) := [2,9,10,14,17,23,27]
private noncomputable def box46 : List (Fin 29) := [2,8,13,14,16,23,27]
private noncomputable def box47 : List (Fin 29) := [6,9,12,14,18,22,23]
private noncomputable def box48 : List (Fin 29) := [3,6,13,14,17,21,27]
private noncomputable def box49 : List (Fin 29) := [3,6,11,14,16,23,27]
private noncomputable def box50 : List (Fin 29) := [3,6,11,13,17,22,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(116,box17),(638,box40),(290,box15),(116,box41),(29,box42),(145,box43),(116,box44),(29,box45),(29,box46),(58,box47),(29,box48),(29,box49),(58,box50)] [] 406
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box51 : List (Fin 29) := [1,2,5,13,19,23,27]
private noncomputable def pos7 := box51 :: pos5
private noncomputable def neg7 := box51 :: neg0
private noncomputable def mask7 := fullMask 1 box51 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box51 ||| a) eq5
private noncomputable def box52 : List (Fin 29) := [6,9,10,12,18,20,26]
private noncomputable def box53 : List (Fin 29) := [7,8,11,12,17,20,26]
private noncomputable def box54 : List (Fin 29) := [5,8,11,16,17,21,24]
private noncomputable def box55 : List (Fin 29) := [4,8,12,15,18,21,24]
private noncomputable def box56 : List (Fin 29) := [4,8,10,14,16,21,26]
private noncomputable def box57 : List (Fin 29) := [3,7,11,14,18,21,26]
private noncomputable def box58 : List (Fin 29) := [3,7,10,15,17,22,26]
private noncomputable def box59 : List (Fin 29) := [6,8,11,12,15,22,26]
private noncomputable def box60 : List (Fin 29) := [6,8,12,14,19,20,24]
private noncomputable def box61 : List (Fin 29) := [6,9,12,14,17,20,24]
private noncomputable def box62 : List (Fin 29) := [7,10,12,15,16,20,24]
private noncomputable def box63 : List (Fin 29) := [7,10,14,16,19,21,22]
private noncomputable def box64 : List (Fin 29) := [3,8,11,15,18,20,26]
private noncomputable def box65 : List (Fin 29) := [3,6,11,16,19,21,26]
private noncomputable def box66 : List (Fin 29) := [3,6,10,16,18,22,26]
private noncomputable def box67 : List (Fin 29) := [6,9,10,12,16,21,26]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(3857,box51),(1972,box17),(348,box52),(58,box53),(870,box54),(870,box55),(1885,box15),(1102,box56),(174,box57),(1102,box58),(290,box59),(203,box60),(1827,box61),(87,box62),(551,box63),(464,box64),(116,box65),(29,box66),(174,box67)] [] 3857
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box68 : List (Fin 29) := [1,5,8,11,14,22,26]
private noncomputable def pos9 := box68 :: pos7
private noncomputable def neg9 := box68 :: neg0
private noncomputable def mask9 := fullMask 1 box68 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box68 ||| a) eq7
private noncomputable def box69 : List (Fin 29) := [2,7,11,15,19,20,28]
private noncomputable def box70 : List (Fin 29) := [4,9,12,16,18,20,24]
private noncomputable def box71 : List (Fin 29) := [2,9,13,18,20,21,25]
private noncomputable def box72 : List (Fin 29) := [5,7,10,17,20,21,24]
private noncomputable def box73 : List (Fin 29) := [3,7,15,18,20,21,24]
private noncomputable def box74 : List (Fin 29) := [3,4,13,17,19,21,28]
private noncomputable def box75 : List (Fin 29) := [2,4,13,19,21,23,27]
private noncomputable def box76 : List (Fin 29) := [4,7,12,16,19,21,24]
private noncomputable def box77 : List (Fin 29) := [4,6,16,18,19,20,25]
private noncomputable def box78 : List (Fin 29) := [3,7,10,14,19,20,27]
private noncomputable def box79 : List (Fin 29) := [4,10,14,17,19,20,23]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(174,box69),(1479,box17),(3538,box68),(174,box70),(319,box71),(145,box72),(348,box16),(232,box73),(174,box74),(29,box75),(203,box15),(1131,box76),(29,box77),(145,box78),(290,box79)] [] 2030
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box80 : List (Fin 29) := [0,10,13,16,17,21,25]
private noncomputable def pos11 := box80 :: pos9
private noncomputable def neg11 := box80 :: neg0
private noncomputable def mask11 := fullMask 1 box80 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box80 ||| a) eq9
private noncomputable def box81 : List (Fin 29) := [1,5,8,12,20,23,24]
private noncomputable def pos12 := box81 :: pos9
private noncomputable def neg12 := box81 :: neg11
private noncomputable def mask12 := fullMask 1 box81 ||| mask9
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box81 ||| a) eq9
private noncomputable def box82 : List (Fin 29) := [2,7,10,17,19,23,26]
private noncomputable def box83 : List (Fin 29) := [2,7,11,17,18,21,27]
private noncomputable def box84 : List (Fin 29) := [4,6,9,13,17,20,28]
private noncomputable def box85 : List (Fin 29) := [3,5,10,14,17,22,28]
private noncomputable def box86 : List (Fin 29) := [4,9,11,13,16,19,27]
private noncomputable def box87 : List (Fin 29) := [4,8,11,14,18,19,26]
private noncomputable def box88 : List (Fin 29) := [3,6,10,14,18,21,27]
private noncomputable def box89 : List (Fin 29) := [2,6,13,14,19,22,27]
private noncomputable def box90 : List (Fin 29) := [5,6,10,15,16,22,26]
private noncomputable def box91 : List (Fin 29) := [4,7,11,14,16,21,26]
private noncomputable def box92 : List (Fin 29) := [4,6,12,13,17,19,28]
private noncomputable def box93 : List (Fin 29) := [5,7,10,14,17,19,27]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(58,box82),(2465,box83),(6902,box17),(12789,box81),(58,box84),(58,box85),(638,box86),(232,box87),(2871,box88),(5539,box80),(1740,box89),(2755,box90),(1218,box91),(3973,box15),(1102,box92),(812,box93)] [(3567,box6),(4321,box7)] 8526
private theorem checked13 : leaf13.checkCount tally 6 376740 mask9 pos9 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos9 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq9 checked13
private noncomputable def box94 : List (Fin 29) := [0,8,13,15,19,20,26]
private noncomputable def pos14 := box94 :: pos12
private noncomputable def neg14 := box94 :: neg11
private noncomputable def mask14 := fullMask 1 box94 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box94 ||| a) eq12
private noncomputable def box95 : List (Fin 29) := [3,5,9,12,14,21,24]
private noncomputable def pos15 := box95 :: pos12
private noncomputable def neg15 := box95 :: neg14
private noncomputable def mask15 := fullMask 1 box95 ||| mask12
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box95 ||| a) eq12
private noncomputable def box96 : List (Fin 29) := [2,7,11,14,18,22,27]
private noncomputable def box97 : List (Fin 29) := [2,6,10,16,18,23,27]
private noncomputable def box98 : List (Fin 29) := [2,6,12,15,17,23,27]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(29,box96),(29,box17),(232,box95),(203,box94),(174,box15),(145,box97),(29,box98),(29,box80)] [(29,box9)] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask12 pos12 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos12 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq12 checked16
private noncomputable def box99 : List (Fin 29) := [2,4,6,9,16,23,27]
private noncomputable def pos17 := box99 :: pos15
private noncomputable def neg17 := box99 :: neg14
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [1,4,7,10,14,17,27] [1,4,6,12,19,21,26] [1,5,8,15,18,20,24] [1,2,5,13,19,23,27] [1,5,8,11,14,22,26] [1,5,8,12,20,23,24] [3,5,9,12,14,21,24] [2,4,6,9,16,23,27]
private theorem cached17 : fullMask 1 box99 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box99 ||| a) eq15).trans cached17
private noncomputable def box100 : List (Fin 29) := [1,11,12,19,21,22,26]
private noncomputable def box101 : List (Fin 29) := [3,10,12,14,18,22,24]
private noncomputable def box102 : List (Fin 29) := [5,10,11,14,18,21,23]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(319,box99),(87,box15),(116,box80),(203,box94),(29,box100),(87,box101),(29,box102)] [(29,box7)] 203
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box103 : List (Fin 29) := [3,5,9,12,16,21,24]
private noncomputable def pos19 := box103 :: pos17
private noncomputable def neg19 := box103 :: neg14
private noncomputable def mask19 := fullMask 1 box103 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box103 ||| a) eq17
private noncomputable def box104 : List (Fin 29) := [6,8,11,14,16,19,25]
private noncomputable def box105 : List (Fin 29) := [4,5,13,14,17,21,27]
private noncomputable def box106 : List (Fin 29) := [4,6,7,15,19,23,27]
private noncomputable def box107 : List (Fin 29) := [2,8,11,15,17,22,26]
private noncomputable def box108 : List (Fin 29) := [2,7,10,14,18,22,27]
private noncomputable def box109 : List (Fin 29) := [2,6,11,15,17,23,27]
private noncomputable def box110 : List (Fin 29) := [2,6,10,14,18,23,27]
private noncomputable def box111 : List (Fin 29) := [2,7,12,17,18,23,25]
private noncomputable def box112 : List (Fin 29) := [1,7,14,16,18,21,28]
private noncomputable def box113 : List (Fin 29) := [1,7,12,15,17,23,28]
private noncomputable def box114 : List (Fin 29) := [4,7,12,17,18,22,23]
private noncomputable def box115 : List (Fin 29) := [5,7,13,17,18,20,23]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(986,box17),(116,box104),(58,box105),(6264,box103),(29,box106),(29,box107),(145,box80),(5742,box94),(4321,box15),(638,box108),(1421,box109),(3741,box110),(58,box111),(203,box112),(377,box113),(116,box114),(145,box115)] [] 5887
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box116 : List (Fin 29) := [1,4,6,8,16,23,28]
private noncomputable def pos21 := box116 :: pos19
private noncomputable def neg21 := box116 :: neg14
private noncomputable def mask21 := fullMask 1 box116 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box116 ||| a) eq19
private noncomputable def box117 : List (Fin 29) := [3,7,9,12,19,22,27]
private noncomputable def box118 : List (Fin 29) := [3,7,12,14,17,22,25]
private noncomputable def box119 : List (Fin 29) := [3,7,11,14,20,21,25]
private noncomputable def box120 : List (Fin 29) := [2,5,11,15,21,24,26]
private noncomputable def box121 : List (Fin 29) := [2,5,11,14,20,23,27]
private noncomputable def box122 : List (Fin 29) := [5,7,12,14,18,20,24]
private noncomputable def box123 : List (Fin 29) := [3,7,10,11,18,23,27]
private noncomputable def box124 : List (Fin 29) := [2,7,10,15,19,22,26]
private noncomputable def box125 : List (Fin 29) := [3,5,10,14,20,24,26]
private noncomputable def box126 : List (Fin 29) := [2,9,11,12,18,22,27]
private noncomputable def box127 : List (Fin 29) := [2,9,10,12,19,22,27]
private noncomputable def box128 : List (Fin 29) := [3,5,10,14,17,24,27]
private noncomputable def box129 : List (Fin 29) := [2,5,11,17,19,22,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(406,box116),(203,box94),(232,box80),(116,box117),(145,box118),(29,box119),(174,box120),(87,box121),(58,box122),(29,box123),(29,box124),(29,box125),(58,box126),(29,box127),(58,box128),(29,box129)] [(29,box7)] 406
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box130 : List (Fin 29) := [2,4,9,12,15,17,26]
private noncomputable def pos23 := box130 :: pos21
private noncomputable def neg23 := box130 :: neg14
private noncomputable def mask23 := fullMask 1 box130 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box130 ||| a) eq21
private noncomputable def box131 : List (Fin 29) := [1,6,10,14,21,23,28]
private noncomputable def box132 : List (Fin 29) := [1,8,10,15,20,23,27]
private noncomputable def box133 : List (Fin 29) := [1,8,13,19,21,23,25]
private noncomputable def box134 : List (Fin 29) := [1,8,14,17,20,24,25]
private noncomputable def box135 : List (Fin 29) := [3,7,10,17,21,22,24]
private noncomputable def box136 : List (Fin 29) := [3,6,11,19,20,23,24]
private noncomputable def box137 : List (Fin 29) := [3,8,10,16,19,22,24]
private noncomputable def box138 : List (Fin 29) := [1,6,14,17,20,22,27]
private noncomputable def box139 : List (Fin 29) := [1,7,8,18,21,23,28]
private noncomputable def box140 : List (Fin 29) := [3,7,13,16,19,21,24]
private noncomputable def box141 : List (Fin 29) := [3,7,13,14,19,23,24]
private noncomputable def box142 : List (Fin 29) := [1,6,13,14,21,24,27]
private noncomputable def box143 : List (Fin 29) := [6,8,10,15,19,20,23]
private noncomputable def box144 : List (Fin 29) := [6,8,10,14,18,21,23]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(551,box131),(3509,box130),(1769,box15),(116,box132),(203,box80),(290,box133),(812,box94),(377,box134),(174,box135),(870,box136),(348,box137),(348,box138),(319,box139),(261,box140),(116,box141),(493,box142),(29,box143),(348,box144)] [] 2639
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box145 : List (Fin 29) := [1,2,7,11,21,24,27]
private noncomputable def pos25 := box145 :: pos23
private noncomputable def neg25 := box145 :: neg14
private noncomputable def mask25 := fullMask 1 box145 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box145 ||| a) eq23
private noncomputable def box146 : List (Fin 29) := [3,6,7,13,19,23,28]
private noncomputable def box147 : List (Fin 29) := [4,8,10,15,16,19,26]
private noncomputable def box148 : List (Fin 29) := [4,8,10,14,15,21,26]
private noncomputable def box149 : List (Fin 29) := [6,8,10,14,16,19,25]
private noncomputable def box150 : List (Fin 29) := [4,9,13,16,19,20,22]
private noncomputable def box151 : List (Fin 29) := [4,10,13,15,18,19,23]
private noncomputable def box152 : List (Fin 29) := [5,8,12,14,17,20,23]
private noncomputable def box153 : List (Fin 29) := [5,6,9,14,16,23,26]
private noncomputable def box154 : List (Fin 29) := [4,6,11,13,18,22,25]
private noncomputable def box155 : List (Fin 29) := [4,6,10,17,19,22,24]
private noncomputable def box156 : List (Fin 29) := [2,6,10,12,19,22,28]
private noncomputable def box157 : List (Fin 29) := [4,6,10,12,16,20,28]
private noncomputable def box158 : List (Fin 29) := [4,6,10,12,19,22,26]
private noncomputable def box159 : List (Fin 29) := [4,6,10,15,17,19,27]
private noncomputable def box160 : List (Fin 29) := [4,6,14,17,19,22,23]
private noncomputable def box161 : List (Fin 29) := [3,6,11,14,17,22,26]
private noncomputable def box162 : List (Fin 29) := [4,10,12,15,16,22,23]
private noncomputable def box163 : List (Fin 29) := [3,5,10,13,17,22,28]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(58,box146),(8584,box17),(13340,box145),(1276,box147),(783,box148),(319,box149),(957,box150),(2117,box151),(6264,box152),(3857,box153),(2349,box154),(2088,box155),(58,box156),(1421,box157),(1247,box158),(4756,box94),(58,box159),(464,box160),(116,box80),(1479,box161),(638,box162),(3277,box163)] [] 13398
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box164 : List (Fin 29) := [2,5,8,11,19,22,24]
private noncomputable def pos27 := box164 :: pos25
private noncomputable def neg27 := box164 :: neg14
private noncomputable def mask27 := fullMask 1 box164 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box164 ||| a) eq25
private noncomputable def box165 : List (Fin 29) := [5,6,10,14,16,21,26]
private noncomputable def box166 : List (Fin 29) := [4,6,11,14,15,21,27]
private noncomputable def box167 : List (Fin 29) := [1,7,12,14,20,23,27]
private noncomputable def box168 : List (Fin 29) := [4,6,13,15,16,20,26]
private noncomputable def box169 : List (Fin 29) := [4,7,10,13,16,19,27]
private noncomputable def box170 : List (Fin 29) := [4,6,9,13,17,21,27]
private noncomputable def box171 : List (Fin 29) := [4,7,10,14,17,19,26]
private noncomputable def box172 : List (Fin 29) := [4,6,10,13,18,21,26]
private noncomputable def box173 : List (Fin 29) := [3,6,10,14,18,20,27]
private noncomputable def box174 : List (Fin 29) := [6,7,12,14,17,21,23]
private noncomputable def box175 : List (Fin 29) := [4,6,10,14,16,22,26]
private noncomputable def box176 : List (Fin 29) := [4,6,7,15,18,23,27]
private noncomputable def box177 : List (Fin 29) := [4,6,10,12,17,23,26]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(1421,box17),(1914,box164),(58,box165),(58,box166),(464,box15),(812,box167),(406,box168),(1015,box80),(232,box169),(377,box170),(29,box171),(58,box172),(319,box173),(261,box174),(29,box175),(29,box176),(145,box177)] [(58,box6)] 1827
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box178 : List (Fin 29) := [0,1,5,17,23,26,27]
private noncomputable def pos29 := box178 :: pos27
private noncomputable def neg29 := box178 :: neg14
private noncomputable def mask29 := fullMask 1 box178 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box178 ||| a) eq27
private noncomputable def box179 : List (Fin 29) := [3,6,13,15,18,21,25]
private noncomputable def box180 : List (Fin 29) := [4,8,9,13,18,21,25]
private noncomputable def box181 : List (Fin 29) := [4,7,11,13,16,22,25]
private noncomputable def box182 : List (Fin 29) := [4,8,12,13,19,22,23]
private noncomputable def box183 : List (Fin 29) := [5,7,12,13,18,20,24]
private noncomputable def box184 : List (Fin 29) := [5,8,12,13,18,20,23]
private noncomputable def box185 : List (Fin 29) := [5,7,10,14,17,21,24]
private noncomputable def box186 : List (Fin 29) := [5,8,10,13,17,21,24]
private noncomputable def box187 : List (Fin 29) := [4,10,13,14,18,21,22]
private noncomputable def box188 : List (Fin 29) := [3,6,9,14,20,22,26]
private noncomputable def box189 : List (Fin 29) := [4,6,12,14,17,21,25]
private noncomputable def box190 : List (Fin 29) := [4,7,11,13,20,21,24]
private noncomputable def box191 : List (Fin 29) := [3,9,13,14,17,21,24]
private noncomputable def box192 : List (Fin 29) := [5,9,11,13,17,21,23]
private noncomputable def box193 : List (Fin 29) := [6,9,11,13,16,21,23]
private noncomputable def box194 : List (Fin 29) := [3,7,12,15,19,21,24]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(3248,box178),(145,box179),(29,box180),(464,box181),(725,box94),(29,box182),(29,box183),(435,box184),(87,box185),(406,box186),(493,box187),(638,box188),(348,box189),(261,box190),(58,box191),(406,box192),(493,box193),(638,box80),(783,box194)] [(2987,box7)] 1624
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box195 : List (Fin 29) := [1,8,12,14,15,19,24]
private noncomputable def pos31 := box195 :: pos29
private noncomputable def neg31 := box195 :: neg14
private noncomputable def mask31 := fullMask 1 box195 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box195 ||| a) eq29
private noncomputable def box196 : List (Fin 29) := [2,7,10,13,19,23,26]
private noncomputable def box197 : List (Fin 29) := [4,6,10,13,17,21,26]
private noncomputable def box198 : List (Fin 29) := [2,6,9,17,20,21,27]
private noncomputable def box199 : List (Fin 29) := [3,6,9,13,17,22,27]
private noncomputable def box200 : List (Fin 29) := [2,5,12,16,19,23,26]
private noncomputable def box201 : List (Fin 29) := [3,5,11,17,19,21,26]
private noncomputable def box202 : List (Fin 29) := [2,5,10,17,21,23,26]
private noncomputable def box203 : List (Fin 29) := [5,6,9,13,18,21,26]
private noncomputable def box204 : List (Fin 29) := [2,5,10,16,18,23,27]
private noncomputable def box205 : List (Fin 29) := [3,6,9,16,18,20,27]
private noncomputable def box206 : List (Fin 29) := [3,6,11,13,18,20,27]
private noncomputable def box207 : List (Fin 29) := [4,7,10,16,20,21,23]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(58,box17),(203,box195),(29,box196),(145,box15),(29,box197),(29,box198),(58,box199),(29,box200),(29,box201),(58,box202),(29,box203),(58,box204),(29,box205),(29,box206),(29,box207)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box208 : List (Fin 29) := [1,5,6,16,21,23,26]
private noncomputable def pos33 := box208 :: pos31
private noncomputable def neg33 := box208 :: neg14
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask17 [3,5,9,12,16,21,24] [1,4,6,8,16,23,28] [2,4,9,12,15,17,26] [1,2,7,11,21,24,27] [2,5,8,11,19,22,24] [0,1,5,17,23,26,27] [1,8,12,14,15,19,24] [1,5,6,16,21,23,26]
private theorem cached33 : fullMask 1 box208 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box208 ||| a) eq31).trans cached33
private noncomputable def box209 : List (Fin 29) := [4,8,12,13,17,22,23]
private noncomputable def box210 : List (Fin 29) := [4,9,13,14,17,19,23]
private noncomputable def box211 : List (Fin 29) := [3,9,11,14,17,22,24]
private noncomputable def box212 : List (Fin 29) := [3,9,12,13,17,23,24]
private noncomputable def box213 : List (Fin 29) := [4,7,10,13,14,20,27]
private noncomputable def box214 : List (Fin 29) := [3,8,11,12,17,19,27]
private noncomputable def box215 : List (Fin 29) := [4,8,11,13,17,20,24]
private noncomputable def box216 : List (Fin 29) := [2,9,12,14,20,22,24]
private noncomputable def box217 : List (Fin 29) := [4,7,12,13,17,21,24]
private noncomputable def box218 : List (Fin 29) := [5,8,11,13,17,19,24]
private noncomputable def box219 : List (Fin 29) := [2,5,10,13,19,21,28]
private noncomputable def box220 : List (Fin 29) := [2,5,11,14,19,22,27]
private noncomputable def box221 : List (Fin 29) := [3,8,12,14,18,21,24]
private noncomputable def box222 : List (Fin 29) := [2,5,12,14,18,22,27]
private noncomputable def box223 : List (Fin 29) := [2,7,9,13,18,22,27]
private noncomputable def box224 : List (Fin 29) := [2,9,10,13,18,20,27]
private noncomputable def box225 : List (Fin 29) := [4,7,10,14,19,20,24]
private noncomputable def box226 : List (Fin 29) := [4,8,12,14,17,19,24]
private noncomputable def box227 : List (Fin 29) := [2,7,10,12,17,23,27]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(2117,box17),(116,box209),(58,box210),(3451,box208),(696,box211),(87,box212),(464,box213),(261,box214),(696,box215),(406,box216),(1334,box94),(406,box217),(1015,box15),(174,box218),(319,box219),(609,box220),(290,box221),(232,box222),(377,box223),(435,box224),(319,box80),(116,box225),(580,box226),(1073,box227)] [(1334,box7)] 3451
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box228 : List (Fin 29) := [1,2,5,12,18,27,28]
private noncomputable def pos35 := box228 :: pos33
private noncomputable def neg35 := box228 :: neg14
private noncomputable def mask35 := fullMask 1 box228 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box228 ||| a) eq33
private noncomputable def box229 : List (Fin 29) := [4,6,11,15,19,21,23]
private noncomputable def box230 : List (Fin 29) := [3,6,11,15,18,23,24]
private noncomputable def box231 : List (Fin 29) := [4,6,10,14,19,21,24]
private noncomputable def box232 : List (Fin 29) := [3,6,9,14,20,22,25]
private noncomputable def box233 : List (Fin 29) := [3,8,9,14,16,24,25]
private noncomputable def box234 : List (Fin 29) := [3,6,10,14,17,21,26]
private noncomputable def box235 : List (Fin 29) := [3,7,9,16,19,23,24]
private noncomputable def box236 : List (Fin 29) := [2,8,9,12,22,23,26]
private noncomputable def box237 : List (Fin 29) := [6,7,9,14,17,22,23]
private noncomputable def box238 : List (Fin 29) := [2,9,10,16,20,22,24]
private noncomputable def box239 : List (Fin 29) := [2,8,10,16,20,23,24]
private noncomputable def box240 : List (Fin 29) := [5,7,9,11,17,22,25]
private noncomputable def box241 : List (Fin 29) := [5,8,10,11,18,22,24]
private noncomputable def box242 : List (Fin 29) := [5,8,10,12,17,22,23]
private noncomputable def box243 : List (Fin 29) := [4,7,10,11,15,22,26]
private noncomputable def box244 : List (Fin 29) := [1,8,10,15,17,24,27]
private noncomputable def box245 : List (Fin 29) := [1,7,8,16,22,24,27]
private noncomputable def box246 : List (Fin 29) := [4,6,9,13,17,22,25]
private noncomputable def box247 : List (Fin 29) := [4,7,10,13,17,21,24]
private noncomputable def box248 : List (Fin 29) := [4,7,11,14,17,21,23]
private noncomputable def box249 : List (Fin 29) := [4,8,11,12,16,23,24]
private noncomputable def box250 : List (Fin 29) := [5,6,9,11,16,23,26]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(2117,box80),(4350,box94),(1044,box15),(348,box229),(957,box230),(812,box231),(6467,box228),(2784,box232),(522,box233),(1247,box234),(2001,box235),(58,box236),(29,box237),(522,box238),(464,box239),(261,box240),(87,box241),(145,box242),(1305,box243),(551,box244),(493,box245),(783,box246),(261,box247),(2117,box248),(841,box249),(551,box250)] [] 7511
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box251 : List (Fin 29) := [1,5,11,13,19,22,27]
private noncomputable def pos37 := box251 :: pos35
private noncomputable def neg37 := box251 :: neg14
private noncomputable def mask37 := fullMask 1 box251 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box251 ||| a) eq35
private noncomputable def box252 : List (Fin 29) := [5,6,9,13,17,23,24]
private noncomputable def box253 : List (Fin 29) := [2,6,9,16,20,21,26]
private noncomputable def box254 : List (Fin 29) := [1,6,9,15,19,24,27]
private noncomputable def box255 : List (Fin 29) := [3,9,10,16,17,21,23]
private noncomputable def box256 : List (Fin 29) := [3,8,10,12,16,20,26]
private noncomputable def box257 : List (Fin 29) := [2,5,8,13,16,24,28]
private noncomputable def box258 : List (Fin 29) := [2,8,10,14,20,23,24]
private noncomputable def box259 : List (Fin 29) := [2,7,12,17,18,21,24]
private noncomputable def box260 : List (Fin 29) := [4,7,10,14,16,20,24]
private noncomputable def box261 : List (Fin 29) := [3,6,8,15,18,21,26]
private noncomputable def box262 : List (Fin 29) := [1,6,10,16,17,24,27]
private noncomputable def box263 : List (Fin 29) := [4,6,8,12,16,23,26]
private noncomputable def box264 : List (Fin 29) := [4,6,8,13,17,21,26]
private noncomputable def box265 : List (Fin 29) := [3,6,9,14,17,23,25]
private noncomputable def box266 : List (Fin 29) := [4,6,12,14,17,21,23]
private noncomputable def box267 : List (Fin 29) := [5,7,9,14,17,21,23]
private noncomputable def box268 : List (Fin 29) := [2,6,12,16,17,20,26]
private noncomputable def box269 : List (Fin 29) := [2,6,8,15,21,23,26]
private noncomputable def box270 : List (Fin 29) := [2,8,10,13,17,21,26]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(1247,box17),(58,box94),(725,box15),(58,box252),(116,box253),(232,box254),(145,box255),(203,box256),(58,box257),(493,box258),(406,box259),(725,box260),(1740,box251),(377,box261),(58,box262),(290,box263),(29,box264),(58,box265),(261,box266),(174,box267),(435,box268),(116,box269),(406,box270)] [] 2030
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box271 : List (Fin 29) := [1,7,10,16,18,21,27]
private noncomputable def box272 : List (Fin 29) := [1,7,10,15,17,22,27]
private noncomputable def box273 : List (Fin 29) := [1,7,10,13,19,24,26]
private noncomputable def box274 : List (Fin 29) := [1,7,11,15,16,24,26]
private noncomputable def box275 : List (Fin 29) := [2,6,8,15,19,22,25]
private noncomputable def box276 : List (Fin 29) := [2,4,5,14,22,24,28]
private noncomputable def box277 : List (Fin 29) := [1,4,5,19,21,25,28]
private noncomputable def box278 : List (Fin 29) := [3,4,5,14,21,26,27]
private noncomputable def box279 : List (Fin 29) := [5,8,10,13,16,17,21]
private noncomputable def box280 : List (Fin 29) := [4,8,11,12,14,18,23]
private noncomputable def box281 : List (Fin 29) := [4,8,11,13,14,18,22]
private noncomputable def box282 : List (Fin 29) := [5,9,10,12,13,18,23]
private noncomputable def box283 : List (Fin 29) := [5,10,11,13,14,17,21]
private noncomputable def box284 : List (Fin 29) := [2,3,9,13,18,23,28]
private noncomputable def box285 : List (Fin 29) := [2,3,11,16,17,24,27]
private noncomputable def box286 : List (Fin 29) := [2,3,12,17,20,22,26]
private noncomputable def box287 : List (Fin 29) := [0,6,9,17,20,26,27]
private noncomputable def box288 : List (Fin 29) := [4,6,7,11,17,23,25]
private noncomputable def box289 : List (Fin 29) := [4,6,7,11,14,23,26]
private noncomputable def box290 : List (Fin 29) := [3,6,9,15,17,21,24]
private noncomputable def box291 : List (Fin 29) := [1,3,10,18,21,24,27]
private noncomputable def box292 : List (Fin 29) := [1,3,9,14,21,24,28]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(870,box271),(1189,box272),(725,box273),(841,box274),(2204,box275),(203,box276),(1537,box277),(841,box278),(609,box279),(1015,box280),(29,box281),(2233,box282),(667,box283),(1914,box284),(841,box285),(928,box286),(2233,box94),(406,box287),(1914,box16),(812,box288),(116,box289),(1537,box15),(638,box290),(29,box291),(899,box292)] [] 6090
private theorem checked39 : leaf39.checkCount tally 6 376740 mask37 pos37 neg14 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq37 checked39
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg14 := SignCertificate.splitExcludes box251 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg14 := SignCertificate.splitExcludes box228 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg14 := SignCertificate.splitExcludes box208 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg14 := SignCertificate.splitExcludes box195 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg14 := SignCertificate.splitExcludes box178 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg14 := SignCertificate.splitExcludes box164 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg14 := SignCertificate.splitExcludes box145 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg14 := SignCertificate.splitExcludes box130 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg14 := SignCertificate.splitExcludes box116 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg14 := SignCertificate.splitExcludes box103 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg14 := SignCertificate.splitExcludes box99 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.splitExcludes box95 (by decide) ok17 ok16
private noncomputable def box293 : List (Fin 29) := [3,5,9,13,15,19,20]
private noncomputable def pos40 := box293 :: pos14
private noncomputable def neg40 := box293 :: neg11
private noncomputable def mask40 : Nat := unionDigits% 29 1 1 seedMask [1,4,7,10,14,17,27] [1,4,6,12,19,21,26] [1,5,8,15,18,20,24] [1,2,5,13,19,23,27] [1,5,8,11,14,22,26] [1,5,8,12,20,23,24] [0,8,13,15,19,20,26] [3,5,9,13,15,19,20]
private theorem cached40 : fullMask 1 box293 ||| mask14 = mask40 := by decide +kernel
private theorem eq40 : fullUnion 1 pos40 = mask40 := (congrArg (fun a => fullMask 1 box293 ||| a) eq14).trans cached40
private noncomputable def box294 : List (Fin 29) := [2,6,12,15,18,24,26]
private noncomputable def box295 : List (Fin 29) := [2,5,8,17,23,24,27]
private noncomputable def box296 : List (Fin 29) := [1,7,10,18,22,24,27]
private noncomputable def box297 : List (Fin 29) := [2,8,12,13,18,24,26]
private noncomputable def box298 : List (Fin 29) := [1,8,12,17,20,23,27]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(232,box293),(87,box294),(203,box15),(87,box80),(29,box295),(29,box296),(29,box297),(58,box108),(58,box298),(29,box16)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask14 pos14 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos14 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq14 checked41
private noncomputable def box299 : List (Fin 29) := [2,4,6,10,13,20,27]
private noncomputable def pos42 := box299 :: pos40
private noncomputable def neg42 := box299 :: neg11
private noncomputable def mask42 := fullMask 1 box299 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box299 ||| a) eq40
private noncomputable def box300 : List (Fin 29) := [6,8,9,12,18,22,25]
private noncomputable def box301 : List (Fin 29) := [1,7,9,15,21,24,28]
private noncomputable def box302 : List (Fin 29) := [1,7,12,19,23,24,26]
private noncomputable def box303 : List (Fin 29) := [7,8,12,15,17,19,24]
private noncomputable def box304 : List (Fin 29) := [5,8,9,16,19,21,24]
private noncomputable def box305 : List (Fin 29) := [3,6,8,18,19,23,26]
private noncomputable def box306 : List (Fin 29) := [1,8,14,18,22,23,26]
private noncomputable def box307 : List (Fin 29) := [3,8,12,16,17,23,24]
private noncomputable def box308 : List (Fin 29) := [5,8,12,14,18,22,23]
private noncomputable def box309 : List (Fin 29) := [1,7,9,17,22,23,28]
private noncomputable def box310 : List (Fin 29) := [1,7,11,18,19,22,28]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(1363,box17),(3683,box299),(1914,box80),(116,box300),(87,box301),(1392,box302),(29,box303),(1015,box304),(116,box305),(377,box306),(116,box307),(580,box308),(58,box309),(87,box310)] [] 2639
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box311 : List (Fin 29) := [1,3,6,11,15,22,28]
private noncomputable def pos44 := box311 :: pos42
private noncomputable def neg44 := box311 :: neg11
private noncomputable def mask44 := fullMask 1 box311 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box311 ||| a) eq42
private noncomputable def box312 : List (Fin 29) := [4,8,9,12,18,21,26]
private noncomputable def box313 : List (Fin 29) := [4,5,10,14,18,23,26]
private noncomputable def box314 : List (Fin 29) := [2,5,9,17,19,24,27]
private noncomputable def box315 : List (Fin 29) := [2,7,12,13,20,23,26]
private noncomputable def box316 : List (Fin 29) := [2,8,9,13,19,23,27]
private noncomputable def box317 : List (Fin 29) := [2,8,12,14,20,23,25]
private noncomputable def box318 : List (Fin 29) := [4,7,8,14,17,23,26]
private noncomputable def box319 : List (Fin 29) := [4,7,9,14,19,20,26]
private noncomputable def box320 : List (Fin 29) := [3,5,8,14,19,24,27]
private noncomputable def box321 : List (Fin 29) := [4,7,8,12,20,23,26]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(29,box312),(203,box311),(29,box313),(29,box16),(174,box80),(116,box314),(29,box315),(29,box316),(29,box317),(29,box318),(29,box122),(29,box319),(29,box320),(58,box321)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box322 : List (Fin 29) := [2,5,8,12,15,22,24]
private noncomputable def pos46 := box322 :: pos44
private noncomputable def neg46 := box322 :: neg11
private noncomputable def mask46 := fullMask 1 box322 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box322 ||| a) eq44
private noncomputable def box323 : List (Fin 29) := [1,6,13,19,20,23,27]
private noncomputable def box324 : List (Fin 29) := [1,7,13,17,19,23,27]
private noncomputable def box325 : List (Fin 29) := [3,6,11,14,18,21,26]
private noncomputable def box326 : List (Fin 29) := [4,7,9,14,18,20,26]
private noncomputable def box327 : List (Fin 29) := [3,7,11,14,18,19,27]
private noncomputable def box328 : List (Fin 29) := [4,6,9,13,19,20,27]
private noncomputable def box329 : List (Fin 29) := [3,6,9,17,19,20,27]
private noncomputable def box330 : List (Fin 29) := [3,5,10,14,19,20,28]
private noncomputable def box331 : List (Fin 29) := [1,9,10,18,20,23,27]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(58,box17),(203,box322),(116,box15),(29,box323),(29,box324),(58,box325),(29,box326),(145,box80),(29,box327),(58,box328),(29,box329),(29,box330),(29,box331)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box332 : List (Fin 29) := [4,6,7,10,14,20,23]
private noncomputable def pos48 := box332 :: pos46
private noncomputable def neg48 := box332 :: neg11
private noncomputable def mask48 := fullMask 1 box332 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box332 ||| a) eq46
private noncomputable def box333 : List (Fin 29) := [2,5,12,16,21,23,26]
private noncomputable def box334 : List (Fin 29) := [2,5,13,15,19,22,27]
private noncomputable def box335 : List (Fin 29) := [1,5,12,17,22,24,27]
private noncomputable def box336 : List (Fin 29) := [1,5,11,18,22,24,27]
private noncomputable def box337 : List (Fin 29) := [2,8,12,13,18,21,27]
private noncomputable def box338 : List (Fin 29) := [2,8,11,13,18,24,26]
private noncomputable def box339 : List (Fin 29) := [2,8,11,16,17,22,26]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(203,box17),(232,box332),(29,box333),(29,box334),(29,box335),(87,box336),(58,box337),(29,box338),(87,box80),(58,box339)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box340 : List (Fin 29) := [1,8,11,13,16,20,24]
private noncomputable def pos50 := box340 :: pos48
private noncomputable def neg50 := box340 :: neg11
private noncomputable def mask50 := fullMask 1 box340 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box340 ||| a) eq48
private noncomputable def box341 : List (Fin 29) := [2,5,14,17,18,21,27]
private noncomputable def box342 : List (Fin 29) := [3,7,9,12,18,21,27]
private noncomputable def box343 : List (Fin 29) := [3,6,10,14,18,21,26]
private noncomputable def box344 : List (Fin 29) := [2,6,10,15,19,23,26]
private noncomputable def box345 : List (Fin 29) := [5,7,13,14,18,21,23]
private noncomputable def box346 : List (Fin 29) := [2,5,10,17,19,22,27]
private noncomputable def box347 : List (Fin 29) := [2,5,12,16,17,23,27]
private noncomputable def box348 : List (Fin 29) := [4,5,9,14,19,21,27]
private noncomputable def box349 : List (Fin 29) := [3,6,9,15,17,23,26]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(29,box341),(58,box17),(29,box342),(203,box340),(145,box15),(58,box343),(87,box344),(29,box345),(58,box346),(29,box347),(58,box348),(58,box349)] [] 203
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box350 : List (Fin 29) := [1,2,4,11,19,26,28]
private noncomputable def pos52 := box350 :: pos50
private noncomputable def neg52 := box350 :: neg11
private noncomputable def mask52 := fullMask 1 box350 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box350 ||| a) eq50
private noncomputable def box351 : List (Fin 29) := [3,6,8,15,18,21,27]
private noncomputable def box352 : List (Fin 29) := [5,7,9,14,20,21,24]
private noncomputable def box353 : List (Fin 29) := [6,9,12,14,15,20,24]
private noncomputable def box354 : List (Fin 29) := [3,6,8,12,18,23,27]
private noncomputable def box355 : List (Fin 29) := [5,8,12,14,15,22,24]
private noncomputable def box356 : List (Fin 29) := [5,7,12,15,18,20,23]
private noncomputable def box357 : List (Fin 29) := [3,7,9,13,15,23,27]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(203,box350),(203,box80),(29,box351),(145,box352),(29,box353),(145,box354),(29,box355),(29,box356),(29,box357)] [] 203
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box358 : List (Fin 29) := [1,4,7,13,20,22,27]
private noncomputable def pos54 := box358 :: pos52
private noncomputable def neg54 := box358 :: neg11
private noncomputable def mask54 := fullMask 1 box358 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box358 ||| a) eq52
private noncomputable def box359 : List (Fin 29) := [2,7,10,15,19,21,26]
private noncomputable def box360 : List (Fin 29) := [2,6,10,13,19,24,26]
private noncomputable def box361 : List (Fin 29) := [2,6,9,12,18,22,28]
private noncomputable def box362 : List (Fin 29) := [5,8,12,14,16,19,24]
private noncomputable def box363 : List (Fin 29) := [2,6,8,12,19,23,28]
private noncomputable def box364 : List (Fin 29) := [5,6,9,11,17,23,26]
private noncomputable def box365 : List (Fin 29) := [2,5,11,14,19,24,26]
private noncomputable def box366 : List (Fin 29) := [2,8,11,17,19,23,24]
private noncomputable def box367 : List (Fin 29) := [5,6,11,16,19,21,23]
private noncomputable def box368 : List (Fin 29) := [5,8,11,12,17,21,24]
private noncomputable def box369 : List (Fin 29) := [3,6,10,14,16,22,26]
private noncomputable def box370 : List (Fin 29) := [2,5,12,15,18,23,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(145,box17),(203,box358),(29,box359),(29,box360),(87,box80),(29,box361),(29,box362),(29,box363),(29,box364),(29,box365),(29,box366),(29,box367),(87,box368),(58,box369),(29,box370)] [(29,box7)] 203
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box371 : List (Fin 29) := [1,7,10,12,15,19,27]
private noncomputable def pos56 := box371 :: pos54
private noncomputable def neg56 := box371 :: neg11
private noncomputable def mask56 : Nat := unionDigits% 29 1 1 mask40 [2,4,6,10,13,20,27] [1,3,6,11,15,22,28] [2,5,8,12,15,22,24] [4,6,7,10,14,20,23] [1,8,11,13,16,20,24] [1,2,4,11,19,26,28] [1,4,7,13,20,22,27] [1,7,10,12,15,19,27]
private theorem cached56 : fullMask 1 box371 ||| mask54 = mask56 := by decide +kernel
private theorem eq56 : fullUnion 1 pos56 = mask56 := (congrArg (fun a => fullMask 1 box371 ||| a) eq54).trans cached56
private noncomputable def box372 : List (Fin 29) := [2,4,11,17,20,23,26]
private noncomputable def box373 : List (Fin 29) := [3,6,13,14,18,22,24]
private noncomputable def box374 : List (Fin 29) := [2,6,11,13,20,22,26]
private noncomputable def box375 : List (Fin 29) := [2,5,8,15,17,23,28]
private noncomputable def box376 : List (Fin 29) := [2,5,9,13,17,23,28]
private noncomputable def box377 : List (Fin 29) := [2,5,8,14,17,24,28]
private noncomputable def box378 : List (Fin 29) := [4,5,9,14,17,22,26]
private noncomputable def box379 : List (Fin 29) := [3,5,8,14,20,23,26]
private noncomputable def box380 : List (Fin 29) := [4,6,9,17,19,21,24]
private noncomputable def box381 : List (Fin 29) := [2,5,9,16,21,23,26]
private noncomputable def box382 : List (Fin 29) := [2,6,8,16,19,24,26]
private noncomputable def box383 : List (Fin 29) := [2,6,13,18,19,23,24]
private noncomputable def box384 : List (Fin 29) := [4,6,11,14,18,21,24]
private noncomputable def box385 : List (Fin 29) := [2,4,13,18,20,22,26]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(58,box372),(319,box17),(348,box373),(116,box374),(290,box80),(1015,box371),(116,box375),(58,box376),(116,box377),(58,box378),(406,box15),(348,box379),(261,box380),(319,box381),(29,box382),(116,box383),(145,box384),(87,box385)] [] 1015
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box386 : List (Fin 29) := [3,8,9,13,16,18,23]
private noncomputable def pos58 := box386 :: pos56
private noncomputable def neg58 := box386 :: neg11
private noncomputable def mask58 := fullMask 1 box386 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box386 ||| a) eq56
private noncomputable def box387 : List (Fin 29) := [2,5,11,17,19,21,26]
private noncomputable def box388 : List (Fin 29) := [2,6,10,14,18,22,26]
private noncomputable def box389 : List (Fin 29) := [1,5,12,15,20,24,27]
private noncomputable def box390 : List (Fin 29) := [4,6,8,14,17,21,26]
private noncomputable def box391 : List (Fin 29) := [2,6,10,13,19,21,27]
private noncomputable def box392 : List (Fin 29) := [1,6,12,15,21,24,26]
private noncomputable def box393 : List (Fin 29) := [1,6,10,16,17,23,28]
private noncomputable def box394 : List (Fin 29) := [2,7,12,14,19,20,26]
private noncomputable def box395 : List (Fin 29) := [4,7,10,14,17,20,24]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(29,box17),(174,box386),(145,box15),(58,box387),(58,box388),(145,box389),(29,box80),(29,box390),(58,box391),(29,box392),(29,box393),(29,box394),(29,box395)] [] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box396 : List (Fin 29) := [2,5,8,13,17,22,27]
private noncomputable def pos60 := box396 :: pos58
private noncomputable def neg60 := box396 :: neg11
private noncomputable def mask60 := fullMask 1 box396 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box396 ||| a) eq58
private noncomputable def box397 : List (Fin 29) := [1,5,10,14,18,23,28]
private noncomputable def box398 : List (Fin 29) := [5,6,11,14,16,20,24]
private noncomputable def box399 : List (Fin 29) := [4,6,10,14,18,20,24]
private noncomputable def box400 : List (Fin 29) := [4,6,9,14,18,21,24]
private noncomputable def box401 : List (Fin 29) := [1,4,11,18,20,23,27]
private noncomputable def box402 : List (Fin 29) := [2,5,9,14,19,23,26]
private noncomputable def box403 : List (Fin 29) := [2,7,8,14,19,21,27]
private noncomputable def box404 : List (Fin 29) := [1,6,12,16,19,23,26]
private noncomputable def box405 : List (Fin 29) := [1,7,9,15,21,24,26]
private noncomputable def box406 : List (Fin 29) := [1,6,12,14,20,24,26]
private noncomputable def box407 : List (Fin 29) := [1,6,12,15,20,23,26]
private noncomputable def box408 : List (Fin 29) := [3,7,10,13,20,21,24]
private noncomputable def box409 : List (Fin 29) := [3,5,11,15,20,21,24]
private noncomputable def box410 : List (Fin 29) := [3,5,8,12,19,23,26]
private noncomputable def box411 : List (Fin 29) := [1,7,12,14,19,20,28]
private noncomputable def box412 : List (Fin 29) := [1,7,11,15,17,23,27]
private noncomputable def box413 : List (Fin 29) := [2,9,12,15,19,21,23]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(87,box397),(754,box80),(116,box398),(174,box399),(348,box400),(145,box401),(203,box402),(551,box15),(464,box17),(58,box403),(812,box396),(348,box404),(58,box405),(116,box406),(145,box407),(203,box408),(203,box409),(348,box410),(116,box411),(203,box412),(145,box413)] [(551,box7)] 1218
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box414 : List (Fin 29) := [1,6,12,13,15,21,28]
private noncomputable def box415 : List (Fin 29) := [1,9,11,12,19,23,25]
private noncomputable def box416 : List (Fin 29) := [2,6,7,16,18,24,25]
private noncomputable def box417 : List (Fin 29) := [2,4,5,12,17,26,28]
private noncomputable def box418 : List (Fin 29) := [1,4,5,17,22,23,28]
private noncomputable def box419 : List (Fin 29) := [3,4,5,15,17,23,28]
private noncomputable def box420 : List (Fin 29) := [8,9,10,11,16,19,21]
private noncomputable def box421 : List (Fin 29) := [5,8,9,11,17,21,22]
private noncomputable def box422 : List (Fin 29) := [7,8,10,11,15,19,22]
private noncomputable def box423 : List (Fin 29) := [7,9,10,11,14,20,22]
private noncomputable def box424 : List (Fin 29) := [0,10,14,17,18,24,25]
private noncomputable def box425 : List (Fin 29) := [0,11,14,16,18,24,25]
private noncomputable def box426 : List (Fin 29) := [3,5,11,12,14,22,26]
private noncomputable def box427 : List (Fin 29) := [3,5,8,14,19,23,24]
private noncomputable def box428 : List (Fin 29) := [2,4,8,13,21,23,27]
private noncomputable def box429 : List (Fin 29) := [4,6,9,12,13,19,27]
private noncomputable def box430 : List (Fin 29) := [2,4,7,17,19,23,26]
private noncomputable def box431 : List (Fin 29) := [2,4,6,16,20,23,27]
private noncomputable def box432 : List (Fin 29) := [1,4,8,17,20,23,27]
private noncomputable def box433 : List (Fin 29) := [2,4,9,12,19,23,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(13775,box414),(58,box415),(17429,box416),(1769,box417),(2494,box418),(3074,box419),(1160,box420),(1392,box421),(4263,box422),(12412,box423),(3683,box424),(2407,box425),(15428,box17),(15022,box80),(14848,box426),(3190,box427),(6322,box428),(1421,box429),(2436,box430),(3915,box431),(20213,box432),(4669,box433)] [] 36540
private theorem checked62 : leaf62.checkCount tally 6 376740 mask60 pos60 neg11 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq60 checked62
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg11 := SignCertificate.splitExcludes box396 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg11 := SignCertificate.splitExcludes box386 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg11 := SignCertificate.splitExcludes box371 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg11 := SignCertificate.splitExcludes box358 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg11 := SignCertificate.splitExcludes box350 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg11 := SignCertificate.splitExcludes box340 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg11 := SignCertificate.splitExcludes box332 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg11 := SignCertificate.splitExcludes box322 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg11 := SignCertificate.splitExcludes box311 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg11 := SignCertificate.splitExcludes box299 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos14 neg11 := SignCertificate.splitExcludes box293 (by decide) ok42 ok41
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg11 := SignCertificate.splitExcludes box94 (by decide) ok40 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.splitExcludes box81 (by decide) ok14 ok13
private noncomputable def box434 : List (Fin 29) := [4,5,7,10,14,20,22]
private noncomputable def pos63 := box434 :: pos11
private noncomputable def neg63 := box434 :: neg0
private noncomputable def mask63 := fullMask 1 box434 ||| mask11
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box434 ||| a) eq11
private noncomputable def box435 : List (Fin 29) := [2,6,13,16,18,23,26]
private noncomputable def box436 : List (Fin 29) := [2,8,11,15,17,21,27]
private noncomputable def box437 : List (Fin 29) := [2,9,10,13,21,23,26]
private noncomputable def box438 : List (Fin 29) := [1,12,13,18,19,24,26]
private noncomputable def box439 : List (Fin 29) := [2,8,11,13,17,23,27]
private noncomputable def box440 : List (Fin 29) := [1,8,13,17,19,23,27]
private noncomputable def box441 : List (Fin 29) := [2,8,11,16,17,23,26]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(203,box17),(232,box434),(29,box435),(29,box436),(29,box437),(29,box297),(58,box438),(29,box439),(29,box440),(58,box441),(116,box16)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask11 pos11 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos11 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq11 checked64
private noncomputable def box442 : List (Fin 29) := [2,5,8,12,17,19,24]
private noncomputable def pos65 := box442 :: pos63
private noncomputable def neg65 := box442 :: neg0
private noncomputable def mask65 : Nat := unionDigits% 29 1 1 seedMask [1,4,7,10,14,17,27] [1,4,6,12,19,21,26] [1,5,8,15,18,20,24] [1,2,5,13,19,23,27] [1,5,8,11,14,22,26] [0,10,13,16,17,21,25] [4,5,7,10,14,20,22] [2,5,8,12,17,19,24]
private theorem cached65 : fullMask 1 box442 ||| mask63 = mask65 := by decide +kernel
private theorem eq65 : fullUnion 1 pos65 = mask65 := (congrArg (fun a => fullMask 1 box442 ||| a) eq63).trans cached65
private noncomputable def box443 : List (Fin 29) := [1,11,12,16,20,22,27]
private noncomputable def box444 : List (Fin 29) := [1,9,13,15,19,23,27]
private noncomputable def box445 : List (Fin 29) := [1,10,14,16,21,23,26]
private noncomputable def box446 : List (Fin 29) := [4,6,10,15,16,22,26]
private noncomputable def box447 : List (Fin 29) := [5,7,14,16,18,21,23]
private noncomputable def box448 : List (Fin 29) := [4,6,10,13,16,21,27]
private noncomputable def box449 : List (Fin 29) := [3,7,10,13,16,21,27]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(58,box17),(319,box442),(145,box15),(29,box443),(116,box444),(58,box445),(29,box446),(29,box447),(29,box448),(29,box449)] [] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box450 : List (Fin 29) := [1,7,9,13,17,20,24]
private noncomputable def pos67 := box450 :: pos65
private noncomputable def neg67 := box450 :: neg0
private noncomputable def mask67 := fullMask 1 box450 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box450 ||| a) eq65
private noncomputable def box451 : List (Fin 29) := [3,6,10,14,16,22,27]
private noncomputable def box452 : List (Fin 29) := [2,5,11,15,19,23,27]
private noncomputable def box453 : List (Fin 29) := [2,5,11,16,18,23,27]
private noncomputable def box454 : List (Fin 29) := [4,6,13,14,16,21,26]
private noncomputable def box455 : List (Fin 29) := [4,8,12,16,19,21,23]
private noncomputable def box456 : List (Fin 29) := [3,5,10,15,19,21,27]
private noncomputable def box457 : List (Fin 29) := [5,6,10,14,16,22,26]
private noncomputable def box458 : List (Fin 29) := [3,6,12,14,18,21,26]
private noncomputable def box459 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(58,box17),(232,box450),(29,box451),(29,box452),(87,box453),(145,box15),(29,box454),(29,box455),(58,box456),(29,box457),(58,box458),(58,box459)] [] 203
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box460 : List (Fin 29) := [2,4,7,10,12,16,27]
private noncomputable def pos69 := box460 :: pos67
private noncomputable def neg69 := box460 :: neg0
private noncomputable def mask69 := fullMask 1 box460 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box460 ||| a) eq67
private noncomputable def box461 : List (Fin 29) := [4,9,11,15,20,21,23]
private noncomputable def box462 : List (Fin 29) := [5,8,11,13,17,22,24]
private noncomputable def box463 : List (Fin 29) := [1,6,14,20,21,24,26]
private noncomputable def box464 : List (Fin 29) := [1,6,13,19,22,24,26]
private noncomputable def box465 : List (Fin 29) := [1,7,14,18,20,24,26]
private noncomputable def box466 : List (Fin 29) := [3,8,13,18,19,22,23]
private noncomputable def box467 : List (Fin 29) := [5,8,11,15,18,21,23]
private noncomputable def box468 : List (Fin 29) := [3,6,11,14,20,22,25]
private noncomputable def box469 : List (Fin 29) := [3,5,12,15,20,23,25]
private noncomputable def box470 : List (Fin 29) := [1,8,13,17,22,23,26]
private noncomputable def box471 : List (Fin 29) := [6,8,13,16,17,20,23]
private noncomputable def box472 : List (Fin 29) := [5,8,11,14,18,22,23]
private noncomputable def box473 : List (Fin 29) := [5,11,13,17,19,20,22]
private noncomputable def box474 : List (Fin 29) := [1,13,14,17,20,22,26]
private noncomputable def box475 : List (Fin 29) := [5,11,12,13,19,21,23]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(4263,box17),(203,box461),(609,box462),(4466,box460),(2610,box463),(1044,box464),(29,box465),(174,box16),(29,box15),(29,box466),(1276,box467),(87,box468),(87,box469),(493,box470),(551,box471),(1450,box472),(435,box473),(290,box474),(377,box475)] [] 4466
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box476 : List (Fin 29) := [3,5,10,12,15,18,21]
private noncomputable def pos71 := box476 :: pos69
private noncomputable def neg71 := box476 :: neg0
private noncomputable def mask71 := fullMask 1 box476 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box476 ||| a) eq69
private noncomputable def box477 : List (Fin 29) := [2,8,12,14,17,23,26]
private noncomputable def box478 : List (Fin 29) := [1,8,14,16,19,22,27]
private noncomputable def box479 : List (Fin 29) := [2,6,9,16,20,24,26]
private noncomputable def box480 : List (Fin 29) := [1,9,13,14,20,23,27]
private noncomputable def box481 : List (Fin 29) := [2,6,8,16,20,23,27]
private noncomputable def box482 : List (Fin 29) := [1,9,13,17,19,24,26]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(232,box476),(203,box15),(58,box477),(116,box478),(116,box479),(29,box480),(29,box481),(29,box16),(58,box482)] [(29,box7)] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box483 : List (Fin 29) := [1,3,8,15,18,21,26]
private noncomputable def pos73 := box483 :: pos71
private noncomputable def neg73 := box483 :: neg0
private noncomputable def mask73 := fullMask 1 box483 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box483 ||| a) eq71
private noncomputable def box484 : List (Fin 29) := [2,6,9,12,18,23,28]
private noncomputable def box485 : List (Fin 29) := [2,7,10,14,16,24,27]
private noncomputable def box486 : List (Fin 29) := [5,6,11,14,19,22,24]
private noncomputable def box487 : List (Fin 29) := [6,10,12,14,17,20,23]
private noncomputable def box488 : List (Fin 29) := [5,9,13,14,16,20,24]
private noncomputable def box489 : List (Fin 29) := [5,9,11,14,17,20,24]
private noncomputable def box490 : List (Fin 29) := [5,10,13,14,17,19,24]
private noncomputable def box491 : List (Fin 29) := [2,6,10,13,18,24,27]
private noncomputable def box492 : List (Fin 29) := [5,8,12,13,16,20,25]
private noncomputable def box493 : List (Fin 29) := [2,6,11,13,19,22,27]
private noncomputable def box494 : List (Fin 29) := [2,6,10,12,17,23,28]
private noncomputable def box495 : List (Fin 29) := [2,7,10,13,17,23,27]
private noncomputable def box496 : List (Fin 29) := [5,9,12,13,17,19,25]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(29,box484),(29,box485),(1131,box483),(58,box486),(174,box16),(667,box15),(261,box487),(203,box488),(87,box489),(174,box490),(87,box491),(87,box492),(87,box493),(116,box494),(145,box495),(58,box496)] [(29,box7)] 812
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box497 : List (Fin 29) := [2,8,10,13,16,18,21]
private noncomputable def pos75 := box497 :: pos73
private noncomputable def neg75 := box497 :: neg0
private noncomputable def mask75 := fullMask 1 box497 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box497 ||| a) eq73
private noncomputable def box498 : List (Fin 29) := [1,6,12,15,20,24,27]
private noncomputable def box499 : List (Fin 29) := [3,5,9,16,19,23,26]
private noncomputable def box500 : List (Fin 29) := [1,5,11,14,23,26,27]
private noncomputable def box501 : List (Fin 29) := [5,6,11,14,17,20,26]
private noncomputable def box502 : List (Fin 29) := [3,5,9,15,19,24,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(261,box497),(203,box15),(174,box498),(116,box499),(29,box500),(29,box501),(29,box502)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box503 : List (Fin 29) := [1,2,6,11,17,26,27]
private noncomputable def pos77 := box503 :: pos75
private noncomputable def neg77 := box503 :: neg0
private noncomputable def mask77 := fullMask 1 box503 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box503 ||| a) eq75
private noncomputable def box504 : List (Fin 29) := [7,9,12,14,20,21,22]
private noncomputable def box505 : List (Fin 29) := [6,8,13,15,19,21,22]
private noncomputable def box506 : List (Fin 29) := [5,6,12,13,20,22,24]
private noncomputable def box507 : List (Fin 29) := [5,7,11,15,19,21,23]
private noncomputable def box508 : List (Fin 29) := [5,7,13,16,19,20,23]
private noncomputable def box509 : List (Fin 29) := [4,7,13,15,20,21,23]
private noncomputable def box510 : List (Fin 29) := [4,10,12,14,16,21,24]
private noncomputable def box511 : List (Fin 29) := [4,8,12,13,18,21,24]
private noncomputable def box512 : List (Fin 29) := [3,7,10,16,20,22,24]
private noncomputable def box513 : List (Fin 29) := [5,8,13,14,19,20,23]
private noncomputable def box514 : List (Fin 29) := [5,8,10,14,19,22,23]
private noncomputable def box515 : List (Fin 29) := [4,8,10,15,18,21,24]
private noncomputable def box516 : List (Fin 29) := [5,8,10,15,20,21,23]
private noncomputable def box517 : List (Fin 29) := [4,9,13,14,16,21,24]
private noncomputable def box518 : List (Fin 29) := [5,9,12,13,16,21,24]
private noncomputable def box519 : List (Fin 29) := [8,9,12,15,19,20,22]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(2726,box17),(261,box504),(3654,box503),(116,box505),(29,box506),(928,box15),(116,box507),(1160,box508),(116,box509),(1044,box510),(1044,box511),(928,box512),(667,box513),(1247,box514),(87,box515),(348,box516),(435,box517),(87,box518),(145,box519)] [] 3654
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box520 : List (Fin 29) := [1,3,10,12,18,20,27]
private noncomputable def pos79 := box520 :: pos77
private noncomputable def neg79 := box520 :: neg0
private noncomputable def mask79 := fullMask 1 box520 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box520 ||| a) eq77
private noncomputable def box521 : List (Fin 29) := [5,6,9,16,19,22,24]
private noncomputable def box522 : List (Fin 29) := [2,8,13,14,16,23,26]
private noncomputable def box523 : List (Fin 29) := [5,8,11,14,17,22,23]
private noncomputable def box524 : List (Fin 29) := [5,7,9,15,19,21,24]
private noncomputable def box525 : List (Fin 29) := [2,8,13,16,17,21,26]
private noncomputable def box526 : List (Fin 29) := [2,6,9,17,19,23,26]
private noncomputable def box527 : List (Fin 29) := [5,8,12,14,16,20,24]
private noncomputable def box528 : List (Fin 29) := [6,8,11,14,16,20,24]
private noncomputable def box529 : List (Fin 29) := [2,6,13,15,17,23,26]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(58,box17),(203,box520),(145,box15),(29,box521),(29,box522),(29,box523),(58,box524),(29,box525),(58,box526),(87,box527),(29,box528),(87,box529)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box530 : List (Fin 29) := [2,5,8,12,14,21,26]
private noncomputable def pos81 := box530 :: pos79
private noncomputable def neg81 := box530 :: neg0
private noncomputable def mask81 : Nat := unionDigits% 29 1 1 mask65 [1,7,9,13,17,20,24] [2,4,7,10,12,16,27] [3,5,10,12,15,18,21] [1,3,8,15,18,21,26] [2,8,10,13,16,18,21] [1,2,6,11,17,26,27] [1,3,10,12,18,20,27] [2,5,8,12,14,21,26]
private theorem cached81 : fullMask 1 box530 ||| mask79 = mask81 := by decide +kernel
private theorem eq81 : fullUnion 1 pos81 = mask81 := (congrArg (fun a => fullMask 1 box530 ||| a) eq79).trans cached81
private noncomputable def box531 : List (Fin 29) := [4,7,10,13,19,22,24]
private noncomputable def box532 : List (Fin 29) := [4,8,12,16,17,21,23]
private noncomputable def box533 : List (Fin 29) := [1,7,11,16,19,23,27]
private noncomputable def box534 : List (Fin 29) := [1,6,11,16,19,24,27]
private noncomputable def box535 : List (Fin 29) := [1,6,11,17,20,23,27]
private noncomputable def box536 : List (Fin 29) := [3,7,12,16,17,22,24]
private noncomputable def box537 : List (Fin 29) := [4,7,12,14,16,22,24]
private noncomputable def box538 : List (Fin 29) := [4,7,13,15,17,20,24]
private noncomputable def box539 : List (Fin 29) := [1,6,11,15,19,22,28]
private noncomputable def box540 : List (Fin 29) := [1,9,10,15,20,23,27]
private noncomputable def box541 : List (Fin 29) := [4,9,10,15,16,20,25]
private noncomputable def box542 : List (Fin 29) := [4,6,10,15,19,22,24]
private noncomputable def box543 : List (Fin 29) := [6,10,12,16,17,20,22]
private noncomputable def box544 : List (Fin 29) := [6,10,11,16,18,20,22]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(783,box17),(464,box531),(87,box532),(812,box530),(29,box16),(174,box533),(58,box534),(522,box535),(29,box536),(29,box537),(116,box538),(29,box539),(29,box540),(29,box541),(87,box542),(58,box543),(29,box544)] [] 812
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box545 : List (Fin 29) := [5,7,10,11,13,16,21]
private noncomputable def pos83 := box545 :: pos81
private noncomputable def neg83 := box545 :: neg0
private noncomputable def mask83 := fullMask 1 box545 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box545 ||| a) eq81
private noncomputable def box546 : List (Fin 29) := [1,4,12,17,22,24,27]
private noncomputable def box547 : List (Fin 29) := [1,4,14,18,20,24,27]
private noncomputable def box548 : List (Fin 29) := [2,6,8,15,19,23,27]
private noncomputable def box549 : List (Fin 29) := [3,6,8,13,19,23,26]
private noncomputable def box550 : List (Fin 29) := [3,6,8,14,20,22,26]
private noncomputable def box551 : List (Fin 29) := [1,6,13,19,20,23,26]
private noncomputable def box552 : List (Fin 29) := [2,8,12,16,19,22,24]
private noncomputable def box553 : List (Fin 29) := [2,7,9,14,20,23,26]
private noncomputable def box554 : List (Fin 29) := [2,6,9,14,20,24,26]
private noncomputable def box555 : List (Fin 29) := [1,6,12,17,20,24,26]
private noncomputable def box556 : List (Fin 29) := [1,8,14,17,19,22,26]
private noncomputable def box557 : List (Fin 29) := [2,4,13,17,20,23,26]
private noncomputable def box558 : List (Fin 29) := [2,3,12,19,20,24,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(319,box17),(406,box545),(203,box546),(29,box547),(145,box548),(29,box549),(29,box550),(116,box551),(87,box15),(58,box552),(29,box553),(58,box554),(29,box555),(29,box556),(87,box557),(29,box558)] [] 406
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box559 : List (Fin 29) := [2,6,11,13,16,20,23]
private noncomputable def pos85 := box559 :: pos83
private noncomputable def neg85 := box559 :: neg0
private noncomputable def mask85 := fullMask 1 box559 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box559 ||| a) eq83
private noncomputable def box560 : List (Fin 29) := [1,5,14,17,21,24,26]
private noncomputable def box561 : List (Fin 29) := [1,5,15,17,21,22,27]
private noncomputable def box562 : List (Fin 29) := [4,5,8,14,19,21,27]
private noncomputable def box563 : List (Fin 29) := [1,8,9,15,19,24,27]
private noncomputable def box564 : List (Fin 29) := [1,8,12,13,18,24,27]
private noncomputable def box565 : List (Fin 29) := [1,8,10,17,19,22,27]
private noncomputable def box566 : List (Fin 29) := [5,8,10,12,14,22,26]
private noncomputable def box567 : List (Fin 29) := [4,7,10,13,15,21,26]
private noncomputable def box568 : List (Fin 29) := [5,7,9,12,18,21,25]
private noncomputable def box569 : List (Fin 29) := [4,5,9,12,18,24,26]
private noncomputable def box570 : List (Fin 29) := [3,5,7,13,19,24,27]
private noncomputable def box571 : List (Fin 29) := [1,7,10,17,20,24,26]
private noncomputable def box572 : List (Fin 29) := [3,5,10,12,19,24,26]
private noncomputable def box573 : List (Fin 29) := [3,5,8,14,19,24,26]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(58,box560),(29,box561),(261,box17),(464,box559),(87,box562),(29,box563),(29,box564),(203,box565),(145,box15),(29,box566),(87,box567),(29,box568),(87,box569),(29,box570),(58,box571),(29,box572),(29,box573)] [] 406
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box574 : List (Fin 29) := [1,4,8,11,16,24,27]
private noncomputable def pos87 := box574 :: pos85
private noncomputable def neg87 := box574 :: neg0
private noncomputable def mask87 := fullMask 1 box574 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box574 ||| a) eq85
private noncomputable def box575 : List (Fin 29) := [2,5,13,17,20,21,26]
private noncomputable def box576 : List (Fin 29) := [2,7,10,16,19,22,25]
private noncomputable def box577 : List (Fin 29) := [3,7,12,16,19,21,23]
private noncomputable def box578 : List (Fin 29) := [6,9,12,13,18,19,23]
private noncomputable def box579 : List (Fin 29) := [2,6,10,14,20,22,26]
private noncomputable def box580 : List (Fin 29) := [5,7,12,15,20,21,22]
private noncomputable def box581 : List (Fin 29) := [5,7,12,14,17,21,23]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(174,box17),(29,box15),(203,box574),(58,box575),(29,box576),(29,box577),(87,box578),(116,box579),(29,box580),(87,box581)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box582 : List (Fin 29) := [1,5,11,16,19,22,24]
private noncomputable def pos89 := box582 :: pos87
private noncomputable def neg89 := box582 :: neg0
private noncomputable def mask89 := fullMask 1 box582 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box582 ||| a) eq87
private noncomputable def box583 : List (Fin 29) := [3,7,9,13,15,21,27]
private noncomputable def box584 : List (Fin 29) := [2,8,12,14,17,21,26]
private noncomputable def box585 : List (Fin 29) := [2,7,10,14,19,20,27]
private noncomputable def box586 : List (Fin 29) := [6,8,10,14,17,20,23]
private noncomputable def box587 : List (Fin 29) := [2,8,10,12,16,23,27]
private noncomputable def box588 : List (Fin 29) := [2,6,9,14,17,23,27]
private noncomputable def box589 : List (Fin 29) := [2,6,8,13,19,23,27]
private noncomputable def box590 : List (Fin 29) := [4,6,9,13,17,20,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(87,box583),(87,box15),(116,box17),(87,box584),(203,box582),(29,box585),(29,box586),(29,box587),(29,box588),(29,box589),(29,box390),(87,box590)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box591 : List (Fin 29) := [3,6,12,13,16,19,24]
private noncomputable def pos91 := box591 :: pos89
private noncomputable def neg91 := box591 :: neg0
private noncomputable def mask91 := fullMask 1 box591 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box591 ||| a) eq89
private noncomputable def box592 : List (Fin 29) := [1,8,10,14,20,23,26]
private noncomputable def box593 : List (Fin 29) := [2,5,11,17,20,21,26]
private noncomputable def box594 : List (Fin 29) := [2,5,9,14,18,22,27]
private noncomputable def box595 : List (Fin 29) := [5,7,9,14,17,19,24]
private noncomputable def box596 : List (Fin 29) := [1,7,10,17,20,21,27]
private noncomputable def box597 : List (Fin 29) := [2,6,9,15,17,21,27]
private noncomputable def box598 : List (Fin 29) := [2,5,12,15,17,21,27]
private noncomputable def box599 : List (Fin 29) := [1,8,12,14,18,21,27]
private noncomputable def box600 : List (Fin 29) := [5,8,10,13,17,20,23]
private noncomputable def box601 : List (Fin 29) := [5,7,11,13,17,20,23]
private noncomputable def box602 : List (Fin 29) := [2,5,8,15,21,23,26]
private noncomputable def box603 : List (Fin 29) := [1,8,13,15,18,22,26]
private noncomputable def box604 : List (Fin 29) := [2,4,11,16,19,23,26]
private noncomputable def box605 : List (Fin 29) := [4,9,10,15,17,19,23]
private noncomputable def box606 : List (Fin 29) := [5,8,10,14,16,18,24]
private noncomputable def box607 : List (Fin 29) := [1,4,11,18,21,23,27]
private noncomputable def box608 : List (Fin 29) := [1,8,10,16,18,24,26]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(261,box15),(145,box17),(319,box591),(203,box592),(58,box593),(116,box594),(29,box595),(87,box596),(87,box597),(58,box598),(29,box599),(29,box600),(29,box601),(58,box602),(29,box603),(29,box604),(29,box605),(29,box606),(29,box607),(29,box608)] [] 406
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box609 : List (Fin 29) := [1,7,11,14,19,24,25]
private noncomputable def box610 : List (Fin 29) := [2,4,6,15,21,24,26]
private noncomputable def box611 : List (Fin 29) := [0,3,10,17,23,24,28]
private noncomputable def box612 : List (Fin 29) := [0,5,7,18,22,24,28]
private noncomputable def box613 : List (Fin 29) := [4,6,9,12,14,21,26]
private noncomputable def box614 : List (Fin 29) := [6,8,11,13,14,20,23]
private noncomputable def box615 : List (Fin 29) := [6,9,10,13,14,20,23]
private noncomputable def box616 : List (Fin 29) := [5,8,10,13,14,22,23]
private noncomputable def box617 : List (Fin 29) := [5,7,13,16,17,19,21]
private noncomputable def box618 : List (Fin 29) := [2,5,12,14,18,19,27]
private noncomputable def box619 : List (Fin 29) := [2,5,11,16,17,19,27]
private noncomputable def box620 : List (Fin 29) := [1,4,10,16,19,24,27]
private noncomputable def box621 : List (Fin 29) := [1,7,10,13,17,22,27]
private noncomputable def box622 : List (Fin 29) := [1,8,11,13,16,21,27]
private noncomputable def box623 : List (Fin 29) := [1,8,10,12,17,22,27]
private noncomputable def box624 : List (Fin 29) := [1,4,12,16,20,22,27]
private noncomputable def box625 : List (Fin 29) := [5,8,11,12,16,18,24]
private noncomputable def box626 : List (Fin 29) := [2,6,9,12,19,23,25]
private noncomputable def box627 : List (Fin 29) := [2,5,8,16,18,24,25]
private noncomputable def box628 : List (Fin 29) := [2,4,7,15,20,23,26]
private noncomputable def box629 : List (Fin 29) := [5,7,10,12,17,20,23]
private noncomputable def box630 : List (Fin 29) := [2,5,11,13,20,21,26]
private noncomputable def box631 : List (Fin 29) := [2,7,11,16,20,21,23]
private noncomputable def box632 : List (Fin 29) := [3,5,7,12,19,22,26]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(5713,box609),(4901,box610),(3857,box611),(4263,box612),(8207,box613),(5858,box614),(2117,box615),(58,box616),(3654,box617),(1189,box618),(4524,box619),(1740,box620),(9425,box621),(1131,box622),(58,box623),(5075,box624),(667,box625),(2059,box626),(2001,box627),(15022,box17),(3219,box628),(1624,box629),(899,box630),(4350,box631),(4263,box632)] [] 23142
private theorem checked93 : leaf93.checkCount tally 6 376740 mask91 pos91 neg0 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq91 checked93
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box591 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box582 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box574 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box559 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box545 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box530 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box520 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box503 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box497 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box483 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box476 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box460 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg0 := SignCertificate.splitExcludes box450 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg0 := SignCertificate.splitExcludes box442 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box434 (by decide) ok65 ok64
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box80 (by decide) ok63 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box68 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box51 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box40 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box33 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box18 (by decide) ok3 ok2
private noncomputable def box633 : List (Fin 29) := [1,3,8,12,15,19,27]
private noncomputable def pos94 := box633 :: pos0
private noncomputable def neg94 := box633 :: seedNeg
private noncomputable def mask94 := fullMask 1 box633 ||| mask0
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box633 ||| a) eq0
private noncomputable def box634 : List (Fin 29) := [5,10,13,15,18,21,23]
private noncomputable def box635 : List (Fin 29) := [2,10,14,16,17,21,26]
private noncomputable def box636 : List (Fin 29) := [2,9,12,16,18,21,26]
private noncomputable def box637 : List (Fin 29) := [2,6,10,16,21,23,26]
private noncomputable def box638 : List (Fin 29) := [5,9,10,14,20,21,24]
private noncomputable def box639 : List (Fin 29) := [2,6,14,16,18,23,26]
private noncomputable def box640 : List (Fin 29) := [2,6,13,17,18,23,26]
private noncomputable def box641 : List (Fin 29) := [5,6,10,15,18,22,25]
private noncomputable def box642 : List (Fin 29) := [7,9,11,16,17,20,24]
private noncomputable def box643 : List (Fin 29) := [4,9,13,16,18,20,24]
private noncomputable def box644 : List (Fin 29) := [5,9,13,15,17,20,24]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(783,box15),(116,box634),(812,box633),(87,box635),(29,box636),(87,box637),(493,box638),(145,box639),(464,box640),(29,box641),(29,box642),(29,box643),(29,box16),(232,box644)] [] 812
private theorem checked95 : leaf95.checkCount tally 6 376740 mask0 pos0 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos0 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq0 checked95
private noncomputable def box645 : List (Fin 29) := [2,4,7,11,15,21,23]
private noncomputable def pos96 := box645 :: pos94
private noncomputable def neg96 := box645 :: seedNeg
private noncomputable def mask96 := fullMask 1 box645 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box645 ||| a) eq94
private noncomputable def box646 : List (Fin 29) := [1,9,10,15,17,26,28]
private noncomputable def box647 : List (Fin 29) := [1,9,10,14,19,24,28]
private noncomputable def box648 : List (Fin 29) := [4,9,11,14,18,19,26]
private noncomputable def box649 : List (Fin 29) := [1,10,14,17,18,21,28]
private noncomputable def box650 : List (Fin 29) := [1,9,16,18,19,23,26]
private noncomputable def box651 : List (Fin 29) := [3,8,10,14,18,19,28]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(377,box645),(203,box16),(29,box646),(116,box647),(29,box648),(29,box649),(29,box650),(29,box651)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box652 : List (Fin 29) := [1,3,9,13,17,21,26]
private noncomputable def pos98 := box652 :: pos96
private noncomputable def neg98 := box652 :: seedNeg
private noncomputable def mask98 := fullMask 1 box652 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box652 ||| a) eq96
private noncomputable def box653 : List (Fin 29) := [6,10,12,15,18,20,23]
private noncomputable def box654 : List (Fin 29) := [5,6,12,16,19,20,25]
private noncomputable def box655 : List (Fin 29) := [2,8,12,15,19,20,27]
private noncomputable def box656 : List (Fin 29) := [2,7,14,16,19,20,27]
private noncomputable def box657 : List (Fin 29) := [6,8,15,16,18,19,24]
private noncomputable def box658 : List (Fin 29) := [5,8,12,14,16,23,24]
private noncomputable def box659 : List (Fin 29) := [2,6,8,14,20,23,28]
private noncomputable def box660 : List (Fin 29) := [4,8,13,15,19,20,24]
private noncomputable def box661 : List (Fin 29) := [5,8,11,15,19,20,24]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(377,box15),(116,box653),(29,box654),(696,box652),(58,box655),(29,box656),(87,box16),(145,box657),(116,box658),(29,box659),(29,box660),(29,box661)] [(58,box7)] 406
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box662 : List (Fin 29) := [1,5,9,14,18,20,24]
private noncomputable def pos100 := box662 :: pos98
private noncomputable def neg100 := box662 :: seedNeg
private noncomputable def mask100 := fullMask 1 box662 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box662 ||| a) eq98
private noncomputable def box663 : List (Fin 29) := [6,8,14,15,17,21,23]
private noncomputable def box664 : List (Fin 29) := [3,7,12,13,16,23,26]
private noncomputable def box665 : List (Fin 29) := [3,7,13,16,17,19,27]
private noncomputable def box666 : List (Fin 29) := [2,9,12,13,16,23,27]
private noncomputable def box667 : List (Fin 29) := [3,6,12,16,17,20,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(203,box15),(348,box662),(29,box663),(87,box664),(58,box665),(58,box666),(58,box667)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box668 : List (Fin 29) := [1,5,6,10,16,20,27]
private noncomputable def pos102 := box668 :: pos100
private noncomputable def neg102 := box668 :: seedNeg
private noncomputable def mask102 := fullMask 1 box668 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box668 ||| a) eq100
private noncomputable def box669 : List (Fin 29) := [8,11,14,15,17,19,23]
private noncomputable def box670 : List (Fin 29) := [3,9,11,17,18,19,26]
private noncomputable def box671 : List (Fin 29) := [3,9,13,15,18,21,24]
private noncomputable def box672 : List (Fin 29) := [2,12,16,17,18,23,24]
private noncomputable def box673 : List (Fin 29) := [2,7,11,14,19,23,26]
private noncomputable def box674 : List (Fin 29) := [2,8,11,16,19,21,26]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(203,box15),(29,box669),(203,box668),(29,box670),(174,box671),(29,box672),(58,box477),(87,box673),(29,box674)] [] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box675 : List (Fin 29) := [2,6,10,12,14,19,21]
private noncomputable def pos104 := box675 :: pos102
private noncomputable def neg104 := box675 :: seedNeg
private noncomputable def mask104 := fullMask 1 box675 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box675 ||| a) eq102
private noncomputable def box676 : List (Fin 29) := [5,8,12,15,17,18,26]
private noncomputable def box677 : List (Fin 29) := [1,5,11,17,22,26,27]
private noncomputable def box678 : List (Fin 29) := [3,5,9,16,20,23,26]
private noncomputable def box679 : List (Fin 29) := [1,8,14,17,18,23,27]
private noncomputable def box680 : List (Fin 29) := [1,9,12,16,18,24,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(203,box15),(261,box675),(29,box676),(29,box677),(145,box678),(116,box679),(58,box680)] [] 203
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box681 : List (Fin 29) := [1,8,10,13,16,19,23]
private noncomputable def pos106 := box681 :: pos104
private noncomputable def neg106 := box681 :: seedNeg
private noncomputable def mask106 : Nat := unionDigits% 29 1 1 seedMask [0,3,9,15,18,25,28] [1,3,8,12,15,19,27] [2,4,7,11,15,21,23] [1,3,9,13,17,21,26] [1,5,9,14,18,20,24] [1,5,6,10,16,20,27] [2,6,10,12,14,19,21] [1,8,10,13,16,19,23]
private theorem cached106 : fullMask 1 box681 ||| mask104 = mask106 := by decide +kernel
private theorem eq106 : fullUnion 1 pos106 = mask106 := (congrArg (fun a => fullMask 1 box681 ||| a) eq104).trans cached106
private noncomputable def box682 : List (Fin 29) := [3,5,10,15,20,21,27]
private noncomputable def box683 : List (Fin 29) := [3,5,9,14,19,21,28]
private noncomputable def box684 : List (Fin 29) := [2,10,14,15,19,20,26]
private noncomputable def box685 : List (Fin 29) := [5,6,9,12,17,24,26]
private noncomputable def box686 : List (Fin 29) := [4,5,7,15,19,24,27]
private noncomputable def box687 : List (Fin 29) := [2,5,13,14,18,24,27]
private noncomputable def box688 : List (Fin 29) := [3,6,9,14,17,22,27]
private noncomputable def box689 : List (Fin 29) := [3,5,9,15,17,24,27]
private noncomputable def box690 : List (Fin 29) := [3,6,14,17,18,20,26]
private noncomputable def box691 : List (Fin 29) := [3,6,10,15,17,21,27]
private noncomputable def box692 : List (Fin 29) := [3,6,9,15,18,21,27]
private noncomputable def box693 : List (Fin 29) := [2,5,12,15,21,24,26]
private noncomputable def box694 : List (Fin 29) := [2,5,12,17,19,24,26]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(8091,box15),(667,box682),(435,box683),(87,box684),(10672,box681),(667,box685),(232,box686),(1624,box687),(435,box688),(116,box689),(2175,box690),(290,box691),(4727,box692),(435,box16),(2407,box693),(2262,box694)] [] 8526
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box695 : List (Fin 29) := [1,3,6,10,16,23,27]
private noncomputable def pos108 := box695 :: pos106
private noncomputable def neg108 := box695 :: seedNeg
private noncomputable def mask108 := fullMask 1 box695 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box695 ||| a) eq106
private noncomputable def box696 : List (Fin 29) := [2,9,12,14,19,21,26]
private noncomputable def box697 : List (Fin 29) := [2,9,12,15,18,21,26]
private noncomputable def box698 : List (Fin 29) := [2,8,14,15,18,21,26]
private noncomputable def box699 : List (Fin 29) := [2,10,13,17,18,20,26]
private noncomputable def box700 : List (Fin 29) := [4,8,13,14,19,20,24]
private noncomputable def box701 : List (Fin 29) := [5,7,13,16,17,20,24]
private noncomputable def box702 : List (Fin 29) := [5,9,13,15,17,19,24]
private noncomputable def box703 : List (Fin 29) := [5,8,12,14,17,19,25]
private noncomputable def box704 : List (Fin 29) := [4,9,13,14,17,19,25]
private noncomputable def box705 : List (Fin 29) := [5,11,14,17,19,20,22]
private noncomputable def box706 : List (Fin 29) := [5,9,13,17,19,21,22]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(522,box15),(609,box695),(58,box696),(406,box697),(116,box698),(29,box699),(290,box700),(145,box701),(87,box702),(58,box703),(29,box704),(87,box16),(58,box705),(29,box706)] [] 609
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box707 : List (Fin 29) := [2,4,8,10,14,18,26]
private noncomputable def pos110 := box707 :: pos108
private noncomputable def neg110 := box707 :: seedNeg
private noncomputable def mask110 := fullMask 1 box707 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box707 ||| a) eq108
private noncomputable def box708 : List (Fin 29) := [1,6,13,18,19,22,28]
private noncomputable def box709 : List (Fin 29) := [1,6,15,16,18,23,28]
private noncomputable def box710 : List (Fin 29) := [5,8,12,13,16,22,24]
private noncomputable def box711 : List (Fin 29) := [1,9,14,17,22,24,25]
private noncomputable def box712 : List (Fin 29) := [1,9,15,17,21,24,25]
private noncomputable def box713 : List (Fin 29) := [3,9,13,17,20,21,23]
private noncomputable def box714 : List (Fin 29) := [3,10,13,17,19,21,23]
private noncomputable def box715 : List (Fin 29) := [1,7,12,16,17,24,28]
private noncomputable def box716 : List (Fin 29) := [3,7,12,15,19,22,24]
private noncomputable def box717 : List (Fin 29) := [6,7,13,16,17,22,23]
private noncomputable def box718 : List (Fin 29) := [1,7,12,16,20,23,27]
private noncomputable def box719 : List (Fin 29) := [1,6,11,16,20,23,28]
private noncomputable def box720 : List (Fin 29) := [1,5,13,17,20,23,28]
private noncomputable def box721 : List (Fin 29) := [3,6,11,16,19,21,25]
private noncomputable def box722 : List (Fin 29) := [1,6,12,15,20,23,28]
private noncomputable def box723 : List (Fin 29) := [1,6,13,16,20,22,28]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(609,box708),(87,box709),(2900,box15),(203,box710),(7163,box707),(290,box711),(1595,box712),(1305,box713),(1015,box714),(2378,box16),(232,box715),(580,box716),(551,box717),(1015,box718),(174,box719),(290,box720),(493,box721),(841,box722),(145,box723)] [] 5278
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box724 : List (Fin 29) := [0,9,12,18,19,22,23]
private noncomputable def pos112 := box724 :: pos110
private noncomputable def neg112 := box724 :: seedNeg
private noncomputable def mask112 := fullMask 1 box724 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box724 ||| a) eq110
private noncomputable def box725 : List (Fin 29) := [1,3,6,16,18,20,27]
private noncomputable def pos113 := box725 :: pos110
private noncomputable def neg113 := box725 :: neg112
private noncomputable def mask113 := fullMask 1 box725 ||| mask110
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box725 ||| a) eq110
private noncomputable def box726 : List (Fin 29) := [4,5,13,15,17,24,25]
private noncomputable def box727 : List (Fin 29) := [5,9,10,12,15,21,26]
private noncomputable def box728 : List (Fin 29) := [5,8,10,13,15,21,26]
private noncomputable def box729 : List (Fin 29) := [2,9,10,14,15,23,28]
private noncomputable def box730 : List (Fin 29) := [8,9,11,14,15,21,24]
private noncomputable def box731 : List (Fin 29) := [5,8,10,14,17,21,24]
private noncomputable def box732 : List (Fin 29) := [2,8,11,15,17,23,26]
private noncomputable def box733 : List (Fin 29) := [2,5,11,14,17,23,28]
private noncomputable def box734 : List (Fin 29) := [2,9,12,14,18,24,25]
private noncomputable def box735 : List (Fin 29) := [4,8,11,13,15,23,25]
private noncomputable def box736 : List (Fin 29) := [4,9,12,13,17,21,24]
private noncomputable def box737 : List (Fin 29) := [2,7,11,13,19,24,26]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(58,box459),(580,box15),(58,box726),(812,box725),(174,box727),(174,box728),(145,box729),(232,box724),(29,box730),(319,box731),(116,box732),(87,box733),(116,box734),(58,box735),(116,box736),(174,box737),(116,box477)] [] 812
private theorem checked114 : leaf114.checkCount tally 6 376740 mask110 pos110 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos110 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq110 checked114
private noncomputable def box738 : List (Fin 29) := [3,6,8,10,14,18,23]
private noncomputable def pos115 := box738 :: pos113
private noncomputable def neg115 := box738 :: neg112
private noncomputable def mask115 := fullMask 1 box738 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box738 ||| a) eq113
private noncomputable def box739 : List (Fin 29) := [1,5,13,16,20,26,27]
private noncomputable def box740 : List (Fin 29) := [2,8,13,17,19,21,25]
private noncomputable def box741 : List (Fin 29) := [2,9,13,15,17,21,26]
private noncomputable def box742 : List (Fin 29) := [2,5,12,16,20,23,26]
private noncomputable def box743 : List (Fin 29) := [2,5,11,15,17,25,27]
private noncomputable def box744 : List (Fin 29) := [1,5,12,16,19,24,28]
private noncomputable def box745 : List (Fin 29) := [1,5,11,16,20,24,28]
private noncomputable def box746 : List (Fin 29) := [2,7,12,15,17,21,27]
private noncomputable def box747 : List (Fin 29) := [1,4,16,17,21,26,27]
private noncomputable def box748 : List (Fin 29) := [1,4,13,15,21,25,28]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(116,box15),(232,box738),(87,box739),(87,box724),(29,box740),(58,box741),(29,box742),(29,box743),(29,box744),(29,box745),(58,box746),(29,box747),(29,box748)] [] 203
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box749 : List (Fin 29) := [0,10,11,13,16,21,27]
private noncomputable def pos117 := box749 :: pos115
private noncomputable def neg117 := box749 :: neg112
private noncomputable def mask117 := fullMask 1 box749 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box749 ||| a) eq115
private noncomputable def box750 : List (Fin 29) := [2,5,6,8,18,23,26]
private noncomputable def pos118 := box750 :: pos115
private noncomputable def neg118 := box750 :: neg117
private noncomputable def mask118 := fullMask 1 box750 ||| mask115
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box750 ||| a) eq115
private noncomputable def box751 : List (Fin 29) := [1,6,13,14,19,23,28]
private noncomputable def box752 : List (Fin 29) := [3,4,11,15,19,21,28]
private noncomputable def box753 : List (Fin 29) := [1,4,14,16,20,24,28]
private noncomputable def box754 : List (Fin 29) := [2,4,12,15,17,24,28]
private noncomputable def box755 : List (Fin 29) := [3,7,12,15,17,21,25]
private noncomputable def box756 : List (Fin 29) := [3,9,13,14,17,20,25]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(58,box751),(174,box15),(58,box752),(638,box749),(261,box724),(754,box750),(232,box753),(58,box754),(232,box755),(203,box756)] [(145,box7)] 609
private theorem checked119 : leaf119.checkCount tally 6 376740 mask115 pos115 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos115 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq115 checked119
private noncomputable def box757 : List (Fin 29) := [3,5,6,14,16,20,25]
private noncomputable def pos120 := box757 :: pos118
private noncomputable def neg120 := box757 :: neg117
private noncomputable def mask120 := fullMask 1 box757 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box757 ||| a) eq118
private noncomputable def box758 : List (Fin 29) := [2,7,10,14,18,24,26]
private noncomputable def box759 : List (Fin 29) := [2,6,10,14,19,24,26]
private noncomputable def box760 : List (Fin 29) := [2,4,8,15,20,24,28]
private noncomputable def box761 : List (Fin 29) := [2,7,8,13,17,24,28]
private noncomputable def box762 : List (Fin 29) := [2,6,9,15,17,24,27]
private noncomputable def box763 : List (Fin 29) := [1,8,13,15,19,24,26]
private noncomputable def box764 : List (Fin 29) := [2,8,9,13,18,23,27]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(116,box15),(232,box757),(145,box749),(145,box724),(29,box758),(29,box759),(58,box760),(29,box761),(29,box762),(29,box763),(29,box764)] [(29,box7)] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box765 : List (Fin 29) := [1,3,8,16,17,24,26]
private noncomputable def pos122 := box765 :: pos120
private noncomputable def neg122 := box765 :: neg117
private noncomputable def mask122 := fullMask 1 box765 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box765 ||| a) eq120
private noncomputable def box766 : List (Fin 29) := [2,5,10,14,19,23,27]
private noncomputable def box767 : List (Fin 29) := [7,9,13,14,15,21,23]
private noncomputable def box768 : List (Fin 29) := [5,9,13,14,15,20,24]
private noncomputable def box769 : List (Fin 29) := [2,5,12,13,19,21,28]
private noncomputable def box770 : List (Fin 29) := [4,6,9,13,15,20,28]
private noncomputable def box771 : List (Fin 29) := [2,6,13,15,19,21,26]
private noncomputable def box772 : List (Fin 29) := [5,6,12,14,17,20,25]
private noncomputable def box773 : List (Fin 29) := [5,6,10,13,18,21,25]
private noncomputable def box774 : List (Fin 29) := [2,5,14,15,19,21,27]
private noncomputable def box775 : List (Fin 29) := [4,6,9,12,15,23,27]
private noncomputable def box776 : List (Fin 29) := [5,7,10,12,14,21,27]
private noncomputable def box777 : List (Fin 29) := [5,7,12,15,17,21,23]
private noncomputable def box778 : List (Fin 29) := [4,7,9,14,18,21,25]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(1363,box766),(1392,box15),(116,box767),(116,box768),(2436,box765),(696,box749),(1160,box724),(203,box769),(841,box770),(812,box771),(319,box772),(435,box773),(58,box774),(29,box775),(290,box776),(464,box777),(174,box778)] [(812,box7)] 2436
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box779 : List (Fin 29) := [3,6,8,9,17,20,24]
private noncomputable def pos124 := box779 :: pos122
private noncomputable def neg124 := box779 :: neg117
private noncomputable def mask124 : Nat := unionDigits% 29 1 1 mask106 [1,3,6,10,16,23,27] [2,4,8,10,14,18,26] [1,3,6,16,18,20,27] [3,6,8,10,14,18,23] [2,5,6,8,18,23,26] [3,5,6,14,16,20,25] [1,3,8,16,17,24,26] [3,6,8,9,17,20,24]
private theorem cached124 : fullMask 1 box779 ||| mask122 = mask124 := by decide +kernel
private theorem eq124 : fullUnion 1 pos124 = mask124 := (congrArg (fun a => fullMask 1 box779 ||| a) eq122).trans cached124
private noncomputable def box780 : List (Fin 29) := [1,6,9,15,18,25,28]
private noncomputable def box781 : List (Fin 29) := [5,7,12,13,15,19,26]
private noncomputable def box782 : List (Fin 29) := [2,5,10,15,19,25,26]
private noncomputable def box783 : List (Fin 29) := [2,5,14,16,18,23,26]
private noncomputable def box784 : List (Fin 29) := [2,3,11,14,19,26,28]
private noncomputable def box785 : List (Fin 29) := [2,5,12,14,15,24,28]
private noncomputable def box786 : List (Fin 29) := [2,5,12,15,19,21,27]
private noncomputable def box787 : List (Fin 29) := [2,5,11,15,19,20,28]
private noncomputable def box788 : List (Fin 29) := [2,4,13,15,18,24,27]
private noncomputable def box789 : List (Fin 29) := [2,7,11,15,18,21,26]
private noncomputable def box790 : List (Fin 29) := [4,8,11,14,15,19,26]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(29,box780),(986,box779),(754,box749),(348,box724),(899,box15),(87,box781),(203,box782),(435,box783),(29,box784),(29,box785),(232,box786),(29,box787),(29,box788),(29,box789),(87,box790)] [] 1015
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box791 : List (Fin 29) := [1,5,14,15,17,21,24]
private noncomputable def pos126 := box791 :: pos124
private noncomputable def neg126 := box791 :: neg117
private noncomputable def mask126 := fullMask 1 box791 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box791 ||| a) eq124
private noncomputable def box792 : List (Fin 29) := [3,7,10,13,16,20,27]
private noncomputable def box793 : List (Fin 29) := [3,7,8,13,18,20,28]
private noncomputable def box794 : List (Fin 29) := [3,8,9,13,17,20,27]
private noncomputable def box795 : List (Fin 29) := [3,6,8,13,20,23,26]
private noncomputable def box796 : List (Fin 29) := [3,8,12,13,16,20,26]
private noncomputable def box797 : List (Fin 29) := [5,7,10,12,17,19,26]
private noncomputable def box798 : List (Fin 29) := [2,8,9,13,18,25,26]
private noncomputable def box799 : List (Fin 29) := [4,9,10,12,17,19,26]
private noncomputable def box800 : List (Fin 29) := [2,6,9,16,19,23,26]
private noncomputable def box801 : List (Fin 29) := [2,6,10,13,19,20,28]
private noncomputable def box802 : List (Fin 29) := [2,4,12,17,18,23,27]
private noncomputable def box803 : List (Fin 29) := [2,5,10,18,19,23,26]
private noncomputable def box804 : List (Fin 29) := [2,5,10,12,18,26,27]
private noncomputable def box805 : List (Fin 29) := [3,5,10,13,19,21,27]
private noncomputable def box806 : List (Fin 29) := [3,5,12,13,18,23,26]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(3538,box791),(986,box724),(2726,box15),(928,box749),(377,box792),(290,box793),(667,box794),(1450,box795),(232,box796),(232,box797),(232,box798),(232,box799),(1131,box800),(232,box801),(290,box802),(261,box803),(812,box804),(174,box805),(58,box806)] [(1392,box7)] 3248
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box807 : List (Fin 29) := [1,5,8,13,20,23,26]
private noncomputable def pos128 := box807 :: pos126
private noncomputable def neg128 := box807 :: neg117
private noncomputable def mask128 := fullMask 1 box807 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box807 ||| a) eq126
private noncomputable def box808 : List (Fin 29) := [2,4,11,16,17,22,28]
private noncomputable def box809 : List (Fin 29) := [4,6,9,14,17,22,25]
private noncomputable def box810 : List (Fin 29) := [2,6,10,16,19,23,25]
private noncomputable def box811 : List (Fin 29) := [2,6,12,15,18,24,25]
private noncomputable def box812 : List (Fin 29) := [5,7,10,16,17,19,24]
private noncomputable def box813 : List (Fin 29) := [4,9,13,14,17,18,24]
private noncomputable def box814 : List (Fin 29) := [3,7,9,15,17,19,27]
private noncomputable def box815 : List (Fin 29) := [3,9,12,15,17,20,24]
private noncomputable def box816 : List (Fin 29) := [3,6,12,16,17,21,25]
private noncomputable def box817 : List (Fin 29) := [3,7,14,15,17,21,24]
private noncomputable def box818 : List (Fin 29) := [2,5,10,15,19,24,26]
private noncomputable def box819 : List (Fin 29) := [2,4,12,15,18,21,28]
private noncomputable def box820 : List (Fin 29) := [2,5,9,14,18,24,27]
private noncomputable def box821 : List (Fin 29) := [2,4,9,16,19,24,27]
private noncomputable def box822 : List (Fin 29) := [2,4,10,16,18,24,27]
private noncomputable def box823 : List (Fin 29) := [3,6,10,13,16,19,28]
private noncomputable def box824 : List (Fin 29) := [2,6,13,14,17,19,28]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(58,box808),(2639,box15),(1711,box724),(58,box809),(1276,box234),(1769,box749),(4466,box807),(377,box588),(29,box810),(435,box811),(377,box812),(203,box813),(696,box814),(232,box815),(1305,box816),(754,box817),(377,box818),(783,box819),(899,box820),(290,box821),(435,box822),(203,box823),(783,box824)] [(1653,box7)] 4466
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box825 : List (Fin 29) := [3,5,10,15,16,20,24]
private noncomputable def pos130 := box825 :: pos128
private noncomputable def neg130 := box825 :: neg117
private noncomputable def mask130 := fullMask 1 box825 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box825 ||| a) eq128
private noncomputable def box826 : List (Fin 29) := [4,6,9,14,17,19,26]
private noncomputable def box827 : List (Fin 29) := [2,6,9,14,18,21,27]
private noncomputable def box828 : List (Fin 29) := [1,6,12,13,17,23,28]
private noncomputable def box829 : List (Fin 29) := [1,8,13,14,18,24,26]
private noncomputable def box830 : List (Fin 29) := [1,8,12,14,18,25,26]
private noncomputable def box831 : List (Fin 29) := [2,8,12,15,17,19,26]
private noncomputable def box832 : List (Fin 29) := [1,8,12,17,20,21,26]
private noncomputable def box833 : List (Fin 29) := [1,7,13,17,19,22,26]
private noncomputable def box834 : List (Fin 29) := [3,5,9,14,17,21,27]
private noncomputable def box835 : List (Fin 29) := [2,8,11,13,17,21,26]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(29,box749),(58,box724),(174,box15),(174,box825),(58,box589),(29,box826),(87,box827),(29,box828),(29,box829),(29,box830),(29,box831),(29,box832),(29,box833),(29,box834),(29,box835)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box836 : List (Fin 29) := [5,9,10,13,15,19,20]
private noncomputable def pos132 := box836 :: pos130
private noncomputable def neg132 := box836 :: neg117
private noncomputable def mask132 := fullMask 1 box836 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box836 ||| a) eq130
private noncomputable def box837 : List (Fin 29) := [3,5,7,11,18,24,27]
private noncomputable def box838 : List (Fin 29) := [3,5,8,13,18,21,27]
private noncomputable def box839 : List (Fin 29) := [2,6,10,16,17,24,25]
private noncomputable def box840 : List (Fin 29) := [1,6,10,13,18,24,27]
private noncomputable def box841 : List (Fin 29) := [2,6,10,15,16,23,26]
private noncomputable def box842 : List (Fin 29) := [3,6,10,16,19,21,24]
private noncomputable def box843 : List (Fin 29) := [1,6,10,15,17,24,27]
private noncomputable def box844 : List (Fin 29) := [2,6,12,14,17,21,26]
private noncomputable def box845 : List (Fin 29) := [1,3,7,16,20,26,28]
private noncomputable def box846 : List (Fin 29) := [1,3,11,16,20,23,28]
private noncomputable def box847 : List (Fin 29) := [3,5,7,14,16,24,27]
private noncomputable def box848 : List (Fin 29) := [1,6,14,16,19,24,25]
private noncomputable def box849 : List (Fin 29) := [1,3,13,16,20,25,27]
private noncomputable def box850 : List (Fin 29) := [4,7,9,12,17,21,24]
private noncomputable def box851 : List (Fin 29) := [3,8,11,14,17,21,23]
private noncomputable def box852 : List (Fin 29) := [2,4,8,15,18,24,27]
private noncomputable def box853 : List (Fin 29) := [1,8,12,14,17,23,26]
private noncomputable def box854 : List (Fin 29) := [1,9,14,16,20,21,24]
private noncomputable def box855 : List (Fin 29) := [2,3,9,16,20,24,27]
private noncomputable def box856 : List (Fin 29) := [2,5,8,16,21,23,26]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(174,box724),(435,box15),(29,box837),(203,box838),(319,box836),(58,box839),(58,box840),(87,box841),(29,box842),(58,box843),(232,box844),(87,box845),(87,box846),(29,box847),(87,box848),(29,box849),(29,box850),(58,box851),(145,box852),(174,box853),(29,box854),(58,box855),(29,box856)] [] 609
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box857 : List (Fin 29) := [1,6,7,10,17,24,28]
private noncomputable def box858 : List (Fin 29) := [2,5,8,16,19,22,25]
private noncomputable def box859 : List (Fin 29) := [7,10,12,13,17,19,20]
private noncomputable def box860 : List (Fin 29) := [0,6,12,15,23,24,26]
private noncomputable def box861 : List (Fin 29) := [0,6,13,14,19,21,28]
private noncomputable def box862 : List (Fin 29) := [0,6,13,18,22,23,26]
private noncomputable def box863 : List (Fin 29) := [2,4,11,14,21,23,24]
private noncomputable def box864 : List (Fin 29) := [3,4,9,15,21,22,24]
private noncomputable def box865 : List (Fin 29) := [3,4,12,13,20,22,24]
private noncomputable def box866 : List (Fin 29) := [3,5,8,11,18,19,27]
private noncomputable def box867 : List (Fin 29) := [3,4,8,10,14,25,27]
private noncomputable def box868 : List (Fin 29) := [3,4,9,11,18,20,27]
private noncomputable def box869 : List (Fin 29) := [3,7,9,11,14,17,27]
private noncomputable def box870 : List (Fin 29) := [3,5,9,11,15,20,27]
private noncomputable def box871 : List (Fin 29) := [1,11,12,14,16,18,26]
private noncomputable def box872 : List (Fin 29) := [1,10,13,15,18,20,23]
private noncomputable def box873 : List (Fin 29) := [1,10,11,15,17,18,26]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(7946,box857),(7337,box858),(203,box859),(3683,box860),(522,box16),(6264,box861),(3741,box862),(6873,box863),(1856,box864),(493,box865),(1189,box866),(145,box867),(3016,box868),(3654,box869),(5684,box870),(348,box871),(3509,box872),(2407,box873)] [] 14210
private theorem checked134 : leaf134.checkCount tally 6 376740 mask132 pos132 neg117 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq132 checked134
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 neg117 := SignCertificate.splitExcludes box836 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 neg117 := SignCertificate.splitExcludes box825 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 neg117 := SignCertificate.splitExcludes box807 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 neg117 := SignCertificate.splitExcludes box791 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 neg117 := SignCertificate.splitExcludes box779 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 neg117 := SignCertificate.splitExcludes box765 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 neg117 := SignCertificate.splitExcludes box757 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.splitExcludes box750 (by decide) ok120 ok119
private noncomputable def box874 : List (Fin 29) := [3,5,8,11,13,18,25]
private noncomputable def pos135 := box874 :: pos117
private noncomputable def neg135 := box874 :: neg112
private noncomputable def mask135 := fullMask 1 box874 ||| mask117
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box874 ||| a) eq117
private noncomputable def box875 : List (Fin 29) := [2,8,10,15,19,21,26]
private noncomputable def box876 : List (Fin 29) := [2,7,14,16,17,21,26]
private noncomputable def box877 : List (Fin 29) := [1,6,11,15,20,24,27]
private noncomputable def box878 : List (Fin 29) := [1,7,10,16,21,23,27]
private noncomputable def box879 : List (Fin 29) := [2,4,10,16,21,23,27]
private noncomputable def box880 : List (Fin 29) := [2,4,10,15,17,24,28]
private noncomputable def box881 : List (Fin 29) := [2,6,10,14,17,23,27]
private noncomputable def box882 : List (Fin 29) := [1,6,9,15,20,24,28]
private noncomputable def box883 : List (Fin 29) := [2,4,13,15,21,24,26]
private noncomputable def box884 : List (Fin 29) := [1,4,10,15,20,26,28]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(87,box138),(116,box15),(464,box874),(87,box16),(203,box724),(29,box875),(145,box876),(29,box877),(145,box878),(29,box879),(145,box880),(29,box881),(116,box882),(29,box883),(29,box884)] [] 406
private theorem checked136 : leaf136.checkCount tally 6 376740 mask117 pos117 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos117 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq117 checked136
private noncomputable def box885 : List (Fin 29) := [1,2,5,14,20,26,27]
private noncomputable def pos137 := box885 :: pos135
private noncomputable def neg137 := box885 :: neg112
private noncomputable def mask137 := fullMask 1 box885 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box885 ||| a) eq135
private noncomputable def box886 : List (Fin 29) := [4,8,10,14,17,21,24]
private noncomputable def box887 : List (Fin 29) := [3,8,12,14,16,21,25]
private noncomputable def box888 : List (Fin 29) := [3,6,11,15,16,19,28]
private noncomputable def box889 : List (Fin 29) := [6,7,10,13,17,21,24]
private noncomputable def box890 : List (Fin 29) := [3,6,10,13,16,24,26]
private noncomputable def box891 : List (Fin 29) := [5,8,12,13,15,17,28]
private noncomputable def box892 : List (Fin 29) := [5,8,11,16,17,18,25]
private noncomputable def box893 : List (Fin 29) := [5,9,13,15,17,18,24]
private noncomputable def box894 : List (Fin 29) := [3,6,11,14,17,21,26]
private noncomputable def box895 : List (Fin 29) := [3,6,8,13,16,22,28]
private noncomputable def box896 : List (Fin 29) := [5,8,11,13,16,21,24]
private noncomputable def box897 : List (Fin 29) := [3,6,10,12,16,21,28]
private noncomputable def box898 : List (Fin 29) := [4,9,11,16,17,19,24]
private noncomputable def box899 : List (Fin 29) := [4,8,10,13,17,19,26]
private noncomputable def box900 : List (Fin 29) := [4,6,10,16,17,23,24]
private noncomputable def box901 : List (Fin 29) := [3,7,11,15,17,21,25]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(319,box15),(609,box885),(464,box724),(145,box886),(145,box887),(29,box888),(174,box889),(58,box890),(29,box891),(29,box892),(116,box893),(29,box894),(116,box895),(58,box896),(116,box897),(29,box898),(87,box899),(29,box900),(116,box901)] [(174,box7)] 609
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box902 : List (Fin 29) := [1,6,8,10,15,23,27]
private noncomputable def pos139 := box902 :: pos137
private noncomputable def neg139 := box902 :: neg112
private noncomputable def mask139 : Nat := unionDigits% 29 1 1 mask106 [1,3,6,10,16,23,27] [2,4,8,10,14,18,26] [1,3,6,16,18,20,27] [3,6,8,10,14,18,23] [0,10,11,13,16,21,27] [3,5,8,11,13,18,25] [1,2,5,14,20,26,27] [1,6,8,10,15,23,27]
private theorem cached139 : fullMask 1 box902 ||| mask137 = mask139 := by decide +kernel
private theorem eq139 : fullUnion 1 pos139 = mask139 := (congrArg (fun a => fullMask 1 box902 ||| a) eq137).trans cached139
private noncomputable def box903 : List (Fin 29) := [2,7,9,13,17,21,28]
private noncomputable def box904 : List (Fin 29) := [2,9,11,14,17,21,26]
private noncomputable def box905 : List (Fin 29) := [3,7,13,14,16,21,25]
private noncomputable def box906 : List (Fin 29) := [3,5,13,17,18,21,25]
private noncomputable def box907 : List (Fin 29) := [2,4,12,15,20,24,26]
private noncomputable def box908 : List (Fin 29) := [2,5,13,16,17,20,28]
private noncomputable def box909 : List (Fin 29) := [3,5,12,16,19,20,26]
private noncomputable def box910 : List (Fin 29) := [3,7,12,14,16,20,26]
private noncomputable def box911 : List (Fin 29) := [3,7,13,16,18,20,24]
private noncomputable def box912 : List (Fin 29) := [4,5,13,14,18,21,25]
private noncomputable def box913 : List (Fin 29) := [3,5,11,14,19,21,26]
private noncomputable def box914 : List (Fin 29) := [2,4,9,14,17,25,28]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(319,box724),(290,box15),(58,box903),(145,box904),(609,box902),(87,box905),(58,box906),(145,box907),(174,box908),(116,box909),(29,box910),(145,box911),(87,box912),(174,box913),(87,box914)] [] 609
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box915 : List (Fin 29) := [1,5,8,13,19,21,27]
private noncomputable def pos141 := box915 :: pos139
private noncomputable def neg141 := box915 :: neg112
private noncomputable def mask141 := fullMask 1 box915 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box915 ||| a) eq139
private noncomputable def box916 : List (Fin 29) := [3,11,14,16,17,18,25]
private noncomputable def box917 : List (Fin 29) := [3,6,8,14,17,24,26]
private noncomputable def box918 : List (Fin 29) := [3,5,11,15,17,21,26]
private noncomputable def box919 : List (Fin 29) := [3,10,13,14,17,18,26]
private noncomputable def box920 : List (Fin 29) := [3,6,12,13,18,20,26]
private noncomputable def box921 : List (Fin 29) := [2,6,10,14,17,24,26]
private noncomputable def box922 : List (Fin 29) := [2,9,12,15,16,23,25]
private noncomputable def box923 : List (Fin 29) := [4,6,12,15,17,20,24]
private noncomputable def box924 : List (Fin 29) := [3,7,10,15,16,20,26]
private noncomputable def box925 : List (Fin 29) := [3,5,13,16,18,23,24]
private noncomputable def box926 : List (Fin 29) := [5,6,9,13,16,18,28]
private noncomputable def box927 : List (Fin 29) := [4,8,14,16,17,18,24]
private noncomputable def box928 : List (Fin 29) := [2,5,9,13,16,24,28]
private noncomputable def box929 : List (Fin 29) := [3,6,12,14,17,21,25]
private noncomputable def box930 : List (Fin 29) := [3,6,15,16,17,21,24]
private noncomputable def box931 : List (Fin 29) := [2,4,12,15,16,23,28]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(609,box915),(377,box724),(435,box15),(58,box916),(58,box917),(116,box918),(58,box919),(29,box920),(377,box921),(87,box922),(29,box923),(174,box924),(29,box925),(29,box926),(29,box927),(29,box928),(29,box929),(58,box930),(116,box931)] [(203,box7)] 609
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box932 : List (Fin 29) := [1,2,8,17,21,24,27]
private noncomputable def pos143 := box932 :: pos141
private noncomputable def neg143 := box932 :: neg112
private noncomputable def mask143 := fullMask 1 box932 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box932 ||| a) eq141
private noncomputable def box933 : List (Fin 29) := [3,6,10,15,16,22,25]
private noncomputable def box934 : List (Fin 29) := [3,5,13,15,17,20,26]
private noncomputable def box935 : List (Fin 29) := [3,6,11,13,17,20,26]
private noncomputable def box936 : List (Fin 29) := [5,6,11,14,16,19,25]
private noncomputable def box937 : List (Fin 29) := [5,6,10,12,16,20,26]
private noncomputable def box938 : List (Fin 29) := [5,7,12,15,16,19,23]
private noncomputable def box939 : List (Fin 29) := [4,5,12,13,16,21,26]
private noncomputable def box940 : List (Fin 29) := [4,7,10,14,15,19,26]
private noncomputable def box941 : List (Fin 29) := [3,6,10,14,15,19,28]
private noncomputable def box942 : List (Fin 29) := [5,6,9,13,15,18,28]
private noncomputable def box943 : List (Fin 29) := [5,8,9,13,15,20,25]
private noncomputable def box944 : List (Fin 29) := [4,8,9,13,16,20,25]
private noncomputable def box945 : List (Fin 29) := [5,7,11,13,15,18,26]
private noncomputable def box946 : List (Fin 29) := [5,7,11,14,16,18,25]
private noncomputable def box947 : List (Fin 29) := [3,5,10,14,16,23,26]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(1363,box15),(87,box933),(87,box934),(580,box935),(1566,box724),(2436,box932),(435,box936),(261,box937),(145,box938),(493,box939),(261,box940),(1044,box941),(29,box942),(174,box943),(319,box944),(609,box945),(58,box946),(638,box947)] [(493,box7)] 2436
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box948 : List (Fin 29) := [2,3,9,14,19,21,27]
private noncomputable def pos145 := box948 :: pos143
private noncomputable def neg145 := box948 :: neg112
private noncomputable def mask145 := fullMask 1 box948 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box948 ||| a) eq143
private noncomputable def box949 : List (Fin 29) := [4,6,10,15,17,18,26]
private noncomputable def box950 : List (Fin 29) := [5,6,10,13,15,20,25]
private noncomputable def box951 : List (Fin 29) := [5,6,11,12,16,21,24]
private noncomputable def box952 : List (Fin 29) := [1,8,12,15,18,23,26]
private noncomputable def box953 : List (Fin 29) := [1,7,11,16,20,23,26]
private noncomputable def box954 : List (Fin 29) := [3,6,12,15,17,20,24]
private noncomputable def box955 : List (Fin 29) := [5,8,12,15,16,17,24]
private noncomputable def box956 : List (Fin 29) := [5,7,10,13,16,20,23]
private noncomputable def box957 : List (Fin 29) := [1,8,12,16,17,20,28]
private noncomputable def box958 : List (Fin 29) := [1,6,10,15,20,24,27]
private noncomputable def box959 : List (Fin 29) := [5,6,10,13,17,20,24]
private noncomputable def box960 : List (Fin 29) := [1,5,13,15,16,25,28]
private noncomputable def box961 : List (Fin 29) := [2,6,10,14,16,24,26]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(348,box15),(58,box724),(377,box948),(58,box949),(29,box950),(29,box951),(290,box952),(29,box953),(29,box954),(87,box955),(29,box956),(29,box957),(29,box958),(203,box959),(29,box960),(29,box961)] [] 406
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private noncomputable def box962 : List (Fin 29) := [1,9,13,14,17,21,27]
private noncomputable def box963 : List (Fin 29) := [1,9,12,15,17,23,25]
private noncomputable def box964 : List (Fin 29) := [2,4,6,14,19,24,28]
private noncomputable def box965 : List (Fin 29) := [5,9,10,14,16,19,21]
private noncomputable def box966 : List (Fin 29) := [5,8,10,14,17,19,21]
private noncomputable def box967 : List (Fin 29) := [3,5,13,15,17,20,24]
private noncomputable def box968 : List (Fin 29) := [2,5,12,14,17,21,27]
private noncomputable def box969 : List (Fin 29) := [2,5,14,15,18,21,25]
private noncomputable def box970 : List (Fin 29) := [2,5,11,13,15,24,27]
private noncomputable def box971 : List (Fin 29) := [2,5,12,15,17,20,27]
private noncomputable def box972 : List (Fin 29) := [1,8,10,16,18,23,26]
private noncomputable def box973 : List (Fin 29) := [1,6,9,16,20,23,27]
private noncomputable def box974 : List (Fin 29) := [1,6,10,17,18,23,27]
private noncomputable def box975 : List (Fin 29) := [1,6,10,14,19,24,27]
private noncomputable def box976 : List (Fin 29) := [3,7,9,13,15,20,26]
private noncomputable def box977 : List (Fin 29) := [3,6,8,12,16,21,27]
private noncomputable def box978 : List (Fin 29) := [3,6,10,12,15,21,26]
private noncomputable def box979 : List (Fin 29) := [3,6,8,13,17,21,26]
private noncomputable def box980 : List (Fin 29) := [3,8,9,13,16,21,24]
private noncomputable def box981 : List (Fin 29) := [2,8,13,16,17,19,24]
private noncomputable def box982 : List (Fin 29) := [2,8,11,13,18,20,25]
private noncomputable def box983 : List (Fin 29) := [2,5,9,11,19,24,27]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(290,box962),(174,box963),(2755,box964),(1566,box965),(145,box966),(3480,box724),(9222,box15),(3277,box967),(3045,box968),(986,box969),(87,box970),(2668,box971),(5684,box972),(1682,box973),(232,box974),(3190,box975),(2755,box976),(580,box977),(2030,box978),(1508,box979),(1827,box980),(638,box981),(1595,box982),(203,box983)] [] 11977
private theorem checked147 : leaf147.checkCount tally 6 376740 mask145 pos145 neg112 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos145 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq145 checked147
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg112 := SignCertificate.splitExcludes box948 (by decide) ok147 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg112 := SignCertificate.splitExcludes box932 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg112 := SignCertificate.splitExcludes box915 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg112 := SignCertificate.splitExcludes box902 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg112 := SignCertificate.splitExcludes box885 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos117 neg112 := SignCertificate.splitExcludes box874 (by decide) ok137 ok136
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg112 := SignCertificate.splitExcludes box749 (by decide) ok135 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg112 := SignCertificate.splitExcludes box738 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.splitExcludes box725 (by decide) ok115 ok114
private noncomputable def box984 : List (Fin 29) := [3,5,8,10,15,18,24]
private noncomputable def pos148 := box984 :: pos112
private noncomputable def neg148 := box984 :: seedNeg
private noncomputable def mask148 := fullMask 1 box984 ||| mask112
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box984 ||| a) eq112
private noncomputable def box985 : List (Fin 29) := [1,6,11,16,20,22,28]
private noncomputable def box986 : List (Fin 29) := [2,10,13,14,17,20,27]
private noncomputable def box987 : List (Fin 29) := [1,9,13,17,19,23,26]
private noncomputable def box988 : List (Fin 29) := [2,7,13,16,18,21,26]
private noncomputable def box989 : List (Fin 29) := [2,9,12,16,17,21,26]
private noncomputable def box990 : List (Fin 29) := [2,6,13,17,19,21,26]
private noncomputable def box991 : List (Fin 29) := [1,9,13,14,19,23,27]
private noncomputable def box992 : List (Fin 29) := [1,9,12,14,20,23,27]
private noncomputable def box993 : List (Fin 29) := [1,6,14,16,20,23,27]
private noncomputable def box994 : List (Fin 29) := [4,8,12,14,19,21,23]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(29,box985),(174,box15),(203,box984),(29,box986),(29,box16),(29,box987),(29,box988),(58,box989),(87,box990),(29,box991),(58,box992),(58,box993),(29,box994)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask112 pos112 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos112 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq112 checked149
private noncomputable def box995 : List (Fin 29) := [1,3,9,13,18,22,25]
private noncomputable def pos150 := box995 :: pos148
private noncomputable def neg150 := box995 :: seedNeg
private noncomputable def mask150 := fullMask 1 box995 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box995 ||| a) eq148
private noncomputable def box996 : List (Fin 29) := [2,6,7,14,23,24,27]
private noncomputable def box997 : List (Fin 29) := [3,5,8,14,19,21,28]
private noncomputable def box998 : List (Fin 29) := [2,8,10,15,17,21,27]
private noncomputable def box999 : List (Fin 29) := [2,10,12,15,16,19,28]
private noncomputable def box1000 : List (Fin 29) := [2,7,10,15,17,20,28]
private noncomputable def box1001 : List (Fin 29) := [5,6,12,17,18,20,24]
private noncomputable def box1002 : List (Fin 29) := [6,7,13,15,17,19,24]
private noncomputable def box1003 : List (Fin 29) := [5,8,10,12,15,21,26]
private noncomputable def box1004 : List (Fin 29) := [5,8,10,12,16,20,26]
private noncomputable def box1005 : List (Fin 29) := [5,7,12,14,16,21,24]
private noncomputable def box1006 : List (Fin 29) := [5,8,12,14,18,20,23]
private noncomputable def box1007 : List (Fin 29) := [5,8,11,14,17,20,24]
private noncomputable def box1008 : List (Fin 29) := [5,8,11,15,17,21,23]
private noncomputable def box1009 : List (Fin 29) := [2,6,11,15,16,21,28]
private noncomputable def box1010 : List (Fin 29) := [5,6,11,14,16,19,27]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(58,box996),(8352,box15),(18676,box995),(2320,box997),(6554,box998),(290,box999),(1508,box1000),(2407,box1001),(6264,box16),(2204,box1002),(319,box1003),(1885,box1004),(2291,box1005),(1160,box1006),(1392,box1007),(986,box1008),(2146,box1009),(1740,box1010)] [] 14616
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box1011 : List (Fin 29) := [1,5,12,15,18,20,24]
private noncomputable def pos152 := box1011 :: pos150
private noncomputable def neg152 := box1011 :: seedNeg
private noncomputable def mask152 := fullMask 1 box1011 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box1011 ||| a) eq150
private noncomputable def box1012 : List (Fin 29) := [2,7,10,14,16,23,27]
private noncomputable def box1013 : List (Fin 29) := [2,9,14,16,17,19,27]
private noncomputable def box1014 : List (Fin 29) := [3,7,9,14,16,21,27]
private noncomputable def box1015 : List (Fin 29) := [3,8,10,14,17,20,26]
private noncomputable def box1016 : List (Fin 29) := [7,9,12,14,17,19,23]
private noncomputable def box1017 : List (Fin 29) := [3,6,10,13,17,21,27]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(203,box15),(203,box1011),(29,box1012),(29,box1013),(58,box1014),(87,box800),(29,box1015),(58,box196),(29,box1016),(29,box894),(87,box1017)] [] 203
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1018 : List (Fin 29) := [1,6,9,13,14,19,27]
private noncomputable def pos154 := box1018 :: pos152
private noncomputable def neg154 := box1018 :: seedNeg
private noncomputable def mask154 := fullMask 1 box1018 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box1018 ||| a) eq152
private noncomputable def box1019 : List (Fin 29) := [3,8,16,17,18,21,23]
private noncomputable def box1020 : List (Fin 29) := [2,5,10,16,20,23,26]
private noncomputable def box1021 : List (Fin 29) := [2,5,12,16,18,24,26]
private noncomputable def box1022 : List (Fin 29) := [3,8,13,15,17,21,24]
private noncomputable def box1023 : List (Fin 29) := [3,7,12,16,18,21,24]
private noncomputable def box1024 : List (Fin 29) := [2,8,14,15,18,20,26]
private noncomputable def box1025 : List (Fin 29) := [3,9,12,15,17,21,24]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(203,box15),(203,box1018),(29,box1019),(145,box1020),(29,box152),(29,box1021),(29,box1022),(87,box1023),(29,box1024),(58,box1025)] [] 203
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1026 : List (Fin 29) := [2,5,12,13,16,18,24]
private noncomputable def pos156 := box1026 :: pos154
private noncomputable def neg156 := box1026 :: seedNeg
private noncomputable def mask156 : Nat := unionDigits% 29 1 1 mask106 [1,3,6,10,16,23,27] [2,4,8,10,14,18,26] [0,9,12,18,19,22,23] [3,5,8,10,15,18,24] [1,3,9,13,18,22,25] [1,5,12,15,18,20,24] [1,6,9,13,14,19,27] [2,5,12,13,16,18,24]
private theorem cached156 : fullMask 1 box1026 ||| mask154 = mask156 := by decide +kernel
private theorem eq156 : fullUnion 1 pos156 = mask156 := (congrArg (fun a => fullMask 1 box1026 ||| a) eq154).trans cached156
private noncomputable def box1027 : List (Fin 29) := [8,9,14,17,18,20,21]
private noncomputable def box1028 : List (Fin 29) := [1,9,10,16,19,23,27]
private noncomputable def box1029 : List (Fin 29) := [3,6,9,14,19,21,26]
private noncomputable def box1030 : List (Fin 29) := [4,9,14,16,17,19,23]
private noncomputable def box1031 : List (Fin 29) := [5,7,11,14,17,21,23]
private noncomputable def box1032 : List (Fin 29) := [6,8,9,16,17,22,23]
private noncomputable def box1033 : List (Fin 29) := [1,9,10,15,17,23,28]
private noncomputable def box1034 : List (Fin 29) := [1,9,13,16,20,21,27]
private noncomputable def box1035 : List (Fin 29) := [3,7,10,13,17,21,26]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(29,box1027),(783,box15),(957,box1026),(29,box1028),(580,box1029),(667,box132),(29,box1030),(29,box1031),(29,box1032),(29,box1033),(87,box1034),(29,box16),(87,box1035)] [] 812
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1036 : List (Fin 29) := [2,3,6,13,18,19,27]
private noncomputable def pos158 := box1036 :: pos156
private noncomputable def neg158 := box1036 :: seedNeg
private noncomputable def mask158 := fullMask 1 box1036 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box1036 ||| a) eq156
private noncomputable def box1037 : List (Fin 29) := [7,9,13,15,17,18,23]
private noncomputable def box1038 : List (Fin 29) := [1,10,16,17,19,21,26]
private noncomputable def box1039 : List (Fin 29) := [1,9,12,16,17,21,28]
private noncomputable def box1040 : List (Fin 29) := [1,12,13,16,17,24,26]
private noncomputable def box1041 : List (Fin 29) := [5,9,13,14,16,17,26]
private noncomputable def box1042 : List (Fin 29) := [5,8,9,12,16,21,25]
private noncomputable def box1043 : List (Fin 29) := [5,9,10,14,15,21,24]
private noncomputable def box1044 : List (Fin 29) := [1,10,13,15,20,22,26]
private noncomputable def box1045 : List (Fin 29) := [5,9,11,14,16,20,23]
private noncomputable def box1046 : List (Fin 29) := [4,9,12,14,17,20,23]
private noncomputable def box1047 : List (Fin 29) := [4,8,12,15,17,20,23]
private noncomputable def box1048 : List (Fin 29) := [1,9,10,17,21,23,26]
private noncomputable def box1049 : List (Fin 29) := [3,9,10,15,17,22,24]
private noncomputable def box1050 : List (Fin 29) := [3,9,10,14,17,23,24]
private noncomputable def box1051 : List (Fin 29) := [2,9,12,14,17,21,26]
private noncomputable def box1052 : List (Fin 29) := [2,10,14,16,17,23,24]
private noncomputable def box1053 : List (Fin 29) := [2,9,10,14,17,22,26]
private noncomputable def box1054 : List (Fin 29) := [6,8,10,14,16,21,23]
private noncomputable def box1055 : List (Fin 29) := [1,9,14,18,20,21,26]
private noncomputable def box1056 : List (Fin 29) := [1,8,12,16,20,23,26]
private noncomputable def box1057 : List (Fin 29) := [5,8,9,15,17,20,24]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(174,box1037),(8932,box1036),(8932,box15),(203,box16),(1218,box1038),(203,box1039),(2117,box1040),(116,box1041),(203,box1042),(5307,box1043),(145,box1044),(203,box1045),(29,box1046),(2291,box1047),(1392,box1048),(29,box1049),(174,box1050),(58,box1051),(116,box1052),(29,box1053),(725,box1054),(29,box1055),(4031,box1056),(1189,box1057)] [] 9135
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1058 : List (Fin 29) := [1,3,10,16,19,23,24]
private noncomputable def pos160 := box1058 :: pos158
private noncomputable def neg160 := box1058 :: seedNeg
private noncomputable def mask160 := fullMask 1 box1058 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box1058 ||| a) eq158
private noncomputable def box1059 : List (Fin 29) := [3,6,8,15,17,21,27]
private noncomputable def box1060 : List (Fin 29) := [2,9,13,14,18,20,26]
private noncomputable def box1061 : List (Fin 29) := [5,8,11,15,18,20,22]
private noncomputable def box1062 : List (Fin 29) := [2,8,10,14,17,21,27]
private noncomputable def box1063 : List (Fin 29) := [2,6,12,15,17,21,27]
private noncomputable def box1064 : List (Fin 29) := [5,8,9,13,14,21,26]
private noncomputable def box1065 : List (Fin 29) := [5,8,11,13,17,20,23]
private noncomputable def box1066 : List (Fin 29) := [5,8,9,15,17,18,26]
private noncomputable def box1067 : List (Fin 29) := [5,8,12,14,15,17,27]
private noncomputable def box1068 : List (Fin 29) := [1,8,14,15,17,21,28]
private noncomputable def box1069 : List (Fin 29) := [5,7,8,14,17,20,26]
private noncomputable def box1070 : List (Fin 29) := [5,6,9,11,18,20,27]
private noncomputable def box1071 : List (Fin 29) := [4,6,9,13,18,20,26]
private noncomputable def box1072 : List (Fin 29) := [5,8,11,13,15,19,25]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(29,box16),(377,box1058),(377,box15),(29,box1059),(145,box1060),(29,box1061),(58,box1062),(203,box1063),(87,box1064),(29,box1065),(29,box1066),(58,box1067),(29,box1068),(29,box1069),(29,box1070),(116,box1071),(29,box1072)] [] 406
private theorem checked161 : leaf161.checkCount tally 6 376740 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box1073 : List (Fin 29) := [2,3,6,10,17,24,26]
private noncomputable def pos162 := box1073 :: pos160
private noncomputable def neg162 := box1073 :: seedNeg
private noncomputable def mask162 := fullMask 1 box1073 ||| mask160
private theorem eq162 : fullUnion 1 pos162 = mask162 := congrArg (fun a => fullMask 1 box1073 ||| a) eq160
private noncomputable def box1074 : List (Fin 29) := [5,9,13,14,16,20,22]
private noncomputable def box1075 : List (Fin 29) := [5,7,12,15,16,20,23]
private noncomputable def box1076 : List (Fin 29) := [1,11,14,16,19,20,27]
private noncomputable def box1077 : List (Fin 29) := [1,9,13,16,18,21,27]
private noncomputable def box1078 : List (Fin 29) := [1,8,12,17,19,21,27]
private noncomputable def box1079 : List (Fin 29) := [1,9,13,15,19,21,27]
private noncomputable def box1080 : List (Fin 29) := [4,8,13,15,17,19,23]
private noncomputable def box1081 : List (Fin 29) := [5,10,12,16,18,20,21]
private noncomputable def box1082 : List (Fin 29) := [7,9,13,14,18,20,21]
private noncomputable def box1083 : List (Fin 29) := [1,8,12,14,18,23,27]
private noncomputable def leaf163 : SignCertificate.Tree 29 := .leaf [(203,box15),(203,box1073),(58,box1074),(58,box1075),(29,box1076),(29,box1077),(29,box1078),(87,box1079),(58,box1080),(29,box1081),(29,box1082),(29,box1083)] [] 203
private theorem checked163 : leaf163.checkCount tally 6 376740 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 28 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box1084 : List (Fin 29) := [2,3,10,14,18,20,26]
private noncomputable def pos164 := box1084 :: pos162
private noncomputable def neg164 := box1084 :: seedNeg
private noncomputable def mask164 := fullMask 1 box1084 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box1084 ||| a) eq162
private noncomputable def box1085 : List (Fin 29) := [5,7,9,12,16,23,24]
private noncomputable def box1086 : List (Fin 29) := [1,8,12,15,17,23,27]
private noncomputable def box1087 : List (Fin 29) := [1,8,13,17,19,24,25]
private noncomputable def box1088 : List (Fin 29) := [5,8,9,13,18,21,23]
private noncomputable def box1089 : List (Fin 29) := [6,9,11,13,16,19,23]
private noncomputable def box1090 : List (Fin 29) := [5,6,9,13,16,19,27]
private noncomputable def box1091 : List (Fin 29) := [5,7,12,14,17,19,23]
private noncomputable def box1092 : List (Fin 29) := [5,6,9,15,17,21,24]
private noncomputable def box1093 : List (Fin 29) := [4,6,12,15,16,21,24]
private noncomputable def box1094 : List (Fin 29) := [1,6,13,16,19,22,27]
private noncomputable def box1095 : List (Fin 29) := [1,8,13,15,19,21,27]
private noncomputable def box1096 : List (Fin 29) := [1,5,9,13,21,24,28]
private noncomputable def leaf165 : SignCertificate.Tree 29 := .leaf [(174,box15),(203,box1084),(29,box1085),(87,box1086),(29,box1087),(29,box16),(29,box1088),(29,box1089),(29,box1090),(29,box1091),(58,box1092),(29,box1093),(29,box1094),(29,box1095),(29,box1096)] [] 203
private theorem checked165 : leaf165.checkCount tally 6 376740 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 28 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box1097 : List (Fin 29) := [2,5,12,16,17,20,23]
private noncomputable def pos166 := box1097 :: pos164
private noncomputable def neg166 := box1097 :: seedNeg
private noncomputable def mask166 := fullMask 1 box1097 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1097 ||| a) eq164
private noncomputable def box1098 : List (Fin 29) := [1,6,9,14,19,26,27]
private noncomputable def box1099 : List (Fin 29) := [3,6,9,14,17,21,26]
private noncomputable def box1100 : List (Fin 29) := [1,8,9,14,20,23,27]
private noncomputable def box1101 : List (Fin 29) := [3,8,13,15,18,19,24]
private noncomputable def box1102 : List (Fin 29) := [6,8,10,13,14,18,26]
private noncomputable def box1103 : List (Fin 29) := [3,8,10,12,15,21,26]
private noncomputable def box1104 : List (Fin 29) := [1,7,10,14,18,24,27]
private noncomputable def box1105 : List (Fin 29) := [1,7,10,13,19,24,27]
private noncomputable def box1106 : List (Fin 29) := [1,6,10,15,19,24,27]
private noncomputable def box1107 : List (Fin 29) := [1,9,13,14,19,21,27]
private noncomputable def leaf167 : SignCertificate.Tree 29 := .leaf [(203,box15),(29,box1098),(203,box1097),(87,box1099),(29,box1100),(58,box1101),(29,box1102),(58,box1103),(29,box1104),(29,box1105),(58,box1106),(29,box1107)] [] 203
private theorem checked167 : leaf167.checkCount tally 6 376740 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 28 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1108 : List (Fin 29) := [2,5,6,9,17,23,27]
private noncomputable def pos168 := box1108 :: pos166
private noncomputable def neg168 := box1108 :: seedNeg
private noncomputable def mask168 := fullMask 1 box1108 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1108 ||| a) eq166
private noncomputable def box1109 : List (Fin 29) := [1,6,13,14,18,21,28]
private noncomputable def box1110 : List (Fin 29) := [3,8,14,15,17,20,23]
private noncomputable def box1111 : List (Fin 29) := [1,11,12,15,19,21,26]
private noncomputable def box1112 : List (Fin 29) := [1,9,13,16,19,21,26]
private noncomputable def box1113 : List (Fin 29) := [1,10,13,16,18,21,26]
private noncomputable def box1114 : List (Fin 29) := [3,8,12,13,16,21,24]
private noncomputable def box1115 : List (Fin 29) := [3,8,10,13,15,20,26]
private noncomputable def box1116 : List (Fin 29) := [3,10,13,15,16,19,24]
private noncomputable def box1117 : List (Fin 29) := [5,8,14,15,17,19,21]
private noncomputable def box1118 : List (Fin 29) := [5,8,13,14,15,20,22]
private noncomputable def box1119 : List (Fin 29) := [1,9,13,15,19,20,27]
private noncomputable def box1120 : List (Fin 29) := [3,8,11,14,17,20,24]
private noncomputable def box1121 : List (Fin 29) := [1,8,13,14,20,24,25]
private noncomputable def box1122 : List (Fin 29) := [1,6,13,15,19,24,26]
private noncomputable def box1123 : List (Fin 29) := [4,8,9,14,16,20,24]
private noncomputable def box1124 : List (Fin 29) := [1,6,10,15,19,21,28]
private noncomputable def box1125 : List (Fin 29) := [2,7,15,16,19,21,24]
private noncomputable def box1126 : List (Fin 29) := [1,10,14,18,19,20,26]
private noncomputable def box1127 : List (Fin 29) := [4,8,12,14,16,19,23]
private noncomputable def leaf169 : SignCertificate.Tree 29 := .leaf [(29,box1109),(1363,box15),(116,box1110),(1276,box1108),(319,box1111),(29,box1112),(522,box1113),(261,box1114),(203,box1115),(348,box1116),(87,box1117),(58,box1118),(87,box1119),(58,box16),(493,box1120),(58,box1121),(29,box1122),(29,box1123),(29,box1124),(145,box1125),(319,box1126),(29,box1127)] [] 1421
private theorem checked169 : leaf169.checkCount tally 6 376740 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 28 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1128 : List (Fin 29) := [1,4,10,13,15,21,28]
private noncomputable def pos170 := box1128 :: pos168
private noncomputable def neg170 := box1128 :: seedNeg
private noncomputable def mask170 := fullMask 1 box1128 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1128 ||| a) eq168
private noncomputable def box1129 : List (Fin 29) := [2,7,9,11,18,23,27]
private noncomputable def box1130 : List (Fin 29) := [2,5,10,13,20,23,26]
private noncomputable def box1131 : List (Fin 29) := [2,6,12,15,17,20,27]
private noncomputable def box1132 : List (Fin 29) := [3,5,8,14,18,22,26]
private noncomputable def box1133 : List (Fin 29) := [3,8,11,14,17,19,24]
private noncomputable def box1134 : List (Fin 29) := [3,9,11,12,17,18,26]
private noncomputable def box1135 : List (Fin 29) := [5,7,9,12,16,18,25]
private noncomputable def box1136 : List (Fin 29) := [5,7,9,13,18,19,23]
private noncomputable def box1137 : List (Fin 29) := [2,5,14,17,18,23,25]
private noncomputable def box1138 : List (Fin 29) := [2,7,10,15,17,23,25]
private noncomputable def box1139 : List (Fin 29) := [2,8,11,15,17,21,25]
private noncomputable def box1140 : List (Fin 29) := [2,6,10,16,18,23,25]
private noncomputable def box1141 : List (Fin 29) := [2,8,9,15,18,22,25]
private noncomputable def box1142 : List (Fin 29) := [1,8,13,16,18,23,25]
private noncomputable def box1143 : List (Fin 29) := [2,7,8,17,20,22,25]
private noncomputable def box1144 : List (Fin 29) := [2,5,9,16,19,23,26]
private noncomputable def box1145 : List (Fin 29) := [3,9,11,14,17,20,23]
private noncomputable def box1146 : List (Fin 29) := [2,7,9,14,19,20,27]
private noncomputable def box1147 : List (Fin 29) := [1,7,11,14,19,23,26]
private noncomputable def box1148 : List (Fin 29) := [2,5,9,13,20,22,27]
private noncomputable def box1149 : List (Fin 29) := [3,5,8,11,19,22,27]
private noncomputable def box1150 : List (Fin 29) := [3,6,10,13,17,21,25]
private noncomputable def box1151 : List (Fin 29) := [3,7,9,12,17,21,25]
private noncomputable def leaf171 : SignCertificate.Tree 29 := .leaf [(4698,box1129),(15863,box15),(45443,box1128),(986,box1130),(2320,box1131),(45443,box16),(24650,box1132),(15863,box1133),(1827,box1134),(2465,box1135),(6293,box1136),(1276,box1137),(1334,box1138),(2523,box1139),(9454,box1140),(9686,box1141),(957,box1142),(4408,box1143),(18937,box1144),(2465,box1145),(2146,box1146),(14906,box1147),(3538,box1148),(3161,box1149),(4089,box1150),(9251,box1151)] [] 61306
private theorem checked171 : leaf171.checkCount tally 6 376740 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 28 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1152 : List (Fin 29) := [1,8,9,16,17,24,26]
private noncomputable def box1153 : List (Fin 29) := [1,8,10,13,21,24,25]
private noncomputable def box1154 : List (Fin 29) := [2,7,8,14,15,23,27]
private noncomputable def box1155 : List (Fin 29) := [1,10,15,18,20,21,23]
private noncomputable def box1156 : List (Fin 29) := [0,3,11,18,23,25,28]
private noncomputable def box1157 : List (Fin 29) := [3,6,10,14,17,19,25]
private noncomputable def box1158 : List (Fin 29) := [2,5,11,13,17,22,27]
private noncomputable def box1159 : List (Fin 29) := [4,5,9,12,15,21,26]
private noncomputable def box1160 : List (Fin 29) := [4,10,12,13,16,17,22]
private noncomputable def box1161 : List (Fin 29) := [2,4,11,12,21,24,26]
private noncomputable def box1162 : List (Fin 29) := [1,3,7,14,20,26,28]
private noncomputable def box1163 : List (Fin 29) := [1,5,7,15,20,23,28]
private noncomputable def box1164 : List (Fin 29) := [1,3,6,16,20,26,28]
private noncomputable def box1165 : List (Fin 29) := [3,8,9,12,18,20,24]
private noncomputable def box1166 : List (Fin 29) := [3,7,9,13,16,21,24]
private noncomputable def box1167 : List (Fin 29) := [4,8,10,14,17,19,21]
private noncomputable def box1168 : List (Fin 29) := [2,8,11,14,17,19,26]
private noncomputable def box1169 : List (Fin 29) := [2,5,11,15,19,21,26]
private noncomputable def box1170 : List (Fin 29) := [0,2,15,19,21,26,28]
private noncomputable def box1171 : List (Fin 29) := [2,5,8,14,19,23,26]
private noncomputable def box1172 : List (Fin 29) := [1,9,13,15,18,21,25]
private noncomputable def box1173 : List (Fin 29) := [1,6,10,14,18,23,27]
private noncomputable def leaf172 : SignCertificate.Tree 29 := .leaf [(1653,box1152),(29,box1153),(1131,box1154),(522,box1155),(406,box1156),(4118,box1157),(4872,box1158),(1798,box1159),(4321,box1160),(174,box1161),(667,box1162),(2668,box1163),(1885,box1164),(6496,box1165),(3886,box1166),(9106,box15),(5220,box16),(2059,box1167),(435,box1168),(2465,box1169),(2726,box1170),(5655,box1171),(3799,box1172),(6235,box1173)] [] 17458
private theorem checked172 : leaf172.checkCount tally 6 376740 mask170 pos170 seedNeg := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 28 6 pos170 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf172 thresholdOK eq170 checked172
private theorem ok170 : SignCertificate.Excludes 28 6 pos168 seedNeg := SignCertificate.splitExcludes box1128 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 28 6 pos166 seedNeg := SignCertificate.splitExcludes box1108 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 28 6 pos164 seedNeg := SignCertificate.splitExcludes box1097 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 28 6 pos162 seedNeg := SignCertificate.splitExcludes box1084 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 seedNeg := SignCertificate.splitExcludes box1073 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 seedNeg := SignCertificate.splitExcludes box1058 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 seedNeg := SignCertificate.splitExcludes box1036 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 seedNeg := SignCertificate.splitExcludes box1026 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 seedNeg := SignCertificate.splitExcludes box1018 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 seedNeg := SignCertificate.splitExcludes box1011 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 seedNeg := SignCertificate.splitExcludes box995 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box984 (by decide) ok150 ok149
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box724 (by decide) ok148 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box707 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box695 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box681 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box675 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box668 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 seedNeg := SignCertificate.splitExcludes box662 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 seedNeg := SignCertificate.splitExcludes box652 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 seedNeg := SignCertificate.splitExcludes box645 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box633 (by decide) ok96 ok95
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box17 (by decide) ok94 ok1

theorem region46 : SignCertificate.Excludes 28 6 [[2,5,8,14,17,19,21],[3,6,8,12,13,15,20],[1,6,12,13,16,18,23],[1,3,5,9,11,19,28],[2,5,8,11,14,18,22],[1,5,10,12,14,20,24],[0,5,8,10,20,24,28],[0,5,13,17,21,23,26],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,7,11,22,25,28],[0,6,12,16,20,24,27]] := ok0

end MMSConjecture.N29K7
