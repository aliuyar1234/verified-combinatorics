import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [2,7,10,13,14,15,25]
private noncomputable def box1 : List (Fin 29) := [1,3,6,12,13,24,28]
private noncomputable def box2 : List (Fin 29) := [2,5,9,12,15,23,24]
private noncomputable def box3 : List (Fin 29) := [3,5,6,11,13,14,28]
private noncomputable def box4 : List (Fin 29) := [1,3,6,10,14,19,28]
private noncomputable def box5 : List (Fin 29) := [0,5,7,15,18,25,27]
private noncomputable def box6 : List (Fin 29) := [1,6,9,13,16,19,23]
private noncomputable def box7 : List (Fin 29) := [0,5,9,14,19,22,26]
private noncomputable def box8 : List (Fin 29) := [1,5,7,12,14,19,27]
private noncomputable def box9 : List (Fin 29) := [1,2,6,10,16,23,25]
private noncomputable def box10 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def box11 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box12 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box13 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13]
private noncomputable def box14 : List (Fin 29) := [0,7,10,16,18,19,27]
private noncomputable def box15 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box14,box15]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [0,5,9,14,19,22,26] [1,6,9,13,16,19,23] [0,5,7,15,18,25,27] [1,3,6,10,14,19,28] [3,5,6,11,13,14,28] [2,5,9,12,15,23,24] [1,3,6,12,13,24,28] [2,7,10,13,14,15,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box16 : List (Fin 29) := [1,3,6,14,18,22,25]
private noncomputable def pos0 := box16 :: seedPos
private noncomputable def neg0 := box16 :: seedNeg
private noncomputable def mask0 := fullMask 1 box16 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 29) := [6,10,12,13,15,20,28]
private noncomputable def box18 : List (Fin 29) := [2,8,10,13,21,24,27]
private noncomputable def box19 : List (Fin 29) := [2,9,12,13,17,23,28]
private noncomputable def box20 : List (Fin 29) := [5,8,11,13,15,24,27]
private noncomputable def box21 : List (Fin 29) := [5,9,11,12,17,20,28]
private noncomputable def box22 : List (Fin 29) := [5,8,11,12,16,21,28]
private noncomputable def leaf1 : SignCertificate.Tree 29 := .leaf [(116,box15),(29,box17),(116,box14),(319,box16),(29,box18),(58,box19),(87,box20),(29,box21),(87,box22)] [(29,box5)] 203
private theorem checked1 : leaf1.checkCount tally 6 376740 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box23 : List (Fin 29) := [3,5,7,11,14,21,25]
private noncomputable def pos2 := box23 :: pos0
private noncomputable def neg2 := box23 :: seedNeg
private noncomputable def mask2 := fullMask 1 box23 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box23 ||| a) eq0
private noncomputable def box24 : List (Fin 29) := [1,7,12,15,20,23,28]
private noncomputable def box25 : List (Fin 29) := [1,7,12,15,22,24,27]
private noncomputable def box26 : List (Fin 29) := [9,10,12,13,18,23,24]
private noncomputable def box27 : List (Fin 29) := [1,6,13,15,21,23,28]
private noncomputable def box28 : List (Fin 29) := [1,6,12,14,22,24,28]
private noncomputable def box29 : List (Fin 29) := [2,6,10,13,20,24,28]
private noncomputable def box30 : List (Fin 29) := [2,10,11,13,17,23,28]
private noncomputable def box31 : List (Fin 29) := [2,8,12,15,16,23,28]
private noncomputable def box32 : List (Fin 29) := [2,6,13,15,18,24,27]
private noncomputable def box33 : List (Fin 29) := [2,6,11,13,19,24,28]
private noncomputable def box34 : List (Fin 29) := [2,6,13,15,21,24,26]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(29,box24),(58,box25),(899,box15),(29,box26),(1131,box23),(812,box14),(174,box27),(174,box28),(29,box29),(145,box30),(203,box31),(261,box32),(261,box33),(116,box34)] [(116,box5)] 1015
private theorem checked3 : leaf3.checkCount tally 6 376740 mask0 pos0 neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 pos0 neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK eq0 checked3
private noncomputable def box35 : List (Fin 29) := [0,3,9,14,19,23,28]
private noncomputable def pos4 := box35 :: pos2
private noncomputable def neg4 := box35 :: seedNeg
private noncomputable def mask4 := fullMask 1 box35 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box35 ||| a) eq2
private noncomputable def box36 : List (Fin 29) := [5,7,10,11,15,17,21]
private noncomputable def pos5 := box36 :: pos2
private noncomputable def neg5 := box36 :: neg4
private noncomputable def mask5 := fullMask 1 box36 ||| mask2
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box36 ||| a) eq2
private noncomputable def box37 : List (Fin 29) := [2,4,13,16,20,25,27]
private noncomputable def box38 : List (Fin 29) := [2,6,13,16,20,23,26]
private noncomputable def box39 : List (Fin 29) := [2,6,11,13,21,25,27]
private noncomputable def box40 : List (Fin 29) := [2,11,13,14,16,25,27]
private noncomputable def box41 : List (Fin 29) := [1,5,13,16,23,25,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(203,box35),(232,box36),(174,box15),(29,box37),(29,box38),(116,box39),(29,box40),(29,box41)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask2 pos2 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos2 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq2 checked6
private noncomputable def box42 : List (Fin 29) := [4,6,8,11,13,15,26]
private noncomputable def pos7 := box42 :: pos5
private noncomputable def neg7 := box42 :: neg4
private noncomputable def mask7 := fullMask 1 box42 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box42 ||| a) eq5
private noncomputable def box43 : List (Fin 29) := [2,6,13,17,21,24,25]
private noncomputable def box44 : List (Fin 29) := [2,5,12,16,21,22,27]
private noncomputable def box45 : List (Fin 29) := [2,10,12,16,18,24,25]
private noncomputable def box46 : List (Fin 29) := [2,7,11,18,21,23,25]
private noncomputable def box47 : List (Fin 29) := [5,7,12,15,20,22,24]
private noncomputable def box48 : List (Fin 29) := [5,7,11,16,18,21,25]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(203,box35),(174,box42),(58,box43),(29,box44),(58,box14),(145,box15),(58,box45),(58,box46),(29,box47),(29,box48)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box49 : List (Fin 29) := [2,6,11,13,15,21,25]
private noncomputable def pos9 := box49 :: pos7
private noncomputable def neg9 := box49 :: neg4
private noncomputable def mask9 := fullMask 1 box49 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box49 ||| a) eq7
private noncomputable def box50 : List (Fin 29) := [3,6,10,12,18,24,28]
private noncomputable def box51 : List (Fin 29) := [5,7,11,12,19,23,26]
private noncomputable def box52 : List (Fin 29) := [5,8,10,12,18,24,26]
private noncomputable def box53 : List (Fin 29) := [5,8,11,12,18,23,26]
private noncomputable def box54 : List (Fin 29) := [5,7,12,15,19,22,24]
private noncomputable def box55 : List (Fin 29) := [5,9,11,15,18,22,24]
private noncomputable def box56 : List (Fin 29) := [3,5,10,16,18,24,27]
private noncomputable def box57 : List (Fin 29) := [5,8,9,12,16,23,28]
private noncomputable def box58 : List (Fin 29) := [5,7,10,12,17,24,27]
private noncomputable def box59 : List (Fin 29) := [5,7,9,12,18,24,27]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(145,box50),(812,box35),(841,box15),(1218,box49),(58,box51),(87,box52),(29,box53),(377,box14),(29,box54),(116,box55),(232,box56),(58,box57),(174,box58),(29,box59)] [] 1015
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box60 : List (Fin 29) := [4,6,8,13,16,18,21]
private noncomputable def pos11 := box60 :: pos9
private noncomputable def neg11 := box60 :: neg4
private noncomputable def mask11 := fullMask 1 box60 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box60 ||| a) eq9
private noncomputable def box61 : List (Fin 29) := [2,7,11,12,21,24,27]
private noncomputable def box62 : List (Fin 29) := [2,9,12,15,17,24,26]
private noncomputable def box63 : List (Fin 29) := [2,5,11,15,22,25,26]
private noncomputable def box64 : List (Fin 29) := [1,5,12,15,22,25,27]
private noncomputable def box65 : List (Fin 29) := [1,7,11,15,20,24,27]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(203,box35),(232,box60),(116,box15),(116,box61),(58,box62),(29,box63),(29,box64),(58,box65)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box66 : List (Fin 29) := [1,5,9,11,15,21,27]
private noncomputable def pos13 := box66 :: pos11
private noncomputable def neg13 := box66 :: neg4
private noncomputable def mask13 := fullMask 1 box66 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box66 ||| a) eq11
private noncomputable def box67 : List (Fin 29) := [5,6,11,13,19,23,26]
private noncomputable def box68 : List (Fin 29) := [4,7,13,16,18,23,24]
private noncomputable def box69 : List (Fin 29) := [3,7,12,15,18,24,25]
private noncomputable def box70 : List (Fin 29) := [4,7,11,13,18,23,26]
private noncomputable def box71 : List (Fin 29) := [5,7,13,16,18,20,25]
private noncomputable def box72 : List (Fin 29) := [2,7,12,17,19,24,25]
private noncomputable def box73 : List (Fin 29) := [3,8,12,14,18,24,25]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(116,box35),(290,box66),(29,box67),(29,box68),(29,box69),(29,box70),(145,box15),(58,box71),(58,box72),(58,box73)] [] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box74 : List (Fin 29) := [5,6,10,12,13,21,24]
private noncomputable def pos15 := box74 :: pos13
private noncomputable def neg15 := box74 :: neg4
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,14,18,22,25] [3,5,7,11,14,21,25] [5,7,10,11,15,17,21] [4,6,8,11,13,15,26] [2,6,11,13,15,21,25] [4,6,8,13,16,18,21] [1,5,9,11,15,21,27] [5,6,10,12,13,21,24]
private theorem cached15 : fullMask 1 box74 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box74 ||| a) eq13).trans cached15
private noncomputable def box75 : List (Fin 29) := [2,8,10,15,18,25,26]
private noncomputable def box76 : List (Fin 29) := [2,9,11,15,16,25,27]
private noncomputable def box77 : List (Fin 29) := [2,4,11,16,18,24,28]
private noncomputable def box78 : List (Fin 29) := [3,7,14,15,18,22,25]
private noncomputable def box79 : List (Fin 29) := [2,7,14,15,16,25,27]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(174,box35),(203,box74),(174,box15),(29,box75),(29,box76),(116,box14),(29,box77),(29,box78),(58,box79)] [] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box80 : List (Fin 29) := [1,7,11,13,16,19,24]
private noncomputable def pos17 := box80 :: pos15
private noncomputable def neg17 := box80 :: neg4
private noncomputable def mask17 := fullMask 1 box80 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box80 ||| a) eq15
private noncomputable def box81 : List (Fin 29) := [2,6,10,12,20,23,28]
private noncomputable def box82 : List (Fin 29) := [4,6,11,15,17,21,27]
private noncomputable def box83 : List (Fin 29) := [4,6,10,15,17,22,27]
private noncomputable def box84 : List (Fin 29) := [3,6,11,14,17,23,27]
private noncomputable def box85 : List (Fin 29) := [3,5,10,12,21,25,27]
private noncomputable def box86 : List (Fin 29) := [4,5,9,12,22,24,27]
private noncomputable def box87 : List (Fin 29) := [3,9,10,15,18,21,26]
private noncomputable def box88 : List (Fin 29) := [3,6,10,15,18,24,26]
private noncomputable def box89 : List (Fin 29) := [4,6,8,14,18,25,27]
private noncomputable def box90 : List (Fin 29) := [4,5,12,15,18,23,26]
private noncomputable def box91 : List (Fin 29) := [5,6,9,12,18,22,28]
private noncomputable def box92 : List (Fin 29) := [3,6,8,15,18,22,28]
private noncomputable def box93 : List (Fin 29) := [2,5,10,15,17,24,28]
private noncomputable def box94 : List (Fin 29) := [2,6,9,12,18,26,28]
private noncomputable def box95 : List (Fin 29) := [2,6,10,14,18,22,28]
private noncomputable def box96 : List (Fin 29) := [3,5,9,15,18,25,27]
private noncomputable def box97 : List (Fin 29) := [2,5,10,15,20,23,27]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(1131,box81),(8584,box35),(22794,box80),(10440,box15),(1885,box82),(174,box83),(377,box84),(2146,box85),(1885,box86),(696,box87),(4176,box88),(2842,box89),(1044,box90),(3364,box91),(464,box92),(870,box93),(1914,box94),(1943,box95),(1827,box96),(7134,box97)] [] 18270
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box98 : List (Fin 29) := [1,5,9,11,15,18,28]
private noncomputable def pos19 := box98 :: pos17
private noncomputable def neg19 := box98 :: neg4
private noncomputable def mask19 := fullMask 1 box98 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box98 ||| a) eq17
private noncomputable def box99 : List (Fin 29) := [3,7,12,14,19,23,25]
private noncomputable def box100 : List (Fin 29) := [2,7,10,16,21,24,25]
private noncomputable def box101 : List (Fin 29) := [2,6,12,14,19,22,27]
private noncomputable def box102 : List (Fin 29) := [6,8,12,15,17,21,24]
private noncomputable def box103 : List (Fin 29) := [2,6,10,13,20,24,27]
private noncomputable def box104 : List (Fin 29) := [3,6,13,15,16,23,27]
private noncomputable def box105 : List (Fin 29) := [4,10,13,14,16,23,25]
private noncomputable def box106 : List (Fin 29) := [3,6,14,16,20,23,24]
private noncomputable def box107 : List (Fin 29) := [2,6,11,14,20,24,26]
private noncomputable def box108 : List (Fin 29) := [3,7,12,13,16,24,27]
private noncomputable def box109 : List (Fin 29) := [3,7,11,14,16,23,27]
private noncomputable def box110 : List (Fin 29) := [2,9,13,16,19,21,25]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(406,box98),(377,box15),(261,box99),(58,box100),(29,box101),(29,box102),(232,box103),(29,box14),(58,box104),(29,box105),(29,box106),(29,box107),(29,box108),(29,box109),(58,box110)] [] 406
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box111 : List (Fin 29) := [1,4,8,13,20,22,24]
private noncomputable def pos21 := box111 :: pos19
private noncomputable def neg21 := box111 :: neg4
private noncomputable def mask21 := fullMask 1 box111 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box111 ||| a) eq19
private noncomputable def box112 : List (Fin 29) := [2,6,8,11,20,26,28]
private noncomputable def box113 : List (Fin 29) := [2,6,9,14,17,24,28]
private noncomputable def box114 : List (Fin 29) := [3,6,10,15,18,23,26]
private noncomputable def box115 : List (Fin 29) := [4,5,11,15,16,25,27]
private noncomputable def box116 : List (Fin 29) := [2,7,10,15,16,23,28]
private noncomputable def box117 : List (Fin 29) := [4,6,11,12,16,23,28]
private noncomputable def box118 : List (Fin 29) := [2,7,12,15,17,24,26]
private noncomputable def box119 : List (Fin 29) := [5,7,9,12,15,25,28]
private noncomputable def box120 : List (Fin 29) := [2,6,11,12,17,25,28]
private noncomputable def box121 : List (Fin 29) := [5,7,10,15,17,21,26]
private noncomputable def box122 : List (Fin 29) := [2,6,12,15,18,24,26]
private noncomputable def box123 : List (Fin 29) := [5,8,11,15,16,21,26]
private noncomputable def box124 : List (Fin 29) := [3,10,11,14,17,21,26]
private noncomputable def box125 : List (Fin 29) := [3,5,11,15,18,24,26]
private noncomputable def box126 : List (Fin 29) := [3,6,11,14,16,25,27]
private noncomputable def box127 : List (Fin 29) := [2,6,11,14,18,23,27]
private noncomputable def box128 : List (Fin 29) := [3,6,12,15,17,21,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(435,box112),(1189,box113),(1044,box114),(5162,box35),(203,box115),(10266,box14),(20851,box111),(261,box116),(2726,box117),(2233,box118),(1450,box119),(4205,box120),(1218,box121),(870,box122),(1769,box123),(2639,box124),(2436,box125),(203,box126),(812,box127),(3944,box128)] [] 15428
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box129 : List (Fin 29) := [1,3,6,11,15,25,28]
private noncomputable def pos23 := box129 :: pos21
private noncomputable def neg23 := box129 :: neg4
private noncomputable def mask23 := fullMask 1 box129 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box129 ||| a) eq21
private noncomputable def box130 : List (Fin 29) := [5,10,12,14,17,21,24]
private noncomputable def box131 : List (Fin 29) := [2,8,12,14,16,23,27]
private noncomputable def box132 : List (Fin 29) := [4,9,12,15,20,21,23]
private noncomputable def box133 : List (Fin 29) := [5,9,12,13,16,21,26]
private noncomputable def box134 : List (Fin 29) := [2,7,10,13,19,23,27]
private noncomputable def box135 : List (Fin 29) := [2,8,10,13,18,23,27]
private noncomputable def box136 : List (Fin 29) := [5,9,13,14,17,21,24]
private noncomputable def box137 : List (Fin 29) := [5,7,12,14,19,22,24]
private noncomputable def box138 : List (Fin 29) := [2,9,12,16,20,22,24]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(87,box14),(174,box15),(203,box129),(29,box130),(29,box131),(29,box132),(29,box133),(58,box134),(29,box135),(87,box136),(58,box137),(29,box138)] [] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box139 : List (Fin 29) := [2,6,8,11,17,21,25]
private noncomputable def pos25 := box139 :: pos23
private noncomputable def neg25 := box139 :: neg4
private noncomputable def mask25 := fullMask 1 box139 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box139 ||| a) eq23
private noncomputable def box140 : List (Fin 29) := [1,5,13,15,21,23,27]
private noncomputable def box141 : List (Fin 29) := [5,10,13,15,16,21,24]
private noncomputable def box142 : List (Fin 29) := [4,7,11,15,16,22,26]
private noncomputable def box143 : List (Fin 29) := [4,5,11,15,16,24,27]
private noncomputable def box144 : List (Fin 29) := [5,11,12,13,16,20,26]
private noncomputable def box145 : List (Fin 29) := [5,7,11,15,18,22,24]
private noncomputable def box146 : List (Fin 29) := [4,7,11,14,15,23,27]
private noncomputable def box147 : List (Fin 29) := [5,7,12,13,19,20,26]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(145,box140),(406,box35),(145,box14),(522,box139),(116,box15),(29,box141),(58,box142),(87,box143),(87,box144),(29,box145),(29,box146),(29,box147)] [] 406
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box148 : List (Fin 29) := [1,3,8,11,21,23,25]
private noncomputable def pos27 := box148 :: pos25
private noncomputable def neg27 := box148 :: neg4
private noncomputable def mask27 := fullMask 1 box148 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box148 ||| a) eq25
private noncomputable def box149 : List (Fin 29) := [2,6,12,15,18,20,28]
private noncomputable def box150 : List (Fin 29) := [5,9,10,13,15,20,28]
private noncomputable def box151 : List (Fin 29) := [4,6,12,14,16,20,28]
private noncomputable def box152 : List (Fin 29) := [5,6,14,15,17,20,26]
private noncomputable def box153 : List (Fin 29) := [2,7,12,14,15,24,28]
private noncomputable def box154 : List (Fin 29) := [2,4,13,14,17,24,28]
private noncomputable def box155 : List (Fin 29) := [5,7,12,13,17,21,26]
private noncomputable def box156 : List (Fin 29) := [2,6,12,14,18,22,27]
private noncomputable def box157 : List (Fin 29) := [5,6,9,13,16,22,28]
private noncomputable def box158 : List (Fin 29) := [4,10,13,15,17,20,24]
private noncomputable def box159 : List (Fin 29) := [5,6,13,15,17,19,27]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(29,box35),(290,box148),(29,box149),(145,box14),(29,box150),(29,box151),(58,box152),(29,box153),(29,box154),(29,box155),(29,box156),(29,box157),(29,box15),(29,box158),(29,box159)] [] 203
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box160 : List (Fin 29) := [2,7,10,12,17,18,24]
private noncomputable def pos29 := box160 :: pos27
private noncomputable def neg29 := box160 :: neg4
private noncomputable def mask29 := fullMask 1 box160 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box160 ||| a) eq27
private noncomputable def box161 : List (Fin 29) := [4,6,11,13,16,23,27]
private noncomputable def box162 : List (Fin 29) := [5,6,12,13,16,22,27]
private noncomputable def box163 : List (Fin 29) := [5,6,11,15,16,21,27]
private noncomputable def box164 : List (Fin 29) := [5,6,10,14,16,22,27]
private noncomputable def box165 : List (Fin 29) := [5,8,11,13,15,24,26]
private noncomputable def box166 : List (Fin 29) := [1,8,13,15,21,24,25]
private noncomputable def box167 : List (Fin 29) := [1,6,12,15,20,25,26]
private noncomputable def box168 : List (Fin 29) := [4,5,11,14,16,24,27]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(145,box15),(203,box35),(203,box160),(58,box161),(29,box162),(58,box163),(29,box164),(29,box165),(29,box166),(29,box167),(29,box168)] [] 203
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box169 : List (Fin 29) := [1,3,6,9,19,22,28]
private noncomputable def pos31 := box169 :: pos29
private noncomputable def neg31 := box169 :: neg4
private noncomputable def mask31 : Nat := unionDigits% 29 1 1 mask15 [1,7,11,13,16,19,24] [1,5,9,11,15,18,28] [1,4,8,13,20,22,24] [1,3,6,11,15,25,28] [2,6,8,11,17,21,25] [1,3,8,11,21,23,25] [2,7,10,12,17,18,24] [1,3,6,9,19,22,28]
private theorem cached31 : fullMask 1 box169 ||| mask29 = mask31 := by decide +kernel
private theorem eq31 : fullUnion 1 pos31 = mask31 := (congrArg (fun a => fullMask 1 box169 ||| a) eq29).trans cached31
private noncomputable def box170 : List (Fin 29) := [4,8,13,15,16,21,25]
private noncomputable def box171 : List (Fin 29) := [5,7,10,12,15,24,27]
private noncomputable def box172 : List (Fin 29) := [4,8,12,13,15,24,26]
private noncomputable def box173 : List (Fin 29) := [5,10,13,14,16,21,24]
private noncomputable def box174 : List (Fin 29) := [2,10,13,14,16,21,27]
private noncomputable def box175 : List (Fin 29) := [2,5,12,15,18,25,26]
private noncomputable def box176 : List (Fin 29) := [5,7,11,15,17,21,25]
private noncomputable def box177 : List (Fin 29) := [2,7,11,13,18,23,27]
private noncomputable def box178 : List (Fin 29) := [2,10,12,14,18,23,25]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(203,box169),(145,box15),(58,box14),(29,box170),(58,box171),(29,box172),(58,box173),(58,box174),(29,box175),(58,box176),(29,box177),(87,box178)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box179 : List (Fin 29) := [2,5,7,15,18,21,24]
private noncomputable def pos33 := box179 :: pos31
private noncomputable def neg33 := box179 :: neg4
private noncomputable def mask33 := fullMask 1 box179 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box179 ||| a) eq31
private noncomputable def box180 : List (Fin 29) := [6,8,11,13,16,20,26]
private noncomputable def box181 : List (Fin 29) := [2,9,10,13,17,23,27]
private noncomputable def box182 : List (Fin 29) := [1,6,12,13,22,24,27]
private noncomputable def box183 : List (Fin 29) := [1,9,12,13,16,25,28]
private noncomputable def box184 : List (Fin 29) := [2,6,12,13,17,25,27]
private noncomputable def box185 : List (Fin 29) := [3,6,10,13,16,25,27]
private noncomputable def box186 : List (Fin 29) := [4,9,12,13,16,19,27]
private noncomputable def box187 : List (Fin 29) := [4,10,12,14,16,19,26]
private noncomputable def box188 : List (Fin 29) := [4,9,11,12,14,25,27]
private noncomputable def box189 : List (Fin 29) := [6,8,11,12,17,23,25]
private noncomputable def box190 : List (Fin 29) := [6,8,11,13,14,22,27]
private noncomputable def box191 : List (Fin 29) := [6,9,10,12,16,20,27]
private noncomputable def box192 : List (Fin 29) := [4,6,11,12,15,23,28]
private noncomputable def box193 : List (Fin 29) := [6,8,10,12,15,22,27]
private noncomputable def box194 : List (Fin 29) := [5,10,11,12,15,21,27]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(6873,box179),(5539,box35),(5394,box15),(957,box14),(1885,box180),(319,box181),(1073,box182),(1653,box183),(116,box184),(1769,box185),(261,box186),(29,box187),(1508,box188),(1479,box189),(232,box190),(29,box191),(116,box192),(609,box193),(435,box194)] [] 7308
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box195 : List (Fin 29) := [2,6,8,11,16,21,27]
private noncomputable def pos35 := box195 :: pos33
private noncomputable def neg35 := box195 :: neg4
private noncomputable def mask35 := fullMask 1 box195 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box195 ||| a) eq33
private noncomputable def box196 : List (Fin 29) := [3,5,12,15,19,24,25]
private noncomputable def box197 : List (Fin 29) := [1,6,10,13,18,25,28]
private noncomputable def box198 : List (Fin 29) := [5,7,12,15,17,20,25]
private noncomputable def box199 : List (Fin 29) := [5,7,13,15,18,20,24]
private noncomputable def box200 : List (Fin 29) := [4,5,12,16,18,23,25]
private noncomputable def box201 : List (Fin 29) := [1,7,13,15,18,24,26]
private noncomputable def box202 : List (Fin 29) := [4,7,12,14,18,22,24]
private noncomputable def box203 : List (Fin 29) := [5,9,12,13,15,24,25]
private noncomputable def box204 : List (Fin 29) := [5,7,11,13,18,22,25]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(203,box195),(145,box15),(29,box196),(174,box35),(29,box197),(29,box198),(29,box199),(29,box200),(58,box201),(29,box202),(58,box203),(29,box204)] [] 203
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box205 : List (Fin 29) := [3,6,9,12,14,16,28]
private noncomputable def pos37 := box205 :: pos35
private noncomputable def neg37 := box205 :: neg4
private noncomputable def mask37 := fullMask 1 box205 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box205 ||| a) eq35
private noncomputable def box206 : List (Fin 29) := [2,8,11,15,18,22,25]
private noncomputable def box207 : List (Fin 29) := [2,7,12,15,18,23,25]
private noncomputable def box208 : List (Fin 29) := [2,6,10,13,18,24,27]
private noncomputable def box209 : List (Fin 29) := [2,5,10,14,19,23,27]
private noncomputable def box210 : List (Fin 29) := [2,5,10,15,19,24,26]
private noncomputable def box211 : List (Fin 29) := [3,7,11,13,18,24,25]
private noncomputable def box212 : List (Fin 29) := [1,7,13,15,19,24,25]
private noncomputable def box213 : List (Fin 29) := [5,9,11,13,17,21,24]
private noncomputable def box214 : List (Fin 29) := [1,5,13,17,21,24,25]
private noncomputable def box215 : List (Fin 29) := [1,6,11,18,21,23,25]
private noncomputable def box216 : List (Fin 29) := [1,4,11,15,21,24,27]
private noncomputable def box217 : List (Fin 29) := [1,5,11,15,20,23,27]
private noncomputable def box218 : List (Fin 29) := [2,7,13,15,20,21,25]
private noncomputable def box219 : List (Fin 29) := [2,4,10,13,20,25,27]
private noncomputable def box220 : List (Fin 29) := [1,8,11,15,21,23,25]
private noncomputable def box221 : List (Fin 29) := [2,5,9,11,21,24,28]
private noncomputable def box222 : List (Fin 29) := [5,10,11,13,19,21,23]
private noncomputable def box223 : List (Fin 29) := [2,7,12,13,21,24,25]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(203,box35),(5394,box205),(6612,box15),(290,box206),(1218,box207),(1160,box208),(1711,box209),(290,box210),(1305,box211),(1798,box212),(145,box213),(522,box214),(1856,box14),(348,box215),(87,box216),(1885,box217),(435,box218),(203,box219),(493,box220),(1305,box221),(1044,box222),(290,box223)] [] 6902
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box224 : List (Fin 29) := [2,4,10,13,15,24,26]
private noncomputable def pos39 := box224 :: pos37
private noncomputable def neg39 := box224 :: neg4
private noncomputable def mask39 := fullMask 1 box224 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box224 ||| a) eq37
private noncomputable def box225 : List (Fin 29) := [3,8,11,13,17,23,25]
private noncomputable def box226 : List (Fin 29) := [1,6,9,12,20,24,28]
private noncomputable def box227 : List (Fin 29) := [5,7,9,11,16,22,28]
private noncomputable def box228 : List (Fin 29) := [3,5,7,12,21,23,28]
private noncomputable def box229 : List (Fin 29) := [3,7,11,15,18,21,25]
private noncomputable def box230 : List (Fin 29) := [6,9,11,14,16,21,23]
private noncomputable def box231 : List (Fin 29) := [3,8,12,16,18,20,23]
private noncomputable def box232 : List (Fin 29) := [1,6,12,16,17,21,28]
private noncomputable def box233 : List (Fin 29) := [2,6,11,12,17,23,28]
private noncomputable def box234 : List (Fin 29) := [2,5,9,14,18,23,28]
private noncomputable def box235 : List (Fin 29) := [3,6,12,14,18,22,25]
private noncomputable def box236 : List (Fin 29) := [6,8,11,12,18,20,25]
private noncomputable def box237 : List (Fin 29) := [5,8,11,12,18,21,25]
private noncomputable def box238 : List (Fin 29) := [5,7,11,15,16,21,25]
private noncomputable def box239 : List (Fin 29) := [1,7,12,16,20,22,25]
private noncomputable def box240 : List (Fin 29) := [6,7,11,13,17,21,25]
private noncomputable def box241 : List (Fin 29) := [6,7,11,14,16,21,25]
private noncomputable def box242 : List (Fin 29) := [5,7,9,12,18,21,27]
private noncomputable def box243 : List (Fin 29) := [4,6,9,16,18,22,25]
private noncomputable def box244 : List (Fin 29) := [2,6,7,16,21,23,27]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(58,box225),(2088,box14),(4756,box224),(1131,box226),(116,box227),(4002,box15),(58,box228),(87,box229),(406,box230),(435,box231),(464,box232),(290,box233),(29,box234),(1450,box235),(3799,box35),(29,box236),(1624,box237),(1044,box238),(290,box239),(1073,box240),(203,box241),(116,box242),(29,box243),(812,box244)] [] 5887
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box245 : List (Fin 29) := [2,5,7,10,16,25,28]
private noncomputable def pos41 := box245 :: pos39
private noncomputable def neg41 := box245 :: neg4
private noncomputable def mask41 := fullMask 1 box245 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box245 ||| a) eq39
private noncomputable def box246 : List (Fin 29) := [1,6,9,11,19,26,28]
private noncomputable def box247 : List (Fin 29) := [4,6,12,14,18,21,24]
private noncomputable def box248 : List (Fin 29) := [3,9,12,14,15,19,27]
private noncomputable def box249 : List (Fin 29) := [3,6,9,12,17,24,27]
private noncomputable def box250 : List (Fin 29) := [2,9,11,13,17,21,27]
private noncomputable def box251 : List (Fin 29) := [1,5,12,13,20,24,27]
private noncomputable def box252 : List (Fin 29) := [1,9,12,15,18,21,25]
private noncomputable def box253 : List (Fin 29) := [4,6,11,13,15,23,27]
private noncomputable def box254 : List (Fin 29) := [3,6,11,14,19,23,24]
private noncomputable def box255 : List (Fin 29) := [3,10,11,15,16,21,24]
private noncomputable def box256 : List (Fin 29) := [3,6,13,15,18,21,24]
private noncomputable def box257 : List (Fin 29) := [1,6,11,16,17,23,27]
private noncomputable def box258 : List (Fin 29) := [6,8,11,13,16,18,26]
private noncomputable def box259 : List (Fin 29) := [1,9,11,14,18,22,26]
private noncomputable def box260 : List (Fin 29) := [4,9,11,13,16,22,24]
private noncomputable def box261 : List (Fin 29) := [5,8,12,14,15,21,24]
private noncomputable def box262 : List (Fin 29) := [7,11,12,13,15,19,24]
private noncomputable def box263 : List (Fin 29) := [2,10,12,13,17,21,26]
private noncomputable def box264 : List (Fin 29) := [1,7,11,14,20,21,27]
private noncomputable def box265 : List (Fin 29) := [2,6,11,13,19,22,27]
private noncomputable def box266 : List (Fin 29) := [3,7,11,13,15,23,27]
private noncomputable def box267 : List (Fin 29) := [6,9,12,13,16,20,23]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(145,box246),(3712,box247),(25636,box15),(11252,box35),(21286,box245),(29,box248),(2842,box249),(2349,box250),(5278,box251),(11397,box252),(3132,box253),(6844,box254),(1798,box255),(5597,box256),(377,box257),(6554,box14),(928,box258),(4495,box259),(203,box260),(6119,box261),(290,box262),(1479,box263),(232,box264),(7569,box265),(4321,box266),(1537,box267)] [] 32683
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box268 : List (Fin 29) := [1,8,10,13,18,20,28]
private noncomputable def box269 : List (Fin 29) := [1,8,10,12,19,24,26]
private noncomputable def box270 : List (Fin 29) := [2,8,11,12,17,21,27]
private noncomputable def box271 : List (Fin 29) := [2,7,12,16,17,21,24]
private noncomputable def box272 : List (Fin 29) := [5,6,7,14,18,21,27]
private noncomputable def box273 : List (Fin 29) := [2,6,12,15,18,22,24]
private noncomputable def box274 : List (Fin 29) := [2,4,5,15,25,26,27]
private noncomputable def box275 : List (Fin 29) := [2,4,5,18,22,23,28]
private noncomputable def box276 : List (Fin 29) := [4,10,11,13,15,19,25]
private noncomputable def box277 : List (Fin 29) := [3,7,11,15,17,19,25]
private noncomputable def box278 : List (Fin 29) := [1,8,13,14,16,20,27]
private noncomputable def box279 : List (Fin 29) := [3,5,9,14,16,21,28]
private noncomputable def box280 : List (Fin 29) := [3,7,9,12,15,24,27]
private noncomputable def box281 : List (Fin 29) := [3,9,12,14,15,21,24]
private noncomputable def box282 : List (Fin 29) := [1,5,8,13,21,25,27]
private noncomputable def box283 : List (Fin 29) := [2,5,7,11,21,25,28]
private noncomputable def box284 : List (Fin 29) := [1,6,11,13,18,23,27]
private noncomputable def box285 : List (Fin 29) := [2,6,10,14,17,24,26]
private noncomputable def box286 : List (Fin 29) := [2,6,10,15,16,23,27]
private noncomputable def box287 : List (Fin 29) := [5,7,10,13,16,20,25]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(9512,box268),(38164,box269),(1624,box270),(42224,box271),(10005,box272),(44428,box273),(7540,box274),(3828,box275),(104603,box15),(36888,box276),(14326,box277),(319,box278),(48633,box279),(20474,box280),(5945,box281),(63481,box35),(17023,box282),(27405,box283),(72616,box284),(2552,box285),(23258,box286),(38425,box287)] [] 152859
private theorem checked43 : leaf43.checkCount tally 6 376740 mask41 pos41 neg4 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq41 checked43
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg4 := SignCertificate.splitExcludes box245 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg4 := SignCertificate.splitExcludes box224 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg4 := SignCertificate.splitExcludes box205 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg4 := SignCertificate.splitExcludes box195 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg4 := SignCertificate.splitExcludes box179 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg4 := SignCertificate.splitExcludes box169 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg4 := SignCertificate.splitExcludes box160 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg4 := SignCertificate.splitExcludes box148 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg4 := SignCertificate.splitExcludes box139 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg4 := SignCertificate.splitExcludes box129 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg4 := SignCertificate.splitExcludes box111 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg4 := SignCertificate.splitExcludes box98 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg4 := SignCertificate.splitExcludes box80 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg4 := SignCertificate.splitExcludes box74 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg4 := SignCertificate.splitExcludes box66 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg4 := SignCertificate.splitExcludes box60 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg4 := SignCertificate.splitExcludes box49 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg4 := SignCertificate.splitExcludes box42 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.splitExcludes box36 (by decide) ok7 ok6
private noncomputable def box288 : List (Fin 29) := [1,7,9,12,14,21,25]
private noncomputable def pos44 := box288 :: pos4
private noncomputable def neg44 := box288 :: seedNeg
private noncomputable def mask44 := fullMask 1 box288 ||| mask4
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box288 ||| a) eq4
private noncomputable def box289 : List (Fin 29) := [3,5,10,15,18,23,28]
private noncomputable def box290 : List (Fin 29) := [2,6,11,14,19,24,27]
private noncomputable def box291 : List (Fin 29) := [5,6,11,16,18,19,28]
private noncomputable def box292 : List (Fin 29) := [2,6,11,13,19,23,28]
private noncomputable def box293 : List (Fin 29) := [2,5,12,15,19,24,27]
private noncomputable def box294 : List (Fin 29) := [2,5,11,16,18,23,28]
private noncomputable def box295 : List (Fin 29) := [3,6,12,15,16,24,27]
private noncomputable def box296 : List (Fin 29) := [3,5,11,15,18,24,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(203,box15),(232,box288),(58,box289),(58,box56),(29,box290),(29,box291),(29,box14),(87,box292),(29,box293),(29,box294),(58,box295),(29,box296)] [(29,box5)] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask4 pos4 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos4 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq4 checked45
private noncomputable def box297 : List (Fin 29) := [1,5,11,14,16,19,23]
private noncomputable def pos46 := box297 :: pos44
private noncomputable def neg46 := box297 :: seedNeg
private noncomputable def mask46 := fullMask 1 box297 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box297 ||| a) eq44
private noncomputable def box298 : List (Fin 29) := [3,7,8,10,25,27,28]
private noncomputable def box299 : List (Fin 29) := [3,7,9,10,22,26,28]
private noncomputable def box300 : List (Fin 29) := [4,9,10,13,15,25,27]
private noncomputable def box301 : List (Fin 29) := [3,7,11,13,15,25,28]
private noncomputable def box302 : List (Fin 29) := [2,7,9,13,21,26,27]
private noncomputable def box303 : List (Fin 29) := [3,6,7,13,22,25,28]
private noncomputable def box304 : List (Fin 29) := [2,6,10,13,21,25,27]
private noncomputable def box305 : List (Fin 29) := [3,8,10,13,17,23,27]
private noncomputable def box306 : List (Fin 29) := [3,6,9,12,18,25,28]
private noncomputable def box307 : List (Fin 29) := [2,6,9,13,21,24,28]
private noncomputable def box308 : List (Fin 29) := [3,8,10,13,15,25,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(551,box15),(957,box297),(29,box298),(174,box299),(87,box300),(116,box301),(58,box302),(29,box303),(145,box304),(58,box305),(145,box306),(58,box307),(58,box14),(58,box308)] [] 609
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box309 : List (Fin 29) := [1,5,7,11,15,23,27]
private noncomputable def pos48 := box309 :: pos46
private noncomputable def neg48 := box309 :: seedNeg
private noncomputable def mask48 := fullMask 1 box309 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box309 ||| a) eq46
private noncomputable def box310 : List (Fin 29) := [1,6,13,16,18,24,28]
private noncomputable def box311 : List (Fin 29) := [5,12,14,16,18,19,24]
private noncomputable def box312 : List (Fin 29) := [3,10,13,14,19,21,25]
private noncomputable def box313 : List (Fin 29) := [2,10,14,17,18,22,25]
private noncomputable def box314 : List (Fin 29) := [3,10,14,16,18,20,25]
private noncomputable def box315 : List (Fin 29) := [3,6,15,16,18,21,26]
private noncomputable def box316 : List (Fin 29) := [3,8,13,16,18,21,25]
private noncomputable def box317 : List (Fin 29) := [4,11,13,14,18,21,24]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(29,box310),(580,box15),(1102,box309),(58,box311),(87,box14),(464,box312),(29,box313),(29,box314),(29,box315),(87,box316),(29,box317)] [] 609
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box318 : List (Fin 29) := [0,7,13,14,19,23,24]
private noncomputable def pos50 := box318 :: pos48
private noncomputable def neg50 := box318 :: seedNeg
private noncomputable def mask50 := fullMask 1 box318 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box318 ||| a) eq48
private noncomputable def box319 : List (Fin 29) := [2,4,6,10,17,21,27]
private noncomputable def pos51 := box319 :: pos48
private noncomputable def neg51 := box319 :: neg50
private noncomputable def mask51 := fullMask 1 box319 ||| mask48
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box319 ||| a) eq48
private noncomputable def box320 : List (Fin 29) := [3,8,11,15,16,24,26]
private noncomputable def box321 : List (Fin 29) := [3,9,12,15,16,22,26]
private noncomputable def box322 : List (Fin 29) := [1,5,12,16,19,25,28]
private noncomputable def box323 : List (Fin 29) := [3,9,11,12,15,25,28]
private noncomputable def box324 : List (Fin 29) := [5,7,12,15,16,24,25]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(116,box15),(232,box319),(203,box318),(58,box14),(29,box320),(58,box321),(29,box322),(87,box323),(29,box324)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask48 pos48 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos48 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq48 checked52
private noncomputable def box325 : List (Fin 29) := [0,7,11,13,18,21,26]
private noncomputable def pos53 := box325 :: pos51
private noncomputable def neg53 := box325 :: neg50
private noncomputable def mask53 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,14,18,22,25] [3,5,7,11,14,21,25] [0,3,9,14,19,23,28] [1,7,9,12,14,21,25] [1,5,11,14,16,19,23] [1,5,7,11,15,23,27] [2,4,6,10,17,21,27] [0,7,11,13,18,21,26]
private theorem cached53 : fullMask 1 box325 ||| mask51 = mask53 := by decide +kernel
private theorem eq53 : fullUnion 1 pos53 = mask53 := (congrArg (fun a => fullMask 1 box325 ||| a) eq51).trans cached53
private noncomputable def box326 : List (Fin 29) := [2,4,5,10,15,25,28]
private noncomputable def pos54 := box326 :: pos51
private noncomputable def neg54 := box326 :: neg53
private noncomputable def mask54 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,14,18,22,25] [3,5,7,11,14,21,25] [0,3,9,14,19,23,28] [1,7,9,12,14,21,25] [1,5,11,14,16,19,23] [1,5,7,11,15,23,27] [2,4,6,10,17,21,27] [2,4,5,10,15,25,28]
private theorem cached54 : fullMask 1 box326 ||| mask51 = mask54 := by decide +kernel
private theorem eq54 : fullUnion 1 pos54 = mask54 := (congrArg (fun a => fullMask 1 box326 ||| a) eq51).trans cached54
private noncomputable def box327 : List (Fin 29) := [6,9,12,14,16,23,24]
private noncomputable def box328 : List (Fin 29) := [3,6,12,16,17,23,26]
private noncomputable def box329 : List (Fin 29) := [3,9,12,15,18,21,25]
private noncomputable def box330 : List (Fin 29) := [3,9,12,16,18,22,24]
private noncomputable def box331 : List (Fin 29) := [3,6,9,12,22,24,27]
private noncomputable def box332 : List (Fin 29) := [3,6,9,16,20,23,26]
private noncomputable def box333 : List (Fin 29) := [3,9,12,14,17,21,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(145,box15),(203,box326),(116,box325),(87,box14),(116,box318),(29,box327),(29,box328),(58,box329),(29,box330),(29,box331),(29,box332),(29,box333)] [(58,box5)] 203
private theorem checked55 : leaf55.checkCount tally 6 376740 mask51 pos51 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos51 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq51 checked55
private noncomputable def box334 : List (Fin 29) := [5,6,9,10,14,16,25]
private noncomputable def pos56 := box334 :: pos54
private noncomputable def neg56 := box334 :: neg53
private noncomputable def mask56 := fullMask 1 box334 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box334 ||| a) eq54
private noncomputable def box335 : List (Fin 29) := [2,3,13,18,20,24,28]
private noncomputable def box336 : List (Fin 29) := [2,3,12,14,23,26,28]
private noncomputable def box337 : List (Fin 29) := [2,3,11,17,23,24,28]
private noncomputable def box338 : List (Fin 29) := [2,3,12,16,22,24,28]
private noncomputable def box339 : List (Fin 29) := [3,4,11,15,19,23,28]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(174,box15),(203,box334),(203,box325),(29,box335),(29,box336),(87,box337),(29,box338),(58,box318),(29,box339)] [] 203
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box340 : List (Fin 29) := [2,5,11,13,15,21,25]
private noncomputable def pos58 := box340 :: pos56
private noncomputable def neg58 := box340 :: neg53
private noncomputable def mask58 := fullMask 1 box340 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box340 ||| a) eq56
private noncomputable def box341 : List (Fin 29) := [5,6,9,10,22,24,28]
private noncomputable def box342 : List (Fin 29) := [3,8,9,13,16,23,28]
private noncomputable def box343 : List (Fin 29) := [3,6,8,12,21,23,28]
private noncomputable def box344 : List (Fin 29) := [3,6,9,12,19,23,28]
private noncomputable def box345 : List (Fin 29) := [6,9,10,11,14,27,28]
private noncomputable def box346 : List (Fin 29) := [3,6,10,12,18,23,28]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(29,box341),(406,box15),(464,box340),(261,box14),(87,box318),(87,box342),(116,box343),(58,box344),(29,box345),(87,box346),(58,box325)] [] 406
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box347 : List (Fin 29) := [2,3,9,15,17,20,25]
private noncomputable def pos60 := box347 :: pos58
private noncomputable def neg60 := box347 :: neg53
private noncomputable def mask60 := fullMask 1 box347 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box347 ||| a) eq58
private noncomputable def box348 : List (Fin 29) := [4,6,10,12,16,23,28]
private noncomputable def box349 : List (Fin 29) := [3,5,8,14,19,24,28]
private noncomputable def box350 : List (Fin 29) := [5,8,9,12,16,23,27]
private noncomputable def box351 : List (Fin 29) := [4,5,10,14,16,24,28]
private noncomputable def box352 : List (Fin 29) := [1,6,11,14,22,24,27]
private noncomputable def box353 : List (Fin 29) := [1,5,11,14,24,26,27]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(406,box347),(58,box14),(174,box15),(319,box325),(87,box318),(261,box348),(116,box349),(58,box350),(29,box351),(145,box352),(29,box353)] [] 406
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box354 : List (Fin 29) := [1,8,11,12,15,19,23]
private noncomputable def pos62 := box354 :: pos60
private noncomputable def neg62 := box354 :: neg53
private noncomputable def mask62 := fullMask 1 box354 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box354 ||| a) eq60
private noncomputable def box355 : List (Fin 29) := [2,6,7,14,21,25,28]
private noncomputable def box356 : List (Fin 29) := [3,5,7,16,22,24,27]
private noncomputable def box357 : List (Fin 29) := [3,6,13,14,17,21,27]
private noncomputable def box358 : List (Fin 29) := [2,6,10,14,18,25,27]
private noncomputable def box359 : List (Fin 29) := [4,5,10,13,16,25,28]
private noncomputable def box360 : List (Fin 29) := [3,5,9,16,18,24,27]
private noncomputable def box361 : List (Fin 29) := [3,5,10,13,18,23,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(174,box15),(232,box354),(145,box355),(29,box356),(29,box357),(29,box358),(29,box359),(116,box360),(29,box361),(29,box325)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box362 : List (Fin 29) := [2,5,9,10,15,23,28]
private noncomputable def pos64 := box362 :: pos62
private noncomputable def neg64 := box362 :: neg53
private noncomputable def mask64 := fullMask 1 box362 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box362 ||| a) eq62
private noncomputable def box363 : List (Fin 29) := [3,9,12,15,17,21,25]
private noncomputable def box364 : List (Fin 29) := [3,6,14,15,20,21,25]
private noncomputable def box365 : List (Fin 29) := [4,6,12,14,16,21,27]
private noncomputable def box366 : List (Fin 29) := [3,6,11,13,16,25,27]
private noncomputable def box367 : List (Fin 29) := [3,6,12,14,19,23,25]
private noncomputable def box368 : List (Fin 29) := [3,6,12,16,18,22,25]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(58,box14),(116,box325),(174,box15),(58,box318),(203,box362),(29,box363),(29,box364),(29,box365),(29,box366),(87,box367),(29,box368)] [] 203
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box369 : List (Fin 29) := [2,6,9,11,15,21,27]
private noncomputable def pos66 := box369 :: pos64
private noncomputable def neg66 := box369 :: neg53
private noncomputable def mask66 := fullMask 1 box369 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box369 ||| a) eq64
private noncomputable def box370 : List (Fin 29) := [1,5,13,15,18,24,28]
private noncomputable def box371 : List (Fin 29) := [3,7,10,14,18,23,25]
private noncomputable def box372 : List (Fin 29) := [5,9,12,13,16,20,25]
private noncomputable def box373 : List (Fin 29) := [4,5,11,16,18,24,25]
private noncomputable def box374 : List (Fin 29) := [3,4,11,14,17,25,28]
private noncomputable def box375 : List (Fin 29) := [3,5,10,12,18,24,28]
private noncomputable def box376 : List (Fin 29) := [3,5,11,15,16,23,28]
private noncomputable def box377 : List (Fin 29) := [3,5,10,14,17,23,28]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(58,box370),(551,box15),(116,box371),(609,box369),(58,box372),(58,box325),(435,box318),(29,box373),(58,box196),(29,box374),(116,box14),(232,box375),(145,box376),(29,box377)] [] 609
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box378 : List (Fin 29) := [3,6,11,13,15,19,23]
private noncomputable def pos68 := box378 :: pos66
private noncomputable def neg68 := box378 :: neg53
private noncomputable def mask68 := fullMask 1 box378 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box378 ||| a) eq66
private noncomputable def box379 : List (Fin 29) := [2,5,8,16,22,23,27]
private noncomputable def box380 : List (Fin 29) := [2,5,8,14,21,25,27]
private noncomputable def box381 : List (Fin 29) := [1,5,12,16,18,23,28]
private noncomputable def box382 : List (Fin 29) := [1,5,13,17,18,24,27]
private noncomputable def box383 : List (Fin 29) := [2,6,12,16,18,24,25]
private noncomputable def box384 : List (Fin 29) := [2,8,10,12,17,24,28]
private noncomputable def box385 : List (Fin 29) := [2,5,9,11,23,25,28]
private noncomputable def box386 : List (Fin 29) := [2,4,9,12,23,25,28]
private noncomputable def box387 : List (Fin 29) := [5,9,10,12,16,24,25]
private noncomputable def box388 : List (Fin 29) := [1,7,10,12,20,24,28]
private noncomputable def box389 : List (Fin 29) := [5,7,9,13,14,24,28]
private noncomputable def box390 : List (Fin 29) := [1,5,9,14,21,25,28]
private noncomputable def box391 : List (Fin 29) := [2,7,10,14,16,24,28]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(29,box379),(290,box380),(116,box381),(29,box382),(638,box15),(174,box325),(464,box14),(812,box378),(29,box383),(145,box384),(58,box385),(174,box386),(87,box387),(29,box388),(29,box389),(174,box390),(87,box391)] [] 812
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box392 : List (Fin 29) := [3,6,9,15,16,19,25]
private noncomputable def pos70 := box392 :: pos68
private noncomputable def neg70 := box392 :: neg53
private noncomputable def mask70 : Nat := unionDigits% 29 1 1 mask54 [5,6,9,10,14,16,25] [2,5,11,13,15,21,25] [2,3,9,15,17,20,25] [1,8,11,12,15,19,23] [2,5,9,10,15,23,28] [2,6,9,11,15,21,27] [3,6,11,13,15,19,23] [3,6,9,15,16,19,25]
private theorem cached70 : fullMask 1 box392 ||| mask68 = mask70 := by decide +kernel
private theorem eq70 : fullUnion 1 pos70 = mask70 := (congrArg (fun a => fullMask 1 box392 ||| a) eq68).trans cached70
private noncomputable def box393 : List (Fin 29) := [2,8,10,12,17,23,28]
private noncomputable def box394 : List (Fin 29) := [2,5,7,14,21,24,28]
private noncomputable def box395 : List (Fin 29) := [2,5,11,12,20,23,28]
private noncomputable def box396 : List (Fin 29) := [2,5,10,13,21,23,27]
private noncomputable def box397 : List (Fin 29) := [2,4,9,14,22,24,27]
private noncomputable def box398 : List (Fin 29) := [1,4,10,14,21,24,28]
private noncomputable def box399 : List (Fin 29) := [1,5,12,14,20,24,27]
private noncomputable def box400 : List (Fin 29) := [2,5,12,14,17,23,28]
private noncomputable def box401 : List (Fin 29) := [5,8,10,12,18,23,24]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(116,box15),(203,box392),(174,box325),(58,box393),(29,box394),(29,box395),(29,box396),(29,box397),(58,box398),(58,box399),(29,box400),(29,box401)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box402 : List (Fin 29) := [2,5,7,12,19,23,25]
private noncomputable def pos72 := box402 :: pos70
private noncomputable def neg72 := box402 :: neg53
private noncomputable def mask72 := fullMask 1 box402 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box402 ||| a) eq70
private noncomputable def box403 : List (Fin 29) := [1,6,10,15,17,24,28]
private noncomputable def box404 : List (Fin 29) := [3,9,12,15,16,21,25]
private noncomputable def box405 : List (Fin 29) := [3,6,11,13,16,22,28]
private noncomputable def box406 : List (Fin 29) := [3,8,9,14,16,21,28]
private noncomputable def box407 : List (Fin 29) := [3,8,10,13,15,22,28]
private noncomputable def box408 : List (Fin 29) := [3,6,10,14,16,24,27]
private noncomputable def box409 : List (Fin 29) := [4,6,10,13,18,20,27]
private noncomputable def box410 : List (Fin 29) := [3,4,10,14,18,24,27]
private noncomputable def box411 : List (Fin 29) := [4,10,14,15,16,20,23]
private noncomputable def box412 : List (Fin 29) := [5,8,11,15,16,20,24]
private noncomputable def box413 : List (Fin 29) := [3,5,12,15,17,20,28]
private noncomputable def box414 : List (Fin 29) := [1,3,15,16,20,22,28]
private noncomputable def box415 : List (Fin 29) := [1,4,9,14,21,24,28]
private noncomputable def box416 : List (Fin 29) := [1,4,13,15,19,22,28]
private noncomputable def box417 : List (Fin 29) := [1,9,14,15,16,22,27]
private noncomputable def box418 : List (Fin 29) := [2,8,13,15,18,21,24]
private noncomputable def box419 : List (Fin 29) := [2,4,11,15,18,22,28]
private noncomputable def box420 : List (Fin 29) := [1,6,12,15,18,22,27]
private noncomputable def box421 : List (Fin 29) := [1,6,9,15,18,24,28]
private noncomputable def box422 : List (Fin 29) := [3,6,11,14,17,20,28]
private noncomputable def box423 : List (Fin 29) := [3,8,11,14,16,20,27]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(7366,box325),(6090,box15),(3451,box403),(9802,box402),(754,box404),(435,box405),(1479,box406),(696,box407),(4118,box408),(783,box409),(754,box410),(754,box411),(609,box412),(145,box413),(638,box414),(812,box415),(754,box416),(1102,box417),(145,box418),(609,box419),(232,box420),(667,box421),(870,box422),(667,box423)] [] 10556
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box424 : List (Fin 29) := [5,9,11,12,14,18,23]
private noncomputable def pos74 := box424 :: pos72
private noncomputable def neg74 := box424 :: neg53
private noncomputable def mask74 := fullMask 1 box424 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box424 ||| a) eq72
private noncomputable def box425 : List (Fin 29) := [2,3,7,15,21,25,28]
private noncomputable def box426 : List (Fin 29) := [1,6,10,13,17,25,28]
private noncomputable def box427 : List (Fin 29) := [2,6,10,12,16,25,28]
private noncomputable def box428 : List (Fin 29) := [2,6,13,14,16,21,28]
private noncomputable def box429 : List (Fin 29) := [1,3,13,16,19,24,27]
private noncomputable def box430 : List (Fin 29) := [1,3,11,16,20,24,27]
private noncomputable def box431 : List (Fin 29) := [3,6,10,15,19,22,25]
private noncomputable def box432 : List (Fin 29) := [1,3,10,15,21,25,27]
private noncomputable def box433 : List (Fin 29) := [2,5,7,13,21,24,28]
private noncomputable def box434 : List (Fin 29) := [2,5,8,13,21,24,27]
private noncomputable def box435 : List (Fin 29) := [1,6,10,16,19,23,26]
private noncomputable def box436 : List (Fin 29) := [4,6,9,13,15,24,27]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(87,box425),(58,box14),(174,box424),(29,box318),(174,box15),(29,box426),(29,box427),(29,box428),(29,box429),(29,box430),(29,box431),(29,box432),(29,box433),(29,box434),(29,box435),(29,box436)] [] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box437 : List (Fin 29) := [1,7,11,15,19,21,25]
private noncomputable def box438 : List (Fin 29) := [1,4,10,14,17,24,28]
private noncomputable def box439 : List (Fin 29) := [3,6,8,9,20,25,27]
private noncomputable def box440 : List (Fin 29) := [3,6,7,9,19,25,28]
private noncomputable def box441 : List (Fin 29) := [0,6,10,16,20,25,26]
private noncomputable def box442 : List (Fin 29) := [0,5,15,18,21,22,25]
private noncomputable def box443 : List (Fin 29) := [3,5,12,16,19,21,23]
private noncomputable def box444 : List (Fin 29) := [3,5,9,13,16,24,27]
private noncomputable def box445 : List (Fin 29) := [2,3,8,16,20,23,27]
private noncomputable def box446 : List (Fin 29) := [2,3,9,16,21,23,26]
private noncomputable def box447 : List (Fin 29) := [2,5,8,14,18,22,28]
private noncomputable def box448 : List (Fin 29) := [2,6,11,15,17,23,25]
private noncomputable def box449 : List (Fin 29) := [2,9,12,15,17,19,25]
private noncomputable def box450 : List (Fin 29) := [4,6,10,12,17,23,25]
private noncomputable def box451 : List (Fin 29) := [4,9,10,14,17,20,23]
private noncomputable def box452 : List (Fin 29) := [4,6,8,15,17,23,25]
private noncomputable def box453 : List (Fin 29) := [5,8,9,14,15,22,25]
private noncomputable def box454 : List (Fin 29) := [1,6,9,12,20,22,28]
private noncomputable def box455 : List (Fin 29) := [1,4,10,15,20,23,26]
private noncomputable def box456 : List (Fin 29) := [1,3,12,15,20,22,27]
private noncomputable def box457 : List (Fin 29) := [1,6,9,14,20,22,27]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(145,box437),(1537,box438),(58,box439),(29,box440),(29,box441),(145,box442),(667,box443),(1566,box444),(1479,box445),(116,box446),(812,box14),(3683,box325),(1711,box447),(841,box448),(667,box449),(1334,box450),(116,box451),(841,box452),(580,box453),(1392,box454),(841,box455),(609,box456),(145,box457)] [] 4669
private theorem checked76 : leaf76.checkCount tally 6 376740 mask74 pos74 neg53 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq74 checked76
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg53 := SignCertificate.splitExcludes box424 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg53 := SignCertificate.splitExcludes box402 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg53 := SignCertificate.splitExcludes box392 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg53 := SignCertificate.splitExcludes box378 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg53 := SignCertificate.splitExcludes box369 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg53 := SignCertificate.splitExcludes box362 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg53 := SignCertificate.splitExcludes box354 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg53 := SignCertificate.splitExcludes box347 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg53 := SignCertificate.splitExcludes box340 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg53 := SignCertificate.splitExcludes box334 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.splitExcludes box326 (by decide) ok56 ok55
private noncomputable def box458 : List (Fin 29) := [2,6,11,13,14,21,25]
private noncomputable def pos77 := box458 :: pos53
private noncomputable def neg77 := box458 :: neg50
private noncomputable def mask77 := fullMask 1 box458 ||| mask53
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box458 ||| a) eq53
private noncomputable def box459 : List (Fin 29) := [3,5,9,14,18,24,28]
private noncomputable def box460 : List (Fin 29) := [5,9,10,12,15,21,28]
private noncomputable def box461 : List (Fin 29) := [3,5,8,12,22,24,28]
private noncomputable def box462 : List (Fin 29) := [3,5,11,15,16,24,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(203,box15),(232,box458),(29,box459),(29,box460),(174,box14),(29,box318),(116,box461),(29,box462)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask53 pos53 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos53 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq53 checked78
private noncomputable def box463 : List (Fin 29) := [2,3,9,11,15,22,28]
private noncomputable def pos79 := box463 :: pos77
private noncomputable def neg79 := box463 :: neg50
private noncomputable def mask79 := fullMask 1 box463 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box463 ||| a) eq77
private noncomputable def box464 : List (Fin 29) := [5,6,12,15,18,21,25]
private noncomputable def box465 : List (Fin 29) := [5,6,12,14,20,21,25]
private noncomputable def box466 : List (Fin 29) := [4,6,10,13,16,24,27]
private noncomputable def box467 : List (Fin 29) := [5,6,12,13,15,25,27]
private noncomputable def box468 : List (Fin 29) := [5,6,11,12,18,24,26]
private noncomputable def box469 : List (Fin 29) := [4,6,11,13,18,21,27]
private noncomputable def box470 : List (Fin 29) := [5,9,10,14,17,21,25]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(174,box15),(203,box463),(29,box464),(116,box14),(58,box465),(116,box318),(29,box466),(29,box467),(29,box468),(29,box469),(29,box470)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box471 : List (Fin 29) := [1,3,5,11,18,25,28]
private noncomputable def pos81 := box471 :: pos79
private noncomputable def neg81 := box471 :: neg50
private noncomputable def mask81 := fullMask 1 box471 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box471 ||| a) eq79
private noncomputable def box472 : List (Fin 29) := [5,9,10,13,16,21,26]
private noncomputable def box473 : List (Fin 29) := [5,9,12,15,16,21,24]
private noncomputable def box474 : List (Fin 29) := [2,6,9,15,21,23,27]
private noncomputable def box475 : List (Fin 29) := [5,9,12,14,15,19,27]
private noncomputable def box476 : List (Fin 29) := [2,9,12,15,17,21,27]
private noncomputable def box477 : List (Fin 29) := [4,7,9,15,16,22,27]
private noncomputable def box478 : List (Fin 29) := [6,9,10,12,15,22,27]
private noncomputable def box479 : List (Fin 29) := [4,7,10,14,16,21,27]
private noncomputable def box480 : List (Fin 29) := [6,9,10,14,16,21,25]
private noncomputable def box481 : List (Fin 29) := [6,8,10,14,16,20,26]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(783,box471),(580,box318),(435,box15),(116,box14),(29,box472),(29,box350),(29,box473),(174,box474),(87,box475),(174,box476),(58,box477),(116,box478),(116,box479),(87,box480),(145,box481)] [(261,box5),(174,box35)] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box482 : List (Fin 29) := [2,6,9,11,15,18,28]
private noncomputable def pos83 := box482 :: pos81
private noncomputable def neg83 := box482 :: neg50
private noncomputable def mask83 := fullMask 1 box482 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box482 ||| a) eq81
private noncomputable def box483 : List (Fin 29) := [3,7,13,14,17,24,25]
private noncomputable def box484 : List (Fin 29) := [4,5,11,14,16,25,27]
private noncomputable def box485 : List (Fin 29) := [3,8,10,13,16,23,27]
private noncomputable def box486 : List (Fin 29) := [3,5,10,12,21,24,27]
private noncomputable def box487 : List (Fin 29) := [5,9,11,13,16,21,25]
private noncomputable def box488 : List (Fin 29) := [1,5,14,16,21,25,26]
private noncomputable def box489 : List (Fin 29) := [3,5,11,16,20,23,25]
private noncomputable def box490 : List (Fin 29) := [3,11,12,15,16,22,25]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(29,box483),(406,box482),(377,box15),(87,box14),(290,box318),(29,box484),(58,box485),(203,box486),(29,box487),(58,box488),(87,box489),(29,box490)] [] 406
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box491 : List (Fin 29) := [1,9,11,13,16,18,21]
private noncomputable def pos85 := box491 :: pos83
private noncomputable def neg85 := box491 :: neg50
private noncomputable def mask85 := fullMask 1 box491 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box491 ||| a) eq83
private noncomputable def box492 : List (Fin 29) := [2,6,9,14,19,25,27]
private noncomputable def box493 : List (Fin 29) := [4,6,7,15,17,24,28]
private noncomputable def box494 : List (Fin 29) := [2,5,8,14,23,25,27]
private noncomputable def box495 : List (Fin 29) := [3,5,7,12,22,25,28]
private noncomputable def box496 : List (Fin 29) := [2,5,7,15,21,25,28]
private noncomputable def box497 : List (Fin 29) := [2,5,12,15,19,24,26]
private noncomputable def box498 : List (Fin 29) := [3,6,9,12,19,24,27]
private noncomputable def box499 : List (Fin 29) := [3,6,10,12,19,23,27]
private noncomputable def box500 : List (Fin 29) := [3,6,11,14,15,24,28]
private noncomputable def box501 : List (Fin 29) := [2,5,10,14,20,24,27]
private noncomputable def box502 : List (Fin 29) := [3,7,10,13,15,24,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(29,box492),(203,box491),(29,box318),(174,box15),(29,box493),(29,box494),(29,box495),(87,box496),(29,box497),(58,box498),(58,box499),(29,box500),(29,box501),(29,box502)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box503 : List (Fin 29) := [1,2,7,10,16,27,28]
private noncomputable def pos87 := box503 :: pos85
private noncomputable def neg87 := box503 :: neg50
private noncomputable def mask87 := fullMask 1 box503 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box503 ||| a) eq85
private noncomputable def box504 : List (Fin 29) := [5,9,11,12,18,20,25]
private noncomputable def box505 : List (Fin 29) := [3,5,11,15,18,23,26]
private noncomputable def box506 : List (Fin 29) := [5,8,12,14,15,22,25]
private noncomputable def box507 : List (Fin 29) := [5,6,14,15,19,21,23]
private noncomputable def box508 : List (Fin 29) := [3,6,13,15,17,23,25]
private noncomputable def box509 : List (Fin 29) := [3,9,12,15,17,21,24]
private noncomputable def box510 : List (Fin 29) := [4,6,10,14,18,22,25]
private noncomputable def box511 : List (Fin 29) := [4,6,13,14,18,22,24]
private noncomputable def box512 : List (Fin 29) := [4,6,11,13,18,21,26]
private noncomputable def box513 : List (Fin 29) := [3,5,11,14,21,24,25]
private noncomputable def box514 : List (Fin 29) := [3,6,9,15,20,23,25]
private noncomputable def box515 : List (Fin 29) := [3,6,9,13,19,24,26]
private noncomputable def box516 : List (Fin 29) := [4,6,9,14,19,23,25]
private noncomputable def box517 : List (Fin 29) := [3,5,12,14,19,21,27]
private noncomputable def box518 : List (Fin 29) := [5,6,10,13,19,22,25]
private noncomputable def box519 : List (Fin 29) := [5,8,12,13,18,19,25]
private noncomputable def box520 : List (Fin 29) := [3,10,12,13,18,21,25]
private noncomputable def box521 : List (Fin 29) := [3,6,12,15,18,22,25]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(3248,box504),(11977,box503),(7163,box15),(5365,box318),(1972,box505),(319,box506),(2465,box507),(29,box508),(4785,box509),(1044,box510),(522,box511),(2668,box512),(1131,box513),(1566,box514),(174,box515),(580,box516),(551,box517),(1537,box518),(1305,box519),(377,box520),(1392,box521)] [(551,box5)] 11977
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box522 : List (Fin 29) := [5,7,9,11,15,16,21]
private noncomputable def pos89 := box522 :: pos87
private noncomputable def neg89 := box522 :: neg50
private noncomputable def mask89 := fullMask 1 box522 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box522 ||| a) eq87
private noncomputable def box523 : List (Fin 29) := [2,4,13,14,19,23,28]
private noncomputable def box524 : List (Fin 29) := [3,4,12,14,18,24,27]
private noncomputable def box525 : List (Fin 29) := [2,3,10,13,23,27,28]
private noncomputable def box526 : List (Fin 29) := [2,6,12,15,19,24,25]
private noncomputable def box527 : List (Fin 29) := [1,3,12,19,21,25,27]
private noncomputable def box528 : List (Fin 29) := [2,3,12,17,19,24,28]
private noncomputable def box529 : List (Fin 29) := [2,3,12,16,19,25,28]
private noncomputable def box530 : List (Fin 29) := [1,6,11,12,21,25,28]
private noncomputable def box531 : List (Fin 29) := [2,6,10,12,18,25,28]
private noncomputable def box532 : List (Fin 29) := [1,6,10,14,20,24,28]
private noncomputable def box533 : List (Fin 29) := [1,6,11,15,19,23,28]
private noncomputable def box534 : List (Fin 29) := [1,6,12,14,19,26,27]
private noncomputable def box535 : List (Fin 29) := [1,3,13,18,22,24,27]
private noncomputable def box536 : List (Fin 29) := [1,3,13,14,23,26,28]
private noncomputable def box537 : List (Fin 29) := [1,3,12,15,21,26,28]
private noncomputable def box538 : List (Fin 29) := [3,5,10,13,19,23,27]
private noncomputable def box539 : List (Fin 29) := [2,5,10,14,19,25,27]
private noncomputable def box540 : List (Fin 29) := [3,6,11,14,19,20,27]
private noncomputable def box541 : List (Fin 29) := [3,6,10,14,20,23,25]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(21953,box522),(464,box523),(1972,box524),(8845,box318),(21518,box15),(551,box525),(1015,box526),(290,box527),(2436,box528),(2001,box529),(1247,box530),(12586,box531),(290,box532),(522,box533),(1943,box534),(9396,box535),(3393,box536),(464,box537),(1305,box538),(4901,box539),(232,box540),(1914,box541)] [] 23954
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box542 : List (Fin 29) := [3,7,11,13,14,18,24]
private noncomputable def pos91 := box542 :: pos89
private noncomputable def neg91 := box542 :: neg50
private noncomputable def mask91 : Nat := unionDigits% 29 1 1 mask53 [2,6,11,13,14,21,25] [2,3,9,11,15,22,28] [1,3,5,11,18,25,28] [2,6,9,11,15,18,28] [1,9,11,13,16,18,21] [1,2,7,10,16,27,28] [5,7,9,11,15,16,21] [3,7,11,13,14,18,24]
private theorem cached91 : fullMask 1 box542 ||| mask89 = mask91 := by decide +kernel
private theorem eq91 : fullUnion 1 pos91 = mask91 := (congrArg (fun a => fullMask 1 box542 ||| a) eq89).trans cached91
private noncomputable def box543 : List (Fin 29) := [2,5,9,14,21,23,27]
private noncomputable def box544 : List (Fin 29) := [2,6,10,14,16,25,28]
private noncomputable def box545 : List (Fin 29) := [1,5,9,15,22,25,27]
private noncomputable def box546 : List (Fin 29) := [1,6,10,12,21,25,28]
private noncomputable def box547 : List (Fin 29) := [2,5,9,15,19,22,28]
private noncomputable def box548 : List (Fin 29) := [2,6,12,16,18,23,25]
private noncomputable def box549 : List (Fin 29) := [2,6,12,15,16,24,27]
private noncomputable def box550 : List (Fin 29) := [5,6,10,12,16,21,28]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(87,box543),(58,box14),(203,box15),(203,box542),(29,box544),(29,box545),(87,box546),(29,box547),(29,box381),(29,box548),(29,box549),(29,box550)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box551 : List (Fin 29) := [1,3,11,16,18,21,25]
private noncomputable def pos93 := box551 :: pos91
private noncomputable def neg93 := box551 :: neg50
private noncomputable def mask93 := fullMask 1 box551 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box551 ||| a) eq91
private noncomputable def box552 : List (Fin 29) := [2,4,10,15,19,24,27]
private noncomputable def box553 : List (Fin 29) := [4,7,9,12,15,23,28]
private noncomputable def box554 : List (Fin 29) := [4,6,9,13,15,23,28]
private noncomputable def box555 : List (Fin 29) := [2,6,9,12,20,24,27]
private noncomputable def box556 : List (Fin 29) := [2,9,10,14,17,23,26]
private noncomputable def box557 : List (Fin 29) := [2,5,8,15,19,24,27]
private noncomputable def box558 : List (Fin 29) := [2,5,10,13,17,25,28]
private noncomputable def box559 : List (Fin 29) := [2,7,9,13,17,23,28]
private noncomputable def box560 : List (Fin 29) := [2,6,10,15,17,23,27]
private noncomputable def box561 : List (Fin 29) := [5,7,10,12,15,21,28]
private noncomputable def box562 : List (Fin 29) := [2,6,10,13,19,23,27]
private noncomputable def box563 : List (Fin 29) := [5,8,12,13,15,20,26]
private noncomputable def box564 : List (Fin 29) := [3,7,9,12,15,25,28]
private noncomputable def box565 : List (Fin 29) := [1,6,10,13,19,24,28]
private noncomputable def box566 : List (Fin 29) := [5,7,9,12,14,24,28]
private noncomputable def box567 : List (Fin 29) := [6,7,10,12,15,24,26]
private noncomputable def box568 : List (Fin 29) := [5,9,11,12,15,20,27]
private noncomputable def box569 : List (Fin 29) := [2,6,10,14,19,22,27]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(29,box552),(58,box14),(870,box15),(1160,box551),(58,box553),(261,box554),(58,box555),(58,box556),(290,box318),(174,box557),(58,box558),(29,box559),(203,box560),(116,box561),(319,box562),(203,box563),(58,box564),(58,box565),(580,box566),(29,box567),(87,box568),(290,box569)] [] 1218
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box570 : List (Fin 29) := [3,8,9,12,15,16,27]
private noncomputable def pos95 := box570 :: pos93
private noncomputable def neg95 := box570 :: neg50
private noncomputable def mask95 := fullMask 1 box570 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box570 ||| a) eq93
private noncomputable def box571 : List (Fin 29) := [2,4,7,15,21,25,27]
private noncomputable def box572 : List (Fin 29) := [2,6,12,15,19,22,25]
private noncomputable def box573 : List (Fin 29) := [2,6,11,14,19,24,25]
private noncomputable def box574 : List (Fin 29) := [4,6,11,13,18,21,25]
private noncomputable def box575 : List (Fin 29) := [4,5,10,15,19,21,25]
private noncomputable def box576 : List (Fin 29) := [1,5,7,14,22,25,28]
private noncomputable def box577 : List (Fin 29) := [1,6,11,17,21,23,25]
private noncomputable def box578 : List (Fin 29) := [1,6,11,15,17,23,28]
private noncomputable def box579 : List (Fin 29) := [3,5,11,15,18,21,26]
private noncomputable def box580 : List (Fin 29) := [2,3,11,15,20,23,28]
private noncomputable def box581 : List (Fin 29) := [2,5,11,14,21,24,25]
private noncomputable def box582 : List (Fin 29) := [2,5,10,12,18,24,28]
private noncomputable def box583 : List (Fin 29) := [3,6,10,13,16,21,28]
private noncomputable def box584 : List (Fin 29) := [2,6,7,13,20,23,28]
private noncomputable def box585 : List (Fin 29) := [1,6,11,13,19,23,28]
private noncomputable def box586 : List (Fin 29) := [1,6,10,12,21,23,28]
private noncomputable def box587 : List (Fin 29) := [3,6,10,12,17,21,28]
private noncomputable def box588 : List (Fin 29) := [2,6,11,14,17,21,28]
private noncomputable def box589 : List (Fin 29) := [1,5,10,13,19,25,28]
private noncomputable def box590 : List (Fin 29) := [3,6,10,14,18,23,25]
private noncomputable def box591 : List (Fin 29) := [2,6,10,15,21,22,25]
private noncomputable def box592 : List (Fin 29) := [2,5,7,13,21,25,27]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(203,box571),(5800,box14),(15051,box15),(10846,box570),(1160,box572),(580,box573),(2465,box574),(348,box575),(1479,box576),(319,box577),(1885,box578),(6583,box318),(3016,box579),(232,box580),(6467,box581),(4437,box582),(1421,box583),(2784,box584),(2494,box585),(1421,box586),(203,box587),(609,box588),(1102,box589),(2349,box590),(377,box591),(1218,box592)] [] 18067
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box593 : List (Fin 29) := [5,7,9,12,16,19,23]
private noncomputable def pos97 := box593 :: pos95
private noncomputable def neg97 := box593 :: neg50
private noncomputable def mask97 := fullMask 1 box593 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box593 ||| a) eq95
private noncomputable def box594 : List (Fin 29) := [4,6,11,13,16,21,26]
private noncomputable def box595 : List (Fin 29) := [1,7,11,15,18,22,27]
private noncomputable def box596 : List (Fin 29) := [1,9,13,15,18,21,26]
private noncomputable def box597 : List (Fin 29) := [2,4,8,15,18,24,28]
private noncomputable def box598 : List (Fin 29) := [2,6,10,13,16,23,28]
private noncomputable def box599 : List (Fin 29) := [2,5,10,13,17,23,28]
private noncomputable def box600 : List (Fin 29) := [2,4,10,13,18,24,28]
private noncomputable def box601 : List (Fin 29) := [3,5,9,13,15,25,28]
private noncomputable def box602 : List (Fin 29) := [3,5,11,12,15,25,28]
private noncomputable def box603 : List (Fin 29) := [2,3,11,15,20,24,27]
private noncomputable def box604 : List (Fin 29) := [1,3,10,14,21,25,28]
private noncomputable def box605 : List (Fin 29) := [1,3,9,15,21,25,28]
private noncomputable def box606 : List (Fin 29) := [2,7,12,15,18,21,25]
private noncomputable def box607 : List (Fin 29) := [1,6,11,14,18,24,27]
private noncomputable def box608 : List (Fin 29) := [2,6,12,14,17,21,27]
private noncomputable def box609 : List (Fin 29) := [2,6,12,15,18,22,25]
private noncomputable def box610 : List (Fin 29) := [1,6,10,13,21,23,27]
private noncomputable def box611 : List (Fin 29) := [2,8,11,13,19,21,26]
private noncomputable def box612 : List (Fin 29) := [2,6,11,15,21,22,24]
private noncomputable def box613 : List (Fin 29) := [5,9,10,13,15,21,25]
private noncomputable def box614 : List (Fin 29) := [1,5,10,13,21,24,27]
private noncomputable def box615 : List (Fin 29) := [3,8,11,15,17,21,24]
private noncomputable def box616 : List (Fin 29) := [3,6,10,13,15,25,27]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(165735,box15),(20358,box318),(13369,box594),(140099,box593),(9860,box595),(23606,box14),(4959,box596),(2175,box597),(32625,box598),(10150,box599),(290,box426),(28420,box600),(38802,box601),(5046,box602),(43964,box603),(79518,box604),(12673,box605),(15776,box606),(92974,box607),(16849,box608),(31929,box609),(6467,box610),(25636,box611),(2175,box612),(12644,box613),(2958,box614),(16675,box615),(13021,box616)] [] 209699
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box617 : List (Fin 29) := [1,8,13,15,18,22,24]
private noncomputable def box618 : List (Fin 29) := [1,8,12,15,19,21,25]
private noncomputable def box619 : List (Fin 29) := [3,4,6,15,21,24,26]
private noncomputable def box620 : List (Fin 29) := [4,6,7,11,15,25,28]
private noncomputable def box621 : List (Fin 29) := [5,9,10,13,14,21,26]
private noncomputable def box622 : List (Fin 29) := [3,5,9,10,18,23,28]
private noncomputable def box623 : List (Fin 29) := [2,5,12,14,16,24,26]
private noncomputable def box624 : List (Fin 29) := [2,5,11,14,16,21,28]
private noncomputable def box625 : List (Fin 29) := [2,5,9,14,16,23,28]
private noncomputable def box626 : List (Fin 29) := [2,4,10,14,17,24,27]
private noncomputable def box627 : List (Fin 29) := [2,4,10,13,16,24,28]
private noncomputable def box628 : List (Fin 29) := [2,7,10,12,21,22,25]
private noncomputable def box629 : List (Fin 29) := [2,7,9,11,19,24,26]
private noncomputable def box630 : List (Fin 29) := [2,7,9,12,20,22,26]
private noncomputable def box631 : List (Fin 29) := [3,6,10,14,19,21,24]
private noncomputable def box632 : List (Fin 29) := [3,6,12,14,17,20,25]
private noncomputable def box633 : List (Fin 29) := [3,5,12,13,17,23,25]
private noncomputable def box634 : List (Fin 29) := [3,6,13,14,18,20,24]
private noncomputable def box635 : List (Fin 29) := [3,6,9,12,15,25,27]
private noncomputable def box636 : List (Fin 29) := [1,4,11,13,21,23,27]
private noncomputable def box637 : List (Fin 29) := [3,9,11,14,15,20,26]
private noncomputable def box638 : List (Fin 29) := [1,3,10,15,21,24,27]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(7308,box617),(10498,box618),(3190,box619),(7743,box620),(1914,box621),(2639,box622),(16907,box14),(174,box623),(9193,box624),(11397,box625),(3799,box626),(1305,box627),(6699,box454),(2929,box628),(9309,box629),(21170,box15),(870,box630),(5394,box631),(348,box632),(13659,box633),(3509,box634),(899,box318),(8613,box284),(3799,box635),(1769,box636),(2349,box637),(4089,box638)] [] 38976
private theorem checked99 : leaf99.checkCount tally 6 376740 mask97 pos97 neg50 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq97 checked99
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg50 := SignCertificate.splitExcludes box593 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg50 := SignCertificate.splitExcludes box570 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg50 := SignCertificate.splitExcludes box551 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg50 := SignCertificate.splitExcludes box542 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg50 := SignCertificate.splitExcludes box522 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg50 := SignCertificate.splitExcludes box503 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg50 := SignCertificate.splitExcludes box491 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg50 := SignCertificate.splitExcludes box482 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg50 := SignCertificate.splitExcludes box471 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg50 := SignCertificate.splitExcludes box463 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos53 neg50 := SignCertificate.splitExcludes box458 (by decide) ok79 ok78
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg50 := SignCertificate.splitExcludes box325 (by decide) ok77 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.splitExcludes box319 (by decide) ok53 ok52
private noncomputable def box639 : List (Fin 29) := [1,2,5,9,23,24,26]
private noncomputable def pos100 := box639 :: pos50
private noncomputable def neg100 := box639 :: seedNeg
private noncomputable def mask100 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,14,18,22,25] [3,5,7,11,14,21,25] [0,3,9,14,19,23,28] [1,7,9,12,14,21,25] [1,5,11,14,16,19,23] [1,5,7,11,15,23,27] [0,7,13,14,19,23,24] [1,2,5,9,23,24,26]
private theorem cached100 : fullMask 1 box639 ||| mask50 = mask100 := by decide +kernel
private theorem eq100 : fullUnion 1 pos100 = mask100 := (congrArg (fun a => fullMask 1 box639 ||| a) eq50).trans cached100
private noncomputable def box640 : List (Fin 29) := [4,6,12,14,15,22,28]
private noncomputable def box641 : List (Fin 29) := [6,7,11,13,15,22,27]
private noncomputable def box642 : List (Fin 29) := [3,10,13,15,17,21,25]
private noncomputable def box643 : List (Fin 29) := [4,8,12,14,17,21,25]
private noncomputable def box644 : List (Fin 29) := [4,8,13,14,18,20,25]
private noncomputable def box645 : List (Fin 29) := [3,8,11,15,20,21,25]
private noncomputable def box646 : List (Fin 29) := [5,8,12,13,17,21,25]
private noncomputable def box647 : List (Fin 29) := [3,6,13,14,17,20,28]
private noncomputable def box648 : List (Fin 29) := [3,6,9,12,20,22,28]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(29,box15),(203,box639),(87,box640),(29,box641),(203,box14),(58,box642),(58,box643),(29,box644),(58,box645),(29,box646),(29,box647),(58,box648)] [(29,box5)] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask50 pos50 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos50 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq50 checked101
private noncomputable def box649 : List (Fin 29) := [3,7,9,12,15,16,25]
private noncomputable def pos102 := box649 :: pos100
private noncomputable def neg102 := box649 :: seedNeg
private noncomputable def mask102 := fullMask 1 box649 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box649 ||| a) eq100
private noncomputable def box650 : List (Fin 29) := [2,6,9,14,18,24,28]
private noncomputable def box651 : List (Fin 29) := [2,5,11,14,19,23,28]
private noncomputable def box652 : List (Fin 29) := [2,6,12,13,19,24,27]
private noncomputable def box653 : List (Fin 29) := [1,6,11,14,21,24,28]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(319,box15),(232,box649),(29,box650),(87,box651),(87,box652),(29,box14),(87,box653)] [(29,box5)] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box654 : List (Fin 29) := [2,3,7,9,16,18,28]
private noncomputable def pos104 := box654 :: pos102
private noncomputable def neg104 := box654 :: seedNeg
private noncomputable def mask104 := fullMask 1 box654 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box654 ||| a) eq102
private noncomputable def box655 : List (Fin 29) := [1,6,12,14,21,25,27]
private noncomputable def box656 : List (Fin 29) := [5,11,12,14,15,23,25]
private noncomputable def box657 : List (Fin 29) := [1,6,13,15,20,24,27]
private noncomputable def box658 : List (Fin 29) := [6,9,11,13,18,21,24]
private noncomputable def box659 : List (Fin 29) := [4,10,11,13,19,23,24]
private noncomputable def box660 : List (Fin 29) := [5,9,10,13,19,23,24]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(203,box15),(203,box654),(87,box655),(116,box656),(87,box657),(29,box658),(29,box14),(58,box659),(29,box660)] [] 203
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box661 : List (Fin 29) := [1,6,9,11,14,18,28]
private noncomputable def pos106 := box661 :: pos104
private noncomputable def neg106 := box661 :: seedNeg
private noncomputable def mask106 := fullMask 1 box661 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box661 ||| a) eq104
private noncomputable def box662 : List (Fin 29) := [2,6,12,15,22,24,25]
private noncomputable def box663 : List (Fin 29) := [2,7,13,15,16,24,27]
private noncomputable def box664 : List (Fin 29) := [3,5,13,15,21,23,25]
private noncomputable def box665 : List (Fin 29) := [3,7,13,16,19,22,24]
private noncomputable def box666 : List (Fin 29) := [2,8,12,16,18,23,25]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(29,box662),(203,box15),(232,box661),(58,box663),(116,box664),(29,box665),(58,box14),(87,box486),(58,box666)] [(29,box35)] 203
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box667 : List (Fin 29) := [5,7,10,11,13,15,23]
private noncomputable def pos108 := box667 :: pos106
private noncomputable def neg108 := box667 :: seedNeg
private noncomputable def mask108 := fullMask 1 box667 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box667 ||| a) eq106
private noncomputable def box668 : List (Fin 29) := [2,6,12,14,17,22,28]
private noncomputable def box669 : List (Fin 29) := [1,6,10,13,21,25,28]
private noncomputable def box670 : List (Fin 29) := [2,3,12,16,20,24,28]
private noncomputable def box671 : List (Fin 29) := [1,3,14,16,21,25,28]
private noncomputable def box672 : List (Fin 29) := [3,6,12,14,19,24,25]
private noncomputable def box673 : List (Fin 29) := [2,6,9,14,19,23,28]
private noncomputable def box674 : List (Fin 29) := [2,6,9,12,19,25,28]
private noncomputable def box675 : List (Fin 29) := [2,6,9,15,18,25,27]
private noncomputable def box676 : List (Fin 29) := [2,3,9,17,21,25,28]
private noncomputable def box677 : List (Fin 29) := [2,6,12,14,19,24,26]
private noncomputable def box678 : List (Fin 29) := [2,6,12,13,18,24,27]
private noncomputable def box679 : List (Fin 29) := [2,6,9,14,21,23,27]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(87,box668),(29,box669),(1972,box667),(899,box14),(2668,box15),(464,box670),(870,box671),(580,box672),(290,box673),(174,box674),(261,box675),(319,box676),(290,box677),(232,box678),(116,box679)] [] 2233
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box680 : List (Fin 29) := [2,3,9,14,15,24,25]
private noncomputable def pos110 := box680 :: pos108
private noncomputable def neg110 := box680 :: seedNeg
private noncomputable def mask110 := fullMask 1 box680 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box680 ||| a) eq108
private noncomputable def box681 : List (Fin 29) := [4,6,11,12,19,21,27]
private noncomputable def box682 : List (Fin 29) := [4,6,10,12,17,21,28]
private noncomputable def box683 : List (Fin 29) := [5,6,9,12,18,21,28]
private noncomputable def box684 : List (Fin 29) := [5,10,12,13,19,22,23]
private noncomputable def box685 : List (Fin 29) := [5,6,11,13,16,20,28]
private noncomputable def box686 : List (Fin 29) := [5,8,9,13,16,21,27]
private noncomputable def box687 : List (Fin 29) := [1,7,11,13,21,23,28]
private noncomputable def box688 : List (Fin 29) := [5,6,12,13,18,23,25]
private noncomputable def box689 : List (Fin 29) := [1,10,12,13,21,23,27]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(406,box680),(377,box15),(261,box14),(87,box681),(29,box682),(116,box683),(58,box684),(116,box685),(29,box686),(145,box687),(29,box688),(29,box689)] [] 406
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box690 : List (Fin 29) := [2,3,6,11,21,23,25]
private noncomputable def pos112 := box690 :: pos110
private noncomputable def neg112 := box690 :: seedNeg
private noncomputable def mask112 := fullMask 1 box690 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box690 ||| a) eq110
private noncomputable def box691 : List (Fin 29) := [5,9,12,14,15,18,28]
private noncomputable def box692 : List (Fin 29) := [1,9,12,15,16,24,28]
private noncomputable def box693 : List (Fin 29) := [5,8,10,13,14,24,27]
private noncomputable def box694 : List (Fin 29) := [4,11,12,13,17,22,24]
private noncomputable def box695 : List (Fin 29) := [1,7,10,13,20,24,28]
private noncomputable def box696 : List (Fin 29) := [4,7,12,14,15,24,26]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box690),(174,box15),(145,box14),(116,box691),(58,box692),(58,box693),(29,box694),(29,box695),(29,box696)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box697 : List (Fin 29) := [2,5,8,12,17,22,23]
private noncomputable def pos114 := box697 :: pos112
private noncomputable def neg114 := box697 :: seedNeg
private noncomputable def mask114 := fullMask 1 box697 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box697 ||| a) eq112
private noncomputable def box698 : List (Fin 29) := [1,6,9,14,21,24,28]
private noncomputable def box699 : List (Fin 29) := [4,6,13,14,16,20,27]
private noncomputable def box700 : List (Fin 29) := [3,7,11,13,15,25,27]
private noncomputable def box701 : List (Fin 29) := [1,4,11,14,21,25,28]
private noncomputable def box702 : List (Fin 29) := [3,6,12,15,20,21,25]
private noncomputable def box703 : List (Fin 29) := [6,9,11,13,15,20,26]
private noncomputable def box704 : List (Fin 29) := [1,5,11,13,20,25,28]
private noncomputable def box705 : List (Fin 29) := [1,6,13,14,20,24,27]
private noncomputable def box706 : List (Fin 29) := [3,6,11,13,15,24,28]
private noncomputable def box707 : List (Fin 29) := [3,6,10,14,15,24,28]
private noncomputable def box708 : List (Fin 29) := [3,6,9,13,15,26,28]
private noncomputable def box709 : List (Fin 29) := [3,9,12,14,16,24,25]
private noncomputable def box710 : List (Fin 29) := [1,7,13,15,19,25,26]
private noncomputable def box711 : List (Fin 29) := [1,6,13,15,21,24,26]
private noncomputable def box712 : List (Fin 29) := [3,9,11,14,16,21,26]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(29,box698),(812,box14),(435,box15),(1102,box697),(29,box699),(145,box700),(551,box701),(203,box702),(116,box703),(29,box704),(29,box705),(29,box706),(203,box707),(174,box708),(29,box709),(58,box710),(87,box711),(145,box712)] [] 1015
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box713 : List (Fin 29) := [3,5,11,13,14,23,24]
private noncomputable def pos116 := box713 :: pos114
private noncomputable def neg116 := box713 :: seedNeg
private noncomputable def mask116 : Nat := unionDigits% 29 1 1 mask100 [3,7,9,12,15,16,25] [2,3,7,9,16,18,28] [1,6,9,11,14,18,28] [5,7,10,11,13,15,23] [2,3,9,14,15,24,25] [2,3,6,11,21,23,25] [2,5,8,12,17,22,23] [3,5,11,13,14,23,24]
private theorem cached116 : fullMask 1 box713 ||| mask114 = mask116 := by decide +kernel
private theorem eq116 : fullUnion 1 pos116 = mask116 := (congrArg (fun a => fullMask 1 box713 ||| a) eq114).trans cached116
private noncomputable def box714 : List (Fin 29) := [1,6,9,15,20,24,28]
private noncomputable def box715 : List (Fin 29) := [2,6,9,12,19,24,28]
private noncomputable def box716 : List (Fin 29) := [2,9,12,15,19,21,25]
private noncomputable def box717 : List (Fin 29) := [2,5,10,15,20,21,28]
private noncomputable def box718 : List (Fin 29) := [2,7,9,13,18,23,28]
private noncomputable def box719 : List (Fin 29) := [2,9,12,15,16,21,27]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(406,box15),(377,box14),(464,box713),(116,box714),(145,box715),(87,box716),(87,box153),(29,box717),(29,box718),(29,box719)] [(87,box318)] 406
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box720 : List (Fin 29) := [1,3,5,11,15,26,28]
private noncomputable def pos118 := box720 :: pos116
private noncomputable def neg118 := box720 :: seedNeg
private noncomputable def mask118 := fullMask 1 box720 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box720 ||| a) eq116
private noncomputable def box721 : List (Fin 29) := [2,9,12,15,19,23,24]
private noncomputable def box722 : List (Fin 29) := [4,6,10,14,19,22,25]
private noncomputable def box723 : List (Fin 29) := [3,7,10,14,19,23,25]
private noncomputable def box724 : List (Fin 29) := [6,7,12,14,17,21,24]
private noncomputable def box725 : List (Fin 29) := [2,9,12,14,18,23,25]
private noncomputable def box726 : List (Fin 29) := [2,6,13,14,22,24,25]
private noncomputable def box727 : List (Fin 29) := [6,9,13,14,16,21,23]
private noncomputable def box728 : List (Fin 29) := [2,7,10,16,20,23,25]
private noncomputable def box729 : List (Fin 29) := [6,7,10,13,18,21,25]
private noncomputable def box730 : List (Fin 29) := [4,8,12,14,17,21,24]
private noncomputable def box731 : List (Fin 29) := [4,9,12,13,18,21,24]
private noncomputable def box732 : List (Fin 29) := [2,6,11,16,19,24,25]
private noncomputable def box733 : List (Fin 29) := [6,9,12,13,16,21,24]
private noncomputable def box734 : List (Fin 29) := [2,7,13,17,20,22,24]
private noncomputable def box735 : List (Fin 29) := [2,6,12,16,20,22,25]
private noncomputable def box736 : List (Fin 29) := [2,7,12,17,19,21,25]
private noncomputable def box737 : List (Fin 29) := [2,6,7,13,21,24,28]
private noncomputable def box738 : List (Fin 29) := [5,8,9,14,19,22,24]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(1334,box14),(2784,box720),(1972,box15),(464,box721),(116,box722),(58,box723),(87,box724),(783,box725),(435,box726),(493,box727),(348,box728),(986,box729),(406,box730),(348,box731),(58,box732),(290,box733),(232,box734),(319,box735),(145,box736),(58,box737),(464,box738)] [(406,box5)] 2842
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box739 : List (Fin 29) := [3,6,9,11,16,19,25]
private noncomputable def pos120 := box739 :: pos118
private noncomputable def neg120 := box739 :: seedNeg
private noncomputable def mask120 := fullMask 1 box739 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box739 ||| a) eq118
private noncomputable def box740 : List (Fin 29) := [2,5,7,15,20,24,28]
private noncomputable def box741 : List (Fin 29) := [1,5,13,15,18,23,28]
private noncomputable def box742 : List (Fin 29) := [1,7,10,14,21,23,27]
private noncomputable def box743 : List (Fin 29) := [1,6,12,13,21,24,27]
private noncomputable def box744 : List (Fin 29) := [2,5,11,14,18,24,27]
private noncomputable def box745 : List (Fin 29) := [7,9,12,14,15,21,24]
private noncomputable def box746 : List (Fin 29) := [2,9,12,13,15,22,28]
private noncomputable def box747 : List (Fin 29) := [2,7,10,13,18,21,28]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box740),(87,box741),(203,box15),(203,box739),(87,box742),(29,box743),(87,box744),(29,box745),(58,box746),(29,box747)] [] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box748 : List (Fin 29) := [3,5,6,11,14,23,28]
private noncomputable def pos122 := box748 :: pos120
private noncomputable def neg122 := box748 :: seedNeg
private noncomputable def mask122 := fullMask 1 box748 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box748 ||| a) eq120
private noncomputable def box749 : List (Fin 29) := [2,4,13,15,20,23,26]
private noncomputable def box750 : List (Fin 29) := [2,4,12,18,22,23,25]
private noncomputable def box751 : List (Fin 29) := [2,9,10,13,16,21,28]
private noncomputable def box752 : List (Fin 29) := [2,7,9,13,17,25,27]
private noncomputable def box753 : List (Fin 29) := [2,7,12,13,17,25,26]
private noncomputable def box754 : List (Fin 29) := [1,9,13,14,21,24,25]
private noncomputable def box755 : List (Fin 29) := [1,9,12,15,19,24,25]
private noncomputable def box756 : List (Fin 29) := [3,10,12,13,19,22,24]
private noncomputable def box757 : List (Fin 29) := [5,9,12,13,15,21,25]
private noncomputable def box758 : List (Fin 29) := [4,7,12,15,16,21,25]
private noncomputable def box759 : List (Fin 29) := [2,7,13,15,18,22,25]
private noncomputable def box760 : List (Fin 29) := [2,10,13,15,18,21,24]
private noncomputable def box761 : List (Fin 29) := [2,8,11,13,20,24,25]
private noncomputable def box762 : List (Fin 29) := [2,7,9,13,20,24,26]
private noncomputable def box763 : List (Fin 29) := [2,7,9,12,20,23,27]
private noncomputable def box764 : List (Fin 29) := [2,8,12,14,16,21,27]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(58,box749),(29,box750),(1566,box14),(2001,box15),(2146,box748),(87,box751),(116,box752),(145,box753),(319,box754),(580,box755),(87,box756),(174,box757),(145,box758),(116,box759),(493,box760),(609,box761),(29,box762),(116,box763),(435,box764)] [] 2233
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box765 : List (Fin 29) := [3,6,9,10,13,21,28]
private noncomputable def pos124 := box765 :: pos122
private noncomputable def neg124 := box765 :: seedNeg
private noncomputable def mask124 := fullMask 1 box765 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box765 ||| a) eq122
private noncomputable def box766 : List (Fin 29) := [1,5,10,15,19,24,27]
private noncomputable def box767 : List (Fin 29) := [3,7,12,16,18,20,24]
private noncomputable def box768 : List (Fin 29) := [1,7,14,15,16,24,27]
private noncomputable def box769 : List (Fin 29) := [1,9,12,15,18,23,25]
private noncomputable def box770 : List (Fin 29) := [2,7,11,14,18,24,25]
private noncomputable def box771 : List (Fin 29) := [2,7,11,15,20,23,24]
private noncomputable def box772 : List (Fin 29) := [4,5,10,15,18,23,25]
private noncomputable def box773 : List (Fin 29) := [5,7,10,14,16,21,25]
private noncomputable def box774 : List (Fin 29) := [2,5,11,15,16,23,28]
private noncomputable def box775 : List (Fin 29) := [2,5,11,15,18,23,26]
private noncomputable def box776 : List (Fin 29) := [2,4,12,15,19,23,26]
private noncomputable def box777 : List (Fin 29) := [2,5,8,14,19,23,28]
private noncomputable def box778 : List (Fin 29) := [1,5,12,14,19,24,27]
private noncomputable def box779 : List (Fin 29) := [1,7,14,16,19,22,25]
private noncomputable def box780 : List (Fin 29) := [1,6,12,16,20,23,25]
private noncomputable def box781 : List (Fin 29) := [4,7,13,15,17,21,23]
private noncomputable def box782 : List (Fin 29) := [2,5,12,13,18,23,27]
private noncomputable def box783 : List (Fin 29) := [3,6,11,15,17,23,25]
private noncomputable def box784 : List (Fin 29) := [3,7,13,15,17,22,24]
private noncomputable def box785 : List (Fin 29) := [2,5,8,15,20,23,27]
private noncomputable def box786 : List (Fin 29) := [4,6,12,15,16,22,25]
private noncomputable def box787 : List (Fin 29) := [2,9,12,15,16,23,25]
private noncomputable def box788 : List (Fin 29) := [3,8,12,15,16,21,25]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(1769,box766),(16530,box765),(87,box767),(6554,box14),(17690,box15),(1421,box768),(1682,box769),(6960,box770),(1363,box771),(841,box772),(1044,box773),(2929,box774),(1914,box775),(1102,box776),(1247,box777),(8265,box778),(1769,box779),(2262,box780),(667,box781),(2668,box782),(1508,box783),(841,box784),(29,box785),(406,box786),(2494,box787),(1740,box788)] [] 20706
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box789 : List (Fin 29) := [6,7,11,13,15,18,23]
private noncomputable def pos126 := box789 :: pos124
private noncomputable def neg126 := box789 :: seedNeg
private noncomputable def mask126 := fullMask 1 box789 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box789 ||| a) eq124
private noncomputable def box790 : List (Fin 29) := [2,3,11,14,21,24,27]
private noncomputable def box791 : List (Fin 29) := [2,5,9,12,20,24,27]
private noncomputable def box792 : List (Fin 29) := [2,5,9,13,19,24,27]
private noncomputable def box793 : List (Fin 29) := [1,3,12,16,19,25,27]
private noncomputable def box794 : List (Fin 29) := [2,9,12,14,16,23,25]
private noncomputable def box795 : List (Fin 29) := [1,3,12,15,19,24,28]
private noncomputable def box796 : List (Fin 29) := [2,9,12,15,16,21,25]
private noncomputable def box797 : List (Fin 29) := [3,6,11,12,16,24,27]
private noncomputable def box798 : List (Fin 29) := [3,5,11,14,16,21,28]
private noncomputable def box799 : List (Fin 29) := [3,5,8,14,19,24,26]
private noncomputable def box800 : List (Fin 29) := [2,4,10,16,19,23,26]
private noncomputable def box801 : List (Fin 29) := [5,8,10,14,16,19,25]
private noncomputable def box802 : List (Fin 29) := [2,6,9,14,19,23,26]
private noncomputable def box803 : List (Fin 29) := [3,9,10,14,16,22,25]
private noncomputable def box804 : List (Fin 29) := [1,3,8,16,22,24,28]
private noncomputable def box805 : List (Fin 29) := [2,6,9,16,19,23,25]
private noncomputable def box806 : List (Fin 29) := [1,5,9,12,21,24,28]
private noncomputable def box807 : List (Fin 29) := [2,4,10,14,17,24,28]
private noncomputable def box808 : List (Fin 29) := [2,5,10,14,18,22,27]
private noncomputable def box809 : List (Fin 29) := [2,5,12,14,17,22,27]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(29,box790),(667,box15),(377,box604),(667,box789),(145,box791),(174,box792),(145,box793),(29,box794),(29,box795),(116,box796),(58,box797),(174,box14),(58,box798),(58,box799),(58,box800),(58,box801),(29,box802),(29,box803),(29,box804),(58,box805),(232,box806),(87,box807),(29,box808),(58,box809)] [(29,box318)] 812
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box810 : List (Fin 29) := [1,8,9,13,16,25,27]
private noncomputable def box811 : List (Fin 29) := [1,8,9,12,18,23,27]
private noncomputable def box812 : List (Fin 29) := [2,3,8,15,23,24,26]
private noncomputable def box813 : List (Fin 29) := [3,4,6,14,18,24,28]
private noncomputable def box814 : List (Fin 29) := [0,6,11,13,21,25,27]
private noncomputable def box815 : List (Fin 29) := [0,6,11,15,21,23,27]
private noncomputable def box816 : List (Fin 29) := [1,9,11,12,17,23,26]
private noncomputable def box817 : List (Fin 29) := [3,5,11,12,17,23,26]
private noncomputable def box818 : List (Fin 29) := [2,3,11,15,18,21,28]
private noncomputable def box819 : List (Fin 29) := [2,5,10,13,20,21,26]
private noncomputable def box820 : List (Fin 29) := [2,5,12,15,20,21,24]
private noncomputable def box821 : List (Fin 29) := [1,6,10,15,19,23,25]
private noncomputable def box822 : List (Fin 29) := [1,5,10,14,16,24,28]
private noncomputable def box823 : List (Fin 29) := [3,7,11,12,16,19,28]
private noncomputable def box824 : List (Fin 29) := [4,7,9,12,15,21,27]
private noncomputable def box825 : List (Fin 29) := [2,5,9,12,17,23,28]
private noncomputable def box826 : List (Fin 29) := [3,6,12,14,17,22,24]
private noncomputable def box827 : List (Fin 29) := [2,7,9,14,18,23,25]
private noncomputable def box828 : List (Fin 29) := [2,8,12,14,15,24,25]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(2320,box810),(174,box811),(145,box812),(1044,box813),(174,box814),(1247,box815),(725,box816),(725,box817),(7801,box15),(928,box818),(4756,box819),(377,box820),(5336,box821),(3016,box822),(3886,box823),(2726,box824),(2349,box14),(2697,box825),(3770,box826),(2929,box827),(812,box828)] [] 11571
private theorem checked128 : leaf128.checkCount tally 6 376740 mask126 pos126 seedNeg := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box789 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box765 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box748 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box739 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box720 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box713 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box697 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box690 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box680 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box667 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box661 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box654 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box649 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos50 seedNeg := SignCertificate.splitExcludes box639 (by decide) ok102 ok101
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 seedNeg := SignCertificate.splitExcludes box318 (by decide) ok100 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 seedNeg := SignCertificate.splitExcludes box309 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 seedNeg := SignCertificate.splitExcludes box297 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos4 seedNeg := SignCertificate.splitExcludes box288 (by decide) ok46 ok45
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 seedNeg := SignCertificate.splitExcludes box35 (by decide) ok44 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box23 (by decide) ok4 ok3
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box16 (by decide) ok2 ok1

theorem region6 : SignCertificate.Excludes 28 6 [[2,7,10,13,14,15,25],[1,3,6,12,13,24,28],[2,5,9,12,15,23,24],[3,5,6,11,13,14,28],[1,3,6,10,14,19,28],[0,5,7,15,18,25,27],[1,6,9,13,16,19,23],[0,5,9,14,19,22,26],[1,5,7,12,14,19,27],[1,2,6,10,16,23,25],[2,6,10,12,15,18,24],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,7,10,16,18,19,27],[0,4,8,17,20,22,26]] := ok0

end MMSConjecture.N29K7
