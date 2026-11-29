import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,8,12,16,20,21,25]
private noncomputable def box1 : List (Fin 29) := [0,5,9,13,18,24,27]
private noncomputable def box2 : List (Fin 29) := [5,6,8,9,13,17,22]
private noncomputable def box3 : List (Fin 29) := [1,5,8,10,15,18,27]
private noncomputable def box4 : List (Fin 29) := [1,5,11,13,16,18,22]
private noncomputable def box5 : List (Fin 29) := [1,4,7,9,15,20,26]
private noncomputable def box6 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def box7 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def box8 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box9 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box10 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box11 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box12 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12]
private noncomputable def box13 : List (Fin 29) := [0,4,12,14,20,24,26]
private noncomputable def box14 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box13,box14]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [1,5,11,13,16,18,22] [1,5,8,10,15,18,27] [5,6,8,9,13,17,22] [0,5,9,13,18,24,27] [0,8,12,16,20,21,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box15 : List (Fin 29) := [0,5,10,16,19,20,28]
private noncomputable def pos0 := box15 :: seedPos
private noncomputable def neg0 := box15 :: seedNeg
private noncomputable def mask0 := fullMask 1 box15 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [0,6,8,18,22,23,26]
private noncomputable def pos1 := box16 :: seedPos
private noncomputable def neg1 := box16 :: neg0
private noncomputable def mask1 := fullMask 1 box16 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 29) := [1,5,8,15,17,21,24]
private noncomputable def pos2 := box17 :: seedPos
private noncomputable def neg2 := box17 :: neg1
private noncomputable def mask2 := fullMask 1 box17 ||| seedMask
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 29) := [3,8,11,13,16,23,27]
private noncomputable def box19 : List (Fin 29) := [2,7,10,13,19,22,28]
private noncomputable def box20 : List (Fin 29) := [2,7,11,12,19,23,28]
private noncomputable def box21 : List (Fin 29) := [3,6,9,12,18,23,28]
private noncomputable def box22 : List (Fin 29) := [3,9,11,13,18,22,26]
private noncomputable def box23 : List (Fin 29) := [4,7,10,13,16,23,27]
private noncomputable def box24 : List (Fin 29) := [3,6,9,13,20,23,27]
private noncomputable def box25 : List (Fin 29) := [3,7,10,12,19,23,27]
private noncomputable def box26 : List (Fin 29) := [4,7,11,13,16,22,27]
private noncomputable def box27 : List (Fin 29) := [2,9,11,14,18,22,27]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(29,box14),(290,box17),(29,box18),(29,box19),(58,box20),(87,box15),(145,box13),(29,box21),(58,box22),(29,box23),(29,box24),(29,box25),(29,box26),(29,box27)] [(58,box0)] 203
private theorem checked3 : leaf3.checkCount tally 6 376740 seedMask seedPos neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 seedPos neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK seedEq checked3
private noncomputable def box28 : List (Fin 29) := [2,4,9,11,13,17,27]
private noncomputable def pos4 := box28 :: pos2
private noncomputable def neg4 := box28 :: neg1
private noncomputable def mask4 := fullMask 1 box28 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box28 ||| a) eq2
private noncomputable def box29 : List (Fin 29) := [5,7,13,16,17,21,25]
private noncomputable def box30 : List (Fin 29) := [6,7,11,15,20,22,24]
private noncomputable def box31 : List (Fin 29) := [3,6,14,16,20,22,25]
private noncomputable def box32 : List (Fin 29) := [3,7,12,14,19,23,25]
private noncomputable def box33 : List (Fin 29) := [7,8,12,15,16,21,25]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(87,box14),(203,box28),(58,box13),(145,box16),(29,box29),(29,box30),(29,box31),(116,box15),(87,box32),(58,box33)] [] 203
private theorem checked5 : leaf5.checkCount tally 6 376740 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box34 : List (Fin 29) := [0,5,7,10,17,25,28]
private noncomputable def pos6 := box34 :: pos4
private noncomputable def neg6 := box34 :: neg1
private noncomputable def mask6 := fullMask 1 box34 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box34 ||| a) eq4
private noncomputable def box35 : List (Fin 29) := [4,8,12,13,15,18,20]
private noncomputable def pos7 := box35 :: pos4
private noncomputable def neg7 := box35 :: neg6
private noncomputable def mask7 := fullMask 1 box35 ||| mask4
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box35 ||| a) eq4
private noncomputable def box36 : List (Fin 29) := [2,9,13,16,17,23,26]
private noncomputable def box37 : List (Fin 29) := [2,6,11,16,21,23,26]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(203,box14),(232,box35),(145,box16),(203,box34),(29,box36),(29,box37)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask4 pos4 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos4 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq4 checked8
private noncomputable def box38 : List (Fin 29) := [2,4,9,12,14,22,25]
private noncomputable def pos9 := box38 :: pos7
private noncomputable def neg9 := box38 :: neg6
private noncomputable def mask9 := fullMask 1 box38 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box38 ||| a) eq7
private noncomputable def box39 : List (Fin 29) := [5,7,11,15,17,20,26]
private noncomputable def box40 : List (Fin 29) := [1,8,13,17,18,24,27]
private noncomputable def box41 : List (Fin 29) := [3,7,8,15,18,23,27]
private noncomputable def box42 : List (Fin 29) := [1,7,13,18,19,23,27]
private noncomputable def box43 : List (Fin 29) := [6,8,13,15,19,20,24]
private noncomputable def box44 : List (Fin 29) := [6,7,13,16,18,21,24]
private noncomputable def box45 : List (Fin 29) := [3,8,11,13,17,21,27]
private noncomputable def box46 : List (Fin 29) := [3,8,11,16,17,21,26]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(87,box14),(29,box39),(232,box38),(145,box15),(58,box34),(29,box40),(29,box41),(29,box42),(58,box16),(29,box43),(58,box44),(29,box45),(29,box46)] [] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box47 : List (Fin 29) := [2,3,9,16,19,21,23]
private noncomputable def pos11 := box47 :: pos9
private noncomputable def neg11 := box47 :: neg6
private noncomputable def mask11 := fullMask 1 box47 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box47 ||| a) eq9
private noncomputable def box48 : List (Fin 29) := [6,8,11,12,15,22,27]
private noncomputable def box49 : List (Fin 29) := [1,9,12,15,18,22,28]
private noncomputable def box50 : List (Fin 29) := [6,7,13,15,18,21,24]
private noncomputable def box51 : List (Fin 29) := [1,8,14,17,18,23,27]
private noncomputable def box52 : List (Fin 29) := [4,6,11,14,18,20,27]
private noncomputable def box53 : List (Fin 29) := [2,8,11,15,17,22,27]
private noncomputable def box54 : List (Fin 29) := [6,10,12,13,17,19,26]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(174,box13),(203,box47),(203,box34),(116,box48),(29,box49),(29,box50),(29,box51),(29,box52),(29,box53),(29,box54)] [(29,box6)] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box55 : List (Fin 29) := [1,5,7,11,13,19,28]
private noncomputable def pos13 := box55 :: pos11
private noncomputable def neg13 := box55 :: neg6
private noncomputable def mask13 := fullMask 1 box55 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box55 ||| a) eq11
private noncomputable def box56 : List (Fin 29) := [2,6,12,15,19,23,26]
private noncomputable def box57 : List (Fin 29) := [4,9,12,16,17,20,25]
private noncomputable def box58 : List (Fin 29) := [4,8,15,16,21,22,23]
private noncomputable def box59 : List (Fin 29) := [2,9,15,17,18,22,25]
private noncomputable def box60 : List (Fin 29) := [4,8,9,14,17,22,26]
private noncomputable def box61 : List (Fin 29) := [4,6,9,15,21,23,25]
private noncomputable def box62 : List (Fin 29) := [3,6,9,14,17,23,27]
private noncomputable def box63 : List (Fin 29) := [3,8,10,15,18,23,25]
private noncomputable def box64 : List (Fin 29) := [3,8,9,16,20,23,25]
private noncomputable def box65 : List (Fin 29) := [3,6,12,16,18,21,26]
private noncomputable def box66 : List (Fin 29) := [2,8,12,16,17,23,26]
private noncomputable def box67 : List (Fin 29) := [4,8,13,16,18,21,24]
private noncomputable def box68 : List (Fin 29) := [4,6,10,16,18,23,25]
private noncomputable def box69 : List (Fin 29) := [2,8,13,16,20,22,25]
private noncomputable def box70 : List (Fin 29) := [2,7,9,16,20,22,27]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(493,box56),(1392,box14),(580,box57),(2001,box55),(29,box58),(551,box16),(667,box59),(203,box60),(87,box61),(232,box62),(87,box63),(29,box64),(348,box13),(87,box65),(145,box66),(232,box67),(348,box68),(29,box69),(348,box70)] [(174,box6),(145,box1)] 1827
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box71 : List (Fin 29) := [1,6,12,16,19,20,22]
private noncomputable def pos15 := box71 :: pos13
private noncomputable def neg15 := box71 :: neg6
private noncomputable def mask15 := fullMask 1 box71 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box71 ||| a) eq13
private noncomputable def box72 : List (Fin 29) := [4,9,11,13,18,21,25]
private noncomputable def box73 : List (Fin 29) := [4,9,11,14,16,22,25]
private noncomputable def box74 : List (Fin 29) := [4,8,12,13,15,23,26]
private noncomputable def box75 : List (Fin 29) := [4,7,8,14,18,23,26]
private noncomputable def box76 : List (Fin 29) := [4,7,9,13,15,24,27]
private noncomputable def box77 : List (Fin 29) := [3,8,12,15,18,21,25]
private noncomputable def box78 : List (Fin 29) := [3,6,9,14,18,24,26]
private noncomputable def box79 : List (Fin 29) := [2,7,13,15,18,22,26]
private noncomputable def box80 : List (Fin 29) := [2,8,13,15,16,25,26]
private noncomputable def box81 : List (Fin 29) := [2,4,9,15,21,26,27]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(174,box72),(58,box73),(377,box14),(609,box34),(870,box71),(87,box74),(58,box75),(87,box76),(87,box77),(145,box78),(145,box79),(29,box80),(145,box81)] [(348,box0)] 609
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box82 : List (Fin 29) := [3,6,9,15,16,21,23]
private noncomputable def pos17 := box82 :: pos15
private noncomputable def neg17 := box82 :: neg6
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [1,5,8,15,17,21,24] [2,4,9,11,13,17,27] [4,8,12,13,15,18,20] [2,4,9,12,14,22,25] [2,3,9,16,19,21,23] [1,5,7,11,13,19,28] [1,6,12,16,19,20,22] [3,6,9,15,16,21,23]
private theorem cached17 : fullMask 1 box82 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box82 ||| a) eq15).trans cached17
private noncomputable def box83 : List (Fin 29) := [1,6,11,18,19,24,27]
private noncomputable def box84 : List (Fin 29) := [4,8,11,13,18,19,27]
private noncomputable def box85 : List (Fin 29) := [2,8,11,14,19,21,27]
private noncomputable def box86 : List (Fin 29) := [2,8,11,13,18,22,27]
private noncomputable def box87 : List (Fin 29) := [2,7,11,13,19,22,27]
private noncomputable def box88 : List (Fin 29) := [2,11,15,17,19,22,24]
private noncomputable def box89 : List (Fin 29) := [2,4,11,18,19,22,28]
private noncomputable def box90 : List (Fin 29) := [2,7,15,17,19,22,25]
private noncomputable def box91 : List (Fin 29) := [8,9,12,13,18,19,25]
private noncomputable def box92 : List (Fin 29) := [3,9,13,15,18,19,26]
private noncomputable def box93 : List (Fin 29) := [1,8,13,16,19,24,26]
private noncomputable def box94 : List (Fin 29) := [1,9,13,17,19,23,26]
private noncomputable def box95 : List (Fin 29) := [1,12,13,18,19,22,26]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(58,box83),(29,box14),(1566,box82),(203,box15),(1363,box34),(203,box84),(174,box85),(725,box86),(435,box87),(1421,box13),(29,box88),(58,box89),(203,box90),(58,box91),(29,box92),(87,box93),(58,box94),(29,box95)] [] 1624
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box96 : List (Fin 29) := [3,6,8,11,16,19,25]
private noncomputable def pos19 := box96 :: pos17
private noncomputable def neg19 := box96 :: neg6
private noncomputable def mask19 := fullMask 1 box96 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box96 ||| a) eq17
private noncomputable def box97 : List (Fin 29) := [2,5,8,13,18,24,28]
private noncomputable def box98 : List (Fin 29) := [2,5,8,12,21,23,28]
private noncomputable def box99 : List (Fin 29) := [2,9,11,12,18,22,27]
private noncomputable def box100 : List (Fin 29) := [1,7,11,13,20,22,28]
private noncomputable def box101 : List (Fin 29) := [1,9,12,15,18,22,27]
private noncomputable def box102 : List (Fin 29) := [5,9,13,15,18,21,23]
private noncomputable def box103 : List (Fin 29) := [2,7,9,15,18,22,27]
private noncomputable def box104 : List (Fin 29) := [2,5,13,16,18,23,26]
private noncomputable def box105 : List (Fin 29) := [1,4,10,16,21,23,28]
private noncomputable def box106 : List (Fin 29) := [1,4,13,17,21,23,27]
private noncomputable def box107 : List (Fin 29) := [1,9,10,13,21,23,27]
private noncomputable def box108 : List (Fin 29) := [1,8,12,13,17,23,28]
private noncomputable def box109 : List (Fin 29) := [2,7,10,13,17,23,27]
private noncomputable def box110 : List (Fin 29) := [1,5,9,15,22,23,28]
private noncomputable def box111 : List (Fin 29) := [2,6,10,13,17,22,28]
private noncomputable def box112 : List (Fin 29) := [1,9,10,14,18,22,28]
private noncomputable def box113 : List (Fin 29) := [1,5,13,15,18,23,28]
private noncomputable def box114 : List (Fin 29) := [1,7,13,17,18,22,27]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(58,box97),(29,box98),(116,box14),(116,box34),(2726,box96),(58,box99),(58,box100),(58,box101),(522,box102),(1015,box15),(1334,box103),(174,box104),(2668,box13),(145,box105),(29,box106),(203,box107),(29,box108),(783,box109),(609,box110),(406,box111),(58,box112),(319,box113),(261,box114)] [] 2842
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box115 : List (Fin 29) := [2,4,7,9,14,24,26]
private noncomputable def pos21 := box115 :: pos19
private noncomputable def neg21 := box115 :: neg6
private noncomputable def mask21 := fullMask 1 box115 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box115 ||| a) eq19
private noncomputable def box116 : List (Fin 29) := [1,8,12,18,21,23,25]
private noncomputable def box117 : List (Fin 29) := [1,8,12,13,19,23,27]
private noncomputable def box118 : List (Fin 29) := [1,10,12,17,20,23,25]
private noncomputable def box119 : List (Fin 29) := [6,8,12,15,18,21,23]
private noncomputable def box120 : List (Fin 29) := [1,11,12,15,17,22,27]
private noncomputable def box121 : List (Fin 29) := [3,6,10,13,17,22,27]
private noncomputable def box122 : List (Fin 29) := [1,6,12,15,21,22,27]
private noncomputable def box123 : List (Fin 29) := [3,8,12,15,17,22,25]
private noncomputable def box124 : List (Fin 29) := [1,6,12,13,18,23,28]
private noncomputable def box125 : List (Fin 29) := [3,6,13,16,18,22,25]
private noncomputable def box126 : List (Fin 29) := [1,9,13,18,19,23,25]
private noncomputable def box127 : List (Fin 29) := [1,5,10,17,21,23,27]
private noncomputable def box128 : List (Fin 29) := [5,10,13,15,18,20,23]
private noncomputable def box129 : List (Fin 29) := [1,8,11,17,18,22,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(232,box14),(1015,box115),(348,box116),(29,box117),(58,box118),(928,box15),(348,box119),(145,box120),(464,box121),(29,box122),(232,box123),(87,box124),(87,box125),(58,box126),(58,box127),(29,box128),(58,box129)] [] 1015
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box130 : List (Fin 29) := [2,8,12,15,16,20,23]
private noncomputable def pos23 := box130 :: pos21
private noncomputable def neg23 := box130 :: neg6
private noncomputable def mask23 := fullMask 1 box130 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box130 ||| a) eq21
private noncomputable def box131 : List (Fin 29) := [1,5,12,15,19,22,28]
private noncomputable def box132 : List (Fin 29) := [4,9,13,15,17,18,26]
private noncomputable def box133 : List (Fin 29) := [4,9,12,16,17,19,25]
private noncomputable def box134 : List (Fin 29) := [3,6,10,13,18,21,27]
private noncomputable def box135 : List (Fin 29) := [4,6,11,13,18,21,26]
private noncomputable def box136 : List (Fin 29) := [4,6,9,13,19,22,26]
private noncomputable def box137 : List (Fin 29) := [1,7,11,15,19,22,27]
private noncomputable def box138 : List (Fin 29) := [3,6,15,17,19,22,24]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(29,box131),(58,box132),(29,box133),(348,box14),(29,box16),(377,box34),(406,box130),(29,box134),(29,box135),(290,box136),(29,box137),(29,box138)] [] 406
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box139 : List (Fin 29) := [1,3,5,10,21,22,28]
private noncomputable def pos25 := box139 :: pos23
private noncomputable def neg25 := box139 :: neg6
private noncomputable def mask25 := fullMask 1 box139 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box139 ||| a) eq23
private noncomputable def box140 : List (Fin 29) := [2,7,9,15,16,23,27]
private noncomputable def box141 : List (Fin 29) := [2,6,8,14,18,23,27]
private noncomputable def box142 : List (Fin 29) := [2,6,9,13,18,23,27]
private noncomputable def box143 : List (Fin 29) := [2,8,11,15,19,22,25]
private noncomputable def box144 : List (Fin 29) := [4,7,11,15,18,20,25]
private noncomputable def box145 : List (Fin 29) := [6,8,13,14,16,19,25]
private noncomputable def box146 : List (Fin 29) := [6,8,13,15,17,19,24]
private noncomputable def box147 : List (Fin 29) := [1,8,11,16,19,21,27]
private noncomputable def box148 : List (Fin 29) := [6,8,10,13,16,18,27]
private noncomputable def box149 : List (Fin 29) := [2,7,11,15,18,20,27]
private noncomputable def box150 : List (Fin 29) := [4,9,12,15,17,19,25]
private noncomputable def box151 : List (Fin 29) := [8,9,12,15,18,19,23]
private noncomputable def box152 : List (Fin 29) := [8,9,11,16,17,20,23]
private noncomputable def box153 : List (Fin 29) := [3,7,9,13,17,21,27]
private noncomputable def box154 : List (Fin 29) := [2,7,11,16,18,23,25]
private noncomputable def box155 : List (Fin 29) := [3,7,8,13,17,22,27]
private noncomputable def box156 : List (Fin 29) := [2,8,9,16,18,22,26]
private noncomputable def box157 : List (Fin 29) := [3,9,11,15,16,19,27]
private noncomputable def box158 : List (Fin 29) := [2,6,11,13,17,22,27]
private noncomputable def box159 : List (Fin 29) := [6,7,11,15,18,19,25]
private noncomputable def box160 : List (Fin 29) := [1,7,11,15,19,23,26]
private noncomputable def box161 : List (Fin 29) := [1,6,11,15,18,23,27]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(1102,box13),(319,box34),(116,box140),(145,box141),(377,box142),(1102,box139),(58,box143),(29,box144),(290,box145),(319,box146),(116,box147),(116,box148),(116,box149),(290,box150),(29,box151),(174,box152),(203,box153),(377,box154),(29,box155),(145,box156),(87,box157),(87,box158),(58,box159),(174,box160),(29,box161)] [] 1421
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box162 : List (Fin 29) := [2,6,11,14,19,21,24]
private noncomputable def pos27 := box162 :: pos25
private noncomputable def neg27 := box162 :: neg6
private noncomputable def mask27 := fullMask 1 box162 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box162 ||| a) eq25
private noncomputable def box163 : List (Fin 29) := [4,9,12,15,18,21,23]
private noncomputable def box164 : List (Fin 29) := [3,4,8,14,18,22,28]
private noncomputable def box165 : List (Fin 29) := [3,5,8,13,20,23,26]
private noncomputable def box166 : List (Fin 29) := [3,6,8,13,19,23,26]
private noncomputable def box167 : List (Fin 29) := [3,6,9,13,17,23,26]
private noncomputable def box168 : List (Fin 29) := [1,4,11,15,18,23,28]
private noncomputable def box169 : List (Fin 29) := [1,8,11,15,16,23,27]
private noncomputable def box170 : List (Fin 29) := [1,8,12,13,17,21,28]
private noncomputable def box171 : List (Fin 29) := [1,7,13,16,18,22,26]
private noncomputable def box172 : List (Fin 29) := [3,7,9,13,18,20,27]
private noncomputable def box173 : List (Fin 29) := [1,4,13,16,21,22,27]
private noncomputable def box174 : List (Fin 29) := [2,5,9,15,18,22,27]
private noncomputable def box175 : List (Fin 29) := [3,7,9,12,16,22,27]
private noncomputable def box176 : List (Fin 29) := [1,4,12,15,20,23,27]
private noncomputable def box177 : List (Fin 29) := [3,8,12,15,18,20,25]
private noncomputable def box178 : List (Fin 29) := [2,4,12,15,19,23,26]
private noncomputable def box179 : List (Fin 29) := [3,5,11,13,18,22,26]
private noncomputable def box180 : List (Fin 29) := [4,8,10,13,16,22,25]
private noncomputable def box181 : List (Fin 29) := [3,8,9,16,18,20,26]
private noncomputable def box182 : List (Fin 29) := [2,4,9,15,18,22,28]
private noncomputable def box183 : List (Fin 29) := [3,9,13,15,19,22,23]
private noncomputable def box184 : List (Fin 29) := [1,4,9,15,20,23,28]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(435,box15),(1624,box14),(4524,box13),(1479,box163),(24505,box162),(232,box164),(290,box165),(1247,box166),(4901,box167),(2175,box168),(2001,box169),(1682,box170),(24070,box34),(9338,box171),(2871,box172),(1363,box173),(3886,box174),(6612,box175),(12296,box176),(2059,box177),(2001,box178),(1972,box179),(4524,box180),(6380,box181),(261,box182),(2465,box183),(1798,box184)] [] 30653
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box185 : List (Fin 29) := [1,8,11,16,18,24,25]
private noncomputable def box186 : List (Fin 29) := [1,8,11,14,21,23,25]
private noncomputable def box187 : List (Fin 29) := [1,8,11,14,16,20,28]
private noncomputable def box188 : List (Fin 29) := [1,8,13,15,18,21,26]
private noncomputable def box189 : List (Fin 29) := [2,6,10,13,17,23,26]
private noncomputable def box190 : List (Fin 29) := [2,3,11,15,20,22,27]
private noncomputable def box191 : List (Fin 29) := [2,6,9,14,18,21,27]
private noncomputable def box192 : List (Fin 29) := [2,6,9,13,15,21,28]
private noncomputable def box193 : List (Fin 29) := [2,6,8,13,18,22,27]
private noncomputable def box194 : List (Fin 29) := [3,5,12,15,18,22,25]
private noncomputable def box195 : List (Fin 29) := [1,4,10,15,19,23,27]
private noncomputable def box196 : List (Fin 29) := [3,6,8,15,19,23,25]
private noncomputable def box197 : List (Fin 29) := [3,5,8,14,19,22,26]
private noncomputable def box198 : List (Fin 29) := [3,5,9,15,17,22,26]
private noncomputable def box199 : List (Fin 29) := [3,9,13,16,18,21,23]
private noncomputable def box200 : List (Fin 29) := [7,9,11,12,16,19,24]
private noncomputable def box201 : List (Fin 29) := [7,9,12,15,16,18,23]
private noncomputable def box202 : List (Fin 29) := [1,4,11,16,20,23,26]
private noncomputable def box203 : List (Fin 29) := [6,8,10,12,17,20,24]
private noncomputable def box204 : List (Fin 29) := [5,8,11,12,18,20,24]
private noncomputable def box205 : List (Fin 29) := [1,3,8,13,21,24,28]
private noncomputable def box206 : List (Fin 29) := [4,7,11,15,17,21,24]
private noncomputable def box207 : List (Fin 29) := [2,7,11,15,19,22,25]
private noncomputable def box208 : List (Fin 29) := [1,3,12,17,21,22,27]
private noncomputable def box209 : List (Fin 29) := [1,3,14,17,19,24,26]
private noncomputable def box210 : List (Fin 29) := [2,5,13,16,19,22,25]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(580,box185),(6873,box186),(5452,box187),(1160,box188),(2523,box15),(551,box189),(24621,box13),(38425,box34),(6206,box190),(11252,box191),(16124,box192),(25781,box193),(9367,box194),(16878,box195),(4669,box196),(10614,box197),(2494,box198),(16965,box199),(18473,box200),(261,box201),(19372,box202),(7192,box203),(203,box204),(3045,box205),(4698,box206),(3712,box207),(5452,box208),(6757,box209),(1943,box210)] [] 65569
private theorem checked29 : leaf29.checkCount tally 6 376740 mask27 pos27 neg6 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq27 checked29
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg6 := SignCertificate.splitExcludes box162 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg6 := SignCertificate.splitExcludes box139 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg6 := SignCertificate.splitExcludes box130 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg6 := SignCertificate.splitExcludes box115 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg6 := SignCertificate.splitExcludes box96 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg6 := SignCertificate.splitExcludes box82 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg6 := SignCertificate.splitExcludes box71 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg6 := SignCertificate.splitExcludes box55 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg6 := SignCertificate.splitExcludes box47 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg6 := SignCertificate.splitExcludes box38 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.splitExcludes box35 (by decide) ok9 ok8
private noncomputable def box211 : List (Fin 29) := [4,7,8,12,16,17,22]
private noncomputable def pos30 := box211 :: pos6
private noncomputable def neg30 := box211 :: neg1
private noncomputable def mask30 := fullMask 1 box211 ||| mask6
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box211 ||| a) eq6
private noncomputable def box212 : List (Fin 29) := [2,6,9,14,19,23,28]
private noncomputable def box213 : List (Fin 29) := [2,6,11,13,17,24,28]
private noncomputable def box214 : List (Fin 29) := [2,5,10,13,19,24,28]
private noncomputable def box215 : List (Fin 29) := [2,6,10,13,18,23,28]
private noncomputable def box216 : List (Fin 29) := [2,9,11,13,19,24,26]
private noncomputable def box217 : List (Fin 29) := [2,6,10,15,20,25,26]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(145,box15),(464,box211),(406,box14),(174,box13),(87,box16),(145,box212),(58,box213),(29,box214),(29,box215),(58,box216),(87,box217)] [] 406
private theorem checked31 : leaf31.checkCount tally 6 376740 mask6 pos6 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos6 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq6 checked31
private noncomputable def box218 : List (Fin 29) := [4,6,8,11,16,19,22]
private noncomputable def pos32 := box218 :: pos30
private noncomputable def neg32 := box218 :: neg1
private noncomputable def mask32 := fullMask 1 box218 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box218 ||| a) eq30
private noncomputable def box219 : List (Fin 29) := [1,7,13,14,18,24,28]
private noncomputable def box220 : List (Fin 29) := [2,7,9,13,18,23,28]
private noncomputable def box221 : List (Fin 29) := [2,8,13,15,17,23,26]
private noncomputable def box222 : List (Fin 29) := [2,9,12,15,17,23,26]
private noncomputable def box223 : List (Fin 29) := [2,5,15,17,18,25,26]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(203,box14),(232,box218),(116,box13),(29,box15),(58,box219),(116,box220),(29,box221),(29,box222),(29,box223)] [] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box224 : List (Fin 29) := [2,6,8,12,16,21,25]
private noncomputable def pos34 := box224 :: pos32
private noncomputable def neg34 := box224 :: neg1
private noncomputable def mask34 := fullMask 1 box224 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box224 ||| a) eq32
private noncomputable def box225 : List (Fin 29) := [5,7,11,15,16,23,25]
private noncomputable def box226 : List (Fin 29) := [1,9,11,15,20,23,27]
private noncomputable def box227 : List (Fin 29) := [1,9,11,17,18,22,28]
private noncomputable def box228 : List (Fin 29) := [8,10,13,15,18,20,23]
private noncomputable def box229 : List (Fin 29) := [4,10,14,15,19,22,23]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(116,box14),(29,box225),(377,box15),(783,box224),(174,box226),(29,box227),(116,box51),(29,box228),(290,box13),(29,box229)] [(290,box0)] 406
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box230 : List (Fin 29) := [2,7,10,13,16,18,21]
private noncomputable def pos36 := box230 :: pos34
private noncomputable def neg36 := box230 :: neg1
private noncomputable def mask36 := fullMask 1 box230 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box230 ||| a) eq34
private noncomputable def box231 : List (Fin 29) := [1,6,9,15,20,24,28]
private noncomputable def box232 : List (Fin 29) := [3,5,9,12,19,23,28]
private noncomputable def box233 : List (Fin 29) := [4,5,8,11,20,24,28]
private noncomputable def box234 : List (Fin 29) := [4,6,9,12,17,25,27]
private noncomputable def box235 : List (Fin 29) := [3,5,8,15,23,25,26]
private noncomputable def box236 : List (Fin 29) := [3,5,9,15,22,23,26]
private noncomputable def box237 : List (Fin 29) := [1,5,8,14,22,27,28]
private noncomputable def box238 : List (Fin 29) := [4,5,9,14,17,25,27]
private noncomputable def box239 : List (Fin 29) := [1,5,9,16,21,24,28]
private noncomputable def box240 : List (Fin 29) := [3,6,9,11,17,25,28]
private noncomputable def box241 : List (Fin 29) := [5,6,8,13,15,25,28]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(377,box14),(319,box16),(1015,box230),(174,box231),(145,box232),(58,box233),(232,box234),(29,box235),(29,box236),(435,box13),(87,box237),(145,box15),(116,box238),(87,box239),(29,box240),(87,box241)] [] 812
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box242 : List (Fin 29) := [1,4,7,13,18,21,26]
private noncomputable def pos38 := box242 :: pos36
private noncomputable def neg38 := box242 :: neg1
private noncomputable def mask38 : Nat := unionDigits% 29 1 1 seedMask [1,5,8,15,17,21,24] [2,4,9,11,13,17,27] [0,5,7,10,17,25,28] [4,7,8,12,16,17,22] [4,6,8,11,16,19,22] [2,6,8,12,16,21,25] [2,7,10,13,16,18,21] [1,4,7,13,18,21,26]
private theorem cached38 : fullMask 1 box242 ||| mask36 = mask38 := by decide +kernel
private theorem eq38 : fullUnion 1 pos38 = mask38 := (congrArg (fun a => fullMask 1 box242 ||| a) eq36).trans cached38
private noncomputable def box243 : List (Fin 29) := [6,7,9,11,16,25,27]
private noncomputable def box244 : List (Fin 29) := [3,9,11,14,17,23,25]
private noncomputable def box245 : List (Fin 29) := [3,8,12,14,17,23,25]
private noncomputable def box246 : List (Fin 29) := [6,8,12,15,16,23,24]
private noncomputable def box247 : List (Fin 29) := [6,8,11,12,17,23,25]
private noncomputable def box248 : List (Fin 29) := [2,6,11,12,17,24,28]
private noncomputable def box249 : List (Fin 29) := [2,9,12,15,20,22,25]
private noncomputable def box250 : List (Fin 29) := [2,7,12,15,20,24,25]
private noncomputable def box251 : List (Fin 29) := [3,7,9,12,15,25,28]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box243),(638,box242),(145,box14),(203,box244),(29,box245),(116,box246),(261,box15),(58,box247),(116,box248),(29,box249),(29,box250),(29,box251)] [] 406
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box252 : List (Fin 29) := [4,7,9,11,13,18,23]
private noncomputable def pos40 := box252 :: pos38
private noncomputable def neg40 := box252 :: neg1
private noncomputable def mask40 := fullMask 1 box252 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box252 ||| a) eq38
private noncomputable def box253 : List (Fin 29) := [2,7,14,17,19,22,25]
private noncomputable def box254 : List (Fin 29) := [2,6,8,15,17,25,28]
private noncomputable def box255 : List (Fin 29) := [3,6,8,15,17,22,28]
private noncomputable def box256 : List (Fin 29) := [2,5,13,17,21,22,26]
private noncomputable def box257 : List (Fin 29) := [2,6,15,16,17,24,26]
private noncomputable def box258 : List (Fin 29) := [2,8,11,14,17,22,27]
private noncomputable def box259 : List (Fin 29) := [2,6,12,16,20,22,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(174,box14),(116,box15),(58,box16),(203,box252),(29,box253),(58,box254),(29,box255),(29,box256),(58,box13),(29,box257),(29,box258),(29,box259)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box260 : List (Fin 29) := [1,4,8,11,15,22,27]
private noncomputable def pos42 := box260 :: pos40
private noncomputable def neg42 := box260 :: neg1
private noncomputable def mask42 := fullMask 1 box260 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box260 ||| a) eq40
private noncomputable def box261 : List (Fin 29) := [2,7,13,15,19,23,25]
private noncomputable def box262 : List (Fin 29) := [3,7,11,17,19,21,25]
private noncomputable def box263 : List (Fin 29) := [2,9,13,17,19,21,25]
private noncomputable def box264 : List (Fin 29) := [3,9,13,16,18,21,24]
private noncomputable def box265 : List (Fin 29) := [3,7,13,14,18,22,25]
private noncomputable def box266 : List (Fin 29) := [6,7,10,13,17,23,25]
private noncomputable def box267 : List (Fin 29) := [2,6,10,18,21,24,25]
private noncomputable def box268 : List (Fin 29) := [3,7,9,16,17,23,26]
private noncomputable def box269 : List (Fin 29) := [3,7,11,14,18,21,26]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(116,box15),(290,box260),(29,box261),(29,box262),(29,box263),(29,box78),(87,box13),(29,box264),(29,box265),(29,box266),(58,box267),(29,box268),(58,box269)] [] 203
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box270 : List (Fin 29) := [4,5,9,12,15,17,25]
private noncomputable def pos44 := box270 :: pos42
private noncomputable def neg44 := box270 :: neg1
private noncomputable def mask44 := fullMask 1 box270 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box270 ||| a) eq42
private noncomputable def box271 : List (Fin 29) := [2,7,12,13,19,23,26]
private noncomputable def box272 : List (Fin 29) := [2,6,11,13,19,23,27]
private noncomputable def box273 : List (Fin 29) := [2,8,10,14,18,20,28]
private noncomputable def box274 : List (Fin 29) := [3,7,13,16,18,22,24]
private noncomputable def box275 : List (Fin 29) := [2,7,12,13,16,22,28]
private noncomputable def box276 : List (Fin 29) := [2,8,11,16,19,21,26]
private noncomputable def box277 : List (Fin 29) := [2,6,11,16,20,22,26]
private noncomputable def box278 : List (Fin 29) := [2,6,8,13,20,23,28]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(174,box14),(203,box270),(116,box15),(116,box16),(29,box271),(29,box272),(29,box273),(29,box274),(29,box275),(29,box276),(29,box277),(29,box278)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box279 : List (Fin 29) := [2,4,11,12,15,20,25]
private noncomputable def pos46 := box279 :: pos44
private noncomputable def neg46 := box279 :: neg1
private noncomputable def mask46 := fullMask 1 box279 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box279 ||| a) eq44
private noncomputable def box280 : List (Fin 29) := [3,7,9,17,19,21,26]
private noncomputable def box281 : List (Fin 29) := [1,6,10,16,18,23,28]
private noncomputable def box282 : List (Fin 29) := [5,7,9,13,17,22,26]
private noncomputable def box283 : List (Fin 29) := [6,9,13,16,18,19,23]
private noncomputable def box284 : List (Fin 29) := [7,9,13,14,17,19,24]
private noncomputable def box285 : List (Fin 29) := [1,7,12,16,18,23,27]
private noncomputable def box286 : List (Fin 29) := [1,9,12,14,18,23,27]
private noncomputable def box287 : List (Fin 29) := [3,6,9,17,18,21,27]
private noncomputable def box288 : List (Fin 29) := [1,9,12,13,17,23,28]
private noncomputable def box289 : List (Fin 29) := [3,8,9,13,16,21,28]
private noncomputable def box290 : List (Fin 29) := [1,6,9,15,19,24,28]
private noncomputable def box291 : List (Fin 29) := [1,7,9,14,20,23,28]
private noncomputable def box292 : List (Fin 29) := [3,7,8,14,17,24,27]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(841,box14),(87,box280),(2987,box279),(1711,box15),(87,box281),(1711,box16),(841,box282),(29,box283),(348,box284),(319,box285),(406,box286),(87,box287),(29,box288),(290,box289),(464,box290),(58,box291),(986,box292)] [(348,box0)] 2639
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box293 : List (Fin 29) := [2,5,7,8,13,23,27]
private noncomputable def pos48 := box293 :: pos46
private noncomputable def neg48 := box293 :: neg1
private noncomputable def mask48 := fullMask 1 box293 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box293 ||| a) eq46
private noncomputable def box294 : List (Fin 29) := [3,9,11,15,18,22,24]
private noncomputable def box295 : List (Fin 29) := [1,8,11,16,17,22,28]
private noncomputable def box296 : List (Fin 29) := [3,9,11,14,18,21,25]
private noncomputable def box297 : List (Fin 29) := [1,12,16,17,19,22,25]
private noncomputable def box298 : List (Fin 29) := [1,4,11,17,18,25,28]
private noncomputable def box299 : List (Fin 29) := [3,8,10,15,18,22,25]
private noncomputable def box300 : List (Fin 29) := [4,6,11,15,17,21,26]
private noncomputable def box301 : List (Fin 29) := [3,6,14,15,17,21,26]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(203,box293),(145,box15),(145,box13),(58,box294),(29,box295),(58,box296),(58,box297),(29,box298),(58,box299),(29,box300),(29,box301)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box302 : List (Fin 29) := [3,5,7,9,13,16,28]
private noncomputable def pos50 := box302 :: pos48
private noncomputable def neg50 := box302 :: neg1
private noncomputable def mask50 := fullMask 1 box302 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box302 ||| a) eq48
private noncomputable def box303 : List (Fin 29) := [4,10,13,17,19,21,22]
private noncomputable def box304 : List (Fin 29) := [2,6,13,18,19,22,25]
private noncomputable def box305 : List (Fin 29) := [2,6,15,17,20,23,24]
private noncomputable def box306 : List (Fin 29) := [2,6,11,16,19,24,25]
private noncomputable def box307 : List (Fin 29) := [1,6,11,17,19,23,27]
private noncomputable def box308 : List (Fin 29) := [1,8,12,17,20,21,27]
private noncomputable def box309 : List (Fin 29) := [1,9,11,18,21,23,25]
private noncomputable def box310 : List (Fin 29) := [2,9,11,15,19,22,25]
private noncomputable def box311 : List (Fin 29) := [2,9,12,15,18,22,25]
private noncomputable def box312 : List (Fin 29) := [2,8,10,14,21,23,25]
private noncomputable def box313 : List (Fin 29) := [1,8,11,15,18,23,27]
private noncomputable def box314 : List (Fin 29) := [2,8,11,15,18,20,27]
private noncomputable def box315 : List (Fin 29) := [4,8,11,14,17,21,25]
private noncomputable def box316 : List (Fin 29) := [1,10,16,17,19,22,25]
private noncomputable def box317 : List (Fin 29) := [2,9,13,16,18,21,25]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(696,box14),(3306,box302),(116,box303),(638,box304),(58,box305),(377,box306),(841,box307),(1044,box308),(1131,box16),(290,box309),(1015,box310),(87,box311),(1914,box13),(348,box312),(377,box313),(87,box314),(58,box315),(58,box316),(435,box317)] [(261,box34)] 3045
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box318 : List (Fin 29) := [1,2,5,10,13,27,28]
private noncomputable def pos52 := box318 :: pos50
private noncomputable def neg52 := box318 :: neg1
private noncomputable def mask52 := fullMask 1 box318 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box318 ||| a) eq50
private noncomputable def box319 : List (Fin 29) := [4,9,11,16,17,20,24]
private noncomputable def box320 : List (Fin 29) := [4,7,12,15,17,22,24]
private noncomputable def box321 : List (Fin 29) := [7,9,12,16,17,21,22]
private noncomputable def box322 : List (Fin 29) := [3,7,13,15,19,20,25]
private noncomputable def box323 : List (Fin 29) := [3,7,11,15,18,21,25]
private noncomputable def box324 : List (Fin 29) := [3,9,13,16,18,19,25]
private noncomputable def box325 : List (Fin 29) := [3,9,12,16,19,21,23]
private noncomputable def box326 : List (Fin 29) := [5,9,14,15,18,19,23]
private noncomputable def box327 : List (Fin 29) := [4,8,9,14,18,22,25]
private noncomputable def box328 : List (Fin 29) := [6,8,9,15,19,21,24]
private noncomputable def box329 : List (Fin 29) := [4,8,9,16,18,21,25]
private noncomputable def box330 : List (Fin 29) := [3,6,9,16,19,23,25]
private noncomputable def box331 : List (Fin 29) := [4,8,14,16,17,21,23]
private noncomputable def box332 : List (Fin 29) := [6,8,12,15,17,20,23]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(3654,box318),(2320,box16),(1595,box319),(638,box320),(667,box321),(1334,box13),(493,box322),(2059,box323),(174,box324),(783,box325),(725,box145),(145,box326),(29,box327),(87,box328),(29,box329),(145,box330),(29,box331),(232,box332)] [] 3654
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box333 : List (Fin 29) := [1,3,6,11,17,25,27]
private noncomputable def pos54 := box333 :: pos52
private noncomputable def neg54 := box333 :: neg1
private noncomputable def mask54 : Nat := unionDigits% 29 1 1 mask38 [4,7,9,11,13,18,23] [1,4,8,11,15,22,27] [4,5,9,12,15,17,25] [2,4,11,12,15,20,25] [2,5,7,8,13,23,27] [3,5,7,9,13,16,28] [1,2,5,10,13,27,28] [1,3,6,11,17,25,27]
private theorem cached54 : fullMask 1 box333 ||| mask52 = mask54 := by decide +kernel
private theorem eq54 : fullUnion 1 pos54 = mask54 := (congrArg (fun a => fullMask 1 box333 ||| a) eq52).trans cached54
private noncomputable def box334 : List (Fin 29) := [4,8,9,12,18,22,26]
private noncomputable def box335 : List (Fin 29) := [2,7,8,14,17,23,28]
private noncomputable def box336 : List (Fin 29) := [2,7,8,13,19,22,28]
private noncomputable def box337 : List (Fin 29) := [4,7,13,15,18,20,24]
private noncomputable def box338 : List (Fin 29) := [2,9,14,15,20,21,24]
private noncomputable def box339 : List (Fin 29) := [2,8,11,15,18,21,26]
private noncomputable def box340 : List (Fin 29) := [2,9,13,14,17,21,26]
private noncomputable def box341 : List (Fin 29) := [5,9,10,14,16,22,24]
private noncomputable def box342 : List (Fin 29) := [2,5,9,12,20,23,28]
private noncomputable def box343 : List (Fin 29) := [4,7,12,15,19,22,23]
private noncomputable def box344 : List (Fin 29) := [2,4,10,14,18,23,28]
private noncomputable def box345 : List (Fin 29) := [4,9,10,15,19,22,23]
private noncomputable def box346 : List (Fin 29) := [7,9,12,15,16,20,23]
private noncomputable def box347 : List (Fin 29) := [5,9,13,15,16,21,23]
private noncomputable def box348 : List (Fin 29) := [7,9,10,15,18,20,23]
private noncomputable def box349 : List (Fin 29) := [5,8,10,16,18,21,23]
private noncomputable def box350 : List (Fin 29) := [5,9,10,13,18,21,24]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(29,box334),(116,box335),(638,box336),(1421,box333),(232,box337),(29,box338),(174,box16),(348,box339),(116,box340),(290,box341),(493,box15),(58,box342),(754,box13),(58,box343),(116,box344),(232,box345),(174,box346),(319,box347),(29,box348),(145,box349),(116,box350)] [] 1421
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box351 : List (Fin 29) := [1,4,12,15,17,21,25]
private noncomputable def pos56 := box351 :: pos54
private noncomputable def neg56 := box351 :: neg1
private noncomputable def mask56 := fullMask 1 box351 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box351 ||| a) eq54
private noncomputable def box352 : List (Fin 29) := [5,6,8,11,19,23,27]
private noncomputable def box353 : List (Fin 29) := [6,7,9,11,15,24,27]
private noncomputable def box354 : List (Fin 29) := [2,7,9,13,16,23,28]
private noncomputable def box355 : List (Fin 29) := [2,7,9,14,19,23,26]
private noncomputable def box356 : List (Fin 29) := [2,8,11,13,18,22,26]
private noncomputable def box357 : List (Fin 29) := [2,8,9,11,18,23,28]
private noncomputable def box358 : List (Fin 29) := [3,6,9,13,18,24,26]
private noncomputable def box359 : List (Fin 29) := [6,8,11,13,16,20,25]
private noncomputable def box360 : List (Fin 29) := [2,7,8,13,19,24,27]
private noncomputable def box361 : List (Fin 29) := [2,6,9,12,19,22,28]
private noncomputable def box362 : List (Fin 29) := [3,7,8,12,20,22,27]
private noncomputable def box363 : List (Fin 29) := [3,7,9,16,18,22,25]
private noncomputable def box364 : List (Fin 29) := [6,8,9,14,16,20,26]
private noncomputable def box365 : List (Fin 29) := [5,7,9,14,18,23,24]
private noncomputable def box366 : List (Fin 29) := [5,9,11,14,16,20,24]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(493,box15),(290,box16),(87,box13),(406,box14),(899,box351),(29,box352),(29,box353),(174,box354),(174,box355),(145,box356),(116,box357),(87,box358),(319,box359),(87,box360),(29,box361),(261,box362),(58,box363),(29,box364),(29,box365),(87,box366)] [(464,box0)] 812
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box367 : List (Fin 29) := [2,7,9,16,17,19,22]
private noncomputable def pos58 := box367 :: pos56
private noncomputable def neg58 := box367 :: neg1
private noncomputable def mask58 := fullMask 1 box367 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box367 ||| a) eq56
private noncomputable def box368 : List (Fin 29) := [5,6,11,14,15,20,27]
private noncomputable def box369 : List (Fin 29) := [4,5,8,13,18,21,28]
private noncomputable def box370 : List (Fin 29) := [1,5,11,13,18,25,28]
private noncomputable def box371 : List (Fin 29) := [5,6,8,15,18,23,25]
private noncomputable def box372 : List (Fin 29) := [4,5,8,11,18,23,28]
private noncomputable def box373 : List (Fin 29) := [4,5,10,13,16,23,27]
private noncomputable def box374 : List (Fin 29) := [3,6,12,13,16,23,26]
private noncomputable def box375 : List (Fin 29) := [3,6,10,13,14,23,28]
private noncomputable def box376 : List (Fin 29) := [1,7,8,13,22,23,28]
private noncomputable def box377 : List (Fin 29) := [1,6,11,12,20,23,28]
private noncomputable def box378 : List (Fin 29) := [4,8,11,13,15,23,25]
private noncomputable def box379 : List (Fin 29) := [3,6,8,14,15,23,28]
private noncomputable def box380 : List (Fin 29) := [1,6,8,13,21,24,28]
private noncomputable def box381 : List (Fin 29) := [5,8,11,12,15,21,26]
private noncomputable def box382 : List (Fin 29) := [6,8,10,12,15,21,26]
private noncomputable def box383 : List (Fin 29) := [3,6,8,11,20,23,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(522,box16),(11165,box367),(1363,box368),(6960,box14),(7395,box13),(667,box369),(5075,box370),(1189,box371),(1740,box372),(957,box373),(1015,box374),(1189,box375),(551,box376),(522,box377),(406,box378),(116,box379),(1305,box380),(174,box381),(2059,box382),(1885,box383)] [] 11165
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box384 : List (Fin 29) := [2,5,8,12,18,20,26]
private noncomputable def pos60 := box384 :: pos58
private noncomputable def neg60 := box384 :: neg1
private noncomputable def mask60 := fullMask 1 box384 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box384 ||| a) eq58
private noncomputable def box385 : List (Fin 29) := [3,6,11,14,17,23,25]
private noncomputable def box386 : List (Fin 29) := [3,7,11,14,16,23,25]
private noncomputable def box387 : List (Fin 29) := [1,7,9,14,19,22,28]
private noncomputable def box388 : List (Fin 29) := [1,6,11,14,17,23,28]
private noncomputable def box389 : List (Fin 29) := [4,6,12,13,17,22,25]
private noncomputable def box390 : List (Fin 29) := [4,7,11,13,17,21,25]
private noncomputable def box391 : List (Fin 29) := [4,8,9,14,16,23,25]
private noncomputable def box392 : List (Fin 29) := [1,9,13,15,19,23,25]
private noncomputable def box393 : List (Fin 29) := [6,9,12,15,16,19,23]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(203,box14),(29,box15),(203,box384),(29,box385),(29,box386),(116,box387),(58,box388),(58,box389),(58,box390),(29,box391),(29,box392),(29,box393)] [(29,box0)] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box394 : List (Fin 29) := [1,3,7,15,19,23,27]
private noncomputable def pos62 := box394 :: pos60
private noncomputable def neg62 := box394 :: neg1
private noncomputable def mask62 := fullMask 1 box394 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box394 ||| a) eq60
private noncomputable def box395 : List (Fin 29) := [2,6,9,12,16,24,28]
private noncomputable def box396 : List (Fin 29) := [1,5,11,13,17,25,28]
private noncomputable def box397 : List (Fin 29) := [4,6,11,13,18,21,25]
private noncomputable def box398 : List (Fin 29) := [5,8,9,14,17,21,24]
private noncomputable def box399 : List (Fin 29) := [2,8,12,14,17,21,26]
private noncomputable def box400 : List (Fin 29) := [5,6,9,14,17,22,25]
private noncomputable def box401 : List (Fin 29) := [2,6,11,15,18,22,26]
private noncomputable def box402 : List (Fin 29) := [2,5,8,15,18,22,28]
private noncomputable def box403 : List (Fin 29) := [2,8,12,16,18,21,25]
private noncomputable def box404 : List (Fin 29) := [2,9,11,16,18,22,24]
private noncomputable def box405 : List (Fin 29) := [5,8,9,13,16,22,25]
private noncomputable def box406 : List (Fin 29) := [4,7,10,13,17,21,25]
private noncomputable def box407 : List (Fin 29) := [1,6,11,13,18,22,28]
private noncomputable def box408 : List (Fin 29) := [5,8,9,12,17,20,26]
private noncomputable def box409 : List (Fin 29) := [2,8,11,12,17,20,28]
private noncomputable def box410 : List (Fin 29) := [6,8,11,13,15,18,26]
private noncomputable def box411 : List (Fin 29) := [2,6,9,11,18,23,28]
private noncomputable def box412 : List (Fin 29) := [2,6,10,11,17,23,28]
private noncomputable def box413 : List (Fin 29) := [4,6,11,14,17,21,25]
private noncomputable def box414 : List (Fin 29) := [5,6,9,12,17,22,26]
private noncomputable def box415 : List (Fin 29) := [2,5,8,12,18,25,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(261,box14),(551,box13),(406,box15),(116,box395),(957,box394),(29,box396),(29,box397),(58,box398),(174,box399),(58,box400),(203,box401),(58,box402),(58,box403),(232,box404),(319,box405),(522,box406),(232,box407),(87,box408),(29,box409),(87,box410),(232,box411),(29,box412),(116,box413),(116,box414),(87,box415)] [] 1218
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box416 : List (Fin 29) := [1,4,7,12,21,25,27]
private noncomputable def pos64 := box416 :: pos62
private noncomputable def neg64 := box416 :: neg1
private noncomputable def mask64 := fullMask 1 box416 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box416 ||| a) eq62
private noncomputable def box417 : List (Fin 29) := [2,5,8,13,18,23,28]
private noncomputable def box418 : List (Fin 29) := [3,8,10,15,16,19,26]
private noncomputable def box419 : List (Fin 29) := [3,6,11,13,18,23,24]
private noncomputable def box420 : List (Fin 29) := [4,9,11,13,17,20,23]
private noncomputable def box421 : List (Fin 29) := [3,9,11,14,17,21,23]
private noncomputable def box422 : List (Fin 29) := [2,6,11,15,17,22,26]
private noncomputable def box423 : List (Fin 29) := [1,6,9,13,17,24,28]
private noncomputable def box424 : List (Fin 29) := [5,8,10,14,15,19,25]
private noncomputable def box425 : List (Fin 29) := [3,7,9,14,17,22,25]
private noncomputable def box426 : List (Fin 29) := [2,7,11,15,17,23,25]
private noncomputable def box427 : List (Fin 29) := [3,8,9,15,17,23,24]
private noncomputable def box428 : List (Fin 29) := [2,8,11,15,18,22,24]
private noncomputable def box429 : List (Fin 29) := [1,6,10,13,18,22,28]
private noncomputable def box430 : List (Fin 29) := [3,6,9,13,16,23,26]
private noncomputable def box431 : List (Fin 29) := [1,7,12,14,18,23,26]
private noncomputable def box432 : List (Fin 29) := [1,7,13,15,17,23,26]
private noncomputable def box433 : List (Fin 29) := [2,6,8,12,17,23,28]
private noncomputable def box434 : List (Fin 29) := [1,6,13,14,17,23,27]
private noncomputable def box435 : List (Fin 29) := [3,6,8,14,18,22,26]
private noncomputable def box436 : List (Fin 29) := [6,8,11,13,15,18,25]
private noncomputable def box437 : List (Fin 29) := [4,9,12,14,17,19,23]
private noncomputable def box438 : List (Fin 29) := [2,8,9,14,17,19,28]
private noncomputable def box439 : List (Fin 29) := [5,8,11,13,18,19,23]
private noncomputable def box440 : List (Fin 29) := [2,9,13,15,18,20,24]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(4408,box417),(25636,box416),(1537,box418),(6960,box14),(23374,box15),(319,box419),(2581,box420),(2668,box421),(10614,box422),(3828,box423),(2146,box424),(6148,box425),(493,box426),(1885,box427),(12412,box428),(696,box429),(10353,box430),(2030,box431),(406,box432),(1102,box433),(4930,box13),(2117,box434),(4843,box435),(841,box436),(1566,box437),(1305,box438),(4785,box439),(4379,box440)] [(551,box0)] 34713
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box441 : List (Fin 29) := [1,7,10,13,14,22,28]
private noncomputable def box442 : List (Fin 29) := [1,7,9,16,19,24,25]
private noncomputable def box443 : List (Fin 29) := [1,7,9,15,20,22,26]
private noncomputable def box444 : List (Fin 29) := [5,6,8,12,15,18,28]
private noncomputable def box445 : List (Fin 29) := [5,6,8,14,17,19,26]
private noncomputable def box446 : List (Fin 29) := [4,6,8,12,16,20,27]
private noncomputable def box447 : List (Fin 29) := [3,5,9,15,18,20,26]
private noncomputable def box448 : List (Fin 29) := [3,5,10,15,17,22,24]
private noncomputable def box449 : List (Fin 29) := [5,8,11,13,16,19,22]
private noncomputable def box450 : List (Fin 29) := [2,8,12,14,18,21,23]
private noncomputable def box451 : List (Fin 29) := [4,6,7,11,17,23,26]
private noncomputable def box452 : List (Fin 29) := [2,6,9,14,18,23,25]
private noncomputable def box453 : List (Fin 29) := [1,5,11,16,18,23,26]
private noncomputable def box454 : List (Fin 29) := [2,4,7,11,18,25,28]
private noncomputable def box455 : List (Fin 29) := [1,5,9,13,17,23,28]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(957,box441),(87,box442),(145,box443),(116,box444),(232,box445),(580,box446),(319,box447),(261,box448),(1044,box14),(580,box13),(261,box449),(580,box450),(87,box451),(667,box452),(261,box453),(377,box454),(174,box455)] [] 1624
private theorem checked66 : leaf66.checkCount tally 6 376740 mask64 pos64 neg1 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq64 checked66
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg1 := SignCertificate.splitExcludes box416 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg1 := SignCertificate.splitExcludes box394 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg1 := SignCertificate.splitExcludes box384 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg1 := SignCertificate.splitExcludes box367 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg1 := SignCertificate.splitExcludes box351 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg1 := SignCertificate.splitExcludes box333 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg1 := SignCertificate.splitExcludes box318 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg1 := SignCertificate.splitExcludes box302 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg1 := SignCertificate.splitExcludes box293 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg1 := SignCertificate.splitExcludes box279 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg1 := SignCertificate.splitExcludes box270 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg1 := SignCertificate.splitExcludes box260 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg1 := SignCertificate.splitExcludes box252 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg1 := SignCertificate.splitExcludes box242 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg1 := SignCertificate.splitExcludes box230 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg1 := SignCertificate.splitExcludes box224 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg1 := SignCertificate.splitExcludes box218 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos6 neg1 := SignCertificate.splitExcludes box211 (by decide) ok32 ok31
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg1 := SignCertificate.splitExcludes box34 (by decide) ok30 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 neg1 := SignCertificate.splitExcludes box28 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.splitExcludes box17 (by decide) ok4 ok3
private noncomputable def box456 : List (Fin 29) := [1,5,7,15,18,21,25]
private noncomputable def pos67 := box456 :: pos1
private noncomputable def neg67 := box456 :: neg0
private noncomputable def mask67 := fullMask 1 box456 ||| mask1
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box456 ||| a) eq1
private noncomputable def box457 : List (Fin 29) := [3,6,11,13,17,23,27]
private noncomputable def box458 : List (Fin 29) := [4,9,12,13,20,23,24]
private noncomputable def box459 : List (Fin 29) := [2,8,9,13,20,22,28]
private noncomputable def box460 : List (Fin 29) := [3,6,9,12,19,22,28]
private noncomputable def box461 : List (Fin 29) := [3,9,11,13,17,22,26]
private noncomputable def box462 : List (Fin 29) := [3,7,11,12,17,23,27]
private noncomputable def box463 : List (Fin 29) := [4,9,10,12,17,23,26]
private noncomputable def box464 : List (Fin 29) := [4,7,9,12,17,23,27]
private noncomputable def box465 : List (Fin 29) := [2,8,11,14,17,23,27]
private noncomputable def box466 : List (Fin 29) := [2,8,11,13,16,23,28]
private noncomputable def box467 : List (Fin 29) := [4,8,11,14,19,23,24]
private noncomputable def box468 : List (Fin 29) := [2,8,11,12,19,22,28]
private noncomputable def box469 : List (Fin 29) := [2,8,10,13,19,23,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(290,box14),(1160,box456),(116,box457),(406,box13),(377,box15),(58,box458),(87,box459),(58,box460),(261,box461),(87,box462),(58,box463),(232,box464),(58,box465),(203,box466),(58,box215),(58,box467),(29,box468),(29,box469)] [(145,box16),(116,box0)] 812
private theorem checked68 : leaf68.checkCount tally 6 376740 mask1 pos1 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos1 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq1 checked68
private noncomputable def box470 : List (Fin 29) := [5,6,8,11,16,18,22]
private noncomputable def pos69 := box470 :: pos67
private noncomputable def neg69 := box470 :: neg0
private noncomputable def mask69 := fullMask 1 box470 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box470 ||| a) eq67
private noncomputable def box471 : List (Fin 29) := [2,8,9,13,19,22,28]
private noncomputable def box472 : List (Fin 29) := [2,7,9,16,19,23,27]
private noncomputable def box473 : List (Fin 29) := [2,4,13,15,17,25,28]
private noncomputable def box474 : List (Fin 29) := [2,7,12,16,18,23,26]
private noncomputable def box475 : List (Fin 29) := [2,7,11,13,16,23,28]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(203,box14),(232,box470),(174,box13),(58,box471),(29,box15),(58,box472),(29,box473),(29,box474),(29,box475)] [] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box476 : List (Fin 29) := [1,7,9,11,18,22,23]
private noncomputable def pos71 := box476 :: pos69
private noncomputable def neg71 := box476 :: neg0
private noncomputable def mask71 := fullMask 1 box476 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box476 ||| a) eq69
private noncomputable def box477 : List (Fin 29) := [3,6,8,13,16,25,28]
private noncomputable def box478 : List (Fin 29) := [3,5,8,14,17,24,28]
private noncomputable def box479 : List (Fin 29) := [2,6,8,12,19,25,28]
private noncomputable def box480 : List (Fin 29) := [2,6,12,14,19,25,26]
private noncomputable def box481 : List (Fin 29) := [2,5,8,17,21,25,27]
private noncomputable def box482 : List (Fin 29) := [2,6,13,16,19,21,27]
private noncomputable def box483 : List (Fin 29) := [2,6,13,15,16,25,27]
private noncomputable def box484 : List (Fin 29) := [4,6,12,15,17,21,26]
private noncomputable def box485 : List (Fin 29) := [3,5,8,16,19,24,27]
private noncomputable def box486 : List (Fin 29) := [3,6,8,15,17,26,27]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(261,box476),(58,box14),(116,box13),(87,box15),(29,box477),(58,box478),(29,box479),(29,box480),(29,box481),(29,box482),(29,box483),(87,box484),(29,box485),(29,box486)] [(58,box16)] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box487 : List (Fin 29) := [1,2,6,11,16,23,28]
private noncomputable def pos73 := box487 :: pos71
private noncomputable def neg73 := box487 :: neg0
private noncomputable def mask73 := fullMask 1 box487 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box487 ||| a) eq71
private noncomputable def box488 : List (Fin 29) := [5,8,9,13,17,22,26]
private noncomputable def box489 : List (Fin 29) := [4,7,9,15,17,22,26]
private noncomputable def box490 : List (Fin 29) := [6,8,9,15,19,21,25]
private noncomputable def box491 : List (Fin 29) := [5,8,12,14,17,20,25]
private noncomputable def box492 : List (Fin 29) := [5,9,12,15,19,22,23]
private noncomputable def box493 : List (Fin 29) := [3,7,12,15,18,22,25]
private noncomputable def box494 : List (Fin 29) := [4,9,11,13,19,21,25]
private noncomputable def box495 : List (Fin 29) := [4,9,12,13,17,19,27]
private noncomputable def box496 : List (Fin 29) := [4,8,12,13,18,19,27]
private noncomputable def box497 : List (Fin 29) := [2,8,13,17,19,22,25]
private noncomputable def box498 : List (Fin 29) := [3,8,9,13,20,21,27]
private noncomputable def box499 : List (Fin 29) := [3,7,13,15,18,20,26]
private noncomputable def box500 : List (Fin 29) := [5,8,10,15,19,20,25]
private noncomputable def box501 : List (Fin 29) := [5,7,10,15,18,21,25]
private noncomputable def box502 : List (Fin 29) := [5,9,15,17,19,20,23]
private noncomputable def box503 : List (Fin 29) := [5,7,9,17,18,22,25]
private noncomputable def box504 : List (Fin 29) := [5,8,9,15,18,22,25]
private noncomputable def box505 : List (Fin 29) := [3,9,13,17,18,19,26]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(2030,box14),(493,box488),(725,box489),(3190,box487),(464,box490),(145,box491),(464,box15),(1218,box13),(406,box492),(232,box493),(261,box494),(87,box495),(957,box496),(464,box497),(174,box498),(754,box499),(435,box500),(319,box501),(58,box502),(812,box503),(116,box504),(58,box505)] [(406,box6)] 3248
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box506 : List (Fin 29) := [2,6,8,11,13,22,25]
private noncomputable def pos75 := box506 :: pos73
private noncomputable def neg75 := box506 :: neg0
private noncomputable def mask75 := fullMask 1 box506 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box506 ||| a) eq73
private noncomputable def box507 : List (Fin 29) := [4,10,12,15,17,18,27]
private noncomputable def box508 : List (Fin 29) := [4,9,14,16,18,22,23]
private noncomputable def box509 : List (Fin 29) := [3,7,14,16,18,23,24]
private noncomputable def box510 : List (Fin 29) := [4,7,9,14,18,20,27]
private noncomputable def box511 : List (Fin 29) := [1,9,12,17,18,24,27]
private noncomputable def box512 : List (Fin 29) := [1,7,12,17,18,26,27]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(174,box14),(609,box506),(406,box15),(29,box507),(87,box508),(174,box13),(29,box509),(116,box510),(29,box511),(58,box512)] [(29,box0)] 406
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box513 : List (Fin 29) := [3,6,7,9,13,17,27]
private noncomputable def pos77 := box513 :: pos75
private noncomputable def neg77 := box513 :: neg0
private noncomputable def mask77 := fullMask 1 box513 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box513 ||| a) eq75
private noncomputable def box514 : List (Fin 29) := [2,8,12,14,22,23,25]
private noncomputable def box515 : List (Fin 29) := [2,7,11,15,18,23,26]
private noncomputable def box516 : List (Fin 29) := [2,11,14,15,18,22,25]
private noncomputable def box517 : List (Fin 29) := [4,8,11,15,17,23,24]
private noncomputable def box518 : List (Fin 29) := [2,8,11,17,21,22,25]
private noncomputable def box519 : List (Fin 29) := [1,11,14,18,22,23,25]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(203,box513),(203,box15),(174,box13),(58,box514),(29,box515),(29,box516),(29,box517),(87,box518),(29,box519)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box520 : List (Fin 29) := [1,5,7,11,16,19,28]
private noncomputable def pos79 := box520 :: pos77
private noncomputable def neg79 := box520 :: neg0
private noncomputable def mask79 : Nat := unionDigits% 29 1 1 seedMask [0,6,8,18,22,23,26] [1,5,7,15,18,21,25] [5,6,8,11,16,18,22] [1,7,9,11,18,22,23] [1,2,6,11,16,23,28] [2,6,8,11,13,22,25] [3,6,7,9,13,17,27] [1,5,7,11,16,19,28]
private theorem cached79 : fullMask 1 box520 ||| mask77 = mask79 := by decide +kernel
private theorem eq79 : fullUnion 1 pos79 = mask79 := (congrArg (fun a => fullMask 1 box520 ||| a) eq77).trans cached79
private noncomputable def box521 : List (Fin 29) := [2,6,10,17,18,22,27]
private noncomputable def box522 : List (Fin 29) := [2,6,12,14,17,23,27]
private noncomputable def box523 : List (Fin 29) := [2,6,9,13,20,24,27]
private noncomputable def box524 : List (Fin 29) := [4,8,9,15,18,22,25]
private noncomputable def box525 : List (Fin 29) := [4,6,10,13,17,23,26]
private noncomputable def box526 : List (Fin 29) := [2,9,10,13,20,23,26]
private noncomputable def box527 : List (Fin 29) := [6,8,10,13,17,21,25]
private noncomputable def box528 : List (Fin 29) := [2,8,13,17,20,21,25]
private noncomputable def box529 : List (Fin 29) := [2,6,12,16,22,23,25]
private noncomputable def box530 : List (Fin 29) := [3,6,11,16,18,23,25]
private noncomputable def box531 : List (Fin 29) := [4,9,12,15,18,22,23]
private noncomputable def box532 : List (Fin 29) := [3,6,9,16,18,23,26]
private noncomputable def box533 : List (Fin 29) := [2,6,13,15,18,23,26]
private noncomputable def box534 : List (Fin 29) := [3,8,9,13,20,22,26]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(58,box521),(145,box522),(377,box14),(29,box523),(609,box520),(232,box524),(29,box525),(232,box13),(58,box526),(87,box527),(145,box528),(58,box529),(58,box530),(116,box531),(29,box532),(116,box533),(145,box534)] [] 609
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box535 : List (Fin 29) := [3,6,9,12,15,18,23]
private noncomputable def pos81 := box535 :: pos79
private noncomputable def neg81 := box535 :: neg0
private noncomputable def mask81 := fullMask 1 box535 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box535 ||| a) eq79
private noncomputable def box536 : List (Fin 29) := [2,5,13,16,20,22,26]
private noncomputable def box537 : List (Fin 29) := [2,7,11,14,17,22,27]
private noncomputable def box538 : List (Fin 29) := [1,8,10,17,21,25,26]
private noncomputable def box539 : List (Fin 29) := [1,8,10,16,22,25,26]
private noncomputable def box540 : List (Fin 29) := [2,6,8,17,22,25,26]
private noncomputable def box541 : List (Fin 29) := [2,7,8,13,22,24,27]
private noncomputable def box542 : List (Fin 29) := [2,7,8,13,17,25,28]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(116,box14),(232,box535),(29,box536),(174,box15),(29,box537),(29,box538),(29,box539),(58,box13),(58,box540),(58,box541),(29,box542)] [] 203
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box543 : List (Fin 29) := [1,3,7,12,22,23,25]
private noncomputable def pos83 := box543 :: pos81
private noncomputable def neg83 := box543 :: neg0
private noncomputable def mask83 := fullMask 1 box543 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box543 ||| a) eq81
private noncomputable def box544 : List (Fin 29) := [6,8,11,16,18,19,24]
private noncomputable def box545 : List (Fin 29) := [2,9,11,15,18,21,26]
private noncomputable def box546 : List (Fin 29) := [5,8,9,15,17,19,27]
private noncomputable def box547 : List (Fin 29) := [4,8,9,13,18,21,26]
private noncomputable def box548 : List (Fin 29) := [2,8,11,13,17,24,26]
private noncomputable def box549 : List (Fin 29) := [6,8,11,14,16,18,27]
private noncomputable def box550 : List (Fin 29) := [2,6,8,15,18,23,28]
private noncomputable def box551 : List (Fin 29) := [2,6,9,13,17,24,28]
private noncomputable def box552 : List (Fin 29) := [5,8,11,15,17,20,24]
private noncomputable def box553 : List (Fin 29) := [2,8,11,15,17,22,26]
private noncomputable def box554 : List (Fin 29) := [2,6,11,16,17,24,26]
private noncomputable def box555 : List (Fin 29) := [4,6,9,13,18,21,27]
private noncomputable def box556 : List (Fin 29) := [4,6,10,15,17,21,26]
private noncomputable def box557 : List (Fin 29) := [2,8,10,14,18,21,27]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(58,box14),(1073,box543),(58,box544),(290,box545),(696,box15),(261,box546),(29,box547),(493,box13),(58,box548),(348,box549),(116,box550),(203,box551),(87,box552),(116,box553),(58,box554),(232,box555),(145,box556),(116,box557)] [(174,box16),(58,box0)] 1015
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box558 : List (Fin 29) := [1,3,6,11,17,23,28]
private noncomputable def pos85 := box558 :: pos83
private noncomputable def neg85 := box558 :: neg0
private noncomputable def mask85 := fullMask 1 box558 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box558 ||| a) eq83
private noncomputable def box559 : List (Fin 29) := [2,5,12,16,19,21,27]
private noncomputable def box560 : List (Fin 29) := [5,8,10,15,18,20,24]
private noncomputable def box561 : List (Fin 29) := [4,9,10,16,19,20,24]
private noncomputable def box562 : List (Fin 29) := [7,9,10,16,18,19,24]
private noncomputable def box563 : List (Fin 29) := [6,7,10,16,19,20,24]
private noncomputable def box564 : List (Fin 29) := [5,7,9,15,16,21,26]
private noncomputable def box565 : List (Fin 29) := [2,7,12,15,18,21,26]
private noncomputable def box566 : List (Fin 29) := [2,8,14,15,18,20,26]
private noncomputable def box567 : List (Fin 29) := [5,9,11,13,18,19,25]
private noncomputable def box568 : List (Fin 29) := [5,8,9,13,19,21,25]
private noncomputable def box569 : List (Fin 29) := [4,7,10,14,17,19,27]
private noncomputable def box570 : List (Fin 29) := [4,8,10,14,16,19,27]
private noncomputable def box571 : List (Fin 29) := [2,9,10,15,16,22,27]
private noncomputable def box572 : List (Fin 29) := [2,6,10,15,18,22,27]
private noncomputable def box573 : List (Fin 29) := [1,7,13,16,19,22,27]
private noncomputable def box574 : List (Fin 29) := [2,8,12,16,18,22,25]
private noncomputable def box575 : List (Fin 29) := [2,7,12,16,19,22,25]
private noncomputable def box576 : List (Fin 29) := [5,7,9,13,16,21,27]
private noncomputable def box577 : List (Fin 29) := [7,9,13,15,16,20,23]
private noncomputable def box578 : List (Fin 29) := [5,8,12,13,16,20,25]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(58,box559),(406,box14),(2262,box558),(87,box560),(29,box561),(29,box562),(29,box563),(493,box564),(58,box565),(58,box566),(1856,box13),(174,box15),(174,box567),(1334,box568),(174,box569),(145,box570),(116,box571),(1247,box572),(174,box573),(783,box574),(116,box575),(87,box576),(174,box577),(29,box578)] [] 2436
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box579 : List (Fin 29) := [1,6,11,12,15,19,26]
private noncomputable def pos87 := box579 :: pos85
private noncomputable def neg87 := box579 :: neg0
private noncomputable def mask87 := fullMask 1 box579 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box579 ||| a) eq85
private noncomputable def box580 : List (Fin 29) := [2,6,8,14,18,23,28]
private noncomputable def box581 : List (Fin 29) := [2,7,8,15,17,23,28]
private noncomputable def box582 : List (Fin 29) := [2,7,8,16,21,22,27]
private noncomputable def box583 : List (Fin 29) := [2,4,8,16,21,23,28]
private noncomputable def box584 : List (Fin 29) := [4,7,9,16,18,21,25]
private noncomputable def box585 : List (Fin 29) := [3,8,9,17,18,22,25]
private noncomputable def box586 : List (Fin 29) := [5,8,9,14,18,23,24]
private noncomputable def box587 : List (Fin 29) := [4,8,9,13,17,24,25]
private noncomputable def box588 : List (Fin 29) := [2,5,13,17,20,23,25]
private noncomputable def box589 : List (Fin 29) := [3,5,9,13,18,22,28]
private noncomputable def box590 : List (Fin 29) := [4,5,8,17,18,22,27]
private noncomputable def box591 : List (Fin 29) := [3,5,8,14,20,23,27]
private noncomputable def box592 : List (Fin 29) := [2,7,9,13,17,23,28]
private noncomputable def box593 : List (Fin 29) := [4,7,9,14,18,22,25]
private noncomputable def box594 : List (Fin 29) := [5,7,12,13,17,22,24]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(2233,box14),(3161,box579),(261,box580),(116,box581),(58,box582),(812,box583),(1131,box584),(435,box585),(145,box586),(290,box587),(899,box588),(812,box15),(261,box589),(522,box590),(116,box591),(493,box592),(290,box593),(290,box278),(290,box594)] [] 3045
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box595 : List (Fin 29) := [3,4,6,11,17,21,25]
private noncomputable def pos89 := box595 :: pos87
private noncomputable def neg89 := box595 :: neg0
private noncomputable def mask89 := fullMask 1 box595 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box595 ||| a) eq87
private noncomputable def box596 : List (Fin 29) := [1,8,13,15,19,22,27]
private noncomputable def box597 : List (Fin 29) := [2,8,9,13,16,23,28]
private noncomputable def box598 : List (Fin 29) := [2,7,10,13,18,24,26]
private noncomputable def box599 : List (Fin 29) := [2,7,10,14,17,22,27]
private noncomputable def box600 : List (Fin 29) := [2,8,9,14,17,23,27]
private noncomputable def box601 : List (Fin 29) := [1,7,12,15,18,22,28]
private noncomputable def box602 : List (Fin 29) := [2,7,10,15,18,22,26]
private noncomputable def box603 : List (Fin 29) := [1,9,10,16,19,23,27]
private noncomputable def box604 : List (Fin 29) := [5,7,9,15,18,22,24]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(203,box595),(87,box596),(58,box15),(87,box597),(29,box598),(145,box13),(29,box599),(29,box600),(58,box601),(29,box602),(58,box603),(29,box604)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box605 : List (Fin 29) := [1,8,9,16,17,21,23]
private noncomputable def pos91 := box605 :: pos89
private noncomputable def neg91 := box605 :: neg0
private noncomputable def mask91 := fullMask 1 box605 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box605 ||| a) eq89
private noncomputable def box606 : List (Fin 29) := [2,5,8,13,19,24,28]
private noncomputable def box607 : List (Fin 29) := [4,7,11,13,16,22,25]
private noncomputable def box608 : List (Fin 29) := [5,6,10,13,19,20,26]
private noncomputable def box609 : List (Fin 29) := [2,5,7,14,18,25,28]
private noncomputable def box610 : List (Fin 29) := [3,7,12,14,19,20,25]
private noncomputable def box611 : List (Fin 29) := [3,5,7,12,18,25,28]
private noncomputable def box612 : List (Fin 29) := [3,7,8,12,20,25,26]
private noncomputable def box613 : List (Fin 29) := [3,6,8,12,19,22,28]
private noncomputable def box614 : List (Fin 29) := [2,6,11,12,15,25,28]
private noncomputable def box615 : List (Fin 29) := [2,6,11,13,18,22,27]
private noncomputable def box616 : List (Fin 29) := [4,6,11,15,19,20,25]
private noncomputable def box617 : List (Fin 29) := [3,7,8,11,18,25,27]
private noncomputable def box618 : List (Fin 29) := [5,8,11,13,15,22,25]
private noncomputable def box619 : List (Fin 29) := [2,7,12,15,19,22,25]
private noncomputable def box620 : List (Fin 29) := [6,7,10,13,15,21,26]
private noncomputable def box621 : List (Fin 29) := [6,7,12,13,18,19,25]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(580,box606),(2494,box14),(580,box607),(6380,box605),(522,box608),(2030,box15),(4669,box13),(957,box609),(580,box610),(1392,box611),(348,box612),(667,box613),(464,box614),(2987,box615),(841,box616),(609,box617),(609,box618),(812,box619),(754,box620),(58,box621)] [(203,box16),(2900,box0)] 6090
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box622 : List (Fin 29) := [3,5,8,12,15,21,25]
private noncomputable def pos93 := box622 :: pos91
private noncomputable def neg93 := box622 :: neg0
private noncomputable def mask93 := fullMask 1 box622 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box622 ||| a) eq91
private noncomputable def box623 : List (Fin 29) := [2,7,9,13,17,22,28]
private noncomputable def box624 : List (Fin 29) := [2,7,9,13,19,24,26]
private noncomputable def box625 : List (Fin 29) := [2,8,10,13,18,23,26]
private noncomputable def box626 : List (Fin 29) := [1,7,11,17,18,23,27]
private noncomputable def box627 : List (Fin 29) := [2,8,11,14,17,22,26]
private noncomputable def box628 : List (Fin 29) := [2,9,11,17,18,23,24]
private noncomputable def box629 : List (Fin 29) := [2,4,9,14,19,23,28]
private noncomputable def box630 : List (Fin 29) := [2,7,11,14,19,21,26]
private noncomputable def box631 : List (Fin 29) := [1,9,11,16,20,23,26]
private noncomputable def box632 : List (Fin 29) := [2,7,9,16,17,22,27]
private noncomputable def box633 : List (Fin 29) := [2,6,9,16,18,22,27]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(145,box14),(319,box13),(435,box15),(696,box622),(116,box623),(58,box624),(87,box625),(348,box626),(29,box627),(87,box628),(58,box629),(58,box630),(29,box631),(29,box632),(87,box633)] [(58,box0)] 609
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box634 : List (Fin 29) := [5,7,11,12,16,17,20]
private noncomputable def pos95 := box634 :: pos93
private noncomputable def neg95 := box634 :: neg0
private noncomputable def mask95 : Nat := unionDigits% 29 1 1 mask79 [3,6,9,12,15,18,23] [1,3,7,12,22,23,25] [1,3,6,11,17,23,28] [1,6,11,12,15,19,26] [3,4,6,11,17,21,25] [1,8,9,16,17,21,23] [3,5,8,12,15,21,25] [5,7,11,12,16,17,20]
private theorem cached95 : fullMask 1 box634 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box634 ||| a) eq93).trans cached95
private noncomputable def box635 : List (Fin 29) := [1,4,9,15,19,25,28]
private noncomputable def box636 : List (Fin 29) := [1,4,8,13,23,25,28]
private noncomputable def box637 : List (Fin 29) := [2,6,9,13,19,25,26]
private noncomputable def box638 : List (Fin 29) := [1,6,9,17,23,25,26]
private noncomputable def box639 : List (Fin 29) := [2,7,9,15,19,22,26]
private noncomputable def box640 : List (Fin 29) := [2,6,9,16,21,22,26]
private noncomputable def box641 : List (Fin 29) := [3,6,8,17,19,22,26]
private noncomputable def box642 : List (Fin 29) := [2,6,8,13,18,23,28]
private noncomputable def box643 : List (Fin 29) := [2,6,13,15,18,23,25]
private noncomputable def box644 : List (Fin 29) := [1,4,15,19,22,23,26]
private noncomputable def box645 : List (Fin 29) := [1,4,8,17,22,26,27]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(29,box15),(435,box634),(377,box14),(145,box635),(145,box636),(29,box637),(29,box638),(116,box639),(87,box640),(29,box641),(87,box642),(87,box643),(58,box644),(29,box645),(29,box13)] [(29,box0)] 406
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box646 : List (Fin 29) := [2,5,9,15,17,21,25]
private noncomputable def pos97 := box646 :: pos95
private noncomputable def neg97 := box646 :: neg0
private noncomputable def mask97 := fullMask 1 box646 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box646 ||| a) eq95
private noncomputable def box647 : List (Fin 29) := [4,6,8,11,19,22,27]
private noncomputable def box648 : List (Fin 29) := [3,6,8,13,18,22,27]
private noncomputable def box649 : List (Fin 29) := [4,8,11,13,16,22,24]
private noncomputable def box650 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def box651 : List (Fin 29) := [1,7,12,13,19,23,27]
private noncomputable def box652 : List (Fin 29) := [1,7,11,14,18,23,27]
private noncomputable def box653 : List (Fin 29) := [1,7,10,11,18,25,28]
private noncomputable def box654 : List (Fin 29) := [1,8,11,12,18,23,28]
private noncomputable def box655 : List (Fin 29) := [3,7,8,13,18,23,26]
private noncomputable def box656 : List (Fin 29) := [3,7,11,12,16,23,26]
private noncomputable def box657 : List (Fin 29) := [1,7,13,16,19,22,26]
private noncomputable def box658 : List (Fin 29) := [1,4,7,14,22,25,28]
private noncomputable def box659 : List (Fin 29) := [1,6,11,13,20,22,28]
private noncomputable def box660 : List (Fin 29) := [4,7,10,12,18,19,27]
private noncomputable def box661 : List (Fin 29) := [4,7,11,12,19,21,25]
private noncomputable def box662 : List (Fin 29) := [4,7,11,13,17,20,25]
private noncomputable def box663 : List (Fin 29) := [4,7,10,16,18,22,23]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(3306,box15),(1653,box14),(2552,box13),(5481,box646),(638,box647),(1305,box648),(1276,box649),(29,box650),(725,box651),(783,box652),(58,box653),(1392,box654),(1479,box655),(1044,box656),(406,box657),(493,box658),(232,box659),(377,box660),(29,box661),(29,box662),(58,box663)] [(638,box0)] 5481
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box664 : List (Fin 29) := [1,5,8,15,20,23,26]
private noncomputable def pos99 := box664 :: pos97
private noncomputable def neg99 := box664 :: neg0
private noncomputable def mask99 := fullMask 1 box664 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box664 ||| a) eq97
private noncomputable def box665 : List (Fin 29) := [4,6,11,15,18,22,23]
private noncomputable def box666 : List (Fin 29) := [2,6,9,13,18,22,27]
private noncomputable def box667 : List (Fin 29) := [4,7,12,14,16,19,25]
private noncomputable def box668 : List (Fin 29) := [4,8,11,12,16,21,25]
private noncomputable def box669 : List (Fin 29) := [2,4,9,10,18,25,28]
private noncomputable def box670 : List (Fin 29) := [1,6,11,16,19,23,26]
private noncomputable def box671 : List (Fin 29) := [2,7,12,16,18,22,24]
private noncomputable def box672 : List (Fin 29) := [2,6,11,13,17,23,26]
private noncomputable def box673 : List (Fin 29) := [2,6,9,12,17,22,28]
private noncomputable def box674 : List (Fin 29) := [3,7,11,13,17,22,25]
private noncomputable def box675 : List (Fin 29) := [4,7,11,14,17,19,25]
private noncomputable def box676 : List (Fin 29) := [3,7,9,12,17,19,28]
private noncomputable def box677 : List (Fin 29) := [3,8,12,15,18,19,24]
private noncomputable def box678 : List (Fin 29) := [1,7,11,13,18,21,28]
private noncomputable def box679 : List (Fin 29) := [1,4,12,15,18,22,28]
private noncomputable def box680 : List (Fin 29) := [4,8,12,15,16,18,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(145,box13),(638,box15),(1247,box664),(116,box665),(232,box423),(725,box666),(232,box667),(290,box668),(899,box14),(261,box669),(29,box670),(319,box671),(261,box672),(58,box673),(377,box674),(348,box675),(29,box437),(319,box676),(29,box677),(29,box678),(87,box679),(116,box680)] [(58,box16)] 1624
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box681 : List (Fin 29) := [1,7,12,17,18,22,25]
private noncomputable def box682 : List (Fin 29) := [1,7,12,15,19,21,26]
private noncomputable def box683 : List (Fin 29) := [1,7,12,14,19,24,25]
private noncomputable def box684 : List (Fin 29) := [2,7,10,11,16,25,26]
private noncomputable def box685 : List (Fin 29) := [1,5,6,9,22,26,28]
private noncomputable def box686 : List (Fin 29) := [1,5,6,13,19,25,28]
private noncomputable def box687 : List (Fin 29) := [7,9,10,11,16,19,24]
private noncomputable def box688 : List (Fin 29) := [7,9,10,11,16,21,23]
private noncomputable def box689 : List (Fin 29) := [6,9,10,11,16,22,23]
private noncomputable def box690 : List (Fin 29) := [2,3,8,13,21,24,27]
private noncomputable def box691 : List (Fin 29) := [1,3,9,13,21,24,28]
private noncomputable def box692 : List (Fin 29) := [1,3,11,13,22,24,27]
private noncomputable def box693 : List (Fin 29) := [0,3,9,15,22,25,28]
private noncomputable def box694 : List (Fin 29) := [4,6,9,16,18,20,24]
private noncomputable def box695 : List (Fin 29) := [3,6,8,14,18,21,26]
private noncomputable def box696 : List (Fin 29) := [5,8,9,14,16,17,26]
private noncomputable def box697 : List (Fin 29) := [3,4,6,9,18,25,28]
private noncomputable def box698 : List (Fin 29) := [4,8,11,14,17,18,23]
private noncomputable def box699 : List (Fin 29) := [4,5,7,10,21,22,27]
private noncomputable def box700 : List (Fin 29) := [2,5,7,15,20,22,27]
private noncomputable def box701 : List (Fin 29) := [3,6,12,15,17,19,25]
private noncomputable def box702 : List (Fin 29) := [2,5,9,12,15,25,27]
private noncomputable def box703 : List (Fin 29) := [1,3,12,15,17,25,27]
private noncomputable def box704 : List (Fin 29) := [2,6,9,13,15,23,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(1218,box681),(174,box682),(58,box683),(667,box684),(87,box685),(377,box686),(58,box687),(116,box688),(406,box689),(638,box690),(667,box691),(319,box692),(261,box693),(1189,box13),(116,box694),(841,box695),(87,box696),(58,box697),(1479,box698),(203,box699),(1595,box15),(551,box700),(116,box701),(145,box702),(145,box703),(1044,box704)] [] 3045
private theorem checked101 : leaf101.checkCount tally 6 376740 mask99 pos99 neg0 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq99 checked101
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg0 := SignCertificate.splitExcludes box664 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg0 := SignCertificate.splitExcludes box646 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.splitExcludes box634 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box622 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box605 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box595 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box579 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box558 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box543 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box535 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box520 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box513 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box506 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg0 := SignCertificate.splitExcludes box487 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg0 := SignCertificate.splitExcludes box476 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg0 := SignCertificate.splitExcludes box470 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box456 (by decide) ok69 ok68
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box16 (by decide) ok67 ok2
private noncomputable def box705 : List (Fin 29) := [1,5,8,12,17,22,25]
private noncomputable def pos102 := box705 :: pos0
private noncomputable def neg102 := box705 :: seedNeg
private noncomputable def mask102 := fullMask 1 box705 ||| mask0
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box705 ||| a) eq0
private noncomputable def box706 : List (Fin 29) := [4,6,13,16,19,20,26]
private noncomputable def box707 : List (Fin 29) := [4,8,10,14,18,19,28]
private noncomputable def box708 : List (Fin 29) := [4,7,10,15,18,19,28]
private noncomputable def box709 : List (Fin 29) := [7,10,14,16,19,20,23]
private noncomputable def box710 : List (Fin 29) := [2,7,13,16,19,20,28]
private noncomputable def box711 : List (Fin 29) := [4,7,11,14,16,20,28]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(203,box14),(29,box706),(377,box705),(29,box707),(29,box708),(29,box709),(29,box710),(116,box711)] [] 203
private theorem checked103 : leaf103.checkCount tally 6 376740 mask0 pos0 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos0 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq0 checked103
private noncomputable def box712 : List (Fin 29) := [2,4,6,11,16,20,25]
private noncomputable def pos104 := box712 :: pos102
private noncomputable def neg104 := box712 :: seedNeg
private noncomputable def mask104 := fullMask 1 box712 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box712 ||| a) eq102
private noncomputable def box713 : List (Fin 29) := [1,10,12,18,19,23,27]
private noncomputable def box714 : List (Fin 29) := [1,8,12,15,19,23,28]
private noncomputable def box715 : List (Fin 29) := [1,9,14,17,18,22,28]
private noncomputable def box716 : List (Fin 29) := [7,8,9,13,18,19,28]
private noncomputable def box717 : List (Fin 29) := [8,9,12,15,18,21,23]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(348,box712),(145,box14),(58,box713),(87,box714),(58,box715),(58,box716),(29,box717),(58,box13)] [] 203
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box718 : List (Fin 29) := [1,2,6,9,19,23,27]
private noncomputable def pos106 := box718 :: pos104
private noncomputable def neg106 := box718 :: seedNeg
private noncomputable def mask106 := fullMask 1 box718 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box718 ||| a) eq104
private noncomputable def box719 : List (Fin 29) := [3,5,11,14,17,22,28]
private noncomputable def box720 : List (Fin 29) := [5,8,12,15,16,18,28]
private noncomputable def box721 : List (Fin 29) := [7,8,11,14,16,18,28]
private noncomputable def box722 : List (Fin 29) := [3,8,13,16,17,22,25]
private noncomputable def box723 : List (Fin 29) := [5,8,11,13,18,21,25]
private noncomputable def box724 : List (Fin 29) := [9,13,15,16,18,21,22]
private noncomputable def box725 : List (Fin 29) := [3,8,11,13,17,20,28]
private noncomputable def box726 : List (Fin 29) := [3,7,10,12,17,22,28]
private noncomputable def box727 : List (Fin 29) := [5,7,10,15,16,19,28]
private noncomputable def box728 : List (Fin 29) := [5,8,10,13,16,22,26]
private noncomputable def box729 : List (Fin 29) := [5,9,11,14,16,18,28]
private noncomputable def box730 : List (Fin 29) := [3,7,10,13,17,21,28]
private noncomputable def box731 : List (Fin 29) := [3,7,11,15,18,21,26]
private noncomputable def box732 : List (Fin 29) := [8,11,16,17,18,21,22]
private noncomputable def box733 : List (Fin 29) := [4,7,11,15,17,22,25]
private noncomputable def box734 : List (Fin 29) := [5,7,11,13,18,22,25]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(1421,box718),(290,box14),(87,box719),(1131,box13),(174,box720),(87,box721),(464,box722),(232,box501),(319,box723),(58,box724),(87,box725),(116,box726),(203,box727),(145,box728),(145,box729),(232,box730),(145,box731),(145,box732),(290,box733),(116,box734)] [] 1421
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box735 : List (Fin 29) := [3,5,8,10,16,19,22]
private noncomputable def pos108 := box735 :: pos106
private noncomputable def neg108 := box735 :: seedNeg
private noncomputable def mask108 := fullMask 1 box735 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box735 ||| a) eq106
private noncomputable def box736 : List (Fin 29) := [2,7,12,17,18,21,27]
private noncomputable def box737 : List (Fin 29) := [1,7,8,17,21,25,28]
private noncomputable def box738 : List (Fin 29) := [2,6,9,15,18,23,28]
private noncomputable def box739 : List (Fin 29) := [1,6,12,16,18,25,28]
private noncomputable def box740 : List (Fin 29) := [2,7,12,13,17,25,27]
private noncomputable def box741 : List (Fin 29) := [2,7,11,13,17,23,28]
private noncomputable def box742 : List (Fin 29) := [1,9,13,15,20,23,27]
private noncomputable def box743 : List (Fin 29) := [1,9,11,17,18,23,28]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(58,box736),(58,box737),(203,box14),(464,box735),(406,box13),(174,box738),(29,box739),(116,box740),(58,box741),(29,box742),(87,box743)] [] 406
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def pos110 := box520 :: pos108
private noncomputable def neg110 := box520 :: seedNeg
private noncomputable def mask110 := fullMask 1 box520 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box520 ||| a) eq108
private noncomputable def box744 : List (Fin 29) := [4,8,12,17,20,22,23]
private noncomputable def box745 : List (Fin 29) := [5,6,10,17,18,22,25]
private noncomputable def box746 : List (Fin 29) := [8,9,13,15,18,20,23]
private noncomputable def box747 : List (Fin 29) := [2,9,13,15,20,22,25]
private noncomputable def box748 : List (Fin 29) := [4,6,9,16,18,22,26]
private noncomputable def box749 : List (Fin 29) := [2,6,10,16,21,23,26]
private noncomputable def box750 : List (Fin 29) := [2,6,10,18,20,23,26]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(203,box14),(58,box744),(319,box520),(58,box745),(116,box13),(87,box746),(29,box747),(29,box748),(29,box749),(29,box750)] [(116,box15)] 203
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box751 : List (Fin 29) := [0,5,14,17,19,23,25]
private noncomputable def pos112 := box751 :: pos110
private noncomputable def neg112 := box751 :: seedNeg
private noncomputable def mask112 := fullMask 1 box751 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box751 ||| a) eq110
private noncomputable def box752 : List (Fin 29) := [5,7,9,11,13,16,20]
private noncomputable def pos113 := box752 :: pos110
private noncomputable def neg113 := box752 :: neg112
private noncomputable def mask113 := fullMask 1 box752 ||| mask110
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box752 ||| a) eq110
private noncomputable def box753 : List (Fin 29) := [2,6,8,18,21,22,28]
private noncomputable def box754 : List (Fin 29) := [2,4,8,17,22,24,28]
private noncomputable def box755 : List (Fin 29) := [2,8,12,16,19,21,26]
private noncomputable def box756 : List (Fin 29) := [2,7,11,12,18,23,28]
private noncomputable def box757 : List (Fin 29) := [1,7,12,15,19,23,28]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(203,box14),(232,box752),(145,box751),(29,box753),(116,box754),(29,box755),(87,box13),(29,box756),(29,box757)] [(58,box0)] 203
private theorem checked114 : leaf114.checkCount tally 6 376740 mask110 pos110 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos110 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq110 checked114
private noncomputable def box758 : List (Fin 29) := [2,6,8,9,13,18,28]
private noncomputable def pos115 := box758 :: pos113
private noncomputable def neg115 := box758 :: neg112
private noncomputable def mask115 : Nat := unionDigits% 29 1 1 seedMask [0,5,10,16,19,20,28] [1,5,8,12,17,22,25] [2,4,6,11,16,20,25] [1,2,6,9,19,23,27] [3,5,8,10,16,19,22] [1,5,7,11,16,19,28] [5,7,9,11,13,16,20] [2,6,8,9,13,18,28]
private theorem cached115 : fullMask 1 box758 ||| mask113 = mask115 := by decide +kernel
private theorem eq115 : fullUnion 1 pos115 = mask115 := (congrArg (fun a => fullMask 1 box758 ||| a) eq113).trans cached115
private noncomputable def box759 : List (Fin 29) := [6,10,11,14,18,22,23]
private noncomputable def box760 : List (Fin 29) := [4,5,11,16,20,21,26]
private noncomputable def box761 : List (Fin 29) := [6,7,11,12,20,22,25]
private noncomputable def box762 : List (Fin 29) := [4,7,11,12,18,22,26]
private noncomputable def box763 : List (Fin 29) := [6,7,11,12,15,22,27]
private noncomputable def box764 : List (Fin 29) := [3,7,10,14,16,22,27]
private noncomputable def box765 : List (Fin 29) := [3,7,11,13,16,22,27]
private noncomputable def box766 : List (Fin 29) := [5,7,15,16,20,21,23]
private noncomputable def box767 : List (Fin 29) := [5,9,11,15,19,22,23]
private noncomputable def box768 : List (Fin 29) := [1,9,11,15,21,23,27]
private noncomputable def box769 : List (Fin 29) := [1,10,11,17,21,22,27]
private noncomputable def box770 : List (Fin 29) := [1,10,12,16,20,22,27]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(696,box14),(1102,box758),(29,box759),(174,box760),(522,box13),(928,box751),(87,box761),(319,box762),(29,box763),(203,box764),(116,box765),(29,box766),(87,box767),(29,box768),(87,box769),(58,box770)] [(87,box6),(203,box1)] 1015
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box771 : List (Fin 29) := [0,7,11,14,19,22,26]
private noncomputable def pos117 := box771 :: pos115
private noncomputable def neg117 := box771 :: neg112
private noncomputable def mask117 := fullMask 1 box771 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box771 ||| a) eq115
private noncomputable def box772 : List (Fin 29) := [4,5,8,11,13,17,25]
private noncomputable def pos118 := box772 :: pos115
private noncomputable def neg118 := box772 :: neg117
private noncomputable def mask118 := fullMask 1 box772 ||| mask115
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box772 ||| a) eq115
private noncomputable def box773 : List (Fin 29) := [1,7,9,19,20,23,28]
private noncomputable def box774 : List (Fin 29) := [1,6,12,16,19,23,28]
private noncomputable def box775 : List (Fin 29) := [2,7,13,16,19,20,27]
private noncomputable def box776 : List (Fin 29) := [2,7,14,16,17,20,28]
private noncomputable def box777 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def box778 : List (Fin 29) := [3,9,14,17,20,21,23]
private noncomputable def box779 : List (Fin 29) := [2,6,10,14,18,22,28]
private noncomputable def box780 : List (Fin 29) := [2,8,9,14,18,22,28]
private noncomputable def box781 : List (Fin 29) := [2,7,9,15,18,22,28]
private noncomputable def box782 : List (Fin 29) := [2,6,9,16,21,22,27]
private noncomputable def box783 : List (Fin 29) := [2,9,12,19,20,22,24]
private noncomputable def box784 : List (Fin 29) := [2,3,15,19,20,23,28]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(928,box14),(1102,box772),(203,box773),(203,box774),(58,box775),(87,box776),(406,box771),(232,box777),(58,box778),(87,box779),(145,box780),(261,box781),(29,box782),(87,box783),(29,box784),(290,box751)] [] 1015
private theorem checked119 : leaf119.checkCount tally 6 376740 mask115 pos115 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos115 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq115 checked119
private noncomputable def box785 : List (Fin 29) := [5,7,8,9,16,18,23]
private noncomputable def pos120 := box785 :: pos118
private noncomputable def neg120 := box785 :: neg117
private noncomputable def mask120 := fullMask 1 box785 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box785 ||| a) eq118
private noncomputable def box786 : List (Fin 29) := [2,6,11,13,17,25,27]
private noncomputable def box787 : List (Fin 29) := [2,6,12,17,19,20,28]
private noncomputable def box788 : List (Fin 29) := [1,6,13,17,19,22,28]
private noncomputable def box789 : List (Fin 29) := [2,4,12,17,19,22,28]
private noncomputable def box790 : List (Fin 29) := [3,6,11,15,17,22,26]
private noncomputable def box791 : List (Fin 29) := [2,6,10,13,19,22,28]
private noncomputable def box792 : List (Fin 29) := [2,11,14,16,17,22,25]
private noncomputable def box793 : List (Fin 29) := [2,10,12,16,17,21,26]
private noncomputable def box794 : List (Fin 29) := [2,11,12,15,17,20,27]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box786),(377,box14),(435,box785),(29,box787),(87,box788),(348,box13),(58,box789),(29,box790),(203,box791),(29,box792),(29,box793),(29,box794)] [] 406
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box795 : List (Fin 29) := [1,6,8,15,18,20,24]
private noncomputable def pos122 := box795 :: pos120
private noncomputable def neg122 := box795 :: neg117
private noncomputable def mask122 := fullMask 1 box795 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box795 ||| a) eq120
private noncomputable def box796 : List (Fin 29) := [4,5,10,12,17,23,28]
private noncomputable def box797 : List (Fin 29) := [3,9,10,13,16,23,26]
private noncomputable def box798 : List (Fin 29) := [3,9,11,13,16,22,26]
private noncomputable def box799 : List (Fin 29) := [2,5,12,13,20,22,28]
private noncomputable def box800 : List (Fin 29) := [4,5,10,13,16,23,28]
private noncomputable def box801 : List (Fin 29) := [4,5,9,13,17,23,28]
private noncomputable def box802 : List (Fin 29) := [2,9,11,13,17,22,27]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(145,box14),(319,box795),(116,box796),(87,box771),(29,box797),(29,box798),(29,box799),(29,box800),(29,box801),(58,box802),(29,box13)] [(58,box0)] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box803 : List (Fin 29) := [1,4,5,7,17,25,27]
private noncomputable def pos124 := box803 :: pos122
private noncomputable def neg124 := box803 :: neg117
private noncomputable def mask124 := fullMask 1 box803 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box803 ||| a) eq122
private noncomputable def box804 : List (Fin 29) := [2,6,10,13,17,23,28]
private noncomputable def box805 : List (Fin 29) := [6,9,13,15,16,22,23]
private noncomputable def box806 : List (Fin 29) := [3,9,13,16,19,20,24]
private noncomputable def box807 : List (Fin 29) := [2,10,12,13,16,21,28]
private noncomputable def box808 : List (Fin 29) := [2,6,12,15,18,23,26]
private noncomputable def box809 : List (Fin 29) := [6,8,12,15,19,20,23]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(58,box804),(87,box14),(203,box803),(116,box771),(29,box805),(58,box806),(58,box294),(58,box807),(58,box545),(29,box808),(87,box809)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box810 : List (Fin 29) := [0,4,7,16,21,24,26]
private noncomputable def pos126 := box810 :: pos124
private noncomputable def neg126 := box810 :: neg117
private noncomputable def mask126 := fullMask 1 box810 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box810 ||| a) eq124
private noncomputable def box811 : List (Fin 29) := [3,8,9,12,13,17,25]
private noncomputable def pos127 := box811 :: pos124
private noncomputable def neg127 := box811 :: neg126
private noncomputable def mask127 := fullMask 1 box811 ||| mask124
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box811 ||| a) eq124
private noncomputable def box812 : List (Fin 29) := [2,5,10,17,20,21,28]
private noncomputable def box813 : List (Fin 29) := [2,6,10,15,18,21,28]
private noncomputable def box814 : List (Fin 29) := [5,10,11,15,19,20,23]
private noncomputable def box815 : List (Fin 29) := [1,6,11,15,20,23,28]
private noncomputable def box816 : List (Fin 29) := [2,6,10,16,18,22,27]
private noncomputable def box817 : List (Fin 29) := [2,6,10,14,19,22,27]
private noncomputable def box818 : List (Fin 29) := [2,5,9,15,20,22,28]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(203,box811),(174,box810),(58,box771),(29,box812),(29,box813),(87,box751),(29,box814),(87,box815),(29,box13),(58,box816),(29,box817),(58,box818)] [(29,box0)] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask124 pos124 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos124 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq124 checked128
private noncomputable def box819 : List (Fin 29) := [1,8,11,13,16,20,25]
private noncomputable def pos129 := box819 :: pos127
private noncomputable def neg129 := box819 :: neg126
private noncomputable def mask129 := fullMask 1 box819 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box819 ||| a) eq127
private noncomputable def box820 : List (Fin 29) := [2,5,12,15,21,22,26]
private noncomputable def box821 : List (Fin 29) := [4,6,9,12,17,23,27]
private noncomputable def box822 : List (Fin 29) := [3,5,10,12,19,23,27]
private noncomputable def box823 : List (Fin 29) := [5,9,12,15,18,20,23]
private noncomputable def box824 : List (Fin 29) := [2,5,10,14,19,22,28]
private noncomputable def box825 : List (Fin 29) := [2,5,9,14,20,22,28]
private noncomputable def box826 : List (Fin 29) := [2,6,9,13,19,22,28]
private noncomputable def box827 : List (Fin 29) := [3,6,8,15,18,21,28]
private noncomputable def box828 : List (Fin 29) := [3,6,9,15,18,21,27]
private noncomputable def box829 : List (Fin 29) := [3,6,10,12,18,21,28]
private noncomputable def box830 : List (Fin 29) := [2,6,10,14,18,23,27]
private noncomputable def box831 : List (Fin 29) := [2,8,9,15,18,22,27]
private noncomputable def box832 : List (Fin 29) := [2,7,9,12,18,23,28]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(58,box820),(290,box14),(1450,box819),(290,box821),(203,box822),(928,box810),(174,box823),(377,box824),(116,box825),(290,box751),(116,box826),(232,box771),(116,box827),(290,box828),(319,box829),(87,box830),(58,box831),(174,box832)] [(522,box0)] 1218
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box833 : List (Fin 29) := [5,8,10,12,16,19,20]
private noncomputable def pos131 := box833 :: pos129
private noncomputable def neg131 := box833 :: neg126
private noncomputable def mask131 := fullMask 1 box833 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box833 ||| a) eq129
private noncomputable def box834 : List (Fin 29) := [3,6,9,12,15,24,28]
private noncomputable def box835 : List (Fin 29) := [1,9,12,15,18,23,27]
private noncomputable def box836 : List (Fin 29) := [2,6,11,13,17,23,27]
private noncomputable def box837 : List (Fin 29) := [2,6,9,13,18,22,28]
private noncomputable def box838 : List (Fin 29) := [1,6,11,14,17,25,28]
private noncomputable def box839 : List (Fin 29) := [1,3,13,15,20,25,28]
private noncomputable def box840 : List (Fin 29) := [2,4,9,14,20,23,28]
private noncomputable def box841 : List (Fin 29) := [1,7,11,15,18,23,28]
private noncomputable def box842 : List (Fin 29) := [2,6,9,15,20,23,26]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(812,box14),(1363,box833),(1131,box810),(29,box834),(116,box835),(290,box836),(754,box837),(58,box838),(377,box839),(290,box751),(87,box840),(348,box841),(87,box842)] [(435,box15),(261,box0)] 1218
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box843 : List (Fin 29) := [2,4,6,12,13,22,28]
private noncomputable def pos133 := box843 :: pos131
private noncomputable def neg133 := box843 :: neg126
private noncomputable def mask133 : Nat := unionDigits% 29 1 1 mask115 [4,5,8,11,13,17,25] [5,7,8,9,16,18,23] [1,6,8,15,18,20,24] [1,4,5,7,17,25,27] [3,8,9,12,13,17,25] [1,8,11,13,16,20,25] [5,8,10,12,16,19,20] [2,4,6,12,13,22,28]
private theorem cached133 : fullMask 1 box843 ||| mask131 = mask133 := by decide +kernel
private theorem eq133 : fullUnion 1 pos133 = mask133 := (congrArg (fun a => fullMask 1 box843 ||| a) eq131).trans cached133
private noncomputable def box844 : List (Fin 29) := [1,6,10,16,20,23,27]
private noncomputable def box845 : List (Fin 29) := [8,9,11,16,18,19,23]
private noncomputable def box846 : List (Fin 29) := [6,7,9,15,19,20,25]
private noncomputable def box847 : List (Fin 29) := [1,9,12,16,18,23,26]
private noncomputable def box848 : List (Fin 29) := [9,10,12,15,17,18,24]
private noncomputable def box849 : List (Fin 29) := [3,9,10,14,17,20,26]
private noncomputable def box850 : List (Fin 29) := [3,8,11,16,18,20,25]
private noncomputable def box851 : List (Fin 29) := [3,9,11,16,17,20,25]
private noncomputable def box852 : List (Fin 29) := [3,8,9,14,17,20,27]
private noncomputable def box853 : List (Fin 29) := [3,6,9,15,18,23,25]
private noncomputable def box854 : List (Fin 29) := [1,8,10,15,18,24,27]
private noncomputable def box855 : List (Fin 29) := [2,9,10,15,18,23,25]
private noncomputable def box856 : List (Fin 29) := [5,9,10,15,18,19,25]
private noncomputable def box857 : List (Fin 29) := [1,7,11,16,20,21,28]
private noncomputable def box858 : List (Fin 29) := [4,9,10,13,17,21,25]
private noncomputable def box859 : List (Fin 29) := [1,10,11,17,20,21,27]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(29,box844),(609,box845),(58,box13),(1682,box751),(2262,box810),(1827,box771),(1102,box14),(4350,box843),(116,box846),(203,box847),(58,box848),(319,box849),(1189,box850),(58,box851),(1682,box852),(319,box853),(1189,box854),(319,box855),(667,box856),(319,box857),(319,box858),(667,box859)] [] 4669
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box860 : List (Fin 29) := [3,5,9,13,17,20,24]
private noncomputable def pos135 := box860 :: pos133
private noncomputable def neg135 := box860 :: neg126
private noncomputable def mask135 := fullMask 1 box860 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box860 ||| a) eq133
private noncomputable def box861 : List (Fin 29) := [2,4,8,15,19,23,28]
private noncomputable def box862 : List (Fin 29) := [2,6,12,16,18,22,25]
private noncomputable def box863 : List (Fin 29) := [2,5,10,12,18,23,28]
private noncomputable def box864 : List (Fin 29) := [1,8,10,15,18,22,28]
private noncomputable def box865 : List (Fin 29) := [2,7,12,15,16,21,27]
private noncomputable def box866 : List (Fin 29) := [4,6,12,14,15,19,28]
private noncomputable def box867 : List (Fin 29) := [1,6,11,15,18,24,27]
private noncomputable def box868 : List (Fin 29) := [2,8,11,12,15,23,28]
private noncomputable def box869 : List (Fin 29) := [1,9,10,15,18,23,27]
private noncomputable def box870 : List (Fin 29) := [1,6,10,14,21,23,27]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(29,box861),(145,box771),(145,box810),(203,box860),(29,box862),(87,box863),(29,box864),(29,box865),(29,box866),(29,box867),(29,box868),(29,box869),(29,box870)] [] 203
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box871 : List (Fin 29) := [1,3,12,13,15,23,28]
private noncomputable def pos137 := box871 :: pos135
private noncomputable def neg137 := box871 :: neg126
private noncomputable def mask137 := fullMask 1 box871 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box871 ||| a) eq135
private noncomputable def box872 : List (Fin 29) := [2,8,10,12,18,21,27]
private noncomputable def box873 : List (Fin 29) := [1,5,11,16,18,22,28]
private noncomputable def box874 : List (Fin 29) := [4,6,9,11,18,20,28]
private noncomputable def box875 : List (Fin 29) := [1,5,9,11,20,25,28]
private noncomputable def box876 : List (Fin 29) := [6,8,10,15,18,19,24]
private noncomputable def box877 : List (Fin 29) := [2,8,10,15,19,23,24]
private noncomputable def box878 : List (Fin 29) := [2,5,10,16,19,23,25]
private noncomputable def box879 : List (Fin 29) := [1,8,10,18,20,23,25]
private noncomputable def box880 : List (Fin 29) := [4,8,10,14,17,20,25]
private noncomputable def box881 : List (Fin 29) := [3,6,9,16,17,20,27]
private noncomputable def box882 : List (Fin 29) := [3,6,8,11,17,24,27]
private noncomputable def box883 : List (Fin 29) := [5,9,12,16,17,20,22]
private noncomputable def box884 : List (Fin 29) := [5,9,11,15,19,20,22]
private noncomputable def box885 : List (Fin 29) := [3,5,9,17,19,20,27]
private noncomputable def box886 : List (Fin 29) := [3,5,8,11,19,22,28]
private noncomputable def box887 : List (Fin 29) := [5,8,11,12,18,20,25]
private noncomputable def box888 : List (Fin 29) := [5,8,10,14,18,20,24]
private noncomputable def box889 : List (Fin 29) := [5,8,11,14,17,19,25]
private noncomputable def box890 : List (Fin 29) := [5,6,9,14,17,19,27]
private noncomputable def box891 : List (Fin 29) := [5,6,10,14,17,21,25]
private noncomputable def box892 : List (Fin 29) := [2,6,11,17,19,21,25]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(10063,box771),(18154,box810),(13311,box666),(4756,box872),(1131,box873),(1102,box874),(4843,box875),(20329,box871),(493,box876),(493,box877),(5481,box878),(1914,box879),(8961,box880),(841,box881),(4089,box882),(2610,box883),(290,box884),(2146,box885),(812,box886),(522,box887),(4988,box888),(1189,box889),(3074,box890),(1131,box891),(4176,box892)] [] 28217
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box893 : List (Fin 29) := [3,5,9,14,17,20,28]
private noncomputable def box894 : List (Fin 29) := [3,4,8,12,19,23,27]
private noncomputable def box895 : List (Fin 29) := [5,8,11,13,15,20,25]
private noncomputable def box896 : List (Fin 29) := [1,5,8,11,20,25,28]
private noncomputable def box897 : List (Fin 29) := [2,5,11,15,18,20,27]
private noncomputable def box898 : List (Fin 29) := [2,5,11,16,18,22,25]
private noncomputable def box899 : List (Fin 29) := [1,6,10,13,18,23,28]
private noncomputable def box900 : List (Fin 29) := [1,6,9,12,18,24,28]
private noncomputable def box901 : List (Fin 29) := [4,8,9,13,15,19,27]
private noncomputable def box902 : List (Fin 29) := [1,5,10,17,19,22,27]
private noncomputable def box903 : List (Fin 29) := [2,6,11,13,17,21,27]
private noncomputable def box904 : List (Fin 29) := [3,6,10,13,15,21,27]
private noncomputable def box905 : List (Fin 29) := [2,7,9,13,16,22,27]
private noncomputable def box906 : List (Fin 29) := [2,6,9,13,17,22,27]
private noncomputable def box907 : List (Fin 29) := [3,8,12,14,17,19,25]
private noncomputable def box908 : List (Fin 29) := [2,7,10,15,19,21,25]
private noncomputable def box909 : List (Fin 29) := [2,5,8,12,17,24,28]
private noncomputable def box910 : List (Fin 29) := [1,5,10,15,19,22,28]
private noncomputable def box911 : List (Fin 29) := [5,9,12,14,16,19,23]
private noncomputable def box912 : List (Fin 29) := [2,4,10,15,20,23,25]
private noncomputable def box913 : List (Fin 29) := [2,8,10,12,19,20,27]
private noncomputable def box914 : List (Fin 29) := [4,9,10,12,15,20,26]
private noncomputable def box915 : List (Fin 29) := [3,9,12,15,17,20,23]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(3799,box893),(18560,box771),(3248,box894),(40194,box810),(11107,box14),(2291,box895),(17516,box896),(7308,box897),(14558,box898),(24998,box899),(6467,box900),(7656,box901),(812,box902),(2088,box903),(6438,box904),(8990,box193),(1073,box905),(13340,box906),(17806,box907),(2494,box908),(4553,box909),(4988,box910),(6496,box911),(7656,box912),(261,box913),(3567,box914),(19923,box915)] [] 62321
private theorem checked139 : leaf139.checkCount tally 6 376740 mask137 pos137 neg126 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq137 checked139
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg126 := SignCertificate.splitExcludes box871 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg126 := SignCertificate.splitExcludes box860 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg126 := SignCertificate.splitExcludes box843 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg126 := SignCertificate.splitExcludes box833 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg126 := SignCertificate.splitExcludes box819 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.splitExcludes box811 (by decide) ok129 ok128
private noncomputable def box916 : List (Fin 29) := [1,4,6,12,17,22,28]
private noncomputable def pos140 := box916 :: pos126
private noncomputable def neg140 := box916 :: neg117
private noncomputable def mask140 := fullMask 1 box916 ||| mask126
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box916 ||| a) eq126
private noncomputable def box917 : List (Fin 29) := [3,7,9,15,18,21,26]
private noncomputable def box918 : List (Fin 29) := [3,8,14,15,16,21,25]
private noncomputable def box919 : List (Fin 29) := [3,8,11,15,19,20,25]
private noncomputable def box920 : List (Fin 29) := [2,7,9,13,18,24,27]
private noncomputable def box921 : List (Fin 29) := [2,8,9,16,19,21,27]
private noncomputable def box922 : List (Fin 29) := [3,8,12,15,16,20,26]
private noncomputable def box923 : List (Fin 29) := [5,8,11,14,16,20,25]
private noncomputable def box924 : List (Fin 29) := [2,8,12,13,20,23,25]
private noncomputable def box925 : List (Fin 29) := [2,8,9,13,20,24,26]
private noncomputable def box926 : List (Fin 29) := [3,5,9,13,19,23,27]
private noncomputable def box927 : List (Fin 29) := [2,7,11,15,19,23,25]
private noncomputable def box928 : List (Fin 29) := [5,9,10,13,17,20,25]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(203,box104),(580,box14),(1015,box916),(174,box917),(58,box918),(29,box919),(174,box920),(203,box921),(116,box922),(29,box751),(406,box771),(290,box923),(145,box560),(29,box924),(116,box925),(58,box926),(290,box927),(290,box928)] [] 1015
private theorem checked141 : leaf141.checkCount tally 6 376740 mask126 pos126 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos126 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq126 checked141
private noncomputable def box929 : List (Fin 29) := [3,4,9,12,15,20,24]
private noncomputable def pos142 := box929 :: pos140
private noncomputable def neg142 := box929 :: neg117
private noncomputable def mask142 := fullMask 1 box929 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box929 ||| a) eq140
private noncomputable def box930 : List (Fin 29) := [1,6,10,17,18,24,28]
private noncomputable def box931 : List (Fin 29) := [2,6,8,15,18,25,27]
private noncomputable def box932 : List (Fin 29) := [1,8,13,16,18,21,28]
private noncomputable def box933 : List (Fin 29) := [1,8,12,15,18,23,27]
private noncomputable def box934 : List (Fin 29) := [1,5,8,17,21,25,28]
private noncomputable def box935 : List (Fin 29) := [2,7,9,13,18,23,27]
private noncomputable def box936 : List (Fin 29) := [2,6,9,15,18,23,27]
private noncomputable def box937 : List (Fin 29) := [1,6,13,16,19,23,27]
private noncomputable def box938 : List (Fin 29) := [2,6,12,13,17,23,27]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(29,box930),(29,box14),(464,box929),(29,box356),(377,box771),(29,box931),(58,box804),(58,box932),(29,box933),(261,box934),(29,box935),(203,box936),(29,box937),(58,box938)] [] 406
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box939 : List (Fin 29) := [1,6,11,13,17,20,25]
private noncomputable def pos144 := box939 :: pos142
private noncomputable def neg144 := box939 :: neg117
private noncomputable def mask144 : Nat := unionDigits% 29 1 1 mask115 [4,5,8,11,13,17,25] [5,7,8,9,16,18,23] [1,6,8,15,18,20,24] [1,4,5,7,17,25,27] [0,4,7,16,21,24,26] [1,4,6,12,17,22,28] [3,4,9,12,15,20,24] [1,6,11,13,17,20,25]
private theorem cached144 : fullMask 1 box939 ||| mask142 = mask144 := by decide +kernel
private theorem eq144 : fullUnion 1 pos144 = mask144 := (congrArg (fun a => fullMask 1 box939 ||| a) eq142).trans cached144
private noncomputable def box940 : List (Fin 29) := [2,5,9,16,21,22,27]
private noncomputable def box941 : List (Fin 29) := [2,5,9,15,21,24,26]
private noncomputable def box942 : List (Fin 29) := [4,6,9,12,16,23,27]
private noncomputable def box943 : List (Fin 29) := [3,8,9,12,16,23,27]
private noncomputable def box944 : List (Fin 29) := [5,7,9,12,16,23,26]
private noncomputable def box945 : List (Fin 29) := [4,8,10,15,19,22,23]
private noncomputable def box946 : List (Fin 29) := [3,5,10,14,19,22,26]
private noncomputable def box947 : List (Fin 29) := [2,5,9,13,19,23,28]
private noncomputable def box948 : List (Fin 29) := [2,5,9,14,18,23,28]
private noncomputable def box949 : List (Fin 29) := [2,4,8,16,19,24,28]
private noncomputable def box950 : List (Fin 29) := [4,8,12,15,17,21,23]
private noncomputable def box951 : List (Fin 29) := [3,5,8,15,18,22,28]
private noncomputable def box952 : List (Fin 29) := [4,7,8,16,18,21,26]
private noncomputable def box953 : List (Fin 29) := [3,5,8,16,18,23,27]
private noncomputable def box954 : List (Fin 29) := [4,8,9,12,17,22,26]
private noncomputable def box955 : List (Fin 29) := [4,7,8,12,18,21,28]
private noncomputable def box956 : List (Fin 29) := [2,5,10,15,19,22,27]
private noncomputable def box957 : List (Fin 29) := [4,7,10,12,16,22,26]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(58,box940),(29,box941),(522,box14),(841,box939),(87,box942),(87,box943),(87,box944),(87,box945),(87,box946),(29,box947),(377,box948),(319,box771),(261,box949),(29,box950),(87,box951),(145,box952),(29,box953),(58,box954),(58,box955),(29,box956),(87,box957)] [(29,box0)] 812
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box958 : List (Fin 29) := [2,5,6,9,16,23,28]
private noncomputable def pos146 := box958 :: pos144
private noncomputable def neg146 := box958 :: neg117
private noncomputable def mask146 := fullMask 1 box958 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box958 ||| a) eq144
private noncomputable def box959 : List (Fin 29) := [5,7,10,13,16,20,26]
private noncomputable def box960 : List (Fin 29) := [4,8,12,13,19,20,24]
private noncomputable def box961 : List (Fin 29) := [3,8,13,15,18,19,25]
private noncomputable def box962 : List (Fin 29) := [1,8,13,17,19,22,26]
private noncomputable def box963 : List (Fin 29) := [1,11,12,17,18,21,27]
private noncomputable def box964 : List (Fin 29) := [1,8,12,17,18,21,28]
private noncomputable def box965 : List (Fin 29) := [5,8,12,15,18,21,22]
private noncomputable def box966 : List (Fin 29) := [4,8,11,13,17,18,27]
private noncomputable def box967 : List (Fin 29) := [1,8,12,16,18,22,27]
private noncomputable def box968 : List (Fin 29) := [3,7,11,15,17,21,25]
private noncomputable def box969 : List (Fin 29) := [4,8,10,13,17,21,25]
private noncomputable def box970 : List (Fin 29) := [4,8,13,16,17,20,23]
private noncomputable def box971 : List (Fin 29) := [1,10,13,17,20,22,25]
private noncomputable def box972 : List (Fin 29) := [2,9,13,17,18,20,25]
private noncomputable def box973 : List (Fin 29) := [4,10,12,13,17,20,24]
private noncomputable def box974 : List (Fin 29) := [3,7,11,13,18,22,25]
private noncomputable def box975 : List (Fin 29) := [4,7,12,13,18,20,25]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(3277,box14),(58,box959),(5220,box958),(551,box960),(1160,box961),(783,box962),(1363,box13),(3074,box771),(1276,box963),(58,box964),(58,box965),(87,box966),(638,box967),(1421,box880),(203,box968),(406,box969),(116,box970),(87,box971),(58,box972),(29,box973),(638,box974),(1305,box975)] [] 5278
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box976 : List (Fin 29) := [0,1,6,11,22,27,28]
private noncomputable def pos148 := box976 :: pos146
private noncomputable def neg148 := box976 :: neg117
private noncomputable def mask148 := fullMask 1 box976 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box976 ||| a) eq146
private noncomputable def box977 : List (Fin 29) := [3,7,13,14,17,20,25]
private noncomputable def box978 : List (Fin 29) := [2,7,12,16,18,21,25]
private noncomputable def box979 : List (Fin 29) := [2,5,10,15,19,23,26]
private noncomputable def box980 : List (Fin 29) := [4,7,10,15,18,20,24]
private noncomputable def box981 : List (Fin 29) := [3,9,13,15,18,19,24]
private noncomputable def box982 : List (Fin 29) := [3,8,12,15,18,21,23]
private noncomputable def box983 : List (Fin 29) := [3,5,13,16,18,21,25]
private noncomputable def box984 : List (Fin 29) := [4,8,12,14,16,20,24]
private noncomputable def box985 : List (Fin 29) := [4,8,10,13,17,21,24]
private noncomputable def box986 : List (Fin 29) := [4,8,13,14,17,20,23]
private noncomputable def box987 : List (Fin 29) := [4,9,12,14,17,20,23]
private noncomputable def box988 : List (Fin 29) := [3,7,10,16,18,20,25]
private noncomputable def box989 : List (Fin 29) := [3,7,9,13,18,23,25]
private noncomputable def box990 : List (Fin 29) := [5,8,10,14,16,19,25]
private noncomputable def box991 : List (Fin 29) := [5,9,12,15,16,19,23]
private noncomputable def box992 : List (Fin 29) := [3,7,9,14,19,20,26]
private noncomputable def box993 : List (Fin 29) := [2,5,9,15,19,24,26]
private noncomputable def box994 : List (Fin 29) := [3,8,9,13,17,21,26]
private noncomputable def box995 : List (Fin 29) := [3,7,12,15,17,20,25]
private noncomputable def box996 : List (Fin 29) := [2,9,12,15,17,21,25]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(1827,box976),(174,box977),(667,box978),(609,box979),(174,box980),(29,box981),(203,box982),(232,box983),(464,box984),(522,box985),(261,box986),(261,box987),(87,box751),(290,box988),(232,box989),(232,box990),(174,box991),(203,box992),(145,box13),(493,box993),(377,box994),(87,box995),(58,box996)] [(232,box0)] 1827
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box997 : List (Fin 29) := [1,3,10,13,16,23,28]
private noncomputable def pos150 := box997 :: pos148
private noncomputable def neg150 := box997 :: neg117
private noncomputable def mask150 := fullMask 1 box997 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box997 ||| a) eq148
private noncomputable def box998 : List (Fin 29) := [4,5,8,17,20,22,25]
private noncomputable def box999 : List (Fin 29) := [2,7,11,16,18,21,25]
private noncomputable def box1000 : List (Fin 29) := [2,6,8,15,17,24,27]
private noncomputable def box1001 : List (Fin 29) := [5,8,11,12,18,19,25]
private noncomputable def box1002 : List (Fin 29) := [5,6,10,14,18,20,25]
private noncomputable def box1003 : List (Fin 29) := [4,7,9,15,18,21,24]
private noncomputable def box1004 : List (Fin 29) := [4,6,9,12,17,21,27]
private noncomputable def box1005 : List (Fin 29) := [5,6,9,12,18,23,25]
private noncomputable def box1006 : List (Fin 29) := [4,6,11,12,18,22,25]
private noncomputable def box1007 : List (Fin 29) := [1,5,8,18,20,25,27]
private noncomputable def box1008 : List (Fin 29) := [2,5,12,15,21,22,25]
private noncomputable def box1009 : List (Fin 29) := [2,6,11,17,20,22,24]
private noncomputable def box1010 : List (Fin 29) := [2,5,9,15,19,22,27]
private noncomputable def box1011 : List (Fin 29) := [4,6,8,17,19,21,25]
private noncomputable def box1012 : List (Fin 29) := [5,6,8,14,17,20,27]
private noncomputable def box1013 : List (Fin 29) := [3,8,9,14,18,21,25]
private noncomputable def box1014 : List (Fin 29) := [2,6,8,11,18,25,28]
private noncomputable def box1015 : List (Fin 29) := [5,8,9,14,18,20,24]
private noncomputable def box1016 : List (Fin 29) := [5,7,8,12,20,22,25]
private noncomputable def box1017 : List (Fin 29) := [4,8,11,12,18,21,24]
private noncomputable def box1018 : List (Fin 29) := [5,7,8,13,20,21,25]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(145,box998),(754,box14),(21605,box997),(7859,box999),(11948,box771),(5133,box1000),(580,box1001),(1131,box1002),(812,box1003),(7366,box1004),(1740,box1005),(899,box1006),(1740,box1007),(1102,box1008),(145,box1009),(7366,box1010),(10643,box13),(754,box435),(3451,box1011),(986,box1012),(232,box1013),(1740,box1014),(5829,box1015),(986,box1016),(29,box1017),(1740,box1018)] [] 23345
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box1019 : List (Fin 29) := [2,6,9,13,16,23,25]
private noncomputable def pos152 := box1019 :: pos150
private noncomputable def neg152 := box1019 :: neg117
private noncomputable def mask152 := fullMask 1 box1019 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box1019 ||| a) eq150
private noncomputable def box1020 : List (Fin 29) := [1,4,8,15,20,25,28]
private noncomputable def box1021 : List (Fin 29) := [3,7,8,12,17,22,27]
private noncomputable def box1022 : List (Fin 29) := [3,5,8,13,17,22,28]
private noncomputable def box1023 : List (Fin 29) := [3,7,9,12,17,20,27]
private noncomputable def box1024 : List (Fin 29) := [2,5,11,16,18,21,26]
private noncomputable def box1025 : List (Fin 29) := [4,5,10,15,17,20,26]
private noncomputable def box1026 : List (Fin 29) := [3,5,10,16,18,20,26]
private noncomputable def box1027 : List (Fin 29) := [1,4,11,17,18,24,28]
private noncomputable def box1028 : List (Fin 29) := [4,8,12,15,18,19,22]
private noncomputable def box1029 : List (Fin 29) := [4,8,11,14,17,19,23]
private noncomputable def box1030 : List (Fin 29) := [1,4,12,17,20,23,27]
private noncomputable def box1031 : List (Fin 29) := [5,6,8,12,18,21,26]
private noncomputable def box1032 : List (Fin 29) := [1,5,8,18,19,24,28]
private noncomputable def box1033 : List (Fin 29) := [4,7,8,12,18,21,26]
private noncomputable def box1034 : List (Fin 29) := [4,6,11,15,17,20,24]
private noncomputable def box1035 : List (Fin 29) := [4,7,11,13,17,20,24]
private noncomputable def box1036 : List (Fin 29) := [1,5,12,17,20,21,28]
private noncomputable def box1037 : List (Fin 29) := [4,5,10,12,17,20,28]
private noncomputable def box1038 : List (Fin 29) := [1,7,12,15,18,22,27]
private noncomputable def box1039 : List (Fin 29) := [1,8,12,15,18,21,27]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(2030,box771),(2784,box1019),(638,box1020),(319,box402),(116,box1021),(232,box1022),(464,box1023),(1943,box14),(145,box1024),(29,box1025),(493,box1026),(319,box1027),(348,box1028),(348,box1029),(116,box1030),(290,box1031),(522,box1032),(203,box1033),(174,box1034),(232,box1035),(435,box1036),(58,box13),(783,box1037),(203,box1038),(406,box1039)] [(174,box0)] 3248
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1040 : List (Fin 29) := [1,8,13,17,20,22,23]
private noncomputable def box1041 : List (Fin 29) := [1,8,13,15,16,22,26]
private noncomputable def box1042 : List (Fin 29) := [1,8,12,15,17,20,27]
private noncomputable def box1043 : List (Fin 29) := [3,5,6,13,21,24,26]
private noncomputable def box1044 : List (Fin 29) := [7,8,10,12,17,18,23]
private noncomputable def box1045 : List (Fin 29) := [2,4,9,12,19,23,28]
private noncomputable def box1046 : List (Fin 29) := [2,4,8,12,20,23,28]
private noncomputable def box1047 : List (Fin 29) := [2,4,10,12,19,22,28]
private noncomputable def box1048 : List (Fin 29) := [2,6,9,16,19,22,25]
private noncomputable def box1049 : List (Fin 29) := [2,6,9,15,18,22,26]
private noncomputable def box1050 : List (Fin 29) := [5,6,11,15,16,20,23]
private noncomputable def box1051 : List (Fin 29) := [5,8,9,11,15,17,28]
private noncomputable def box1052 : List (Fin 29) := [5,9,11,14,17,18,21]
private noncomputable def box1053 : List (Fin 29) := [5,6,11,14,16,21,23]
private noncomputable def box1054 : List (Fin 29) := [1,5,7,16,20,23,28]
private noncomputable def box1055 : List (Fin 29) := [1,5,7,18,21,23,27]
private noncomputable def box1056 : List (Fin 29) := [1,5,7,15,18,25,28]
private noncomputable def box1057 : List (Fin 29) := [1,6,8,10,20,25,28]
private noncomputable def box1058 : List (Fin 29) := [3,6,11,13,17,19,26]
private noncomputable def box1059 : List (Fin 29) := [5,8,10,11,16,19,25]
private noncomputable def box1060 : List (Fin 29) := [4,7,10,13,17,18,25]
private noncomputable def box1061 : List (Fin 29) := [5,7,11,13,17,19,22]
private noncomputable def box1062 : List (Fin 29) := [4,7,9,12,17,20,25]
private noncomputable def leaf154 : SignCertificate.Tree 29 := .leaf [(4582,box1040),(16269,box1041),(5684,box1042),(3074,box1043),(6931,box1044),(13514,box1045),(12151,box1046),(2349,box1047),(14848,box13),(16327,box1048),(8787,box1049),(7772,box666),(2552,box1050),(2987,box1051),(6090,box1052),(4292,box1053),(12412,box1054),(4466,box1055),(14239,box1056),(3248,box1057),(14848,box1058),(42978,box14),(9048,box1059),(3074,box771),(12615,box1060),(1740,box1061),(5423,box1062)] [] 60900
private theorem checked154 : leaf154.checkCount tally 6 376740 mask152 pos152 neg117 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf154 thresholdOK eq152 checked154
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 neg117 := SignCertificate.splitExcludes box1019 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 neg117 := SignCertificate.splitExcludes box997 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 neg117 := SignCertificate.splitExcludes box976 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 neg117 := SignCertificate.splitExcludes box958 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 neg117 := SignCertificate.splitExcludes box939 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 neg117 := SignCertificate.splitExcludes box929 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos126 neg117 := SignCertificate.splitExcludes box916 (by decide) ok142 ok141
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 neg117 := SignCertificate.splitExcludes box810 (by decide) ok140 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 neg117 := SignCertificate.splitExcludes box803 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 neg117 := SignCertificate.splitExcludes box795 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 neg117 := SignCertificate.splitExcludes box785 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.splitExcludes box772 (by decide) ok120 ok119
private noncomputable def box1063 : List (Fin 29) := [1,5,12,15,17,19,22]
private noncomputable def pos155 := box1063 :: pos117
private noncomputable def neg155 := box1063 :: neg112
private noncomputable def mask155 := fullMask 1 box1063 ||| mask117
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box1063 ||| a) eq117
private noncomputable def box1064 : List (Fin 29) := [4,7,8,16,18,22,26]
private noncomputable def box1065 : List (Fin 29) := [4,7,9,11,18,23,27]
private noncomputable def box1066 : List (Fin 29) := [2,7,9,10,21,26,28]
private noncomputable def box1067 : List (Fin 29) := [2,8,9,11,21,26,27]
private noncomputable def box1068 : List (Fin 29) := [6,8,10,11,16,25,26]
private noncomputable def box1069 : List (Fin 29) := [4,7,11,13,16,22,26]
private noncomputable def box1070 : List (Fin 29) := [2,7,8,11,20,26,28]
private noncomputable def box1071 : List (Fin 29) := [3,8,9,13,16,23,27]
private noncomputable def box1072 : List (Fin 29) := [4,7,9,14,16,20,28]
private noncomputable def box1073 : List (Fin 29) := [4,7,9,13,16,25,26]
private noncomputable def box1074 : List (Fin 29) := [2,6,9,11,20,25,28]
private noncomputable def box1075 : List (Fin 29) := [5,6,8,13,18,21,28]
private noncomputable def box1076 : List (Fin 29) := [2,6,8,11,22,25,28]
private noncomputable def box1077 : List (Fin 29) := [5,8,9,13,18,22,25]
private noncomputable def box1078 : List (Fin 29) := [4,7,8,13,18,25,26]
private noncomputable def leaf156 : SignCertificate.Tree 29 := .leaf [(2378,box14),(609,box1064),(435,box1065),(3393,box1063),(58,box1066),(116,box1067),(203,box1068),(174,box1069),(290,box1070),(348,box1071),(145,box1072),(261,box1073),(1189,box1074),(261,box13),(87,box1075),(232,box1076),(87,box1077),(667,box1078)] [] 2639
private theorem checked156 : leaf156.checkCount tally 6 376740 mask117 pos117 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 28 6 pos117 neg155 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf156 thresholdOK eq117 checked156
private noncomputable def box1079 : List (Fin 29) := [3,6,8,11,13,18,25]
private noncomputable def pos157 := box1079 :: pos155
private noncomputable def neg157 := box1079 :: neg112
private noncomputable def mask157 := fullMask 1 box1079 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box1079 ||| a) eq155
private noncomputable def box1080 : List (Fin 29) := [2,5,9,16,20,22,28]
private noncomputable def box1081 : List (Fin 29) := [1,7,12,16,19,22,28]
private noncomputable def box1082 : List (Fin 29) := [2,9,12,17,20,22,24]
private noncomputable def box1083 : List (Fin 29) := [2,7,9,15,20,23,26]
private noncomputable def box1084 : List (Fin 29) := [2,7,11,14,17,21,28]
private noncomputable def box1085 : List (Fin 29) := [1,8,10,16,21,23,27]
private noncomputable def box1086 : List (Fin 29) := [2,7,10,14,17,23,27]
private noncomputable def leaf158 : SignCertificate.Tree 29 := .leaf [(145,box14),(232,box1079),(87,box1080),(116,box751),(87,box1081),(29,box1082),(29,box1083),(29,box1084),(29,box13),(29,box1085),(29,box1086)] [] 203
private theorem checked158 : leaf158.checkCount tally 6 376740 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 28 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box1087 : List (Fin 29) := [1,3,7,12,15,22,28]
private noncomputable def pos159 := box1087 :: pos157
private noncomputable def neg159 := box1087 :: neg112
private noncomputable def mask159 := fullMask 1 box1087 ||| mask157
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box1087 ||| a) eq157
private noncomputable def box1088 : List (Fin 29) := [2,6,8,16,20,23,27]
private noncomputable def box1089 : List (Fin 29) := [5,8,9,13,19,20,26]
private noncomputable def box1090 : List (Fin 29) := [2,10,11,16,18,22,25]
private noncomputable def box1091 : List (Fin 29) := [4,9,10,13,17,20,26]
private noncomputable def box1092 : List (Fin 29) := [4,6,10,13,16,24,26]
private noncomputable def box1093 : List (Fin 29) := [4,7,11,13,18,21,25]
private noncomputable def box1094 : List (Fin 29) := [4,8,10,13,18,21,25]
private noncomputable def box1095 : List (Fin 29) := [2,8,11,15,17,21,27]
private noncomputable def box1096 : List (Fin 29) := [2,6,11,15,19,21,27]
private noncomputable def box1097 : List (Fin 29) := [6,8,9,15,18,20,25]
private noncomputable def box1098 : List (Fin 29) := [2,6,11,16,18,23,26]
private noncomputable def box1099 : List (Fin 29) := [6,9,11,13,18,20,24]
private noncomputable def box1100 : List (Fin 29) := [2,7,9,16,18,24,26]
private noncomputable def box1101 : List (Fin 29) := [2,6,9,16,18,23,27]
private noncomputable def box1102 : List (Fin 29) := [5,8,9,11,18,24,26]
private noncomputable def box1103 : List (Fin 29) := [2,6,11,17,19,24,25]
private noncomputable def box1104 : List (Fin 29) := [2,5,9,16,20,25,26]
private noncomputable def box1105 : List (Fin 29) := [2,5,8,16,20,24,27]
private noncomputable def box1106 : List (Fin 29) := [2,5,10,13,19,25,27]
private noncomputable def leaf160 : SignCertificate.Tree 29 := .leaf [(319,box1088),(1363,box14),(725,box1089),(29,box1090),(2842,box1087),(1479,box751),(667,box1091),(116,box1092),(58,box1093),(638,box1094),(435,box1095),(348,box1096),(174,box1097),(841,box1098),(609,box1099),(58,box1100),(174,box1101),(261,box1102),(261,box1103),(174,box1104),(174,box1105),(29,box1106)] [] 2842
private theorem checked160 : leaf160.checkCount tally 6 376740 mask157 pos157 neg159 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 28 6 pos157 neg159 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf160 thresholdOK eq157 checked160
private noncomputable def box1107 : List (Fin 29) := [2,6,8,11,17,21,23]
private noncomputable def pos161 := box1107 :: pos159
private noncomputable def neg161 := box1107 :: neg112
private noncomputable def mask161 := fullMask 1 box1107 ||| mask159
private theorem eq161 : fullUnion 1 pos161 = mask161 := congrArg (fun a => fullMask 1 box1107 ||| a) eq159
private noncomputable def box1108 : List (Fin 29) := [3,5,11,16,18,20,28]
private noncomputable def box1109 : List (Fin 29) := [4,9,12,13,16,18,28]
private noncomputable def box1110 : List (Fin 29) := [1,5,9,15,19,27,28]
private noncomputable def box1111 : List (Fin 29) := [1,7,12,15,16,26,28]
private noncomputable def box1112 : List (Fin 29) := [5,7,10,15,16,19,27]
private noncomputable def box1113 : List (Fin 29) := [1,10,13,14,18,22,28]
private noncomputable def box1114 : List (Fin 29) := [3,10,13,16,18,19,25]
private noncomputable def box1115 : List (Fin 29) := [1,7,10,13,19,25,28]
private noncomputable def leaf162 : SignCertificate.Tree 29 := .leaf [(290,box14),(1218,box1107),(87,box1108),(87,box1109),(319,box1110),(725,box13),(87,box751),(29,box1111),(319,box1112),(116,box1113),(29,box1114),(58,box1115)] [] 812
private theorem checked162 : leaf162.checkCount tally 6 376740 mask159 pos159 neg161 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 28 6 pos159 neg161 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf162 thresholdOK eq159 checked162
private noncomputable def box1116 : List (Fin 29) := [1,4,8,15,18,21,25]
private noncomputable def pos163 := box1116 :: pos161
private noncomputable def neg163 := box1116 :: neg112
private noncomputable def mask163 := fullMask 1 box1116 ||| mask161
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box1116 ||| a) eq161
private noncomputable def box1117 : List (Fin 29) := [3,6,9,13,19,23,26]
private noncomputable def box1118 : List (Fin 29) := [2,7,11,12,17,23,28]
private noncomputable def box1119 : List (Fin 29) := [5,11,13,16,17,19,23]
private noncomputable def box1120 : List (Fin 29) := [6,7,11,12,16,19,28]
private noncomputable def box1121 : List (Fin 29) := [6,7,10,13,15,20,27]
private noncomputable def box1122 : List (Fin 29) := [3,7,11,13,16,20,28]
private noncomputable def box1123 : List (Fin 29) := [5,6,11,12,19,20,27]
private noncomputable def box1124 : List (Fin 29) := [6,9,10,16,19,20,23]
private noncomputable def box1125 : List (Fin 29) := [5,6,10,16,17,20,26]
private noncomputable def box1126 : List (Fin 29) := [5,6,10,12,17,23,26]
private noncomputable def leaf164 : SignCertificate.Tree 29 := .leaf [(522,box14),(1015,box1116),(145,box1117),(290,box592),(116,box802),(174,box1118),(290,box13),(58,box1119),(174,box1120),(29,box1121),(145,box1122),(29,box791),(145,box1123),(58,box1124),(145,box1125),(29,box1126)] [] 812
private theorem checked164 : leaf164.checkCount tally 6 376740 mask161 pos161 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 28 6 pos161 neg163 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf164 thresholdOK eq161 checked164
private noncomputable def box1127 : List (Fin 29) := [5,7,9,11,13,19,22]
private noncomputable def pos165 := box1127 :: pos163
private noncomputable def neg165 := box1127 :: neg112
private noncomputable def mask165 := fullMask 1 box1127 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box1127 ||| a) eq163
private noncomputable def box1128 : List (Fin 29) := [2,8,13,16,18,20,26]
private noncomputable def box1129 : List (Fin 29) := [2,6,8,16,18,23,28]
private noncomputable def box1130 : List (Fin 29) := [2,8,12,14,17,22,26]
private noncomputable def box1131 : List (Fin 29) := [1,4,13,15,18,26,28]
private noncomputable def box1132 : List (Fin 29) := [1,8,12,15,17,23,28]
private noncomputable def box1133 : List (Fin 29) := [3,7,14,16,17,18,28]
private noncomputable def box1134 : List (Fin 29) := [2,7,11,16,17,21,27]
private noncomputable def leaf166 : SignCertificate.Tree 29 := .leaf [(377,box14),(435,box1127),(29,box1128),(290,box1129),(348,box13),(29,box553),(29,box1130),(58,box1131),(29,box1132),(29,box1133),(29,box1134),(87,box751)] [(87,box771)] 406
private theorem checked166 : leaf166.checkCount tally 6 376740 mask163 pos163 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 28 6 pos163 neg165 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf166 thresholdOK eq163 checked166
private noncomputable def box1135 : List (Fin 29) := [1,7,10,15,16,18,24]
private noncomputable def pos167 := box1135 :: pos165
private noncomputable def neg167 := box1135 :: neg112
private noncomputable def mask167 : Nat := unionDigits% 29 1 1 mask115 [0,7,11,14,19,22,26] [1,5,12,15,17,19,22] [3,6,8,11,13,18,25] [1,3,7,12,15,22,28] [2,6,8,11,17,21,23] [1,4,8,15,18,21,25] [5,7,9,11,13,19,22] [1,7,10,15,16,18,24]
private theorem cached167 : fullMask 1 box1135 ||| mask165 = mask167 := by decide +kernel
private theorem eq167 : fullUnion 1 pos167 = mask167 := (congrArg (fun a => fullMask 1 box1135 ||| a) eq165).trans cached167
private noncomputable def box1136 : List (Fin 29) := [3,6,9,13,21,22,26]
private noncomputable def box1137 : List (Fin 29) := [4,6,8,11,20,22,28]
private noncomputable def box1138 : List (Fin 29) := [4,5,8,12,20,22,28]
private noncomputable def box1139 : List (Fin 29) := [4,5,8,13,17,23,28]
private noncomputable def box1140 : List (Fin 29) := [2,6,9,13,20,23,27]
private noncomputable def box1141 : List (Fin 29) := [3,5,8,13,18,23,28]
private noncomputable def box1142 : List (Fin 29) := [3,5,9,12,19,22,28]
private noncomputable def box1143 : List (Fin 29) := [2,5,11,17,20,22,26]
private noncomputable def box1144 : List (Fin 29) := [2,5,6,13,21,26,28]
private noncomputable def box1145 : List (Fin 29) := [2,4,10,17,19,22,28]
private noncomputable def box1146 : List (Fin 29) := [3,6,8,13,19,23,27]
private noncomputable def box1147 : List (Fin 29) := [2,6,10,13,20,22,27]
private noncomputable def box1148 : List (Fin 29) := [2,6,9,11,22,23,28]
private noncomputable def leaf168 : SignCertificate.Tree 29 := .leaf [(377,box14),(1334,box1135),(145,box1136),(174,box1137),(232,box1138),(116,box1139),(522,box1140),(464,box13),(174,box751),(87,box1141),(319,box1142),(58,box1143),(29,box1144),(29,box1145),(87,box1146),(29,box1147),(29,box1148)] [] 1015
private theorem checked168 : leaf168.checkCount tally 6 376740 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 28 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box1149 : List (Fin 29) := [1,3,6,9,17,25,28]
private noncomputable def pos169 := box1149 :: pos167
private noncomputable def neg169 := box1149 :: neg112
private noncomputable def mask169 := fullMask 1 box1149 ||| mask167
private theorem eq169 : fullUnion 1 pos169 = mask169 := congrArg (fun a => fullMask 1 box1149 ||| a) eq167
private noncomputable def box1150 : List (Fin 29) := [5,7,11,15,19,21,23]
private noncomputable def box1151 : List (Fin 29) := [7,8,11,15,16,22,23]
private noncomputable def box1152 : List (Fin 29) := [2,5,11,16,18,22,27]
private noncomputable def box1153 : List (Fin 29) := [2,7,10,13,18,22,27]
private noncomputable def box1154 : List (Fin 29) := [7,10,13,15,16,19,23]
private noncomputable def box1155 : List (Fin 29) := [5,8,11,14,16,21,24]
private noncomputable def box1156 : List (Fin 29) := [2,8,10,13,19,21,27]
private noncomputable def box1157 : List (Fin 29) := [4,10,13,16,18,21,22]
private noncomputable def box1158 : List (Fin 29) := [5,8,12,14,18,20,23]
private noncomputable def leaf170 : SignCertificate.Tree 29 := .leaf [(174,box13),(203,box1149),(29,box751),(58,box1150),(58,box1151),(58,box1152),(58,box1153),(29,box1154),(29,box1155),(87,box1156),(29,box1157),(29,box1158)] [] 203
private theorem checked170 : leaf170.checkCount tally 6 376740 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 28 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1159 : List (Fin 29) := [4,6,9,13,16,18,22]
private noncomputable def pos171 := box1159 :: pos169
private noncomputable def neg171 := box1159 :: neg112
private noncomputable def mask171 := fullMask 1 box1159 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box1159 ||| a) eq169
private noncomputable def box1160 : List (Fin 29) := [2,7,12,15,17,20,27]
private noncomputable def box1161 : List (Fin 29) := [1,6,8,17,21,23,28]
private noncomputable def box1162 : List (Fin 29) := [3,5,8,12,20,23,27]
private noncomputable def box1163 : List (Fin 29) := [2,5,8,11,20,25,28]
private noncomputable def box1164 : List (Fin 29) := [1,7,10,12,19,25,28]
private noncomputable def box1165 : List (Fin 29) := [2,7,11,15,17,22,26]
private noncomputable def box1166 : List (Fin 29) := [2,8,11,15,17,23,25]
private noncomputable def box1167 : List (Fin 29) := [1,3,8,17,22,26,28]
private noncomputable def box1168 : List (Fin 29) := [2,6,8,12,17,26,28]
private noncomputable def box1169 : List (Fin 29) := [2,5,11,15,18,23,26]
private noncomputable def box1170 : List (Fin 29) := [2,8,11,16,18,20,26]
private noncomputable def box1171 : List (Fin 29) := [1,8,11,15,20,21,28]
private noncomputable def box1172 : List (Fin 29) := [2,6,8,15,19,23,27]
private noncomputable def leaf172 : SignCertificate.Tree 29 := .leaf [(319,box751),(725,box13),(1508,box14),(2001,box1159),(174,box1160),(203,box1161),(87,box1162),(435,box1163),(725,box1164),(203,box1165),(116,box1166),(232,box1167),(116,box1168),(261,box1169),(290,box1170),(116,box1171),(232,box1172)] [(174,box1)] 1827
private theorem checked172 : leaf172.checkCount tally 6 376740 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 28 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1173 : List (Fin 29) := [2,3,10,13,18,21,24]
private noncomputable def pos173 := box1173 :: pos171
private noncomputable def neg173 := box1173 :: neg112
private noncomputable def mask173 := fullMask 1 box1173 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1173 ||| a) eq171
private noncomputable def box1174 : List (Fin 29) := [5,6,8,11,16,22,28]
private noncomputable def box1175 : List (Fin 29) := [4,7,9,11,16,22,27]
private noncomputable def box1176 : List (Fin 29) := [1,7,11,14,19,23,27]
private noncomputable def box1177 : List (Fin 29) := [1,6,8,15,21,23,28]
private noncomputable def box1178 : List (Fin 29) := [6,7,8,14,16,20,27]
private noncomputable def box1179 : List (Fin 29) := [4,8,9,12,15,20,28]
private noncomputable def box1180 : List (Fin 29) := [4,7,9,12,17,20,27]
private noncomputable def box1181 : List (Fin 29) := [5,7,9,12,15,23,26]
private noncomputable def box1182 : List (Fin 29) := [1,6,9,14,17,26,28]
private noncomputable def box1183 : List (Fin 29) := [1,7,11,16,19,22,27]
private noncomputable def box1184 : List (Fin 29) := [1,8,9,17,19,23,27]
private noncomputable def leaf174 : SignCertificate.Tree 29 := .leaf [(203,box1173),(87,box751),(116,box13),(87,box1174),(29,box1175),(29,box1176),(29,box1177),(29,box1178),(29,box1179),(29,box1180),(29,box1181),(58,box1182),(58,box1183),(29,box1184)] [] 203
private theorem checked174 : leaf174.checkCount tally 6 376740 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 28 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1185 : List (Fin 29) := [2,4,6,11,16,22,28]
private noncomputable def pos175 := box1185 :: pos173
private noncomputable def neg175 := box1185 :: neg112
private noncomputable def mask175 := fullMask 1 box1185 ||| mask173
private theorem eq175 : fullUnion 1 pos175 = mask175 := congrArg (fun a => fullMask 1 box1185 ||| a) eq173
private noncomputable def box1186 : List (Fin 29) := [7,8,9,12,18,19,26]
private noncomputable def box1187 : List (Fin 29) := [3,8,12,16,19,20,23]
private noncomputable def box1188 : List (Fin 29) := [3,7,10,13,19,21,25]
private noncomputable def box1189 : List (Fin 29) := [3,9,11,13,17,20,25]
private noncomputable def box1190 : List (Fin 29) := [4,9,11,13,17,20,24]
private noncomputable def box1191 : List (Fin 29) := [5,8,12,13,18,19,24]
private noncomputable def box1192 : List (Fin 29) := [1,8,11,15,18,24,26]
private noncomputable def box1193 : List (Fin 29) := [1,8,9,18,20,23,26]
private noncomputable def box1194 : List (Fin 29) := [1,8,13,15,18,23,26]
private noncomputable def box1195 : List (Fin 29) := [5,7,10,14,16,20,25]
private noncomputable def box1196 : List (Fin 29) := [6,7,9,12,17,20,26]
private noncomputable def box1197 : List (Fin 29) := [5,7,9,12,18,20,26]
private noncomputable def box1198 : List (Fin 29) := [1,8,12,15,19,21,27]
private noncomputable def box1199 : List (Fin 29) := [1,7,9,14,19,25,27]
private noncomputable def box1200 : List (Fin 29) := [1,7,9,13,21,24,27]
private noncomputable def leaf176 : SignCertificate.Tree 29 := .leaf [(406,box1185),(261,box14),(145,box751),(29,box1186),(29,box1187),(58,box1188),(58,box1189),(58,box1190),(29,box1191),(29,box1192),(58,box1193),(174,box1194),(87,box1195),(29,box1196),(87,box1197),(58,box1198),(58,box1199),(29,box1200)] [] 406
private theorem checked176 : leaf176.checkCount tally 6 376740 mask173 pos173 neg175 := by decide +kernel
private theorem ok176 : SignCertificate.Excludes 28 6 pos173 neg175 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf176 thresholdOK eq173 checked176
private noncomputable def box1201 : List (Fin 29) := [1,2,8,12,20,25,28]
private noncomputable def pos177 := box1201 :: pos175
private noncomputable def neg177 := box1201 :: neg112
private noncomputable def mask177 := fullMask 1 box1201 ||| mask175
private theorem eq177 : fullUnion 1 pos177 = mask177 := congrArg (fun a => fullMask 1 box1201 ||| a) eq175
private noncomputable def box1202 : List (Fin 29) := [5,7,12,13,16,18,26]
private noncomputable def box1203 : List (Fin 29) := [2,6,9,14,16,22,28]
private noncomputable def box1204 : List (Fin 29) := [3,7,8,13,17,20,28]
private noncomputable def box1205 : List (Fin 29) := [4,6,9,11,16,22,27]
private noncomputable def box1206 : List (Fin 29) := [4,6,9,13,18,20,26]
private noncomputable def box1207 : List (Fin 29) := [4,6,9,14,17,19,27]
private noncomputable def box1208 : List (Fin 29) := [4,7,10,15,17,20,24]
private noncomputable def box1209 : List (Fin 29) := [4,7,13,16,18,21,22]
private noncomputable def box1210 : List (Fin 29) := [5,7,10,15,17,21,23]
private noncomputable def box1211 : List (Fin 29) := [4,8,11,15,16,21,23]
private noncomputable def box1212 : List (Fin 29) := [5,8,9,13,16,19,26]
private noncomputable def box1213 : List (Fin 29) := [5,9,11,16,18,19,22]
private noncomputable def box1214 : List (Fin 29) := [3,8,11,13,16,19,26]
private noncomputable def box1215 : List (Fin 29) := [6,9,11,15,17,19,22]
private noncomputable def box1216 : List (Fin 29) := [4,6,7,13,18,23,26]
private noncomputable def box1217 : List (Fin 29) := [1,6,10,16,18,22,28]
private noncomputable def box1218 : List (Fin 29) := [6,7,9,13,17,22,24]
private noncomputable def box1219 : List (Fin 29) := [3,7,11,13,16,20,26]
private noncomputable def box1220 : List (Fin 29) := [3,6,9,15,18,20,26]
private noncomputable def box1221 : List (Fin 29) := [2,6,9,16,17,23,26]
private noncomputable def leaf178 : SignCertificate.Tree 29 := .leaf [(2204,box14),(986,box751),(406,box13),(580,box1202),(87,box1203),(116,box1204),(2610,box1201),(580,box1205),(203,box1206),(58,box1207),(58,box1208),(377,box1209),(551,box1210),(464,box1211),(87,box1212),(638,box1213),(319,box1214),(754,box1215),(696,box1216),(29,box1217),(174,box1218),(203,box171),(87,box1219),(116,box1220),(145,box1221)] [(754,box0)] 2842
private theorem checked178 : leaf178.checkCount tally 6 376740 mask175 pos175 neg177 := by decide +kernel
private theorem ok178 : SignCertificate.Excludes 28 6 pos175 neg177 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf178 thresholdOK eq175 checked178
private noncomputable def box1222 : List (Fin 29) := [2,8,10,11,16,21,28]
private noncomputable def box1223 : List (Fin 29) := [4,5,7,13,19,22,26]
private noncomputable def box1224 : List (Fin 29) := [3,6,11,13,16,18,28]
private noncomputable def box1225 : List (Fin 29) := [1,6,9,15,18,22,28]
private noncomputable def box1226 : List (Fin 29) := [5,6,9,15,18,22,23]
private noncomputable def box1227 : List (Fin 29) := [4,7,12,14,16,20,23]
private noncomputable def box1228 : List (Fin 29) := [4,7,8,12,16,20,27]
private noncomputable def box1229 : List (Fin 29) := [3,8,11,13,15,20,25]
private noncomputable def box1230 : List (Fin 29) := [3,8,10,12,17,20,25]
private noncomputable def box1231 : List (Fin 29) := [2,8,12,15,17,19,25]
private noncomputable def box1232 : List (Fin 29) := [3,7,8,15,17,20,26]
private noncomputable def box1233 : List (Fin 29) := [2,6,10,11,19,22,27]
private noncomputable def box1234 : List (Fin 29) := [2,7,11,13,17,22,25]
private noncomputable def box1235 : List (Fin 29) := [2,7,10,13,16,20,27]
private noncomputable def box1236 : List (Fin 29) := [2,6,11,12,16,22,27]
private noncomputable def box1237 : List (Fin 29) := [2,5,10,12,18,24,26]
private noncomputable def box1238 : List (Fin 29) := [1,5,9,12,20,24,28]
private noncomputable def box1239 : List (Fin 29) := [1,5,11,16,18,24,26]
private noncomputable def box1240 : List (Fin 29) := [1,4,8,15,22,23,28]
private noncomputable def box1241 : List (Fin 29) := [2,6,9,12,19,23,26]
private noncomputable def box1242 : List (Fin 29) := [4,8,9,12,16,19,26]
private noncomputable def box1243 : List (Fin 29) := [3,6,9,13,16,21,26]
private noncomputable def box1244 : List (Fin 29) := [4,6,8,12,17,21,26]
private noncomputable def leaf179 : SignCertificate.Tree 29 := .leaf [(11890,box1222),(14587,box1223),(101732,box751),(109388,box14),(11252,box1224),(10846,box694),(47473,box1225),(3915,box1226),(15399,box1227),(13978,box1228),(15080,box1229),(145,box1230),(17661,box1231),(36105,box1232),(32422,box1233),(76502,box1234),(54549,box1235),(783,box1236),(2726,box1237),(65018,box1238),(23142,box1239),(40049,box168),(35438,box1240),(14587,box1241),(30131,box1242),(39150,box1243),(50692,box1244)] [] 211120
private theorem checked179 : leaf179.checkCount tally 6 376740 mask177 pos177 neg112 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 28 6 pos177 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf179 thresholdOK eq177 checked179
private theorem ok177 : SignCertificate.Excludes 28 6 pos175 neg112 := SignCertificate.splitExcludes box1201 (by decide) ok179 ok178
private theorem ok175 : SignCertificate.Excludes 28 6 pos173 neg112 := SignCertificate.splitExcludes box1185 (by decide) ok177 ok176
private theorem ok173 : SignCertificate.Excludes 28 6 pos171 neg112 := SignCertificate.splitExcludes box1173 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 28 6 pos169 neg112 := SignCertificate.splitExcludes box1159 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 28 6 pos167 neg112 := SignCertificate.splitExcludes box1149 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 28 6 pos165 neg112 := SignCertificate.splitExcludes box1135 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 28 6 pos163 neg112 := SignCertificate.splitExcludes box1127 (by decide) ok167 ok166
private theorem ok163 : SignCertificate.Excludes 28 6 pos161 neg112 := SignCertificate.splitExcludes box1116 (by decide) ok165 ok164
private theorem ok161 : SignCertificate.Excludes 28 6 pos159 neg112 := SignCertificate.splitExcludes box1107 (by decide) ok163 ok162
private theorem ok159 : SignCertificate.Excludes 28 6 pos157 neg112 := SignCertificate.splitExcludes box1087 (by decide) ok161 ok160
private theorem ok157 : SignCertificate.Excludes 28 6 pos155 neg112 := SignCertificate.splitExcludes box1079 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 28 6 pos117 neg112 := SignCertificate.splitExcludes box1063 (by decide) ok157 ok156
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg112 := SignCertificate.splitExcludes box771 (by decide) ok155 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg112 := SignCertificate.splitExcludes box758 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.splitExcludes box752 (by decide) ok115 ok114
private noncomputable def box1245 : List (Fin 29) := [1,7,9,12,17,19,25]
private noncomputable def pos180 := box1245 :: pos112
private noncomputable def neg180 := box1245 :: seedNeg
private noncomputable def mask180 : Nat := unionDigits% 29 1 1 seedMask [0,5,10,16,19,20,28] [1,5,8,12,17,22,25] [2,4,6,11,16,20,25] [1,2,6,9,19,23,27] [3,5,8,10,16,19,22] [1,5,7,11,16,19,28] [0,5,14,17,19,23,25] [1,7,9,12,17,19,25]
private theorem cached180 : fullMask 1 box1245 ||| mask112 = mask180 := by decide +kernel
private theorem eq180 : fullUnion 1 pos180 = mask180 := (congrArg (fun a => fullMask 1 box1245 ||| a) eq112).trans cached180
private noncomputable def box1246 : List (Fin 29) := [3,6,8,16,21,23,26]
private noncomputable def box1247 : List (Fin 29) := [4,5,8,15,18,22,28]
private noncomputable def box1248 : List (Fin 29) := [2,6,10,16,20,23,26]
private noncomputable def box1249 : List (Fin 29) := [2,6,11,15,16,23,28]
private noncomputable def box1250 : List (Fin 29) := [5,8,12,15,18,21,23]
private noncomputable def box1251 : List (Fin 29) := [2,5,11,16,20,22,27]
private noncomputable def box1252 : List (Fin 29) := [3,5,8,13,20,23,28]
private noncomputable def box1253 : List (Fin 29) := [4,6,11,13,17,22,26]
private noncomputable def leaf181 : SignCertificate.Tree 29 := .leaf [(145,box14),(232,box1245),(29,box1246),(87,box1247),(29,box1248),(58,box13),(87,box1249),(29,box1250),(58,box1251),(29,box1252),(58,box1253)] [] 203
private theorem checked181 : leaf181.checkCount tally 6 376740 mask112 pos112 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 28 6 pos112 neg180 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf181 thresholdOK eq112 checked181
private noncomputable def box1254 : List (Fin 29) := [1,6,11,16,17,19,23]
private noncomputable def pos182 := box1254 :: pos180
private noncomputable def neg182 := box1254 :: seedNeg
private noncomputable def mask182 := fullMask 1 box1254 ||| mask180
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1254 ||| a) eq180
private noncomputable def box1255 : List (Fin 29) := [5,7,9,11,18,22,27]
private noncomputable def box1256 : List (Fin 29) := [2,5,8,12,20,26,28]
private noncomputable def box1257 : List (Fin 29) := [2,5,8,13,20,25,28]
private noncomputable def box1258 : List (Fin 29) := [4,7,9,13,15,22,28]
private noncomputable def box1259 : List (Fin 29) := [5,8,10,14,15,21,26]
private noncomputable def box1260 : List (Fin 29) := [3,5,9,15,18,23,27]
private noncomputable def box1261 : List (Fin 29) := [4,7,9,13,18,22,26]
private noncomputable def box1262 : List (Fin 29) := [4,8,11,12,19,22,25]
private noncomputable def box1263 : List (Fin 29) := [3,8,9,15,21,22,25]
private noncomputable def box1264 : List (Fin 29) := [2,5,8,15,18,25,28]
private noncomputable def box1265 : List (Fin 29) := [5,7,9,14,18,22,25]
private noncomputable def leaf183 : SignCertificate.Tree 29 := .leaf [(899,box14),(29,box1255),(145,box1256),(464,box1257),(435,box13),(1247,box1254),(232,box1258),(116,box1259),(87,box1260),(319,box1261),(87,box1262),(29,box1263),(174,box1264),(261,box1265)] [(319,box751)] 1015
private theorem checked183 : leaf183.checkCount tally 6 376740 mask180 pos180 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 28 6 pos180 neg182 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf183 thresholdOK eq180 checked183
private noncomputable def box1266 : List (Fin 29) := [1,2,9,13,18,20,27]
private noncomputable def pos184 := box1266 :: pos182
private noncomputable def neg184 := box1266 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1266 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1266 ||| a) eq182
private noncomputable def box1267 : List (Fin 29) := [5,8,12,15,17,19,25]
private noncomputable def box1268 : List (Fin 29) := [4,8,11,15,17,19,26]
private noncomputable def box1269 : List (Fin 29) := [5,7,11,17,19,22,23]
private noncomputable def box1270 : List (Fin 29) := [6,7,11,16,19,22,23]
private noncomputable def box1271 : List (Fin 29) := [3,6,8,15,16,23,28]
private noncomputable def box1272 : List (Fin 29) := [4,6,10,15,18,22,25]
private noncomputable def box1273 : List (Fin 29) := [5,6,8,11,19,22,28]
private noncomputable def box1274 : List (Fin 29) := [3,6,8,11,17,25,28]
private noncomputable def box1275 : List (Fin 29) := [3,6,8,17,19,23,26]
private noncomputable def box1276 : List (Fin 29) := [4,7,10,14,17,22,25]
private noncomputable def box1277 : List (Fin 29) := [5,7,11,12,16,22,26]
private noncomputable def box1278 : List (Fin 29) := [4,6,10,16,17,23,25]
private noncomputable def box1279 : List (Fin 29) := [5,7,8,15,19,23,25]
private noncomputable def leaf185 : SignCertificate.Tree 29 := .leaf [(348,box14),(116,box1267),(58,box1268),(609,box1266),(261,box13),(58,box1269),(87,box1270),(145,box1271),(58,box1272),(58,box1273),(58,box1274),(58,box1275),(116,box1276),(232,box1277),(145,box1278),(116,box1279)] [] 609
private theorem checked185 : leaf185.checkCount tally 6 376740 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 28 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1280 : List (Fin 29) := [5,7,8,11,13,17,23]
private noncomputable def pos186 := box1280 :: pos184
private noncomputable def neg186 := box1280 :: seedNeg
private noncomputable def mask186 := fullMask 1 box1280 ||| mask184
private theorem eq186 : fullUnion 1 pos186 = mask186 := congrArg (fun a => fullMask 1 box1280 ||| a) eq184
private noncomputable def box1281 : List (Fin 29) := [2,6,13,15,19,22,26]
private noncomputable def box1282 : List (Fin 29) := [3,6,10,15,19,23,25]
private noncomputable def box1283 : List (Fin 29) := [1,6,15,18,19,22,28]
private noncomputable def box1284 : List (Fin 29) := [1,9,14,16,19,21,28]
private noncomputable def box1285 : List (Fin 29) := [3,4,9,16,20,22,28]
private noncomputable def box1286 : List (Fin 29) := [2,9,12,16,18,19,28]
private noncomputable def box1287 : List (Fin 29) := [2,6,9,18,19,22,27]
private noncomputable def box1288 : List (Fin 29) := [2,6,9,15,18,22,28]
private noncomputable def box1289 : List (Fin 29) := [2,10,14,17,18,21,25]
private noncomputable def leaf187 : SignCertificate.Tree 29 := .leaf [(29,box1281),(29,box1282),(348,box14),(406,box1280),(58,box1283),(29,box1284),(377,box13),(29,box1285),(58,box1286),(145,box1287),(145,box1288),(29,box1289)] [] 406
private theorem checked187 : leaf187.checkCount tally 6 376740 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 28 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1290 : List (Fin 29) := [0,7,12,15,18,23,26]
private noncomputable def pos188 := box1290 :: pos186
private noncomputable def neg188 := box1290 :: seedNeg
private noncomputable def mask188 := fullMask 1 box1290 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1290 ||| a) eq186
private noncomputable def box1291 : List (Fin 29) := [1,5,6,10,13,23,28]
private noncomputable def pos189 := box1291 :: pos186
private noncomputable def neg189 := box1291 :: neg188
private noncomputable def mask189 := fullMask 1 box1291 ||| mask186
private theorem eq189 : fullUnion 1 pos189 = mask189 := congrArg (fun a => fullMask 1 box1291 ||| a) eq186
private noncomputable def box1292 : List (Fin 29) := [3,9,11,15,18,20,25]
private noncomputable def box1293 : List (Fin 29) := [4,8,14,16,17,19,25]
private noncomputable def box1294 : List (Fin 29) := [2,8,12,15,17,22,26]
private noncomputable def box1295 : List (Fin 29) := [2,8,12,15,19,22,25]
private noncomputable def box1296 : List (Fin 29) := [2,8,9,17,19,21,27]
private noncomputable def box1297 : List (Fin 29) := [3,6,8,15,18,22,27]
private noncomputable def box1298 : List (Fin 29) := [7,9,14,16,18,20,22]
private noncomputable def box1299 : List (Fin 29) := [2,7,11,14,18,21,27]
private noncomputable def box1300 : List (Fin 29) := [3,7,9,17,19,22,25]
private noncomputable def leaf190 : SignCertificate.Tree 29 := .leaf [(58,box14),(203,box1291),(29,box1292),(58,box1293),(145,box13),(29,box1294),(29,box1295),(29,box1296),(29,box1297),(29,box1298),(29,box545),(87,box1299),(87,box1300)] [] 203
private theorem checked190 : leaf190.checkCount tally 6 376740 mask186 pos186 neg189 := by decide +kernel
private theorem ok190 : SignCertificate.Excludes 28 6 pos186 neg189 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf190 thresholdOK eq186 checked190
private noncomputable def box1301 : List (Fin 29) := [2,4,6,9,16,22,28]
private noncomputable def pos191 := box1301 :: pos189
private noncomputable def neg191 := box1301 :: neg188
private noncomputable def mask191 := fullMask 1 box1301 ||| mask189
private theorem eq191 : fullUnion 1 pos191 = mask191 := congrArg (fun a => fullMask 1 box1301 ||| a) eq189
private noncomputable def box1302 : List (Fin 29) := [4,8,11,14,17,20,25]
private noncomputable def box1303 : List (Fin 29) := [3,8,13,16,17,20,25]
private noncomputable def box1304 : List (Fin 29) := [5,7,11,13,18,20,25]
private noncomputable def box1305 : List (Fin 29) := [1,9,13,18,20,21,27]
private noncomputable def box1306 : List (Fin 29) := [5,10,13,14,17,19,24]
private noncomputable def box1307 : List (Fin 29) := [5,8,11,15,17,19,25]
private noncomputable def leaf192 : SignCertificate.Tree 29 := .leaf [(29,box1302),(203,box1301),(174,box14),(203,box1290),(29,box1303),(116,box1304),(29,box1305),(29,box1306),(29,box1307)] [] 203
private theorem checked192 : leaf192.checkCount tally 6 376740 mask189 pos189 neg191 := by decide +kernel
private theorem ok192 : SignCertificate.Excludes 28 6 pos189 neg191 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf192 thresholdOK eq189 checked192
private noncomputable def box1308 : List (Fin 29) := [2,6,9,16,17,19,22]
private noncomputable def pos193 := box1308 :: pos191
private noncomputable def neg193 := box1308 :: neg188
private noncomputable def mask193 := fullMask 1 box1308 ||| mask191
private theorem eq193 : fullUnion 1 pos193 = mask193 := congrArg (fun a => fullMask 1 box1308 ||| a) eq191
private noncomputable def box1309 : List (Fin 29) := [4,7,8,13,19,22,26]
private noncomputable def box1310 : List (Fin 29) := [5,7,10,13,15,21,26]
private noncomputable def box1311 : List (Fin 29) := [5,8,10,13,15,20,26]
private noncomputable def box1312 : List (Fin 29) := [1,5,11,13,20,25,28]
private noncomputable def box1313 : List (Fin 29) := [4,5,8,12,17,24,28]
private noncomputable def box1314 : List (Fin 29) := [3,7,8,11,18,23,28]
private noncomputable def leaf194 : SignCertificate.Tree 29 := .leaf [(174,box14),(203,box1308),(29,box1309),(29,box1310),(29,box378),(29,box1311),(87,box1312),(58,box1313),(87,box1290),(58,box13),(58,box1314)] [] 203
private theorem checked194 : leaf194.checkCount tally 6 376740 mask191 pos191 neg193 := by decide +kernel
private theorem ok194 : SignCertificate.Excludes 28 6 pos191 neg193 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf194 thresholdOK eq191 checked194
private noncomputable def box1315 : List (Fin 29) := [2,5,10,13,16,19,25]
private noncomputable def pos195 := box1315 :: pos193
private noncomputable def neg195 := box1315 :: neg188
private noncomputable def mask195 := fullMask 1 box1315 ||| mask193
private theorem eq195 : fullUnion 1 pos195 = mask195 := congrArg (fun a => fullMask 1 box1315 ||| a) eq193
private noncomputable def box1316 : List (Fin 29) := [1,7,9,15,20,23,28]
private noncomputable def box1317 : List (Fin 29) := [4,8,9,15,18,22,24]
private noncomputable def box1318 : List (Fin 29) := [1,8,9,16,21,22,28]
private noncomputable def box1319 : List (Fin 29) := [3,6,9,12,17,23,27]
private noncomputable def box1320 : List (Fin 29) := [4,6,9,11,20,23,26]
private noncomputable def box1321 : List (Fin 29) := [4,6,8,15,17,21,27]
private noncomputable def box1322 : List (Fin 29) := [1,6,10,18,20,23,27]
private noncomputable def box1323 : List (Fin 29) := [3,6,9,11,18,22,28]
private noncomputable def box1324 : List (Fin 29) := [1,5,9,17,22,23,28]
private noncomputable def box1325 : List (Fin 29) := [6,8,9,16,20,22,23]
private noncomputable def box1326 : List (Fin 29) := [1,6,12,18,20,22,27]
private noncomputable def box1327 : List (Fin 29) := [1,7,8,17,21,23,28]
private noncomputable def box1328 : List (Fin 29) := [4,6,8,14,18,22,26]
private noncomputable def leaf196 : SignCertificate.Tree 29 := .leaf [(493,box14),(377,box1290),(1276,box1315),(348,box1316),(116,box1317),(145,box1318),(87,box1319),(58,box1320),(406,box13),(261,box1321),(29,box1322),(174,box1323),(58,box1324),(29,box1325),(145,box1326),(290,box1327),(174,box1328)] [(261,box751)] 1015
private theorem checked196 : leaf196.checkCount tally 6 376740 mask193 pos193 neg195 := by decide +kernel
private theorem ok196 : SignCertificate.Excludes 28 6 pos193 neg195 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf196 thresholdOK eq193 checked196
private noncomputable def box1329 : List (Fin 29) := [1,2,4,10,22,25,28]
private noncomputable def pos197 := box1329 :: pos195
private noncomputable def neg197 := box1329 :: neg188
private noncomputable def mask197 : Nat := unionDigits% 29 1 1 mask180 [1,6,11,16,17,19,23] [1,2,9,13,18,20,27] [5,7,8,11,13,17,23] [1,5,6,10,13,23,28] [2,4,6,9,16,22,28] [2,6,9,16,17,19,22] [2,5,10,13,16,19,25] [1,2,4,10,22,25,28]
private theorem cached197 : fullMask 1 box1329 ||| mask195 = mask197 := by decide +kernel
private theorem eq197 : fullUnion 1 pos197 = mask197 := (congrArg (fun a => fullMask 1 box1329 ||| a) eq195).trans cached197
private noncomputable def box1330 : List (Fin 29) := [3,7,11,13,17,19,28]
private noncomputable def box1331 : List (Fin 29) := [3,7,11,14,17,20,26]
private noncomputable def box1332 : List (Fin 29) := [4,7,11,13,16,20,26]
private noncomputable def box1333 : List (Fin 29) := [3,6,9,15,18,21,26]
private noncomputable def box1334 : List (Fin 29) := [4,8,12,16,18,19,24]
private noncomputable def box1335 : List (Fin 29) := [5,8,9,16,19,20,24]
private noncomputable def box1336 : List (Fin 29) := [5,7,13,15,18,19,24]
private noncomputable def box1337 : List (Fin 29) := [3,8,13,15,18,20,24]
private noncomputable def box1338 : List (Fin 29) := [5,7,12,13,18,20,24]
private noncomputable def box1339 : List (Fin 29) := [7,9,11,16,17,19,23]
private noncomputable def box1340 : List (Fin 29) := [6,7,13,16,17,20,23]
private noncomputable def box1341 : List (Fin 29) := [1,9,12,16,19,21,27]
private noncomputable def box1342 : List (Fin 29) := [6,9,11,14,16,19,24]
private noncomputable def box1343 : List (Fin 29) := [5,8,13,15,19,20,22]
private noncomputable def box1344 : List (Fin 29) := [5,8,11,14,16,20,24]
private noncomputable def box1345 : List (Fin 29) := [3,8,11,14,16,19,27]
private noncomputable def box1346 : List (Fin 29) := [2,7,13,17,19,21,25]
private noncomputable def box1347 : List (Fin 29) := [5,6,12,16,19,21,23]
private noncomputable def box1348 : List (Fin 29) := [5,6,9,13,17,20,27]
private noncomputable def box1349 : List (Fin 29) := [3,8,12,16,19,21,23]
private noncomputable def box1350 : List (Fin 29) := [5,8,10,13,17,21,24]
private noncomputable def box1351 : List (Fin 29) := [3,8,9,14,17,21,26]
private noncomputable def box1352 : List (Fin 29) := [1,6,13,17,19,21,28]
private noncomputable def leaf198 : SignCertificate.Tree 29 := .leaf [(5771,box14),(203,box1330),(957,box1331),(435,box1180),(116,box1332),(18473,box1329),(2581,box1333),(870,box1334),(1885,box1335),(29,box1336),(1740,box1337),(551,box1338),(348,box1339),(1711,box1340),(14123,box1290),(203,box1341),(3712,box1342),(1421,box1343),(2465,box1344),(4872,box1345),(1421,box1346),(2059,box1347),(8613,box1348),(1653,box1349),(2871,box1350),(2117,box1351),(1218,box1352)] [] 19894
private theorem checked198 : leaf198.checkCount tally 6 376740 mask195 pos195 neg197 := by decide +kernel
private theorem ok198 : SignCertificate.Excludes 28 6 pos195 neg197 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf198 thresholdOK eq195 checked198
private noncomputable def box1353 : List (Fin 29) := [2,5,8,12,17,23,25]
private noncomputable def pos199 := box1353 :: pos197
private noncomputable def neg199 := box1353 :: neg188
private noncomputable def mask199 := fullMask 1 box1353 ||| mask197
private theorem eq199 : fullUnion 1 pos199 = mask199 := congrArg (fun a => fullMask 1 box1353 ||| a) eq197
private noncomputable def box1354 : List (Fin 29) := [1,9,11,15,18,22,27]
private noncomputable def box1355 : List (Fin 29) := [4,7,9,11,16,20,28]
private noncomputable def box1356 : List (Fin 29) := [1,7,9,16,19,22,28]
private noncomputable def box1357 : List (Fin 29) := [3,6,10,13,18,21,26]
private noncomputable def box1358 : List (Fin 29) := [4,6,11,13,15,19,28]
private noncomputable def box1359 : List (Fin 29) := [1,6,10,15,20,22,28]
private noncomputable def box1360 : List (Fin 29) := [1,8,11,15,18,21,28]
private noncomputable def box1361 : List (Fin 29) := [5,6,11,15,18,20,24]
private noncomputable def box1362 : List (Fin 29) := [4,9,13,15,17,21,22]
private noncomputable def box1363 : List (Fin 29) := [6,10,11,16,18,19,22]
private noncomputable def box1364 : List (Fin 29) := [3,7,11,14,16,20,26]
private noncomputable def box1365 : List (Fin 29) := [4,6,11,14,18,20,25]
private noncomputable def box1366 : List (Fin 29) := [4,6,9,14,16,19,28]
private noncomputable def box1367 : List (Fin 29) := [1,6,12,16,19,21,28]
private noncomputable def box1368 : List (Fin 29) := [1,7,11,17,18,21,28]
private noncomputable def leaf200 : SignCertificate.Tree 29 := .leaf [(464,box14),(522,box13),(29,box1290),(29,box837),(986,box1353),(319,box137),(145,box1354),(174,box1355),(319,box1356),(377,box1357),(29,box1358),(87,box1359),(29,box1360),(29,box1361),(29,box1362),(87,box881),(87,box1363),(87,box1364),(29,box1365),(232,box1366),(29,box1367),(87,box1368)] [] 1015
private theorem checked200 : leaf200.checkCount tally 6 376740 mask197 pos197 neg199 := by decide +kernel
private theorem ok200 : SignCertificate.Excludes 28 6 pos197 neg199 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf200 thresholdOK eq197 checked200
private noncomputable def box1369 : List (Fin 29) := [1,7,8,12,17,20,28]
private noncomputable def pos201 := box1369 :: pos199
private noncomputable def neg201 := box1369 :: neg188
private noncomputable def mask201 := fullMask 1 box1369 ||| mask199
private theorem eq201 : fullUnion 1 pos201 = mask201 := congrArg (fun a => fullMask 1 box1369 ||| a) eq199
private noncomputable def box1370 : List (Fin 29) := [2,4,8,16,23,24,26]
private noncomputable def box1371 : List (Fin 29) := [2,4,9,15,18,23,28]
private noncomputable def box1372 : List (Fin 29) := [1,5,11,16,19,22,28]
private noncomputable def box1373 : List (Fin 29) := [2,6,13,15,19,22,25]
private noncomputable def box1374 : List (Fin 29) := [4,7,11,13,16,22,24]
private noncomputable def box1375 : List (Fin 29) := [2,5,11,15,19,22,26]
private noncomputable def box1376 : List (Fin 29) := [2,6,9,14,19,23,26]
private noncomputable def box1377 : List (Fin 29) := [5,6,9,13,18,21,25]
private noncomputable def box1378 : List (Fin 29) := [1,6,11,16,18,23,27]
private noncomputable def box1379 : List (Fin 29) := [5,9,11,13,16,18,25]
private noncomputable def box1380 : List (Fin 29) := [3,6,11,13,18,22,25]
private noncomputable def box1381 : List (Fin 29) := [4,6,11,13,18,20,25]
private noncomputable def box1382 : List (Fin 29) := [4,5,8,14,16,23,27]
private noncomputable def box1383 : List (Fin 29) := [4,5,9,13,16,22,27]
private noncomputable def box1384 : List (Fin 29) := [4,6,9,16,17,21,25]
private noncomputable def box1385 : List (Fin 29) := [4,5,9,15,19,22,25]
private noncomputable def box1386 : List (Fin 29) := [3,5,9,16,19,23,25]
private noncomputable def leaf202 : SignCertificate.Tree 29 := .leaf [(58,box1370),(667,box1371),(29,box1372),(580,box13),(3016,box14),(667,box1290),(3567,box1369),(580,box1373),(638,box1374),(1247,box979),(1044,box1375),(667,box1376),(58,box1377),(667,box1378),(609,box1379),(986,box1380),(290,box1381),(29,box1382),(551,box1383),(1015,box1384),(435,box1385),(261,box1386)] [] 4263
private theorem checked202 : leaf202.checkCount tally 6 376740 mask199 pos199 neg201 := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 28 6 pos199 neg201 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf202 thresholdOK eq199 checked202
private noncomputable def box1387 : List (Fin 29) := [4,6,9,11,17,20,25]
private noncomputable def pos203 := box1387 :: pos201
private noncomputable def neg203 := box1387 :: neg188
private noncomputable def mask203 := fullMask 1 box1387 ||| mask201
private theorem eq203 : fullUnion 1 pos203 = mask203 := congrArg (fun a => fullMask 1 box1387 ||| a) eq201
private noncomputable def box1388 : List (Fin 29) := [2,8,12,13,17,21,26]
private noncomputable def box1389 : List (Fin 29) := [2,6,8,13,19,22,28]
private noncomputable def box1390 : List (Fin 29) := [2,7,12,15,18,22,24]
private noncomputable def box1391 : List (Fin 29) := [2,5,13,14,18,22,26]
private noncomputable def box1392 : List (Fin 29) := [1,5,8,15,19,24,28]
private noncomputable def box1393 : List (Fin 29) := [1,8,11,15,17,22,27]
private noncomputable def box1394 : List (Fin 29) := [1,5,8,16,19,25,27]
private noncomputable def box1395 : List (Fin 29) := [2,7,9,13,16,22,28]
private noncomputable def box1396 : List (Fin 29) := [2,5,7,16,18,23,28]
private noncomputable def box1397 : List (Fin 29) := [3,8,11,13,18,22,23]
private noncomputable def box1398 : List (Fin 29) := [3,7,12,13,16,19,26]
private noncomputable def box1399 : List (Fin 29) := [3,8,13,16,18,19,23]
private noncomputable def box1400 : List (Fin 29) := [5,8,12,15,16,18,23]
private noncomputable def box1401 : List (Fin 29) := [5,8,10,13,16,20,23]
private noncomputable def box1402 : List (Fin 29) := [1,5,12,13,19,23,28]
private noncomputable def box1403 : List (Fin 29) := [2,4,7,16,19,23,28]
private noncomputable def box1404 : List (Fin 29) := [1,4,10,16,19,23,28]
private noncomputable def box1405 : List (Fin 29) := [1,3,8,15,21,25,28]
private noncomputable def box1406 : List (Fin 29) := [1,8,11,16,18,22,26]
private noncomputable def box1407 : List (Fin 29) := [2,8,12,15,18,20,25]
private noncomputable def box1408 : List (Fin 29) := [1,5,11,15,19,23,27]
private noncomputable def box1409 : List (Fin 29) := [1,7,12,15,19,22,26]
private noncomputable def box1410 : List (Fin 29) := [1,5,12,16,19,22,27]
private noncomputable def leaf204 : SignCertificate.Tree 29 := .leaf [(1856,box1387),(812,box1290),(1711,box14),(290,box1388),(377,box1389),(87,box1390),(522,box1391),(435,box1392),(87,box1393),(58,box1394),(377,box1395),(348,box1396),(58,box1397),(174,box1398),(58,box1399),(116,box1400),(290,box1401),(87,box1402),(145,box1403),(232,box1404),(232,box1405),(145,box1406),(87,box1407),(87,box1408),(290,box1409),(290,box1410)] [] 2233
private theorem checked204 : leaf204.checkCount tally 6 376740 mask201 pos201 neg203 := by decide +kernel
private theorem ok204 : SignCertificate.Excludes 28 6 pos201 neg203 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf204 thresholdOK eq201 checked204
private noncomputable def box1411 : List (Fin 29) := [1,7,9,16,21,22,24]
private noncomputable def box1412 : List (Fin 29) := [1,7,9,15,19,20,28]
private noncomputable def box1413 : List (Fin 29) := [1,7,9,14,18,22,26]
private noncomputable def box1414 : List (Fin 29) := [1,4,8,14,20,23,27]
private noncomputable def box1415 : List (Fin 29) := [2,6,11,14,17,20,26]
private noncomputable def box1416 : List (Fin 29) := [0,6,8,18,21,24,27]
private noncomputable def box1417 : List (Fin 29) := [0,6,9,12,20,25,28]
private noncomputable def box1418 : List (Fin 29) := [0,6,8,12,19,27,28]
private noncomputable def box1419 : List (Fin 29) := [3,6,12,15,16,19,25]
private noncomputable def box1420 : List (Fin 29) := [3,5,11,17,18,19,25]
private noncomputable def box1421 : List (Fin 29) := [2,3,10,13,20,23,26]
private noncomputable def box1422 : List (Fin 29) := [2,5,11,13,15,24,26]
private noncomputable def box1423 : List (Fin 29) := [0,2,13,16,23,24,28]
private noncomputable def box1424 : List (Fin 29) := [2,3,11,12,16,24,28]
private noncomputable def box1425 : List (Fin 29) := [5,9,11,12,14,21,22]
private noncomputable def box1426 : List (Fin 29) := [5,8,10,13,16,18,22]
private noncomputable def box1427 : List (Fin 29) := [3,5,7,13,19,21,26]
private noncomputable def box1428 : List (Fin 29) := [3,5,7,16,17,20,27]
private noncomputable def box1429 : List (Fin 29) := [2,5,7,10,16,25,28]
private noncomputable def leaf205 : SignCertificate.Tree 29 := .leaf [(22968,box1411),(4002,box1412),(42514,box1413),(11107,box1414),(7511,box1415),(3422,box1416),(7221,box1417),(18908,box1418),(43529,box1419),(10382,box1420),(39991,box1421),(2088,box1422),(10469,box1423),(1073,box1424),(9860,box1425),(24273,box1426),(3770,box1427),(10759,box1428),(19459,box1429),(40571,box14)] [] 80591
private theorem checked205 : leaf205.checkCount tally 6 376740 mask203 pos203 neg188 := by decide +kernel
private theorem ok205 : SignCertificate.Excludes 28 6 pos203 neg188 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf205 thresholdOK eq203 checked205
private theorem ok203 : SignCertificate.Excludes 28 6 pos201 neg188 := SignCertificate.splitExcludes box1387 (by decide) ok205 ok204
private theorem ok201 : SignCertificate.Excludes 28 6 pos199 neg188 := SignCertificate.splitExcludes box1369 (by decide) ok203 ok202
private theorem ok199 : SignCertificate.Excludes 28 6 pos197 neg188 := SignCertificate.splitExcludes box1353 (by decide) ok201 ok200
private theorem ok197 : SignCertificate.Excludes 28 6 pos195 neg188 := SignCertificate.splitExcludes box1329 (by decide) ok199 ok198
private theorem ok195 : SignCertificate.Excludes 28 6 pos193 neg188 := SignCertificate.splitExcludes box1315 (by decide) ok197 ok196
private theorem ok193 : SignCertificate.Excludes 28 6 pos191 neg188 := SignCertificate.splitExcludes box1308 (by decide) ok195 ok194
private theorem ok191 : SignCertificate.Excludes 28 6 pos189 neg188 := SignCertificate.splitExcludes box1301 (by decide) ok193 ok192
private theorem ok189 : SignCertificate.Excludes 28 6 pos186 neg188 := SignCertificate.splitExcludes box1291 (by decide) ok191 ok190
private noncomputable def box1430 : List (Fin 29) := [1,2,5,11,15,26,28]
private noncomputable def pos206 := box1430 :: pos188
private noncomputable def neg206 := box1430 :: seedNeg
private noncomputable def mask206 := fullMask 1 box1430 ||| mask188
private theorem eq206 : fullUnion 1 pos206 = mask206 := congrArg (fun a => fullMask 1 box1430 ||| a) eq188
private noncomputable def box1431 : List (Fin 29) := [6,9,12,16,19,20,22]
private noncomputable def box1432 : List (Fin 29) := [4,8,12,15,17,19,25]
private noncomputable def box1433 : List (Fin 29) := [5,7,12,15,18,19,25]
private noncomputable def box1434 : List (Fin 29) := [4,7,8,17,18,23,25]
private noncomputable def box1435 : List (Fin 29) := [5,9,12,14,18,20,23]
private noncomputable def box1436 : List (Fin 29) := [4,7,9,13,19,22,25]
private noncomputable def box1437 : List (Fin 29) := [7,9,12,16,18,20,22]
private noncomputable def box1438 : List (Fin 29) := [6,8,12,16,17,20,23]
private noncomputable def box1439 : List (Fin 29) := [4,8,11,16,18,22,23]
private noncomputable def leaf207 : SignCertificate.Tree 29 := .leaf [(29,box1431),(203,box14),(203,box1430),(29,box1432),(29,box1433),(29,box1434),(29,box1435),(116,box1436),(29,box1437),(116,box1438),(29,box1439)] [] 203
private theorem checked207 : leaf207.checkCount tally 6 376740 mask188 pos188 neg206 := by decide +kernel
private theorem ok207 : SignCertificate.Excludes 28 6 pos188 neg206 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf207 thresholdOK eq188 checked207
private noncomputable def box1440 : List (Fin 29) := [3,5,10,11,17,19,21]
private noncomputable def pos208 := box1440 :: pos206
private noncomputable def neg208 := box1440 :: seedNeg
private noncomputable def mask208 := fullMask 1 box1440 ||| mask206
private theorem eq208 : fullUnion 1 pos208 = mask208 := congrArg (fun a => fullMask 1 box1440 ||| a) eq206
private noncomputable def box1441 : List (Fin 29) := [1,6,9,15,22,23,28]
private noncomputable def box1442 : List (Fin 29) := [7,8,13,15,16,18,25]
private noncomputable def box1443 : List (Fin 29) := [2,6,9,14,18,23,27]
private noncomputable def box1444 : List (Fin 29) := [2,7,8,13,18,25,27]
private noncomputable def box1445 : List (Fin 29) := [1,7,8,14,22,24,28]
private noncomputable def box1446 : List (Fin 29) := [1,6,8,16,23,25,27]
private noncomputable def box1447 : List (Fin 29) := [2,7,12,14,16,22,27]
private noncomputable def box1448 : List (Fin 29) := [2,6,12,13,16,22,28]
private noncomputable def box1449 : List (Fin 29) := [2,8,9,14,16,22,28]
private noncomputable def box1450 : List (Fin 29) := [1,7,13,16,18,24,27]
private noncomputable def leaf209 : SignCertificate.Tree 29 := .leaf [(261,box1441),(406,box1440),(58,box1442),(406,box13),(87,box1443),(203,box1444),(58,box1445),(29,box1446),(29,box1447),(29,box1448),(58,box1449),(58,box1450)] [] 406
private theorem checked209 : leaf209.checkCount tally 6 376740 mask206 pos206 neg208 := by decide +kernel
private theorem ok209 : SignCertificate.Excludes 28 6 pos206 neg208 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf209 thresholdOK eq206 checked209
private noncomputable def box1451 : List (Fin 29) := [1,7,10,11,13,18,28]
private noncomputable def pos210 := box1451 :: pos208
private noncomputable def neg210 := box1451 :: seedNeg
private noncomputable def mask210 := fullMask 1 box1451 ||| mask208
private theorem eq210 : fullUnion 1 pos210 = mask210 := congrArg (fun a => fullMask 1 box1451 ||| a) eq208
private noncomputable def box1452 : List (Fin 29) := [3,6,8,15,21,23,25]
private noncomputable def box1453 : List (Fin 29) := [3,5,9,15,21,23,25]
private noncomputable def box1454 : List (Fin 29) := [4,8,9,15,16,22,25]
private noncomputable def box1455 : List (Fin 29) := [2,6,12,17,19,22,25]
private noncomputable def box1456 : List (Fin 29) := [2,6,9,15,17,23,27]
private noncomputable def box1457 : List (Fin 29) := [3,6,9,14,19,23,25]
private noncomputable def box1458 : List (Fin 29) := [3,5,8,16,17,23,27]
private noncomputable def box1459 : List (Fin 29) := [2,5,8,15,20,23,27]
private noncomputable def box1460 : List (Fin 29) := [5,8,13,15,19,21,22]
private noncomputable def box1461 : List (Fin 29) := [2,5,9,17,19,22,27]
private noncomputable def box1462 : List (Fin 29) := [3,6,12,15,16,21,26]
private noncomputable def box1463 : List (Fin 29) := [2,9,15,16,17,21,25]
private noncomputable def leaf211 : SignCertificate.Tree 29 := .leaf [(58,box14),(609,box1451),(348,box1452),(29,box1453),(58,box1454),(551,box13),(87,box1455),(58,box1456),(58,box1457),(58,box1458),(58,box1459),(87,box1460),(377,box1461),(58,box1462),(29,box1463)] [] 609
private theorem checked211 : leaf211.checkCount tally 6 376740 mask208 pos208 neg210 := by decide +kernel
private theorem ok211 : SignCertificate.Excludes 28 6 pos208 neg210 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf211 thresholdOK eq208 checked211
private noncomputable def box1464 : List (Fin 29) := [1,7,10,15,18,21,23]
private noncomputable def pos212 := box1464 :: pos210
private noncomputable def neg212 := box1464 :: seedNeg
private noncomputable def mask212 : Nat := unionDigits% 29 1 1 mask180 [1,6,11,16,17,19,23] [1,2,9,13,18,20,27] [5,7,8,11,13,17,23] [0,7,12,15,18,23,26] [1,2,5,11,15,26,28] [3,5,10,11,17,19,21] [1,7,10,11,13,18,28] [1,7,10,15,18,21,23]
private theorem cached212 : fullMask 1 box1464 ||| mask210 = mask212 := by decide +kernel
private theorem eq212 : fullUnion 1 pos212 = mask212 := (congrArg (fun a => fullMask 1 box1464 ||| a) eq210).trans cached212
private noncomputable def box1465 : List (Fin 29) := [2,5,9,16,19,24,26]
private noncomputable def box1466 : List (Fin 29) := [2,5,9,13,19,22,28]
private noncomputable def box1467 : List (Fin 29) := [2,5,10,14,17,24,27]
private noncomputable def box1468 : List (Fin 29) := [2,5,8,15,16,25,28]
private noncomputable def box1469 : List (Fin 29) := [2,6,8,13,16,25,28]
private noncomputable def box1470 : List (Fin 29) := [3,5,11,14,19,20,27]
private noncomputable def box1471 : List (Fin 29) := [4,6,9,13,17,20,27]
private noncomputable def box1472 : List (Fin 29) := [3,5,12,16,17,20,27]
private noncomputable def box1473 : List (Fin 29) := [5,8,10,13,16,19,26]
private noncomputable def box1474 : List (Fin 29) := [3,6,9,11,17,22,28]
private noncomputable def box1475 : List (Fin 29) := [3,9,11,14,17,19,26]
private noncomputable def box1476 : List (Fin 29) := [3,6,8,14,17,22,27]
private noncomputable def box1477 : List (Fin 29) := [4,9,12,13,17,19,25]
private noncomputable def box1478 : List (Fin 29) := [2,6,8,13,19,24,27]
private noncomputable def box1479 : List (Fin 29) := [5,9,10,15,16,19,25]
private noncomputable def box1480 : List (Fin 29) := [2,5,8,13,19,25,27]
private noncomputable def leaf213 : SignCertificate.Tree 29 := .leaf [(29,box1465),(116,box1466),(29,box1467),(145,box14),(812,box1464),(174,box1468),(667,box13),(58,box1469),(29,box1470),(58,box1471),(58,box1472),(87,box1473),(464,box1474),(29,box1475),(87,box1476),(87,box1477),(145,box1478),(29,box1479),(261,box1480)] [] 812
private theorem checked213 : leaf213.checkCount tally 6 376740 mask210 pos210 neg212 := by decide +kernel
private theorem ok213 : SignCertificate.Excludes 28 6 pos210 neg212 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf213 thresholdOK eq210 checked213
private noncomputable def box1481 : List (Fin 29) := [4,6,9,12,16,18,23]
private noncomputable def pos214 := box1481 :: pos212
private noncomputable def neg214 := box1481 :: seedNeg
private noncomputable def mask214 := fullMask 1 box1481 ||| mask212
private theorem eq214 : fullUnion 1 pos214 = mask214 := congrArg (fun a => fullMask 1 box1481 ||| a) eq212
private noncomputable def box1482 : List (Fin 29) := [2,5,7,13,20,25,27]
private noncomputable def box1483 : List (Fin 29) := [2,5,7,11,20,25,28]
private noncomputable def box1484 : List (Fin 29) := [2,5,8,11,20,24,28]
private noncomputable def box1485 : List (Fin 29) := [1,5,8,17,19,25,28]
private noncomputable def box1486 : List (Fin 29) := [1,7,11,16,19,22,28]
private noncomputable def box1487 : List (Fin 29) := [3,7,8,13,19,22,26]
private noncomputable def box1488 : List (Fin 29) := [1,5,8,13,22,25,28]
private noncomputable def box1489 : List (Fin 29) := [2,7,8,14,19,22,27]
private noncomputable def box1490 : List (Fin 29) := [2,7,13,15,18,22,25]
private noncomputable def box1491 : List (Fin 29) := [2,8,11,15,20,21,25]
private noncomputable def box1492 : List (Fin 29) := [2,7,10,15,17,20,28]
private noncomputable def box1493 : List (Fin 29) := [2,7,10,13,19,20,28]
private noncomputable def leaf215 : SignCertificate.Tree 29 := .leaf [(58,box1482),(29,box1483),(29,box1484),(522,box14),(609,box1481),(145,box1485),(29,box630),(203,box627),(203,box1486),(87,box1487),(58,box1488),(290,box13),(29,box1489),(29,box1490),(58,box1491),(58,box1492),(87,box1493)] [] 609
private theorem checked215 : leaf215.checkCount tally 6 376740 mask212 pos212 neg214 := by decide +kernel
private theorem ok215 : SignCertificate.Excludes 28 6 pos212 neg214 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf215 thresholdOK eq212 checked215
private noncomputable def box1494 : List (Fin 29) := [1,2,6,13,22,23,28]
private noncomputable def pos216 := box1494 :: pos214
private noncomputable def neg216 := box1494 :: seedNeg
private noncomputable def mask216 := fullMask 1 box1494 ||| mask214
private theorem eq216 : fullUnion 1 pos216 = mask216 := congrArg (fun a => fullMask 1 box1494 ||| a) eq214
private noncomputable def box1495 : List (Fin 29) := [4,9,11,13,17,19,25]
private noncomputable def box1496 : List (Fin 29) := [1,9,14,16,18,21,27]
private noncomputable def box1497 : List (Fin 29) := [5,8,9,15,16,18,27]
private noncomputable def box1498 : List (Fin 29) := [7,8,9,12,19,20,25]
private noncomputable def box1499 : List (Fin 29) := [2,9,10,16,18,20,26]
private noncomputable def box1500 : List (Fin 29) := [5,8,10,12,17,19,26]
private noncomputable def box1501 : List (Fin 29) := [7,9,11,13,16,18,25]
private noncomputable def box1502 : List (Fin 29) := [6,9,10,11,17,21,25]
private noncomputable def box1503 : List (Fin 29) := [5,8,11,14,18,20,23]
private noncomputable def box1504 : List (Fin 29) := [5,8,12,15,16,18,25]
private noncomputable def box1505 : List (Fin 29) := [1,7,12,16,19,21,28]
private noncomputable def box1506 : List (Fin 29) := [3,7,8,12,18,20,28]
private noncomputable def box1507 : List (Fin 29) := [4,8,10,15,17,19,25]
private noncomputable def box1508 : List (Fin 29) := [4,7,8,12,17,21,27]
private noncomputable def box1509 : List (Fin 29) := [5,7,8,11,17,21,27]
private noncomputable def box1510 : List (Fin 29) := [4,7,11,15,17,19,25]
private noncomputable def box1511 : List (Fin 29) := [3,6,9,16,19,21,25]
private noncomputable def box1512 : List (Fin 29) := [3,5,9,16,18,21,26]
private noncomputable def box1513 : List (Fin 29) := [7,9,11,15,17,20,22]
private noncomputable def leaf217 : SignCertificate.Tree 29 := .leaf [(406,box1364),(4756,box14),(232,box1020),(5916,box1494),(261,box1495),(232,box1496),(1247,box1497),(203,box1498),(580,box1499),(1276,box1500),(1943,box1197),(319,box1501),(29,box1502),(1740,box13),(580,box1503),(812,box1504),(116,box1505),(232,box1506),(1653,box1507),(174,box1508),(87,box1509),(2436,box1510),(551,box1511),(551,box1512),(580,box1513)] [] 6496
private theorem checked217 : leaf217.checkCount tally 6 376740 mask214 pos214 neg216 := by decide +kernel
private theorem ok217 : SignCertificate.Excludes 28 6 pos214 neg216 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf217 thresholdOK eq214 checked217
private noncomputable def box1514 : List (Fin 29) := [3,5,8,11,18,21,25]
private noncomputable def pos218 := box1514 :: pos216
private noncomputable def neg218 := box1514 :: seedNeg
private noncomputable def mask218 := fullMask 1 box1514 ||| mask216
private theorem eq218 : fullUnion 1 pos218 = mask218 := congrArg (fun a => fullMask 1 box1514 ||| a) eq216
private noncomputable def box1515 : List (Fin 29) := [7,9,12,15,17,18,23]
private noncomputable def box1516 : List (Fin 29) := [2,5,9,15,19,22,26]
private noncomputable def box1517 : List (Fin 29) := [2,6,9,16,19,23,25]
private noncomputable def box1518 : List (Fin 29) := [1,8,9,15,18,23,28]
private noncomputable def box1519 : List (Fin 29) := [6,7,11,15,17,20,23]
private noncomputable def box1520 : List (Fin 29) := [2,8,11,14,17,19,27]
private noncomputable def box1521 : List (Fin 29) := [2,6,10,13,16,22,27]
private noncomputable def box1522 : List (Fin 29) := [2,7,11,13,17,20,27]
private noncomputable def box1523 : List (Fin 29) := [4,7,9,15,17,20,25]
private noncomputable def box1524 : List (Fin 29) := [1,7,10,13,19,23,28]
private noncomputable def box1525 : List (Fin 29) := [1,6,13,16,19,22,27]
private noncomputable def box1526 : List (Fin 29) := [1,6,12,15,17,23,28]
private noncomputable def box1527 : List (Fin 29) := [1,7,10,16,17,23,28]
private noncomputable def box1528 : List (Fin 29) := [4,6,9,13,16,19,28]
private noncomputable def box1529 : List (Fin 29) := [4,6,9,15,16,19,27]
private noncomputable def box1530 : List (Fin 29) := [2,7,9,14,16,22,27]
private noncomputable def leaf219 : SignCertificate.Tree 29 := .leaf [(232,box1515),(522,box14),(522,box1516),(87,box1049),(203,box1517),(203,box1518),(145,box1519),(2117,box13),(319,box1520),(580,box1521),(58,box1522),(319,box1523),(2117,box1514),(812,box1524),(580,box1525),(522,box673),(319,box1526),(725,box1527),(58,box1528),(145,box1529),(348,box1530)] [] 2639
private theorem checked219 : leaf219.checkCount tally 6 376740 mask216 pos216 neg218 := by decide +kernel
private theorem ok219 : SignCertificate.Excludes 28 6 pos216 neg218 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf219 thresholdOK eq216 checked219
private noncomputable def box1531 : List (Fin 29) := [2,4,7,15,20,22,27]
private noncomputable def box1532 : List (Fin 29) := [1,4,6,12,22,26,28]
private noncomputable def box1533 : List (Fin 29) := [1,5,7,16,17,25,28]
private noncomputable def box1534 : List (Fin 29) := [1,5,8,12,19,25,28]
private noncomputable def box1535 : List (Fin 29) := [3,5,9,13,17,22,26]
private noncomputable def box1536 : List (Fin 29) := [5,9,12,15,16,18,22]
private noncomputable def box1537 : List (Fin 29) := [3,9,12,14,17,19,23]
private noncomputable def box1538 : List (Fin 29) := [5,9,11,13,17,19,22]
private noncomputable def box1539 : List (Fin 29) := [5,8,11,13,16,20,23]
private noncomputable def box1540 : List (Fin 29) := [2,7,8,12,14,23,28]
private noncomputable def box1541 : List (Fin 29) := [2,6,10,13,16,23,26]
private noncomputable def box1542 : List (Fin 29) := [2,6,7,13,18,21,28]
private noncomputable def box1543 : List (Fin 29) := [2,6,8,13,18,23,26]
private noncomputable def box1544 : List (Fin 29) := [1,7,8,11,18,25,28]
private noncomputable def box1545 : List (Fin 29) := [1,4,9,17,20,22,28]
private noncomputable def box1546 : List (Fin 29) := [1,4,11,18,20,23,26]
private noncomputable def box1547 : List (Fin 29) := [4,8,11,14,18,20,22]
private noncomputable def box1548 : List (Fin 29) := [2,4,9,11,18,23,28]
private noncomputable def box1549 : List (Fin 29) := [2,6,10,16,19,21,25]
private noncomputable def box1550 : List (Fin 29) := [3,7,9,15,17,21,25]
private noncomputable def box1551 : List (Fin 29) := [1,4,7,16,20,25,27]
private noncomputable def box1552 : List (Fin 29) := [3,7,11,13,16,21,25]
private noncomputable def leaf220 : SignCertificate.Tree 29 := .leaf [(145,box1531),(116,box1532),(406,box1533),(580,box1534),(1653,box14),(783,box13),(116,box1535),(290,box1536),(464,box1537),(1160,box1538),(232,box1539),(203,box1540),(551,box1541),(464,box1542),(725,box1543),(377,box1544),(174,box1545),(145,box1546),(319,box1547),(116,box1548),(232,box1549),(116,box1550),(638,box1551),(87,box1552)] [] 2436
private theorem checked220 : leaf220.checkCount tally 6 376740 mask218 pos218 seedNeg := by decide +kernel
private theorem ok220 : SignCertificate.Excludes 28 6 pos218 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf220 thresholdOK eq218 checked220
private theorem ok218 : SignCertificate.Excludes 28 6 pos216 seedNeg := SignCertificate.splitExcludes box1514 (by decide) ok220 ok219
private theorem ok216 : SignCertificate.Excludes 28 6 pos214 seedNeg := SignCertificate.splitExcludes box1494 (by decide) ok218 ok217
private theorem ok214 : SignCertificate.Excludes 28 6 pos212 seedNeg := SignCertificate.splitExcludes box1481 (by decide) ok216 ok215
private theorem ok212 : SignCertificate.Excludes 28 6 pos210 seedNeg := SignCertificate.splitExcludes box1464 (by decide) ok214 ok213
private theorem ok210 : SignCertificate.Excludes 28 6 pos208 seedNeg := SignCertificate.splitExcludes box1451 (by decide) ok212 ok211
private theorem ok208 : SignCertificate.Excludes 28 6 pos206 seedNeg := SignCertificate.splitExcludes box1440 (by decide) ok210 ok209
private theorem ok206 : SignCertificate.Excludes 28 6 pos188 seedNeg := SignCertificate.splitExcludes box1430 (by decide) ok208 ok207
private theorem ok188 : SignCertificate.Excludes 28 6 pos186 seedNeg := SignCertificate.splitExcludes box1290 (by decide) ok206 ok189
private theorem ok186 : SignCertificate.Excludes 28 6 pos184 seedNeg := SignCertificate.splitExcludes box1280 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 28 6 pos182 seedNeg := SignCertificate.splitExcludes box1266 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 28 6 pos180 seedNeg := SignCertificate.splitExcludes box1254 (by decide) ok184 ok183
private theorem ok180 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box1245 (by decide) ok182 ok181
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box751 (by decide) ok180 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box520 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box735 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box718 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box712 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box705 (by decide) ok104 ok103
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box15 (by decide) ok102 ok1

theorem region22 : SignCertificate.Excludes 28 6 [[0,8,12,16,20,21,25],[0,5,9,13,18,24,27],[5,6,8,9,13,17,22],[1,5,8,10,15,18,27],[1,5,11,13,16,18,22],[1,4,7,9,15,20,26],[0,2,9,15,19,23,28],[2,6,8,12,16,18,23],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,12,14,20,24,26],[0,3,10,14,21,24,27]] := ok0

end MMSConjecture.N29K7
