import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,8,12,15,19,23,24]
private noncomputable def box1 : List (Fin 29) := [4,6,7,10,14,15,22]
private noncomputable def box2 : List (Fin 29) := [2,4,7,9,16,22,25]
private noncomputable def box3 : List (Fin 29) := [1,4,7,10,15,19,27]
private noncomputable def box4 : List (Fin 29) := [2,6,9,12,15,18,24]
private noncomputable def box5 : List (Fin 29) := [1,6,9,13,16,20,24]
private noncomputable def box6 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box7 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box8 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box9 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box10 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box11 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box12 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box13 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13]
private noncomputable def box14 : List (Fin 29) := [0,10,12,13,18,21,26]
private noncomputable def box15 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def box16 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box14,box15,box16]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [1,6,9,13,16,20,24] [2,6,9,12,15,18,24] [1,4,7,10,15,19,27] [2,4,7,9,16,22,25] [4,6,7,10,14,15,22] [0,8,12,15,19,23,24]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box17 : List (Fin 29) := [0,5,9,11,15,25,28]
private noncomputable def pos0 := box17 :: seedPos
private noncomputable def neg0 := box17 :: seedNeg
private noncomputable def mask0 := fullMask 1 box17 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box17 ||| a) seedEq
private noncomputable def box18 : List (Fin 29) := [3,4,7,11,15,20,24]
private noncomputable def pos1 := box18 :: seedPos
private noncomputable def neg1 := box18 :: neg0
private noncomputable def mask1 := fullMask 1 box18 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [2,8,10,14,21,22,27]
private noncomputable def box20 : List (Fin 29) := [1,7,13,17,19,22,28]
private noncomputable def box21 : List (Fin 29) := [2,6,10,16,19,23,27]
private noncomputable def box22 : List (Fin 29) := [2,8,9,16,19,23,27]
private noncomputable def box23 : List (Fin 29) := [1,7,8,17,21,25,28]
private noncomputable def box24 : List (Fin 29) := [2,6,14,16,18,22,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(29,box19),(87,box16),(232,box18),(145,box17),(29,box20),(116,box14),(58,box21),(58,box22),(29,box23),(58,box24)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box25 : List (Fin 29) := [0,3,9,16,20,23,28]
private noncomputable def pos3 := box25 :: pos1
private noncomputable def neg3 := box25 :: neg0
private noncomputable def mask3 := fullMask 1 box25 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box25 ||| a) eq1
private noncomputable def box26 : List (Fin 29) := [1,4,10,15,17,21,24]
private noncomputable def pos4 := box26 :: pos1
private noncomputable def neg4 := box26 :: neg3
private noncomputable def mask4 := fullMask 1 box26 ||| mask1
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box26 ||| a) eq1
private noncomputable def box27 : List (Fin 29) := [4,6,9,14,19,23,26]
private noncomputable def box28 : List (Fin 29) := [4,6,8,14,19,23,27]
private noncomputable def box29 : List (Fin 29) := [6,7,8,14,19,23,26]
private noncomputable def box30 : List (Fin 29) := [2,7,11,13,19,23,27]
private noncomputable def box31 : List (Fin 29) := [2,7,11,14,19,22,27]
private noncomputable def box32 : List (Fin 29) := [3,9,13,14,19,20,26]
private noncomputable def box33 : List (Fin 29) := [3,7,12,14,16,22,27]
private noncomputable def box34 : List (Fin 29) := [3,7,9,14,17,23,27]
private noncomputable def box35 : List (Fin 29) := [3,6,12,14,18,21,27]
private noncomputable def box36 : List (Fin 29) := [5,6,9,13,18,22,27]
private noncomputable def box37 : List (Fin 29) := [6,8,12,14,18,20,25]
private noncomputable def box38 : List (Fin 29) := [3,7,9,13,20,22,27]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(435,box15),(319,box17),(1218,box26),(145,box27),(87,box28),(145,box29),(290,box30),(116,box31),(29,box32),(58,box25),(58,box14),(29,box33),(87,box34),(87,box35),(29,box36),(145,box37),(145,box38)] [(58,box8)] 812
private theorem checked5 : leaf5.checkCount tally 6 376740 mask1 pos1 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos1 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq1 checked5
private noncomputable def box39 : List (Fin 29) := [1,3,5,8,15,23,28]
private noncomputable def pos6 := box39 :: pos4
private noncomputable def neg6 := box39 :: neg3
private noncomputable def mask6 := fullMask 1 box39 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box39 ||| a) eq4
private noncomputable def box40 : List (Fin 29) := [4,9,15,16,19,20,24]
private noncomputable def box41 : List (Fin 29) := [4,9,11,17,18,20,25]
private noncomputable def box42 : List (Fin 29) := [4,6,11,15,18,24,25]
private noncomputable def box43 : List (Fin 29) := [4,7,13,16,19,22,24]
private noncomputable def box44 : List (Fin 29) := [2,4,13,17,20,24,27]
private noncomputable def box45 : List (Fin 29) := [2,6,9,14,19,25,27]
private noncomputable def box46 : List (Fin 29) := [5,7,11,17,19,20,25]
private noncomputable def box47 : List (Fin 29) := [4,7,9,18,20,22,25]
private noncomputable def box48 : List (Fin 29) := [2,7,13,16,17,22,27]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(1102,box39),(1102,box14),(29,box40),(203,box41),(29,box42),(290,box43),(174,box44),(203,box45),(290,box46),(87,box47),(145,box48)] [(290,box6)] 812
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box49 : List (Fin 29) := [0,5,8,18,21,23,26]
private noncomputable def pos8 := box49 :: pos6
private noncomputable def neg8 := box49 :: neg3
private noncomputable def mask8 := fullMask 1 box49 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box49 ||| a) eq6
private noncomputable def box50 : List (Fin 29) := [4,7,10,12,15,17,19]
private noncomputable def pos9 := box50 :: pos6
private noncomputable def neg9 := box50 :: neg8
private noncomputable def mask9 := fullMask 1 box50 ||| mask6
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box50 ||| a) eq6
private noncomputable def box51 : List (Fin 29) := [2,4,12,14,23,25,27]
private noncomputable def box52 : List (Fin 29) := [2,6,11,13,21,23,27]
private noncomputable def box53 : List (Fin 29) := [3,6,13,14,20,24,25]
private noncomputable def box54 : List (Fin 29) := [2,10,13,14,20,24,25]
private noncomputable def box55 : List (Fin 29) := [2,6,10,14,18,25,27]
private noncomputable def box56 : List (Fin 29) := [2,6,12,14,20,22,27]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(29,box15),(203,box50),(29,box51),(58,box17),(174,box49),(29,box52),(145,box25),(29,box53),(29,box54),(29,box55),(29,box14),(87,box56)] [(29,box6)] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask6 pos6 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos6 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq6 checked10
private noncomputable def box57 : List (Fin 29) := [1,3,12,16,19,21,24]
private noncomputable def pos11 := box57 :: pos9
private noncomputable def neg11 := box57 :: neg8
private noncomputable def mask11 := fullMask 1 box57 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box57 ||| a) eq9
private noncomputable def box58 : List (Fin 29) := [4,7,10,14,17,20,27]
private noncomputable def box59 : List (Fin 29) := [4,7,8,14,18,22,27]
private noncomputable def box60 : List (Fin 29) := [2,6,10,14,19,23,27]
private noncomputable def box61 : List (Fin 29) := [2,6,8,14,20,25,27]
private noncomputable def box62 : List (Fin 29) := [4,8,9,13,17,23,26]
private noncomputable def box63 : List (Fin 29) := [4,7,8,13,21,23,26]
private noncomputable def box64 : List (Fin 29) := [6,8,10,13,15,23,26]
private noncomputable def box65 : List (Fin 29) := [2,7,10,14,17,24,27]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(580,box57),(406,box17),(145,box49),(145,box58),(174,box59),(87,box14),(145,box60),(29,box61),(29,box62),(29,box63),(87,box64),(58,box65)] [(145,box8),(87,box0)] 406
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box66 : List (Fin 29) := [2,7,11,13,16,19,22]
private noncomputable def pos13 := box66 :: pos11
private noncomputable def neg13 := box66 :: neg8
private noncomputable def mask13 := fullMask 1 box66 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box66 ||| a) eq11
private noncomputable def box67 : List (Fin 29) := [3,4,9,15,20,25,27]
private noncomputable def box68 : List (Fin 29) := [3,4,10,14,20,25,27]
private noncomputable def box69 : List (Fin 29) := [3,4,14,15,19,23,27]
private noncomputable def box70 : List (Fin 29) := [3,6,10,12,17,24,27]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(464,box66),(261,box17),(348,box49),(87,box67),(58,box68),(145,box25),(58,box69),(58,box14),(203,box70)] [] 406
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box71 : List (Fin 29) := [1,5,8,12,17,21,26]
private noncomputable def pos15 := box71 :: pos13
private noncomputable def neg15 := box71 :: neg8
private noncomputable def mask15 := fullMask 1 box71 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box71 ||| a) eq13
private noncomputable def box72 : List (Fin 29) := [2,4,13,16,19,24,27]
private noncomputable def box73 : List (Fin 29) := [4,7,12,15,19,23,24]
private noncomputable def box74 : List (Fin 29) := [4,7,10,14,18,23,25]
private noncomputable def box75 : List (Fin 29) := [3,7,11,14,18,24,25]
private noncomputable def box76 : List (Fin 29) := [3,7,11,15,19,22,25]
private noncomputable def box77 : List (Fin 29) := [4,9,12,14,16,22,25]
private noncomputable def box78 : List (Fin 29) := [2,4,13,15,20,24,27]
private noncomputable def box79 : List (Fin 29) := [4,11,14,15,18,20,24]
private noncomputable def box80 : List (Fin 29) := [4,7,12,16,19,20,25]
private noncomputable def box81 : List (Fin 29) := [4,7,11,16,19,23,24]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(725,box71),(58,box72),(145,box17),(261,box25),(87,box73),(58,box74),(87,box75),(58,box76),(29,box77),(29,box78),(87,box79),(29,box80),(29,box81)] [] 406
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box82 : List (Fin 29) := [4,5,6,8,11,18,27]
private noncomputable def pos17 := box82 :: pos15
private noncomputable def neg17 := box82 :: neg8
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [3,4,7,11,15,20,24] [1,4,10,15,17,21,24] [1,3,5,8,15,23,28] [4,7,10,12,15,17,19] [1,3,12,16,19,21,24] [2,7,11,13,16,19,22] [1,5,8,12,17,21,26] [4,5,6,8,11,18,27]
private theorem cached17 : fullMask 1 box82 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box82 ||| a) eq15).trans cached17
private noncomputable def box83 : List (Fin 29) := [2,10,13,15,19,22,25]
private noncomputable def box84 : List (Fin 29) := [2,10,14,17,19,23,24]
private noncomputable def box85 : List (Fin 29) := [1,10,14,16,22,24,25]
private noncomputable def box86 : List (Fin 29) := [3,7,13,15,20,23,24]
private noncomputable def box87 : List (Fin 29) := [2,7,13,15,17,24,26]
private noncomputable def box88 : List (Fin 29) := [2,7,13,17,20,22,25]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(203,box82),(29,box83),(145,box14),(29,box17),(174,box25),(29,box84),(58,box85),(29,box86),(58,box87),(87,box88)] [] 203
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box89 : List (Fin 29) := [1,3,6,10,19,24,27]
private noncomputable def pos19 := box89 :: pos17
private noncomputable def neg19 := box89 :: neg8
private noncomputable def mask19 := fullMask 1 box89 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box89 ||| a) eq17
private noncomputable def box90 : List (Fin 29) := [2,6,9,13,19,22,28]
private noncomputable def box91 : List (Fin 29) := [7,12,14,16,17,21,22]
private noncomputable def box92 : List (Fin 29) := [5,8,13,15,18,21,23]
private noncomputable def box93 : List (Fin 29) := [4,8,14,15,19,22,23]
private noncomputable def box94 : List (Fin 29) := [4,12,15,16,17,21,23]
private noncomputable def box95 : List (Fin 29) := [4,8,12,14,16,22,25]
private noncomputable def box96 : List (Fin 29) := [4,7,12,15,17,21,25]
private noncomputable def box97 : List (Fin 29) := [4,8,13,16,17,21,24]
private noncomputable def box98 : List (Fin 29) := [2,5,8,17,22,23,27]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(87,box90),(203,box17),(638,box89),(348,box14),(29,box91),(58,box92),(29,box93),(58,box94),(116,box25),(145,box95),(58,box96),(87,box97),(87,box98),(58,box16)] [(319,box8)] 406
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box99 : List (Fin 29) := [3,4,8,13,18,20,24]
private noncomputable def pos21 := box99 :: pos19
private noncomputable def neg21 := box99 :: neg8
private noncomputable def mask21 := fullMask 1 box99 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box99 ||| a) eq19
private noncomputable def box100 : List (Fin 29) := [2,7,10,14,17,23,27]
private noncomputable def box101 : List (Fin 29) := [2,6,12,15,20,22,26]
private noncomputable def box102 : List (Fin 29) := [1,7,12,17,21,22,27]
private noncomputable def box103 : List (Fin 29) := [2,7,12,16,17,23,26]
private noncomputable def box104 : List (Fin 29) := [2,6,10,16,18,22,27]
private noncomputable def box105 : List (Fin 29) := [1,7,12,16,19,23,27]
private noncomputable def box106 : List (Fin 29) := [1,7,10,16,22,23,27]
private noncomputable def box107 : List (Fin 29) := [2,6,13,15,19,22,26]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(58,box100),(232,box99),(203,box17),(58,box14),(58,box16),(29,box101),(58,box102),(29,box103),(58,box104),(29,box105),(29,box106),(29,box107)] [(29,box8)] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box108 : List (Fin 29) := [1,7,10,14,18,20,23]
private noncomputable def pos23 := box108 :: pos21
private noncomputable def neg23 := box108 :: neg8
private noncomputable def mask23 := fullMask 1 box108 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box108 ||| a) eq21
private noncomputable def box109 : List (Fin 29) := [2,5,11,15,17,24,27]
private noncomputable def box110 : List (Fin 29) := [4,6,13,14,17,22,25]
private noncomputable def box111 : List (Fin 29) := [4,6,9,13,16,22,27]
private noncomputable def box112 : List (Fin 29) := [2,4,9,18,19,25,27]
private noncomputable def box113 : List (Fin 29) := [2,5,12,17,19,23,26]
private noncomputable def box114 : List (Fin 29) := [3,6,11,13,19,22,26]
private noncomputable def box115 : List (Fin 29) := [3,4,13,16,17,24,27]
private noncomputable def box116 : List (Fin 29) := [3,6,12,16,17,24,25]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(58,box109),(116,box15),(58,box110),(290,box108),(87,box111),(87,box17),(29,box112),(29,box113),(29,box114),(29,box49),(29,box115),(29,box116)] [(29,box0)] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box117 : List (Fin 29) := [4,7,8,11,14,17,25]
private noncomputable def pos25 := box117 :: pos23
private noncomputable def neg25 := box117 :: neg8
private noncomputable def mask25 := fullMask 1 box117 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box117 ||| a) eq23
private noncomputable def box118 : List (Fin 29) := [1,6,10,15,21,24,27]
private noncomputable def box119 : List (Fin 29) := [2,6,10,14,19,22,27]
private noncomputable def box120 : List (Fin 29) := [2,6,12,13,19,22,27]
private noncomputable def box121 : List (Fin 29) := [2,5,12,14,20,24,26]
private noncomputable def box122 : List (Fin 29) := [2,5,13,15,18,22,27]
private noncomputable def box123 : List (Fin 29) := [5,6,11,15,19,22,24]
private noncomputable def box124 : List (Fin 29) := [1,6,15,18,19,24,26]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(29,box118),(203,box117),(29,box119),(203,box25),(87,box49),(87,box120),(58,box14),(29,box121),(58,box122),(29,box123),(29,box124)] [] 203
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box125 : List (Fin 29) := [4,5,7,11,16,19,25]
private noncomputable def pos27 := box125 :: pos25
private noncomputable def neg27 := box125 :: neg8
private noncomputable def mask27 := fullMask 1 box125 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box125 ||| a) eq25
private noncomputable def box126 : List (Fin 29) := [2,5,8,15,21,23,27]
private noncomputable def box127 : List (Fin 29) := [2,9,14,15,21,22,24]
private noncomputable def box128 : List (Fin 29) := [1,8,9,15,22,23,27]
private noncomputable def box129 : List (Fin 29) := [2,6,9,14,17,24,27]
private noncomputable def box130 : List (Fin 29) := [2,6,13,14,17,24,26]
private noncomputable def box131 : List (Fin 29) := [3,6,12,14,15,22,27]
private noncomputable def box132 : List (Fin 29) := [1,6,8,14,20,24,28]
private noncomputable def box133 : List (Fin 29) := [1,8,13,14,20,22,27]
private noncomputable def box134 : List (Fin 29) := [2,6,8,15,18,24,27]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(29,box126),(29,box15),(203,box125),(145,box14),(58,box127),(29,box128),(145,box25),(29,box129),(29,box130),(29,box131),(29,box132),(29,box133),(58,box134)] [] 203
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box135 : List (Fin 29) := [2,4,7,14,17,20,27]
private noncomputable def pos29 := box135 :: pos27
private noncomputable def neg29 := box135 :: neg8
private noncomputable def mask29 := fullMask 1 box135 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box135 ||| a) eq27
private noncomputable def box136 : List (Fin 29) := [3,8,10,13,18,23,25]
private noncomputable def box137 : List (Fin 29) := [5,6,10,15,19,23,24]
private noncomputable def box138 : List (Fin 29) := [3,6,12,16,21,22,24]
private noncomputable def box139 : List (Fin 29) := [5,6,11,16,18,22,24]
private noncomputable def box140 : List (Fin 29) := [1,8,11,16,19,24,26]
private noncomputable def box141 : List (Fin 29) := [3,7,12,16,19,22,24]
private noncomputable def box142 : List (Fin 29) := [6,8,13,14,18,19,24]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(203,box135),(116,box14),(58,box25),(145,box17),(58,box136),(58,box49),(29,box137),(58,box138),(29,box139),(29,box140),(29,box141),(29,box142)] [] 203
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box143 : List (Fin 29) := [2,4,7,12,17,23,26]
private noncomputable def pos31 := box143 :: pos29
private noncomputable def neg31 := box143 :: neg8
private noncomputable def mask31 := fullMask 1 box143 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box143 ||| a) eq29
private noncomputable def box144 : List (Fin 29) := [1,8,11,16,18,22,27]
private noncomputable def box145 : List (Fin 29) := [5,8,12,14,16,20,24]
private noncomputable def box146 : List (Fin 29) := [5,8,10,14,16,20,25]
private noncomputable def box147 : List (Fin 29) := [3,8,9,14,19,22,25]
private noncomputable def box148 : List (Fin 29) := [3,8,10,14,20,22,24]
private noncomputable def box149 : List (Fin 29) := [1,6,13,18,20,21,27]
private noncomputable def box150 : List (Fin 29) := [1,6,10,16,18,22,28]
private noncomputable def box151 : List (Fin 29) := [1,6,11,16,20,22,27]
private noncomputable def box152 : List (Fin 29) := [3,6,14,16,20,21,24]
private noncomputable def box153 : List (Fin 29) := [3,5,13,18,19,21,25]
private noncomputable def box154 : List (Fin 29) := [1,6,12,13,19,22,28]
private noncomputable def box155 : List (Fin 29) := [6,8,11,14,18,19,24]
private noncomputable def box156 : List (Fin 29) := [1,6,14,15,19,22,27]
private noncomputable def box157 : List (Fin 29) := [1,6,9,16,19,24,27]
private noncomputable def box158 : List (Fin 29) := [3,8,10,18,19,21,24]
private noncomputable def box159 : List (Fin 29) := [3,8,11,15,19,21,24]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(290,box25),(2030,box143),(145,box144),(580,box14),(1392,box17),(290,box145),(261,box146),(290,box147),(203,box148),(203,box149),(203,box150),(435,box151),(348,box152),(87,box153),(145,box154),(29,box155),(609,box156),(58,box157),(783,box158),(29,box159)] [] 2030
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box160 : List (Fin 29) := [0,1,7,12,19,26,28]
private noncomputable def pos33 := box160 :: pos31
private noncomputable def neg33 := box160 :: neg8
private noncomputable def mask33 : Nat := unionDigits% 29 1 1 mask17 [1,3,6,10,19,24,27] [3,4,8,13,18,20,24] [1,7,10,14,18,20,23] [4,7,8,11,14,17,25] [4,5,7,11,16,19,25] [2,4,7,14,17,20,27] [2,4,7,12,17,23,26] [0,1,7,12,19,26,28]
private theorem cached33 : fullMask 1 box160 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box160 ||| a) eq31).trans cached33
private noncomputable def box161 : List (Fin 29) := [3,8,10,14,18,21,25]
private noncomputable def box162 : List (Fin 29) := [3,9,10,13,20,22,24]
private noncomputable def box163 : List (Fin 29) := [3,6,10,15,18,22,25]
private noncomputable def box164 : List (Fin 29) := [2,6,10,15,16,23,27]
private noncomputable def box165 : List (Fin 29) := [2,8,9,14,16,23,27]
private noncomputable def box166 : List (Fin 29) := [2,4,9,16,21,23,27]
private noncomputable def box167 : List (Fin 29) := [2,5,11,16,21,23,25]
private noncomputable def box168 : List (Fin 29) := [2,5,13,16,20,22,25]
private noncomputable def box169 : List (Fin 29) := [4,6,13,17,18,20,24]
private noncomputable def box170 : List (Fin 29) := [4,9,11,14,17,20,24]
private noncomputable def box171 : List (Fin 29) := [3,8,14,15,18,21,23]
private noncomputable def box172 : List (Fin 29) := [3,5,13,15,21,23,24]
private noncomputable def box173 : List (Fin 29) := [3,6,9,13,18,21,27]
private noncomputable def box174 : List (Fin 29) := [5,8,10,13,16,22,24]
private noncomputable def box175 : List (Fin 29) := [5,8,11,13,18,21,23]
private noncomputable def box176 : List (Fin 29) := [2,5,11,15,17,23,27]
private noncomputable def box177 : List (Fin 29) := [2,5,8,14,20,24,27]
private noncomputable def box178 : List (Fin 29) := [3,5,10,13,17,23,27]
private noncomputable def box179 : List (Fin 29) := [4,6,10,14,17,22,25]
private noncomputable def box180 : List (Fin 29) := [4,8,11,14,18,20,24]
private noncomputable def box181 : List (Fin 29) := [4,8,11,15,17,20,24]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(2639,box160),(145,box161),(87,box162),(812,box163),(290,box164),(319,box165),(377,box166),(493,box167),(609,box168),(29,box169),(812,box170),(435,box171),(58,box172),(928,box173),(551,box174),(203,box175),(290,box176),(261,box177),(174,box178),(580,box179),(87,box180),(754,box181)] [] 2639
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box182 : List (Fin 29) := [2,8,11,12,14,17,26]
private noncomputable def pos35 := box182 :: pos33
private noncomputable def neg35 := box182 :: neg8
private noncomputable def mask35 := fullMask 1 box182 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box182 ||| a) eq33
private noncomputable def box183 : List (Fin 29) := [1,5,7,16,18,25,28]
private noncomputable def box184 : List (Fin 29) := [1,5,7,14,21,24,28]
private noncomputable def box185 : List (Fin 29) := [1,5,6,16,20,25,28]
private noncomputable def box186 : List (Fin 29) := [3,6,10,13,20,22,25]
private noncomputable def box187 : List (Fin 29) := [3,6,10,14,18,22,25]
private noncomputable def box188 : List (Fin 29) := [2,4,13,16,18,22,27]
private noncomputable def box189 : List (Fin 29) := [1,4,10,18,20,24,27]
private noncomputable def box190 : List (Fin 29) := [1,7,10,13,19,24,27]
private noncomputable def box191 : List (Fin 29) := [1,7,10,15,19,22,27]
private noncomputable def box192 : List (Fin 29) := [3,5,13,16,18,21,25]
private noncomputable def box193 : List (Fin 29) := [3,6,13,15,19,21,24]
private noncomputable def box194 : List (Fin 29) := [4,5,13,16,19,21,24]
private noncomputable def box195 : List (Fin 29) := [4,7,9,13,17,22,25]
private noncomputable def box196 : List (Fin 29) := [1,4,13,18,19,23,27]
private noncomputable def box197 : List (Fin 29) := [2,5,7,15,20,24,27]
private noncomputable def box198 : List (Fin 29) := [4,6,12,14,18,21,24]
private noncomputable def box199 : List (Fin 29) := [4,6,11,13,18,21,25]
private noncomputable def box200 : List (Fin 29) := [1,6,10,16,18,23,27]
private noncomputable def box201 : List (Fin 29) := [4,6,10,12,19,22,25]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(203,box183),(1247,box184),(464,box185),(1305,box17),(5191,box182),(1914,box49),(319,box186),(348,box187),(3886,box25),(667,box188),(1189,box189),(232,box190),(2262,box191),(348,box192),(2291,box193),(377,box194),(1914,box195),(348,box196),(1247,box197),(319,box198),(609,box199),(1160,box200),(1595,box201)] [] 7105
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box202 : List (Fin 29) := [2,6,8,12,16,22,27]
private noncomputable def pos37 := box202 :: pos35
private noncomputable def neg37 := box202 :: neg8
private noncomputable def mask37 := fullMask 1 box202 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box202 ||| a) eq35
private noncomputable def box203 : List (Fin 29) := [1,4,8,15,19,24,28]
private noncomputable def box204 : List (Fin 29) := [3,7,10,15,19,20,25]
private noncomputable def box205 : List (Fin 29) := [3,7,10,14,18,21,25]
private noncomputable def box206 : List (Fin 29) := [1,5,10,17,21,23,26]
private noncomputable def box207 : List (Fin 29) := [1,7,11,14,17,23,27]
private noncomputable def box208 : List (Fin 29) := [4,7,10,13,17,22,24]
private noncomputable def box209 : List (Fin 29) := [4,9,11,14,17,19,24]
private noncomputable def box210 : List (Fin 29) := [4,7,13,14,19,20,23]
private noncomputable def box211 : List (Fin 29) := [4,7,11,14,18,20,24]
private noncomputable def box212 : List (Fin 29) := [4,7,9,14,19,21,24]
private noncomputable def box213 : List (Fin 29) := [2,5,10,13,19,24,26]
private noncomputable def box214 : List (Fin 29) := [1,5,14,18,19,22,26]
private noncomputable def box215 : List (Fin 29) := [2,7,13,16,19,20,25]
private noncomputable def box216 : List (Fin 29) := [2,4,13,18,19,23,25]
private noncomputable def box217 : List (Fin 29) := [3,6,13,14,19,21,24]
private noncomputable def box218 : List (Fin 29) := [1,4,9,17,19,25,27]
private noncomputable def box219 : List (Fin 29) := [1,4,7,15,19,25,28]
private noncomputable def box220 : List (Fin 29) := [3,7,11,15,17,19,26]
private noncomputable def box221 : List (Fin 29) := [1,5,11,15,20,24,26]
private noncomputable def box222 : List (Fin 29) := [4,6,13,15,17,20,24]
private noncomputable def box223 : List (Fin 29) := [3,5,10,14,19,21,26]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(6351,box17),(1798,box203),(14616,box202),(116,box204),(6003,box205),(5220,box14),(1653,box206),(2639,box207),(2755,box208),(2175,box209),(1421,box210),(1595,box211),(522,box212),(1189,box213),(1102,box214),(174,box215),(2494,box216),(1479,box217),(8207,box25),(1218,box218),(2117,box219),(1131,box220),(4582,box221),(2059,box49),(2378,box222),(1537,box223)] [] 18473
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box224 : List (Fin 29) := [1,8,9,11,20,25,26]
private noncomputable def box225 : List (Fin 29) := [1,7,14,17,20,21,24]
private noncomputable def box226 : List (Fin 29) := [1,7,13,16,18,20,26]
private noncomputable def box227 : List (Fin 29) := [1,7,13,15,17,24,25]
private noncomputable def box228 : List (Fin 29) := [2,3,7,11,19,25,28]
private noncomputable def box229 : List (Fin 29) := [5,6,11,14,16,20,23]
private noncomputable def box230 : List (Fin 29) := [4,6,10,14,16,21,24]
private noncomputable def box231 : List (Fin 29) := [4,6,11,15,16,21,23]
private noncomputable def box232 : List (Fin 29) := [0,6,10,12,19,25,28]
private noncomputable def box233 : List (Fin 29) := [4,7,9,15,19,21,22]
private noncomputable def box234 : List (Fin 29) := [6,8,9,14,17,19,22]
private noncomputable def box235 : List (Fin 29) := [5,8,9,12,17,19,24]
private noncomputable def box236 : List (Fin 29) := [1,5,13,14,18,22,27]
private noncomputable def box237 : List (Fin 29) := [2,4,12,14,15,25,27]
private noncomputable def box238 : List (Fin 29) := [2,4,9,13,17,22,28]
private noncomputable def box239 : List (Fin 29) := [2,4,10,15,17,23,27]
private noncomputable def box240 : List (Fin 29) := [3,6,7,15,17,22,27]
private noncomputable def box241 : List (Fin 29) := [2,5,7,15,17,25,27]
private noncomputable def box242 : List (Fin 29) := [2,6,10,12,16,24,27]
private noncomputable def box243 : List (Fin 29) := [2,3,6,17,22,24,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(12847,box224),(5075,box225),(3335,box226),(9251,box227),(25143,box228),(8410,box229),(17255,box230),(8323,box231),(2494,box232),(9280,box233),(2784,box234),(15515,box235),(11281,box49),(24708,box236),(3886,box237),(2030,box238),(12789,box15),(15892,box14),(12760,box25),(14442,box239),(1537,box240),(1595,box241),(5133,box242),(2987,box243)] [] 55216
private theorem checked39 : leaf39.checkCount tally 6 376740 mask37 pos37 neg8 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq37 checked39
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg8 := SignCertificate.splitExcludes box202 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg8 := SignCertificate.splitExcludes box182 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg8 := SignCertificate.splitExcludes box160 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg8 := SignCertificate.splitExcludes box143 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg8 := SignCertificate.splitExcludes box135 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg8 := SignCertificate.splitExcludes box125 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg8 := SignCertificate.splitExcludes box117 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg8 := SignCertificate.splitExcludes box108 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg8 := SignCertificate.splitExcludes box99 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg8 := SignCertificate.splitExcludes box89 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg8 := SignCertificate.splitExcludes box82 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg8 := SignCertificate.splitExcludes box71 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg8 := SignCertificate.splitExcludes box66 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg8 := SignCertificate.splitExcludes box57 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.splitExcludes box50 (by decide) ok11 ok10
private noncomputable def box244 : List (Fin 29) := [1,2,8,14,19,23,26]
private noncomputable def pos40 := box244 :: pos8
private noncomputable def neg40 := box244 :: neg3
private noncomputable def mask40 := fullMask 1 box244 ||| mask8
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box244 ||| a) eq8
private noncomputable def box245 : List (Fin 29) := [3,7,10,13,17,22,27]
private noncomputable def box246 : List (Fin 29) := [4,8,13,16,17,22,24]
private noncomputable def box247 : List (Fin 29) := [3,6,11,15,17,21,27]
private noncomputable def box248 : List (Fin 29) := [3,6,11,13,17,21,28]
private noncomputable def box249 : List (Fin 29) := [4,6,10,13,18,21,27]
private noncomputable def box250 : List (Fin 29) := [4,6,12,18,20,22,24]
private noncomputable def box251 : List (Fin 29) := [4,7,12,16,18,22,24]
private noncomputable def box252 : List (Fin 29) := [5,9,11,13,18,20,25]
private noncomputable def box253 : List (Fin 29) := [5,6,12,17,19,22,24]
private noncomputable def box254 : List (Fin 29) := [5,8,11,17,19,20,24]
private noncomputable def box255 : List (Fin 29) := [5,8,10,16,18,20,25]
private noncomputable def box256 : List (Fin 29) := [5,6,10,15,17,20,27]
private noncomputable def box257 : List (Fin 29) := [3,7,12,16,19,21,25]
private noncomputable def box258 : List (Fin 29) := [3,7,11,17,20,21,25]
private noncomputable def box259 : List (Fin 29) := [5,7,13,16,17,22,24]
private noncomputable def box260 : List (Fin 29) := [5,8,13,15,17,21,24]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(638,box245),(1798,box17),(116,box246),(2639,box244),(406,box247),(29,box248),(1276,box249),(29,box250),(1218,box251),(812,box25),(377,box14),(29,box252),(609,box253),(29,box254),(58,box255),(290,box256),(406,box257),(348,box258),(29,box259),(145,box260)] [(348,box49)] 2639
private theorem checked41 : leaf41.checkCount tally 6 376740 mask8 pos8 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos8 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq8 checked41
private noncomputable def box261 : List (Fin 29) := [2,4,7,14,17,20,25]
private noncomputable def pos42 := box261 :: pos40
private noncomputable def neg42 := box261 :: neg3
private noncomputable def mask42 := fullMask 1 box261 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box261 ||| a) eq40
private noncomputable def box262 : List (Fin 29) := [1,6,13,18,19,24,27]
private noncomputable def box263 : List (Fin 29) := [1,8,12,15,19,24,27]
private noncomputable def box264 : List (Fin 29) := [6,8,10,18,19,22,23]
private noncomputable def box265 : List (Fin 29) := [5,9,10,13,19,23,24]
private noncomputable def box266 : List (Fin 29) := [6,8,10,14,18,22,24]
private noncomputable def box267 : List (Fin 29) := [5,6,12,15,19,23,24]
private noncomputable def box268 : List (Fin 29) := [3,6,8,12,18,23,28]
private noncomputable def box269 : List (Fin 29) := [6,8,11,13,19,21,24]
private noncomputable def box270 : List (Fin 29) := [3,6,10,15,16,23,27]
private noncomputable def box271 : List (Fin 29) := [3,6,10,12,18,23,27]
private noncomputable def box272 : List (Fin 29) := [1,6,11,16,22,24,27]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(87,box262),(3016,box261),(348,box263),(1073,box17),(1363,box14),(116,box264),(145,box265),(261,box266),(1073,box25),(232,box267),(87,box268),(638,box269),(87,box270),(203,box271),(522,box272)] [] 2233
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box273 : List (Fin 29) := [0,3,4,14,20,24,28]
private noncomputable def pos44 := box273 :: pos42
private noncomputable def neg44 := box273 :: neg3
private noncomputable def mask44 := fullMask 1 box273 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box273 ||| a) eq42
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(29,box273),(29,box14)] [(29,box6),(29,box8)] 0
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box274 : List (Fin 29) := [2,6,7,11,14,17,27]
private noncomputable def pos46 := box274 :: pos44
private noncomputable def neg46 := box274 :: neg3
private noncomputable def mask46 : Nat := unionDigits% 29 1 1 seedMask [3,4,7,11,15,20,24] [1,4,10,15,17,21,24] [1,3,5,8,15,23,28] [0,5,8,18,21,23,26] [1,2,8,14,19,23,26] [2,4,7,14,17,20,25] [0,3,4,14,20,24,28] [2,6,7,11,14,17,27]
private theorem cached46 : fullMask 1 box274 ||| mask44 = mask46 := by decide +kernel
private theorem eq46 : fullUnion 1 pos46 = mask46 := (congrArg (fun a => fullMask 1 box274 ||| a) eq44).trans cached46
private noncomputable def box275 : List (Fin 29) := [4,7,8,15,22,24,25]
private noncomputable def box276 : List (Fin 29) := [4,5,12,16,20,22,25]
private noncomputable def box277 : List (Fin 29) := [3,8,12,15,17,22,25]
private noncomputable def box278 : List (Fin 29) := [4,8,10,15,19,22,24]
private noncomputable def box279 : List (Fin 29) := [3,5,12,18,19,24,25]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(203,box274),(29,box17),(174,box25),(87,box14),(29,box275),(29,box276),(116,box16),(29,box277),(116,box278),(29,box279)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box280 : List (Fin 29) := [0,2,8,14,18,25,28]
private noncomputable def pos48 := box280 :: pos46
private noncomputable def neg48 := box280 :: neg3
private noncomputable def mask48 := fullMask 1 box280 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box280 ||| a) eq46
private noncomputable def box281 : List (Fin 29) := [1,5,9,12,15,22,27]
private noncomputable def pos49 := box281 :: pos46
private noncomputable def neg49 := box281 :: neg48
private noncomputable def mask49 := fullMask 1 box281 ||| mask46
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box281 ||| a) eq46
private noncomputable def box282 : List (Fin 29) := [5,9,10,15,19,20,24]
private noncomputable def box283 : List (Fin 29) := [3,8,10,16,20,23,24]
private noncomputable def box284 : List (Fin 29) := [4,7,10,13,16,22,26]
private noncomputable def box285 : List (Fin 29) := [4,7,11,17,18,21,24]
private noncomputable def box286 : List (Fin 29) := [4,7,13,17,19,21,23]
private noncomputable def box287 : List (Fin 29) := [4,6,13,16,20,21,24]
private noncomputable def box288 : List (Fin 29) := [3,6,12,18,19,20,26]
private noncomputable def box289 : List (Fin 29) := [3,8,11,17,19,20,25]
private noncomputable def box290 : List (Fin 29) := [3,6,10,16,17,23,26]
private noncomputable def box291 : List (Fin 29) := [3,6,11,14,20,21,26]
private noncomputable def box292 : List (Fin 29) := [6,7,13,14,18,20,24]
private noncomputable def box293 : List (Fin 29) := [3,7,10,12,19,23,26]
private noncomputable def box294 : List (Fin 29) := [3,7,11,16,20,22,24]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(1131,box280),(58,box282),(116,box283),(145,box284),(1305,box281),(87,box14),(667,box285),(87,box286),(319,box287),(87,box288),(87,box15),(87,box289),(377,box290),(145,box291),(116,box114),(29,box292),(174,box293),(116,box294)] [(87,box8)] 1218
private theorem checked50 : leaf50.checkCount tally 6 376740 mask46 pos46 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos46 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq46 checked50
private noncomputable def box295 : List (Fin 29) := [4,6,9,13,17,19,22]
private noncomputable def pos51 := box295 :: pos49
private noncomputable def neg51 := box295 :: neg48
private noncomputable def mask51 := fullMask 1 box295 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box295 ||| a) eq49
private noncomputable def box296 : List (Fin 29) := [3,5,11,15,16,24,27]
private noncomputable def box297 : List (Fin 29) := [1,5,12,16,23,24,27]
private noncomputable def box298 : List (Fin 29) := [1,7,11,15,20,24,27]
private noncomputable def box299 : List (Fin 29) := [2,7,12,15,20,21,26]
private noncomputable def box300 : List (Fin 29) := [3,5,7,16,21,24,27]
private noncomputable def box301 : List (Fin 29) := [2,4,12,15,20,24,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(145,box280),(116,box14),(290,box295),(29,box296),(58,box25),(58,box17),(58,box15),(58,box297),(29,box298),(29,box299),(58,box300),(29,box301)] [(116,box6)] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box302 : List (Fin 29) := [1,7,12,15,17,20,24]
private noncomputable def pos53 := box302 :: pos51
private noncomputable def neg53 := box302 :: neg48
private noncomputable def mask53 := fullMask 1 box302 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box302 ||| a) eq51
private noncomputable def box303 : List (Fin 29) := [2,5,10,13,22,23,27]
private noncomputable def box304 : List (Fin 29) := [2,5,11,13,20,23,27]
private noncomputable def box305 : List (Fin 29) := [4,6,9,13,16,23,27]
private noncomputable def box306 : List (Fin 29) := [3,9,10,11,21,22,26]
private noncomputable def box307 : List (Fin 29) := [4,5,10,16,19,21,26]
private noncomputable def box308 : List (Fin 29) := [4,5,10,13,20,21,27]
private noncomputable def box309 : List (Fin 29) := [3,6,11,13,17,23,26]
private noncomputable def box310 : List (Fin 29) := [3,6,10,16,19,22,25]
private noncomputable def box311 : List (Fin 29) := [4,6,9,12,19,23,26]
private noncomputable def box312 : List (Fin 29) := [6,8,10,14,19,21,23]
private noncomputable def box313 : List (Fin 29) := [3,8,9,11,19,22,27]
private noncomputable def box314 : List (Fin 29) := [4,6,10,11,19,22,27]
private noncomputable def box315 : List (Fin 29) := [4,9,11,14,18,22,23]
private noncomputable def box316 : List (Fin 29) := [4,8,11,13,19,21,24]
private noncomputable def box317 : List (Fin 29) := [3,5,11,14,19,22,26]
private noncomputable def box318 : List (Fin 29) := [3,6,9,13,18,22,27]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(1102,box303),(899,box304),(5510,box280),(7511,box302),(2523,box305),(609,box25),(1334,box15),(638,box306),(2494,box307),(783,box308),(696,box17),(580,box309),(1305,box310),(812,box311),(116,box14),(377,box312),(290,box313),(696,box314),(725,box315),(116,box316),(1537,box317),(1218,box318)] [(116,box0),(638,box6)] 7511
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box319 : List (Fin 29) := [3,5,6,9,17,23,27]
private noncomputable def pos55 := box319 :: pos53
private noncomputable def neg55 := box319 :: neg48
private noncomputable def mask55 := fullMask 1 box319 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box319 ||| a) eq53
private noncomputable def box320 : List (Fin 29) := [1,5,12,16,21,23,27]
private noncomputable def box321 : List (Fin 29) := [4,7,11,12,16,21,26]
private noncomputable def box322 : List (Fin 29) := [4,7,10,13,20,22,24]
private noncomputable def box323 : List (Fin 29) := [1,7,11,14,19,24,27]
private noncomputable def box324 : List (Fin 29) := [1,4,14,16,20,22,28]
private noncomputable def box325 : List (Fin 29) := [4,7,11,13,16,20,26]
private noncomputable def box326 : List (Fin 29) := [2,9,11,16,20,22,24]
private noncomputable def box327 : List (Fin 29) := [5,7,12,15,16,21,24]
private noncomputable def box328 : List (Fin 29) := [1,9,14,16,21,22,25]
private noncomputable def box329 : List (Fin 29) := [4,7,13,15,18,20,24]
private noncomputable def box330 : List (Fin 29) := [3,8,11,16,17,22,24]
private noncomputable def box331 : List (Fin 29) := [4,6,11,14,20,22,24]
private noncomputable def box332 : List (Fin 29) := [4,7,11,15,19,22,23]
private noncomputable def box333 : List (Fin 29) := [1,10,11,16,20,22,26]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(29,box320),(377,box280),(348,box319),(58,box321),(58,box322),(261,box14),(29,box323),(29,box324),(29,box325),(29,box326),(58,box327),(29,box328),(116,box329),(58,box330),(58,box331),(58,box332),(87,box333)] [(29,box49)] 406
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box334 : List (Fin 29) := [5,7,9,10,17,22,24]
private noncomputable def pos57 := box334 :: pos55
private noncomputable def neg57 := box334 :: neg48
private noncomputable def mask57 := fullMask 1 box334 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box334 ||| a) eq55
private noncomputable def box335 : List (Fin 29) := [4,6,12,15,16,21,25]
private noncomputable def box336 : List (Fin 29) := [3,5,12,16,17,21,26]
private noncomputable def box337 : List (Fin 29) := [3,6,11,12,19,21,26]
private noncomputable def box338 : List (Fin 29) := [1,6,11,15,19,23,27]
private noncomputable def box339 : List (Fin 29) := [4,8,13,15,16,21,23]
private noncomputable def box340 : List (Fin 29) := [1,4,13,16,20,23,27]
private noncomputable def box341 : List (Fin 29) := [2,4,10,15,21,22,27]
private noncomputable def box342 : List (Fin 29) := [2,6,10,13,20,21,27]
private noncomputable def box343 : List (Fin 29) := [3,6,12,13,16,22,26]
private noncomputable def box344 : List (Fin 29) := [4,7,11,13,15,20,26]
private noncomputable def box345 : List (Fin 29) := [3,5,12,15,17,20,27]
private noncomputable def box346 : List (Fin 29) := [3,5,11,15,18,22,25]
private noncomputable def box347 : List (Fin 29) := [2,4,11,15,20,23,26]
private noncomputable def box348 : List (Fin 29) := [3,7,11,15,18,21,24]
private noncomputable def box349 : List (Fin 29) := [3,7,13,15,19,21,23]
private noncomputable def box350 : List (Fin 29) := [1,5,12,15,20,23,27]
private noncomputable def box351 : List (Fin 29) := [4,5,12,15,19,22,24]
private noncomputable def box352 : List (Fin 29) := [3,9,12,14,16,21,24]
private noncomputable def box353 : List (Fin 29) := [3,5,10,15,17,21,27]
private noncomputable def box354 : List (Fin 29) := [3,6,9,15,17,22,26]
private noncomputable def box355 : List (Fin 29) := [4,6,11,14,16,20,26]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(18647,box280),(783,box335),(145,box336),(841,box25),(9541,box337),(4234,box338),(15399,box334),(841,box339),(3016,box14),(11861,box340),(522,box341),(87,box342),(870,box343),(1711,box344),(1943,box345),(58,box346),(232,box347),(1276,box348),(1102,box349),(377,box350),(1102,box351),(1711,box352),(464,box353),(1537,box354),(2436,box355)] [] 19488
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box356 : List (Fin 29) := [1,8,14,17,21,22,23]
private noncomputable def box357 : List (Fin 29) := [1,8,13,15,19,20,26]
private noncomputable def box358 : List (Fin 29) := [1,8,13,14,19,22,25]
private noncomputable def box359 : List (Fin 29) := [2,8,9,17,18,23,24]
private noncomputable def box360 : List (Fin 29) := [4,5,7,14,18,23,26]
private noncomputable def box361 : List (Fin 29) := [4,5,7,12,17,24,27]
private noncomputable def box362 : List (Fin 29) := [1,5,7,15,18,23,28]
private noncomputable def box363 : List (Fin 29) := [3,8,10,12,19,21,24]
private noncomputable def box364 : List (Fin 29) := [6,10,12,14,16,18,21]
private noncomputable def box365 : List (Fin 29) := [3,9,10,12,16,21,25]
private noncomputable def box366 : List (Fin 29) := [2,4,13,15,16,24,26]
private noncomputable def box367 : List (Fin 29) := [3,4,11,15,17,22,26]
private noncomputable def box368 : List (Fin 29) := [2,4,6,17,20,25,26]
private noncomputable def box369 : List (Fin 29) := [2,4,11,16,19,22,25]
private noncomputable def box370 : List (Fin 29) := [2,4,10,17,19,21,26]
private noncomputable def box371 : List (Fin 29) := [2,3,7,16,20,24,27]
private noncomputable def box372 : List (Fin 29) := [2,6,7,13,20,22,27]
private noncomputable def box373 : List (Fin 29) := [2,7,10,13,16,20,27]
private noncomputable def box374 : List (Fin 29) := [1,6,11,14,17,23,27]
private noncomputable def box375 : List (Fin 29) := [1,5,9,17,19,24,26]
private noncomputable def box376 : List (Fin 29) := [1,6,9,16,21,22,26]
private noncomputable def box377 : List (Fin 29) := [1,6,8,13,19,24,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(87,box356),(406,box357),(1682,box358),(928,box359),(812,box360),(1160,box361),(1508,box362),(1595,box363),(1827,box25),(1508,box14),(1334,box364),(493,box365),(2755,box17),(348,box366),(1566,box367),(319,box368),(841,box369),(1044,box370),(609,box371),(1885,box372),(116,box373),(928,box374),(58,box375),(29,box376),(1392,box377)] [] 6090
private theorem checked59 : leaf59.checkCount tally 6 376740 mask57 pos57 neg48 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq57 checked59
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg48 := SignCertificate.splitExcludes box334 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg48 := SignCertificate.splitExcludes box319 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg48 := SignCertificate.splitExcludes box302 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg48 := SignCertificate.splitExcludes box295 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.splitExcludes box281 (by decide) ok51 ok50
private noncomputable def box378 : List (Fin 29) := [1,5,11,14,18,21,24]
private noncomputable def pos60 := box378 :: pos48
private noncomputable def neg60 := box378 :: neg3
private noncomputable def mask60 := fullMask 1 box378 ||| mask48
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box378 ||| a) eq48
private noncomputable def box379 : List (Fin 29) := [4,7,10,13,16,20,27]
private noncomputable def box380 : List (Fin 29) := [4,6,8,13,17,23,27]
private noncomputable def box381 : List (Fin 29) := [4,7,8,13,19,23,26]
private noncomputable def box382 : List (Fin 29) := [2,8,10,15,19,22,26]
private noncomputable def box383 : List (Fin 29) := [2,4,10,17,19,26,27]
private noncomputable def box384 : List (Fin 29) := [3,7,9,13,17,22,27]
private noncomputable def box385 : List (Fin 29) := [4,7,10,14,17,22,25]
private noncomputable def box386 : List (Fin 29) := [4,7,11,15,17,19,26]
private noncomputable def box387 : List (Fin 29) := [2,7,10,13,17,24,27]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(58,box15),(290,box378),(116,box25),(58,box379),(58,box380),(58,box17),(29,box381),(58,box382),(29,box383),(29,box384),(29,box385),(29,box386),(29,box387)] [(29,box6)] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask48 pos48 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos48 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq48 checked61
private noncomputable def box388 : List (Fin 29) := [2,7,10,13,15,18,24]
private noncomputable def pos62 := box388 :: pos60
private noncomputable def neg62 := box388 :: neg3
private noncomputable def mask62 := fullMask 1 box388 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box388 ||| a) eq60
private noncomputable def box389 : List (Fin 29) := [4,6,9,12,19,21,27]
private noncomputable def box390 : List (Fin 29) := [4,6,9,12,17,22,27]
private noncomputable def box391 : List (Fin 29) := [1,6,8,20,22,25,27]
private noncomputable def box392 : List (Fin 29) := [4,6,8,12,19,22,27]
private noncomputable def box393 : List (Fin 29) := [3,6,12,16,19,21,25]
private noncomputable def box394 : List (Fin 29) := [1,4,13,16,22,25,27]
private noncomputable def box395 : List (Fin 29) := [4,5,11,16,20,22,25]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(58,box15),(232,box388),(116,box16),(58,box17),(87,box25),(29,box389),(29,box390),(29,box391),(87,box392),(29,box393),(29,box14),(29,box394),(29,box395)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box396 : List (Fin 29) := [1,7,10,12,16,20,25]
private noncomputable def pos64 := box396 :: pos62
private noncomputable def neg64 := box396 :: neg3
private noncomputable def mask64 := fullMask 1 box396 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box396 ||| a) eq62
private noncomputable def box397 : List (Fin 29) := [4,6,12,14,19,23,24]
private noncomputable def box398 : List (Fin 29) := [4,6,11,15,19,22,24]
private noncomputable def box399 : List (Fin 29) := [2,5,14,15,18,22,27]
private noncomputable def box400 : List (Fin 29) := [4,6,8,14,19,22,26]
private noncomputable def box401 : List (Fin 29) := [4,6,8,12,18,22,27]
private noncomputable def box402 : List (Fin 29) := [2,6,9,14,19,23,27]
private noncomputable def box403 : List (Fin 29) := [2,5,8,18,19,24,27]
private noncomputable def box404 : List (Fin 29) := [2,4,12,17,18,24,27]
private noncomputable def box405 : List (Fin 29) := [3,5,12,15,18,22,26]
private noncomputable def box406 : List (Fin 29) := [3,5,8,14,18,24,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(29,box15),(261,box396),(58,box397),(116,box25),(58,box398),(58,box399),(58,box17),(29,box400),(29,box401),(29,box402),(29,box403),(29,box404),(29,box405),(29,box406)] [] 203
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box407 : List (Fin 29) := [1,3,8,16,18,21,27]
private noncomputable def pos66 := box407 :: pos64
private noncomputable def neg66 := box407 :: neg3
private noncomputable def mask66 := fullMask 1 box407 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box407 ||| a) eq64
private noncomputable def box408 : List (Fin 29) := [2,5,12,16,19,23,26]
private noncomputable def box409 : List (Fin 29) := [2,5,12,15,19,24,26]
private noncomputable def box410 : List (Fin 29) := [2,5,12,14,20,22,27]
private noncomputable def box411 : List (Fin 29) := [4,9,13,15,17,19,24]
private noncomputable def box412 : List (Fin 29) := [2,10,13,14,19,22,25]
private noncomputable def box413 : List (Fin 29) := [2,6,9,13,17,23,28]
private noncomputable def box414 : List (Fin 29) := [5,7,12,15,17,20,24]
private noncomputable def box415 : List (Fin 29) := [6,7,12,14,17,20,24]
private noncomputable def box416 : List (Fin 29) := [4,7,10,14,19,22,24]
private noncomputable def box417 : List (Fin 29) := [2,6,11,13,20,24,26]
private noncomputable def box418 : List (Fin 29) := [2,7,10,14,20,23,26]
private noncomputable def box419 : List (Fin 29) := [4,6,13,17,19,22,23]
private noncomputable def box420 : List (Fin 29) := [4,6,11,13,17,23,25]
private noncomputable def box421 : List (Fin 29) := [4,6,9,14,20,22,25]
private noncomputable def box422 : List (Fin 29) := [2,6,13,14,21,22,26]
private noncomputable def box423 : List (Fin 29) := [4,9,14,15,17,20,23]
private noncomputable def box424 : List (Fin 29) := [4,6,10,14,16,22,26]
private noncomputable def box425 : List (Fin 29) := [2,6,12,15,19,22,26]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(696,box408),(58,box409),(493,box410),(87,box411),(6902,box407),(58,box412),(1102,box413),(1595,box14),(4582,box17),(1073,box414),(638,box415),(3335,box416),(1711,box417),(1856,box418),(725,box25),(203,box419),(2088,box420),(174,box421),(58,box422),(232,box423),(58,box424),(870,box425)] [] 6902
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box426 : List (Fin 29) := [2,4,7,14,20,23,24]
private noncomputable def pos68 := box426 :: pos66
private noncomputable def neg68 := box426 :: neg3
private noncomputable def mask68 := fullMask 1 box426 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box426 ||| a) eq66
private noncomputable def box427 : List (Fin 29) := [3,8,10,14,17,19,27]
private noncomputable def box428 : List (Fin 29) := [1,9,13,15,18,22,27]
private noncomputable def box429 : List (Fin 29) := [1,6,12,17,18,22,28]
private noncomputable def box430 : List (Fin 29) := [3,6,10,13,16,22,27]
private noncomputable def box431 : List (Fin 29) := [3,6,12,14,16,22,26]
private noncomputable def box432 : List (Fin 29) := [3,6,8,15,19,21,27]
private noncomputable def box433 : List (Fin 29) := [6,8,12,15,17,21,22]
private noncomputable def box434 : List (Fin 29) := [5,6,14,16,17,19,25]
private noncomputable def box435 : List (Fin 29) := [1,8,14,18,19,22,26]
private noncomputable def box436 : List (Fin 29) := [1,8,13,15,19,22,27]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(406,box426),(87,box427),(29,box428),(290,box14),(377,box17),(29,box429),(58,box430),(58,box431),(203,box432),(29,box433),(29,box434),(58,box435),(29,box436)] [] 406
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box437 : List (Fin 29) := [2,4,5,8,19,25,27]
private noncomputable def pos70 := box437 :: pos68
private noncomputable def neg70 := box437 :: neg3
private noncomputable def mask70 := fullMask 1 box437 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box437 ||| a) eq68
private noncomputable def box438 : List (Fin 29) := [3,10,13,15,17,21,23]
private noncomputable def box439 : List (Fin 29) := [3,7,14,16,17,21,24]
private noncomputable def box440 : List (Fin 29) := [3,7,12,15,17,23,24]
private noncomputable def box441 : List (Fin 29) := [3,7,13,15,18,21,24]
private noncomputable def box442 : List (Fin 29) := [1,7,13,15,17,24,27]
private noncomputable def box443 : List (Fin 29) := [5,7,9,14,17,22,24]
private noncomputable def box444 : List (Fin 29) := [5,6,11,15,17,21,24]
private noncomputable def box445 : List (Fin 29) := [6,7,11,15,17,20,23]
private noncomputable def box446 : List (Fin 29) := [6,7,11,14,16,20,24]
private noncomputable def box447 : List (Fin 29) := [3,8,12,14,17,22,24]
private noncomputable def box448 : List (Fin 29) := [4,8,10,14,16,22,24]
private noncomputable def box449 : List (Fin 29) := [4,7,11,13,17,22,24]
private noncomputable def box450 : List (Fin 29) := [6,8,13,15,16,21,22]
private noncomputable def box451 : List (Fin 29) := [2,7,11,14,15,22,28]
private noncomputable def box452 : List (Fin 29) := [1,7,11,15,18,22,28]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(87,box17),(725,box437),(58,box438),(58,box439),(58,box440),(29,box441),(812,box14),(580,box25),(87,box442),(145,box443),(203,box444),(116,box445),(116,box446),(29,box447),(29,box448),(58,box449),(29,box450),(87,box451),(58,box452)] [] 812
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box453 : List (Fin 29) := [4,7,10,13,15,18,21]
private noncomputable def pos72 := box453 :: pos70
private noncomputable def neg72 := box453 :: neg3
private noncomputable def mask72 : Nat := unionDigits% 29 1 1 mask46 [0,2,8,14,18,25,28] [1,5,11,14,18,21,24] [2,7,10,13,15,18,24] [1,7,10,12,16,20,25] [1,3,8,16,18,21,27] [2,4,7,14,20,23,24] [2,4,5,8,19,25,27] [4,7,10,13,15,18,21]
private theorem cached72 : fullMask 1 box453 ||| mask70 = mask72 := by decide +kernel
private theorem eq72 : fullUnion 1 pos72 = mask72 := (congrArg (fun a => fullMask 1 box453 ||| a) eq70).trans cached72
private noncomputable def box454 : List (Fin 29) := [1,5,12,14,22,24,27]
private noncomputable def box455 : List (Fin 29) := [2,8,12,15,17,23,25]
private noncomputable def box456 : List (Fin 29) := [2,6,9,14,18,23,27]
private noncomputable def box457 : List (Fin 29) := [2,6,8,15,19,23,27]
private noncomputable def box458 : List (Fin 29) := [1,6,13,16,19,24,26]
private noncomputable def box459 : List (Fin 29) := [3,6,10,14,17,23,25]
private noncomputable def box460 : List (Fin 29) := [1,9,12,17,19,24,25]
private noncomputable def box461 : List (Fin 29) := [2,5,12,16,20,24,25]
private noncomputable def box462 : List (Fin 29) := [2,6,12,17,19,22,25]
private noncomputable def box463 : List (Fin 29) := [1,5,9,17,22,24,27]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(145,box454),(290,box15),(435,box453),(58,box455),(116,box456),(29,box457),(29,box16),(87,box458),(29,box459),(29,box460),(58,box461),(87,box25),(145,box462),(58,box17),(116,box463)] [(29,box6)] 406
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box464 : List (Fin 29) := [2,7,11,14,17,21,24]
private noncomputable def pos74 := box464 :: pos72
private noncomputable def neg74 := box464 :: neg3
private noncomputable def mask74 := fullMask 1 box464 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box464 ||| a) eq72
private noncomputable def box465 : List (Fin 29) := [1,5,9,16,19,25,27]
private noncomputable def box466 : List (Fin 29) := [4,7,10,15,17,19,25]
private noncomputable def box467 : List (Fin 29) := [4,8,9,14,15,20,26]
private noncomputable def box468 : List (Fin 29) := [2,6,8,15,19,22,27]
private noncomputable def box469 : List (Fin 29) := [2,6,10,13,18,23,26]
private noncomputable def box470 : List (Fin 29) := [4,5,8,13,16,22,27]
private noncomputable def box471 : List (Fin 29) := [3,6,10,13,18,22,25]
private noncomputable def box472 : List (Fin 29) := [1,8,12,16,18,22,26]
private noncomputable def box473 : List (Fin 29) := [4,6,8,12,18,21,26]
private noncomputable def box474 : List (Fin 29) := [1,4,13,16,19,24,27]
private noncomputable def box475 : List (Fin 29) := [1,8,10,14,18,23,27]
private noncomputable def box476 : List (Fin 29) := [3,5,8,12,19,22,27]
private noncomputable def box477 : List (Fin 29) := [1,7,10,13,20,23,27]
private noncomputable def box478 : List (Fin 29) := [4,8,10,15,18,20,23]
private noncomputable def box479 : List (Fin 29) := [1,6,12,16,19,23,26]
private noncomputable def box480 : List (Fin 29) := [1,5,14,17,19,23,26]
private noncomputable def box481 : List (Fin 29) := [3,5,10,13,17,22,26]
private noncomputable def box482 : List (Fin 29) := [1,8,10,16,18,22,27]
private noncomputable def box483 : List (Fin 29) := [1,6,14,16,19,22,26]
private noncomputable def box484 : List (Fin 29) := [4,6,8,13,17,20,27]
private noncomputable def box485 : List (Fin 29) := [2,4,9,15,18,25,27]
private noncomputable def box486 : List (Fin 29) := [1,4,12,18,20,25,26]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(145,box465),(435,box15),(4408,box25),(87,box14),(8091,box464),(725,box466),(145,box467),(1769,box468),(1160,box469),(261,box470),(2320,box471),(6322,box17),(87,box472),(2987,box473),(3074,box474),(290,box475),(2349,box476),(2349,box477),(2059,box478),(464,box479),(435,box480),(1653,box481),(522,box482),(2204,box483),(261,box484),(145,box485),(1508,box486)] [] 11165
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box487 : List (Fin 29) := [1,8,9,11,15,23,28]
private noncomputable def box488 : List (Fin 29) := [1,7,14,17,19,21,25]
private noncomputable def box489 : List (Fin 29) := [1,7,13,17,20,22,24]
private noncomputable def box490 : List (Fin 29) := [1,8,9,17,21,23,25]
private noncomputable def box491 : List (Fin 29) := [2,7,9,16,18,23,25]
private noncomputable def box492 : List (Fin 29) := [3,4,6,12,16,24,28]
private noncomputable def box493 : List (Fin 29) := [4,8,10,12,13,23,25]
private noncomputable def box494 : List (Fin 29) := [3,6,10,12,13,22,27]
private noncomputable def box495 : List (Fin 29) := [2,5,12,14,19,21,26]
private noncomputable def box496 : List (Fin 29) := [2,5,9,12,19,24,26]
private noncomputable def box497 : List (Fin 29) := [2,5,10,12,20,23,26]
private noncomputable def box498 : List (Fin 29) := [2,5,11,15,18,20,27]
private noncomputable def box499 : List (Fin 29) := [4,6,8,13,15,19,27]
private noncomputable def box500 : List (Fin 29) := [4,6,8,14,18,22,24]
private noncomputable def box501 : List (Fin 29) := [4,6,8,10,18,21,26]
private noncomputable def box502 : List (Fin 29) := [2,4,8,13,17,22,28]
private noncomputable def box503 : List (Fin 29) := [1,7,10,15,17,24,26]
private noncomputable def box504 : List (Fin 29) := [2,4,11,15,17,22,27]
private noncomputable def box505 : List (Fin 29) := [1,4,13,15,21,23,26]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(261,box487),(1914,box488),(609,box489),(203,box490),(638,box491),(145,box492),(493,box493),(1537,box494),(783,box495),(783,box496),(2262,box25),(261,box497),(1421,box498),(1218,box17),(522,box15),(986,box499),(1769,box500),(174,box501),(58,box502),(1160,box503),(522,box504),(319,box505),(464,box14)] [] 4466
private theorem checked76 : leaf76.checkCount tally 6 376740 mask74 pos74 neg3 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq74 checked76
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg3 := SignCertificate.splitExcludes box464 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg3 := SignCertificate.splitExcludes box453 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg3 := SignCertificate.splitExcludes box437 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg3 := SignCertificate.splitExcludes box426 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg3 := SignCertificate.splitExcludes box407 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg3 := SignCertificate.splitExcludes box396 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg3 := SignCertificate.splitExcludes box388 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos48 neg3 := SignCertificate.splitExcludes box378 (by decide) ok62 ok61
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg3 := SignCertificate.splitExcludes box280 (by decide) ok60 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg3 := SignCertificate.splitExcludes box274 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg3 := SignCertificate.splitExcludes box273 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg3 := SignCertificate.splitExcludes box261 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos8 neg3 := SignCertificate.splitExcludes box244 (by decide) ok42 ok41
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg3 := SignCertificate.splitExcludes box49 (by decide) ok40 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg3 := SignCertificate.splitExcludes box39 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.splitExcludes box26 (by decide) ok6 ok5
private noncomputable def box506 : List (Fin 29) := [2,4,8,14,19,21,23]
private noncomputable def pos77 := box506 :: pos3
private noncomputable def neg77 := box506 :: neg0
private noncomputable def mask77 := fullMask 1 box506 ||| mask3
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box506 ||| a) eq3
private noncomputable def box507 : List (Fin 29) := [6,7,11,13,18,20,26]
private noncomputable def box508 : List (Fin 29) := [3,7,12,13,17,23,26]
private noncomputable def box509 : List (Fin 29) := [3,7,12,16,17,21,26]
private noncomputable def box510 : List (Fin 29) := [3,6,7,17,20,24,27]
private noncomputable def box511 : List (Fin 29) := [1,7,14,17,18,24,27]
private noncomputable def box512 : List (Fin 29) := [3,6,13,15,18,20,27]
private noncomputable def box513 : List (Fin 29) := [3,6,11,15,17,20,28]
private noncomputable def box514 : List (Fin 29) := [6,7,10,15,17,20,26]
private noncomputable def box515 : List (Fin 29) := [3,6,10,15,17,22,27]
private noncomputable def box516 : List (Fin 29) := [3,7,10,12,17,24,27]
private noncomputable def box517 : List (Fin 29) := [1,6,11,16,20,25,27]
private noncomputable def box518 : List (Fin 29) := [1,7,13,16,20,23,27]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(2436,box506),(2001,box17),(1276,box14),(58,box507),(232,box508),(116,box509),(696,box510),(435,box511),(261,box512),(29,box513),(232,box514),(232,box515),(58,box516),(145,box517),(203,box518)] [] 2030
private theorem checked78 : leaf78.checkCount tally 6 376740 mask3 pos3 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos3 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq3 checked78
private noncomputable def box519 : List (Fin 29) := [1,3,5,8,15,24,28]
private noncomputable def pos79 := box519 :: pos77
private noncomputable def neg79 := box519 :: neg0
private noncomputable def mask79 := fullMask 1 box519 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box519 ||| a) eq77
private noncomputable def box520 : List (Fin 29) := [2,9,11,16,20,23,25]
private noncomputable def box521 : List (Fin 29) := [2,6,9,17,19,23,27]
private noncomputable def box522 : List (Fin 29) := [5,7,13,17,20,22,23]
private noncomputable def box523 : List (Fin 29) := [4,7,11,14,16,20,27]
private noncomputable def box524 : List (Fin 29) := [4,6,10,16,20,22,25]
private noncomputable def box525 : List (Fin 29) := [4,7,11,13,19,22,25]
private noncomputable def box526 : List (Fin 29) := [2,9,12,16,20,22,25]
private noncomputable def box527 : List (Fin 29) := [2,9,16,17,18,22,25]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(203,box519),(29,box16),(174,box14),(29,box520),(116,box521),(29,box522),(87,box523),(29,box524),(87,box525),(29,box526),(29,box527)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box528 : List (Fin 29) := [1,4,10,12,15,21,25]
private noncomputable def pos81 := box528 :: pos79
private noncomputable def neg81 := box528 :: neg0
private noncomputable def mask81 := fullMask 1 box528 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box528 ||| a) eq79
private noncomputable def box529 : List (Fin 29) := [2,7,8,16,19,24,27]
private noncomputable def box530 : List (Fin 29) := [3,5,9,14,19,23,27]
private noncomputable def box531 : List (Fin 29) := [6,7,9,16,18,19,27]
private noncomputable def box532 : List (Fin 29) := [6,8,14,17,18,20,23]
private noncomputable def box533 : List (Fin 29) := [6,7,14,15,19,20,24]
private noncomputable def box534 : List (Fin 29) := [2,6,9,16,18,22,28]
private noncomputable def box535 : List (Fin 29) := [2,6,9,14,18,23,28]
private noncomputable def box536 : List (Fin 29) := [2,7,9,16,18,23,27]
private noncomputable def box537 : List (Fin 29) := [3,6,8,14,18,24,27]
private noncomputable def box538 : List (Fin 29) := [3,8,14,16,18,22,24]
private noncomputable def box539 : List (Fin 29) := [3,7,13,18,19,22,24]
private noncomputable def box540 : List (Fin 29) := [6,8,9,16,19,23,24]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(58,box529),(319,box15),(58,box530),(870,box528),(29,box531),(58,box532),(232,box533),(29,box534),(116,box535),(145,box536),(145,box16),(58,box537),(29,box538),(145,box539),(145,box17),(87,box540)] [] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box541 : List (Fin 29) := [1,3,8,14,17,20,27]
private noncomputable def pos83 := box541 :: pos81
private noncomputable def neg83 := box541 :: neg0
private noncomputable def mask83 := fullMask 1 box541 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box541 ||| a) eq81
private noncomputable def box542 : List (Fin 29) := [5,6,9,12,19,24,26]
private noncomputable def box543 : List (Fin 29) := [2,7,10,11,19,24,28]
private noncomputable def box544 : List (Fin 29) := [2,6,10,16,21,23,26]
private noncomputable def box545 : List (Fin 29) := [4,7,10,13,19,23,25]
private noncomputable def box546 : List (Fin 29) := [2,7,10,18,22,24,25]
private noncomputable def box547 : List (Fin 29) := [4,7,12,14,19,23,24]
private noncomputable def box548 : List (Fin 29) := [5,7,10,15,20,22,24]
private noncomputable def box549 : List (Fin 29) := [4,7,12,16,19,21,24]
private noncomputable def box550 : List (Fin 29) := [5,7,11,16,18,21,24]
private noncomputable def box551 : List (Fin 29) := [2,6,13,16,19,22,26]
private noncomputable def box552 : List (Fin 29) := [6,7,12,13,20,22,24]
private noncomputable def box553 : List (Fin 29) := [4,6,11,13,19,24,25]
private noncomputable def box554 : List (Fin 29) := [2,6,10,13,18,23,28]
private noncomputable def box555 : List (Fin 29) := [4,6,12,17,19,23,24]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(1044,box541),(551,box17),(232,box14),(116,box16),(29,box542),(58,box543),(377,box544),(116,box545),(29,box546),(87,box547),(29,box548),(290,box549),(87,box550),(58,box551),(116,box552),(116,box553),(58,box554),(58,box555)] [(87,box8)] 812
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box556 : List (Fin 29) := [1,5,9,14,18,22,24]
private noncomputable def pos85 := box556 :: pos83
private noncomputable def neg85 := box556 :: neg0
private noncomputable def mask85 := fullMask 1 box556 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box556 ||| a) eq83
private noncomputable def box557 : List (Fin 29) := [4,8,11,12,17,21,26]
private noncomputable def box558 : List (Fin 29) := [4,7,12,15,16,19,27]
private noncomputable def box559 : List (Fin 29) := [3,7,10,13,16,23,27]
private noncomputable def box560 : List (Fin 29) := [4,7,13,16,17,20,25]
private noncomputable def box561 : List (Fin 29) := [2,6,12,15,17,23,27]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(203,box15),(348,box556),(29,box557),(58,box558),(29,box559),(116,box560),(58,box14),(58,box561)] [(29,box0),(29,box8)] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box562 : List (Fin 29) := [1,7,9,13,15,18,25]
private noncomputable def pos87 := box562 :: pos85
private noncomputable def neg87 := box562 :: neg0
private noncomputable def mask87 : Nat := unionDigits% 29 1 1 seedMask [3,4,7,11,15,20,24] [0,3,9,16,20,23,28] [2,4,8,14,19,21,23] [1,3,5,8,15,24,28] [1,4,10,12,15,21,25] [1,3,8,14,17,20,27] [1,5,9,14,18,22,24] [1,7,9,13,15,18,25]
private theorem cached87 : fullMask 1 box562 ||| mask85 = mask87 := by decide +kernel
private theorem eq87 : fullUnion 1 pos87 = mask87 := (congrArg (fun a => fullMask 1 box562 ||| a) eq85).trans cached87
private noncomputable def box563 : List (Fin 29) := [4,6,12,17,19,22,24]
private noncomputable def box564 : List (Fin 29) := [4,6,11,17,21,22,24]
private noncomputable def box565 : List (Fin 29) := [2,5,10,15,21,23,27]
private noncomputable def box566 : List (Fin 29) := [4,6,13,16,19,22,24]
private noncomputable def box567 : List (Fin 29) := [2,5,12,14,20,23,27]
private noncomputable def box568 : List (Fin 29) := [3,5,10,12,17,23,28]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(261,box562),(174,box15),(29,box16),(116,box563),(29,box564),(87,box565),(58,box566),(58,box567),(29,box568)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box569 : List (Fin 29) := [2,4,6,9,14,15,28]
private noncomputable def pos89 := box569 :: pos87
private noncomputable def neg89 := box569 :: neg0
private noncomputable def mask89 := fullMask 1 box569 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box569 ||| a) eq87
private noncomputable def box570 : List (Fin 29) := [3,5,8,16,19,23,27]
private noncomputable def box571 : List (Fin 29) := [4,7,8,17,19,24,25]
private noncomputable def box572 : List (Fin 29) := [5,7,8,16,19,23,25]
private noncomputable def box573 : List (Fin 29) := [1,8,18,20,21,23,25]
private noncomputable def box574 : List (Fin 29) := [3,8,11,16,20,22,24]
private noncomputable def box575 : List (Fin 29) := [1,7,15,19,23,24,25]
private noncomputable def box576 : List (Fin 29) := [3,7,10,16,19,22,25]
private noncomputable def box577 : List (Fin 29) := [3,8,12,17,18,22,24]
private noncomputable def box578 : List (Fin 29) := [1,7,11,17,20,23,27]
private noncomputable def box579 : List (Fin 29) := [1,5,11,17,20,25,27]
private noncomputable def box580 : List (Fin 29) := [1,6,12,17,19,24,27]
private noncomputable def box581 : List (Fin 29) := [1,7,12,16,20,23,27]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(1334,box569),(58,box15),(812,box14),(58,box570),(203,box571),(29,box572),(116,box573),(435,box574),(58,box17),(116,box575),(522,box16),(232,box576),(319,box577),(203,box578),(464,box579),(145,box580),(174,box581)] [(232,box6)] 1218
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box582 : List (Fin 29) := [1,5,12,15,18,19,23]
private noncomputable def pos91 := box582 :: pos89
private noncomputable def neg91 := box582 :: neg0
private noncomputable def mask91 := fullMask 1 box582 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box582 ||| a) eq89
private noncomputable def box583 : List (Fin 29) := [4,7,10,14,16,21,26]
private noncomputable def box584 : List (Fin 29) := [3,6,10,13,17,22,27]
private noncomputable def box585 : List (Fin 29) := [2,7,12,14,17,22,27]
private noncomputable def box586 : List (Fin 29) := [4,8,10,14,17,22,25]
private noncomputable def box587 : List (Fin 29) := [4,9,10,13,16,24,25]
private noncomputable def box588 : List (Fin 29) := [4,7,9,14,18,24,25]
private noncomputable def box589 : List (Fin 29) := [2,6,9,13,20,24,27]
private noncomputable def box590 : List (Fin 29) := [2,6,9,14,19,24,27]
private noncomputable def box591 : List (Fin 29) := [4,7,10,15,17,22,25]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(174,box15),(232,box582),(29,box17),(29,box583),(29,box584),(58,box585),(29,box586),(29,box587),(29,box588),(58,box589),(58,box590),(87,box591)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box592 : List (Fin 29) := [1,3,12,13,20,22,24]
private noncomputable def pos93 := box592 :: pos91
private noncomputable def neg93 := box592 :: neg0
private noncomputable def mask93 := fullMask 1 box592 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box592 ||| a) eq91
private noncomputable def box593 : List (Fin 29) := [2,6,9,17,18,23,27]
private noncomputable def box594 : List (Fin 29) := [4,8,13,15,17,19,25]
private noncomputable def box595 : List (Fin 29) := [5,7,10,15,17,19,26]
private noncomputable def box596 : List (Fin 29) := [6,8,11,15,18,21,23]
private noncomputable def box597 : List (Fin 29) := [4,7,11,14,16,19,27]
private noncomputable def box598 : List (Fin 29) := [4,6,8,15,16,23,27]
private noncomputable def box599 : List (Fin 29) := [2,6,10,15,19,21,28]
private noncomputable def box600 : List (Fin 29) := [2,7,10,15,17,21,28]
private noncomputable def box601 : List (Fin 29) := [2,6,13,16,18,21,27]
private noncomputable def box602 : List (Fin 29) := [2,7,13,15,17,21,27]
private noncomputable def box603 : List (Fin 29) := [2,8,10,15,18,23,26]
private noncomputable def box604 : List (Fin 29) := [2,7,8,14,18,23,28]
private noncomputable def box605 : List (Fin 29) := [4,6,9,15,19,21,26]
private noncomputable def box606 : List (Fin 29) := [2,7,10,17,18,23,26]
private noncomputable def box607 : List (Fin 29) := [2,7,9,15,18,23,27]
private noncomputable def box608 : List (Fin 29) := [4,6,8,14,19,21,27]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(174,box593),(5104,box592),(406,box594),(638,box595),(4466,box17),(58,box596),(348,box597),(667,box598),(29,box599),(290,box600),(261,box601),(145,box602),(638,box14),(290,box603),(87,box604),(87,box605),(3219,box606),(145,box607),(3364,box608)] [(232,box8)] 4872
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box609 : List (Fin 29) := [1,4,8,10,18,21,27]
private noncomputable def pos95 := box609 :: pos93
private noncomputable def neg95 := box609 :: neg0
private noncomputable def mask95 := fullMask 1 box609 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box609 ||| a) eq93
private noncomputable def box610 : List (Fin 29) := [3,7,13,15,20,22,24]
private noncomputable def box611 : List (Fin 29) := [3,7,14,15,19,22,24]
private noncomputable def box612 : List (Fin 29) := [2,6,12,14,20,23,26]
private noncomputable def box613 : List (Fin 29) := [3,7,11,16,17,20,26]
private noncomputable def box614 : List (Fin 29) := [6,7,12,15,17,20,24]
private noncomputable def box615 : List (Fin 29) := [2,7,12,15,17,23,26]
private noncomputable def box616 : List (Fin 29) := [2,10,13,17,20,22,24]
private noncomputable def box617 : List (Fin 29) := [3,6,11,16,19,22,25]
private noncomputable def box618 : List (Fin 29) := [3,6,14,17,19,23,24]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(232,box609),(174,box17),(29,box610),(58,box611),(87,box612),(29,box14),(29,box613),(29,box614),(58,box615),(29,box616),(29,box617),(58,box618)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box619 : List (Fin 29) := [3,5,8,12,16,20,22]
private noncomputable def pos97 := box619 :: pos95
private noncomputable def neg97 := box619 :: neg0
private noncomputable def mask97 := fullMask 1 box619 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box619 ||| a) eq95
private noncomputable def box620 : List (Fin 29) := [2,7,12,16,19,23,25]
private noncomputable def box621 : List (Fin 29) := [1,7,14,15,19,23,27]
private noncomputable def box622 : List (Fin 29) := [2,4,7,18,22,24,28]
private noncomputable def box623 : List (Fin 29) := [2,4,15,17,18,24,27]
private noncomputable def box624 : List (Fin 29) := [1,7,10,18,19,24,27]
private noncomputable def box625 : List (Fin 29) := [2,4,10,16,21,24,27]
private noncomputable def box626 : List (Fin 29) := [1,4,12,17,22,25,27]
private noncomputable def box627 : List (Fin 29) := [2,7,10,14,19,24,26]
private noncomputable def box628 : List (Fin 29) := [2,4,11,18,19,24,27]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(29,box15),(29,box620),(87,box14),(58,box621),(232,box619),(29,box622),(29,box623),(29,box624),(145,box17),(29,box625),(29,box626),(58,box627),(29,box16),(29,box628)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box629 : List (Fin 29) := [1,5,9,11,15,19,27]
private noncomputable def pos99 := box629 :: pos97
private noncomputable def neg99 := box629 :: neg0
private noncomputable def mask99 := fullMask 1 box629 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box629 ||| a) eq97
private noncomputable def box630 : List (Fin 29) := [4,6,12,17,18,22,24]
private noncomputable def box631 : List (Fin 29) := [2,7,13,16,18,23,25]
private noncomputable def box632 : List (Fin 29) := [4,6,10,13,18,24,25]
private noncomputable def box633 : List (Fin 29) := [4,8,10,16,18,21,24]
private noncomputable def box634 : List (Fin 29) := [3,6,10,18,19,22,25]
private noncomputable def box635 : List (Fin 29) := [3,6,14,16,21,22,24]
private noncomputable def box636 : List (Fin 29) := [4,6,12,14,20,23,24]
private noncomputable def box637 : List (Fin 29) := [2,4,10,14,22,23,28]
private noncomputable def box638 : List (Fin 29) := [2,7,14,17,21,23,24]
private noncomputable def box639 : List (Fin 29) := [2,7,10,16,22,23,25]
private noncomputable def box640 : List (Fin 29) := [2,6,14,17,20,22,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(638,box15),(928,box629),(174,box630),(58,box14),(116,box16),(319,box631),(58,box632),(261,box385),(174,box633),(29,box634),(145,box635),(87,box636),(58,box637),(174,box638),(58,box639),(87,box640)] [] 812
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box641 : List (Fin 29) := [4,5,9,12,14,18,23]
private noncomputable def pos101 := box641 :: pos99
private noncomputable def neg101 := box641 :: neg0
private noncomputable def mask101 := fullMask 1 box641 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box641 ||| a) eq99
private noncomputable def box642 : List (Fin 29) := [1,7,13,17,19,22,27]
private noncomputable def box643 : List (Fin 29) := [2,7,16,17,19,21,25]
private noncomputable def box644 : List (Fin 29) := [2,6,14,16,21,22,25]
private noncomputable def box645 : List (Fin 29) := [2,7,13,16,19,22,25]
private noncomputable def box646 : List (Fin 29) := [2,7,10,15,17,22,27]
private noncomputable def box647 : List (Fin 29) := [1,5,13,16,20,24,27]
private noncomputable def box648 : List (Fin 29) := [1,7,10,17,19,24,27]
private noncomputable def box649 : List (Fin 29) := [1,6,12,15,20,24,27]
private noncomputable def box650 : List (Fin 29) := [2,8,13,17,21,22,24]
private noncomputable def box651 : List (Fin 29) := [1,3,15,16,21,25,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(174,box15),(232,box641),(29,box14),(29,box642),(29,box643),(87,box644),(29,box645),(29,box17),(29,box646),(29,box647),(87,box648),(29,box649),(29,box650),(29,box651)] [(29,box6)] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box652 : List (Fin 29) := [1,9,12,13,17,18,22]
private noncomputable def pos103 := box652 :: pos101
private noncomputable def neg103 := box652 :: neg0
private noncomputable def mask103 : Nat := unionDigits% 29 1 1 mask87 [2,4,6,9,14,15,28] [1,5,12,15,18,19,23] [1,3,12,13,20,22,24] [1,4,8,10,18,21,27] [3,5,8,12,16,20,22] [1,5,9,11,15,19,27] [4,5,9,12,14,18,23] [1,9,12,13,17,18,22]
private theorem cached103 : fullMask 1 box652 ||| mask101 = mask103 := by decide +kernel
private theorem eq103 : fullUnion 1 pos103 = mask103 := (congrArg (fun a => fullMask 1 box652 ||| a) eq101).trans cached103
private noncomputable def box653 : List (Fin 29) := [4,6,7,14,17,24,27]
private noncomputable def box654 : List (Fin 29) := [3,6,7,15,21,24,26]
private noncomputable def box655 : List (Fin 29) := [2,6,7,16,20,24,27]
private noncomputable def box656 : List (Fin 29) := [2,4,8,16,21,25,27]
private noncomputable def box657 : List (Fin 29) := [4,6,8,16,20,23,25]
private noncomputable def box658 : List (Fin 29) := [3,4,8,16,20,24,27]
private noncomputable def box659 : List (Fin 29) := [4,6,13,15,20,21,24]
private noncomputable def box660 : List (Fin 29) := [2,5,10,14,20,23,27]
private noncomputable def box661 : List (Fin 29) := [2,4,10,19,21,24,26]
private noncomputable def box662 : List (Fin 29) := [2,5,7,16,22,24,27]
private noncomputable def box663 : List (Fin 29) := [4,5,7,16,19,23,27]
private noncomputable def box664 : List (Fin 29) := [4,5,13,14,19,23,25]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(203,box15),(522,box652),(29,box653),(174,box654),(203,box17),(87,box655),(87,box656),(87,box657),(29,box658),(29,box659),(58,box660),(29,box661),(29,box662),(87,box663),(29,box664)] [] 406
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box665 : List (Fin 29) := [1,4,8,14,17,23,26]
private noncomputable def pos105 := box665 :: pos103
private noncomputable def neg105 := box665 :: neg0
private noncomputable def mask105 := fullMask 1 box665 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box665 ||| a) eq103
private noncomputable def box666 : List (Fin 29) := [3,6,11,18,20,22,24]
private noncomputable def box667 : List (Fin 29) := [5,6,10,17,20,21,24]
private noncomputable def box668 : List (Fin 29) := [2,7,13,16,20,21,25]
private noncomputable def box669 : List (Fin 29) := [2,6,9,15,19,22,27]
private noncomputable def box670 : List (Fin 29) := [3,7,12,15,19,22,24]
private noncomputable def box671 : List (Fin 29) := [3,7,10,16,18,21,25]
private noncomputable def box672 : List (Fin 29) := [2,5,10,15,19,21,28]
private noncomputable def box673 : List (Fin 29) := [3,7,10,12,16,20,28]
private noncomputable def box674 : List (Fin 29) := [2,5,13,16,19,21,27]
private noncomputable def box675 : List (Fin 29) := [2,5,10,13,19,24,27]
private noncomputable def box676 : List (Fin 29) := [2,5,7,13,20,24,28]
private noncomputable def box677 : List (Fin 29) := [6,7,12,13,19,20,24]
private noncomputable def box678 : List (Fin 29) := [2,6,10,12,18,24,27]
private noncomputable def box679 : List (Fin 29) := [3,6,10,12,16,21,28]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(1218,box665),(464,box666),(29,box667),(464,box14),(261,box668),(754,box17),(464,box669),(290,box670),(203,box671),(87,box672),(203,box673),(116,box674),(116,box675),(116,box676),(145,box677),(58,box678),(58,box679)] [] 1218
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box680 : List (Fin 29) := [1,3,6,10,22,24,27]
private noncomputable def pos107 := box680 :: pos105
private noncomputable def neg107 := box680 :: neg0
private noncomputable def mask107 := fullMask 1 box680 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box680 ||| a) eq105
private noncomputable def box681 : List (Fin 29) := [7,9,12,15,16,19,23]
private noncomputable def box682 : List (Fin 29) := [1,5,14,16,19,22,28]
private noncomputable def box683 : List (Fin 29) := [3,7,13,16,17,18,27]
private noncomputable def box684 : List (Fin 29) := [2,8,14,17,19,20,25]
private noncomputable def box685 : List (Fin 29) := [4,6,15,17,19,21,23]
private noncomputable def box686 : List (Fin 29) := [4,7,12,13,17,20,25]
private noncomputable def box687 : List (Fin 29) := [3,7,14,17,19,21,23]
private noncomputable def box688 : List (Fin 29) := [2,8,13,16,17,20,26]
private noncomputable def box689 : List (Fin 29) := [4,8,12,14,18,21,23]
private noncomputable def box690 : List (Fin 29) := [2,8,12,15,18,20,26]
private noncomputable def box691 : List (Fin 29) := [2,7,13,16,18,20,26]
private noncomputable def box692 : List (Fin 29) := [2,5,12,15,17,21,28]
private noncomputable def box693 : List (Fin 29) := [4,11,13,16,17,19,23]
private noncomputable def box694 : List (Fin 29) := [4,7,14,16,18,19,24]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(58,box681),(29,box682),(29,box683),(580,box680),(29,box684),(551,box17),(29,box685),(29,box686),(116,box687),(58,box14),(145,box688),(377,box689),(58,box690),(348,box691),(29,box692),(29,box693),(29,box694)] [] 609
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box695 : List (Fin 29) := [2,4,6,14,17,22,27]
private noncomputable def pos109 := box695 :: pos107
private noncomputable def neg109 := box695 :: neg0
private noncomputable def mask109 := fullMask 1 box695 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box695 ||| a) eq107
private noncomputable def box696 : List (Fin 29) := [4,8,10,12,16,22,25]
private noncomputable def box697 : List (Fin 29) := [3,5,7,19,21,23,26]
private noncomputable def box698 : List (Fin 29) := [3,7,10,15,19,22,24]
private noncomputable def box699 : List (Fin 29) := [2,7,8,14,19,23,27]
private noncomputable def box700 : List (Fin 29) := [1,5,9,16,20,24,28]
private noncomputable def box701 : List (Fin 29) := [1,5,11,16,19,23,28]
private noncomputable def box702 : List (Fin 29) := [5,8,11,15,16,19,24]
private noncomputable def box703 : List (Fin 29) := [1,8,13,17,20,23,25]
private noncomputable def box704 : List (Fin 29) := [3,7,10,16,20,21,24]
private noncomputable def box705 : List (Fin 29) := [3,7,9,16,20,23,24]
private noncomputable def box706 : List (Fin 29) := [3,8,9,16,18,21,25]
private noncomputable def box707 : List (Fin 29) := [3,8,12,16,19,21,23]
private noncomputable def box708 : List (Fin 29) := [1,7,9,18,19,22,28]
private noncomputable def box709 : List (Fin 29) := [1,6,8,17,19,24,28]
private noncomputable def box710 : List (Fin 29) := [1,7,13,16,19,23,26]
private noncomputable def box711 : List (Fin 29) := [5,7,12,14,18,19,24]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(2030,box696),(16037,box14),(5974,box15),(377,box697),(2262,box698),(1015,box699),(23954,box695),(203,box700),(667,box701),(3132,box702),(15196,box17),(6351,box703),(4640,box704),(7801,box705),(1392,box706),(2523,box707),(377,box708),(2552,box709),(2581,box710),(4379,box711)] [] 24969
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box712 : List (Fin 29) := [2,7,12,14,17,19,23]
private noncomputable def pos111 := box712 :: pos109
private noncomputable def neg111 := box712 :: neg0
private noncomputable def mask111 := fullMask 1 box712 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box712 ||| a) eq109
private noncomputable def box713 : List (Fin 29) := [2,4,8,12,18,26,28]
private noncomputable def box714 : List (Fin 29) := [1,5,9,17,21,24,27]
private noncomputable def box715 : List (Fin 29) := [1,5,10,17,20,24,27]
private noncomputable def box716 : List (Fin 29) := [3,5,7,13,18,25,27]
private noncomputable def box717 : List (Fin 29) := [3,6,8,15,18,22,26]
private noncomputable def box718 : List (Fin 29) := [3,6,8,13,21,22,26]
private noncomputable def box719 : List (Fin 29) := [1,6,10,16,20,25,26]
private noncomputable def box720 : List (Fin 29) := [1,5,8,16,22,25,27]
private noncomputable def box721 : List (Fin 29) := [3,6,10,15,16,24,25]
private noncomputable def box722 : List (Fin 29) := [3,6,9,14,20,22,25]
private noncomputable def box723 : List (Fin 29) := [3,4,10,16,19,22,27]
private noncomputable def box724 : List (Fin 29) := [4,6,10,15,18,21,24]
private noncomputable def box725 : List (Fin 29) := [1,4,11,15,22,25,27]
private noncomputable def box726 : List (Fin 29) := [1,4,12,16,22,24,27]
private noncomputable def box727 : List (Fin 29) := [4,7,9,10,16,23,27]
private noncomputable def box728 : List (Fin 29) := [4,7,9,13,19,20,25]
private noncomputable def box729 : List (Fin 29) := [4,7,9,13,16,20,26]
private noncomputable def box730 : List (Fin 29) := [3,6,9,13,16,22,27]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(58,box713),(7134,box714),(2755,box715),(20445,box17),(203,box716),(34858,box712),(14413,box15),(5945,box14),(3567,box717),(6525,box718),(3886,box719),(6119,box720),(638,box721),(58,box722),(6322,box723),(15312,box724),(58,box725),(9077,box726),(58,box727),(3509,box728),(522,box729),(3190,box730)] [] 34916
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box731 : List (Fin 29) := [3,4,8,16,17,20,26]
private noncomputable def pos113 := box731 :: pos111
private noncomputable def neg113 := box731 :: neg0
private noncomputable def mask113 := fullMask 1 box731 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box731 ||| a) eq111
private noncomputable def box732 : List (Fin 29) := [1,5,12,14,21,23,27]
private noncomputable def box733 : List (Fin 29) := [2,6,9,13,18,22,27]
private noncomputable def box734 : List (Fin 29) := [1,7,9,13,19,22,28]
private noncomputable def box735 : List (Fin 29) := [3,7,10,15,18,21,24]
private noncomputable def box736 : List (Fin 29) := [1,8,10,13,19,23,27]
private noncomputable def box737 : List (Fin 29) := [2,6,13,17,19,22,24]
private noncomputable def box738 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box739 : List (Fin 29) := [2,7,14,16,18,22,24]
private noncomputable def box740 : List (Fin 29) := [1,6,10,14,20,23,27]
private noncomputable def box741 : List (Fin 29) := [4,7,10,12,18,21,24]
private noncomputable def box742 : List (Fin 29) := [1,6,11,13,20,23,27]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(145,box731),(58,box732),(145,box17),(29,box733),(29,box734),(29,box14),(29,box735),(29,box191),(29,box736),(29,box15),(58,box737),(58,box738),(58,box739),(29,box740),(58,box741),(29,box742)] [] 203
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box743 : List (Fin 29) := [1,8,9,14,19,22,27]
private noncomputable def box744 : List (Fin 29) := [2,7,12,13,19,20,26]
private noncomputable def box745 : List (Fin 29) := [2,7,12,15,19,22,24]
private noncomputable def box746 : List (Fin 29) := [5,7,12,14,17,18,23]
private noncomputable def box747 : List (Fin 29) := [4,7,9,10,20,21,25]
private noncomputable def box748 : List (Fin 29) := [3,6,9,11,18,20,27]
private noncomputable def box749 : List (Fin 29) := [3,6,11,14,16,18,27]
private noncomputable def box750 : List (Fin 29) := [4,6,11,13,16,21,24]
private noncomputable def box751 : List (Fin 29) := [2,6,10,13,16,22,27]
private noncomputable def box752 : List (Fin 29) := [1,4,13,17,19,22,27]
private noncomputable def box753 : List (Fin 29) := [1,4,12,17,21,23,26]
private noncomputable def box754 : List (Fin 29) := [1,4,13,18,21,23,25]
private noncomputable def box755 : List (Fin 29) := [3,8,9,17,18,20,24]
private noncomputable def box756 : List (Fin 29) := [3,6,10,15,18,21,24]
private noncomputable def box757 : List (Fin 29) := [4,7,10,15,17,20,23]
private noncomputable def box758 : List (Fin 29) := [2,6,10,16,20,23,24]
private noncomputable def box759 : List (Fin 29) := [3,6,10,14,19,20,25]
private noncomputable def box760 : List (Fin 29) := [1,7,10,13,16,24,27]
private noncomputable def box761 : List (Fin 29) := [2,7,9,16,17,24,25]
private noncomputable def box762 : List (Fin 29) := [1,6,7,16,18,25,27]
private noncomputable def box763 : List (Fin 29) := [4,8,10,13,16,19,24]
private noncomputable def box764 : List (Fin 29) := [2,5,8,14,21,23,26]
private noncomputable def box765 : List (Fin 29) := [2,5,10,14,19,22,26]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(17806,box743),(10440,box744),(13340,box745),(18705,box746),(1566,box747),(2349,box748),(6119,box749),(37845,box17),(35235,box15),(11252,box750),(18038,box751),(19604,box752),(10875,box753),(15631,box754),(4031,box755),(21518,box756),(10382,box757),(5249,box758),(3828,box759),(4437,box760),(9483,box761),(4727,box762),(3770,box763),(12238,box764),(4292,box765)] [] 73080
private theorem checked115 : leaf115.checkCount tally 6 376740 mask113 pos113 neg0 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq113 checked115
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg0 := SignCertificate.splitExcludes box731 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg0 := SignCertificate.splitExcludes box712 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg0 := SignCertificate.splitExcludes box695 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg0 := SignCertificate.splitExcludes box680 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg0 := SignCertificate.splitExcludes box665 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg0 := SignCertificate.splitExcludes box652 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg0 := SignCertificate.splitExcludes box641 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg0 := SignCertificate.splitExcludes box629 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg0 := SignCertificate.splitExcludes box619 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.splitExcludes box609 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box592 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box582 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box569 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box562 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box556 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg0 := SignCertificate.splitExcludes box541 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg0 := SignCertificate.splitExcludes box528 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box519 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box506 (by decide) ok79 ok78
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box25 (by decide) ok77 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box18 (by decide) ok3 ok2
private noncomputable def box766 : List (Fin 29) := [1,5,9,12,15,22,25]
private noncomputable def pos116 := box766 :: pos0
private noncomputable def neg116 := box766 :: seedNeg
private noncomputable def mask116 := fullMask 1 box766 ||| mask0
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box766 ||| a) eq0
private noncomputable def box767 : List (Fin 29) := [4,6,14,17,18,19,27]
private noncomputable def box768 : List (Fin 29) := [4,7,13,16,19,21,24]
private noncomputable def box769 : List (Fin 29) := [4,7,12,17,18,22,24]
private noncomputable def box770 : List (Fin 29) := [7,10,12,16,18,19,24]
private noncomputable def box771 : List (Fin 29) := [2,6,11,16,18,21,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(203,box15),(377,box766),(29,box767),(145,box768),(29,box769),(29,box770),(29,box771),(29,box14)] [(29,box17)] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask0 pos0 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos0 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq0 checked117
private noncomputable def box772 : List (Fin 29) := [0,5,15,17,20,22,25]
private noncomputable def pos118 := box772 :: pos116
private noncomputable def neg118 := box772 :: seedNeg
private noncomputable def mask118 := fullMask 1 box772 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box772 ||| a) eq116
private noncomputable def box773 : List (Fin 29) := [1,2,6,15,19,24,25]
private noncomputable def pos119 := box773 :: pos116
private noncomputable def neg119 := box773 :: neg118
private noncomputable def mask119 := fullMask 1 box773 ||| mask116
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box773 ||| a) eq116
private noncomputable def box774 : List (Fin 29) := [3,5,9,14,17,23,28]
private noncomputable def box775 : List (Fin 29) := [5,8,11,16,20,22,23]
private noncomputable def box776 : List (Fin 29) := [4,7,10,14,16,21,27]
private noncomputable def box777 : List (Fin 29) := [4,7,10,12,17,20,28]
private noncomputable def box778 : List (Fin 29) := [3,7,11,15,17,20,27]
private noncomputable def box779 : List (Fin 29) := [4,7,9,13,17,22,27]
private noncomputable def box780 : List (Fin 29) := [4,7,9,12,16,22,28]
private noncomputable def box781 : List (Fin 29) := [4,5,9,14,18,23,27]
private noncomputable def box782 : List (Fin 29) := [3,8,11,14,16,21,27]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(203,box773),(145,box14),(58,box15),(87,box774),(87,box775),(29,box776),(29,box59),(29,box777),(29,box778),(58,box779),(29,box780),(29,box781),(29,box782)] [] 203
private theorem checked120 : leaf120.checkCount tally 6 376740 mask116 pos116 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos116 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq116 checked120
private noncomputable def box783 : List (Fin 29) := [2,4,7,14,17,22,24]
private noncomputable def pos121 := box783 :: pos119
private noncomputable def neg121 := box783 :: neg118
private noncomputable def mask121 := fullMask 1 box783 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box783 ||| a) eq119
private noncomputable def box784 : List (Fin 29) := [5,6,10,15,16,21,27]
private noncomputable def box785 : List (Fin 29) := [1,9,11,15,19,25,27]
private noncomputable def box786 : List (Fin 29) := [1,6,11,16,20,23,28]
private noncomputable def box787 : List (Fin 29) := [1,6,9,16,20,25,28]
private noncomputable def box788 : List (Fin 29) := [4,6,9,15,16,23,27]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(116,box15),(58,box784),(348,box783),(203,box14),(58,box785),(29,box786),(58,box787),(29,box788)] [(58,box8)] 203
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box789 : List (Fin 29) := [2,4,7,9,14,19,28]
private noncomputable def pos123 := box789 :: pos121
private noncomputable def neg123 := box789 :: neg118
private noncomputable def mask123 := fullMask 1 box789 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box789 ||| a) eq121
private noncomputable def box790 : List (Fin 29) := [4,7,8,12,18,23,27]
private noncomputable def box791 : List (Fin 29) := [3,8,11,16,19,23,24]
private noncomputable def box792 : List (Fin 29) := [1,6,13,16,20,24,27]
private noncomputable def box793 : List (Fin 29) := [1,6,11,18,20,24,27]
private noncomputable def box794 : List (Fin 29) := [3,6,11,12,17,24,27]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(319,box789),(203,box14),(203,box772),(29,box790),(29,box791),(87,box792),(29,box793),(58,box794)] [(116,box6)] 203
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box795 : List (Fin 29) := [3,7,8,10,13,17,24]
private noncomputable def pos125 := box795 :: pos123
private noncomputable def neg125 := box795 :: neg118
private noncomputable def mask125 := fullMask 1 box795 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box795 ||| a) eq123
private noncomputable def box796 : List (Fin 29) := [1,6,13,15,19,25,27]
private noncomputable def box797 : List (Fin 29) := [1,6,11,16,19,23,28]
private noncomputable def box798 : List (Fin 29) := [2,4,11,15,20,23,28]
private noncomputable def box799 : List (Fin 29) := [2,4,13,14,21,25,27]
private noncomputable def box800 : List (Fin 29) := [1,4,14,16,22,26,27]
private noncomputable def box801 : List (Fin 29) := [2,5,14,15,22,23,26]
private noncomputable def box802 : List (Fin 29) := [2,6,12,13,19,23,27]
private noncomputable def box803 : List (Fin 29) := [2,5,12,16,21,23,26]
private noncomputable def box804 : List (Fin 29) := [2,6,14,16,18,21,27]
private noncomputable def box805 : List (Fin 29) := [2,6,12,16,19,21,27]
private noncomputable def box806 : List (Fin 29) := [1,9,12,15,19,23,27]
private noncomputable def box807 : List (Fin 29) := [2,9,11,15,16,23,27]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(29,box796),(522,box797),(870,box15),(1624,box795),(1073,box772),(29,box798),(116,box799),(203,box800),(145,box801),(58,box567),(377,box802),(145,box803),(116,box804),(377,box805),(58,box14),(87,box806),(58,box807)] [] 1421
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box808 : List (Fin 29) := [1,3,4,12,15,23,28]
private noncomputable def pos127 := box808 :: pos125
private noncomputable def neg127 := box808 :: neg118
private noncomputable def mask127 := fullMask 1 box808 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box808 ||| a) eq125
private noncomputable def box809 : List (Fin 29) := [6,9,11,14,17,20,24]
private noncomputable def box810 : List (Fin 29) := [2,8,10,14,20,21,27]
private noncomputable def box811 : List (Fin 29) := [2,7,10,16,19,21,27]
private noncomputable def box812 : List (Fin 29) := [2,8,10,16,19,22,26]
private noncomputable def box813 : List (Fin 29) := [5,7,9,11,18,22,27]
private noncomputable def box814 : List (Fin 29) := [6,8,9,11,18,21,27]
private noncomputable def box815 : List (Fin 29) := [2,7,9,17,19,24,26]
private noncomputable def box816 : List (Fin 29) := [2,7,9,14,19,23,27]
private noncomputable def box817 : List (Fin 29) := [6,8,10,15,19,20,24]
private noncomputable def box818 : List (Fin 29) := [6,8,11,14,17,21,24]
private noncomputable def box819 : List (Fin 29) := [5,8,10,14,17,19,26]
private noncomputable def box820 : List (Fin 29) := [5,8,11,14,17,20,25]
private noncomputable def box821 : List (Fin 29) := [4,7,10,14,19,21,25]
private noncomputable def box822 : List (Fin 29) := [2,7,11,17,20,21,26]
private noncomputable def box823 : List (Fin 29) := [5,7,9,14,19,20,26]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(4901,box808),(464,box15),(2262,box14),(2639,box772),(203,box809),(203,box810),(348,box811),(406,box812),(1015,box813),(377,box814),(58,box815),(2117,box816),(203,box817),(638,box818),(493,box819),(1276,box820),(145,box821),(87,box822),(290,box823)] [(1305,box6)] 4060
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box824 : List (Fin 29) := [2,7,9,13,16,19,23]
private noncomputable def pos129 := box824 :: pos127
private noncomputable def neg129 := box824 :: neg118
private noncomputable def mask129 : Nat := unionDigits% 29 1 1 seedMask [0,5,9,11,15,25,28] [1,5,9,12,15,22,25] [1,2,6,15,19,24,25] [2,4,7,14,17,22,24] [2,4,7,9,14,19,28] [3,7,8,10,13,17,24] [1,3,4,12,15,23,28] [2,7,9,13,16,19,23]
private theorem cached129 : fullMask 1 box824 ||| mask127 = mask129 := by decide +kernel
private theorem eq129 : fullUnion 1 pos129 = mask129 := (congrArg (fun a => fullMask 1 box824 ||| a) eq127).trans cached129
private noncomputable def box825 : List (Fin 29) := [1,6,12,14,23,24,27]
private noncomputable def box826 : List (Fin 29) := [4,5,8,14,18,24,27]
private noncomputable def box827 : List (Fin 29) := [3,5,10,13,18,23,27]
private noncomputable def box828 : List (Fin 29) := [4,6,10,12,15,23,28]
private noncomputable def box829 : List (Fin 29) := [4,6,11,14,18,22,25]
private noncomputable def box830 : List (Fin 29) := [4,6,10,14,18,21,26]
private noncomputable def box831 : List (Fin 29) := [4,6,10,12,17,22,27]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(29,box825),(174,box15),(203,box824),(145,box772),(29,box826),(29,box827),(29,box828),(58,box829),(29,box830),(58,box831),(58,box14)] [] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box832 : List (Fin 29) := [2,5,12,14,16,18,21]
private noncomputable def pos131 := box832 :: pos129
private noncomputable def neg131 := box832 :: neg118
private noncomputable def mask131 := fullMask 1 box832 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box832 ||| a) eq129
private noncomputable def box833 : List (Fin 29) := [1,6,10,15,22,24,27]
private noncomputable def box834 : List (Fin 29) := [1,6,9,15,23,25,27]
private noncomputable def box835 : List (Fin 29) := [7,8,10,13,19,21,24]
private noncomputable def box836 : List (Fin 29) := [4,7,10,13,18,23,25]
private noncomputable def box837 : List (Fin 29) := [4,8,9,16,20,23,24]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(87,box833),(116,box834),(203,box15),(290,box832),(29,box835),(87,box836),(29,box837)] [] 203
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box838 : List (Fin 29) := [1,2,9,13,18,21,27]
private noncomputable def pos133 := box838 :: pos131
private noncomputable def neg133 := box838 :: neg118
private noncomputable def mask133 := fullMask 1 box838 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box838 ||| a) eq131
private noncomputable def box839 : List (Fin 29) := [5,8,12,17,18,19,24]
private noncomputable def box840 : List (Fin 29) := [5,6,12,14,16,24,25]
private noncomputable def box841 : List (Fin 29) := [5,6,11,14,17,22,25]
private noncomputable def box842 : List (Fin 29) := [4,5,7,12,21,23,28]
private noncomputable def box843 : List (Fin 29) := [4,6,10,12,17,24,26]
private noncomputable def box844 : List (Fin 29) := [4,6,13,15,16,24,25]
private noncomputable def box845 : List (Fin 29) := [3,7,13,14,17,23,25]
private noncomputable def box846 : List (Fin 29) := [4,7,13,14,16,22,25]
private noncomputable def box847 : List (Fin 29) := [4,8,10,14,18,23,24]
private noncomputable def box848 : List (Fin 29) := [4,8,11,15,17,22,24]
private noncomputable def box849 : List (Fin 29) := [4,7,12,15,17,19,26]
private noncomputable def box850 : List (Fin 29) := [5,7,10,16,17,23,24]
private noncomputable def box851 : List (Fin 29) := [5,7,10,14,18,23,24]
private noncomputable def box852 : List (Fin 29) := [5,7,10,15,16,22,25]
private noncomputable def box853 : List (Fin 29) := [5,7,12,15,18,19,25]
private noncomputable def box854 : List (Fin 29) := [3,6,10,12,16,23,28]
private noncomputable def box855 : List (Fin 29) := [4,6,12,16,18,23,24]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(1537,box15),(2233,box838),(29,box839),(232,box840),(348,box841),(58,box842),(116,box843),(29,box844),(58,box845),(290,box846),(319,box847),(348,box848),(696,box772),(580,box849),(58,box850),(609,box851),(493,box852),(87,box853),(638,box854),(493,box855)] [] 2233
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box856 : List (Fin 29) := [1,7,10,14,18,19,23]
private noncomputable def pos135 := box856 :: pos133
private noncomputable def neg135 := box856 :: neg118
private noncomputable def mask135 := fullMask 1 box856 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box856 ||| a) eq133
private noncomputable def box857 : List (Fin 29) := [4,6,9,15,17,22,26]
private noncomputable def box858 : List (Fin 29) := [4,6,9,13,17,24,26]
private noncomputable def box859 : List (Fin 29) := [5,6,9,13,16,22,27]
private noncomputable def box860 : List (Fin 29) := [2,5,12,13,17,24,28]
private noncomputable def box861 : List (Fin 29) := [4,8,11,13,16,22,25]
private noncomputable def box862 : List (Fin 29) := [4,6,11,13,15,22,27]
private noncomputable def box863 : List (Fin 29) := [4,6,9,12,16,24,27]
private noncomputable def box864 : List (Fin 29) := [3,6,9,12,17,24,27]
private noncomputable def box865 : List (Fin 29) := [2,6,12,16,20,24,25]
private noncomputable def box866 : List (Fin 29) := [3,5,9,13,22,24,26]
private noncomputable def box867 : List (Fin 29) := [4,6,13,15,16,23,25]
private noncomputable def box868 : List (Fin 29) := [2,5,9,15,21,23,27]
private noncomputable def box869 : List (Fin 29) := [2,5,13,15,17,24,27]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(899,box15),(1392,box856),(522,box772),(29,box857),(58,box858),(29,box859),(116,box860),(319,box861),(87,box862),(493,box863),(87,box864),(203,box865),(29,box866),(29,box867),(116,box868),(203,box869)] [(348,box0),(58,box9)] 1015
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box870 : List (Fin 29) := [0,4,7,13,19,25,28]
private noncomputable def pos137 := box870 :: pos135
private noncomputable def neg137 := box870 :: neg118
private noncomputable def mask137 := fullMask 1 box870 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box870 ||| a) eq135
private noncomputable def box871 : List (Fin 29) := [1,4,8,15,16,23,25]
private noncomputable def pos138 := box871 :: pos135
private noncomputable def neg138 := box871 :: neg137
private noncomputable def mask138 := fullMask 1 box871 ||| mask135
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box871 ||| a) eq135
private noncomputable def box872 : List (Fin 29) := [2,7,11,14,18,22,27]
private noncomputable def box873 : List (Fin 29) := [2,6,10,13,18,22,28]
private noncomputable def box874 : List (Fin 29) := [2,6,10,14,19,21,28]
private noncomputable def box875 : List (Fin 29) := [3,6,11,12,19,20,28]
private noncomputable def box876 : List (Fin 29) := [3,6,11,14,18,20,27]
private noncomputable def box877 : List (Fin 29) := [2,6,9,13,19,24,27]
private noncomputable def box878 : List (Fin 29) := [5,7,12,14,17,21,24]
private noncomputable def box879 : List (Fin 29) := [5,7,10,14,20,21,24]
private noncomputable def box880 : List (Fin 29) := [5,7,10,16,17,22,24]
private noncomputable def box881 : List (Fin 29) := [3,5,9,14,19,22,27]
private noncomputable def box882 : List (Fin 29) := [2,5,11,16,19,22,27]
private noncomputable def box883 : List (Fin 29) := [2,7,10,12,19,24,27]
private noncomputable def box884 : List (Fin 29) := [3,6,7,18,20,22,27]
private noncomputable def box885 : List (Fin 29) := [3,7,12,18,19,21,24]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(1073,box15),(2030,box871),(261,box872),(551,box873),(232,box874),(58,box875),(203,box876),(522,box877),(116,box870),(841,box14),(319,box614),(667,box878),(232,box879),(145,box880),(435,box881),(435,box882),(29,box883),(145,box884),(116,box885)] [] 2030
private theorem checked139 : leaf139.checkCount tally 6 376740 mask135 pos135 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos135 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq135 checked139
private noncomputable def box886 : List (Fin 29) := [1,8,9,11,14,17,27]
private noncomputable def pos140 := box886 :: pos138
private noncomputable def neg140 := box886 :: neg137
private noncomputable def mask140 := fullMask 1 box886 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box886 ||| a) eq138
private noncomputable def box887 : List (Fin 29) := [4,6,12,16,19,21,24]
private noncomputable def box888 : List (Fin 29) := [2,6,10,16,19,23,26]
private noncomputable def box889 : List (Fin 29) := [3,7,10,16,20,23,24]
private noncomputable def box890 : List (Fin 29) := [3,7,13,16,18,22,24]
private noncomputable def box891 : List (Fin 29) := [3,5,7,15,20,22,28]
private noncomputable def box892 : List (Fin 29) := [3,5,10,13,20,23,26]
private noncomputable def box893 : List (Fin 29) := [3,6,12,15,21,23,24]
private noncomputable def box894 : List (Fin 29) := [2,5,11,18,21,22,26]
private noncomputable def box895 : List (Fin 29) := [2,4,10,16,21,22,28]
private noncomputable def box896 : List (Fin 29) := [2,6,12,17,18,22,26]
private noncomputable def box897 : List (Fin 29) := [2,5,11,15,21,23,26]
private noncomputable def box898 : List (Fin 29) := [2,5,10,16,20,24,26]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(29,box15),(232,box772),(406,box870),(667,box886),(116,box887),(145,box888),(58,box889),(87,box890),(58,box891),(116,box892),(261,box893),(58,box894),(87,box895),(87,box896),(58,box897),(116,box898)] [(29,box17),(29,box0)] 609
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box899 : List (Fin 29) := [2,5,7,10,14,22,27]
private noncomputable def pos142 := box899 :: pos140
private noncomputable def neg142 := box899 :: neg137
private noncomputable def mask142 := fullMask 1 box899 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box899 ||| a) eq140
private noncomputable def box900 : List (Fin 29) := [4,8,13,16,18,19,24]
private noncomputable def box901 : List (Fin 29) := [4,9,14,15,17,19,24]
private noncomputable def box902 : List (Fin 29) := [3,9,11,16,18,21,24]
private noncomputable def box903 : List (Fin 29) := [4,9,12,14,18,21,23]
private noncomputable def box904 : List (Fin 29) := [4,6,11,16,19,21,24]
private noncomputable def box905 : List (Fin 29) := [1,6,9,15,19,24,28]
private noncomputable def box906 : List (Fin 29) := [3,8,12,16,17,23,24]
private noncomputable def box907 : List (Fin 29) := [3,6,9,15,17,23,26]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(87,box15),(29,box900),(29,box901),(87,box870),(203,box899),(87,box14),(116,box772),(58,box902),(29,box903),(29,box904),(29,box905),(29,box906),(29,box907)] [] 203
private theorem checked143 : leaf143.checkCount tally 6 376740 mask140 pos140 neg142 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq140 checked143
private noncomputable def box908 : List (Fin 29) := [5,6,9,12,15,17,21]
private noncomputable def pos144 := box908 :: pos142
private noncomputable def neg144 := box908 :: neg137
private noncomputable def mask144 := fullMask 1 box908 ||| mask142
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box908 ||| a) eq142
private noncomputable def box909 : List (Fin 29) := [2,4,14,18,22,24,25]
private noncomputable def box910 : List (Fin 29) := [1,3,13,17,23,25,27]
private noncomputable def box911 : List (Fin 29) := [1,3,16,18,23,24,27]
private noncomputable def box912 : List (Fin 29) := [2,9,10,16,19,23,25]
private noncomputable def box913 : List (Fin 29) := [1,4,10,17,22,25,27]
private noncomputable def box914 : List (Fin 29) := [1,7,10,16,20,23,27]
private noncomputable def box915 : List (Fin 29) := [2,7,11,15,19,24,25]
private noncomputable def box916 : List (Fin 29) := [2,7,10,14,18,24,26]
private noncomputable def box917 : List (Fin 29) := [2,5,11,14,19,23,27]
private noncomputable def box918 : List (Fin 29) := [2,5,8,14,22,24,27]
private noncomputable def box919 : List (Fin 29) := [2,8,11,16,18,23,25]
private noncomputable def box920 : List (Fin 29) := [1,4,14,16,21,24,27]
private noncomputable def box921 : List (Fin 29) := [2,10,11,18,19,23,24]
private noncomputable def box922 : List (Fin 29) := [2,10,12,14,18,23,25]
private noncomputable def box923 : List (Fin 29) := [2,9,11,14,21,22,25]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(493,box15),(696,box908),(29,box909),(58,box910),(58,box911),(87,box14),(116,box912),(29,box913),(290,box870),(116,box914),(87,box915),(29,box916),(29,box917),(58,box918),(58,box919),(261,box920),(87,box921),(87,box922),(29,box923)] [(174,box17)] 609
private theorem checked145 : leaf145.checkCount tally 6 376740 mask142 pos142 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos142 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq142 checked145
private noncomputable def box924 : List (Fin 29) := [1,3,9,12,18,23,27]
private noncomputable def pos146 := box924 :: pos144
private noncomputable def neg146 := box924 :: neg137
private noncomputable def mask146 : Nat := unionDigits% 29 1 1 mask129 [2,5,12,14,16,18,21] [1,2,9,13,18,21,27] [1,7,10,14,18,19,23] [1,4,8,15,16,23,25] [1,8,9,11,14,17,27] [2,5,7,10,14,22,27] [5,6,9,12,15,17,21] [1,3,9,12,18,23,27]
private theorem cached146 : fullMask 1 box924 ||| mask144 = mask146 := by decide +kernel
private theorem eq146 : fullUnion 1 pos146 = mask146 := (congrArg (fun a => fullMask 1 box924 ||| a) eq144).trans cached146
private noncomputable def box925 : List (Fin 29) := [2,7,12,15,17,22,26]
private noncomputable def box926 : List (Fin 29) := [2,8,12,15,17,21,26]
private noncomputable def box927 : List (Fin 29) := [5,7,11,14,17,21,24]
private noncomputable def box928 : List (Fin 29) := [2,6,11,16,19,21,26]
private noncomputable def box929 : List (Fin 29) := [2,6,10,13,19,24,26]
private noncomputable def box930 : List (Fin 29) := [2,6,10,15,21,24,25]
private noncomputable def box931 : List (Fin 29) := [5,6,8,14,16,20,28]
private noncomputable def box932 : List (Fin 29) := [5,6,11,13,15,22,26]
private noncomputable def box933 : List (Fin 29) := [6,7,10,14,15,22,25]
private noncomputable def box934 : List (Fin 29) := [6,7,8,14,16,22,26]
private noncomputable def box935 : List (Fin 29) := [6,8,11,14,15,22,24]
private noncomputable def box936 : List (Fin 29) := [5,8,10,15,17,20,24]
private noncomputable def box937 : List (Fin 29) := [6,9,10,14,16,20,24]
private noncomputable def box938 : List (Fin 29) := [2,5,9,14,17,24,28]
private noncomputable def box939 : List (Fin 29) := [4,8,11,14,16,22,24]
private noncomputable def box940 : List (Fin 29) := [2,4,10,15,20,22,28]
private noncomputable def box941 : List (Fin 29) := [2,5,10,14,21,22,27]
private noncomputable def box942 : List (Fin 29) := [2,5,12,14,17,22,28]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(145,box15),(1421,box924),(899,box870),(29,box925),(290,box926),(377,box772),(232,box927),(609,box928),(58,box929),(87,box930),(29,box931),(87,box932),(58,box933),(203,box934),(29,box935),(406,box936),(261,box937),(29,box938),(319,box939),(58,box940),(203,box941),(58,box942)] [] 1421
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box943 : List (Fin 29) := [3,8,11,12,16,18,22]
private noncomputable def pos148 := box943 :: pos146
private noncomputable def neg148 := box943 :: neg137
private noncomputable def mask148 := fullMask 1 box943 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box943 ||| a) eq146
private noncomputable def box944 : List (Fin 29) := [2,5,10,15,17,24,27]
private noncomputable def box945 : List (Fin 29) := [2,5,9,15,20,24,26]
private noncomputable def box946 : List (Fin 29) := [2,6,9,14,21,23,26]
private noncomputable def box947 : List (Fin 29) := [5,6,10,15,17,23,24]
private noncomputable def box948 : List (Fin 29) := [1,6,9,17,21,23,27]
private noncomputable def box949 : List (Fin 29) := [2,5,10,15,20,23,26]
private noncomputable def box950 : List (Fin 29) := [1,6,13,14,20,23,27]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(58,box14),(203,box870),(203,box943),(58,box944),(58,box945),(29,box946),(29,box947),(116,box948),(58,box949),(29,box950)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box951 : List (Fin 29) := [1,6,10,13,16,22,26]
private noncomputable def pos150 := box951 :: pos148
private noncomputable def neg150 := box951 :: neg137
private noncomputable def mask150 := fullMask 1 box951 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box951 ||| a) eq148
private noncomputable def box952 : List (Fin 29) := [2,7,12,17,20,21,24]
private noncomputable def box953 : List (Fin 29) := [2,7,9,15,18,21,27]
private noncomputable def box954 : List (Fin 29) := [3,5,12,15,19,23,24]
private noncomputable def box955 : List (Fin 29) := [3,5,9,14,18,21,27]
private noncomputable def box956 : List (Fin 29) := [4,8,9,11,17,20,27]
private noncomputable def box957 : List (Fin 29) := [4,9,11,14,18,19,24]
private noncomputable def box958 : List (Fin 29) := [3,8,11,14,18,21,24]
private noncomputable def box959 : List (Fin 29) := [2,5,12,16,19,23,25]
private noncomputable def box960 : List (Fin 29) := [2,5,11,12,17,23,28]
private noncomputable def box961 : List (Fin 29) := [4,7,9,12,17,23,25]
private noncomputable def box962 : List (Fin 29) := [2,4,8,12,20,24,28]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(58,box772),(203,box951),(58,box15),(87,box870),(29,box952),(87,box953),(58,box954),(29,box955),(29,box956),(29,box957),(58,box958),(29,box959),(29,box960),(29,box961),(29,box962)] [] 203
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box963 : List (Fin 29) := [1,2,8,14,16,26,28]
private noncomputable def pos152 := box963 :: pos150
private noncomputable def neg152 := box963 :: neg137
private noncomputable def mask152 := fullMask 1 box963 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box963 ||| a) eq150
private noncomputable def box964 : List (Fin 29) := [3,6,10,15,20,21,24]
private noncomputable def box965 : List (Fin 29) := [4,6,10,12,20,22,24]
private noncomputable def box966 : List (Fin 29) := [3,6,9,12,19,23,25]
private noncomputable def box967 : List (Fin 29) := [5,7,9,13,20,22,23]
private noncomputable def box968 : List (Fin 29) := [4,5,9,11,18,22,27]
private noncomputable def box969 : List (Fin 29) := [1,5,12,15,19,23,27]
private noncomputable def box970 : List (Fin 29) := [5,7,10,12,17,22,24]
private noncomputable def box971 : List (Fin 29) := [3,7,11,13,18,20,25]
private noncomputable def box972 : List (Fin 29) := [4,9,10,13,17,20,24]
private noncomputable def box973 : List (Fin 29) := [1,7,11,15,18,23,27]
private noncomputable def box974 : List (Fin 29) := [1,7,10,16,19,22,27]
private noncomputable def box975 : List (Fin 29) := [3,7,8,11,17,23,27]
private noncomputable def box976 : List (Fin 29) := [4,6,11,14,18,20,24]
private noncomputable def box977 : List (Fin 29) := [4,6,8,15,19,22,24]
private noncomputable def box978 : List (Fin 29) := [4,6,11,15,18,21,23]
private noncomputable def box979 : List (Fin 29) := [4,6,10,13,19,21,24]
private noncomputable def box980 : List (Fin 29) := [2,5,9,13,19,23,27]
private noncomputable def box981 : List (Fin 29) := [4,7,10,12,16,22,25]
private noncomputable def box982 : List (Fin 29) := [3,7,10,11,16,22,27]
private noncomputable def box983 : List (Fin 29) := [3,7,9,16,19,21,24]
private noncomputable def box984 : List (Fin 29) := [3,5,7,12,20,23,27]
private noncomputable def box985 : List (Fin 29) := [3,7,10,14,18,22,24]
private noncomputable def box986 : List (Fin 29) := [3,7,11,15,17,21,24]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(49010,box963),(23142,box14),(10672,box870),(7192,box964),(5742,box965),(22649,box966),(2581,box967),(12876,box968),(493,box969),(25868,box772),(5945,box970),(29,box971),(5829,box972),(7018,box973),(3161,box974),(9077,box975),(10498,box976),(899,box977),(696,box484),(5945,box978),(6061,box979),(10672,box980),(464,box981),(1972,box982),(5075,box983),(1247,box984),(174,box985),(12267,box986)] [] 59682
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box987 : List (Fin 29) := [1,8,14,16,17,23,25]
private noncomputable def box988 : List (Fin 29) := [2,7,13,16,18,22,23]
private noncomputable def box989 : List (Fin 29) := [3,5,9,12,17,23,26]
private noncomputable def box990 : List (Fin 29) := [3,5,11,12,17,20,27]
private noncomputable def box991 : List (Fin 29) := [2,7,10,15,18,21,25]
private noncomputable def box992 : List (Fin 29) := [2,5,9,10,19,23,28]
private noncomputable def box993 : List (Fin 29) := [4,6,7,11,16,21,28]
private noncomputable def box994 : List (Fin 29) := [1,5,7,15,19,24,28]
private noncomputable def box995 : List (Fin 29) := [1,6,11,15,20,21,27]
private noncomputable def box996 : List (Fin 29) := [1,4,13,15,19,23,27]
private noncomputable def box997 : List (Fin 29) := [2,5,9,16,17,22,27]
private noncomputable def box998 : List (Fin 29) := [4,8,9,12,17,21,24]
private noncomputable def box999 : List (Fin 29) := [2,9,11,14,18,21,24]
private noncomputable def box1000 : List (Fin 29) := [5,7,9,12,16,22,24]
private noncomputable def box1001 : List (Fin 29) := [5,7,9,11,17,22,24]
private noncomputable def box1002 : List (Fin 29) := [2,6,10,15,18,23,25]
private noncomputable def box1003 : List (Fin 29) := [1,6,10,16,19,22,27]
private noncomputable def box1004 : List (Fin 29) := [2,6,10,14,19,22,25]
private noncomputable def box1005 : List (Fin 29) := [3,6,10,14,16,22,25]
private noncomputable def box1006 : List (Fin 29) := [3,5,8,14,18,21,26]
private noncomputable def box1007 : List (Fin 29) := [1,6,8,14,20,24,27]
private noncomputable def box1008 : List (Fin 29) := [4,7,10,14,16,20,24]
private noncomputable def box1009 : List (Fin 29) := [4,6,9,14,16,18,27]
private noncomputable def box1010 : List (Fin 29) := [4,6,12,14,18,20,23]
private noncomputable def leaf154 : SignCertificate.Tree 29 := .leaf [(203,box987),(319,box988),(377,box989),(145,box990),(696,box14),(928,box15),(290,box991),(58,box992),(29,box993),(609,box994),(406,box870),(261,box995),(609,box996),(609,box997),(551,box998),(174,box999),(58,box1000),(145,box1001),(261,box1002),(29,box1003),(319,box1004),(551,box1005),(29,box1006),(319,box1007),(174,box1008),(58,box1009),(203,box1010)] [] 2030
private theorem checked154 : leaf154.checkCount tally 6 376740 mask152 pos152 neg137 := by decide +kernel
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf154 thresholdOK eq152 checked154
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 neg137 := SignCertificate.splitExcludes box963 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 neg137 := SignCertificate.splitExcludes box951 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 neg137 := SignCertificate.splitExcludes box943 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 neg137 := SignCertificate.splitExcludes box924 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos142 neg137 := SignCertificate.splitExcludes box908 (by decide) ok146 ok145
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 neg137 := SignCertificate.splitExcludes box899 (by decide) ok144 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 neg137 := SignCertificate.splitExcludes box886 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.splitExcludes box871 (by decide) ok140 ok139
private noncomputable def box1011 : List (Fin 29) := [2,4,6,11,13,24,27]
private noncomputable def pos155 := box1011 :: pos137
private noncomputable def neg155 := box1011 :: neg118
private noncomputable def mask155 := fullMask 1 box1011 ||| mask137
private theorem eq155 : fullUnion 1 pos155 = mask155 := congrArg (fun a => fullMask 1 box1011 ||| a) eq137
private noncomputable def box1012 : List (Fin 29) := [5,8,12,15,17,20,23]
private noncomputable def box1013 : List (Fin 29) := [5,8,12,14,17,21,23]
private noncomputable def box1014 : List (Fin 29) := [1,7,10,16,19,22,28]
private noncomputable def box1015 : List (Fin 29) := [1,7,9,16,19,23,28]
private noncomputable def box1016 : List (Fin 29) := [3,7,10,15,19,21,25]
private noncomputable def box1017 : List (Fin 29) := [3,8,10,15,18,21,25]
private noncomputable def box1018 : List (Fin 29) := [3,8,9,15,19,20,26]
private noncomputable def box1019 : List (Fin 29) := [3,7,9,13,18,22,26]
private noncomputable def box1020 : List (Fin 29) := [3,9,11,14,16,22,25]
private noncomputable def box1021 : List (Fin 29) := [3,8,9,14,16,23,26]
private noncomputable def box1022 : List (Fin 29) := [5,10,12,16,17,19,23]
private noncomputable def box1023 : List (Fin 29) := [5,9,14,15,17,19,23]
private noncomputable def box1024 : List (Fin 29) := [5,8,14,16,18,19,23]
private noncomputable def box1025 : List (Fin 29) := [3,8,10,17,19,20,25]
private noncomputable def leaf156 : SignCertificate.Tree 29 := .leaf [(435,box15),(1624,box1011),(667,box14),(957,box772),(87,box1012),(348,box1013),(261,box1014),(928,box1015),(58,box1016),(551,box1017),(116,box1018),(377,box1019),(29,box1020),(29,box1021),(58,box1022),(145,box1023),(29,box1024),(29,box1025)] [] 1624
private theorem checked156 : leaf156.checkCount tally 6 376740 mask137 pos137 neg155 := by decide +kernel
private theorem ok156 : SignCertificate.Excludes 28 6 pos137 neg155 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf156 thresholdOK eq137 checked156
private noncomputable def box1026 : List (Fin 29) := [1,6,8,12,16,21,26]
private noncomputable def pos157 := box1026 :: pos155
private noncomputable def neg157 := box1026 :: neg118
private noncomputable def mask157 := fullMask 1 box1026 ||| mask155
private theorem eq157 : fullUnion 1 pos157 = mask157 := congrArg (fun a => fullMask 1 box1026 ||| a) eq155
private noncomputable def box1027 : List (Fin 29) := [2,5,9,16,18,24,27]
private noncomputable def box1028 : List (Fin 29) := [2,4,13,15,19,23,27]
private noncomputable def box1029 : List (Fin 29) := [4,9,12,14,18,19,24]
private noncomputable def box1030 : List (Fin 29) := [3,7,11,15,18,23,24]
private noncomputable def box1031 : List (Fin 29) := [3,5,9,11,18,23,28]
private noncomputable def box1032 : List (Fin 29) := [3,6,10,13,19,24,25]
private noncomputable def box1033 : List (Fin 29) := [4,7,10,11,19,24,25]
private noncomputable def box1034 : List (Fin 29) := [2,5,10,13,17,24,28]
private noncomputable def box1035 : List (Fin 29) := [4,7,10,15,17,20,25]
private noncomputable def box1036 : List (Fin 29) := [2,5,10,14,18,24,27]
private noncomputable def box1037 : List (Fin 29) := [3,6,10,14,18,23,25]
private noncomputable def box1038 : List (Fin 29) := [3,7,10,14,17,23,25]
private noncomputable def box1039 : List (Fin 29) := [2,5,10,12,19,23,28]
private noncomputable def box1040 : List (Fin 29) := [4,7,9,14,19,23,24]
private noncomputable def box1041 : List (Fin 29) := [4,7,11,13,18,22,24]
private noncomputable def box1042 : List (Fin 29) := [2,4,11,15,19,22,28]
private noncomputable def leaf158 : SignCertificate.Tree 29 := .leaf [(232,box1027),(1769,box15),(4089,box1026),(1972,box772),(667,box1028),(116,box14),(986,box1029),(232,box1030),(203,box1031),(58,box1032),(116,box1033),(290,box1034),(116,box1035),(841,box1036),(580,box1037),(1015,box1038),(725,box1039),(435,box1040),(667,box1041),(870,box1042)] [] 3857
private theorem checked158 : leaf158.checkCount tally 6 376740 mask155 pos155 neg157 := by decide +kernel
private theorem ok158 : SignCertificate.Excludes 28 6 pos155 neg157 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf158 thresholdOK eq155 checked158
private noncomputable def box1043 : List (Fin 29) := [4,6,9,12,14,19,24]
private noncomputable def pos159 := box1043 :: pos157
private noncomputable def neg159 := box1043 :: neg118
private noncomputable def mask159 := fullMask 1 box1043 ||| mask157
private theorem eq159 : fullUnion 1 pos159 = mask159 := congrArg (fun a => fullMask 1 box1043 ||| a) eq157
private noncomputable def box1044 : List (Fin 29) := [2,5,11,16,17,23,27]
private noncomputable def box1045 : List (Fin 29) := [2,7,10,15,18,21,27]
private noncomputable def box1046 : List (Fin 29) := [1,7,11,16,18,23,27]
private noncomputable def box1047 : List (Fin 29) := [3,7,10,13,18,23,25]
private noncomputable def box1048 : List (Fin 29) := [2,7,12,16,20,21,25]
private noncomputable def box1049 : List (Fin 29) := [2,5,10,13,18,23,28]
private noncomputable def box1050 : List (Fin 29) := [2,8,10,14,16,23,27]
private noncomputable def leaf160 : SignCertificate.Tree 29 := .leaf [(174,box15),(203,box1043),(145,box772),(29,box1044),(58,box1045),(58,box1046),(29,box1047),(29,box14),(29,box1048),(29,box1049),(29,box100),(29,box1050)] [] 203
private theorem checked160 : leaf160.checkCount tally 6 376740 mask157 pos157 neg159 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 28 6 pos157 neg159 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf160 thresholdOK eq157 checked160
private noncomputable def box1051 : List (Fin 29) := [1,4,11,15,19,22,25]
private noncomputable def pos161 := box1051 :: pos159
private noncomputable def neg161 := box1051 :: neg118
private noncomputable def mask161 : Nat := unionDigits% 29 1 1 mask129 [2,5,12,14,16,18,21] [1,2,9,13,18,21,27] [1,7,10,14,18,19,23] [0,4,7,13,19,25,28] [2,4,6,11,13,24,27] [1,6,8,12,16,21,26] [4,6,9,12,14,19,24] [1,4,11,15,19,22,25]
private theorem cached161 : fullMask 1 box1051 ||| mask159 = mask161 := by decide +kernel
private theorem eq161 : fullUnion 1 pos161 = mask161 := (congrArg (fun a => fullMask 1 box1051 ||| a) eq159).trans cached161
private noncomputable def box1052 : List (Fin 29) := [2,6,9,14,17,23,27]
private noncomputable def box1053 : List (Fin 29) := [2,6,8,14,16,24,28]
private noncomputable def box1054 : List (Fin 29) := [5,7,10,14,17,21,24]
private noncomputable def box1055 : List (Fin 29) := [2,5,9,15,18,23,27]
private noncomputable def box1056 : List (Fin 29) := [5,6,9,13,15,21,27]
private noncomputable def box1057 : List (Fin 29) := [3,7,10,13,16,20,27]
private noncomputable def box1058 : List (Fin 29) := [3,6,9,12,18,21,27]
private noncomputable def box1059 : List (Fin 29) := [2,6,9,15,18,20,28]
private noncomputable def box1060 : List (Fin 29) := [5,7,10,13,17,22,24]
private noncomputable def box1061 : List (Fin 29) := [2,7,13,16,18,23,24]
private noncomputable def box1062 : List (Fin 29) := [5,7,8,16,18,23,24]
private noncomputable def leaf162 : SignCertificate.Tree 29 := .leaf [(58,box14),(145,box15),(203,box1051),(87,box1052),(29,box1053),(87,box1054),(29,box1055),(29,box1056),(29,box1057),(29,box1058),(29,box1059),(29,box1060),(29,box1061),(29,box1062)] [] 203
private theorem checked162 : leaf162.checkCount tally 6 376740 mask159 pos159 neg161 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 28 6 pos159 neg161 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf162 thresholdOK eq159 checked162
private noncomputable def box1063 : List (Fin 29) := [4,7,9,14,16,19,24]
private noncomputable def pos163 := box1063 :: pos161
private noncomputable def neg163 := box1063 :: neg118
private noncomputable def mask163 := fullMask 1 box1063 ||| mask161
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box1063 ||| a) eq161
private noncomputable def box1064 : List (Fin 29) := [2,6,11,12,17,22,27]
private noncomputable def box1065 : List (Fin 29) := [2,5,10,12,18,23,27]
private noncomputable def box1066 : List (Fin 29) := [3,8,10,13,15,23,25]
private noncomputable def box1067 : List (Fin 29) := [2,6,11,13,20,23,25]
private noncomputable def box1068 : List (Fin 29) := [1,6,13,15,17,21,28]
private noncomputable def box1069 : List (Fin 29) := [2,6,13,15,18,22,25]
private noncomputable def box1070 : List (Fin 29) := [1,6,8,16,21,23,27]
private noncomputable def box1071 : List (Fin 29) := [1,4,13,17,19,23,27]
private noncomputable def box1072 : List (Fin 29) := [3,6,10,12,18,23,25]
private noncomputable def box1073 : List (Fin 29) := [3,6,7,13,17,23,27]
private noncomputable def box1074 : List (Fin 29) := [2,6,9,14,17,22,27]
private noncomputable def box1075 : List (Fin 29) := [2,7,11,13,15,22,27]
private noncomputable def box1076 : List (Fin 29) := [1,5,8,13,21,24,28]
private noncomputable def box1077 : List (Fin 29) := [1,6,10,13,20,24,27]
private noncomputable def box1078 : List (Fin 29) := [2,6,10,15,21,22,25]
private noncomputable def box1079 : List (Fin 29) := [1,4,8,17,21,23,28]
private noncomputable def box1080 : List (Fin 29) := [1,5,10,12,22,23,28]
private noncomputable def box1081 : List (Fin 29) := [2,6,8,12,19,23,27]
private noncomputable def leaf164 : SignCertificate.Tree 29 := .leaf [(725,box772),(145,box1064),(609,box1065),(1276,box1063),(348,box14),(1073,box15),(87,box1066),(116,box1067),(232,box1068),(232,box1069),(145,box1070),(116,box1071),(232,box1072),(29,box1073),(145,box1074),(116,box1075),(58,box1076),(87,box1077),(29,box1078),(29,box1079),(29,box1080),(29,box1081)] [] 1421
private theorem checked164 : leaf164.checkCount tally 6 376740 mask161 pos161 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 28 6 pos161 neg163 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf164 thresholdOK eq161 checked164
private noncomputable def box1082 : List (Fin 29) := [1,8,9,11,16,24,28]
private noncomputable def box1083 : List (Fin 29) := [1,7,16,18,19,21,24]
private noncomputable def box1084 : List (Fin 29) := [1,7,14,16,17,23,25]
private noncomputable def box1085 : List (Fin 29) := [2,7,9,11,18,23,26]
private noncomputable def box1086 : List (Fin 29) := [2,7,9,12,15,20,28]
private noncomputable def box1087 : List (Fin 29) := [3,4,6,17,20,23,26]
private noncomputable def box1088 : List (Fin 29) := [0,10,14,15,18,22,27]
private noncomputable def box1089 : List (Fin 29) := [2,5,10,13,16,22,27]
private noncomputable def box1090 : List (Fin 29) := [1,4,11,16,21,22,27]
private noncomputable def box1091 : List (Fin 29) := [3,5,9,11,16,22,27]
private noncomputable def box1092 : List (Fin 29) := [3,5,11,15,16,22,25]
private noncomputable def box1093 : List (Fin 29) := [2,6,9,15,19,22,25]
private noncomputable def box1094 : List (Fin 29) := [3,4,8,12,17,21,28]
private noncomputable def box1095 : List (Fin 29) := [3,6,11,13,17,23,24]
private noncomputable def box1096 : List (Fin 29) := [6,7,13,14,16,19,23]
private noncomputable def box1097 : List (Fin 29) := [3,5,6,10,18,23,28]
private noncomputable def box1098 : List (Fin 29) := [3,6,7,10,14,24,28]
private noncomputable def box1099 : List (Fin 29) := [3,4,10,14,18,20,27]
private noncomputable def box1100 : List (Fin 29) := [1,4,8,16,20,24,27]
private noncomputable def box1101 : List (Fin 29) := [3,4,9,15,18,20,27]
private noncomputable def box1102 : List (Fin 29) := [1,4,7,14,20,24,28]
private noncomputable def leaf165 : SignCertificate.Tree 29 := .leaf [(17864,box1082),(1566,box1083),(13514,box1084),(45588,box1085),(5133,box1086),(3770,box1087),(65134,box14),(754,box1088),(31262,box1089),(3567,box1090),(5771,box1091),(19865,box1092),(32509,box1093),(48604,box772),(41731,box377),(44225,box1094),(4379,box1095),(10411,box1096),(8990,box1097),(12702,box1098),(13108,box1099),(10672,box1100),(7627,box1101),(25578,box1102)] [] 114492
private theorem checked165 : leaf165.checkCount tally 6 376740 mask163 pos163 neg118 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 28 6 pos163 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf165 thresholdOK eq163 checked165
private theorem ok163 : SignCertificate.Excludes 28 6 pos161 neg118 := SignCertificate.splitExcludes box1063 (by decide) ok165 ok164
private theorem ok161 : SignCertificate.Excludes 28 6 pos159 neg118 := SignCertificate.splitExcludes box1051 (by decide) ok163 ok162
private theorem ok159 : SignCertificate.Excludes 28 6 pos157 neg118 := SignCertificate.splitExcludes box1043 (by decide) ok161 ok160
private theorem ok157 : SignCertificate.Excludes 28 6 pos155 neg118 := SignCertificate.splitExcludes box1026 (by decide) ok159 ok158
private theorem ok155 : SignCertificate.Excludes 28 6 pos137 neg118 := SignCertificate.splitExcludes box1011 (by decide) ok157 ok156
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg118 := SignCertificate.splitExcludes box870 (by decide) ok155 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg118 := SignCertificate.splitExcludes box856 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg118 := SignCertificate.splitExcludes box838 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg118 := SignCertificate.splitExcludes box832 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg118 := SignCertificate.splitExcludes box824 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg118 := SignCertificate.splitExcludes box808 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg118 := SignCertificate.splitExcludes box795 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg118 := SignCertificate.splitExcludes box789 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg118 := SignCertificate.splitExcludes box783 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.splitExcludes box773 (by decide) ok121 ok120
private noncomputable def box1103 : List (Fin 29) := [1,8,10,12,16,18,22]
private noncomputable def pos166 := box1103 :: pos118
private noncomputable def neg166 := box1103 :: seedNeg
private noncomputable def mask166 := fullMask 1 box1103 ||| mask118
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box1103 ||| a) eq118
private noncomputable def box1104 : List (Fin 29) := [4,5,7,15,20,24,27]
private noncomputable def box1105 : List (Fin 29) := [4,6,7,14,21,23,27]
private noncomputable def box1106 : List (Fin 29) := [2,4,9,15,19,25,28]
private noncomputable def box1107 : List (Fin 29) := [2,4,15,17,18,25,27]
private noncomputable def box1108 : List (Fin 29) := [3,6,13,14,19,23,25]
private noncomputable def box1109 : List (Fin 29) := [2,6,7,13,21,25,28]
private noncomputable def box1110 : List (Fin 29) := [2,6,11,15,17,24,27]
private noncomputable def leaf167 : SignCertificate.Tree 29 := .leaf [(116,box15),(261,box1103),(116,box1104),(29,box1105),(87,box16),(29,box1106),(29,box1107),(87,box1108),(58,box1109),(29,box1110)] [] 203
private theorem checked167 : leaf167.checkCount tally 6 376740 mask118 pos118 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 28 6 pos118 neg166 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf167 thresholdOK eq118 checked167
private noncomputable def box1111 : List (Fin 29) := [1,4,7,15,18,22,25]
private noncomputable def pos168 := box1111 :: pos166
private noncomputable def neg168 := box1111 :: seedNeg
private noncomputable def mask168 := fullMask 1 box1111 ||| mask166
private theorem eq168 : fullUnion 1 pos168 = mask168 := congrArg (fun a => fullMask 1 box1111 ||| a) eq166
private noncomputable def box1112 : List (Fin 29) := [5,10,12,14,17,20,24]
private noncomputable def box1113 : List (Fin 29) := [2,6,9,14,17,24,28]
private noncomputable def box1114 : List (Fin 29) := [2,6,11,15,16,23,28]
private noncomputable def box1115 : List (Fin 29) := [3,6,10,14,16,21,28]
private noncomputable def box1116 : List (Fin 29) := [3,6,9,14,17,21,28]
private noncomputable def box1117 : List (Fin 29) := [5,9,11,14,17,21,24]
private noncomputable def box1118 : List (Fin 29) := [3,6,9,13,17,24,27]
private noncomputable def leaf169 : SignCertificate.Tree 29 := .leaf [(87,box15),(58,box1112),(348,box1111),(145,box14),(29,box1113),(29,box1114),(29,box1115),(29,box1116),(58,box1117),(58,box1118)] [(29,box772)] 203
private theorem checked169 : leaf169.checkCount tally 6 376740 mask166 pos166 neg168 := by decide +kernel
private theorem ok169 : SignCertificate.Excludes 28 6 pos166 neg168 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf169 thresholdOK eq166 checked169
private noncomputable def box1119 : List (Fin 29) := [1,2,9,13,16,23,27]
private noncomputable def pos170 := box1119 :: pos168
private noncomputable def neg170 := box1119 :: seedNeg
private noncomputable def mask170 := fullMask 1 box1119 ||| mask168
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1119 ||| a) eq168
private noncomputable def box1120 : List (Fin 29) := [5,6,12,16,19,21,24]
private noncomputable def box1121 : List (Fin 29) := [4,6,12,15,18,21,25]
private noncomputable def box1122 : List (Fin 29) := [4,7,10,14,18,22,25]
private noncomputable def box1123 : List (Fin 29) := [4,7,11,15,17,21,25]
private noncomputable def box1124 : List (Fin 29) := [5,8,12,15,17,20,24]
private noncomputable def box1125 : List (Fin 29) := [5,6,12,15,19,22,24]
private noncomputable def box1126 : List (Fin 29) := [3,7,10,15,17,19,28]
private noncomputable def leaf171 : SignCertificate.Tree 29 := .leaf [(174,box15),(203,box1119),(116,box1120),(29,box1121),(145,box1122),(29,box1123),(29,box1124),(29,box14),(58,box1125),(29,box1126)] [] 203
private theorem checked171 : leaf171.checkCount tally 6 376740 mask168 pos168 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 28 6 pos168 neg170 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf171 thresholdOK eq168 checked171
private noncomputable def box1127 : List (Fin 29) := [1,4,12,15,18,19,23]
private noncomputable def pos172 := box1127 :: pos170
private noncomputable def neg172 := box1127 :: seedNeg
private noncomputable def mask172 := fullMask 1 box1127 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box1127 ||| a) eq170
private noncomputable def box1128 : List (Fin 29) := [2,7,8,13,21,25,27]
private noncomputable def box1129 : List (Fin 29) := [4,5,9,14,17,23,27]
private noncomputable def box1130 : List (Fin 29) := [6,8,10,14,17,21,24]
private noncomputable def box1131 : List (Fin 29) := [5,9,10,13,16,22,25]
private noncomputable def box1132 : List (Fin 29) := [3,7,9,14,17,21,27]
private noncomputable def box1133 : List (Fin 29) := [6,7,10,14,16,22,25]
private noncomputable def box1134 : List (Fin 29) := [2,6,10,16,17,24,27]
private noncomputable def box1135 : List (Fin 29) := [2,7,11,13,17,24,27]
private noncomputable def box1136 : List (Fin 29) := [2,6,9,13,21,22,28]
private noncomputable def box1137 : List (Fin 29) := [4,6,9,14,16,22,27]
private noncomputable def leaf173 : SignCertificate.Tree 29 := .leaf [(145,box1128),(377,box15),(87,box1129),(522,box1127),(58,box1130),(58,box1131),(29,box1132),(203,box1133),(29,box16),(87,box1134),(29,box1135),(29,box1136),(29,box1137)] [] 406
private theorem checked173 : leaf173.checkCount tally 6 376740 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 28 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1138 : List (Fin 29) := [1,4,6,9,15,22,28]
private noncomputable def pos174 := box1138 :: pos172
private noncomputable def neg174 := box1138 :: seedNeg
private noncomputable def mask174 : Nat := unionDigits% 29 1 1 seedMask [0,5,9,11,15,25,28] [1,5,9,12,15,22,25] [0,5,15,17,20,22,25] [1,8,10,12,16,18,22] [1,4,7,15,18,22,25] [1,2,9,13,16,23,27] [1,4,12,15,18,19,23] [1,4,6,9,15,22,28]
private theorem cached174 : fullMask 1 box1138 ||| mask172 = mask174 := by decide +kernel
private theorem eq174 : fullUnion 1 pos174 = mask174 := (congrArg (fun a => fullMask 1 box1138 ||| a) eq172).trans cached174
private noncomputable def box1139 : List (Fin 29) := [3,5,12,16,20,23,25]
private noncomputable def box1140 : List (Fin 29) := [3,5,11,16,20,24,25]
private noncomputable def box1141 : List (Fin 29) := [5,8,12,14,17,20,24]
private noncomputable def box1142 : List (Fin 29) := [2,5,11,14,18,25,27]
private noncomputable def box1143 : List (Fin 29) := [2,6,8,16,19,24,27]
private noncomputable def box1144 : List (Fin 29) := [3,8,10,14,19,22,25]
private noncomputable def box1145 : List (Fin 29) := [3,8,11,16,19,20,25]
private noncomputable def box1146 : List (Fin 29) := [2,7,11,18,19,24,25]
private noncomputable def box1147 : List (Fin 29) := [3,7,10,14,17,20,27]
private noncomputable def leaf175 : SignCertificate.Tree 29 := .leaf [(232,box1138),(87,box16),(145,box14),(29,box1139),(29,box1140),(29,box1141),(29,box1142),(58,box1143),(29,box1144),(87,box1145),(29,box1146),(58,box1135),(29,box1147)] [(29,box17)] 203
private theorem checked175 : leaf175.checkCount tally 6 376740 mask172 pos172 neg174 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 28 6 pos172 neg174 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf175 thresholdOK eq172 checked175
private noncomputable def box1148 : List (Fin 29) := [1,6,10,14,17,21,24]
private noncomputable def pos176 := box1148 :: pos174
private noncomputable def neg176 := box1148 :: seedNeg
private noncomputable def mask176 := fullMask 1 box1148 ||| mask174
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box1148 ||| a) eq174
private noncomputable def box1149 : List (Fin 29) := [4,9,14,15,16,19,25]
private noncomputable def box1150 : List (Fin 29) := [4,5,9,13,17,23,27]
private noncomputable def box1151 : List (Fin 29) := [2,5,11,16,18,23,27]
private noncomputable def box1152 : List (Fin 29) := [5,7,9,13,16,20,27]
private noncomputable def box1153 : List (Fin 29) := [4,7,11,13,16,23,25]
private noncomputable def box1154 : List (Fin 29) := [4,7,8,13,16,23,27]
private noncomputable def box1155 : List (Fin 29) := [4,7,13,15,19,22,23]
private noncomputable def box1156 : List (Fin 29) := [3,5,9,16,19,21,27]
private noncomputable def box1157 : List (Fin 29) := [2,5,9,16,19,22,28]
private noncomputable def leaf177 : SignCertificate.Tree 29 := .leaf [(377,box15),(87,box1149),(696,box1148),(232,box1150),(87,box1151),(29,box14),(29,box1152),(29,box1153),(29,box1154),(29,box1155),(29,box1156),(29,box1157)] [] 406
private theorem checked177 : leaf177.checkCount tally 6 376740 mask174 pos174 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 28 6 pos174 neg176 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf177 thresholdOK eq174 checked177
private noncomputable def box1158 : List (Fin 29) := [4,6,7,9,15,19,22]
private noncomputable def pos178 := box1158 :: pos176
private noncomputable def neg178 := box1158 :: seedNeg
private noncomputable def mask178 := fullMask 1 box1158 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box1158 ||| a) eq176
private noncomputable def box1159 : List (Fin 29) := [2,5,13,17,22,24,25]
private noncomputable def box1160 : List (Fin 29) := [1,8,10,15,18,24,28]
private noncomputable def box1161 : List (Fin 29) := [1,9,15,16,17,24,27]
private noncomputable def box1162 : List (Fin 29) := [2,11,14,16,18,21,25]
private noncomputable def box1163 : List (Fin 29) := [2,5,12,15,17,24,27]
private noncomputable def box1164 : List (Fin 29) := [2,5,10,15,18,24,27]
private noncomputable def box1165 : List (Fin 29) := [1,11,14,16,23,24,25]
private noncomputable def box1166 : List (Fin 29) := [1,5,14,15,21,23,28]
private noncomputable def box1167 : List (Fin 29) := [2,10,13,16,17,23,25]
private noncomputable def box1168 : List (Fin 29) := [3,5,10,16,20,24,25]
private noncomputable def box1169 : List (Fin 29) := [3,8,13,14,18,20,25]
private noncomputable def leaf179 : SignCertificate.Tree 29 := .leaf [(1392,box15),(667,box1159),(1624,box1158),(29,box1160),(87,box1161),(174,box1162),(1044,box14),(348,box1163),(174,box1164),(290,box1165),(203,box1166),(203,box16),(261,box1167),(29,box1168),(203,box1169)] [] 1624
private theorem checked179 : leaf179.checkCount tally 6 376740 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 28 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1170 : List (Fin 29) := [2,5,8,12,16,22,23]
private noncomputable def pos180 := box1170 :: pos178
private noncomputable def neg180 := box1170 :: seedNeg
private noncomputable def mask180 := fullMask 1 box1170 ||| mask178
private theorem eq180 : fullUnion 1 pos180 = mask180 := congrArg (fun a => fullMask 1 box1170 ||| a) eq178
private noncomputable def box1171 : List (Fin 29) := [1,6,10,17,21,24,27]
private noncomputable def box1172 : List (Fin 29) := [4,7,9,14,17,19,27]
private noncomputable def box1173 : List (Fin 29) := [4,7,13,15,18,19,25]
private noncomputable def box1174 : List (Fin 29) := [1,6,11,14,19,24,28]
private noncomputable def box1175 : List (Fin 29) := [1,4,14,17,21,25,27]
private noncomputable def box1176 : List (Fin 29) := [1,6,13,17,18,25,27]
private noncomputable def box1177 : List (Fin 29) := [1,7,10,16,20,24,27]
private noncomputable def box1178 : List (Fin 29) := [4,7,10,13,15,21,27]
private noncomputable def box1179 : List (Fin 29) := [4,6,10,15,19,21,25]
private noncomputable def box1180 : List (Fin 29) := [3,7,14,15,18,20,25]
private noncomputable def leaf181 : SignCertificate.Tree 29 := .leaf [(58,box1171),(145,box15),(232,box1170),(29,box1172),(87,box1173),(58,box14),(58,box1174),(29,box1175),(29,box1176),(29,box1177),(29,box1178),(29,box1179),(29,box1180)] [] 203
private theorem checked181 : leaf181.checkCount tally 6 376740 mask178 pos178 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 28 6 pos178 neg180 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf181 thresholdOK eq178 checked181
private noncomputable def box1181 : List (Fin 29) := [3,5,7,13,15,19,23]
private noncomputable def pos182 := box1181 :: pos180
private noncomputable def neg182 := box1181 :: seedNeg
private noncomputable def mask182 := fullMask 1 box1181 ||| mask180
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1181 ||| a) eq180
private noncomputable def box1182 : List (Fin 29) := [1,6,10,18,22,23,27]
private noncomputable def box1183 : List (Fin 29) := [1,6,11,14,18,25,28]
private noncomputable def box1184 : List (Fin 29) := [1,6,11,14,21,25,27]
private noncomputable def box1185 : List (Fin 29) := [2,9,12,16,18,22,25]
private noncomputable def box1186 : List (Fin 29) := [2,9,11,14,16,22,27]
private noncomputable def box1187 : List (Fin 29) := [2,4,9,17,19,25,27]
private noncomputable def box1188 : List (Fin 29) := [2,6,10,16,17,21,28]
private noncomputable def box1189 : List (Fin 29) := [2,6,10,17,22,24,25]
private noncomputable def box1190 : List (Fin 29) := [1,6,8,16,21,24,28]
private noncomputable def box1191 : List (Fin 29) := [1,8,9,16,18,24,28]
private noncomputable def box1192 : List (Fin 29) := [1,6,11,17,21,23,27]
private noncomputable def box1193 : List (Fin 29) := [1,8,9,17,20,24,27]
private noncomputable def leaf183 : SignCertificate.Tree 29 := .leaf [(696,box1181),(29,box1182),(29,box1183),(58,box1184),(348,box15),(174,box1185),(319,box14),(116,box1186),(116,box626),(58,box1187),(87,box1188),(174,box1189),(87,box1190),(58,box1191),(58,box1192),(116,box1193)] [] 609
private theorem checked183 : leaf183.checkCount tally 6 376740 mask180 pos180 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 28 6 pos180 neg182 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf183 thresholdOK eq180 checked183
private noncomputable def box1194 : List (Fin 29) := [2,4,6,9,17,24,25]
private noncomputable def pos184 := box1194 :: pos182
private noncomputable def neg184 := box1194 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1194 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1194 ||| a) eq182
private noncomputable def box1195 : List (Fin 29) := [1,6,10,16,19,23,28]
private noncomputable def box1196 : List (Fin 29) := [3,9,10,15,16,19,27]
private noncomputable def box1197 : List (Fin 29) := [5,8,12,14,19,20,23]
private noncomputable def box1198 : List (Fin 29) := [5,10,12,14,20,21,22]
private noncomputable def box1199 : List (Fin 29) := [4,11,13,14,17,21,23]
private noncomputable def box1200 : List (Fin 29) := [5,8,14,16,18,21,22]
private noncomputable def box1201 : List (Fin 29) := [1,7,11,15,19,22,28]
private noncomputable def box1202 : List (Fin 29) := [3,7,8,15,16,21,28]
private noncomputable def box1203 : List (Fin 29) := [3,5,7,15,19,22,28]
private noncomputable def box1204 : List (Fin 29) := [3,5,13,15,16,22,27]
private noncomputable def box1205 : List (Fin 29) := [1,8,11,15,19,23,27]
private noncomputable def box1206 : List (Fin 29) := [1,7,12,16,21,22,27]
private noncomputable def box1207 : List (Fin 29) := [1,7,14,16,18,23,27]
private noncomputable def leaf185 : SignCertificate.Tree 29 := .leaf [(145,box1195),(841,box15),(145,box1196),(1827,box1194),(493,box1197),(406,box1198),(145,box1199),(986,box14),(58,box1200),(522,box1201),(116,box1202),(203,box1203),(522,box1204),(319,box1205),(116,box1206),(725,box1207)] [] 1827
private theorem checked185 : leaf185.checkCount tally 6 376740 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 28 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1208 : List (Fin 29) := [1,2,6,13,20,24,27]
private noncomputable def pos186 := box1208 :: pos184
private noncomputable def neg186 := box1208 :: seedNeg
private noncomputable def mask186 := fullMask 1 box1208 ||| mask184
private theorem eq186 : fullUnion 1 pos186 = mask186 := congrArg (fun a => fullMask 1 box1208 ||| a) eq184
private noncomputable def box1209 : List (Fin 29) := [5,7,9,14,16,23,25]
private noncomputable def box1210 : List (Fin 29) := [4,8,11,15,17,19,25]
private noncomputable def box1211 : List (Fin 29) := [4,8,10,17,18,19,25]
private noncomputable def box1212 : List (Fin 29) := [4,7,11,16,19,22,23]
private noncomputable def box1213 : List (Fin 29) := [3,7,9,11,16,22,28]
private noncomputable def box1214 : List (Fin 29) := [5,9,12,15,18,19,23]
private noncomputable def box1215 : List (Fin 29) := [4,7,12,16,18,22,23]
private noncomputable def box1216 : List (Fin 29) := [4,5,8,15,16,22,28]
private noncomputable def box1217 : List (Fin 29) := [3,7,10,15,17,23,25]
private noncomputable def box1218 : List (Fin 29) := [3,9,10,14,17,22,25]
private noncomputable def box1219 : List (Fin 29) := [5,7,12,14,17,19,25]
private noncomputable def box1220 : List (Fin 29) := [5,8,10,14,17,19,25]
private noncomputable def leaf187 : SignCertificate.Tree 29 := .leaf [(116,box15),(29,box1209),(203,box1208),(29,box1210),(29,box1211),(29,box1212),(87,box14),(29,box1213),(29,box1214),(29,box1023),(58,box1215),(58,box1216),(29,box1217),(29,box1218),(29,box1219),(29,box1220)] [] 203
private theorem checked187 : leaf187.checkCount tally 6 376740 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 28 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1221 : List (Fin 29) := [4,6,9,12,14,17,22]
private noncomputable def pos188 := box1221 :: pos186
private noncomputable def neg188 := box1221 :: seedNeg
private noncomputable def mask188 := fullMask 1 box1221 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1221 ||| a) eq186
private noncomputable def box1222 : List (Fin 29) := [2,5,10,14,19,23,27]
private noncomputable def box1223 : List (Fin 29) := [1,6,8,18,21,25,27]
private noncomputable def box1224 : List (Fin 29) := [2,7,11,16,19,23,25]
private noncomputable def box1225 : List (Fin 29) := [2,5,13,17,20,24,25]
private noncomputable def box1226 : List (Fin 29) := [1,5,13,15,21,24,27]
private noncomputable def box1227 : List (Fin 29) := [1,11,13,16,20,24,25]
private noncomputable def box1228 : List (Fin 29) := [1,10,12,18,21,23,25]
private noncomputable def box1229 : List (Fin 29) := [1,3,16,17,21,24,28]
private noncomputable def box1230 : List (Fin 29) := [1,10,16,18,19,23,25]
private noncomputable def box1231 : List (Fin 29) := [2,7,10,17,19,24,25]
private noncomputable def leaf189 : SignCertificate.Tree 29 := .leaf [(290,box1222),(145,box1223),(870,box15),(1160,box1221),(406,box1224),(58,box1225),(522,box1226),(29,box1227),(58,box1228),(145,box1229),(58,box1230),(145,box14),(58,box914),(261,box1231)] [] 1015
private theorem checked189 : leaf189.checkCount tally 6 376740 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 28 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1232 : List (Fin 29) := [0,1,4,13,22,26,28]
private noncomputable def pos190 := box1232 :: pos188
private noncomputable def neg190 := box1232 :: seedNeg
private noncomputable def mask190 : Nat := unionDigits% 29 1 1 mask174 [1,6,10,14,17,21,24] [4,6,7,9,15,19,22] [2,5,8,12,16,22,23] [3,5,7,13,15,19,23] [2,4,6,9,17,24,25] [1,2,6,13,20,24,27] [4,6,9,12,14,17,22] [0,1,4,13,22,26,28]
private theorem cached190 : fullMask 1 box1232 ||| mask188 = mask190 := by decide +kernel
private theorem eq190 : fullUnion 1 pos190 = mask190 := (congrArg (fun a => fullMask 1 box1232 ||| a) eq188).trans cached190
private noncomputable def box1233 : List (Fin 29) := [2,7,9,14,19,21,27]
private noncomputable def box1234 : List (Fin 29) := [3,7,10,15,18,21,25]
private noncomputable def box1235 : List (Fin 29) := [2,5,10,12,20,24,27]
private noncomputable def box1236 : List (Fin 29) := [6,8,10,12,17,20,25]
private noncomputable def box1237 : List (Fin 29) := [5,9,12,14,16,19,24]
private noncomputable def box1238 : List (Fin 29) := [6,9,12,14,16,20,23]
private noncomputable def box1239 : List (Fin 29) := [2,8,9,12,17,24,27]
private noncomputable def box1240 : List (Fin 29) := [2,8,10,12,17,23,27]
private noncomputable def box1241 : List (Fin 29) := [2,7,12,15,18,23,25]
private noncomputable def box1242 : List (Fin 29) := [2,6,8,16,18,23,27]
private noncomputable def box1243 : List (Fin 29) := [3,9,11,16,18,20,24]
private noncomputable def box1244 : List (Fin 29) := [3,6,9,11,18,23,27]
private noncomputable def box1245 : List (Fin 29) := [2,6,11,16,17,21,27]
private noncomputable def box1246 : List (Fin 29) := [3,7,11,16,19,21,24]
private noncomputable def box1247 : List (Fin 29) := [5,6,9,12,16,21,27]
private noncomputable def box1248 : List (Fin 29) := [2,5,9,15,19,23,27]
private noncomputable def box1249 : List (Fin 29) := [5,8,10,14,17,20,24]
private noncomputable def box1250 : List (Fin 29) := [6,9,11,14,16,21,23]
private noncomputable def box1251 : List (Fin 29) := [5,8,11,12,17,20,25]
private noncomputable def box1252 : List (Fin 29) := [3,6,11,15,19,21,25]
private noncomputable def box1253 : List (Fin 29) := [2,7,11,15,17,20,27]
private noncomputable def leaf191 : SignCertificate.Tree 29 := .leaf [(13804,box1232),(2059,box1233),(4466,box1234),(58,box1235),(2262,box1236),(4002,box1237),(1624,box1238),(58,box1239),(1131,box1240),(2900,box1241),(2755,box1242),(841,box1243),(2842,box1244),(1334,box1245),(232,box1012),(2958,box1246),(58,box1247),(2088,box1248),(5887,box1249),(232,box1250),(1479,box1251),(2697,box1252),(1421,box1253)] [] 13804
private theorem checked191 : leaf191.checkCount tally 6 376740 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 28 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf191 thresholdOK eq188 checked191
private noncomputable def box1254 : List (Fin 29) := [1,4,8,12,15,19,28]
private noncomputable def pos192 := box1254 :: pos190
private noncomputable def neg192 := box1254 :: seedNeg
private noncomputable def mask192 := fullMask 1 box1254 ||| mask190
private theorem eq192 : fullUnion 1 pos192 = mask192 := congrArg (fun a => fullMask 1 box1254 ||| a) eq190
private noncomputable def box1255 : List (Fin 29) := [2,5,7,16,20,24,27]
private noncomputable def box1256 : List (Fin 29) := [2,9,11,14,18,23,25]
private noncomputable def box1257 : List (Fin 29) := [3,6,9,17,18,23,25]
private noncomputable def box1258 : List (Fin 29) := [3,7,9,15,18,22,25]
private noncomputable def box1259 : List (Fin 29) := [2,7,10,14,22,23,25]
private noncomputable def box1260 : List (Fin 29) := [2,10,11,16,17,22,25]
private noncomputable def box1261 : List (Fin 29) := [5,8,9,14,17,22,24]
private noncomputable def box1262 : List (Fin 29) := [3,6,10,11,16,24,27]
private noncomputable def box1263 : List (Fin 29) := [3,7,11,14,19,20,25]
private noncomputable def box1264 : List (Fin 29) := [3,6,11,16,19,22,24]
private noncomputable def box1265 : List (Fin 29) := [5,7,9,11,19,23,25]
private noncomputable def box1266 : List (Fin 29) := [2,6,9,13,20,22,27]
private noncomputable def box1267 : List (Fin 29) := [2,6,9,11,21,24,27]
private noncomputable def leaf193 : SignCertificate.Tree 29 := .leaf [(319,box1255),(812,box1254),(348,box14),(464,box16),(29,box1256),(116,box205),(174,box1257),(116,box1258),(29,box1244),(58,box1259),(116,box1260),(58,box1261),(174,box1262),(145,box1263),(58,box1264),(58,box1265),(87,box1266),(203,box1267)] [] 812
private theorem checked193 : leaf193.checkCount tally 6 376740 mask190 pos190 neg192 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 28 6 pos190 neg192 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf193 thresholdOK eq190 checked193
private noncomputable def box1268 : List (Fin 29) := [2,5,12,15,16,19,24]
private noncomputable def pos194 := box1268 :: pos192
private noncomputable def neg194 := box1268 :: seedNeg
private noncomputable def mask194 := fullMask 1 box1268 ||| mask192
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1268 ||| a) eq192
private noncomputable def box1269 : List (Fin 29) := [2,4,14,20,21,23,25]
private noncomputable def box1270 : List (Fin 29) := [7,10,12,14,17,19,22]
private noncomputable def box1271 : List (Fin 29) := [1,5,14,18,20,21,28]
private noncomputable def box1272 : List (Fin 29) := [4,6,10,13,17,23,25]
private noncomputable def box1273 : List (Fin 29) := [4,6,11,15,17,20,25]
private noncomputable def box1274 : List (Fin 29) := [1,7,9,14,19,23,28]
private noncomputable def box1275 : List (Fin 29) := [1,6,9,14,21,23,28]
private noncomputable def box1276 : List (Fin 29) := [1,8,13,17,18,21,27]
private noncomputable def box1277 : List (Fin 29) := [3,6,9,14,17,22,26]
private noncomputable def box1278 : List (Fin 29) := [1,7,10,16,21,22,27]
private noncomputable def box1279 : List (Fin 29) := [4,7,10,14,17,22,24]
private noncomputable def box1280 : List (Fin 29) := [1,9,11,14,18,23,27]
private noncomputable def box1281 : List (Fin 29) := [1,6,9,18,21,23,27]
private noncomputable def box1282 : List (Fin 29) := [3,7,11,13,18,21,25]
private noncomputable def box1283 : List (Fin 29) := [1,7,10,14,22,23,27]
private noncomputable def box1284 : List (Fin 29) := [5,6,10,13,17,22,25]
private noncomputable def box1285 : List (Fin 29) := [4,6,10,14,18,21,25]
private noncomputable def leaf195 : SignCertificate.Tree 29 := .leaf [(116,box1269),(29,box1270),(58,box1271),(2987,box15),(435,box1272),(116,box1273),(3335,box1268),(261,box1274),(145,box1275),(464,box1276),(464,box14),(464,box1277),(29,box1278),(1537,box195),(116,box1279),(261,box1046),(29,box1280),(1044,box1281),(58,box1282),(1160,box1283),(116,box1284),(1073,box1285)] [] 3451
private theorem checked195 : leaf195.checkCount tally 6 376740 mask192 pos192 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 28 6 pos192 neg194 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf195 thresholdOK eq192 checked195
private noncomputable def box1286 : List (Fin 29) := [1,3,8,19,20,22,24]
private noncomputable def pos196 := box1286 :: pos194
private noncomputable def neg196 := box1286 :: seedNeg
private noncomputable def mask196 := fullMask 1 box1286 ||| mask194
private theorem eq196 : fullUnion 1 pos196 = mask196 := congrArg (fun a => fullMask 1 box1286 ||| a) eq194
private noncomputable def box1287 : List (Fin 29) := [3,5,7,14,16,23,28]
private noncomputable def box1288 : List (Fin 29) := [2,7,9,12,17,23,27]
private noncomputable def box1289 : List (Fin 29) := [2,6,11,15,16,22,27]
private noncomputable def box1290 : List (Fin 29) := [1,6,9,15,17,25,28]
private noncomputable def box1291 : List (Fin 29) := [2,4,9,14,17,24,28]
private noncomputable def box1292 : List (Fin 29) := [2,6,9,13,17,21,28]
private noncomputable def box1293 : List (Fin 29) := [2,5,7,15,18,23,28]
private noncomputable def box1294 : List (Fin 29) := [4,7,11,13,15,18,27]
private noncomputable def box1295 : List (Fin 29) := [4,5,7,14,17,23,27]
private noncomputable def box1296 : List (Fin 29) := [4,5,11,15,17,23,25]
private noncomputable def box1297 : List (Fin 29) := [5,7,11,12,16,20,25]
private noncomputable def box1298 : List (Fin 29) := [5,7,10,15,16,19,25]
private noncomputable def box1299 : List (Fin 29) := [2,6,9,14,16,24,27]
private noncomputable def box1300 : List (Fin 29) := [4,6,9,12,15,22,27]
private noncomputable def box1301 : List (Fin 29) := [2,5,11,14,16,22,28]
private noncomputable def box1302 : List (Fin 29) := [2,6,11,13,16,23,27]
private noncomputable def box1303 : List (Fin 29) := [4,6,10,14,16,23,25]
private noncomputable def leaf197 : SignCertificate.Tree 29 := .leaf [(232,box15),(580,box14),(29,box1287),(638,box1286),(116,box1288),(29,box1289),(174,box1290),(58,box1291),(116,box1292),(116,box1293),(116,box1294),(203,box1295),(145,box1296),(58,box1297),(174,box1298),(232,box1299),(58,box1300),(87,box1301),(58,box1302),(145,box1303)] [] 812
private theorem checked197 : leaf197.checkCount tally 6 376740 mask194 pos194 neg196 := by decide +kernel
private theorem ok197 : SignCertificate.Excludes 28 6 pos194 neg196 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf197 thresholdOK eq194 checked197
private noncomputable def box1304 : List (Fin 29) := [2,5,7,9,16,23,27]
private noncomputable def pos198 := box1304 :: pos196
private noncomputable def neg198 := box1304 :: seedNeg
private noncomputable def mask198 := fullMask 1 box1304 ||| mask196
private theorem eq198 : fullUnion 1 pos198 = mask198 := congrArg (fun a => fullMask 1 box1304 ||| a) eq196
private noncomputable def box1305 : List (Fin 29) := [3,5,11,15,19,22,25]
private noncomputable def box1306 : List (Fin 29) := [1,10,14,16,19,22,25]
private noncomputable def box1307 : List (Fin 29) := [1,6,13,17,22,24,25]
private noncomputable def box1308 : List (Fin 29) := [1,6,14,17,19,21,27]
private noncomputable def box1309 : List (Fin 29) := [1,4,13,16,21,22,28]
private noncomputable def box1310 : List (Fin 29) := [4,8,12,14,17,19,24]
private noncomputable def box1311 : List (Fin 29) := [1,4,12,15,20,23,28]
private noncomputable def box1312 : List (Fin 29) := [1,4,10,15,20,24,28]
private noncomputable def box1313 : List (Fin 29) := [4,6,12,15,19,20,24]
private noncomputable def box1314 : List (Fin 29) := [1,4,11,15,19,24,28]
private noncomputable def box1315 : List (Fin 29) := [3,6,10,16,20,22,24]
private noncomputable def box1316 : List (Fin 29) := [3,7,10,14,17,21,25]
private noncomputable def box1317 : List (Fin 29) := [3,7,9,14,18,21,25]
private noncomputable def box1318 : List (Fin 29) := [4,6,11,14,17,20,25]
private noncomputable def box1319 : List (Fin 29) := [3,6,11,14,18,21,25]
private noncomputable def box1320 : List (Fin 29) := [1,6,10,15,19,22,28]
private noncomputable def box1321 : List (Fin 29) := [2,8,12,15,17,22,25]
private noncomputable def box1322 : List (Fin 29) := [4,8,14,15,18,20,22]
private noncomputable def leaf199 : SignCertificate.Tree 29 := .leaf [(290,box15),(319,box14),(29,box1074),(551,box1304),(58,box1305),(87,box1306),(174,box1307),(29,box1308),(29,box1309),(203,box1310),(58,box1311),(58,box1312),(58,box1313),(87,box1314),(29,box1315),(29,box1316),(29,box1317),(29,box1318),(174,box1319),(87,box1320),(29,box1321),(87,box1322)] [] 609
private theorem checked199 : leaf199.checkCount tally 6 376740 mask196 pos196 neg198 := by decide +kernel
private theorem ok199 : SignCertificate.Excludes 28 6 pos196 neg198 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf199 thresholdOK eq196 checked199
private noncomputable def box1323 : List (Fin 29) := [3,7,8,15,17,21,22]
private noncomputable def pos200 := box1323 :: pos198
private noncomputable def neg200 := box1323 :: seedNeg
private noncomputable def mask200 := fullMask 1 box1323 ||| mask198
private theorem eq200 : fullUnion 1 pos200 = mask200 := congrArg (fun a => fullMask 1 box1323 ||| a) eq198
private noncomputable def box1324 : List (Fin 29) := [1,5,7,17,19,24,28]
private noncomputable def box1325 : List (Fin 29) := [0,4,11,16,23,25,28]
private noncomputable def box1326 : List (Fin 29) := [4,5,9,14,19,21,25]
private noncomputable def box1327 : List (Fin 29) := [4,7,9,13,16,20,25]
private noncomputable def box1328 : List (Fin 29) := [2,6,10,11,17,22,28]
private noncomputable def box1329 : List (Fin 29) := [2,4,6,14,19,25,28]
private noncomputable def box1330 : List (Fin 29) := [2,5,6,13,20,24,28]
private noncomputable def box1331 : List (Fin 29) := [2,5,11,15,19,24,25]
private noncomputable def box1332 : List (Fin 29) := [1,5,11,14,19,24,27]
private noncomputable def box1333 : List (Fin 29) := [1,4,10,16,18,24,28]
private noncomputable def box1334 : List (Fin 29) := [4,6,9,15,17,23,24]
private noncomputable def box1335 : List (Fin 29) := [1,5,12,16,18,23,27]
private noncomputable def box1336 : List (Fin 29) := [2,6,9,15,20,23,25]
private noncomputable def box1337 : List (Fin 29) := [4,5,10,12,16,23,26]
private noncomputable def box1338 : List (Fin 29) := [2,6,9,14,22,23,25]
private noncomputable def box1339 : List (Fin 29) := [2,5,9,13,17,22,28]
private noncomputable def box1340 : List (Fin 29) := [2,4,9,12,19,23,28]
private noncomputable def box1341 : List (Fin 29) := [2,6,10,15,19,23,25]
private noncomputable def box1342 : List (Fin 29) := [4,6,12,14,16,22,24]
private noncomputable def box1343 : List (Fin 29) := [4,7,11,12,16,22,24]
private noncomputable def box1344 : List (Fin 29) := [2,5,7,14,17,24,28]
private noncomputable def box1345 : List (Fin 29) := [4,6,10,13,17,20,25]
private noncomputable def leaf201 : SignCertificate.Tree 29 := .leaf [(2929,box1324),(232,box1325),(52519,box14),(3074,box16),(986,box1326),(55825,box1323),(41934,box1327),(58,box1328),(9048,box1329),(4321,box1330),(4002,box1331),(49590,box1332),(52171,box15),(20735,box1333),(10933,box1334),(34742,box1335),(6177,box1336),(232,box1337),(11165,box1338),(2755,box1339),(10382,box1340),(31059,box1341),(8178,box1342),(23664,box1074),(1943,box1343),(5365,box1344),(3393,box1345)] [] 107996
private theorem checked201 : leaf201.checkCount tally 6 376740 mask198 pos198 neg200 := by decide +kernel
private theorem ok201 : SignCertificate.Excludes 28 6 pos198 neg200 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf201 thresholdOK eq198 checked201
private noncomputable def box1346 : List (Fin 29) := [1,8,13,17,20,22,24]
private noncomputable def box1347 : List (Fin 29) := [1,8,12,17,18,22,25]
private noncomputable def box1348 : List (Fin 29) := [2,7,14,17,18,20,24]
private noncomputable def box1349 : List (Fin 29) := [2,4,6,16,20,22,28]
private noncomputable def box1350 : List (Fin 29) := [0,6,13,16,20,24,27]
private noncomputable def box1351 : List (Fin 29) := [0,6,14,15,21,24,27]
private noncomputable def box1352 : List (Fin 29) := [2,3,12,14,19,23,27]
private noncomputable def box1353 : List (Fin 29) := [2,3,11,14,19,24,27]
private noncomputable def box1354 : List (Fin 29) := [5,7,10,14,15,19,24]
private noncomputable def box1355 : List (Fin 29) := [4,5,10,16,17,23,24]
private noncomputable def box1356 : List (Fin 29) := [4,5,10,13,19,22,24]
private noncomputable def box1357 : List (Fin 29) := [4,5,10,14,18,22,24]
private noncomputable def box1358 : List (Fin 29) := [4,7,9,14,16,21,24]
private noncomputable def box1359 : List (Fin 29) := [4,7,9,12,15,21,25]
private noncomputable def box1360 : List (Fin 29) := [4,7,9,11,16,21,25]
private noncomputable def box1361 : List (Fin 29) := [3,6,7,13,17,21,27]
private noncomputable def box1362 : List (Fin 29) := [2,4,10,13,18,23,27]
private noncomputable def box1363 : List (Fin 29) := [2,6,9,13,17,23,26]
private noncomputable def box1364 : List (Fin 29) := [2,6,10,12,16,22,27]
private noncomputable def box1365 : List (Fin 29) := [2,6,9,16,19,22,25]
private noncomputable def box1366 : List (Fin 29) := [3,5,9,15,19,21,25]
private noncomputable def box1367 : List (Fin 29) := [1,6,13,16,19,23,25]
private noncomputable def box1368 : List (Fin 29) := [1,5,12,14,17,22,28]
private noncomputable def box1369 : List (Fin 29) := [1,5,11,16,18,22,27]
private noncomputable def box1370 : List (Fin 29) := [1,4,9,17,21,23,27]
private noncomputable def box1371 : List (Fin 29) := [1,5,9,15,17,23,28]
private noncomputable def leaf202 : SignCertificate.Tree 29 := .leaf [(667,box1346),(7888,box1347),(3654,box1348),(3364,box1349),(870,box1350),(3683,box1351),(17632,box15),(3103,box1352),(261,box1353),(9773,box1354),(261,box1355),(2436,box1356),(1218,box1357),(3364,box1358),(5191,box1359),(2494,box1360),(1711,box1361),(5597,box1362),(4002,box14),(4553,box1363),(4872,box1364),(783,box1365),(3480,box1366),(6351,box1367),(1131,box1368),(3828,box1369),(2262,box1370),(4060,box1371)] [] 26187
private theorem checked202 : leaf202.checkCount tally 6 376740 mask200 pos200 seedNeg := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 28 6 pos200 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf202 thresholdOK eq200 checked202
private theorem ok200 : SignCertificate.Excludes 28 6 pos198 seedNeg := SignCertificate.splitExcludes box1323 (by decide) ok202 ok201
private theorem ok198 : SignCertificate.Excludes 28 6 pos196 seedNeg := SignCertificate.splitExcludes box1304 (by decide) ok200 ok199
private theorem ok196 : SignCertificate.Excludes 28 6 pos194 seedNeg := SignCertificate.splitExcludes box1286 (by decide) ok198 ok197
private theorem ok194 : SignCertificate.Excludes 28 6 pos192 seedNeg := SignCertificate.splitExcludes box1268 (by decide) ok196 ok195
private theorem ok192 : SignCertificate.Excludes 28 6 pos190 seedNeg := SignCertificate.splitExcludes box1254 (by decide) ok194 ok193
private theorem ok190 : SignCertificate.Excludes 28 6 pos188 seedNeg := SignCertificate.splitExcludes box1232 (by decide) ok192 ok191
private theorem ok188 : SignCertificate.Excludes 28 6 pos186 seedNeg := SignCertificate.splitExcludes box1221 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 28 6 pos184 seedNeg := SignCertificate.splitExcludes box1208 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 28 6 pos182 seedNeg := SignCertificate.splitExcludes box1194 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 28 6 pos180 seedNeg := SignCertificate.splitExcludes box1181 (by decide) ok184 ok183
private theorem ok180 : SignCertificate.Excludes 28 6 pos178 seedNeg := SignCertificate.splitExcludes box1170 (by decide) ok182 ok181
private theorem ok178 : SignCertificate.Excludes 28 6 pos176 seedNeg := SignCertificate.splitExcludes box1158 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 28 6 pos174 seedNeg := SignCertificate.splitExcludes box1148 (by decide) ok178 ok177
private theorem ok174 : SignCertificate.Excludes 28 6 pos172 seedNeg := SignCertificate.splitExcludes box1138 (by decide) ok176 ok175
private theorem ok172 : SignCertificate.Excludes 28 6 pos170 seedNeg := SignCertificate.splitExcludes box1127 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 28 6 pos168 seedNeg := SignCertificate.splitExcludes box1119 (by decide) ok172 ok171
private theorem ok168 : SignCertificate.Excludes 28 6 pos166 seedNeg := SignCertificate.splitExcludes box1111 (by decide) ok170 ok169
private theorem ok166 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box1103 (by decide) ok168 ok167
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box772 (by decide) ok166 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box766 (by decide) ok118 ok117
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box17 (by decide) ok116 ok1

theorem region34 : SignCertificate.Excludes 28 6 [[0,8,12,15,19,23,24],[4,6,7,10,14,15,22],[2,4,7,9,16,22,25],[1,4,7,10,15,19,27],[2,6,9,12,15,18,24],[1,6,9,13,16,20,24],[0,4,12,14,18,20,28],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,10,12,13,18,21,26],[0,3,8,11,20,26,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
