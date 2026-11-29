import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,6,13,18,21,22,24]
private noncomputable def box1 : List (Fin 29) := [1,5,10,14,17,21,23]
private noncomputable def box2 : List (Fin 29) := [4,6,7,10,12,16,21]
private noncomputable def box3 : List (Fin 29) := [1,7,12,14,15,18,21]
private noncomputable def box4 : List (Fin 29) := [0,10,12,13,18,21,26]
private noncomputable def box5 : List (Fin 29) := [1,4,7,10,15,19,27]
private noncomputable def box6 : List (Fin 29) := [2,6,9,12,15,18,24]
private noncomputable def box7 : List (Fin 29) := [1,6,9,13,16,20,24]
private noncomputable def box8 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box9 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box10 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box11 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box12 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box13 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box14 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box15 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15]
private noncomputable def box16 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def box17 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box16,box17]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [1,6,9,13,16,20,24] [2,6,9,12,15,18,24] [1,4,7,10,15,19,27] [0,10,12,13,18,21,26] [1,7,12,14,15,18,21] [4,6,7,10,12,16,21] [1,5,10,14,17,21,23] [0,6,13,18,21,22,24]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box18 : List (Fin 29) := [0,10,12,16,20,22,25]
private noncomputable def pos0 := box18 :: seedPos
private noncomputable def neg0 := box18 :: seedNeg
private noncomputable def mask0 := fullMask 1 box18 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box18 ||| a) seedEq
private noncomputable def box19 : List (Fin 29) := [1,3,5,10,18,22,26]
private noncomputable def pos1 := box19 :: seedPos
private noncomputable def neg1 := box19 :: neg0
private noncomputable def mask1 := fullMask 1 box19 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box19 ||| a) seedEq
private noncomputable def box20 : List (Fin 29) := [5,9,12,15,17,21,24]
private noncomputable def box21 : List (Fin 29) := [7,8,12,13,16,19,27]
private noncomputable def box22 : List (Fin 29) := [5,9,12,13,15,19,28]
private noncomputable def box23 : List (Fin 29) := [2,9,14,15,16,21,28]
private noncomputable def box24 : List (Fin 29) := [2,7,8,15,17,24,28]
private noncomputable def box25 : List (Fin 29) := [5,6,8,14,17,21,28]
private noncomputable def box26 : List (Fin 29) := [6,8,12,13,17,21,25]
private noncomputable def box27 : List (Fin 29) := [5,7,9,14,16,20,28]
private noncomputable def box28 : List (Fin 29) := [8,9,12,14,16,20,25]
private noncomputable def box29 : List (Fin 29) := [2,6,9,14,17,24,28]
private noncomputable def box30 : List (Fin 29) := [6,8,13,15,18,19,25]
private noncomputable def box31 : List (Fin 29) := [4,7,12,14,16,19,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(957,box19),(377,box18),(232,box16),(319,box20),(29,box21),(29,box22),(87,box23),(87,box24),(29,box25),(87,box26),(29,box27),(58,box28),(87,box29),(87,box30),(29,box31)] [] 609
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box32 : List (Fin 29) := [0,4,6,14,17,25,28]
private noncomputable def pos3 := box32 :: pos1
private noncomputable def neg3 := box32 :: neg0
private noncomputable def mask3 := fullMask 1 box32 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box32 ||| a) eq1
private noncomputable def box33 : List (Fin 29) := [1,5,8,11,15,22,26]
private noncomputable def pos4 := box33 :: pos1
private noncomputable def neg4 := box33 :: neg3
private noncomputable def mask4 := fullMask 1 box33 ||| mask1
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box33 ||| a) eq1
private noncomputable def box34 : List (Fin 29) := [2,7,12,15,20,21,27]
private noncomputable def box35 : List (Fin 29) := [2,7,14,16,20,23,25]
private noncomputable def box36 : List (Fin 29) := [4,6,13,16,18,20,26]
private noncomputable def box37 : List (Fin 29) := [3,10,13,17,19,21,24]
private noncomputable def box38 : List (Fin 29) := [2,10,16,18,20,23,24]
private noncomputable def box39 : List (Fin 29) := [2,8,15,16,19,20,27]
private noncomputable def box40 : List (Fin 29) := [7,9,12,17,19,20,23]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(29,box34),(29,box35),(29,box16),(29,box36),(377,box32),(696,box33),(377,box37),(29,box38),(29,box39),(58,box40)] [] 406
private theorem checked5 : leaf5.checkCount tally 6 376740 mask1 pos1 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos1 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq1 checked5
private noncomputable def box41 : List (Fin 29) := [2,8,10,13,16,18,20]
private noncomputable def pos6 := box41 :: pos4
private noncomputable def neg6 := box41 :: neg3
private noncomputable def mask6 := fullMask 1 box41 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box41 ||| a) eq4
private noncomputable def box42 : List (Fin 29) := [1,6,12,16,22,24,27]
private noncomputable def box43 : List (Fin 29) := [5,6,9,12,20,23,26]
private noncomputable def box44 : List (Fin 29) := [4,7,9,12,19,23,26]
private noncomputable def box45 : List (Fin 29) := [5,7,9,12,18,23,26]
private noncomputable def box46 : List (Fin 29) := [4,5,9,12,19,24,27]
private noncomputable def box47 : List (Fin 29) := [4,7,11,15,20,22,24]
private noncomputable def box48 : List (Fin 29) := [5,7,10,15,19,23,24]
private noncomputable def box49 : List (Fin 29) := [1,7,12,15,22,24,27]
private noncomputable def box50 : List (Fin 29) := [3,7,8,12,22,23,27]
private noncomputable def box51 : List (Fin 29) := [3,5,10,12,20,24,27]
private noncomputable def box52 : List (Fin 29) := [4,7,11,12,21,23,25]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(29,box42),(203,box16),(783,box41),(319,box17),(551,box32),(29,box43),(87,box44),(29,box45),(29,box46),(29,box47),(29,box48),(319,box49),(58,box50),(174,box51),(58,box52)] [(145,box8),(58,box4)] 609
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box53 : List (Fin 29) := [3,7,9,11,13,18,23]
private noncomputable def pos8 := box53 :: pos6
private noncomputable def neg8 := box53 :: neg3
private noncomputable def mask8 := fullMask 1 box53 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box53 ||| a) eq6
private noncomputable def box54 : List (Fin 29) := [2,7,12,15,19,21,27]
private noncomputable def box55 : List (Fin 29) := [1,6,10,20,22,24,27]
private noncomputable def box56 : List (Fin 29) := [2,5,10,15,19,24,27]
private noncomputable def box57 : List (Fin 29) := [2,5,14,16,19,22,27]
private noncomputable def box58 : List (Fin 29) := [2,8,10,17,21,22,26]
private noncomputable def box59 : List (Fin 29) := [2,6,8,15,21,24,27]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(58,box54),(145,box32),(232,box53),(29,box55),(29,box56),(58,box57),(87,box17),(87,box18),(29,box58),(29,box59),(58,box16)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box60 : List (Fin 29) := [0,5,9,15,20,23,27]
private noncomputable def pos10 := box60 :: pos8
private noncomputable def neg10 := box60 :: neg3
private noncomputable def mask10 := fullMask 1 box60 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box60 ||| a) eq8
private noncomputable def box61 : List (Fin 29) := [2,7,11,12,16,21,24]
private noncomputable def pos11 := box61 :: pos8
private noncomputable def neg11 := box61 :: neg10
private noncomputable def mask11 := fullMask 1 box61 ||| mask8
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box61 ||| a) eq8
private noncomputable def box62 : List (Fin 29) := [3,8,10,13,19,22,26]
private noncomputable def box63 : List (Fin 29) := [1,9,14,17,19,22,27]
private noncomputable def box64 : List (Fin 29) := [3,10,14,16,18,19,26]
private noncomputable def box65 : List (Fin 29) := [3,8,10,17,18,22,25]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(203,box32),(232,box61),(145,box62),(29,box63),(203,box60),(29,box64),(29,box65)] [(29,box10)] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask8 pos8 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos8 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq8 checked12
private noncomputable def box66 : List (Fin 29) := [3,5,7,12,17,19,24]
private noncomputable def pos13 := box66 :: pos11
private noncomputable def neg13 := box66 :: neg10
private noncomputable def mask13 := fullMask 1 box66 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box66 ||| a) eq11
private noncomputable def box67 : List (Fin 29) := [2,9,10,15,21,22,26]
private noncomputable def box68 : List (Fin 29) := [2,8,13,14,18,21,27]
private noncomputable def box69 : List (Fin 29) := [2,9,11,16,18,22,26]
private noncomputable def box70 : List (Fin 29) := [2,9,12,14,16,23,27]
private noncomputable def box71 : List (Fin 29) := [2,11,13,14,18,22,26]
private noncomputable def box72 : List (Fin 29) := [2,8,11,14,15,23,28]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(87,box16),(232,box66),(145,box60),(87,box32),(116,box18),(29,box67),(29,box68),(58,box69),(29,box70),(29,box71),(29,box72)] [(29,box0)] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box73 : List (Fin 29) := [2,4,7,11,14,18,28]
private noncomputable def pos15 := box73 :: pos13
private noncomputable def neg15 := box73 :: neg10
private noncomputable def mask15 := fullMask 1 box73 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box73 ||| a) eq13
private noncomputable def box74 : List (Fin 29) := [6,7,12,14,19,21,24]
private noncomputable def box75 : List (Fin 29) := [1,10,16,18,19,24,25]
private noncomputable def box76 : List (Fin 29) := [1,8,13,16,19,24,26]
private noncomputable def box77 : List (Fin 29) := [3,6,13,17,19,20,26]
private noncomputable def box78 : List (Fin 29) := [1,6,12,18,21,24,26]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(29,box74),(203,box60),(348,box73),(29,box75),(174,box18),(29,box76),(58,box77),(87,box17),(29,box78)] [(145,box8)] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box79 : List (Fin 29) := [1,5,12,15,18,21,24]
private noncomputable def pos17 := box79 :: pos15
private noncomputable def neg17 := box79 :: neg10
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [1,3,5,10,18,22,26] [1,5,8,11,15,22,26] [2,8,10,13,16,18,20] [3,7,9,11,13,18,23] [2,7,11,12,16,21,24] [3,5,7,12,17,19,24] [2,4,7,11,14,18,28] [1,5,12,15,18,21,24]
private theorem cached17 : fullMask 1 box79 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box79 ||| a) eq15).trans cached17
private noncomputable def box80 : List (Fin 29) := [6,9,10,14,19,22,23]
private noncomputable def box81 : List (Fin 29) := [4,7,10,11,17,22,27]
private noncomputable def box82 : List (Fin 29) := [2,7,10,13,20,22,27]
private noncomputable def box83 : List (Fin 29) := [2,8,9,13,18,23,27]
private noncomputable def box84 : List (Fin 29) := [2,8,10,13,19,22,27]
private noncomputable def box85 : List (Fin 29) := [4,7,9,13,19,21,26]
private noncomputable def box86 : List (Fin 29) := [4,7,9,14,16,23,26]
private noncomputable def box87 : List (Fin 29) := [4,7,9,13,17,23,26]
private noncomputable def box88 : List (Fin 29) := [3,7,9,13,21,22,26]
private noncomputable def box89 : List (Fin 29) := [3,6,10,13,16,23,27]
private noncomputable def box90 : List (Fin 29) := [3,8,10,14,19,22,25]
private noncomputable def box91 : List (Fin 29) := [3,7,11,14,17,22,26]
private noncomputable def box92 : List (Fin 29) := [2,9,10,16,19,23,25]
private noncomputable def box93 : List (Fin 29) := [3,8,11,13,18,23,25]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(754,box16),(203,box80),(667,box32),(2117,box79),(319,box81),(232,box82),(116,box83),(261,box84),(87,box85),(116,box86),(232,box87),(29,box88),(58,box89),(435,box60),(232,box90),(203,box91),(116,box92),(145,box93)] [(435,box0)] 1421
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box94 : List (Fin 29) := [1,2,4,10,17,26,28]
private noncomputable def pos19 := box94 :: pos17
private noncomputable def neg19 := box94 :: neg10
private noncomputable def mask19 := fullMask 1 box94 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box94 ||| a) eq17
private noncomputable def box95 : List (Fin 29) := [7,8,12,13,18,20,24]
private noncomputable def box96 : List (Fin 29) := [5,9,11,15,16,21,24]
private noncomputable def box97 : List (Fin 29) := [6,8,11,14,16,22,24]
private noncomputable def box98 : List (Fin 29) := [5,8,12,16,18,19,24]
private noncomputable def box99 : List (Fin 29) := [3,7,13,14,19,21,25]
private noncomputable def box100 : List (Fin 29) := [3,6,11,13,17,21,27]
private noncomputable def box101 : List (Fin 29) := [3,8,11,13,19,22,25]
private noncomputable def box102 : List (Fin 29) := [3,7,12,14,18,22,25]
private noncomputable def box103 : List (Fin 29) := [5,7,12,16,18,22,23]
private noncomputable def box104 : List (Fin 29) := [5,8,11,13,19,21,24]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(203,box94),(29,box18),(29,box95),(174,box60),(29,box96),(58,box97),(58,box98),(87,box99),(29,box100),(29,box101),(58,box102),(29,box103),(29,box104)] [] 203
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box105 : List (Fin 29) := [4,7,9,13,16,18,22]
private noncomputable def pos21 := box105 :: pos19
private noncomputable def neg21 := box105 :: neg10
private noncomputable def mask21 := fullMask 1 box105 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box105 ||| a) eq19
private noncomputable def box106 : List (Fin 29) := [1,5,11,16,19,24,27]
private noncomputable def box107 : List (Fin 29) := [2,5,12,14,17,23,27]
private noncomputable def box108 : List (Fin 29) := [2,6,12,15,20,23,25]
private noncomputable def box109 : List (Fin 29) := [1,6,10,15,19,24,27]
private noncomputable def box110 : List (Fin 29) := [2,5,10,14,20,24,26]
private noncomputable def box111 : List (Fin 29) := [2,11,12,15,19,21,25]
private noncomputable def box112 : List (Fin 29) := [2,8,11,14,19,23,25]
private noncomputable def box113 : List (Fin 29) := [2,6,12,14,20,24,25]
private noncomputable def box114 : List (Fin 29) := [1,8,10,17,19,24,26]
private noncomputable def box115 : List (Fin 29) := [1,6,12,17,21,23,26]
private noncomputable def box116 : List (Fin 29) := [3,9,12,15,19,21,24]
private noncomputable def box117 : List (Fin 29) := [2,3,11,17,20,24,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(29,box106),(493,box16),(812,box105),(29,box107),(29,box108),(232,box109),(319,box32),(319,box60),(87,box110),(116,box111),(261,box112),(87,box113),(58,box114),(29,box17),(145,box115),(116,box116),(203,box117)] [] 812
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box118 : List (Fin 29) := [3,7,11,15,16,20,22]
private noncomputable def pos23 := box118 :: pos21
private noncomputable def neg23 := box118 :: neg10
private noncomputable def mask23 := fullMask 1 box118 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box118 ||| a) eq21
private noncomputable def box119 : List (Fin 29) := [3,7,9,12,17,23,26]
private noncomputable def box120 : List (Fin 29) := [2,9,10,14,19,21,26]
private noncomputable def box121 : List (Fin 29) := [2,5,10,14,18,24,26]
private noncomputable def box122 : List (Fin 29) := [2,6,10,14,18,21,27]
private noncomputable def box123 : List (Fin 29) := [2,8,12,14,18,21,26]
private noncomputable def box124 : List (Fin 29) := [1,7,10,12,18,23,28]
private noncomputable def box125 : List (Fin 29) := [1,8,10,13,19,23,27]
private noncomputable def box126 : List (Fin 29) := [1,6,9,12,18,24,28]
private noncomputable def box127 : List (Fin 29) := [1,5,10,12,19,24,28]
private noncomputable def box128 : List (Fin 29) := [4,8,10,12,19,21,25]
private noncomputable def box129 : List (Fin 29) := [2,5,9,13,19,25,26]
private noncomputable def box130 : List (Fin 29) := [2,8,11,13,19,23,25]
private noncomputable def box131 : List (Fin 29) := [1,4,11,17,19,24,27]
private noncomputable def box132 : List (Fin 29) := [2,4,9,17,19,24,26]
private noncomputable def box133 : List (Fin 29) := [1,8,9,12,21,24,27]
private noncomputable def box134 : List (Fin 29) := [2,5,10,13,21,23,26]
private noncomputable def box135 : List (Fin 29) := [2,5,8,12,22,23,27]
private noncomputable def box136 : List (Fin 29) := [2,5,8,13,18,24,27]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(4089,box17),(377,box18),(2552,box60),(11252,box32),(17284,box118),(986,box119),(348,box120),(2813,box121),(1943,box122),(1914,box123),(1189,box124),(6119,box125),(5075,box126),(754,box127),(2610,box128),(3422,box129),(609,box130),(1827,box131),(2581,box132),(3306,box133),(2117,box134),(609,box135),(1914,box136)] [] 18270
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box137 : List (Fin 29) := [1,5,7,11,14,24,28]
private noncomputable def pos25 := box137 :: pos23
private noncomputable def neg25 := box137 :: neg10
private noncomputable def mask25 := fullMask 1 box137 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box137 ||| a) eq23
private noncomputable def box138 : List (Fin 29) := [2,7,9,14,17,21,27]
private noncomputable def box139 : List (Fin 29) := [2,6,9,13,17,22,27]
private noncomputable def box140 : List (Fin 29) := [3,4,8,15,19,23,26]
private noncomputable def box141 : List (Fin 29) := [3,8,9,13,18,22,25]
private noncomputable def box142 : List (Fin 29) := [3,6,10,13,18,21,26]
private noncomputable def box143 : List (Fin 29) := [4,8,13,16,18,20,23]
private noncomputable def box144 : List (Fin 29) := [2,8,12,17,19,20,25]
private noncomputable def box145 : List (Fin 29) := [3,9,11,16,18,21,24]
private noncomputable def box146 : List (Fin 29) := [2,6,10,15,19,21,26]
private noncomputable def box147 : List (Fin 29) := [2,6,12,15,18,21,26]
private noncomputable def box148 : List (Fin 29) := [2,4,10,13,18,23,27]
private noncomputable def box149 : List (Fin 29) := [1,8,12,15,19,22,26]
private noncomputable def box150 : List (Fin 29) := [1,7,11,16,19,21,27]
private noncomputable def box151 : List (Fin 29) := [3,7,12,16,19,21,24]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(58,box138),(116,box139),(290,box137),(116,box32),(174,box18),(145,box140),(29,box141),(116,box142),(58,box143),(87,box144),(87,box145),(116,box60),(29,box146),(29,box147),(87,box148),(87,box149),(29,box150),(29,box151)] [] 406
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box152 : List (Fin 29) := [1,9,12,16,20,23,24]
private noncomputable def box153 : List (Fin 29) := [1,9,12,15,19,22,25]
private noncomputable def box154 : List (Fin 29) := [1,9,11,18,20,23,24]
private noncomputable def box155 : List (Fin 29) := [2,8,14,17,18,22,23]
private noncomputable def box156 : List (Fin 29) := [3,5,11,13,18,19,27]
private noncomputable def box157 : List (Fin 29) := [5,8,10,12,16,19,25]
private noncomputable def box158 : List (Fin 29) := [3,8,10,13,15,21,26]
private noncomputable def box159 : List (Fin 29) := [3,6,10,13,16,21,26]
private noncomputable def box160 : List (Fin 29) := [1,7,8,14,21,22,27]
private noncomputable def box161 : List (Fin 29) := [1,3,8,15,20,24,28]
private noncomputable def box162 : List (Fin 29) := [2,5,7,12,21,24,26]
private noncomputable def box163 : List (Fin 29) := [2,5,10,12,18,23,26]
private noncomputable def box164 : List (Fin 29) := [2,7,9,12,19,20,27]
private noncomputable def box165 : List (Fin 29) := [2,7,9,11,19,21,27]
private noncomputable def box166 : List (Fin 29) := [1,7,10,12,17,22,28]
private noncomputable def box167 : List (Fin 29) := [1,11,13,16,19,22,24]
private noncomputable def box168 : List (Fin 29) := [4,7,11,13,17,22,24]
private noncomputable def box169 : List (Fin 29) := [2,4,11,15,18,22,26]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(58,box152),(29,box153),(58,box154),(87,box155),(87,box156),(116,box157),(29,box158),(174,box159),(58,box160),(116,box161),(261,box32),(58,box162),(58,box163),(145,box60),(29,box164),(87,box165),(29,box166),(58,box167),(58,box168),(87,box169)] [] 406
private theorem checked27 : leaf27.checkCount tally 6 376740 mask25 pos25 neg10 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq25 checked27
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg10 := SignCertificate.splitExcludes box137 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg10 := SignCertificate.splitExcludes box118 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg10 := SignCertificate.splitExcludes box105 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg10 := SignCertificate.splitExcludes box94 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg10 := SignCertificate.splitExcludes box79 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg10 := SignCertificate.splitExcludes box73 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg10 := SignCertificate.splitExcludes box66 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.splitExcludes box61 (by decide) ok13 ok12
private noncomputable def box170 : List (Fin 29) := [2,5,9,13,18,21,23]
private noncomputable def pos28 := box170 :: pos10
private noncomputable def neg28 := box170 :: neg3
private noncomputable def mask28 := fullMask 1 box170 ||| mask10
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box170 ||| a) eq10
private noncomputable def box171 : List (Fin 29) := [3,6,11,15,16,25,26]
private noncomputable def box172 : List (Fin 29) := [1,6,12,15,20,25,27]
private noncomputable def box173 : List (Fin 29) := [1,12,14,16,17,24,27]
private noncomputable def box174 : List (Fin 29) := [1,8,11,16,19,24,27]
private noncomputable def box175 : List (Fin 29) := [1,8,11,15,19,25,27]
private noncomputable def box176 : List (Fin 29) := [6,8,11,12,17,19,27]
private noncomputable def box177 : List (Fin 29) := [5,7,10,12,15,22,27]
private noncomputable def box178 : List (Fin 29) := [3,7,8,15,20,21,27]
private noncomputable def box179 : List (Fin 29) := [4,8,11,15,16,20,26]
private noncomputable def box180 : List (Fin 29) := [4,8,11,12,17,20,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(87,box171),(870,box172),(870,box16),(3596,box32),(6989,box170),(58,box173),(1682,box18),(1682,box174),(377,box175),(87,box176),(493,box177),(174,box178),(551,box179),(319,box180)] [(406,box8),(609,box0)] 4060
private theorem checked29 : leaf29.checkCount tally 6 376740 mask10 pos10 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos10 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq10 checked29
private noncomputable def box181 : List (Fin 29) := [2,5,8,10,13,18,27]
private noncomputable def pos30 := box181 :: pos28
private noncomputable def neg30 := box181 :: neg3
private noncomputable def mask30 := fullMask 1 box181 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box181 ||| a) eq28
private noncomputable def box182 : List (Fin 29) := [3,7,9,16,19,23,25]
private noncomputable def box183 : List (Fin 29) := [1,9,14,17,19,23,26]
private noncomputable def box184 : List (Fin 29) := [1,8,14,16,20,23,26]
private noncomputable def box185 : List (Fin 29) := [1,9,12,17,20,23,26]
private noncomputable def box186 : List (Fin 29) := [3,7,12,16,20,22,24]
private noncomputable def box187 : List (Fin 29) := [3,7,12,15,20,23,24]
private noncomputable def box188 : List (Fin 29) := [3,7,15,17,20,21,24]
private noncomputable def box189 : List (Fin 29) := [4,8,11,15,19,21,24]
private noncomputable def box190 : List (Fin 29) := [1,6,9,16,21,23,28]
private noncomputable def box191 : List (Fin 29) := [4,7,11,15,19,22,24]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(174,box16),(899,box181),(29,box182),(145,box183),(174,box184),(261,box18),(116,box185),(203,box17),(522,box32),(319,box186),(116,box187),(87,box188),(58,box189),(29,box190),(232,box191)] [] 812
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box192 : List (Fin 29) := [1,3,6,13,15,19,28]
private noncomputable def pos32 := box192 :: pos30
private noncomputable def neg32 := box192 :: neg3
private noncomputable def mask32 : Nat := unionDigits% 29 1 1 seedMask [1,3,5,10,18,22,26] [1,5,8,11,15,22,26] [2,8,10,13,16,18,20] [3,7,9,11,13,18,23] [0,5,9,15,20,23,27] [2,5,9,13,18,21,23] [2,5,8,10,13,18,27] [1,3,6,13,15,19,28]
private theorem cached32 : fullMask 1 box192 ||| mask30 = mask32 := by decide +kernel
private theorem eq32 : fullUnion 1 pos32 = mask32 := (congrArg (fun a => fullMask 1 box192 ||| a) eq30).trans cached32
private noncomputable def box193 : List (Fin 29) := [4,7,11,17,18,21,24]
private noncomputable def box194 : List (Fin 29) := [4,8,10,11,18,21,27]
private noncomputable def box195 : List (Fin 29) := [4,5,9,12,18,24,27]
private noncomputable def box196 : List (Fin 29) := [2,7,9,12,20,24,27]
private noncomputable def box197 : List (Fin 29) := [4,7,11,12,18,23,25]
private noncomputable def box198 : List (Fin 29) := [4,8,9,12,18,22,26]
private noncomputable def box199 : List (Fin 29) := [2,8,9,14,18,23,27]
private noncomputable def box200 : List (Fin 29) := [4,8,11,14,18,22,24]
private noncomputable def box201 : List (Fin 29) := [2,8,11,14,17,24,26]
private noncomputable def box202 : List (Fin 29) := [5,9,11,14,18,20,24]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(58,box16),(29,box32),(551,box192),(319,box18),(232,box17),(87,box193),(87,box194),(116,box195),(87,box196),(58,box197),(58,box198),(116,box199),(29,box200),(58,box201),(29,box202)] [(232,box8)] 406
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box203 : List (Fin 29) := [3,5,8,11,16,21,24]
private noncomputable def pos34 := box203 :: pos32
private noncomputable def neg34 := box203 :: neg3
private noncomputable def mask34 := fullMask 1 box203 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box203 ||| a) eq32
private noncomputable def box204 : List (Fin 29) := [2,7,13,17,18,20,27]
private noncomputable def box205 : List (Fin 29) := [1,9,13,15,20,23,26]
private noncomputable def box206 : List (Fin 29) := [1,8,12,15,19,23,27]
private noncomputable def box207 : List (Fin 29) := [2,7,12,15,18,22,26]
private noncomputable def box208 : List (Fin 29) := [2,7,10,13,18,23,27]
private noncomputable def box209 : List (Fin 29) := [2,7,10,14,19,22,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(203,box32),(29,box84),(87,box18),(232,box203),(29,box204),(87,box205),(58,box206),(29,box207),(58,box208),(58,box209)] [(29,box10)] 203
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box210 : List (Fin 29) := [0,1,3,13,22,25,28]
private noncomputable def pos36 := box210 :: pos34
private noncomputable def neg36 := box210 :: neg3
private noncomputable def mask36 := fullMask 1 box210 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box210 ||| a) eq34
private noncomputable def box211 : List (Fin 29) := [6,9,10,12,16,20,26]
private noncomputable def box212 : List (Fin 29) := [2,7,10,12,19,23,27]
private noncomputable def box213 : List (Fin 29) := [2,6,12,14,20,21,27]
private noncomputable def box214 : List (Fin 29) := [5,7,9,12,16,21,27]
private noncomputable def box215 : List (Fin 29) := [4,8,11,15,17,21,24]
private noncomputable def box216 : List (Fin 29) := [4,8,10,16,18,21,24]
private noncomputable def box217 : List (Fin 29) := [4,7,10,14,17,20,26]
private noncomputable def box218 : List (Fin 29) := [5,6,10,14,18,20,26]
private noncomputable def box219 : List (Fin 29) := [2,6,9,14,19,23,27]
private noncomputable def box220 : List (Fin 29) := [6,8,12,15,16,20,24]
private noncomputable def box221 : List (Fin 29) := [5,9,12,15,17,20,23]
private noncomputable def box222 : List (Fin 29) := [6,7,12,15,18,21,23]
private noncomputable def box223 : List (Fin 29) := [2,7,11,12,18,23,27]
private noncomputable def box224 : List (Fin 29) := [4,7,10,16,18,19,26]
private noncomputable def box225 : List (Fin 29) := [2,6,9,16,19,24,26]
private noncomputable def box226 : List (Fin 29) := [2,8,12,14,19,21,26]
private noncomputable def box227 : List (Fin 29) := [2,9,11,15,18,21,26]
private noncomputable def box228 : List (Fin 29) := [5,8,12,16,17,19,24]
private noncomputable def box229 : List (Fin 29) := [2,6,10,16,20,22,26]
private noncomputable def box230 : List (Fin 29) := [5,7,11,16,18,20,24]
private noncomputable def box231 : List (Fin 29) := [5,8,10,14,16,19,26]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(1827,box210),(174,box211),(58,box212),(58,box213),(319,box214),(986,box215),(232,box216),(377,box217),(493,box218),(899,box219),(58,box220),(319,box221),(29,box222),(493,box223),(232,box224),(87,box225),(174,box226),(29,box227),(145,box228),(29,box229),(319,box230),(232,box231)] [] 1827
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box232 : List (Fin 29) := [1,6,8,16,19,21,24]
private noncomputable def pos38 := box232 :: pos36
private noncomputable def neg38 := box232 :: neg3
private noncomputable def mask38 := fullMask 1 box232 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box232 ||| a) eq36
private noncomputable def box233 : List (Fin 29) := [3,5,11,15,17,23,26]
private noncomputable def box234 : List (Fin 29) := [4,9,12,14,18,22,23]
private noncomputable def box235 : List (Fin 29) := [2,5,11,13,20,23,27]
private noncomputable def box236 : List (Fin 29) := [2,5,12,15,18,22,27]
private noncomputable def box237 : List (Fin 29) := [5,8,10,13,17,20,25]
private noncomputable def box238 : List (Fin 29) := [2,10,12,13,18,22,26]
private noncomputable def box239 : List (Fin 29) := [3,7,10,13,18,22,26]
private noncomputable def box240 : List (Fin 29) := [3,9,10,12,15,23,27]
private noncomputable def box241 : List (Fin 29) := [4,9,11,14,15,20,26]
private noncomputable def box242 : List (Fin 29) := [3,7,10,15,18,22,25]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box233),(58,box16),(203,box232),(29,box234),(87,box235),(145,box32),(58,box236),(29,box237),(58,box238),(29,box239),(58,box240),(29,box241),(29,box242)] [] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box243 : List (Fin 29) := [4,5,7,14,17,18,23]
private noncomputable def pos40 := box243 :: pos38
private noncomputable def neg40 := box243 :: neg3
private noncomputable def mask40 := fullMask 1 box243 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box243 ||| a) eq38
private noncomputable def box244 : List (Fin 29) := [2,8,12,15,16,21,27]
private noncomputable def box245 : List (Fin 29) := [2,6,9,12,19,24,27]
private noncomputable def box246 : List (Fin 29) := [1,6,11,13,22,24,27]
private noncomputable def box247 : List (Fin 29) := [2,6,10,12,15,24,28]
private noncomputable def box248 : List (Fin 29) := [2,8,13,15,19,21,25]
private noncomputable def box249 : List (Fin 29) := [1,6,13,15,19,23,27]
private noncomputable def box250 : List (Fin 29) := [2,8,10,15,16,22,27]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(203,box16),(232,box243),(29,box244),(145,box18),(58,box245),(29,box246),(29,box247),(58,box248),(58,box249),(29,box250)] [(29,box8)] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box251 : List (Fin 29) := [0,1,6,13,20,25,28]
private noncomputable def pos42 := box251 :: pos40
private noncomputable def neg42 := box251 :: neg3
private noncomputable def mask42 := fullMask 1 box251 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box251 ||| a) eq40
private noncomputable def box252 : List (Fin 29) := [2,4,11,16,18,23,27]
private noncomputable def box253 : List (Fin 29) := [4,8,9,16,18,23,24]
private noncomputable def box254 : List (Fin 29) := [3,8,11,15,17,19,26]
private noncomputable def box255 : List (Fin 29) := [3,5,13,15,16,23,26]
private noncomputable def box256 : List (Fin 29) := [3,7,11,14,16,21,26]
private noncomputable def box257 : List (Fin 29) := [3,5,10,16,17,23,26]
private noncomputable def box258 : List (Fin 29) := [3,8,10,15,16,21,26]
private noncomputable def box259 : List (Fin 29) := [2,7,9,12,19,23,27]
private noncomputable def box260 : List (Fin 29) := [2,8,11,12,19,23,26]
private noncomputable def box261 : List (Fin 29) := [4,9,10,14,18,21,24]
private noncomputable def box262 : List (Fin 29) := [4,7,11,15,18,21,24]
private noncomputable def box263 : List (Fin 29) := [4,8,12,15,18,21,23]
private noncomputable def box264 : List (Fin 29) := [5,8,11,15,17,19,24]
private noncomputable def box265 : List (Fin 29) := [3,7,10,12,16,22,27]
private noncomputable def box266 : List (Fin 29) := [3,5,8,14,18,23,27]
private noncomputable def box267 : List (Fin 29) := [2,5,10,15,19,22,27]
private noncomputable def box268 : List (Fin 29) := [2,5,12,14,19,23,26]
private noncomputable def box269 : List (Fin 29) := [2,7,11,14,18,22,26]
private noncomputable def box270 : List (Fin 29) := [2,5,12,16,19,22,26]
private noncomputable def box271 : List (Fin 29) := [3,7,9,12,17,22,27]
private noncomputable def box272 : List (Fin 29) := [4,8,11,14,17,21,24]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(841,box252),(8526,box251),(1537,box253),(377,box254),(522,box255),(1073,box256),(1537,box257),(1305,box258),(1595,box259),(203,box260),(2552,box261),(667,box262),(1218,box263),(2059,box264),(754,box265),(116,box266),(2378,box267),(957,box268),(1595,box269),(957,box270),(2842,box271),(1711,box272)] [] 8526
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box273 : List (Fin 29) := [2,5,8,11,15,21,27]
private noncomputable def pos44 := box273 :: pos42
private noncomputable def neg44 := box273 :: neg3
private noncomputable def mask44 := fullMask 1 box273 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box273 ||| a) eq42
private noncomputable def box274 : List (Fin 29) := [4,9,10,13,18,22,24]
private noncomputable def box275 : List (Fin 29) := [1,7,12,16,19,23,26]
private noncomputable def box276 : List (Fin 29) := [1,7,10,16,20,24,26]
private noncomputable def box277 : List (Fin 29) := [1,3,13,17,20,23,28]
private noncomputable def box278 : List (Fin 29) := [6,9,10,14,18,19,24]
private noncomputable def box279 : List (Fin 29) := [3,6,10,19,20,23,24]
private noncomputable def box280 : List (Fin 29) := [3,6,9,13,18,23,26]
private noncomputable def box281 : List (Fin 29) := [3,7,9,13,18,22,26]
private noncomputable def box282 : List (Fin 29) := [3,8,10,16,19,22,24]
private noncomputable def box283 : List (Fin 29) := [1,9,13,17,18,22,26]
private noncomputable def box284 : List (Fin 29) := [3,7,12,14,19,22,24]
private noncomputable def box285 : List (Fin 29) := [4,9,12,13,18,20,24]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(203,box273),(29,box274),(58,box18),(87,box275),(29,box276),(145,box32),(58,box277),(29,box278),(29,box279),(29,box280),(29,box281),(29,box282),(29,box283),(29,box284),(29,box285)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box286 : List (Fin 29) := [1,3,8,15,18,24,27]
private noncomputable def pos46 := box286 :: pos44
private noncomputable def neg46 := box286 :: neg3
private noncomputable def mask46 := fullMask 1 box286 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box286 ||| a) eq44
private noncomputable def box287 : List (Fin 29) := [2,7,10,12,19,23,26]
private noncomputable def box288 : List (Fin 29) := [5,9,10,13,19,21,23]
private noncomputable def box289 : List (Fin 29) := [2,7,12,13,16,22,27]
private noncomputable def box290 : List (Fin 29) := [2,5,11,12,18,22,28]
private noncomputable def box291 : List (Fin 29) := [2,5,9,12,20,22,28]
private noncomputable def box292 : List (Fin 29) := [2,5,10,16,21,22,26]
private noncomputable def box293 : List (Fin 29) := [1,11,12,16,19,21,26]
private noncomputable def box294 : List (Fin 29) := [4,7,11,13,15,20,26]
private noncomputable def box295 : List (Fin 29) := [5,7,9,12,16,21,26]
private noncomputable def box296 : List (Fin 29) := [7,9,11,15,16,20,22]
private noncomputable def box297 : List (Fin 29) := [2,7,12,16,20,22,24]
private noncomputable def box298 : List (Fin 29) := [2,6,11,13,20,22,26]
private noncomputable def box299 : List (Fin 29) := [2,7,11,16,20,21,25]
private noncomputable def box300 : List (Fin 29) := [4,9,12,14,20,21,22]
private noncomputable def box301 : List (Fin 29) := [4,7,12,15,18,21,23]
private noncomputable def box302 : List (Fin 29) := [5,10,11,14,17,19,23]
private noncomputable def box303 : List (Fin 29) := [2,7,11,13,17,23,26]
private noncomputable def box304 : List (Fin 29) := [5,9,12,14,17,20,22]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(1972,box32),(667,box287),(1334,box288),(174,box289),(2262,box286),(145,box290),(145,box291),(232,box292),(174,box293),(203,box294),(261,box295),(174,box16),(406,box296),(174,box297),(580,box298),(174,box299),(290,box18),(145,box300),(116,box301),(174,box302),(145,box303),(145,box304)] [] 2436
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box305 : List (Fin 29) := [3,5,9,12,18,22,27]
private noncomputable def box306 : List (Fin 29) := [1,6,11,15,19,22,27]
private noncomputable def box307 : List (Fin 29) := [2,7,12,15,18,22,24]
private noncomputable def box308 : List (Fin 29) := [2,7,11,15,18,23,24]
private noncomputable def box309 : List (Fin 29) := [2,6,9,13,19,23,26]
private noncomputable def box310 : List (Fin 29) := [2,9,11,13,20,22,24]
private noncomputable def box311 : List (Fin 29) := [3,8,10,13,16,21,25]
private noncomputable def box312 : List (Fin 29) := [4,7,10,13,17,21,24]
private noncomputable def box313 : List (Fin 29) := [4,9,10,13,17,19,24]
private noncomputable def box314 : List (Fin 29) := [3,8,10,13,19,21,24]
private noncomputable def box315 : List (Fin 29) := [1,7,9,14,20,23,27]
private noncomputable def box316 : List (Fin 29) := [2,5,10,15,19,21,27]
private noncomputable def box317 : List (Fin 29) := [1,5,12,16,20,23,26]
private noncomputable def box318 : List (Fin 29) := [1,5,10,16,19,24,27]
private noncomputable def box319 : List (Fin 29) := [2,8,11,14,17,20,26]
private noncomputable def box320 : List (Fin 29) := [2,8,10,13,18,21,26]
private noncomputable def box321 : List (Fin 29) := [1,9,11,14,18,21,27]
private noncomputable def box322 : List (Fin 29) := [2,5,9,13,19,23,27]
private noncomputable def box323 : List (Fin 29) := [5,8,10,13,16,19,24]
private noncomputable def box324 : List (Fin 29) := [4,8,10,15,16,21,23]
private noncomputable def box325 : List (Fin 29) := [5,9,10,13,17,19,23]
private noncomputable def box326 : List (Fin 29) := [4,7,11,16,18,20,22]
private noncomputable def box327 : List (Fin 29) := [2,7,9,15,19,21,26]
private noncomputable def box328 : List (Fin 29) := [1,9,12,16,18,22,25]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(4785,box16),(10034,box32),(3683,box305),(3625,box306),(5307,box307),(2001,box308),(1160,box309),(609,box310),(4234,box311),(2378,box312),(29,box313),(2117,box314),(2059,box315),(493,box316),(5278,box317),(1595,box318),(1044,box319),(522,box320),(1711,box321),(1653,box322),(783,box323),(1334,box324),(1334,box325),(1044,box326),(2030,box327),(551,box328)] [] 14819
private theorem checked48 : leaf48.checkCount tally 6 376740 mask46 pos46 neg3 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq46 checked48
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg3 := SignCertificate.splitExcludes box286 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg3 := SignCertificate.splitExcludes box273 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg3 := SignCertificate.splitExcludes box251 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg3 := SignCertificate.splitExcludes box243 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg3 := SignCertificate.splitExcludes box232 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg3 := SignCertificate.splitExcludes box210 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg3 := SignCertificate.splitExcludes box203 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg3 := SignCertificate.splitExcludes box192 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg3 := SignCertificate.splitExcludes box181 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos10 neg3 := SignCertificate.splitExcludes box170 (by decide) ok30 ok29
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg3 := SignCertificate.splitExcludes box60 (by decide) ok28 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 neg3 := SignCertificate.splitExcludes box53 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg3 := SignCertificate.splitExcludes box41 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.splitExcludes box33 (by decide) ok6 ok5
private noncomputable def box329 : List (Fin 29) := [3,4,6,8,14,17,27]
private noncomputable def pos49 := box329 :: pos3
private noncomputable def neg49 := box329 :: neg0
private noncomputable def mask49 := fullMask 1 box329 ||| mask3
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box329 ||| a) eq3
private noncomputable def box330 : List (Fin 29) := [2,7,11,13,20,24,26]
private noncomputable def box331 : List (Fin 29) := [2,5,9,13,19,24,28]
private noncomputable def box332 : List (Fin 29) := [1,7,11,15,19,23,28]
private noncomputable def box333 : List (Fin 29) := [1,9,10,15,18,24,28]
private noncomputable def box334 : List (Fin 29) := [2,8,14,15,19,21,26]
private noncomputable def box335 : List (Fin 29) := [2,9,13,19,21,23,24]
private noncomputable def box336 : List (Fin 29) := [2,7,9,15,19,21,28]
private noncomputable def box337 : List (Fin 29) := [1,9,11,18,21,24,26]
private noncomputable def box338 : List (Fin 29) := [2,8,11,15,18,23,26]
private noncomputable def box339 : List (Fin 29) := [2,7,11,15,18,24,26]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(145,box330),(1160,box329),(1015,box18),(406,box17),(319,box331),(406,box332),(29,box333),(29,box334),(145,box335),(116,box336),(174,box337),(58,box338),(203,box339)] [] 1015
private theorem checked50 : leaf50.checkCount tally 6 376740 mask3 pos3 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos3 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq3 checked50
private noncomputable def box340 : List (Fin 29) := [1,2,9,11,15,19,28]
private noncomputable def pos51 := box340 :: pos49
private noncomputable def neg51 := box340 :: neg0
private noncomputable def mask51 := fullMask 1 box340 ||| mask49
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box340 ||| a) eq49
private noncomputable def box341 : List (Fin 29) := [3,7,8,17,20,22,26]
private noncomputable def box342 : List (Fin 29) := [4,6,10,14,20,22,25]
private noncomputable def box343 : List (Fin 29) := [3,7,12,14,17,24,25]
private noncomputable def box344 : List (Fin 29) := [4,7,8,12,20,24,26]
private noncomputable def box345 : List (Fin 29) := [3,7,8,13,18,23,27]
private noncomputable def box346 : List (Fin 29) := [4,6,8,15,17,22,27]
private noncomputable def box347 : List (Fin 29) := [4,6,8,16,18,21,27]
private noncomputable def box348 : List (Fin 29) := [4,7,8,14,21,24,25]
private noncomputable def box349 : List (Fin 29) := [3,6,9,14,18,24,26]
private noncomputable def box350 : List (Fin 29) := [3,6,7,15,19,24,27]
private noncomputable def box351 : List (Fin 29) := [3,5,10,12,20,23,27]
private noncomputable def box352 : List (Fin 29) := [3,6,10,14,16,23,27]
private noncomputable def box353 : List (Fin 29) := [4,5,8,16,20,23,26]
private noncomputable def box354 : List (Fin 29) := [5,7,11,14,18,22,24]
private noncomputable def box355 : List (Fin 29) := [3,5,11,14,18,24,26]
private noncomputable def box356 : List (Fin 29) := [4,6,10,16,18,22,25]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(58,box341),(2871,box340),(928,box342),(1914,box17),(609,box343),(957,box18),(435,box344),(1073,box345),(261,box346),(812,box347),(116,box348),(145,box349),(145,box350),(232,box351),(319,box352),(87,box353),(406,box354),(203,box355),(232,box356)] [(29,box8)] 2842
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box357 : List (Fin 29) := [1,3,7,14,17,21,26]
private noncomputable def pos53 := box357 :: pos51
private noncomputable def neg53 := box357 :: neg0
private noncomputable def mask53 := fullMask 1 box357 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box357 ||| a) eq51
private noncomputable def box358 : List (Fin 29) := [5,8,10,11,15,23,27]
private noncomputable def box359 : List (Fin 29) := [5,6,9,13,17,20,28]
private noncomputable def box360 : List (Fin 29) := [3,6,10,13,19,20,28]
private noncomputable def box361 : List (Fin 29) := [5,6,11,13,17,20,27]
private noncomputable def box362 : List (Fin 29) := [4,9,12,13,16,19,27]
private noncomputable def box363 : List (Fin 29) := [5,9,10,13,15,19,28]
private noncomputable def box364 : List (Fin 29) := [5,6,9,13,19,24,25]
private noncomputable def box365 : List (Fin 29) := [3,6,10,11,16,24,28]
private noncomputable def box366 : List (Fin 29) := [5,9,11,14,16,23,24]
private noncomputable def box367 : List (Fin 29) := [5,9,11,13,19,21,24]
private noncomputable def box368 : List (Fin 29) := [5,8,10,13,19,22,24]
private noncomputable def box369 : List (Fin 29) := [2,5,10,12,19,24,28]
private noncomputable def box370 : List (Fin 29) := [2,6,8,13,19,24,28]
private noncomputable def box371 : List (Fin 29) := [2,6,11,12,18,23,28]
private noncomputable def box372 : List (Fin 29) := [2,6,10,13,19,22,28]
private noncomputable def box373 : List (Fin 29) := [6,9,12,15,18,19,24]
private noncomputable def box374 : List (Fin 29) := [5,9,13,16,18,19,24]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(4524,box16),(377,box358),(9135,box18),(22417,box357),(261,box359),(290,box360),(203,box361),(551,box362),(1885,box363),(5278,box364),(1044,box365),(3074,box366),(1682,box367),(145,box368),(145,box369),(1363,box370),(3509,box371),(1392,box372),(754,box17),(1073,box373),(609,box374)] [] 14413
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box375 : List (Fin 29) := [1,5,7,12,14,23,25]
private noncomputable def pos55 := box375 :: pos53
private noncomputable def neg55 := box375 :: neg0
private noncomputable def mask55 := fullMask 1 box375 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box375 ||| a) eq53
private noncomputable def box376 : List (Fin 29) := [2,9,10,16,18,21,27]
private noncomputable def box377 : List (Fin 29) := [2,6,13,17,18,21,27]
private noncomputable def box378 : List (Fin 29) := [2,6,12,16,19,21,27]
private noncomputable def box379 : List (Fin 29) := [4,8,11,15,18,21,24]
private noncomputable def box380 : List (Fin 29) := [4,9,13,14,17,21,24]
private noncomputable def box381 : List (Fin 29) := [4,6,13,15,19,22,24]
private noncomputable def box382 : List (Fin 29) := [4,10,15,17,18,19,24]
private noncomputable def box383 : List (Fin 29) := [2,9,10,15,17,22,27]
private noncomputable def box384 : List (Fin 29) := [2,6,9,14,19,22,28]
private noncomputable def box385 : List (Fin 29) := [3,6,9,13,18,22,27]
private noncomputable def box386 : List (Fin 29) := [4,6,14,17,19,21,24]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(174,box16),(203,box375),(58,box376),(29,box377),(29,box378),(29,box18),(29,box379),(29,box380),(58,box381),(58,box382),(58,box383),(29,box384),(29,box385),(29,box386)] [] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box387 : List (Fin 29) := [4,7,9,12,14,17,19]
private noncomputable def pos57 := box387 :: pos55
private noncomputable def neg57 := box387 :: neg0
private noncomputable def mask57 := fullMask 1 box387 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box387 ||| a) eq55
private noncomputable def box388 : List (Fin 29) := [1,6,13,15,21,24,27]
private noncomputable def box389 : List (Fin 29) := [2,6,10,14,18,24,27]
private noncomputable def box390 : List (Fin 29) := [2,6,13,16,21,23,25]
private noncomputable def box391 : List (Fin 29) := [3,6,10,13,23,24,25]
private noncomputable def box392 : List (Fin 29) := [1,5,9,16,23,24,28]
private noncomputable def box393 : List (Fin 29) := [2,5,11,15,18,24,27]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(87,box388),(580,box16),(667,box387),(348,box389),(406,box17),(145,box390),(29,box391),(29,box392),(116,box393),(435,box18)] [(319,box4)] 609
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box394 : List (Fin 29) := [0,3,13,16,19,21,28]
private noncomputable def pos59 := box394 :: pos57
private noncomputable def neg59 := box394 :: neg0
private noncomputable def mask59 : Nat := unionDigits% 29 1 1 seedMask [1,3,5,10,18,22,26] [0,4,6,14,17,25,28] [3,4,6,8,14,17,27] [1,2,9,11,15,19,28] [1,3,7,14,17,21,26] [1,5,7,12,14,23,25] [4,7,9,12,14,17,19] [0,3,13,16,19,21,28]
private theorem cached59 : fullMask 1 box394 ||| mask57 = mask59 := by decide +kernel
private theorem eq59 : fullUnion 1 pos59 = mask59 := (congrArg (fun a => fullMask 1 box394 ||| a) eq57).trans cached59
private noncomputable def box395 : List (Fin 29) := [1,5,6,15,18,22,25]
private noncomputable def pos60 := box395 :: pos57
private noncomputable def neg60 := box395 :: neg59
private noncomputable def mask60 : Nat := unionDigits% 29 1 1 seedMask [1,3,5,10,18,22,26] [0,4,6,14,17,25,28] [3,4,6,8,14,17,27] [1,2,9,11,15,19,28] [1,3,7,14,17,21,26] [1,5,7,12,14,23,25] [4,7,9,12,14,17,19] [1,5,6,15,18,22,25]
private theorem cached60 : fullMask 1 box395 ||| mask57 = mask60 := by decide +kernel
private theorem eq60 : fullUnion 1 pos60 = mask60 := (congrArg (fun a => fullMask 1 box395 ||| a) eq57).trans cached60
private noncomputable def box396 : List (Fin 29) := [4,9,10,13,19,23,24]
private noncomputable def box397 : List (Fin 29) := [2,4,13,16,19,23,27]
private noncomputable def box398 : List (Fin 29) := [2,7,10,14,17,23,27]
private noncomputable def box399 : List (Fin 29) := [2,8,10,14,16,24,27]
private noncomputable def box400 : List (Fin 29) := [4,8,11,14,17,23,24]
private noncomputable def box401 : List (Fin 29) := [2,8,13,14,17,23,26]
private noncomputable def box402 : List (Fin 29) := [4,8,10,12,16,21,27]
private noncomputable def box403 : List (Fin 29) := [2,7,12,16,19,21,26]
private noncomputable def box404 : List (Fin 29) := [4,9,12,14,19,20,24]
private noncomputable def box405 : List (Fin 29) := [4,9,12,13,19,21,24]
private noncomputable def box406 : List (Fin 29) := [7,9,12,13,17,20,24]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(290,box16),(435,box395),(29,box396),(29,box397),(116,box394),(203,box398),(58,box399),(87,box400),(29,box401),(116,box402),(58,box403),(29,box404),(116,box405),(87,box406)] [] 406
private theorem checked61 : leaf61.checkCount tally 6 376740 mask57 pos57 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos57 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq57 checked61
private noncomputable def box407 : List (Fin 29) := [4,5,7,13,15,18,24]
private noncomputable def pos62 := box407 :: pos60
private noncomputable def neg62 := box407 :: neg59
private noncomputable def mask62 := fullMask 1 box407 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box407 ||| a) eq60
private noncomputable def box408 : List (Fin 29) := [2,9,10,14,17,22,27]
private noncomputable def box409 : List (Fin 29) := [2,5,9,17,19,23,27]
private noncomputable def box410 : List (Fin 29) := [2,6,11,13,18,23,27]
private noncomputable def box411 : List (Fin 29) := [2,7,9,14,18,23,27]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(174,box16),(232,box407),(174,box18),(58,box408),(29,box394),(87,box409),(29,box17),(29,box410),(29,box411)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box412 : List (Fin 29) := [2,5,9,11,14,20,25]
private noncomputable def pos64 := box412 :: pos62
private noncomputable def neg64 := box412 :: neg59
private noncomputable def mask64 := fullMask 1 box412 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box412 ||| a) eq62
private noncomputable def box413 : List (Fin 29) := [1,6,10,16,19,23,28]
private noncomputable def box414 : List (Fin 29) := [1,7,12,16,18,24,27]
private noncomputable def box415 : List (Fin 29) := [1,4,14,17,22,24,27]
private noncomputable def box416 : List (Fin 29) := [3,8,13,17,19,22,23]
private noncomputable def box417 : List (Fin 29) := [4,8,15,16,17,22,23]
private noncomputable def box418 : List (Fin 29) := [4,7,10,15,18,23,24]
private noncomputable def box419 : List (Fin 29) := [4,7,10,14,19,23,24]
private noncomputable def box420 : List (Fin 29) := [1,8,14,15,18,23,27]
private noncomputable def box421 : List (Fin 29) := [4,7,8,13,17,22,27]
private noncomputable def box422 : List (Fin 29) := [4,6,8,15,19,22,26]
private noncomputable def box423 : List (Fin 29) := [3,6,8,15,18,22,27]
private noncomputable def box424 : List (Fin 29) := [1,8,10,17,22,24,26]
private noncomputable def box425 : List (Fin 29) := [1,7,10,17,21,23,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(870,box413),(986,box16),(5742,box412),(2204,box414),(232,box415),(2610,box394),(377,box416),(29,box417),(1131,box418),(87,box419),(870,box17),(58,box420),(609,box421),(522,box422),(1073,box423),(812,box424),(290,box425)] [] 4466
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box426 : List (Fin 29) := [1,2,7,12,17,25,27]
private noncomputable def pos66 := box426 :: pos64
private noncomputable def neg66 := box426 :: neg59
private noncomputable def mask66 := fullMask 1 box426 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box426 ||| a) eq64
private noncomputable def box427 : List (Fin 29) := [4,8,10,15,18,21,24]
private noncomputable def box428 : List (Fin 29) := [5,6,11,15,20,21,24]
private noncomputable def box429 : List (Fin 29) := [4,6,8,14,18,23,26]
private noncomputable def box430 : List (Fin 29) := [4,6,9,13,17,23,26]
private noncomputable def box431 : List (Fin 29) := [3,5,10,15,18,23,26]
private noncomputable def box432 : List (Fin 29) := [5,9,10,14,19,22,23]
private noncomputable def box433 : List (Fin 29) := [6,9,11,14,18,20,23]
private noncomputable def box434 : List (Fin 29) := [4,9,12,14,16,22,24]
private noncomputable def box435 : List (Fin 29) := [5,8,11,14,16,22,24]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(87,box16),(203,box426),(58,box427),(58,box428),(116,box394),(29,box429),(29,box430),(29,box431),(29,box218),(87,box432),(29,box433),(58,box434),(29,box435)] [] 203
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box436 : List (Fin 29) := [1,6,12,14,16,19,25]
private noncomputable def pos68 := box436 :: pos66
private noncomputable def neg68 := box436 :: neg59
private noncomputable def mask68 := fullMask 1 box436 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box436 ||| a) eq66
private noncomputable def box437 : List (Fin 29) := [4,8,10,13,18,23,24]
private noncomputable def box438 : List (Fin 29) := [2,4,9,17,21,23,27]
private noncomputable def box439 : List (Fin 29) := [2,5,9,17,22,23,26]
private noncomputable def box440 : List (Fin 29) := [2,7,9,15,18,22,27]
private noncomputable def box441 : List (Fin 29) := [4,5,9,13,18,22,27]
private noncomputable def box442 : List (Fin 29) := [4,7,13,17,18,21,23]
private noncomputable def box443 : List (Fin 29) := [5,7,10,15,17,22,24]
private noncomputable def box444 : List (Fin 29) := [2,5,10,13,20,23,27]
private noncomputable def box445 : List (Fin 29) := [2,4,9,15,21,24,27]
private noncomputable def box446 : List (Fin 29) := [4,7,11,13,18,23,24]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(174,box16),(29,box437),(29,box261),(203,box436),(29,box438),(29,box439),(58,box440),(29,box441),(29,box442),(29,box394),(87,box443),(58,box444),(29,box445),(29,box446)] [] 203
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box447 : List (Fin 29) := [2,4,6,14,17,22,25]
private noncomputable def pos70 := box447 :: pos68
private noncomputable def neg70 := box447 :: neg59
private noncomputable def mask70 := fullMask 1 box447 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box447 ||| a) eq68
private noncomputable def box448 : List (Fin 29) := [4,9,10,13,19,21,24]
private noncomputable def box449 : List (Fin 29) := [6,7,10,15,19,21,23]
private noncomputable def box450 : List (Fin 29) := [1,9,12,16,19,23,26]
private noncomputable def box451 : List (Fin 29) := [1,7,12,14,19,24,27]
private noncomputable def box452 : List (Fin 29) := [1,7,12,15,18,24,27]
private noncomputable def box453 : List (Fin 29) := [1,10,11,15,18,23,27]
private noncomputable def box454 : List (Fin 29) := [5,9,10,13,16,23,24]
private noncomputable def box455 : List (Fin 29) := [5,6,10,12,16,21,27]
private noncomputable def box456 : List (Fin 29) := [5,9,11,14,18,20,23]
private noncomputable def box457 : List (Fin 29) := [5,7,9,13,16,21,26]
private noncomputable def box458 : List (Fin 29) := [1,8,12,15,18,23,27]
private noncomputable def box459 : List (Fin 29) := [5,7,10,16,18,20,24]
private noncomputable def box460 : List (Fin 29) := [7,9,11,13,18,20,23]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(290,box16),(145,box448),(29,box449),(406,box447),(58,box450),(58,box451),(87,box452),(58,box453),(116,box394),(58,box454),(58,box455),(29,box456),(58,box457),(145,box458),(58,box459),(29,box460)] [] 406
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box461 : List (Fin 29) := [2,5,7,9,14,23,27]
private noncomputable def pos72 := box461 :: pos70
private noncomputable def neg72 := box461 :: neg59
private noncomputable def mask72 := fullMask 1 box461 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box461 ||| a) eq70
private noncomputable def box462 : List (Fin 29) := [1,8,12,17,18,24,26]
private noncomputable def box463 : List (Fin 29) := [1,10,11,16,18,25,26]
private noncomputable def box464 : List (Fin 29) := [4,6,11,15,18,22,24]
private noncomputable def box465 : List (Fin 29) := [6,10,11,13,17,19,24]
private noncomputable def box466 : List (Fin 29) := [4,7,10,15,18,20,25]
private noncomputable def box467 : List (Fin 29) := [4,6,9,15,17,21,26]
private noncomputable def box468 : List (Fin 29) := [4,8,10,13,19,21,24]
private noncomputable def box469 : List (Fin 29) := [4,6,12,15,17,21,25]
private noncomputable def box470 : List (Fin 29) := [1,11,12,15,18,24,26]
private noncomputable def box471 : List (Fin 29) := [6,8,10,15,16,19,25]
private noncomputable def box472 : List (Fin 29) := [4,8,12,14,17,19,25]
private noncomputable def box473 : List (Fin 29) := [1,6,12,18,19,25,26]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(638,box16),(986,box394),(1624,box461),(522,box462),(29,box463),(754,box464),(145,box465),(870,box18),(116,box466),(232,box467),(145,box468),(261,box469),(58,box470),(87,box471),(116,box472),(145,box473)] [] 1624
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box474 : List (Fin 29) := [1,7,9,14,15,23,25]
private noncomputable def pos74 := box474 :: pos72
private noncomputable def neg74 := box474 :: neg59
private noncomputable def mask74 := fullMask 1 box474 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box474 ||| a) eq72
private noncomputable def box475 : List (Fin 29) := [4,5,8,16,19,22,26]
private noncomputable def box476 : List (Fin 29) := [2,5,12,13,20,22,27]
private noncomputable def box477 : List (Fin 29) := [2,6,11,13,18,22,27]
private noncomputable def box478 : List (Fin 29) := [2,4,10,17,18,24,27]
private noncomputable def box479 : List (Fin 29) := [4,6,11,17,19,20,24]
private noncomputable def box480 : List (Fin 29) := [4,6,10,12,18,21,26]
private noncomputable def box481 : List (Fin 29) := [5,6,10,16,17,22,24]
private noncomputable def box482 : List (Fin 29) := [5,8,12,15,18,20,22]
private noncomputable def box483 : List (Fin 29) := [5,8,12,13,16,20,24]
private noncomputable def box484 : List (Fin 29) := [5,8,11,12,17,21,24]
private noncomputable def box485 : List (Fin 29) := [2,5,8,17,19,23,27]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(319,box16),(609,box474),(290,box394),(87,box475),(116,box476),(174,box477),(203,box478),(116,box479),(203,box480),(116,box481),(29,box482),(29,box483),(116,box484),(87,box267),(29,box485)] [] 609
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box486 : List (Fin 29) := [2,6,10,14,17,21,23]
private noncomputable def pos76 := box486 :: pos74
private noncomputable def neg76 := box486 :: neg59
private noncomputable def mask76 : Nat := unionDigits% 29 1 1 mask60 [4,5,7,13,15,18,24] [2,5,9,11,14,20,25] [1,2,7,12,17,25,27] [1,6,12,14,16,19,25] [2,4,6,14,17,22,25] [2,5,7,9,14,23,27] [1,7,9,14,15,23,25] [2,6,10,14,17,21,23]
private theorem cached76 : fullMask 1 box486 ||| mask74 = mask76 := by decide +kernel
private theorem eq76 : fullUnion 1 pos76 = mask76 := (congrArg (fun a => fullMask 1 box486 ||| a) eq74).trans cached76
private noncomputable def box487 : List (Fin 29) := [1,5,12,15,21,23,27]
private noncomputable def box488 : List (Fin 29) := [4,7,9,12,19,22,25]
private noncomputable def box489 : List (Fin 29) := [4,7,9,13,17,22,25]
private noncomputable def box490 : List (Fin 29) := [1,7,12,14,18,24,27]
private noncomputable def box491 : List (Fin 29) := [1,7,9,16,19,24,27]
private noncomputable def box492 : List (Fin 29) := [1,5,13,15,18,25,27]
private noncomputable def box493 : List (Fin 29) := [4,9,12,15,16,19,24]
private noncomputable def box494 : List (Fin 29) := [1,5,13,16,18,24,27]
private noncomputable def box495 : List (Fin 29) := [4,6,9,15,19,22,24]
private noncomputable def box496 : List (Fin 29) := [4,7,9,15,16,20,26]
private noncomputable def box497 : List (Fin 29) := [4,7,8,12,18,22,26]
private noncomputable def box498 : List (Fin 29) := [5,7,11,14,16,19,25]
private noncomputable def box499 : List (Fin 29) := [5,7,12,14,15,20,25]
private noncomputable def box500 : List (Fin 29) := [1,8,11,15,19,22,27]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(116,box487),(87,box394),(725,box16),(812,box486),(348,box488),(145,box489),(29,box490),(58,box491),(203,box492),(203,box493),(377,box494),(29,box495),(29,box496),(58,box497),(58,box498),(58,box499),(29,box500)] [] 812
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box501 : List (Fin 29) := [1,3,6,9,14,27,28]
private noncomputable def pos78 := box501 :: pos76
private noncomputable def neg78 := box501 :: neg59
private noncomputable def mask78 := fullMask 1 box501 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box501 ||| a) eq76
private noncomputable def box502 : List (Fin 29) := [1,5,8,14,19,24,28]
private noncomputable def box503 : List (Fin 29) := [1,5,8,13,20,24,28]
private noncomputable def box504 : List (Fin 29) := [4,7,10,13,18,21,24]
private noncomputable def box505 : List (Fin 29) := [4,7,11,13,17,21,24]
private noncomputable def box506 : List (Fin 29) := [2,8,14,15,19,20,25]
private noncomputable def box507 : List (Fin 29) := [2,7,10,15,19,23,25]
private noncomputable def box508 : List (Fin 29) := [2,5,9,15,20,23,26]
private noncomputable def box509 : List (Fin 29) := [2,5,11,16,20,23,25]
private noncomputable def box510 : List (Fin 29) := [2,8,11,15,18,22,25]
private noncomputable def box511 : List (Fin 29) := [5,7,11,13,18,19,24]
private noncomputable def box512 : List (Fin 29) := [2,5,12,16,18,22,26]
private noncomputable def box513 : List (Fin 29) := [1,6,11,18,19,23,26]
private noncomputable def box514 : List (Fin 29) := [4,8,11,14,17,19,24]
private noncomputable def box515 : List (Fin 29) := [4,8,11,15,17,20,23]
private noncomputable def box516 : List (Fin 29) := [4,7,8,13,19,20,26]
private noncomputable def box517 : List (Fin 29) := [4,7,8,12,18,21,26]
private noncomputable def box518 : List (Fin 29) := [2,8,12,16,19,21,24]
private noncomputable def box519 : List (Fin 29) := [3,7,12,15,18,20,24]
private noncomputable def box520 : List (Fin 29) := [4,7,12,15,16,20,24]
private noncomputable def box521 : List (Fin 29) := [2,7,11,17,20,22,24]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(87,box502),(145,box503),(13311,box18),(12673,box17),(406,box16),(638,box316),(25752,box501),(5481,box504),(725,box505),(232,box495),(348,box506),(6960,box507),(406,box508),(2175,box509),(3596,box510),(3538,box511),(6728,box512),(406,box513),(9251,box514),(3770,box515),(1914,box516),(3857,box517),(3016,box518),(232,box519),(1160,box520),(2523,box521)] [] 26390
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box522 : List (Fin 29) := [1,4,12,15,20,23,25]
private noncomputable def pos80 := box522 :: pos78
private noncomputable def neg80 := box522 :: neg59
private noncomputable def mask80 := fullMask 1 box522 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box522 ||| a) eq78
private noncomputable def box523 : List (Fin 29) := [2,7,11,14,17,22,26]
private noncomputable def box524 : List (Fin 29) := [2,6,9,13,18,22,27]
private noncomputable def box525 : List (Fin 29) := [4,7,10,14,17,19,25]
private noncomputable def box526 : List (Fin 29) := [6,7,10,14,16,19,24]
private noncomputable def box527 : List (Fin 29) := [5,9,10,14,17,18,24]
private noncomputable def box528 : List (Fin 29) := [2,5,10,16,18,21,27]
private noncomputable def box529 : List (Fin 29) := [5,7,12,13,16,19,24]
private noncomputable def box530 : List (Fin 29) := [1,6,8,16,19,24,27]
private noncomputable def box531 : List (Fin 29) := [5,7,9,15,17,22,23]
private noncomputable def box532 : List (Fin 29) := [5,6,8,10,17,22,27]
private noncomputable def box533 : List (Fin 29) := [2,5,9,13,18,24,27]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(145,box16),(174,box522),(58,box394),(58,box523),(87,box524),(29,box525),(58,box526),(58,box527),(29,box528),(29,box529),(29,box530),(29,box531),(29,box532),(29,box533)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box534 : List (Fin 29) := [1,8,9,16,18,23,26]
private noncomputable def box535 : List (Fin 29) := [1,8,9,15,18,21,27]
private noncomputable def box536 : List (Fin 29) := [1,8,9,14,18,25,26]
private noncomputable def box537 : List (Fin 29) := [1,8,9,13,16,24,27]
private noncomputable def box538 : List (Fin 29) := [1,8,10,14,17,19,28]
private noncomputable def box539 : List (Fin 29) := [4,5,6,14,18,24,26]
private noncomputable def box540 : List (Fin 29) := [1,5,6,11,22,25,28]
private noncomputable def box541 : List (Fin 29) := [3,4,8,13,15,21,28]
private noncomputable def box542 : List (Fin 29) := [2,5,7,13,19,23,27]
private noncomputable def box543 : List (Fin 29) := [2,5,7,12,20,23,27]
private noncomputable def box544 : List (Fin 29) := [5,6,7,11,17,21,26]
private noncomputable def box545 : List (Fin 29) := [3,7,10,11,16,22,25]
private noncomputable def box546 : List (Fin 29) := [5,9,10,11,16,17,25]
private noncomputable def box547 : List (Fin 29) := [4,7,10,11,15,17,27]
private noncomputable def box548 : List (Fin 29) := [2,4,9,15,18,24,26]
private noncomputable def box549 : List (Fin 29) := [2,6,11,13,17,22,26]
private noncomputable def box550 : List (Fin 29) := [4,6,11,12,15,23,24]
private noncomputable def box551 : List (Fin 29) := [4,6,9,14,18,21,23]
private noncomputable def box552 : List (Fin 29) := [4,6,11,14,15,20,24]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(1566,box534),(1421,box535),(464,box536),(1102,box537),(870,box538),(754,box539),(1276,box540),(2436,box18),(290,box541),(2552,box542),(1479,box543),(261,box544),(2146,box545),(377,box546),(145,box547),(1827,box548),(841,box549),(986,box16),(3277,box394),(435,box550),(667,box551),(2581,box552)] [] 6699
private theorem checked82 : leaf82.checkCount tally 6 376740 mask80 pos80 neg59 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq80 checked82
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg59 := SignCertificate.splitExcludes box522 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg59 := SignCertificate.splitExcludes box501 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg59 := SignCertificate.splitExcludes box486 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg59 := SignCertificate.splitExcludes box474 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg59 := SignCertificate.splitExcludes box461 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg59 := SignCertificate.splitExcludes box447 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg59 := SignCertificate.splitExcludes box436 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg59 := SignCertificate.splitExcludes box426 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg59 := SignCertificate.splitExcludes box412 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg59 := SignCertificate.splitExcludes box407 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.splitExcludes box395 (by decide) ok62 ok61
private noncomputable def box553 : List (Fin 29) := [2,4,7,14,17,21,24]
private noncomputable def pos83 := box553 :: pos59
private noncomputable def neg83 := box553 :: neg0
private noncomputable def mask83 := fullMask 1 box553 ||| mask59
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box553 ||| a) eq59
private noncomputable def box554 : List (Fin 29) := [1,6,10,16,20,23,28]
private noncomputable def box555 : List (Fin 29) := [4,6,11,13,15,22,27]
private noncomputable def box556 : List (Fin 29) := [4,6,10,13,16,23,26]
private noncomputable def box557 : List (Fin 29) := [6,9,10,13,15,19,27]
private noncomputable def box558 : List (Fin 29) := [1,8,13,16,18,23,27]
private noncomputable def box559 : List (Fin 29) := [1,11,12,15,18,23,27]
private noncomputable def box560 : List (Fin 29) := [1,10,12,16,19,22,27]
private noncomputable def box561 : List (Fin 29) := [4,6,9,12,18,23,26]
private noncomputable def box562 : List (Fin 29) := [1,9,11,13,19,23,28]
private noncomputable def box563 : List (Fin 29) := [1,6,12,15,19,25,27]
private noncomputable def box564 : List (Fin 29) := [4,6,9,12,16,23,27]
private noncomputable def box565 : List (Fin 29) := [5,6,10,15,18,19,27]
private noncomputable def box566 : List (Fin 29) := [1,6,12,13,18,26,28]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(29,box554),(1015,box16),(2349,box553),(29,box555),(290,box556),(319,box557),(58,box17),(580,box18),(348,box558),(58,box559),(261,box560),(203,box561),(522,box562),(348,box563),(116,box564),(174,box565),(58,box566)] [(29,box10)] 1624
private theorem checked84 : leaf84.checkCount tally 6 376740 mask59 pos59 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos59 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq59 checked84
private noncomputable def box567 : List (Fin 29) := [3,4,8,12,14,19,24]
private noncomputable def pos85 := box567 :: pos83
private noncomputable def neg85 := box567 :: neg0
private noncomputable def mask85 := fullMask 1 box567 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box567 ||| a) eq83
private noncomputable def box568 : List (Fin 29) := [1,6,9,16,21,25,27]
private noncomputable def box569 : List (Fin 29) := [2,7,9,15,18,21,28]
private noncomputable def box570 : List (Fin 29) := [2,7,11,15,18,22,26]
private noncomputable def box571 : List (Fin 29) := [2,7,10,16,18,21,27]
private noncomputable def box572 : List (Fin 29) := [1,6,12,15,18,23,28]
private noncomputable def box573 : List (Fin 29) := [1,7,11,15,17,24,28]
private noncomputable def box574 : List (Fin 29) := [2,7,11,17,20,22,25]
private noncomputable def box575 : List (Fin 29) := [2,6,10,15,17,23,27]
private noncomputable def box576 : List (Fin 29) := [1,6,10,17,22,23,27]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(58,box568),(87,box16),(232,box567),(58,box17),(29,box569),(58,box570),(58,box571),(58,box572),(29,box573),(29,box574),(58,box18),(29,box575),(58,box576)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box577 : List (Fin 29) := [1,2,7,10,16,25,27]
private noncomputable def pos87 := box577 :: pos85
private noncomputable def neg87 := box577 :: neg0
private noncomputable def mask87 := fullMask 1 box577 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box577 ||| a) eq85
private noncomputable def box578 : List (Fin 29) := [4,6,12,14,19,23,24]
private noncomputable def box579 : List (Fin 29) := [6,9,12,14,15,22,24]
private noncomputable def box580 : List (Fin 29) := [5,9,12,14,18,19,24]
private noncomputable def box581 : List (Fin 29) := [3,9,12,15,17,22,24]
private noncomputable def box582 : List (Fin 29) := [3,5,8,13,18,22,28]
private noncomputable def box583 : List (Fin 29) := [3,4,9,15,19,22,28]
private noncomputable def box584 : List (Fin 29) := [6,8,13,15,19,21,22]
private noncomputable def box585 : List (Fin 29) := [5,9,11,15,17,21,23]
private noncomputable def box586 : List (Fin 29) := [5,10,13,15,18,21,22]
private noncomputable def box587 : List (Fin 29) := [4,6,9,12,15,22,28]
private noncomputable def box588 : List (Fin 29) := [4,8,11,15,18,20,24]
private noncomputable def box589 : List (Fin 29) := [3,6,9,11,18,22,28]
private noncomputable def box590 : List (Fin 29) := [6,8,11,15,18,20,23]
private noncomputable def box591 : List (Fin 29) := [4,9,12,14,18,20,24]
private noncomputable def box592 : List (Fin 29) := [3,6,12,14,17,19,28]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(609,box16),(1827,box577),(348,box578),(87,box579),(145,box580),(87,box581),(174,box582),(232,box583),(464,box584),(1218,box17),(145,box585),(145,box586),(87,box587),(464,box588),(348,box589),(116,box590),(696,box591),(377,box592)] [] 1827
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box593 : List (Fin 29) := [2,3,6,10,15,19,28]
private noncomputable def pos89 := box593 :: pos87
private noncomputable def neg89 := box593 :: neg0
private noncomputable def mask89 := fullMask 1 box593 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box593 ||| a) eq87
private noncomputable def box594 : List (Fin 29) := [5,6,8,14,18,22,26]
private noncomputable def box595 : List (Fin 29) := [1,7,11,13,22,24,27]
private noncomputable def box596 : List (Fin 29) := [1,7,13,16,18,23,27]
private noncomputable def box597 : List (Fin 29) := [1,8,12,16,17,24,27]
private noncomputable def box598 : List (Fin 29) := [4,9,11,14,18,20,24]
private noncomputable def box599 : List (Fin 29) := [1,9,12,16,18,25,26]
private noncomputable def box600 : List (Fin 29) := [1,7,8,17,21,25,27]
private noncomputable def box601 : List (Fin 29) := [1,8,9,15,21,24,27]
private noncomputable def box602 : List (Fin 29) := [5,8,9,14,16,22,25]
private noncomputable def box603 : List (Fin 29) := [4,6,9,14,16,21,27]
private noncomputable def box604 : List (Fin 29) := [1,7,12,14,20,23,27]
private noncomputable def box605 : List (Fin 29) := [1,6,10,14,21,25,27]
private noncomputable def box606 : List (Fin 29) := [4,8,9,13,18,22,25]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(58,box594),(754,box593),(29,box595),(29,box596),(116,box597),(522,box17),(29,box262),(145,box598),(29,box599),(232,box18),(29,box600),(116,box601),(29,box602),(29,box603),(232,box604),(29,box605),(261,box606)] [(145,box394)] 609
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box607 : List (Fin 29) := [4,6,7,10,12,16,25]
private noncomputable def pos91 := box607 :: pos89
private noncomputable def neg91 := box607 :: neg0
private noncomputable def mask91 := fullMask 1 box607 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box607 ||| a) eq89
private noncomputable def box608 : List (Fin 29) := [2,9,11,19,20,22,24]
private noncomputable def box609 : List (Fin 29) := [2,9,13,15,19,23,24]
private noncomputable def box610 : List (Fin 29) := [1,8,13,16,18,22,27]
private noncomputable def box611 : List (Fin 29) := [1,8,11,15,20,22,27]
private noncomputable def box612 : List (Fin 29) := [2,5,14,17,18,21,27]
private noncomputable def box613 : List (Fin 29) := [1,5,9,15,20,24,28]
private noncomputable def box614 : List (Fin 29) := [1,3,13,19,21,24,28]
private noncomputable def box615 : List (Fin 29) := [2,5,11,14,19,22,27]
private noncomputable def box616 : List (Fin 29) := [3,9,13,15,18,22,23]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(116,box16),(203,box607),(29,box608),(87,box609),(87,box610),(87,box17),(29,box611),(58,box612),(29,box613),(58,box614),(29,box615),(29,box616)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box617 : List (Fin 29) := [1,4,6,13,18,23,27]
private noncomputable def pos93 := box617 :: pos91
private noncomputable def neg93 := box617 :: neg0
private noncomputable def mask93 := fullMask 1 box617 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box617 ||| a) eq91
private noncomputable def box618 : List (Fin 29) := [4,9,11,14,17,19,25]
private noncomputable def box619 : List (Fin 29) := [3,9,12,15,17,21,24]
private noncomputable def box620 : List (Fin 29) := [2,7,13,16,20,21,25]
private noncomputable def box621 : List (Fin 29) := [2,7,12,15,19,22,25]
private noncomputable def box622 : List (Fin 29) := [2,9,10,16,17,22,26]
private noncomputable def box623 : List (Fin 29) := [2,8,13,15,17,21,26]
private noncomputable def box624 : List (Fin 29) := [5,9,10,15,16,21,24]
private noncomputable def box625 : List (Fin 29) := [5,7,10,16,17,21,24]
private noncomputable def box626 : List (Fin 29) := [5,7,10,14,17,22,24]
private noncomputable def box627 : List (Fin 29) := [5,7,11,14,17,21,24]
private noncomputable def box628 : List (Fin 29) := [3,7,9,14,16,20,28]
private noncomputable def box629 : List (Fin 29) := [2,8,9,14,17,21,28]
private noncomputable def box630 : List (Fin 29) := [3,9,12,14,17,19,26]
private noncomputable def box631 : List (Fin 29) := [2,10,14,16,19,21,24]
private noncomputable def box632 : List (Fin 29) := [5,8,12,14,16,19,25]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(1508,box16),(203,box618),(261,box619),(1827,box617),(29,box620),(261,box18),(1015,box621),(174,box622),(58,box17),(58,box623),(493,box624),(261,box625),(377,box626),(116,box627),(29,box628),(290,box629),(29,box630),(261,box631),(319,box632)] [] 1827
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box633 : List (Fin 29) := [2,5,6,13,18,21,25]
private noncomputable def pos95 := box633 :: pos93
private noncomputable def neg95 := box633 :: neg0
private noncomputable def mask95 := fullMask 1 box633 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box633 ||| a) eq93
private noncomputable def box634 : List (Fin 29) := [3,7,12,14,18,22,24]
private noncomputable def box635 : List (Fin 29) := [3,7,11,14,19,22,24]
private noncomputable def box636 : List (Fin 29) := [1,8,9,16,19,24,27]
private noncomputable def box637 : List (Fin 29) := [1,6,10,16,19,24,27]
private noncomputable def box638 : List (Fin 29) := [1,9,12,15,17,23,27]
private noncomputable def box639 : List (Fin 29) := [1,7,12,16,17,22,28]
private noncomputable def box640 : List (Fin 29) := [4,7,10,13,16,19,27]
private noncomputable def box641 : List (Fin 29) := [4,7,10,14,17,23,24]
private noncomputable def box642 : List (Fin 29) := [4,8,10,15,17,21,24]
private noncomputable def box643 : List (Fin 29) := [4,8,12,15,18,19,24]
private noncomputable def box644 : List (Fin 29) := [4,9,12,15,17,19,24]
private noncomputable def box645 : List (Fin 29) := [4,7,12,16,17,22,23]
private noncomputable def box646 : List (Fin 29) := [1,4,13,16,22,24,27]
private noncomputable def box647 : List (Fin 29) := [4,8,14,15,16,22,23]
private noncomputable def box648 : List (Fin 29) := [4,7,9,15,19,22,24]
private noncomputable def box649 : List (Fin 29) := [4,9,11,14,16,21,24]
private noncomputable def box650 : List (Fin 29) := [1,8,10,14,19,22,28]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(2320,box16),(2842,box633),(116,box634),(406,box635),(29,box636),(667,box637),(1508,box638),(174,box639),(522,box640),(638,box641),(522,box18),(145,box642),(145,box643),(261,box644),(116,box645),(116,box646),(580,box647),(203,box648),(116,box649),(348,box650)] [] 2842
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box651 : List (Fin 29) := [2,5,9,15,18,21,22]
private noncomputable def pos97 := box651 :: pos95
private noncomputable def neg97 := box651 :: neg0
private noncomputable def mask97 : Nat := unionDigits% 29 1 1 mask59 [2,4,7,14,17,21,24] [3,4,8,12,14,19,24] [1,2,7,10,16,25,27] [2,3,6,10,15,19,28] [4,6,7,10,12,16,25] [1,4,6,13,18,23,27] [2,5,6,13,18,21,25] [2,5,9,15,18,21,22]
private theorem cached97 : fullMask 1 box651 ||| mask95 = mask97 := by decide +kernel
private theorem eq97 : fullUnion 1 pos97 = mask97 := (congrArg (fun a => fullMask 1 box651 ||| a) eq95).trans cached97
private noncomputable def box652 : List (Fin 29) := [3,6,12,14,16,24,25]
private noncomputable def box653 : List (Fin 29) := [1,7,11,15,17,25,27]
private noncomputable def box654 : List (Fin 29) := [1,7,10,16,18,24,27]
private noncomputable def box655 : List (Fin 29) := [6,8,10,13,17,20,24]
private noncomputable def box656 : List (Fin 29) := [4,6,10,13,17,23,25]
private noncomputable def box657 : List (Fin 29) := [4,7,10,14,17,22,24]
private noncomputable def box658 : List (Fin 29) := [1,7,12,13,16,25,28]
private noncomputable def box659 : List (Fin 29) := [4,8,12,14,16,19,25]
private noncomputable def box660 : List (Fin 29) := [4,6,10,15,16,19,27]
private noncomputable def box661 : List (Fin 29) := [4,7,11,14,16,19,26]
private noncomputable def box662 : List (Fin 29) := [1,9,12,14,17,24,27]
private noncomputable def box663 : List (Fin 29) := [1,6,14,16,19,22,27]
private noncomputable def box664 : List (Fin 29) := [4,6,12,14,17,19,26]
private noncomputable def box665 : List (Fin 29) := [1,6,12,15,17,23,28]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(899,box16),(1015,box651),(116,box652),(493,box490),(87,box653),(116,box654),(29,box655),(551,box656),(145,box168),(29,box657),(87,box658),(87,box659),(116,box660),(58,box661),(87,box18),(87,box662),(116,box663),(29,box664),(29,box665),(29,box17)] [] 1015
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box666 : List (Fin 29) := [1,4,9,13,18,22,26]
private noncomputable def pos99 := box666 :: pos97
private noncomputable def neg99 := box666 :: neg0
private noncomputable def mask99 := fullMask 1 box666 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box666 ||| a) eq97
private noncomputable def box667 : List (Fin 29) := [2,7,13,15,17,23,25]
private noncomputable def box668 : List (Fin 29) := [5,6,12,15,17,19,25]
private noncomputable def box669 : List (Fin 29) := [6,7,10,14,16,21,24]
private noncomputable def box670 : List (Fin 29) := [5,7,10,15,16,21,24]
private noncomputable def box671 : List (Fin 29) := [5,6,11,15,16,23,24]
private noncomputable def box672 : List (Fin 29) := [2,6,10,15,16,21,28]
private noncomputable def box673 : List (Fin 29) := [2,6,10,12,16,23,28]
private noncomputable def box674 : List (Fin 29) := [2,5,12,18,19,23,25]
private noncomputable def box675 : List (Fin 29) := [3,6,12,16,19,21,24]
private noncomputable def box676 : List (Fin 29) := [6,7,12,15,18,19,23]
private noncomputable def box677 : List (Fin 29) := [2,8,10,14,19,23,25]
private noncomputable def box678 : List (Fin 29) := [2,5,10,14,17,24,27]
private noncomputable def box679 : List (Fin 29) := [5,6,12,14,17,21,24]
private noncomputable def box680 : List (Fin 29) := [2,5,10,16,17,23,27]
private noncomputable def box681 : List (Fin 29) := [6,7,11,14,17,19,24]
private noncomputable def box682 : List (Fin 29) := [2,7,10,17,19,22,25]
private noncomputable def box683 : List (Fin 29) := [2,7,12,16,19,21,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(696,box16),(261,box667),(116,box668),(841,box666),(58,box669),(232,box670),(58,box671),(87,box672),(29,box673),(58,box674),(116,box675),(58,box676),(116,box18),(116,box677),(58,box678),(232,box679),(29,box680),(58,box681),(58,box682),(87,box683)] [] 812
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box684 : List (Fin 29) := [1,7,10,12,14,19,27]
private noncomputable def pos101 := box684 :: pos99
private noncomputable def neg101 := box684 :: neg0
private noncomputable def mask101 := fullMask 1 box684 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box684 ||| a) eq99
private noncomputable def box685 : List (Fin 29) := [3,6,13,16,18,21,24]
private noncomputable def box686 : List (Fin 29) := [2,5,6,16,20,24,28]
private noncomputable def box687 : List (Fin 29) := [2,5,8,15,17,23,28]
private noncomputable def box688 : List (Fin 29) := [4,5,9,16,18,23,25]
private noncomputable def box689 : List (Fin 29) := [2,5,11,15,21,24,25]
private noncomputable def box690 : List (Fin 29) := [2,6,12,15,20,22,25]
private noncomputable def box691 : List (Fin 29) := [4,5,11,15,17,22,25]
private noncomputable def box692 : List (Fin 29) := [4,5,10,15,18,22,25]
private noncomputable def box693 : List (Fin 29) := [2,6,14,18,20,22,24]
private noncomputable def box694 : List (Fin 29) := [4,7,9,16,17,22,24]
private noncomputable def box695 : List (Fin 29) := [2,6,13,15,18,23,25]
private noncomputable def box696 : List (Fin 29) := [2,4,14,17,21,23,25]
private noncomputable def box697 : List (Fin 29) := [2,4,9,13,21,23,28]
private noncomputable def box698 : List (Fin 29) := [4,6,11,16,18,20,24]
private noncomputable def box699 : List (Fin 29) := [2,9,13,15,17,21,25]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(435,box17),(928,box16),(1218,box684),(290,box685),(58,box686),(58,box687),(232,box688),(58,box689),(174,box690),(87,box691),(145,box692),(174,box693),(493,box694),(377,box695),(87,box696),(29,box697),(145,box291),(145,box698),(58,box699)] [(145,box4)] 1218
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box700 : List (Fin 29) := [4,6,9,13,16,19,23]
private noncomputable def pos103 := box700 :: pos101
private noncomputable def neg103 := box700 :: neg0
private noncomputable def mask103 := fullMask 1 box700 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box700 ||| a) eq101
private noncomputable def box701 : List (Fin 29) := [2,7,10,14,17,21,27]
private noncomputable def box702 : List (Fin 29) := [1,10,13,15,18,24,25]
private noncomputable def box703 : List (Fin 29) := [1,10,14,17,18,22,25]
private noncomputable def box704 : List (Fin 29) := [1,7,10,12,22,24,27]
private noncomputable def box705 : List (Fin 29) := [1,7,11,15,19,22,27]
private noncomputable def box706 : List (Fin 29) := [1,5,11,14,21,24,27]
private noncomputable def box707 : List (Fin 29) := [1,5,12,17,18,22,28]
private noncomputable def box708 : List (Fin 29) := [2,7,12,14,18,22,25]
private noncomputable def box709 : List (Fin 29) := [2,5,9,15,17,24,27]
private noncomputable def box710 : List (Fin 29) := [1,5,8,18,21,24,27]
private noncomputable def box711 : List (Fin 29) := [2,5,10,15,21,24,25]
private noncomputable def box712 : List (Fin 29) := [5,7,10,12,17,21,24]
private noncomputable def box713 : List (Fin 29) := [3,7,10,14,17,21,25]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(116,box17),(899,box16),(203,box701),(1015,box700),(58,box702),(232,box703),(58,box704),(116,box705),(319,box706),(116,box707),(493,box708),(203,box709),(116,box710),(116,box711),(29,box712),(116,box713)] [] 1015
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box714 : List (Fin 29) := [2,5,12,14,16,22,25]
private noncomputable def pos105 := box714 :: pos103
private noncomputable def neg105 := box714 :: neg0
private noncomputable def mask105 := fullMask 1 box714 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box714 ||| a) eq103
private noncomputable def box715 : List (Fin 29) := [1,5,7,17,19,23,28]
private noncomputable def box716 : List (Fin 29) := [1,7,9,15,17,22,28]
private noncomputable def box717 : List (Fin 29) := [2,6,10,17,19,21,25]
private noncomputable def box718 : List (Fin 29) := [4,6,9,10,18,21,27]
private noncomputable def box719 : List (Fin 29) := [1,5,13,17,18,22,27]
private noncomputable def box720 : List (Fin 29) := [1,6,10,14,18,24,27]
private noncomputable def box721 : List (Fin 29) := [1,6,10,13,20,23,27]
private noncomputable def box722 : List (Fin 29) := [1,4,13,16,18,24,27]
private noncomputable def box723 : List (Fin 29) := [5,9,12,15,17,19,21]
private noncomputable def box724 : List (Fin 29) := [3,7,14,15,17,19,24]
private noncomputable def box725 : List (Fin 29) := [4,9,12,15,17,18,23]
private noncomputable def box726 : List (Fin 29) := [4,7,13,16,17,19,23]
private noncomputable def box727 : List (Fin 29) := [1,7,12,17,20,23,24]
private noncomputable def box728 : List (Fin 29) := [4,7,9,12,18,21,25]
private noncomputable def box729 : List (Fin 29) := [1,7,9,13,19,24,27]
private noncomputable def box730 : List (Fin 29) := [2,8,12,15,17,21,24]
private noncomputable def box731 : List (Fin 29) := [4,7,10,15,18,21,23]
private noncomputable def box732 : List (Fin 29) := [4,6,11,13,17,22,24]
private noncomputable def box733 : List (Fin 29) := [3,6,9,15,19,23,24]
private noncomputable def box734 : List (Fin 29) := [4,6,10,13,18,22,24]
private noncomputable def box735 : List (Fin 29) := [1,6,8,15,19,24,27]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(29,box715),(174,box716),(2842,box16),(493,box717),(2407,box714),(435,box718),(145,box719),(667,box720),(319,box721),(29,box722),(261,box723),(58,box724),(493,box725),(609,box726),(232,box727),(145,box728),(783,box729),(145,box730),(1015,box731),(203,box732),(145,box733),(116,box734),(667,box735),(203,box17)] [] 3045
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box736 : List (Fin 29) := [1,6,12,17,18,22,25]
private noncomputable def box737 : List (Fin 29) := [1,6,12,15,18,23,25]
private noncomputable def box738 : List (Fin 29) := [1,6,12,14,17,23,26]
private noncomputable def box739 : List (Fin 29) := [1,6,11,15,19,21,26]
private noncomputable def box740 : List (Fin 29) := [1,8,14,16,18,19,25]
private noncomputable def box741 : List (Fin 29) := [2,3,5,13,17,27,28]
private noncomputable def box742 : List (Fin 29) := [2,3,4,17,21,24,28]
private noncomputable def box743 : List (Fin 29) := [2,3,4,15,19,26,28]
private noncomputable def box744 : List (Fin 29) := [0,6,12,13,15,26,28]
private noncomputable def box745 : List (Fin 29) := [0,8,9,14,16,25,28]
private noncomputable def box746 : List (Fin 29) := [7,8,9,12,13,20,24]
private noncomputable def box747 : List (Fin 29) := [7,8,10,12,13,20,23]
private noncomputable def box748 : List (Fin 29) := [6,9,10,13,14,20,21]
private noncomputable def box749 : List (Fin 29) := [0,5,14,15,22,24,26]
private noncomputable def box750 : List (Fin 29) := [0,5,10,19,21,23,27]
private noncomputable def box751 : List (Fin 29) := [0,5,9,16,22,24,27]
private noncomputable def box752 : List (Fin 29) := [3,4,7,10,16,22,28]
private noncomputable def box753 : List (Fin 29) := [3,4,9,11,17,22,27]
private noncomputable def box754 : List (Fin 29) := [3,5,7,11,17,21,27]
private noncomputable def box755 : List (Fin 29) := [4,7,11,13,17,19,23]
private noncomputable def box756 : List (Fin 29) := [2,8,10,14,17,20,25]
private noncomputable def box757 : List (Fin 29) := [2,9,10,12,17,21,25]
private noncomputable def box758 : List (Fin 29) := [2,8,10,15,17,20,24]
private noncomputable def box759 : List (Fin 29) := [2,9,11,13,17,20,24]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(1392,box736),(2697,box737),(3654,box738),(5887,box739),(3016,box740),(2059,box741),(3857,box742),(2349,box743),(2697,box744),(2494,box745),(1450,box746),(3654,box747),(348,box748),(2059,box749),(1450,box750),(7946,box751),(3190,box752),(2059,box753),(3132,box754),(5191,box755),(5075,box756),(1972,box757),(957,box758),(377,box759)] [] 16646
private theorem checked107 : leaf107.checkCount tally 6 376740 mask105 pos105 neg0 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq105 checked107
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg0 := SignCertificate.splitExcludes box714 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg0 := SignCertificate.splitExcludes box700 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg0 := SignCertificate.splitExcludes box684 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg0 := SignCertificate.splitExcludes box666 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg0 := SignCertificate.splitExcludes box651 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg0 := SignCertificate.splitExcludes box633 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg0 := SignCertificate.splitExcludes box617 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg0 := SignCertificate.splitExcludes box607 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg0 := SignCertificate.splitExcludes box593 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg0 := SignCertificate.splitExcludes box577 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg0 := SignCertificate.splitExcludes box567 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos59 neg0 := SignCertificate.splitExcludes box553 (by decide) ok85 ok84
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg0 := SignCertificate.splitExcludes box394 (by decide) ok83 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg0 := SignCertificate.splitExcludes box387 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg0 := SignCertificate.splitExcludes box375 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg0 := SignCertificate.splitExcludes box357 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg0 := SignCertificate.splitExcludes box340 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box329 (by decide) ok51 ok50
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box32 (by decide) ok49 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box19 (by decide) ok3 ok2
private noncomputable def box760 : List (Fin 29) := [1,4,9,15,18,21,24]
private noncomputable def pos108 := box760 :: pos0
private noncomputable def neg108 := box760 :: seedNeg
private noncomputable def mask108 := fullMask 1 box760 ||| mask0
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box760 ||| a) eq0
private noncomputable def box761 : List (Fin 29) := [2,7,11,12,17,23,28]
private noncomputable def box762 : List (Fin 29) := [5,8,12,13,16,22,25]
private noncomputable def box763 : List (Fin 29) := [6,7,10,14,17,19,27]
private noncomputable def box764 : List (Fin 29) := [3,7,13,14,17,20,27]
private noncomputable def box765 : List (Fin 29) := [4,6,11,14,16,23,26]
private noncomputable def box766 : List (Fin 29) := [6,7,12,13,16,23,25]
private noncomputable def box767 : List (Fin 29) := [5,7,12,13,14,23,27]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(29,box761),(174,box16),(29,box762),(348,box760),(58,box763),(29,box764),(29,box70),(29,box17),(29,box765),(29,box766),(58,box767)] [] 203
private theorem checked109 : leaf109.checkCount tally 6 376740 mask0 pos0 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos0 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq0 checked109
private noncomputable def box768 : List (Fin 29) := [1,4,6,10,15,22,27]
private noncomputable def pos110 := box768 :: pos108
private noncomputable def neg110 := box768 :: seedNeg
private noncomputable def mask110 := fullMask 1 box768 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box768 ||| a) eq108
private noncomputable def box769 : List (Fin 29) := [2,7,9,13,17,23,28]
private noncomputable def box770 : List (Fin 29) := [2,8,13,15,19,24,25]
private noncomputable def box771 : List (Fin 29) := [6,7,11,14,18,20,25]
private noncomputable def box772 : List (Fin 29) := [3,10,13,16,19,21,24]
private noncomputable def box773 : List (Fin 29) := [7,10,12,16,18,19,24]
private noncomputable def box774 : List (Fin 29) := [8,9,12,16,18,19,24]
private noncomputable def box775 : List (Fin 29) := [3,9,12,14,19,21,25]
private noncomputable def box776 : List (Fin 29) := [2,7,12,14,17,21,28]
private noncomputable def box777 : List (Fin 29) := [3,8,13,17,19,20,25]
private noncomputable def box778 : List (Fin 29) := [3,10,12,14,18,21,25]
private noncomputable def box779 : List (Fin 29) := [9,11,13,14,18,19,24]
private noncomputable def box780 : List (Fin 29) := [2,9,14,16,18,23,25]
private noncomputable def box781 : List (Fin 29) := [2,9,12,17,18,24,25]
private noncomputable def box782 : List (Fin 29) := [7,9,14,15,18,19,24]
private noncomputable def box783 : List (Fin 29) := [7,9,12,14,17,20,24]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(58,box769),(5771,box768),(1711,box16),(609,box770),(58,box771),(2349,box17),(58,box772),(348,box773),(522,box774),(1015,box775),(580,box776),(1218,box777),(58,box778),(116,box779),(638,box780),(464,box781),(174,box782),(1073,box783)] [] 4060
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box784 : List (Fin 29) := [1,2,6,7,11,25,28]
private noncomputable def pos112 := box784 :: pos110
private noncomputable def neg112 := box784 :: seedNeg
private noncomputable def mask112 := fullMask 1 box784 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box784 ||| a) eq110
private noncomputable def box785 : List (Fin 29) := [3,8,12,15,17,19,27]
private noncomputable def box786 : List (Fin 29) := [4,9,13,15,19,20,24]
private noncomputable def box787 : List (Fin 29) := [4,10,12,16,18,20,24]
private noncomputable def box788 : List (Fin 29) := [7,10,15,16,18,21,22]
private noncomputable def box789 : List (Fin 29) := [3,8,9,15,19,20,27]
private noncomputable def box790 : List (Fin 29) := [3,8,10,14,16,21,27]
private noncomputable def box791 : List (Fin 29) := [4,9,11,14,18,22,24]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box784),(58,box785),(203,box17),(58,box786),(87,box787),(29,box788),(58,box789),(87,box790),(58,box791)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box792 : List (Fin 29) := [0,6,11,13,16,23,28]
private noncomputable def pos114 := box792 :: pos112
private noncomputable def neg114 := box792 :: seedNeg
private noncomputable def mask114 := fullMask 1 box792 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box792 ||| a) eq112
private noncomputable def box793 : List (Fin 29) := [1,2,9,12,19,21,27]
private noncomputable def pos115 := box793 :: pos112
private noncomputable def neg115 := box793 :: neg114
private noncomputable def mask115 := fullMask 1 box793 ||| mask112
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box793 ||| a) eq112
private noncomputable def box794 : List (Fin 29) := [5,7,10,15,18,23,24]
private noncomputable def box795 : List (Fin 29) := [5,8,10,15,17,20,25]
private noncomputable def box796 : List (Fin 29) := [3,5,14,17,20,22,25]
private noncomputable def box797 : List (Fin 29) := [4,7,12,15,18,20,25]
private noncomputable def box798 : List (Fin 29) := [3,6,12,14,17,22,26]
private noncomputable def box799 : List (Fin 29) := [4,6,10,14,18,23,25]
private noncomputable def box800 : List (Fin 29) := [4,7,13,14,16,22,25]
private noncomputable def box801 : List (Fin 29) := [3,8,10,15,17,23,25]
private noncomputable def box802 : List (Fin 29) := [4,7,10,14,17,23,25]
private noncomputable def box803 : List (Fin 29) := [4,5,10,13,18,24,26]
private noncomputable def box804 : List (Fin 29) := [5,7,10,16,18,22,24]
private noncomputable def box805 : List (Fin 29) := [3,5,8,16,20,24,26]
private noncomputable def box806 : List (Fin 29) := [4,8,14,15,19,20,24]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(1131,box16),(1305,box792),(2436,box793),(58,box794),(406,box795),(232,box796),(522,box797),(464,box17),(580,box798),(551,box799),(435,box800),(348,box801),(406,box802),(116,box803),(1015,box804),(145,box805),(174,box200),(232,box806)] [(464,box18)] 2436
private theorem checked116 : leaf116.checkCount tally 6 376740 mask112 pos112 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos112 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq112 checked116
private noncomputable def box807 : List (Fin 29) := [1,7,9,12,16,19,25]
private noncomputable def pos117 := box807 :: pos115
private noncomputable def neg117 := box807 :: neg114
private noncomputable def mask117 := fullMask 1 box807 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box807 ||| a) eq115
private noncomputable def box808 : List (Fin 29) := [2,4,12,13,22,23,28]
private noncomputable def box809 : List (Fin 29) := [3,4,11,17,20,22,27]
private noncomputable def box810 : List (Fin 29) := [4,6,12,14,21,23,24]
private noncomputable def box811 : List (Fin 29) := [4,6,13,18,20,21,24]
private noncomputable def box812 : List (Fin 29) := [2,6,13,15,21,22,26]
private noncomputable def box813 : List (Fin 29) := [4,9,10,15,18,22,24]
private noncomputable def box814 : List (Fin 29) := [3,5,10,14,18,22,27]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(116,box16),(145,box17),(319,box807),(29,box808),(29,box809),(29,box810),(58,box811),(58,box792),(58,box812),(58,box813),(58,box814)] [(116,box18)] 203
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box815 : List (Fin 29) := [3,4,8,12,15,19,22]
private noncomputable def pos119 := box815 :: pos117
private noncomputable def neg119 := box815 :: neg114
private noncomputable def mask119 := fullMask 1 box815 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box815 ||| a) eq117
private noncomputable def box816 : List (Fin 29) := [2,7,8,13,17,24,28]
private noncomputable def box817 : List (Fin 29) := [1,10,12,13,18,24,28]
private noncomputable def box818 : List (Fin 29) := [1,6,10,18,20,25,27]
private noncomputable def box819 : List (Fin 29) := [2,6,10,14,21,24,26]
private noncomputable def box820 : List (Fin 29) := [2,7,10,16,20,21,27]
private noncomputable def box821 : List (Fin 29) := [2,7,10,15,17,23,27]
private noncomputable def box822 : List (Fin 29) := [2,8,9,14,21,24,26]
private noncomputable def box823 : List (Fin 29) := [2,7,9,13,18,25,27]
private noncomputable def box824 : List (Fin 29) := [2,8,10,16,17,25,26]
private noncomputable def box825 : List (Fin 29) := [2,7,11,16,20,24,25]
private noncomputable def box826 : List (Fin 29) := [2,9,10,18,20,23,25]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(551,box16),(4176,box815),(290,box816),(58,box817),(2755,box792),(1885,box818),(261,box819),(522,box820),(377,box821),(2059,box17),(435,box822),(870,box823),(348,box824),(348,box825),(203,box826)] [] 3654
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box827 : List (Fin 29) := [0,6,10,12,19,25,27]
private noncomputable def pos121 := box827 :: pos119
private noncomputable def neg121 := box827 :: neg114
private noncomputable def mask121 : Nat := unionDigits% 29 1 1 seedMask [0,10,12,16,20,22,25] [1,4,9,15,18,21,24] [1,4,6,10,15,22,27] [1,2,6,7,11,25,28] [1,2,9,12,19,21,27] [1,7,9,12,16,19,25] [3,4,8,12,15,19,22] [0,6,10,12,19,25,27]
private theorem cached121 : fullMask 1 box827 ||| mask119 = mask121 := by decide +kernel
private theorem eq121 : fullUnion 1 pos121 = mask121 := (congrArg (fun a => fullMask 1 box827 ||| a) eq119).trans cached121
private noncomputable def box828 : List (Fin 29) := [0,6,10,13,18,24,27]
private noncomputable def pos122 := box828 :: pos119
private noncomputable def neg122 := box828 :: neg121
private noncomputable def mask122 : Nat := unionDigits% 29 1 1 seedMask [0,10,12,16,20,22,25] [1,4,9,15,18,21,24] [1,4,6,10,15,22,27] [1,2,6,7,11,25,28] [1,2,9,12,19,21,27] [1,7,9,12,16,19,25] [3,4,8,12,15,19,22] [0,6,10,13,18,24,27]
private theorem cached122 : fullMask 1 box828 ||| mask119 = mask122 := by decide +kernel
private theorem eq122 : fullUnion 1 pos122 = mask122 := (congrArg (fun a => fullMask 1 box828 ||| a) eq119).trans cached122
private noncomputable def box829 : List (Fin 29) := [1,4,9,13,18,21,26]
private noncomputable def pos123 := box829 :: pos119
private noncomputable def neg123 := box829 :: neg122
private noncomputable def mask123 : Nat := unionDigits% 29 1 1 seedMask [0,10,12,16,20,22,25] [1,4,9,15,18,21,24] [1,4,6,10,15,22,27] [1,2,6,7,11,25,28] [1,2,9,12,19,21,27] [1,7,9,12,16,19,25] [3,4,8,12,15,19,22] [1,4,9,13,18,21,26]
private theorem cached123 : fullMask 1 box829 ||| mask119 = mask123 := by decide +kernel
private theorem eq123 : fullUnion 1 pos123 = mask123 := (congrArg (fun a => fullMask 1 box829 ||| a) eq119).trans cached123
private noncomputable def box830 : List (Fin 29) := [3,9,11,16,19,20,25]
private noncomputable def box831 : List (Fin 29) := [5,7,12,15,19,20,24]
private noncomputable def box832 : List (Fin 29) := [2,8,10,12,19,23,27]
private noncomputable def box833 : List (Fin 29) := [3,8,12,15,17,21,25]
private noncomputable def box834 : List (Fin 29) := [3,8,12,17,19,21,24]
private noncomputable def box835 : List (Fin 29) := [2,7,11,15,17,22,27]
private noncomputable def box836 : List (Fin 29) := [2,8,11,12,17,22,28]
private noncomputable def box837 : List (Fin 29) := [2,8,12,15,19,23,25]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(29,box16),(1479,box829),(87,box830),(145,box831),(754,box792),(29,box832),(290,box828),(377,box827),(319,box833),(377,box834),(58,box835),(29,box836),(29,box837)] [(638,box4)] 812
private theorem checked124 : leaf124.checkCount tally 6 376740 mask119 pos119 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos119 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq119 checked124
private noncomputable def box838 : List (Fin 29) := [4,7,8,10,14,18,21]
private noncomputable def pos125 := box838 :: pos123
private noncomputable def neg125 := box838 :: neg122
private noncomputable def mask125 := fullMask 1 box838 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box838 ||| a) eq123
private noncomputable def box839 : List (Fin 29) := [2,9,15,16,17,23,25]
private noncomputable def box840 : List (Fin 29) := [2,5,11,16,19,22,27]
private noncomputable def box841 : List (Fin 29) := [3,5,14,17,19,22,25]
private noncomputable def box842 : List (Fin 29) := [2,5,14,16,22,24,25]
private noncomputable def box843 : List (Fin 29) := [2,6,13,16,20,23,25]
private noncomputable def box844 : List (Fin 29) := [2,3,12,16,20,24,28]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(145,box16),(203,box838),(58,box839),(116,box828),(29,box827),(29,box840),(87,box17),(29,box841),(29,box792),(58,box842),(29,box843),(29,box844)] [] 203
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box845 : List (Fin 29) := [2,3,7,9,15,19,28]
private noncomputable def pos127 := box845 :: pos125
private noncomputable def neg127 := box845 :: neg122
private noncomputable def mask127 := fullMask 1 box845 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box845 ||| a) eq125
private noncomputable def box846 : List (Fin 29) := [4,8,11,12,18,22,25]
private noncomputable def box847 : List (Fin 29) := [4,8,10,14,16,22,25]
private noncomputable def box848 : List (Fin 29) := [4,8,12,15,18,20,24]
private noncomputable def box849 : List (Fin 29) := [8,11,12,15,19,20,22]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(203,box845),(203,box17),(29,box827),(174,box828),(87,box846),(87,box847),(29,box848),(29,box849)] [] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box850 : List (Fin 29) := [2,5,8,15,18,20,23]
private noncomputable def pos129 := box850 :: pos127
private noncomputable def neg129 := box850 :: neg122
private noncomputable def mask129 := fullMask 1 box850 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box850 ||| a) eq127
private noncomputable def box851 : List (Fin 29) := [4,7,11,14,16,22,25]
private noncomputable def box852 : List (Fin 29) := [1,9,14,16,19,22,27]
private noncomputable def box853 : List (Fin 29) := [4,7,10,15,17,21,25]
private noncomputable def box854 : List (Fin 29) := [3,8,12,13,17,22,25]
private noncomputable def box855 : List (Fin 29) := [4,7,12,14,17,19,26]
private noncomputable def box856 : List (Fin 29) := [1,4,12,17,22,25,27]
private noncomputable def box857 : List (Fin 29) := [3,7,11,14,16,22,26]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(145,box16),(203,box850),(58,box792),(87,box851),(145,box828),(29,box852),(58,box853),(29,box854),(29,box855),(29,box856),(29,box857)] [] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box858 : List (Fin 29) := [1,5,7,13,15,21,27]
private noncomputable def pos131 := box858 :: pos129
private noncomputable def neg131 := box858 :: neg122
private noncomputable def mask131 := fullMask 1 box858 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box858 ||| a) eq129
private noncomputable def box859 : List (Fin 29) := [4,9,10,14,17,22,24]
private noncomputable def box860 : List (Fin 29) := [2,6,12,17,19,23,25]
private noncomputable def box861 : List (Fin 29) := [3,10,14,15,18,20,24]
private noncomputable def box862 : List (Fin 29) := [4,9,13,15,16,19,25]
private noncomputable def box863 : List (Fin 29) := [2,7,11,16,18,22,26]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(174,box16),(203,box858),(174,box859),(174,box860),(29,box861),(29,box862),(29,box792),(29,box863)] [] 203
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box864 : List (Fin 29) := [2,5,8,12,16,22,25]
private noncomputable def pos133 := box864 :: pos131
private noncomputable def neg133 := box864 :: neg122
private noncomputable def mask133 := fullMask 1 box864 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box864 ||| a) eq131
private noncomputable def box865 : List (Fin 29) := [1,7,14,16,19,21,28]
private noncomputable def box866 : List (Fin 29) := [3,9,14,17,18,21,23]
private noncomputable def box867 : List (Fin 29) := [4,7,14,15,19,21,23]
private noncomputable def box868 : List (Fin 29) := [4,7,12,15,17,21,24]
private noncomputable def box869 : List (Fin 29) := [4,7,11,14,17,19,26]
private noncomputable def box870 : List (Fin 29) := [4,10,13,16,17,20,23]
private noncomputable def box871 : List (Fin 29) := [1,6,13,16,19,23,27]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(203,box864),(174,box828),(174,box16),(29,box865),(29,box866),(116,box867),(29,box868),(29,box869),(29,box870),(29,box871)] [] 203
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box872 : List (Fin 29) := [1,2,7,9,17,26,28]
private noncomputable def pos135 := box872 :: pos133
private noncomputable def neg135 := box872 :: neg122
private noncomputable def mask135 := fullMask 1 box872 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box872 ||| a) eq133
private noncomputable def box873 : List (Fin 29) := [1,5,12,16,21,23,27]
private noncomputable def box874 : List (Fin 29) := [3,6,11,15,19,21,25]
private noncomputable def box875 : List (Fin 29) := [3,5,12,15,20,22,25]
private noncomputable def box876 : List (Fin 29) := [3,5,14,16,20,21,25]
private noncomputable def box877 : List (Fin 29) := [3,9,13,15,18,21,23]
private noncomputable def box878 : List (Fin 29) := [4,10,11,14,19,20,23]
private noncomputable def box879 : List (Fin 29) := [4,10,12,14,16,22,23]
private noncomputable def box880 : List (Fin 29) := [3,8,11,16,19,22,23]
private noncomputable def box881 : List (Fin 29) := [4,8,11,14,19,21,23]
private noncomputable def box882 : List (Fin 29) := [4,7,12,14,16,20,25]
private noncomputable def box883 : List (Fin 29) := [4,8,13,15,17,20,23]
private noncomputable def box884 : List (Fin 29) := [2,5,11,15,19,22,27]
private noncomputable def box885 : List (Fin 29) := [5,8,11,15,16,21,23]
private noncomputable def box886 : List (Fin 29) := [4,8,11,14,16,21,24]
private noncomputable def box887 : List (Fin 29) := [4,9,13,16,18,21,22]
private noncomputable def box888 : List (Fin 29) := [4,10,12,16,18,21,22]
private noncomputable def box889 : List (Fin 29) := [4,11,12,16,19,20,22]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(58,box873),(899,box828),(957,box872),(58,box874),(609,box875),(145,box876),(29,box877),(29,box878),(58,box792),(29,box879),(174,box880),(377,box881),(145,box659),(58,box882),(58,box17),(116,box883),(58,box884),(87,box885),(116,box886),(29,box887),(58,box888),(58,box889)] [] 1015
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box890 : List (Fin 29) := [2,5,14,15,17,21,23]
private noncomputable def pos137 := box890 :: pos135
private noncomputable def neg137 := box890 :: neg122
private noncomputable def mask137 := fullMask 1 box890 ||| mask135
private theorem eq137 : fullUnion 1 pos137 = mask137 := congrArg (fun a => fullMask 1 box890 ||| a) eq135
private noncomputable def box891 : List (Fin 29) := [3,8,9,13,19,22,25]
private noncomputable def box892 : List (Fin 29) := [4,7,12,13,16,22,24]
private noncomputable def box893 : List (Fin 29) := [4,7,9,15,16,22,25]
private noncomputable def box894 : List (Fin 29) := [4,9,12,16,18,20,22]
private noncomputable def box895 : List (Fin 29) := [1,7,9,12,19,24,28]
private noncomputable def box896 : List (Fin 29) := [4,7,12,16,17,19,24]
private noncomputable def box897 : List (Fin 29) := [4,7,9,11,19,21,26]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(87,box827),(116,box828),(174,box16),(29,box891),(203,box890),(29,box892),(58,box893),(29,box894),(29,box895),(29,box896),(29,box489),(29,box897)] [] 203
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box898 : List (Fin 29) := [1,2,15,18,21,22,26]
private noncomputable def pos139 := box898 :: pos137
private noncomputable def neg139 := box898 :: neg122
private noncomputable def mask139 : Nat := unionDigits% 29 1 1 mask123 [4,7,8,10,14,18,21] [2,3,7,9,15,19,28] [2,5,8,15,18,20,23] [1,5,7,13,15,21,27] [2,5,8,12,16,22,25] [1,2,7,9,17,26,28] [2,5,14,15,17,21,23] [1,2,15,18,21,22,26]
private theorem cached139 : fullMask 1 box898 ||| mask137 = mask139 := by decide +kernel
private theorem eq139 : fullUnion 1 pos139 = mask139 := (congrArg (fun a => fullMask 1 box898 ||| a) eq137).trans cached139
private noncomputable def box899 : List (Fin 29) := [3,9,10,13,17,20,25]
private noncomputable def box900 : List (Fin 29) := [4,8,9,12,15,23,25]
private noncomputable def box901 : List (Fin 29) := [5,7,10,12,17,19,25]
private noncomputable def box902 : List (Fin 29) := [2,4,11,14,19,23,27]
private noncomputable def box903 : List (Fin 29) := [4,7,10,12,16,21,25]
private noncomputable def box904 : List (Fin 29) := [4,8,11,14,16,19,24]
private noncomputable def box905 : List (Fin 29) := [5,7,12,13,17,20,23]
private noncomputable def box906 : List (Fin 29) := [5,7,9,14,17,20,24]
private noncomputable def box907 : List (Fin 29) := [5,9,12,14,17,19,22]
private noncomputable def box908 : List (Fin 29) := [3,9,12,14,16,19,25]
private noncomputable def box909 : List (Fin 29) := [1,5,9,14,20,23,28]
private noncomputable def box910 : List (Fin 29) := [3,5,8,13,17,23,27]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(58,box792),(174,box898),(116,box16),(29,box899),(29,box900),(145,box828),(29,box901),(29,box902),(116,box903),(29,box904),(29,box905),(29,box906),(58,box907),(29,box908),(29,box909),(29,box910)] [(87,box4),(29,box18)] 203
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box911 : List (Fin 29) := [1,6,9,12,19,23,27]
private noncomputable def pos141 := box911 :: pos139
private noncomputable def neg141 := box911 :: neg122
private noncomputable def mask141 := fullMask 1 box911 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box911 ||| a) eq139
private noncomputable def box912 : List (Fin 29) := [2,9,12,15,18,20,25]
private noncomputable def box913 : List (Fin 29) := [1,5,11,15,20,24,26]
private noncomputable def box914 : List (Fin 29) := [4,7,11,14,18,21,22]
private noncomputable def box915 : List (Fin 29) := [1,5,9,12,18,24,28]
private noncomputable def box916 : List (Fin 29) := [1,5,7,12,21,24,28]
private noncomputable def box917 : List (Fin 29) := [3,7,12,14,16,19,25]
private noncomputable def box918 : List (Fin 29) := [3,7,12,15,17,19,24]
private noncomputable def box919 : List (Fin 29) := [4,6,8,15,18,20,25]
private noncomputable def box920 : List (Fin 29) := [4,8,10,14,16,18,24]
private noncomputable def box921 : List (Fin 29) := [4,6,10,14,16,21,24]
private noncomputable def box922 : List (Fin 29) := [3,5,10,13,19,22,25]
private noncomputable def box923 : List (Fin 29) := [2,8,11,15,17,22,25]
private noncomputable def box924 : List (Fin 29) := [3,5,11,15,17,22,25]
private noncomputable def box925 : List (Fin 29) := [2,5,11,14,17,22,27]
private noncomputable def box926 : List (Fin 29) := [2,4,8,15,18,22,28]
private noncomputable def box927 : List (Fin 29) := [1,5,8,15,18,23,28]
private noncomputable def box928 : List (Fin 29) := [2,7,9,14,18,22,26]
private noncomputable def box929 : List (Fin 29) := [1,4,7,16,19,24,28]
private noncomputable def box930 : List (Fin 29) := [4,7,9,13,15,21,25]
private noncomputable def box931 : List (Fin 29) := [4,7,10,13,17,21,23]
private noncomputable def box932 : List (Fin 29) := [3,7,10,13,16,21,25]
private noncomputable def box933 : List (Fin 29) := [1,4,9,14,20,23,28]
private noncomputable def box934 : List (Fin 29) := [4,8,10,15,17,20,22]
private noncomputable def box935 : List (Fin 29) := [4,7,9,14,16,20,24]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(6409,box912),(145,box792),(2697,box913),(10411,box16),(928,box914),(493,box915),(1073,box916),(4060,box917),(1508,box918),(1073,box919),(1073,box920),(5974,box828),(6351,box921),(2233,box922),(4002,box923),(435,box924),(7569,box925),(4785,box926),(2030,box927),(12644,box911),(3422,box928),(5742,box929),(435,box930),(203,box931),(9657,box17),(7540,box932),(1508,box933),(2813,box934),(1276,box935)] [] 26187
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box936 : List (Fin 29) := [1,5,12,15,17,22,27]
private noncomputable def box937 : List (Fin 29) := [1,5,11,18,20,22,25]
private noncomputable def box938 : List (Fin 29) := [1,5,11,16,18,24,25]
private noncomputable def box939 : List (Fin 29) := [1,5,11,15,16,25,26]
private noncomputable def box940 : List (Fin 29) := [2,4,10,15,18,19,27]
private noncomputable def box941 : List (Fin 29) := [4,5,8,9,11,25,27]
private noncomputable def box942 : List (Fin 29) := [4,5,7,9,14,23,26]
private noncomputable def box943 : List (Fin 29) := [2,3,7,9,19,25,28]
private noncomputable def box944 : List (Fin 29) := [0,5,13,18,22,23,26]
private noncomputable def box945 : List (Fin 29) := [0,5,15,17,23,24,25]
private noncomputable def box946 : List (Fin 29) := [0,6,7,13,16,27,28]
private noncomputable def box947 : List (Fin 29) := [3,7,10,11,14,20,24]
private noncomputable def box948 : List (Fin 29) := [3,8,9,12,14,19,24]
private noncomputable def box949 : List (Fin 29) := [3,7,10,12,14,19,24]
private noncomputable def box950 : List (Fin 29) := [3,9,11,13,14,19,22]
private noncomputable def box951 : List (Fin 29) := [3,8,10,12,13,21,23]
private noncomputable def leaf143 : SignCertificate.Tree 29 := .leaf [(1827,box936),(1073,box937),(319,box938),(493,box939),(2204,box940),(377,box941),(667,box942),(580,box943),(1798,box17),(290,box944),(406,box945),(754,box946),(928,box947),(1566,box948),(29,box949),(58,box950),(87,box951)] [] 3248
private theorem checked143 : leaf143.checkCount tally 6 376740 mask141 pos141 neg122 := by decide +kernel
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf143 thresholdOK eq141 checked143
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg122 := SignCertificate.splitExcludes box911 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg122 := SignCertificate.splitExcludes box898 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg122 := SignCertificate.splitExcludes box890 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg122 := SignCertificate.splitExcludes box872 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg122 := SignCertificate.splitExcludes box864 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg122 := SignCertificate.splitExcludes box858 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg122 := SignCertificate.splitExcludes box850 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg122 := SignCertificate.splitExcludes box845 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg122 := SignCertificate.splitExcludes box838 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos119 neg122 := SignCertificate.splitExcludes box829 (by decide) ok125 ok124
private noncomputable def box952 : List (Fin 29) := [1,9,12,14,17,20,22]
private noncomputable def pos144 := box952 :: pos122
private noncomputable def neg144 := box952 :: neg121
private noncomputable def mask144 := fullMask 1 box952 ||| mask122
private theorem eq144 : fullUnion 1 pos144 = mask144 := congrArg (fun a => fullMask 1 box952 ||| a) eq122
private noncomputable def box953 : List (Fin 29) := [4,5,11,15,19,22,25]
private noncomputable def box954 : List (Fin 29) := [3,7,8,15,16,23,27]
private noncomputable def box955 : List (Fin 29) := [4,7,10,13,16,24,25]
private noncomputable def box956 : List (Fin 29) := [2,5,14,16,21,24,25]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(174,box16),(29,box953),(377,box952),(29,box954),(174,box827),(174,box955),(145,box17),(29,box792),(29,box956)] [(203,box18),(116,box4)] 203
private theorem checked145 : leaf145.checkCount tally 6 376740 mask122 pos122 neg144 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos122 neg144 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq122 checked145
private noncomputable def box957 : List (Fin 29) := [2,7,10,12,16,20,22]
private noncomputable def pos146 := box957 :: pos144
private noncomputable def neg146 := box957 :: neg121
private noncomputable def mask146 := fullMask 1 box957 ||| mask144
private theorem eq146 : fullUnion 1 pos146 = mask146 := congrArg (fun a => fullMask 1 box957 ||| a) eq144
private noncomputable def box958 : List (Fin 29) := [1,9,11,15,19,24,27]
private noncomputable def box959 : List (Fin 29) := [3,5,9,14,18,24,26]
private noncomputable def box960 : List (Fin 29) := [1,5,14,15,18,24,28]
private noncomputable def box961 : List (Fin 29) := [4,6,9,15,18,22,25]
private noncomputable def box962 : List (Fin 29) := [1,4,13,17,19,24,28]
private noncomputable def box963 : List (Fin 29) := [1,4,11,18,22,25,27]
private noncomputable def box964 : List (Fin 29) := [1,4,9,16,21,25,28]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(58,box16),(319,box957),(29,box958),(145,box827),(29,box959),(116,box17),(58,box960),(87,box961),(29,box962),(29,box963),(58,box964)] [(116,box18)] 203
private theorem checked147 : leaf147.checkCount tally 6 376740 mask144 pos144 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos144 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq144 checked147
private noncomputable def box965 : List (Fin 29) := [2,4,7,10,12,16,28]
private noncomputable def pos148 := box965 :: pos146
private noncomputable def neg148 := box965 :: neg121
private noncomputable def mask148 := fullMask 1 box965 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box965 ||| a) eq146
private noncomputable def box966 : List (Fin 29) := [3,7,11,15,19,22,24]
private noncomputable def box967 : List (Fin 29) := [1,9,15,18,20,22,26]
private noncomputable def box968 : List (Fin 29) := [3,8,9,14,19,22,25]
private noncomputable def box969 : List (Fin 29) := [5,9,11,15,18,20,23]
private noncomputable def box970 : List (Fin 29) := [1,8,13,15,18,24,27]
private noncomputable def box971 : List (Fin 29) := [3,6,13,15,18,21,25]
private noncomputable def box972 : List (Fin 29) := [1,6,12,15,20,24,27]
private noncomputable def box973 : List (Fin 29) := [1,6,11,16,20,24,27]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(203,box965),(29,box827),(174,box17),(29,box966),(29,box967),(145,box968),(29,box969),(29,box970),(29,box971),(29,box972),(116,box973)] [] 203
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box974 : List (Fin 29) := [1,2,15,18,20,22,24]
private noncomputable def pos150 := box974 :: pos148
private noncomputable def neg150 := box974 :: neg121
private noncomputable def mask150 := fullMask 1 box974 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box974 ||| a) eq148
private noncomputable def box975 : List (Fin 29) := [2,5,12,14,15,24,28]
private noncomputable def box976 : List (Fin 29) := [3,4,9,12,19,23,28]
private noncomputable def box977 : List (Fin 29) := [4,7,10,13,17,19,27]
private noncomputable def box978 : List (Fin 29) := [4,6,8,12,16,23,27]
private noncomputable def box979 : List (Fin 29) := [4,9,10,14,16,19,26]
private noncomputable def box980 : List (Fin 29) := [3,5,9,13,19,23,26]
private noncomputable def box981 : List (Fin 29) := [3,8,9,13,16,21,27]
private noncomputable def box982 : List (Fin 29) := [5,7,12,14,19,21,23]
private noncomputable def box983 : List (Fin 29) := [5,7,11,12,17,21,25]
private noncomputable def box984 : List (Fin 29) := [5,9,10,13,18,19,25]
private noncomputable def box985 : List (Fin 29) := [3,7,10,14,17,23,25]
private noncomputable def box986 : List (Fin 29) := [4,8,10,12,16,21,26]
private noncomputable def box987 : List (Fin 29) := [5,7,9,14,16,22,25]
private noncomputable def box988 : List (Fin 29) := [3,8,11,14,17,21,25]
private noncomputable def box989 : List (Fin 29) := [5,8,10,12,16,22,25]
private noncomputable def box990 : List (Fin 29) := [4,5,9,14,17,21,27]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(783,box975),(30798,box16),(3277,box976),(34249,box827),(11658,box977),(37410,box792),(71485,box974),(5887,box489),(1015,box978),(8671,box979),(9454,box980),(6931,box981),(3886,box982),(14500,box983),(928,box984),(17226,box985),(23345,box986),(18705,box987),(4582,box988),(5597,box989),(18415,box990)] [(29406,box18)] 72268
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box991 : List (Fin 29) := [0,1,6,11,21,26,28]
private noncomputable def pos152 := box991 :: pos150
private noncomputable def neg152 := box991 :: neg121
private noncomputable def mask152 := fullMask 1 box991 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box991 ||| a) eq150
private noncomputable def box992 : List (Fin 29) := [2,5,9,15,18,23,27]
private noncomputable def box993 : List (Fin 29) := [4,10,13,14,17,19,24]
private noncomputable def box994 : List (Fin 29) := [3,8,13,15,19,20,24]
private noncomputable def box995 : List (Fin 29) := [3,5,10,15,20,22,25]
private noncomputable def box996 : List (Fin 29) := [2,8,12,16,18,22,25]
private noncomputable def box997 : List (Fin 29) := [4,7,10,13,16,22,25]
private noncomputable def box998 : List (Fin 29) := [3,6,10,14,17,23,25]
private noncomputable def box999 : List (Fin 29) := [2,8,10,13,17,22,27]
private noncomputable def box1000 : List (Fin 29) := [5,8,12,14,17,19,24]
private noncomputable def box1001 : List (Fin 29) := [4,8,11,16,19,20,23]
private noncomputable def box1002 : List (Fin 29) := [2,4,9,16,20,23,27]
private noncomputable def box1003 : List (Fin 29) := [4,8,10,15,18,20,24]
private noncomputable def box1004 : List (Fin 29) := [3,7,10,15,17,19,27]
private noncomputable def box1005 : List (Fin 29) := [3,7,14,15,17,22,24]
private noncomputable def box1006 : List (Fin 29) := [5,9,12,14,17,20,23]
private noncomputable def box1007 : List (Fin 29) := [4,9,12,14,16,19,25]
private noncomputable def box1008 : List (Fin 29) := [3,5,10,14,16,22,27]
private noncomputable def box1009 : List (Fin 29) := [3,7,10,13,18,22,25]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(522,box992),(1218,box991),(116,box993),(290,box994),(29,box995),(145,box996),(232,box997),(58,box998),(87,box999),(551,box1000),(87,box1001),(203,box882),(464,box1002),(58,box1003),(116,box1004),(116,box1005),(87,box619),(87,box1006),(58,box1007),(29,box1008),(493,box1009)] [] 1218
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box1010 : List (Fin 29) := [1,4,12,15,19,22,25]
private noncomputable def pos154 := box1010 :: pos152
private noncomputable def neg154 := box1010 :: neg121
private noncomputable def mask154 := fullMask 1 box1010 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box1010 ||| a) eq152
private noncomputable def box1011 : List (Fin 29) := [5,7,9,10,18,21,27]
private noncomputable def box1012 : List (Fin 29) := [6,7,10,14,17,20,24]
private noncomputable def box1013 : List (Fin 29) := [5,7,10,13,17,21,24]
private noncomputable def box1014 : List (Fin 29) := [2,6,9,14,17,23,27]
private noncomputable def box1015 : List (Fin 29) := [3,9,12,14,16,18,27]
private noncomputable def box1016 : List (Fin 29) := [3,6,15,16,18,21,24]
private noncomputable def box1017 : List (Fin 29) := [2,9,10,14,16,24,26]
private noncomputable def box1018 : List (Fin 29) := [2,7,15,16,18,20,26]
private noncomputable def box1019 : List (Fin 29) := [2,9,11,17,18,20,26]
private noncomputable def box1020 : List (Fin 29) := [3,8,9,14,16,20,27]
private noncomputable def box1021 : List (Fin 29) := [2,5,8,16,18,23,27]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(464,box16),(609,box1010),(58,box1011),(29,box1012),(464,box1013),(377,box1014),(29,box1015),(58,box1016),(145,box792),(58,box1017),(58,box1018),(29,box1019),(58,box1020),(87,box1021)] [] 609
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box1022 : List (Fin 29) := [1,4,7,13,14,23,28]
private noncomputable def pos156 := box1022 :: pos154
private noncomputable def neg156 := box1022 :: neg121
private noncomputable def mask156 := fullMask 1 box1022 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box1022 ||| a) eq154
private noncomputable def box1023 : List (Fin 29) := [1,5,11,18,22,24,26]
private noncomputable def box1024 : List (Fin 29) := [2,5,9,15,18,22,27]
private noncomputable def box1025 : List (Fin 29) := [2,7,12,15,17,21,26]
private noncomputable def box1026 : List (Fin 29) := [4,6,9,12,16,21,26]
private noncomputable def box1027 : List (Fin 29) := [4,6,9,14,18,20,25]
private noncomputable def box1028 : List (Fin 29) := [1,7,10,18,20,24,26]
private noncomputable def box1029 : List (Fin 29) := [4,5,12,17,18,21,24]
private noncomputable def box1030 : List (Fin 29) := [3,8,10,16,19,20,24]
private noncomputable def box1031 : List (Fin 29) := [3,8,11,15,18,20,24]
private noncomputable def box1032 : List (Fin 29) := [2,8,11,16,19,21,25]
private noncomputable def box1033 : List (Fin 29) := [3,6,10,16,20,21,24]
private noncomputable def box1034 : List (Fin 29) := [2,6,12,15,17,22,26]
private noncomputable def box1035 : List (Fin 29) := [3,9,10,15,17,21,24]
private noncomputable def box1036 : List (Fin 29) := [3,7,10,16,17,22,24]
private noncomputable def box1037 : List (Fin 29) := [3,6,9,16,17,22,25]
private noncomputable def box1038 : List (Fin 29) := [1,7,11,17,20,22,27]
private noncomputable def box1039 : List (Fin 29) := [3,6,11,13,17,20,26]
private noncomputable def box1040 : List (Fin 29) := [5,6,9,12,17,20,26]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(116,box1023),(232,box16),(551,box1024),(29,box1025),(145,box1026),(58,box1027),(986,box1022),(87,box1028),(638,box827),(29,box1029),(348,box17),(174,box1030),(377,box1031),(435,box1032),(29,box1033),(203,box1034),(203,box1035),(87,box1036),(87,box1037),(29,box1038),(29,box1039),(29,box1040),(145,box304)] [] 1218
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box1041 : List (Fin 29) := [2,5,6,12,17,21,27]
private noncomputable def pos158 := box1041 :: pos156
private noncomputable def neg158 := box1041 :: neg121
private noncomputable def mask158 : Nat := unionDigits% 29 1 1 mask122 [1,9,12,14,17,20,22] [2,7,10,12,16,20,22] [2,4,7,10,12,16,28] [1,2,15,18,20,22,24] [0,1,6,11,21,26,28] [1,4,12,15,19,22,25] [1,4,7,13,14,23,28] [2,5,6,12,17,21,27]
private theorem cached158 : fullMask 1 box1041 ||| mask156 = mask158 := by decide +kernel
private theorem eq158 : fullUnion 1 pos158 = mask158 := (congrArg (fun a => fullMask 1 box1041 ||| a) eq156).trans cached158
private noncomputable def box1042 : List (Fin 29) := [4,7,11,13,18,20,23]
private noncomputable def box1043 : List (Fin 29) := [4,7,11,15,16,19,24]
private noncomputable def box1044 : List (Fin 29) := [1,9,14,16,19,22,26]
private noncomputable def box1045 : List (Fin 29) := [3,7,10,14,15,22,25]
private noncomputable def box1046 : List (Fin 29) := [1,9,15,18,19,23,25]
private noncomputable def box1047 : List (Fin 29) := [1,4,9,14,22,24,28]
private noncomputable def box1048 : List (Fin 29) := [1,8,13,15,18,24,26]
private noncomputable def box1049 : List (Fin 29) := [4,8,10,13,16,20,24]
private noncomputable def box1050 : List (Fin 29) := [3,6,10,14,18,22,24]
private noncomputable def box1051 : List (Fin 29) := [2,9,11,16,18,22,24]
private noncomputable def box1052 : List (Fin 29) := [2,7,10,16,18,22,25]
private noncomputable def box1053 : List (Fin 29) := [1,9,13,16,18,23,26]
private noncomputable def box1054 : List (Fin 29) := [4,7,13,14,18,19,23]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(58,box792),(58,box17),(232,box16),(348,box1041),(29,box1042),(58,box1043),(58,box1044),(145,box1045),(174,box1046),(116,box1047),(29,box1048),(145,box1049),(29,box1050),(29,box1051),(29,box1052),(29,box1053),(58,box827),(58,box1054)] [] 406
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box1055 : List (Fin 29) := [1,11,14,18,19,21,25]
private noncomputable def box1056 : List (Fin 29) := [1,4,7,16,21,26,27]
private noncomputable def box1057 : List (Fin 29) := [5,7,12,14,15,20,22]
private noncomputable def box1058 : List (Fin 29) := [1,6,13,14,18,21,28]
private noncomputable def box1059 : List (Fin 29) := [2,9,10,14,18,21,25]
private noncomputable def box1060 : List (Fin 29) := [2,9,10,13,18,22,25]
private noncomputable def box1061 : List (Fin 29) := [2,8,10,14,20,22,24]
private noncomputable def box1062 : List (Fin 29) := [2,7,8,14,17,22,27]
private noncomputable def box1063 : List (Fin 29) := [2,6,9,14,19,23,25]
private noncomputable def box1064 : List (Fin 29) := [2,5,11,14,19,23,25]
private noncomputable def box1065 : List (Fin 29) := [1,4,12,15,20,24,27]
private noncomputable def box1066 : List (Fin 29) := [2,4,11,15,18,22,27]
private noncomputable def box1067 : List (Fin 29) := [4,6,9,14,18,19,24]
private noncomputable def box1068 : List (Fin 29) := [4,7,9,12,16,19,25]
private noncomputable def box1069 : List (Fin 29) := [3,6,8,13,17,22,25]
private noncomputable def box1070 : List (Fin 29) := [1,5,10,15,19,24,27]
private noncomputable def box1071 : List (Fin 29) := [1,5,10,16,18,22,28]
private noncomputable def box1072 : List (Fin 29) := [2,5,9,16,18,21,27]
private noncomputable def box1073 : List (Fin 29) := [3,6,12,14,17,22,23]
private noncomputable def box1074 : List (Fin 29) := [4,6,9,12,17,21,24]
private noncomputable def box1075 : List (Fin 29) := [1,3,12,17,21,24,27]
private noncomputable def box1076 : List (Fin 29) := [2,7,12,13,17,21,26]
private noncomputable def box1077 : List (Fin 29) := [3,7,10,15,17,21,23]
private noncomputable def box1078 : List (Fin 29) := [1,7,12,16,18,23,26]
private noncomputable def leaf160 : SignCertificate.Tree 29 := .leaf [(1798,box1055),(20416,box17),(8178,box1056),(49126,box16),(10150,box1057),(26883,box792),(5133,box1058),(15457,box1059),(8584,box1060),(9889,box1061),(11977,box1062),(8787,box1063),(9802,box1064),(27260,box1065),(8178,box1066),(19488,box1067),(26564,box1068),(25433,box1069),(29986,box1070),(15283,box1071),(10788,box1072),(3944,box1073),(6757,box1074),(58,box1075),(9976,box1076),(17864,box1077),(8729,box1078),(2987,box307)] [] 96425
private theorem checked160 : leaf160.checkCount tally 6 376740 mask158 pos158 neg121 := by decide +kernel
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf160 thresholdOK eq158 checked160
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 neg121 := SignCertificate.splitExcludes box1041 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 neg121 := SignCertificate.splitExcludes box1022 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 neg121 := SignCertificate.splitExcludes box1010 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 neg121 := SignCertificate.splitExcludes box991 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 neg121 := SignCertificate.splitExcludes box974 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 neg121 := SignCertificate.splitExcludes box965 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos144 neg121 := SignCertificate.splitExcludes box957 (by decide) ok148 ok147
private theorem ok144 : SignCertificate.Excludes 28 6 pos122 neg121 := SignCertificate.splitExcludes box952 (by decide) ok146 ok145
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.splitExcludes box828 (by decide) ok144 ok123
private noncomputable def box1079 : List (Fin 29) := [1,4,7,9,17,24,27]
private noncomputable def pos161 := box1079 :: pos121
private noncomputable def neg161 := box1079 :: neg114
private noncomputable def mask161 := fullMask 1 box1079 ||| mask121
private theorem eq161 : fullUnion 1 pos161 = mask161 := congrArg (fun a => fullMask 1 box1079 ||| a) eq121
private noncomputable def box1080 : List (Fin 29) := [3,5,12,16,19,22,25]
private noncomputable def box1081 : List (Fin 29) := [2,8,11,16,18,21,26]
private noncomputable def box1082 : List (Fin 29) := [2,6,11,16,19,22,26]
private noncomputable def box1083 : List (Fin 29) := [2,6,13,15,18,22,26]
private noncomputable def box1084 : List (Fin 29) := [2,5,10,14,20,21,28]
private noncomputable def box1085 : List (Fin 29) := [5,10,14,15,19,20,22]
private noncomputable def box1086 : List (Fin 29) := [5,8,12,14,19,20,23]
private noncomputable def box1087 : List (Fin 29) := [2,9,12,17,19,21,25]
private noncomputable def box1088 : List (Fin 29) := [2,8,13,16,20,21,25]
private noncomputable def box1089 : List (Fin 29) := [2,10,13,15,19,21,25]
private noncomputable def box1090 : List (Fin 29) := [5,10,12,16,18,21,22]
private noncomputable def box1091 : List (Fin 29) := [2,8,10,15,18,22,26]
private noncomputable def box1092 : List (Fin 29) := [3,8,10,13,18,22,25]
private noncomputable def box1093 : List (Fin 29) := [3,9,11,14,19,20,25]
private noncomputable def box1094 : List (Fin 29) := [3,6,12,14,17,21,26]
private noncomputable def leaf162 : SignCertificate.Tree 29 := .leaf [(377,box16),(232,box1080),(1218,box1079),(29,box1081),(29,box1082),(203,box1083),(116,box17),(725,box792),(116,box1084),(29,box1085),(377,box1086),(87,box1087),(87,box971),(58,box1088),(406,box1089),(145,box1090),(290,box1091),(87,box1092),(58,box1093),(203,box875),(174,box1094)] [] 1218
private theorem checked162 : leaf162.checkCount tally 6 376740 mask121 pos121 neg161 := by decide +kernel
private theorem ok162 : SignCertificate.Excludes 28 6 pos121 neg161 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf162 thresholdOK eq121 checked162
private noncomputable def box1095 : List (Fin 29) := [0,1,7,12,20,25,28]
private noncomputable def pos163 := box1095 :: pos161
private noncomputable def neg163 := box1095 :: neg114
private noncomputable def mask163 := fullMask 1 box1095 ||| mask161
private theorem eq163 : fullUnion 1 pos163 = mask163 := congrArg (fun a => fullMask 1 box1095 ||| a) eq161
private noncomputable def box1096 : List (Fin 29) := [4,8,10,15,16,23,24]
private noncomputable def box1097 : List (Fin 29) := [4,8,11,14,16,22,24]
private noncomputable def box1098 : List (Fin 29) := [3,6,9,14,18,22,26]
private noncomputable def box1099 : List (Fin 29) := [4,6,9,14,16,22,26]
private noncomputable def box1100 : List (Fin 29) := [2,5,9,16,18,24,27]
private noncomputable def box1101 : List (Fin 29) := [5,8,10,13,17,21,24]
private noncomputable def box1102 : List (Fin 29) := [3,8,11,15,19,21,24]
private noncomputable def box1103 : List (Fin 29) := [2,5,10,14,19,23,27]
private noncomputable def box1104 : List (Fin 29) := [3,6,11,13,16,21,27]
private noncomputable def box1105 : List (Fin 29) := [3,6,10,13,17,21,27]
private noncomputable def box1106 : List (Fin 29) := [2,5,12,16,18,23,26]
private noncomputable def box1107 : List (Fin 29) := [4,8,11,15,18,21,23]
private noncomputable def box1108 : List (Fin 29) := [4,9,12,16,17,19,24]
private noncomputable def box1109 : List (Fin 29) := [2,6,11,15,19,22,26]
private noncomputable def box1110 : List (Fin 29) := [3,8,9,13,17,22,26]
private noncomputable def box1111 : List (Fin 29) := [3,5,11,15,17,22,26]
private noncomputable def leaf164 : SignCertificate.Tree 29 := .leaf [(406,box1095),(58,box1096),(58,box1097),(145,box1098),(29,box1099),(87,box1100),(58,box1101),(29,box1102),(174,box1103),(29,box1104),(116,box1105),(29,box1106),(145,box1107),(116,box1108),(29,box623),(87,box1109),(29,box1110),(58,box1111)] [] 406
private theorem checked164 : leaf164.checkCount tally 6 376740 mask161 pos161 neg163 := by decide +kernel
private theorem ok164 : SignCertificate.Excludes 28 6 pos161 neg163 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf164 thresholdOK eq161 checked164
private noncomputable def box1112 : List (Fin 29) := [1,5,9,13,17,21,26]
private noncomputable def pos165 := box1112 :: pos163
private noncomputable def neg165 := box1112 :: neg114
private noncomputable def mask165 := fullMask 1 box1112 ||| mask163
private theorem eq165 : fullUnion 1 pos165 = mask165 := congrArg (fun a => fullMask 1 box1112 ||| a) eq163
private noncomputable def box1113 : List (Fin 29) := [3,7,11,15,18,22,24]
private noncomputable def box1114 : List (Fin 29) := [4,6,8,15,18,23,25]
private noncomputable def box1115 : List (Fin 29) := [2,4,12,15,19,23,27]
private noncomputable def box1116 : List (Fin 29) := [2,7,8,15,18,23,27]
private noncomputable def box1117 : List (Fin 29) := [2,8,12,14,19,22,25]
private noncomputable def box1118 : List (Fin 29) := [4,6,10,16,18,20,25]
private noncomputable def box1119 : List (Fin 29) := [2,4,10,16,19,24,27]
private noncomputable def box1120 : List (Fin 29) := [3,7,10,15,20,22,24]
private noncomputable def box1121 : List (Fin 29) := [4,7,10,13,19,20,25]
private noncomputable def box1122 : List (Fin 29) := [2,6,12,17,18,24,25]
private noncomputable def box1123 : List (Fin 29) := [4,7,10,12,17,22,25]
private noncomputable def leaf166 : SignCertificate.Tree 29 := .leaf [(87,box16),(203,box1112),(116,box792),(58,box1113),(29,box1114),(29,box1115),(29,box1116),(58,box1117),(29,box1118),(58,box1119),(58,box1120),(29,box1121),(29,box1122),(29,box1123)] [] 203
private theorem checked166 : leaf166.checkCount tally 6 376740 mask163 pos163 neg165 := by decide +kernel
private theorem ok166 : SignCertificate.Excludes 28 6 pos163 neg165 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf166 thresholdOK eq163 checked166
private noncomputable def box1124 : List (Fin 29) := [2,5,9,12,15,21,25]
private noncomputable def pos167 := box1124 :: pos165
private noncomputable def neg167 := box1124 :: neg114
private noncomputable def mask167 := fullMask 1 box1124 ||| mask165
private theorem eq167 : fullUnion 1 pos167 = mask167 := congrArg (fun a => fullMask 1 box1124 ||| a) eq165
private noncomputable def box1125 : List (Fin 29) := [4,7,10,13,18,22,24]
private noncomputable def box1126 : List (Fin 29) := [1,7,14,17,18,23,27]
private noncomputable def box1127 : List (Fin 29) := [1,6,14,17,19,23,27]
private noncomputable def box1128 : List (Fin 29) := [3,7,13,17,18,20,24]
private noncomputable def box1129 : List (Fin 29) := [4,10,13,16,18,20,22]
private noncomputable def box1130 : List (Fin 29) := [4,8,10,14,16,22,24]
private noncomputable def box1131 : List (Fin 29) := [1,6,13,16,19,24,27]
private noncomputable def box1132 : List (Fin 29) := [4,7,9,15,18,19,26]
private noncomputable def box1133 : List (Fin 29) := [3,7,10,15,19,22,24]
private noncomputable def box1134 : List (Fin 29) := [4,6,8,14,17,22,26]
private noncomputable def leaf168 : SignCertificate.Tree 29 := .leaf [(319,box16),(406,box1124),(29,box415),(87,box792),(174,box1125),(87,box1126),(232,box1127),(29,box1128),(58,box1129),(58,box1130),(58,box1131),(58,box1132),(58,box1133),(29,box1134)] [] 406
private theorem checked168 : leaf168.checkCount tally 6 376740 mask165 pos165 neg167 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 28 6 pos165 neg167 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf168 thresholdOK eq165 checked168
private noncomputable def box1135 : List (Fin 29) := [1,2,6,15,22,25,27]
private noncomputable def pos169 := box1135 :: pos167
private noncomputable def neg169 := box1135 :: neg114
private noncomputable def mask169 := fullMask 1 box1135 ||| mask167
private theorem eq169 : fullUnion 1 pos169 = mask169 := congrArg (fun a => fullMask 1 box1135 ||| a) eq167
private noncomputable def box1136 : List (Fin 29) := [4,9,12,14,16,19,24]
private noncomputable def box1137 : List (Fin 29) := [5,9,10,13,17,19,24]
private noncomputable def box1138 : List (Fin 29) := [4,7,10,14,18,20,24]
private noncomputable def box1139 : List (Fin 29) := [5,8,11,14,18,19,23]
private noncomputable def box1140 : List (Fin 29) := [5,7,12,15,18,21,22]
private noncomputable def box1141 : List (Fin 29) := [4,9,10,12,17,19,26]
private noncomputable def box1142 : List (Fin 29) := [4,8,11,13,18,21,23]
private noncomputable def box1143 : List (Fin 29) := [3,9,12,16,17,21,23]
private noncomputable def box1144 : List (Fin 29) := [3,7,10,14,18,21,25]
private noncomputable def box1145 : List (Fin 29) := [5,10,13,17,18,20,21]
private noncomputable def box1146 : List (Fin 29) := [5,7,10,15,17,21,23]
private noncomputable def leaf170 : SignCertificate.Tree 29 := .leaf [(145,box16),(203,box1135),(87,box1136),(58,box1137),(58,box1138),(58,box792),(29,box17),(29,box1139),(29,box1140),(29,box1141),(29,box1142),(29,box1143),(29,box1144),(29,box1145),(29,box1146)] [(29,box18)] 203
private theorem checked170 : leaf170.checkCount tally 6 376740 mask167 pos167 neg169 := by decide +kernel
private theorem ok170 : SignCertificate.Excludes 28 6 pos167 neg169 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf170 thresholdOK eq167 checked170
private noncomputable def box1147 : List (Fin 29) := [2,5,10,15,18,21,23]
private noncomputable def pos171 := box1147 :: pos169
private noncomputable def neg171 := box1147 :: neg114
private noncomputable def mask171 := fullMask 1 box1147 ||| mask169
private theorem eq171 : fullUnion 1 pos171 = mask171 := congrArg (fun a => fullMask 1 box1147 ||| a) eq169
private noncomputable def box1148 : List (Fin 29) := [4,7,9,13,17,19,26]
private noncomputable def box1149 : List (Fin 29) := [1,7,11,14,19,24,27]
private noncomputable def box1150 : List (Fin 29) := [1,4,14,16,19,26,27]
private noncomputable def box1151 : List (Fin 29) := [1,7,9,17,19,25,27]
private noncomputable def box1152 : List (Fin 29) := [1,9,13,15,16,25,27]
private noncomputable def box1153 : List (Fin 29) := [4,7,9,15,16,22,24]
private noncomputable def box1154 : List (Fin 29) := [4,6,11,13,17,20,25]
private noncomputable def box1155 : List (Fin 29) := [4,6,9,13,17,22,25]
private noncomputable def box1156 : List (Fin 29) := [3,6,11,13,17,22,25]
private noncomputable def box1157 : List (Fin 29) := [5,8,12,14,17,19,22]
private noncomputable def box1158 : List (Fin 29) := [1,7,13,15,19,22,27]
private noncomputable def leaf172 : SignCertificate.Tree 29 := .leaf [(348,box16),(406,box1147),(29,box1148),(261,box1149),(29,box1150),(29,box1151),(58,box1152),(87,box1153),(58,box792),(58,box1154),(203,box1155),(58,box1156),(29,box1157),(29,box1158)] [] 406
private theorem checked172 : leaf172.checkCount tally 6 376740 mask169 pos169 neg171 := by decide +kernel
private theorem ok172 : SignCertificate.Excludes 28 6 pos169 neg171 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf172 thresholdOK eq169 checked172
private noncomputable def box1159 : List (Fin 29) := [4,7,10,12,14,18,24]
private noncomputable def pos173 := box1159 :: pos171
private noncomputable def neg173 := box1159 :: neg114
private noncomputable def mask173 := fullMask 1 box1159 ||| mask171
private theorem eq173 : fullUnion 1 pos173 = mask173 := congrArg (fun a => fullMask 1 box1159 ||| a) eq171
private noncomputable def box1160 : List (Fin 29) := [1,5,10,17,19,24,27]
private noncomputable def box1161 : List (Fin 29) := [2,6,9,14,18,22,27]
private noncomputable def box1162 : List (Fin 29) := [1,5,8,16,19,23,28]
private noncomputable def box1163 : List (Fin 29) := [3,6,9,15,17,22,25]
private noncomputable def box1164 : List (Fin 29) := [1,9,13,17,19,22,25]
private noncomputable def box1165 : List (Fin 29) := [1,7,13,16,20,23,25]
private noncomputable def box1166 : List (Fin 29) := [1,5,12,16,19,23,27]
private noncomputable def box1167 : List (Fin 29) := [1,4,14,16,20,23,27]
private noncomputable def box1168 : List (Fin 29) := [2,6,9,15,19,21,27]
private noncomputable def box1169 : List (Fin 29) := [2,5,13,16,20,22,25]
private noncomputable def leaf174 : SignCertificate.Tree 29 := .leaf [(29,box1160),(58,box17),(145,box16),(29,box792),(174,box1159),(29,box1161),(29,box1162),(58,box1163),(29,box1164),(29,box1165),(29,box1166),(29,box1167),(87,box1168),(29,box923),(58,box1169)] [] 203
private theorem checked174 : leaf174.checkCount tally 6 376740 mask171 pos171 neg173 := by decide +kernel
private theorem ok174 : SignCertificate.Excludes 28 6 pos171 neg173 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf174 thresholdOK eq171 checked174
private noncomputable def box1170 : List (Fin 29) := [1,7,12,15,17,22,26]
private noncomputable def box1171 : List (Fin 29) := [1,7,12,14,18,23,25]
private noncomputable def box1172 : List (Fin 29) := [1,7,12,13,19,24,25]
private noncomputable def box1173 : List (Fin 29) := [1,8,9,12,17,21,28]
private noncomputable def box1174 : List (Fin 29) := [6,8,9,14,17,19,22]
private noncomputable def box1175 : List (Fin 29) := [4,7,9,17,18,21,22]
private noncomputable def box1176 : List (Fin 29) := [5,7,9,13,18,21,22]
private noncomputable def box1177 : List (Fin 29) := [2,5,7,11,22,24,26]
private noncomputable def box1178 : List (Fin 29) := [2,4,10,11,20,24,26]
private noncomputable def box1179 : List (Fin 29) := [3,9,11,15,17,19,22]
private noncomputable def box1180 : List (Fin 29) := [3,4,14,15,17,21,25]
private noncomputable def box1181 : List (Fin 29) := [0,2,9,18,22,27,28]
private noncomputable def box1182 : List (Fin 29) := [0,5,10,18,22,25,27]
private noncomputable def box1183 : List (Fin 29) := [1,5,14,17,19,22,25]
private noncomputable def box1184 : List (Fin 29) := [2,5,8,15,19,20,27]
private noncomputable def box1185 : List (Fin 29) := [3,4,8,9,21,23,27]
private noncomputable def box1186 : List (Fin 29) := [3,6,8,10,19,21,26]
private noncomputable def box1187 : List (Fin 29) := [3,6,9,10,18,21,26]
private noncomputable def box1188 : List (Fin 29) := [1,4,10,16,21,23,26]
private noncomputable def leaf175 : SignCertificate.Tree 29 := .leaf [(870,box1170),(1566,box1171),(174,box1172),(29,box1173),(4640,box792),(203,box1174),(319,box1175),(58,box1176),(232,box1177),(1885,box1178),(348,box1179),(1102,box1180),(203,box1181),(29,box1182),(2001,box1183),(2552,box1184),(1015,box1185),(29,box1186),(2697,box1187),(232,box1188)] [] 4872
private theorem checked175 : leaf175.checkCount tally 6 376740 mask173 pos173 neg114 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 28 6 pos173 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf175 thresholdOK eq173 checked175
private theorem ok173 : SignCertificate.Excludes 28 6 pos171 neg114 := SignCertificate.splitExcludes box1159 (by decide) ok175 ok174
private theorem ok171 : SignCertificate.Excludes 28 6 pos169 neg114 := SignCertificate.splitExcludes box1147 (by decide) ok173 ok172
private theorem ok169 : SignCertificate.Excludes 28 6 pos167 neg114 := SignCertificate.splitExcludes box1135 (by decide) ok171 ok170
private theorem ok167 : SignCertificate.Excludes 28 6 pos165 neg114 := SignCertificate.splitExcludes box1124 (by decide) ok169 ok168
private theorem ok165 : SignCertificate.Excludes 28 6 pos163 neg114 := SignCertificate.splitExcludes box1112 (by decide) ok167 ok166
private theorem ok163 : SignCertificate.Excludes 28 6 pos161 neg114 := SignCertificate.splitExcludes box1095 (by decide) ok165 ok164
private theorem ok161 : SignCertificate.Excludes 28 6 pos121 neg114 := SignCertificate.splitExcludes box1079 (by decide) ok163 ok162
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg114 := SignCertificate.splitExcludes box827 (by decide) ok161 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg114 := SignCertificate.splitExcludes box815 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg114 := SignCertificate.splitExcludes box807 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.splitExcludes box793 (by decide) ok117 ok116
private noncomputable def box1189 : List (Fin 29) := [2,7,10,12,16,19,22]
private noncomputable def pos176 := box1189 :: pos114
private noncomputable def neg176 := box1189 :: seedNeg
private noncomputable def mask176 := fullMask 1 box1189 ||| mask114
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box1189 ||| a) eq114
private noncomputable def box1190 : List (Fin 29) := [1,6,11,17,20,24,27]
private noncomputable def box1191 : List (Fin 29) := [4,6,9,14,18,23,25]
private noncomputable def box1192 : List (Fin 29) := [1,7,14,15,18,25,27]
private noncomputable def box1193 : List (Fin 29) := [1,9,11,15,18,23,28]
private noncomputable def box1194 : List (Fin 29) := [1,4,12,15,20,25,28]
private noncomputable def box1195 : List (Fin 29) := [1,5,11,14,20,25,28]
private noncomputable def box1196 : List (Fin 29) := [3,6,9,15,17,21,27]
private noncomputable def box1197 : List (Fin 29) := [1,6,14,15,19,25,27]
private noncomputable def box1198 : List (Fin 29) := [1,6,11,15,23,24,27]
private noncomputable def box1199 : List (Fin 29) := [1,4,11,15,21,25,28]
private noncomputable def leaf177 : SignCertificate.Tree 29 := .leaf [(58,box1190),(464,box16),(1131,box1189),(580,box1191),(725,box17),(203,box1192),(29,box1193),(174,box1194),(87,box1195),(29,box1196),(29,box1197),(116,box1198),(58,box1199)] [(319,box18)] 812
private theorem checked177 : leaf177.checkCount tally 6 376740 mask114 pos114 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 28 6 pos114 neg176 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf177 thresholdOK eq114 checked177
private noncomputable def box1200 : List (Fin 29) := [1,4,7,14,16,23,25]
private noncomputable def pos178 := box1200 :: pos176
private noncomputable def neg178 := box1200 :: seedNeg
private noncomputable def mask178 := fullMask 1 box1200 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box1200 ||| a) eq176
private noncomputable def box1201 : List (Fin 29) := [3,6,9,12,18,22,27]
private noncomputable def box1202 : List (Fin 29) := [6,8,10,13,18,21,24]
private noncomputable def box1203 : List (Fin 29) := [5,8,10,14,17,22,24]
private noncomputable def box1204 : List (Fin 29) := [2,9,13,14,18,20,27]
private noncomputable def box1205 : List (Fin 29) := [2,8,12,13,17,22,27]
private noncomputable def box1206 : List (Fin 29) := [2,8,12,16,18,19,28]
private noncomputable def box1207 : List (Fin 29) := [2,10,12,16,17,19,28]
private noncomputable def box1208 : List (Fin 29) := [6,10,12,16,18,21,22]
private noncomputable def box1209 : List (Fin 29) := [6,8,12,16,17,19,24]
private noncomputable def box1210 : List (Fin 29) := [3,5,10,13,17,21,28]
private noncomputable def box1211 : List (Fin 29) := [3,9,10,15,17,19,27]
private noncomputable def leaf179 : SignCertificate.Tree 29 := .leaf [(29,box1201),(1421,box16),(1740,box1200),(203,box17),(986,box1202),(58,box1203),(203,box1204),(29,box1205),(58,box1206),(58,box1207),(1160,box884),(348,box1208),(261,box1209),(87,box1210),(87,box1211)] [] 1624
private theorem checked179 : leaf179.checkCount tally 6 376740 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 28 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1212 : List (Fin 29) := [2,4,8,10,15,21,25]
private noncomputable def pos180 := box1212 :: pos178
private noncomputable def neg180 := box1212 :: seedNeg
private noncomputable def mask180 : Nat := unionDigits% 29 1 1 seedMask [0,10,12,16,20,22,25] [1,4,9,15,18,21,24] [1,4,6,10,15,22,27] [1,2,6,7,11,25,28] [0,6,11,13,16,23,28] [2,7,10,12,16,19,22] [1,4,7,14,16,23,25] [2,4,8,10,15,21,25]
private theorem cached180 : fullMask 1 box1212 ||| mask178 = mask180 := by decide +kernel
private theorem eq180 : fullUnion 1 pos180 = mask180 := (congrArg (fun a => fullMask 1 box1212 ||| a) eq178).trans cached180
private noncomputable def box1213 : List (Fin 29) := [1,6,12,15,19,23,28]
private noncomputable def box1214 : List (Fin 29) := [1,5,11,16,19,24,28]
private noncomputable def box1215 : List (Fin 29) := [1,5,12,17,19,23,28]
private noncomputable def box1216 : List (Fin 29) := [1,7,13,16,19,23,27]
private noncomputable def box1217 : List (Fin 29) := [6,7,14,16,18,19,24]
private noncomputable def box1218 : List (Fin 29) := [1,8,12,16,18,24,27]
private noncomputable def box1219 : List (Fin 29) := [5,7,12,14,18,20,24]
private noncomputable def box1220 : List (Fin 29) := [1,10,14,17,18,22,27]
private noncomputable def box1221 : List (Fin 29) := [3,7,12,14,17,19,27]
private noncomputable def leaf181 : SignCertificate.Tree 29 := .leaf [(319,box16),(812,box1212),(29,box1213),(145,box1214),(116,box1215),(319,box17),(145,box1216),(58,box1217),(58,box1218),(319,box1219),(116,box1220),(29,box580),(87,box1221)] [(29,box18)] 609
private theorem checked181 : leaf181.checkCount tally 6 376740 mask178 pos178 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 28 6 pos178 neg180 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf181 thresholdOK eq178 checked181
private noncomputable def box1222 : List (Fin 29) := [0,1,3,15,20,26,28]
private noncomputable def pos182 := box1222 :: pos180
private noncomputable def neg182 := box1222 :: seedNeg
private noncomputable def mask182 := fullMask 1 box1222 ||| mask180
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1222 ||| a) eq180
private noncomputable def box1223 : List (Fin 29) := [5,7,9,13,18,21,25]
private noncomputable def box1224 : List (Fin 29) := [4,7,10,13,17,22,25]
private noncomputable def box1225 : List (Fin 29) := [5,9,11,14,17,21,23]
private noncomputable def box1226 : List (Fin 29) := [6,8,13,14,16,22,23]
private noncomputable def box1227 : List (Fin 29) := [6,9,10,14,16,21,24]
private noncomputable def box1228 : List (Fin 29) := [2,7,10,13,19,22,27]
private noncomputable def box1229 : List (Fin 29) := [6,8,9,12,17,22,25]
private noncomputable def box1230 : List (Fin 29) := [6,8,11,12,17,22,24]
private noncomputable def box1231 : List (Fin 29) := [5,8,10,13,16,21,25]
private noncomputable def box1232 : List (Fin 29) := [4,8,12,14,16,22,24]
private noncomputable def box1233 : List (Fin 29) := [4,6,12,15,16,22,25]
private noncomputable def box1234 : List (Fin 29) := [2,6,9,16,19,22,27]
private noncomputable def box1235 : List (Fin 29) := [2,5,9,16,19,23,27]
private noncomputable def box1236 : List (Fin 29) := [5,8,12,14,18,19,24]
private noncomputable def leaf183 : SignCertificate.Tree 29 := .leaf [(2436,box1222),(609,box1223),(522,box1224),(319,box1225),(29,box1226),(87,box618),(290,box1227),(696,box410),(261,box1228),(928,box212),(58,box1229),(435,box1230),(899,box272),(319,box1231),(87,box1232),(319,box1233),(522,box961),(87,box1234),(116,box626),(464,box1235),(609,box1236)] [] 2436
private theorem checked183 : leaf183.checkCount tally 6 376740 mask180 pos180 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 28 6 pos180 neg182 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf183 thresholdOK eq180 checked183
private noncomputable def box1237 : List (Fin 29) := [4,5,9,10,15,18,22]
private noncomputable def pos184 := box1237 :: pos182
private noncomputable def neg184 := box1237 :: seedNeg
private noncomputable def mask184 := fullMask 1 box1237 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1237 ||| a) eq182
private noncomputable def box1238 : List (Fin 29) := [2,6,15,16,21,22,25]
private noncomputable def box1239 : List (Fin 29) := [2,7,12,14,20,24,25]
private noncomputable def box1240 : List (Fin 29) := [1,7,14,16,17,25,27]
private noncomputable def box1241 : List (Fin 29) := [1,11,14,16,17,23,27]
private noncomputable def box1242 : List (Fin 29) := [2,3,12,17,22,24,27]
private noncomputable def box1243 : List (Fin 29) := [2,3,13,16,22,24,27]
private noncomputable def box1244 : List (Fin 29) := [1,7,13,14,17,24,28]
private noncomputable def box1245 : List (Fin 29) := [2,6,13,17,19,23,25]
private noncomputable def box1246 : List (Fin 29) := [1,7,14,17,19,22,27]
private noncomputable def box1247 : List (Fin 29) := [2,6,12,16,19,24,25]
private noncomputable def box1248 : List (Fin 29) := [1,6,13,15,21,23,27]
private noncomputable def box1249 : List (Fin 29) := [1,8,12,14,19,24,27]
private noncomputable def box1250 : List (Fin 29) := [3,7,12,15,17,21,25]
private noncomputable def box1251 : List (Fin 29) := [1,3,13,16,21,25,28]
private noncomputable def box1252 : List (Fin 29) := [1,7,11,14,21,24,27]
private noncomputable def box1253 : List (Fin 29) := [2,7,12,13,19,21,27]
private noncomputable def leaf185 : SignCertificate.Tree 29 := .leaf [(3886,box16),(4872,box1237),(522,box1238),(1044,box1239),(145,box1240),(406,box1241),(29,box1242),(116,box1243),(986,box17),(841,box1244),(1044,box1245),(725,box1246),(1276,box1247),(1044,box1248),(986,box1249),(696,box1250),(145,box1251),(580,box1252),(841,box1253)] [] 4872
private theorem checked185 : leaf185.checkCount tally 6 376740 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 28 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1254 : List (Fin 29) := [2,4,6,12,17,22,25]
private noncomputable def pos186 := box1254 :: pos184
private noncomputable def neg186 := box1254 :: seedNeg
private noncomputable def mask186 := fullMask 1 box1254 ||| mask184
private theorem eq186 : fullUnion 1 pos186 = mask186 := congrArg (fun a => fullMask 1 box1254 ||| a) eq184
private noncomputable def box1255 : List (Fin 29) := [1,9,12,15,18,23,27]
private noncomputable def box1256 : List (Fin 29) := [5,7,10,14,18,21,24]
private noncomputable def box1257 : List (Fin 29) := [5,10,12,15,16,19,24]
private noncomputable def box1258 : List (Fin 29) := [7,10,13,15,16,19,23]
private noncomputable def box1259 : List (Fin 29) := [3,7,9,14,16,21,27]
private noncomputable def box1260 : List (Fin 29) := [5,8,10,15,19,21,23]
private noncomputable def box1261 : List (Fin 29) := [1,7,11,15,19,24,27]
private noncomputable def box1262 : List (Fin 29) := [1,9,14,16,19,20,28]
private noncomputable def leaf187 : SignCertificate.Tree 29 := .leaf [(348,box16),(406,box1254),(203,box1255),(145,box1256),(58,box1257),(58,box1258),(58,box1259),(58,box624),(87,box1260),(58,box17),(87,box451),(58,box1261),(58,box1262)] [] 406
private theorem checked187 : leaf187.checkCount tally 6 376740 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 28 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1263 : List (Fin 29) := [4,6,8,10,14,18,24]
private noncomputable def pos188 := box1263 :: pos186
private noncomputable def neg188 := box1263 :: seedNeg
private noncomputable def mask188 := fullMask 1 box1263 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1263 ||| a) eq186
private noncomputable def box1264 : List (Fin 29) := [2,5,12,15,19,21,27]
private noncomputable def box1265 : List (Fin 29) := [1,7,12,16,18,23,27]
private noncomputable def box1266 : List (Fin 29) := [1,7,11,16,17,23,28]
private noncomputable def box1267 : List (Fin 29) := [1,7,13,15,20,22,27]
private noncomputable def box1268 : List (Fin 29) := [3,7,11,15,17,21,25]
private noncomputable def box1269 : List (Fin 29) := [1,3,9,17,22,25,28]
private noncomputable def box1270 : List (Fin 29) := [2,7,12,16,19,22,25]
private noncomputable def box1271 : List (Fin 29) := [1,3,12,16,20,25,28]
private noncomputable def box1272 : List (Fin 29) := [1,3,11,16,21,25,28]
private noncomputable def box1273 : List (Fin 29) := [3,8,13,15,19,22,23]
private noncomputable def box1274 : List (Fin 29) := [2,9,12,16,17,23,25]
private noncomputable def leaf189 : SignCertificate.Tree 29 := .leaf [(87,box267),(203,box1264),(319,box16),(638,box1263),(87,box1265),(58,box1266),(290,box17),(232,box1267),(29,box1268),(87,box1269),(174,box1270),(58,box1271),(87,box1272),(29,box1273),(145,box1274)] [] 609
private theorem checked189 : leaf189.checkCount tally 6 376740 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 28 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1275 : List (Fin 29) := [4,7,10,13,14,17,21]
private noncomputable def pos190 := box1275 :: pos188
private noncomputable def neg190 := box1275 :: seedNeg
private noncomputable def mask190 := fullMask 1 box1275 ||| mask188
private theorem eq190 : fullUnion 1 pos190 = mask190 := congrArg (fun a => fullMask 1 box1275 ||| a) eq188
private noncomputable def box1276 : List (Fin 29) := [1,6,7,15,22,24,28]
private noncomputable def box1277 : List (Fin 29) := [1,5,12,16,19,24,27]
private noncomputable def box1278 : List (Fin 29) := [2,5,12,15,21,24,25]
private noncomputable def box1279 : List (Fin 29) := [3,6,9,15,19,23,25]
private noncomputable def box1280 : List (Fin 29) := [2,6,9,16,23,24,25]
private noncomputable def box1281 : List (Fin 29) := [1,6,17,20,22,23,25]
private noncomputable def box1282 : List (Fin 29) := [1,6,11,15,20,23,27]
private noncomputable def box1283 : List (Fin 29) := [2,5,12,16,21,23,25]
private noncomputable def box1284 : List (Fin 29) := [2,6,12,16,19,23,25]
private noncomputable def box1285 : List (Fin 29) := [1,6,8,17,22,24,27]
private noncomputable def leaf191 : SignCertificate.Tree 29 := .leaf [(116,box1276),(3944,box16),(870,box1046),(4524,box1275),(957,box1277),(435,box663),(290,box17),(377,box1278),(116,box1279),(29,box1280),(29,box1281),(87,box1282),(957,box1283),(1682,box1284),(1015,box709),(1566,box1285)] [(174,box4)] 4060
private theorem checked191 : leaf191.checkCount tally 6 376740 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 28 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf191 thresholdOK eq188 checked191
private noncomputable def box1286 : List (Fin 29) := [0,1,10,16,20,25,27]
private noncomputable def pos192 := box1286 :: pos190
private noncomputable def neg192 := box1286 :: seedNeg
private noncomputable def mask192 := fullMask 1 box1286 ||| mask190
private theorem eq192 : fullUnion 1 pos192 = mask192 := congrArg (fun a => fullMask 1 box1286 ||| a) eq190
private noncomputable def box1287 : List (Fin 29) := [5,9,10,14,18,21,23]
private noncomputable def box1288 : List (Fin 29) := [5,8,10,14,18,22,23]
private noncomputable def box1289 : List (Fin 29) := [5,6,12,15,17,21,24]
private noncomputable def box1290 : List (Fin 29) := [2,9,13,15,19,22,24]
private noncomputable def box1291 : List (Fin 29) := [4,7,9,14,18,21,25]
private noncomputable def box1292 : List (Fin 29) := [4,6,11,13,17,22,25]
private noncomputable def box1293 : List (Fin 29) := [4,7,9,13,18,22,25]
private noncomputable def box1294 : List (Fin 29) := [4,7,11,13,18,22,24]
private noncomputable def box1295 : List (Fin 29) := [2,6,12,14,17,23,26]
private noncomputable def box1296 : List (Fin 29) := [3,9,12,15,18,22,23]
private noncomputable def box1297 : List (Fin 29) := [3,6,12,16,18,22,24]
private noncomputable def box1298 : List (Fin 29) := [3,6,12,14,19,23,24]
private noncomputable def box1299 : List (Fin 29) := [2,6,12,13,19,22,26]
private noncomputable def box1300 : List (Fin 29) := [3,6,9,13,15,21,28]
private noncomputable def box1301 : List (Fin 29) := [5,7,12,15,17,21,23]
private noncomputable def box1302 : List (Fin 29) := [4,7,10,14,19,21,24]
private noncomputable def box1303 : List (Fin 29) := [5,9,11,14,17,19,24]
private noncomputable def box1304 : List (Fin 29) := [5,8,12,14,16,22,23]
private noncomputable def box1305 : List (Fin 29) := [2,5,9,12,19,22,28]
private noncomputable def box1306 : List (Fin 29) := [2,6,9,12,17,22,28]
private noncomputable def leaf193 : SignCertificate.Tree 29 := .leaf [(1827,box1286),(203,box1287),(232,box1288),(58,box1289),(87,box1290),(232,box1144),(87,box1291),(145,box1292),(232,box1293),(145,box1294),(29,box1295),(87,box1296),(203,box1297),(87,box1298),(696,box1299),(116,box1300),(696,box16),(696,box1301),(29,box1302),(29,box1303),(377,box644),(406,box1097),(87,box1304),(116,box1305),(87,box1306)] [(1102,box18)] 1421
private theorem checked193 : leaf193.checkCount tally 6 376740 mask190 pos190 neg192 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 28 6 pos190 neg192 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf193 thresholdOK eq190 checked193
private noncomputable def box1307 : List (Fin 29) := [1,2,10,14,19,23,27]
private noncomputable def pos194 := box1307 :: pos192
private noncomputable def neg194 := box1307 :: seedNeg
private noncomputable def mask194 := fullMask 1 box1307 ||| mask192
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1307 ||| a) eq192
private noncomputable def box1308 : List (Fin 29) := [6,8,11,14,17,18,25]
private noncomputable def box1309 : List (Fin 29) := [1,5,14,15,18,22,28]
private noncomputable def box1310 : List (Fin 29) := [2,6,9,13,16,22,28]
private noncomputable def box1311 : List (Fin 29) := [5,6,11,13,16,22,25]
private noncomputable def box1312 : List (Fin 29) := [5,7,12,13,16,22,24]
private noncomputable def box1313 : List (Fin 29) := [4,5,12,15,17,22,25]
private noncomputable def box1314 : List (Fin 29) := [5,7,9,13,17,21,25]
private noncomputable def box1315 : List (Fin 29) := [4,7,9,15,17,21,25]
private noncomputable def box1316 : List (Fin 29) := [3,6,12,15,17,21,25]
private noncomputable def box1317 : List (Fin 29) := [5,9,12,15,18,20,22]
private noncomputable def box1318 : List (Fin 29) := [5,9,14,16,18,19,22]
private noncomputable def box1319 : List (Fin 29) := [4,7,9,13,17,18,28]
private noncomputable def box1320 : List (Fin 29) := [4,6,11,15,17,18,27]
private noncomputable def box1321 : List (Fin 29) := [4,6,11,16,18,21,24]
private noncomputable def box1322 : List (Fin 29) := [5,6,13,16,17,20,24]
private noncomputable def box1323 : List (Fin 29) := [7,9,13,15,16,18,24]
private noncomputable def box1324 : List (Fin 29) := [4,6,12,15,17,22,24]
private noncomputable def box1325 : List (Fin 29) := [5,8,13,15,18,20,22]
private noncomputable def box1326 : List (Fin 29) := [4,7,9,16,18,22,24]
private noncomputable def box1327 : List (Fin 29) := [4,6,10,16,18,22,24]
private noncomputable def box1328 : List (Fin 29) := [4,6,9,14,18,22,25]
private noncomputable def leaf195 : SignCertificate.Tree 29 := .leaf [(145,box1308),(58,box1309),(1450,box16),(58,box1310),(1566,box1307),(116,box1311),(551,box1312),(58,box1313),(435,box1314),(348,box1315),(174,box1316),(87,box1317),(58,box1318),(58,box1319),(58,box1320),(493,box1321),(58,box1322),(145,box1323),(116,box1324),(174,box17),(29,box1325),(87,box1326),(58,box1327),(348,box1328)] [] 1624
private theorem checked195 : leaf195.checkCount tally 6 376740 mask192 pos192 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 28 6 pos192 neg194 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf195 thresholdOK eq192 checked195
private noncomputable def box1329 : List (Fin 29) := [0,1,12,16,22,25,27]
private noncomputable def pos196 := box1329 :: pos194
private noncomputable def neg196 := box1329 :: seedNeg
private noncomputable def mask196 : Nat := unionDigits% 29 1 1 mask180 [0,1,3,15,20,26,28] [4,5,9,10,15,18,22] [2,4,6,12,17,22,25] [4,6,8,10,14,18,24] [4,7,10,13,14,17,21] [0,1,10,16,20,25,27] [1,2,10,14,19,23,27] [0,1,12,16,22,25,27]
private theorem cached196 : fullMask 1 box1329 ||| mask194 = mask196 := by decide +kernel
private theorem eq196 : fullUnion 1 pos196 = mask196 := (congrArg (fun a => fullMask 1 box1329 ||| a) eq194).trans cached196
private noncomputable def box1330 : List (Fin 29) := [3,6,8,14,19,23,25]
private noncomputable def box1331 : List (Fin 29) := [3,6,9,13,19,22,25]
private noncomputable def box1332 : List (Fin 29) := [3,7,9,14,20,22,24]
private noncomputable def box1333 : List (Fin 29) := [2,6,10,15,17,19,28]
private noncomputable def box1334 : List (Fin 29) := [4,7,10,13,15,20,26]
private noncomputable def box1335 : List (Fin 29) := [4,7,11,13,19,20,24]
private noncomputable def box1336 : List (Fin 29) := [3,5,8,13,18,23,26]
private noncomputable def box1337 : List (Fin 29) := [3,6,8,13,18,20,27]
private noncomputable def box1338 : List (Fin 29) := [2,9,10,14,18,20,26]
private noncomputable def box1339 : List (Fin 29) := [2,6,10,16,18,21,26]
private noncomputable def box1340 : List (Fin 29) := [4,6,10,13,17,21,25]
private noncomputable def box1341 : List (Fin 29) := [4,6,11,14,18,21,24]
private noncomputable def box1342 : List (Fin 29) := [5,6,10,14,18,21,24]
private noncomputable def box1343 : List (Fin 29) := [4,9,12,15,16,20,23]
private noncomputable def box1344 : List (Fin 29) := [2,4,9,12,19,23,28]
private noncomputable def box1345 : List (Fin 29) := [2,5,8,12,17,23,28]
private noncomputable def box1346 : List (Fin 29) := [2,5,9,14,16,22,28]
private noncomputable def box1347 : List (Fin 29) := [2,5,9,12,16,23,28]
private noncomputable def box1348 : List (Fin 29) := [4,8,10,13,18,19,25]
private noncomputable def box1349 : List (Fin 29) := [4,8,12,14,17,19,24]
private noncomputable def box1350 : List (Fin 29) := [2,8,13,15,18,20,25]
private noncomputable def box1351 : List (Fin 29) := [3,8,10,13,18,22,24]
private noncomputable def box1352 : List (Fin 29) := [4,8,13,15,16,19,24]
private noncomputable def leaf197 : SignCertificate.Tree 29 := .leaf [(40136,box1146),(80127,box1329),(2755,box1330),(17777,box1331),(12412,box1332),(18734,box1333),(5104,box1334),(36482,box16),(23345,box1335),(8033,box1336),(870,box1337),(25375,box1338),(6003,box1339),(5945,box1340),(21170,box1341),(7743,box1342),(7047,box1343),(696,box1344),(7395,box1345),(2755,box1346),(14935,box1347),(4031,box1348),(8787,box1349),(5104,box1350),(2668,box1351),(4872,box1352)] [(34742,box18)] 80997
private theorem checked197 : leaf197.checkCount tally 6 376740 mask194 pos194 neg196 := by decide +kernel
private theorem ok197 : SignCertificate.Excludes 28 6 pos194 neg196 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf197 thresholdOK eq194 checked197
private noncomputable def box1353 : List (Fin 29) := [1,6,8,11,15,20,28]
private noncomputable def pos198 := box1353 :: pos196
private noncomputable def neg198 := box1353 :: seedNeg
private noncomputable def mask198 := fullMask 1 box1353 ||| mask196
private theorem eq198 : fullUnion 1 pos198 = mask198 := congrArg (fun a => fullMask 1 box1353 ||| a) eq196
private noncomputable def box1354 : List (Fin 29) := [3,7,10,15,17,22,24]
private noncomputable def box1355 : List (Fin 29) := [3,7,9,16,18,22,24]
private noncomputable def box1356 : List (Fin 29) := [1,7,9,14,19,24,27]
private noncomputable def box1357 : List (Fin 29) := [3,4,9,14,16,24,27]
private noncomputable def box1358 : List (Fin 29) := [2,6,10,16,18,23,25]
private noncomputable def box1359 : List (Fin 29) := [3,6,11,14,16,22,25]
private noncomputable def box1360 : List (Fin 29) := [2,7,10,16,19,21,25]
private noncomputable def box1361 : List (Fin 29) := [2,4,10,15,19,22,27]
private noncomputable def box1362 : List (Fin 29) := [2,10,12,14,16,22,25]
private noncomputable def box1363 : List (Fin 29) := [2,4,11,13,18,24,27]
private noncomputable def box1364 : List (Fin 29) := [3,7,9,12,18,23,25]
private noncomputable def box1365 : List (Fin 29) := [3,4,7,13,18,25,27]
private noncomputable def box1366 : List (Fin 29) := [4,6,9,13,18,21,25]
private noncomputable def box1367 : List (Fin 29) := [4,7,12,14,18,19,24]
private noncomputable def box1368 : List (Fin 29) := [2,9,10,13,19,22,25]
private noncomputable def box1369 : List (Fin 29) := [2,5,10,12,17,24,27]
private noncomputable def box1370 : List (Fin 29) := [3,5,10,14,17,24,25]
private noncomputable def leaf199 : SignCertificate.Tree 29 := .leaf [(261,box16),(1160,box1353),(1160,box17),(29,box1354),(319,box1355),(261,box1356),(87,box1357),(145,box908),(29,box1358),(29,box1359),(58,box1360),(638,box1361),(348,box1362),(87,box1363),(348,box1364),(145,box1365),(203,box1366),(261,box1367),(58,box1368),(203,box1369),(58,box1370)] [] 1421
private theorem checked199 : leaf199.checkCount tally 6 376740 mask196 pos196 neg198 := by decide +kernel
private theorem ok199 : SignCertificate.Excludes 28 6 pos196 neg198 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf199 thresholdOK eq196 checked199
private noncomputable def box1371 : List (Fin 29) := [4,5,9,15,16,21,25]
private noncomputable def pos200 := box1371 :: pos198
private noncomputable def neg200 := box1371 :: seedNeg
private noncomputable def mask200 := fullMask 1 box1371 ||| mask198
private theorem eq200 : fullUnion 1 pos200 = mask200 := congrArg (fun a => fullMask 1 box1371 ||| a) eq198
private noncomputable def box1372 : List (Fin 29) := [5,7,12,13,16,20,23]
private noncomputable def box1373 : List (Fin 29) := [4,7,10,13,18,21,23]
private noncomputable def box1374 : List (Fin 29) := [2,6,10,16,19,21,25]
private noncomputable def box1375 : List (Fin 29) := [2,9,11,16,17,21,24]
private noncomputable def box1376 : List (Fin 29) := [2,6,12,15,19,22,24]
private noncomputable def box1377 : List (Fin 29) := [1,6,12,15,18,22,27]
private noncomputable def box1378 : List (Fin 29) := [1,5,12,14,17,25,27]
private noncomputable def box1379 : List (Fin 29) := [2,5,9,13,17,23,27]
private noncomputable def box1380 : List (Fin 29) := [1,5,9,15,17,24,28]
private noncomputable def box1381 : List (Fin 29) := [2,7,11,13,19,21,25]
private noncomputable def box1382 : List (Fin 29) := [2,7,13,15,17,22,24]
private noncomputable def box1383 : List (Fin 29) := [2,7,10,15,17,22,25]
private noncomputable def box1384 : List (Fin 29) := [1,7,14,16,19,22,25]
private noncomputable def box1385 : List (Fin 29) := [4,5,10,12,17,23,25]
private noncomputable def box1386 : List (Fin 29) := [5,9,12,13,17,19,22]
private noncomputable def box1387 : List (Fin 29) := [4,8,11,14,17,19,23]
private noncomputable def leaf201 : SignCertificate.Tree 29 := .leaf [(29,box1372),(319,box1373),(29,box17),(29,box917),(783,box16),(58,box1374),(58,box1375),(261,box1376),(145,box1377),(348,box720),(58,box1378),(261,box1379),(29,box1380),(319,box1371),(29,box1381),(116,box1382),(29,box1383),(232,box1384),(29,box901),(29,box1385),(29,box1386),(145,box1387)] [] 812
private theorem checked201 : leaf201.checkCount tally 6 376740 mask198 pos198 neg200 := by decide +kernel
private theorem ok201 : SignCertificate.Excludes 28 6 pos198 neg200 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf201 thresholdOK eq198 checked201
private noncomputable def box1388 : List (Fin 29) := [1,4,14,15,19,20,25]
private noncomputable def box1389 : List (Fin 29) := [1,4,12,16,17,20,26]
private noncomputable def box1390 : List (Fin 29) := [1,2,11,17,21,24,25]
private noncomputable def box1391 : List (Fin 29) := [2,4,6,10,17,19,28]
private noncomputable def box1392 : List (Fin 29) := [0,5,12,16,19,24,26]
private noncomputable def box1393 : List (Fin 29) := [0,5,10,12,21,23,28]
private noncomputable def box1394 : List (Fin 29) := [6,9,10,13,14,16,21]
private noncomputable def box1395 : List (Fin 29) := [3,8,12,13,15,16,24]
private noncomputable def box1396 : List (Fin 29) := [2,4,7,9,13,24,27]
private noncomputable def box1397 : List (Fin 29) := [5,6,7,9,15,24,25]
private noncomputable def box1398 : List (Fin 29) := [2,5,6,9,17,22,27]
private noncomputable def leaf202 : SignCertificate.Tree 29 := .leaf [(4002,box1388),(4524,box1389),(1073,box1390),(522,box1391),(4002,box1392),(8004,box1393),(87,box1394),(2378,box1395),(116,box1396),(2204,box1397),(8410,box1398)] [] 8526
private theorem checked202 : leaf202.checkCount tally 6 376740 mask200 pos200 seedNeg := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 28 6 pos200 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf202 thresholdOK eq200 checked202
private theorem ok200 : SignCertificate.Excludes 28 6 pos198 seedNeg := SignCertificate.splitExcludes box1371 (by decide) ok202 ok201
private theorem ok198 : SignCertificate.Excludes 28 6 pos196 seedNeg := SignCertificate.splitExcludes box1353 (by decide) ok200 ok199
private theorem ok196 : SignCertificate.Excludes 28 6 pos194 seedNeg := SignCertificate.splitExcludes box1329 (by decide) ok198 ok197
private theorem ok194 : SignCertificate.Excludes 28 6 pos192 seedNeg := SignCertificate.splitExcludes box1307 (by decide) ok196 ok195
private theorem ok192 : SignCertificate.Excludes 28 6 pos190 seedNeg := SignCertificate.splitExcludes box1286 (by decide) ok194 ok193
private theorem ok190 : SignCertificate.Excludes 28 6 pos188 seedNeg := SignCertificate.splitExcludes box1275 (by decide) ok192 ok191
private theorem ok188 : SignCertificate.Excludes 28 6 pos186 seedNeg := SignCertificate.splitExcludes box1263 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 28 6 pos184 seedNeg := SignCertificate.splitExcludes box1254 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 28 6 pos182 seedNeg := SignCertificate.splitExcludes box1237 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 28 6 pos180 seedNeg := SignCertificate.splitExcludes box1222 (by decide) ok184 ok183
private theorem ok180 : SignCertificate.Excludes 28 6 pos178 seedNeg := SignCertificate.splitExcludes box1212 (by decide) ok182 ok181
private theorem ok178 : SignCertificate.Excludes 28 6 pos176 seedNeg := SignCertificate.splitExcludes box1200 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box1189 (by decide) ok178 ok177
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box792 (by decide) ok176 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box784 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box768 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box760 (by decide) ok110 ok109
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box18 (by decide) ok108 ok1

theorem region36 : SignCertificate.Excludes 28 6 [[0,6,13,18,21,22,24],[1,5,10,14,17,21,23],[4,6,7,10,12,16,21],[1,7,12,14,15,18,21],[0,10,12,13,18,21,26],[1,4,7,10,15,19,27],[2,6,9,12,15,18,24],[1,6,9,13,16,20,24],[0,4,12,14,18,20,28],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,3,8,11,20,26,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
