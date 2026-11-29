import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,4,7,11,14,19,27]
private noncomputable def box1 : List (Fin 29) := [1,4,10,12,15,19,22]
private noncomputable def box2 : List (Fin 29) := [3,6,8,10,13,16,22]
private noncomputable def box3 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box4 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box5 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box6 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box7 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box8 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box9 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9]
private noncomputable def box10 : List (Fin 29) := [0,5,8,13,15,21,28]
private noncomputable def box11 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box12 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box10,box11,box12]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [3,6,8,10,13,16,22] [1,4,10,12,15,19,22] [1,4,7,11,14,19,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box13 : List (Fin 29) := [2,5,7,11,16,21,24]
private noncomputable def pos0 := box13 :: seedPos
private noncomputable def neg0 := box13 :: seedNeg
private noncomputable def mask0 := fullMask 1 box13 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box13 ||| a) seedEq
private noncomputable def box14 : List (Fin 29) := [1,9,10,18,23,25,27]
private noncomputable def box15 : List (Fin 29) := [1,11,15,19,22,23,26]
private noncomputable def box16 : List (Fin 29) := [1,10,15,18,19,23,27]
private noncomputable def box17 : List (Fin 29) := [4,9,10,14,15,26,27]
private noncomputable def box18 : List (Fin 29) := [1,9,12,15,20,26,27]
private noncomputable def box19 : List (Fin 29) := [1,10,13,15,19,26,27]
private noncomputable def leaf1 : SignCertificate.Tree 29 := .leaf [(348,box11),(841,box13),(203,box14),(58,box10),(29,box15),(87,box16),(29,box17),(58,box18),(29,box19)] [] 406
private theorem checked1 : leaf1.checkCount tally 6 376740 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box20 : List (Fin 29) := [1,4,9,14,17,22,25]
private noncomputable def pos2 := box20 :: pos0
private noncomputable def neg2 := box20 :: seedNeg
private noncomputable def mask2 := fullMask 1 box20 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box20 ||| a) eq0
private noncomputable def box21 : List (Fin 29) := [2,9,13,16,17,22,27]
private noncomputable def box22 : List (Fin 29) := [1,7,12,18,21,24,27]
private noncomputable def box23 : List (Fin 29) := [6,8,10,17,20,23,24]
private noncomputable def box24 : List (Fin 29) := [3,10,11,13,19,21,27]
private noncomputable def box25 : List (Fin 29) := [3,7,11,12,19,24,27]
private noncomputable def box26 : List (Fin 29) := [5,8,13,17,18,20,25]
private noncomputable def box27 : List (Fin 29) := [6,11,13,17,18,20,24]
private noncomputable def box28 : List (Fin 29) := [6,7,14,18,20,21,24]
private noncomputable def box29 : List (Fin 29) := [3,8,11,16,19,20,27]
private noncomputable def box30 : List (Fin 29) := [3,15,17,18,20,21,24]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(87,box21),(29,box22),(319,box11),(29,box23),(4350,box20),(58,box24),(1914,box10),(1885,box25),(116,box26),(58,box27),(116,box28),(174,box29),(116,box30)] [] 2233
private theorem checked3 : leaf3.checkCount tally 6 376740 mask0 pos0 neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 pos0 neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK eq0 checked3
private noncomputable def box31 : List (Fin 29) := [1,4,11,14,18,20,23]
private noncomputable def pos4 := box31 :: pos2
private noncomputable def neg4 := box31 :: seedNeg
private noncomputable def mask4 := fullMask 1 box31 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box31 ||| a) eq2
private noncomputable def box32 : List (Fin 29) := [6,7,8,16,17,24,27]
private noncomputable def box33 : List (Fin 29) := [3,7,10,12,19,25,27]
private noncomputable def box34 : List (Fin 29) := [3,6,9,12,22,26,27]
private noncomputable def box35 : List (Fin 29) := [2,6,9,16,21,25,27]
private noncomputable def box36 : List (Fin 29) := [2,9,10,16,17,26,27]
private noncomputable def box37 : List (Fin 29) := [3,8,10,16,17,25,26]
private noncomputable def box38 : List (Fin 29) := [3,7,9,16,19,25,26]
private noncomputable def box39 : List (Fin 29) := [3,6,10,17,20,23,26]
private noncomputable def box40 : List (Fin 29) := [2,7,10,17,22,24,26]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(87,box32),(870,box31),(609,box10),(232,box33),(116,box34),(116,box35),(58,box36),(116,box37),(116,box38),(29,box39),(174,box40)] [] 609
private theorem checked5 : leaf5.checkCount tally 6 376740 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box41 : List (Fin 29) := [1,5,7,10,16,23,26]
private noncomputable def pos6 := box41 :: pos4
private noncomputable def neg6 := box41 :: seedNeg
private noncomputable def mask6 := fullMask 1 box41 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box41 ||| a) eq4
private noncomputable def box42 : List (Fin 29) := [2,9,12,17,21,23,25]
private noncomputable def box43 : List (Fin 29) := [3,10,13,17,20,22,24]
private noncomputable def box44 : List (Fin 29) := [3,9,12,18,19,21,25]
private noncomputable def box45 : List (Fin 29) := [3,9,12,15,19,22,25]
private noncomputable def box46 : List (Fin 29) := [2,6,13,16,20,22,27]
private noncomputable def box47 : List (Fin 29) := [2,7,11,15,21,22,27]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(29,box42),(174,box11),(348,box41),(29,box43),(29,box10),(58,box44),(116,box45),(29,box46),(29,box47)] [] 203
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box48 : List (Fin 29) := [2,4,10,12,16,18,25]
private noncomputable def pos8 := box48 :: pos6
private noncomputable def neg8 := box48 :: seedNeg
private noncomputable def mask8 := fullMask 1 box48 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box48 ||| a) eq6
private noncomputable def box49 : List (Fin 29) := [3,7,9,13,20,23,27]
private noncomputable def box50 : List (Fin 29) := [1,9,11,17,21,24,27]
private noncomputable def box51 : List (Fin 29) := [1,7,11,19,23,24,27]
private noncomputable def box52 : List (Fin 29) := [3,7,9,15,19,22,27]
private noncomputable def box53 : List (Fin 29) := [3,7,9,16,19,24,26]
private noncomputable def box54 : List (Fin 29) := [3,6,9,18,20,24,26]
private noncomputable def box55 : List (Fin 29) := [6,9,11,14,19,22,24]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(203,box10),(261,box48),(29,box49),(29,box50),(87,box51),(87,box12),(58,box52),(29,box53),(29,box54),(29,box55)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask6 pos6 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos6 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq6 checked9
private noncomputable def box56 : List (Fin 29) := [0,10,12,16,18,20,25]
private noncomputable def pos10 := box56 :: pos8
private noncomputable def neg10 := box56 :: seedNeg
private noncomputable def mask10 := fullMask 1 box56 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box56 ||| a) eq8
private noncomputable def box57 : List (Fin 29) := [2,7,9,11,15,19,24]
private noncomputable def pos11 := box57 :: pos8
private noncomputable def neg11 := box57 :: neg10
private noncomputable def mask11 := fullMask 1 box57 ||| mask8
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box57 ||| a) eq8
private noncomputable def box58 : List (Fin 29) := [3,6,8,14,21,25,27]
private noncomputable def box59 : List (Fin 29) := [3,4,10,17,22,25,27]
private noncomputable def box60 : List (Fin 29) := [4,6,9,16,18,22,27]
private noncomputable def box61 : List (Fin 29) := [1,6,12,18,20,26,27]
private noncomputable def box62 : List (Fin 29) := [3,6,10,12,20,25,27]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(87,box11),(261,box57),(174,box12),(116,box10),(29,box58),(87,box59),(29,box60),(29,box61),(29,box62)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask8 pos8 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos8 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq8 checked12
private noncomputable def box63 : List (Fin 29) := [2,3,6,16,19,22,24]
private noncomputable def pos13 := box63 :: pos11
private noncomputable def neg13 := box63 :: neg10
private noncomputable def mask13 := fullMask 1 box63 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box63 ||| a) eq11
private noncomputable def box64 : List (Fin 29) := [4,7,9,12,17,26,27]
private noncomputable def box65 : List (Fin 29) := [4,7,10,12,18,23,27]
private noncomputable def box66 : List (Fin 29) := [1,8,11,14,23,26,27]
private noncomputable def box67 : List (Fin 29) := [6,8,11,13,14,26,27]
private noncomputable def box68 : List (Fin 29) := [4,7,10,14,18,23,26]
private noncomputable def box69 : List (Fin 29) := [3,9,11,14,17,23,26]
private noncomputable def box70 : List (Fin 29) := [4,7,9,11,19,26,27]
private noncomputable def box71 : List (Fin 29) := [4,7,9,11,22,24,27]
private noncomputable def box72 : List (Fin 29) := [4,7,11,14,19,23,25]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(203,box63),(203,box10),(145,box56),(29,box64),(29,box65),(58,box66),(29,box67),(29,box68),(29,box69),(29,box70),(29,box71),(29,box72)] [] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box73 : List (Fin 29) := [2,4,6,7,9,21,28]
private noncomputable def pos15 := box73 :: pos13
private noncomputable def neg15 := box73 :: neg10
private noncomputable def mask15 : Nat := unionDigits% 29 1 1 seedMask [2,5,7,11,16,21,24] [1,4,9,14,17,22,25] [1,4,11,14,18,20,23] [1,5,7,10,16,23,26] [2,4,10,12,16,18,25] [2,7,9,11,15,19,24] [2,3,6,16,19,22,24] [2,4,6,7,9,21,28]
private theorem cached15 : fullMask 1 box73 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box73 ||| a) eq13).trans cached15
private noncomputable def box74 : List (Fin 29) := [1,9,14,15,19,24,27]
private noncomputable def box75 : List (Fin 29) := [5,8,11,14,15,24,26]
private noncomputable def box76 : List (Fin 29) := [3,7,8,15,19,24,27]
private noncomputable def box77 : List (Fin 29) := [3,8,12,14,17,21,27]
private noncomputable def box78 : List (Fin 29) := [3,5,14,15,17,24,27]
private noncomputable def box79 : List (Fin 29) := [5,10,11,15,19,21,24]
private noncomputable def box80 : List (Fin 29) := [3,8,11,14,18,23,26]
private noncomputable def box81 : List (Fin 29) := [5,8,11,14,20,23,24]
private noncomputable def box82 : List (Fin 29) := [3,8,11,15,16,22,27]
private noncomputable def box83 : List (Fin 29) := [3,8,14,17,20,22,24]
private noncomputable def box84 : List (Fin 29) := [3,8,11,13,19,23,26]
private noncomputable def box85 : List (Fin 29) := [3,5,13,15,19,22,27]
private noncomputable def box86 : List (Fin 29) := [3,8,13,14,19,23,25]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(812,box73),(754,box56),(348,box74),(29,box75),(116,box76),(87,box77),(145,box78),(522,box12),(58,box79),(87,box80),(29,box81),(87,box82),(29,box83),(174,box84),(29,box85),(58,box86)] [] 812
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box87 : List (Fin 29) := [2,4,7,11,17,22,27]
private noncomputable def pos17 := box87 :: pos15
private noncomputable def neg17 := box87 :: neg10
private noncomputable def mask17 := fullMask 1 box87 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box87 ||| a) eq15
private noncomputable def box88 : List (Fin 29) := [3,6,9,17,20,24,26]
private noncomputable def box89 : List (Fin 29) := [3,6,12,14,18,24,26]
private noncomputable def box90 : List (Fin 29) := [6,8,10,14,22,23,24]
private noncomputable def box91 : List (Fin 29) := [3,9,13,14,19,22,25]
private noncomputable def box92 : List (Fin 29) := [3,8,9,16,19,23,26]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(203,box10),(203,box87),(174,box56),(87,box88),(58,box89),(29,box90),(29,box91),(29,box92),(29,box12)] [] 203
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box93 : List (Fin 29) := [3,4,9,11,16,19,25]
private noncomputable def pos19 := box93 :: pos17
private noncomputable def neg19 := box93 :: neg10
private noncomputable def mask19 := fullMask 1 box93 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box93 ||| a) eq17
private noncomputable def box94 : List (Fin 29) := [2,7,10,18,22,23,26]
private noncomputable def box95 : List (Fin 29) := [1,7,11,17,21,24,27]
private noncomputable def box96 : List (Fin 29) := [1,7,12,17,21,23,27]
private noncomputable def box97 : List (Fin 29) := [2,5,11,17,22,23,27]
private noncomputable def box98 : List (Fin 29) := [2,6,12,16,20,24,26]
private noncomputable def box99 : List (Fin 29) := [6,7,12,14,18,23,24]
private noncomputable def box100 : List (Fin 29) := [2,6,9,17,20,24,27]
private noncomputable def box101 : List (Fin 29) := [2,7,10,14,20,24,27]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(203,box93),(203,box10),(29,box94),(87,box12),(58,box56),(29,box95),(29,box96),(29,box97),(29,box98),(29,box99),(29,box100),(87,box101)] [] 203
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box102 : List (Fin 29) := [1,3,5,9,14,22,28]
private noncomputable def pos21 := box102 :: pos19
private noncomputable def neg21 := box102 :: neg10
private noncomputable def mask21 := fullMask 1 box102 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box102 ||| a) eq19
private noncomputable def box103 : List (Fin 29) := [2,7,12,17,19,21,27]
private noncomputable def box104 : List (Fin 29) := [5,6,8,13,19,24,27]
private noncomputable def box105 : List (Fin 29) := [4,6,8,17,21,23,26]
private noncomputable def box106 : List (Fin 29) := [4,7,10,14,19,21,26]
private noncomputable def box107 : List (Fin 29) := [4,7,11,15,20,23,24]
private noncomputable def box108 : List (Fin 29) := [2,7,11,15,19,24,26]
private noncomputable def box109 : List (Fin 29) := [2,7,12,15,17,24,27]
private noncomputable def box110 : List (Fin 29) := [4,6,11,14,17,24,26]
private noncomputable def box111 : List (Fin 29) := [2,8,11,13,19,23,27]
private noncomputable def box112 : List (Fin 29) := [2,6,11,13,21,24,27]
private noncomputable def box113 : List (Fin 29) := [4,8,12,15,17,21,25]
private noncomputable def box114 : List (Fin 29) := [4,7,8,15,18,23,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(29,box103),(203,box102),(174,box56),(29,box104),(58,box105),(29,box106),(29,box107),(58,box108),(29,box109),(29,box110),(58,box111),(29,box112),(29,box12),(29,box113),(29,box114)] [] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box115 : List (Fin 29) := [2,4,7,9,19,24,27]
private noncomputable def pos23 := box115 :: pos21
private noncomputable def neg23 := box115 :: neg10
private noncomputable def mask23 := fullMask 1 box115 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box115 ||| a) eq21
private noncomputable def box116 : List (Fin 29) := [2,7,11,17,18,22,27]
private noncomputable def box117 : List (Fin 29) := [3,6,12,16,17,23,26]
private noncomputable def box118 : List (Fin 29) := [3,6,10,14,21,23,26]
private noncomputable def box119 : List (Fin 29) := [4,6,11,13,20,22,26]
private noncomputable def box120 : List (Fin 29) := [3,9,11,17,20,22,24]
private noncomputable def box121 : List (Fin 29) := [9,10,11,15,17,22,23]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(29,box116),(406,box10),(377,box115),(406,box56),(145,box117),(232,box118),(29,box119),(29,box120),(29,box121)] [] 406
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box122 : List (Fin 29) := [1,3,12,16,17,22,24]
private noncomputable def pos25 := box122 :: pos23
private noncomputable def neg25 := box122 :: neg10
private noncomputable def mask25 := fullMask 1 box122 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box122 ||| a) eq23
private noncomputable def box123 : List (Fin 29) := [4,7,9,11,19,25,27]
private noncomputable def box124 : List (Fin 29) := [4,7,10,11,20,23,27]
private noncomputable def box125 : List (Fin 29) := [4,6,10,11,19,25,27]
private noncomputable def box126 : List (Fin 29) := [2,6,10,16,20,25,26]
private noncomputable def box127 : List (Fin 29) := [2,6,9,18,20,23,27]
private noncomputable def box128 : List (Fin 29) := [4,6,9,14,19,23,26]
private noncomputable def box129 : List (Fin 29) := [2,7,11,14,19,25,26]
private noncomputable def box130 : List (Fin 29) := [2,9,10,14,18,23,27]
private noncomputable def box131 : List (Fin 29) := [6,9,10,14,18,20,25]
private noncomputable def box132 : List (Fin 29) := [4,7,10,17,18,20,26]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(203,box10),(203,box122),(29,box123),(58,box124),(29,box125),(29,box126),(58,box127),(58,box128),(87,box129),(29,box130),(29,box131),(29,box132)] [] 203
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box133 : List (Fin 29) := [1,4,10,14,17,20,26]
private noncomputable def pos27 := box133 :: pos25
private noncomputable def neg27 := box133 :: neg10
private noncomputable def mask27 := fullMask 1 box133 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box133 ||| a) eq25
private noncomputable def box134 : List (Fin 29) := [2,7,8,15,23,24,27]
private noncomputable def box135 : List (Fin 29) := [5,6,12,16,18,23,24]
private noncomputable def box136 : List (Fin 29) := [5,6,9,16,19,23,25]
private noncomputable def box137 : List (Fin 29) := [3,7,11,16,22,23,24]
private noncomputable def box138 : List (Fin 29) := [3,7,11,14,19,23,25]
private noncomputable def box139 : List (Fin 29) := [2,7,12,16,20,24,25]
private noncomputable def box140 : List (Fin 29) := [3,7,10,16,21,22,25]
private noncomputable def box141 : List (Fin 29) := [2,6,11,19,22,24,25]
private noncomputable def box142 : List (Fin 29) := [3,7,9,12,19,24,27]
private noncomputable def box143 : List (Fin 29) := [3,8,9,12,18,24,27]
private noncomputable def box144 : List (Fin 29) := [3,6,11,17,19,23,25]
private noncomputable def box145 : List (Fin 29) := [2,6,12,20,21,23,25]
private noncomputable def box146 : List (Fin 29) := [2,9,12,15,19,23,25]
private noncomputable def box147 : List (Fin 29) := [2,7,11,17,22,23,25]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(87,box134),(87,box135),(1073,box133),(29,box136),(812,box10),(29,box137),(58,box138),(87,box139),(58,box140),(58,box141),(348,box142),(116,box143),(203,box144),(58,box145),(116,box146),(145,box147)] [] 812
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box148 : List (Fin 29) := [1,2,7,12,18,26,27]
private noncomputable def pos29 := box148 :: pos27
private noncomputable def neg29 := box148 :: neg10
private noncomputable def mask29 := fullMask 1 box148 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box148 ||| a) eq27
private noncomputable def box149 : List (Fin 29) := [4,7,10,15,17,23,25]
private noncomputable def box150 : List (Fin 29) := [4,8,11,14,17,21,25]
private noncomputable def box151 : List (Fin 29) := [4,9,11,16,18,20,24]
private noncomputable def box152 : List (Fin 29) := [4,9,10,14,19,22,24]
private noncomputable def box153 : List (Fin 29) := [3,8,11,13,19,23,25]
private noncomputable def box154 : List (Fin 29) := [3,8,11,15,18,22,25]
private noncomputable def box155 : List (Fin 29) := [3,6,11,15,20,23,25]
private noncomputable def box156 : List (Fin 29) := [4,10,13,14,16,22,24]
private noncomputable def box157 : List (Fin 29) := [3,6,15,17,21,22,24]
private noncomputable def box158 : List (Fin 29) := [3,10,13,16,17,20,25]
private noncomputable def box159 : List (Fin 29) := [6,10,14,16,17,19,23]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(1015,box148),(116,box149),(29,box150),(1015,box10),(203,box151),(609,box152),(29,box153),(29,box154),(725,box155),(58,box156),(145,box157),(87,box158),(145,box159)] [] 1015
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box160 : List (Fin 29) := [1,4,9,14,19,22,26]
private noncomputable def pos31 := box160 :: pos29
private noncomputable def neg31 := box160 :: neg10
private noncomputable def mask31 : Nat := unionDigits% 29 1 1 mask15 [2,4,7,11,17,22,27] [3,4,9,11,16,19,25] [1,3,5,9,14,22,28] [2,4,7,9,19,24,27] [1,3,12,16,17,22,24] [1,4,10,14,17,20,26] [1,2,7,12,18,26,27] [1,4,9,14,19,22,26]
private theorem cached31 : fullMask 1 box160 ||| mask29 = mask31 := by decide +kernel
private theorem eq31 : fullUnion 1 pos31 = mask31 := (congrArg (fun a => fullMask 1 box160 ||| a) eq29).trans cached31
private noncomputable def box161 : List (Fin 29) := [2,6,11,17,22,24,25]
private noncomputable def box162 : List (Fin 29) := [3,6,11,16,18,24,25]
private noncomputable def box163 : List (Fin 29) := [3,7,11,12,17,23,27]
private noncomputable def box164 : List (Fin 29) := [3,7,10,16,18,20,27]
private noncomputable def box165 : List (Fin 29) := [5,7,10,15,18,22,24]
private noncomputable def box166 : List (Fin 29) := [3,7,10,12,18,23,27]
private noncomputable def box167 : List (Fin 29) := [2,7,11,16,20,24,25]
private noncomputable def box168 : List (Fin 29) := [2,6,12,17,20,24,25]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(203,box10),(58,box56),(261,box160),(29,box161),(58,box162),(87,box163),(29,box164),(29,box165),(29,box166),(29,box167),(29,box168)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box169 : List (Fin 29) := [3,4,6,10,17,23,27]
private noncomputable def pos33 := box169 :: pos31
private noncomputable def neg33 := box169 :: neg10
private noncomputable def mask33 := fullMask 1 box169 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box169 ||| a) eq31
private noncomputable def box170 : List (Fin 29) := [1,7,14,18,19,24,26]
private noncomputable def box171 : List (Fin 29) := [1,9,13,17,20,22,26]
private noncomputable def box172 : List (Fin 29) := [2,9,11,14,19,22,26]
private noncomputable def box173 : List (Fin 29) := [2,7,9,17,20,24,26]
private noncomputable def box174 : List (Fin 29) := [2,9,12,16,20,23,24]
private noncomputable def box175 : List (Fin 29) := [6,7,9,14,19,21,25]
private noncomputable def box176 : List (Fin 29) := [2,7,12,15,20,24,25]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(203,box10),(203,box169),(58,box170),(29,box171),(116,box56),(87,box172),(29,box173),(29,box174),(29,box175),(58,box176)] [] 203
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box177 : List (Fin 29) := [2,4,7,11,22,24,26]
private noncomputable def pos35 := box177 :: pos33
private noncomputable def neg35 := box177 :: neg10
private noncomputable def mask35 := fullMask 1 box177 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box177 ||| a) eq33
private noncomputable def box178 : List (Fin 29) := [3,6,14,16,17,23,25]
private noncomputable def box179 : List (Fin 29) := [3,6,9,15,18,22,27]
private noncomputable def box180 : List (Fin 29) := [3,6,9,13,19,23,27]
private noncomputable def box181 : List (Fin 29) := [3,8,12,14,17,19,27]
private noncomputable def box182 : List (Fin 29) := [6,9,12,15,17,19,23]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(203,box56),(203,box10),(203,box177),(29,box178),(58,box179),(87,box180),(29,box181),(29,box182)] [] 203
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box183 : List (Fin 29) := [1,3,6,8,13,25,28]
private noncomputable def pos37 := box183 :: pos35
private noncomputable def neg37 := box183 :: neg10
private noncomputable def mask37 := fullMask 1 box183 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box183 ||| a) eq35
private noncomputable def box184 : List (Fin 29) := [4,7,11,16,19,22,23]
private noncomputable def box185 : List (Fin 29) := [4,7,11,15,17,22,24]
private noncomputable def box186 : List (Fin 29) := [2,9,13,15,19,23,24]
private noncomputable def box187 : List (Fin 29) := [2,9,11,14,19,20,27]
private noncomputable def box188 : List (Fin 29) := [2,7,9,16,18,23,27]
private noncomputable def box189 : List (Fin 29) := [4,7,9,12,18,21,27]
private noncomputable def box190 : List (Fin 29) := [4,8,10,14,18,21,24]
private noncomputable def box191 : List (Fin 29) := [2,5,12,17,19,22,27]
private noncomputable def box192 : List (Fin 29) := [2,5,12,15,21,22,27]
private noncomputable def box193 : List (Fin 29) := [2,5,10,15,20,24,27]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(203,box183),(87,box12),(116,box56),(58,box184),(87,box185),(29,box186),(58,box187),(29,box188),(29,box189),(58,box190),(29,box191),(29,box192),(29,box193)] [] 203
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box194 : List (Fin 29) := [3,4,10,12,14,22,25]
private noncomputable def pos39 := box194 :: pos37
private noncomputable def neg39 := box194 :: neg10
private noncomputable def mask39 := fullMask 1 box194 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box194 ||| a) eq37
private noncomputable def box195 : List (Fin 29) := [2,5,13,15,18,23,27]
private noncomputable def box196 : List (Fin 29) := [3,9,11,15,20,22,23]
private noncomputable def box197 : List (Fin 29) := [2,6,9,15,19,24,27]
private noncomputable def box198 : List (Fin 29) := [2,5,11,19,20,23,26]
private noncomputable def box199 : List (Fin 29) := [3,5,9,18,20,23,26]
private noncomputable def box200 : List (Fin 29) := [4,7,9,15,18,20,26]
private noncomputable def box201 : List (Fin 29) := [5,7,9,13,18,20,26]
private noncomputable def box202 : List (Fin 29) := [2,7,14,17,19,23,24]
private noncomputable def box203 : List (Fin 29) := [1,9,16,18,22,23,24]
private noncomputable def box204 : List (Fin 29) := [2,7,11,15,17,24,26]
private noncomputable def box205 : List (Fin 29) := [1,7,11,16,19,23,27]
private noncomputable def box206 : List (Fin 29) := [1,6,15,17,20,23,26]
private noncomputable def box207 : List (Fin 29) := [2,6,9,18,20,24,26]
private noncomputable def leaf40 : SignCertificate.Tree 29 := .leaf [(29,box195),(290,box196),(2523,box194),(464,box56),(2842,box10),(1102,box197),(29,box198),(29,box199),(319,box200),(87,box201),(58,box202),(58,box203),(667,box204),(1711,box205),(609,box206),(957,box207)] [] 2842
private theorem checked40 : leaf40.checkCount tally 6 376740 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 28 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box208 : List (Fin 29) := [1,2,6,11,17,24,28]
private noncomputable def pos41 := box208 :: pos39
private noncomputable def neg41 := box208 :: neg10
private noncomputable def mask41 := fullMask 1 box208 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box208 ||| a) eq39
private noncomputable def box209 : List (Fin 29) := [2,5,12,14,20,23,27]
private noncomputable def box210 : List (Fin 29) := [1,8,11,15,20,24,26]
private noncomputable def box211 : List (Fin 29) := [4,5,9,15,18,22,27]
private noncomputable def box212 : List (Fin 29) := [4,8,12,13,15,20,26]
private noncomputable def box213 : List (Fin 29) := [3,7,12,13,15,22,27]
private noncomputable def box214 : List (Fin 29) := [4,8,11,14,18,21,23]
private noncomputable def box215 : List (Fin 29) := [4,7,13,14,19,21,23]
private noncomputable def box216 : List (Fin 29) := [3,8,11,14,16,21,26]
private noncomputable def box217 : List (Fin 29) := [3,5,9,14,20,23,27]
private noncomputable def box218 : List (Fin 29) := [3,8,9,13,19,22,26]
private noncomputable def box219 : List (Fin 29) := [3,7,10,14,20,22,25]
private noncomputable def box220 : List (Fin 29) := [4,8,9,14,15,21,27]
private noncomputable def box221 : List (Fin 29) := [4,6,8,14,19,23,26]
private noncomputable def box222 : List (Fin 29) := [4,7,8,15,16,22,27]
private noncomputable def box223 : List (Fin 29) := [4,7,9,13,16,23,26]
private noncomputable def box224 : List (Fin 29) := [4,7,12,14,16,19,26]
private noncomputable def box225 : List (Fin 29) := [5,7,10,12,19,21,25]
private noncomputable def box226 : List (Fin 29) := [3,5,9,15,19,23,27]
private noncomputable def box227 : List (Fin 29) := [4,8,10,13,16,22,25]
private noncomputable def leaf42 : SignCertificate.Tree 29 := .leaf [(58,box209),(1972,box208),(58,box210),(1102,box56),(870,box12),(145,box211),(58,box212),(145,box213),(58,box10),(116,box214),(174,box215),(29,box216),(116,box217),(580,box218),(638,box219),(551,box220),(58,box221),(464,box222),(87,box223),(290,box224),(232,box225),(551,box226),(58,box227)] [] 2030
private theorem checked42 : leaf42.checkCount tally 6 376740 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 28 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box228 : List (Fin 29) := [1,2,6,19,23,25,27]
private noncomputable def pos43 := box228 :: pos41
private noncomputable def neg43 := box228 :: neg10
private noncomputable def mask43 := fullMask 1 box228 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box228 ||| a) eq41
private noncomputable def box229 : List (Fin 29) := [4,7,10,12,17,21,26]
private noncomputable def box230 : List (Fin 29) := [4,8,9,12,17,22,26]
private noncomputable def box231 : List (Fin 29) := [4,10,12,13,16,20,24]
private noncomputable def box232 : List (Fin 29) := [1,9,12,14,18,20,28]
private noncomputable def box233 : List (Fin 29) := [3,9,11,14,17,22,24]
private noncomputable def box234 : List (Fin 29) := [3,9,10,14,18,23,24]
private noncomputable def box235 : List (Fin 29) := [5,6,9,14,19,20,26]
private noncomputable def box236 : List (Fin 29) := [5,7,12,14,16,20,24]
private noncomputable def box237 : List (Fin 29) := [4,7,11,14,16,19,26]
private noncomputable def box238 : List (Fin 29) := [3,7,11,14,16,22,26]
private noncomputable def box239 : List (Fin 29) := [4,9,11,14,16,18,26]
private noncomputable def box240 : List (Fin 29) := [3,6,12,15,16,20,27]
private noncomputable def box241 : List (Fin 29) := [3,8,12,15,18,20,24]
private noncomputable def box242 : List (Fin 29) := [3,6,9,14,18,24,26]
private noncomputable def box243 : List (Fin 29) := [2,6,9,16,20,24,26]
private noncomputable def box244 : List (Fin 29) := [3,9,11,15,18,20,24]
private noncomputable def box245 : List (Fin 29) := [2,7,10,14,18,22,27]
private noncomputable def box246 : List (Fin 29) := [4,7,9,14,17,22,25]
private noncomputable def box247 : List (Fin 29) := [4,9,11,14,18,20,23]
private noncomputable def box248 : List (Fin 29) := [3,6,10,14,17,23,26]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(9338,box229),(1102,box230),(1624,box231),(29,box232),(2581,box56),(1595,box11),(16646,box10),(15689,box228),(4321,box233),(232,box234),(203,box235),(1421,box236),(2378,box237),(1073,box238),(319,box239),(58,box240),(522,box241),(290,box242),(58,box243),(9802,box244),(2523,box245),(1537,box246),(377,box247),(1972,box248)] [] 18270
private theorem checked44 : leaf44.checkCount tally 6 376740 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box249 : List (Fin 29) := [1,7,9,12,19,23,26]
private noncomputable def pos45 := box249 :: pos43
private noncomputable def neg45 := box249 :: neg10
private noncomputable def mask45 := fullMask 1 box249 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box249 ||| a) eq43
private noncomputable def box250 : List (Fin 29) := [2,4,13,18,20,22,27]
private noncomputable def box251 : List (Fin 29) := [3,7,13,16,17,19,25]
private noncomputable def box252 : List (Fin 29) := [3,6,9,14,18,22,26]
private noncomputable def box253 : List (Fin 29) := [3,6,10,14,18,23,25]
private noncomputable def box254 : List (Fin 29) := [2,10,11,14,17,22,25]
private noncomputable def box255 : List (Fin 29) := [4,6,10,14,16,22,25]
private noncomputable def box256 : List (Fin 29) := [2,4,10,16,21,25,27]
private noncomputable def box257 : List (Fin 29) := [3,6,11,16,18,22,24]
private noncomputable def box258 : List (Fin 29) := [2,4,11,16,20,24,27]
private noncomputable def box259 : List (Fin 29) := [3,6,9,16,17,20,27]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(29,box250),(203,box10),(29,box251),(29,box252),(58,box253),(174,box249),(29,box254),(29,box255),(29,box256),(58,box257),(116,box258),(29,box56),(29,box259)] [] 203
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box260 : List (Fin 29) := [2,3,10,16,22,23,27]
private noncomputable def pos47 := box260 :: pos45
private noncomputable def neg47 := box260 :: neg10
private noncomputable def mask47 : Nat := unionDigits% 29 1 1 mask31 [3,4,6,10,17,23,27] [2,4,7,11,22,24,26] [1,3,6,8,13,25,28] [3,4,10,12,14,22,25] [1,2,6,11,17,24,28] [1,2,6,19,23,25,27] [1,7,9,12,19,23,26] [2,3,10,16,22,23,27]
private theorem cached47 : fullMask 1 box260 ||| mask45 = mask47 := by decide +kernel
private theorem eq47 : fullUnion 1 pos47 = mask47 := (congrArg (fun a => fullMask 1 box260 ||| a) eq45).trans cached47
private noncomputable def box261 : List (Fin 29) := [1,6,9,16,20,24,27]
private noncomputable def box262 : List (Fin 29) := [4,6,9,12,18,22,25]
private noncomputable def box263 : List (Fin 29) := [2,6,11,14,19,23,25]
private noncomputable def box264 : List (Fin 29) := [1,7,11,16,20,23,26]
private noncomputable def box265 : List (Fin 29) := [1,6,12,16,20,23,26]
private noncomputable def box266 : List (Fin 29) := [1,4,11,18,19,26,27]
private noncomputable def box267 : List (Fin 29) := [1,7,12,15,18,24,26]
private noncomputable def box268 : List (Fin 29) := [1,9,12,14,19,24,25]
private noncomputable def box269 : List (Fin 29) := [2,5,9,18,19,24,26]
private noncomputable def box270 : List (Fin 29) := [4,7,10,11,17,20,26]
private noncomputable def box271 : List (Fin 29) := [2,7,11,14,17,21,26]
private noncomputable def box272 : List (Fin 29) := [3,7,11,14,17,19,25]
private noncomputable def box273 : List (Fin 29) := [4,7,10,13,17,19,24]
private noncomputable def box274 : List (Fin 29) := [3,8,10,14,17,20,24]
private noncomputable def leaf48 : SignCertificate.Tree 29 := .leaf [(58,box261),(174,box10),(29,box11),(87,box262),(116,box260),(29,box263),(29,box264),(29,box265),(29,box266),(29,box267),(29,box268),(29,box269),(29,box270),(29,box271),(58,box272),(29,box273),(29,box274)] [] 203
private theorem checked48 : leaf48.checkCount tally 6 376740 mask45 pos45 neg47 := by decide +kernel
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf48 thresholdOK eq45 checked48
private noncomputable def box275 : List (Fin 29) := [1,6,10,17,20,22,26]
private noncomputable def box276 : List (Fin 29) := [1,6,10,16,19,23,26]
private noncomputable def box277 : List (Fin 29) := [1,6,10,15,18,21,27]
private noncomputable def box278 : List (Fin 29) := [2,6,7,14,18,22,27]
private noncomputable def box279 : List (Fin 29) := [0,3,5,20,24,27,28]
private noncomputable def box280 : List (Fin 29) := [3,8,11,14,15,16,25]
private noncomputable def box281 : List (Fin 29) := [6,8,9,11,14,16,25]
private noncomputable def box282 : List (Fin 29) := [0,2,12,13,23,26,28]
private noncomputable def box283 : List (Fin 29) := [0,4,11,12,21,24,28]
private noncomputable def box284 : List (Fin 29) := [0,2,11,18,22,24,28]
private noncomputable def box285 : List (Fin 29) := [3,5,9,12,18,23,25]
private noncomputable def box286 : List (Fin 29) := [3,5,9,13,19,20,25]
private noncomputable def box287 : List (Fin 29) := [4,5,9,13,17,20,23]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(319,box275),(116,box276),(174,box277),(406,box278),(29,box279),(290,box280),(58,box281),(145,box282),(174,box11),(203,box283),(58,box284),(232,box285),(58,box286),(261,box287)] [] 609
private theorem checked49 : leaf49.checkCount tally 6 376740 mask47 pos47 neg10 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos47 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq47 checked49
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg10 := SignCertificate.splitExcludes box260 (by decide) ok49 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg10 := SignCertificate.splitExcludes box249 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos41 neg10 := SignCertificate.splitExcludes box228 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 28 6 pos39 neg10 := SignCertificate.splitExcludes box208 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg10 := SignCertificate.splitExcludes box194 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg10 := SignCertificate.splitExcludes box183 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg10 := SignCertificate.splitExcludes box177 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg10 := SignCertificate.splitExcludes box169 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg10 := SignCertificate.splitExcludes box160 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg10 := SignCertificate.splitExcludes box148 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg10 := SignCertificate.splitExcludes box133 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg10 := SignCertificate.splitExcludes box122 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg10 := SignCertificate.splitExcludes box115 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg10 := SignCertificate.splitExcludes box102 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg10 := SignCertificate.splitExcludes box93 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg10 := SignCertificate.splitExcludes box87 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg10 := SignCertificate.splitExcludes box73 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg10 := SignCertificate.splitExcludes box63 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.splitExcludes box57 (by decide) ok13 ok12
private noncomputable def box288 : List (Fin 29) := [0,7,12,16,20,23,25]
private noncomputable def pos50 := box288 :: pos10
private noncomputable def neg50 := box288 :: seedNeg
private noncomputable def mask50 := fullMask 1 box288 ||| mask10
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box288 ||| a) eq10
private noncomputable def box289 : List (Fin 29) := [1,3,5,11,14,18,28]
private noncomputable def pos51 := box289 :: pos10
private noncomputable def neg51 := box289 :: neg50
private noncomputable def mask51 := fullMask 1 box289 ||| mask10
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box289 ||| a) eq10
private noncomputable def box290 : List (Fin 29) := [2,6,10,15,21,23,27]
private noncomputable def box291 : List (Fin 29) := [4,9,12,14,17,20,26]
private noncomputable def box292 : List (Fin 29) := [4,8,9,13,17,22,27]
private noncomputable def box293 : List (Fin 29) := [2,8,13,14,19,24,26]
private noncomputable def box294 : List (Fin 29) := [4,8,9,13,21,22,26]
private noncomputable def box295 : List (Fin 29) := [4,7,9,15,19,22,26]
private noncomputable def box296 : List (Fin 29) := [6,9,10,17,19,21,24]
private noncomputable def box297 : List (Fin 29) := [2,6,10,19,21,24,26]
private noncomputable def box298 : List (Fin 29) := [2,8,10,17,19,24,26]
private noncomputable def box299 : List (Fin 29) := [4,8,10,15,19,22,25]
private noncomputable def box300 : List (Fin 29) := [2,6,13,16,19,22,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(203,box289),(174,box288),(29,box12),(87,box290),(29,box291),(87,box292),(29,box293),(29,box294),(29,box295),(29,box296),(29,box297),(29,box298),(29,box299),(29,box300)] [] 203
private theorem checked52 : leaf52.checkCount tally 6 376740 mask10 pos10 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos10 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq10 checked52
private noncomputable def box301 : List (Fin 29) := [3,6,8,10,11,18,26]
private noncomputable def pos53 := box301 :: pos51
private noncomputable def neg53 := box301 :: neg50
private noncomputable def mask53 : Nat := unionDigits% 29 1 1 seedMask [2,5,7,11,16,21,24] [1,4,9,14,17,22,25] [1,4,11,14,18,20,23] [1,5,7,10,16,23,26] [2,4,10,12,16,18,25] [0,10,12,16,18,20,25] [1,3,5,11,14,18,28] [3,6,8,10,11,18,26]
private theorem cached53 : fullMask 1 box301 ||| mask51 = mask53 := by decide +kernel
private theorem eq53 : fullUnion 1 pos53 = mask53 := (congrArg (fun a => fullMask 1 box301 ||| a) eq51).trans cached53
private noncomputable def box302 : List (Fin 29) := [2,5,16,17,20,22,27]
private noncomputable def box303 : List (Fin 29) := [2,4,13,18,21,24,27]
private noncomputable def box304 : List (Fin 29) := [2,5,12,16,19,24,27]
private noncomputable def box305 : List (Fin 29) := [2,9,12,14,17,23,27]
private noncomputable def box306 : List (Fin 29) := [4,9,13,16,17,22,24]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(58,box11),(145,box10),(203,box301),(203,box288),(29,box302),(116,box303),(29,box304),(29,box305),(29,box306)] [] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box307 : List (Fin 29) := [3,6,10,11,16,18,22]
private noncomputable def pos55 := box307 :: pos53
private noncomputable def neg55 := box307 :: neg50
private noncomputable def mask55 := fullMask 1 box307 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box307 ||| a) eq53
private noncomputable def box308 : List (Fin 29) := [2,4,9,18,24,26,27]
private noncomputable def box309 : List (Fin 29) := [2,4,13,15,22,25,27]
private noncomputable def box310 : List (Fin 29) := [2,8,9,14,19,24,27]
private noncomputable def box311 : List (Fin 29) := [1,9,13,14,19,26,27]
private noncomputable def box312 : List (Fin 29) := [2,8,13,14,18,25,26]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(232,box307),(29,box12),(174,box10),(29,box11),(116,box308),(29,box309),(174,box288),(29,box310),(29,box311),(29,box312)] [(29,box56)] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box313 : List (Fin 29) := [1,3,7,12,18,22,27]
private noncomputable def pos57 := box313 :: pos55
private noncomputable def neg57 := box313 :: neg50
private noncomputable def mask57 := fullMask 1 box313 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box313 ||| a) eq55
private noncomputable def box314 : List (Fin 29) := [6,10,11,16,18,20,24]
private noncomputable def box315 : List (Fin 29) := [4,9,11,15,17,20,26]
private noncomputable def box316 : List (Fin 29) := [4,9,11,13,17,24,25]
private noncomputable def box317 : List (Fin 29) := [4,6,10,14,20,22,26]
private noncomputable def box318 : List (Fin 29) := [4,6,10,16,20,23,25]
private noncomputable def box319 : List (Fin 29) := [3,6,10,13,20,25,26]
private noncomputable def box320 : List (Fin 29) := [3,6,11,17,20,23,25]
private noncomputable def box321 : List (Fin 29) := [2,6,11,16,21,23,26]
private noncomputable def box322 : List (Fin 29) := [2,6,10,17,21,24,26]
private noncomputable def box323 : List (Fin 29) := [2,9,10,16,19,23,26]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(58,box11),(1102,box313),(754,box10),(174,box314),(58,box315),(348,box316),(58,box317),(87,box318),(116,box12),(58,box319),(145,box320),(174,box288),(87,box321),(145,box322),(290,box323)] [(290,box4)] 812
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box324 : List (Fin 29) := [3,4,10,11,18,19,24]
private noncomputable def pos59 := box324 :: pos57
private noncomputable def neg59 := box324 :: neg50
private noncomputable def mask59 := fullMask 1 box324 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box324 ||| a) eq57
private noncomputable def box325 : List (Fin 29) := [2,7,12,14,19,24,26]
private noncomputable def box326 : List (Fin 29) := [1,6,12,15,21,25,27]
private noncomputable def box327 : List (Fin 29) := [2,7,9,14,18,26,27]
private noncomputable def box328 : List (Fin 29) := [2,8,9,16,17,25,27]
private noncomputable def box329 : List (Fin 29) := [5,7,9,14,17,23,26]
private noncomputable def box330 : List (Fin 29) := [2,5,12,17,21,22,27]
private noncomputable def box331 : List (Fin 29) := [2,6,11,16,19,22,27]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(29,box325),(29,box326),(203,box324),(203,box10),(58,box327),(58,box328),(87,box12),(29,box329),(87,box288),(29,box330),(29,box331)] [] 203
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box332 : List (Fin 29) := [0,4,7,13,17,24,28]
private noncomputable def pos61 := box332 :: pos59
private noncomputable def neg61 := box332 :: neg50
private noncomputable def mask61 := fullMask 1 box332 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box332 ||| a) eq59
private noncomputable def box333 : List (Fin 29) := [2,4,9,14,17,20,25]
private noncomputable def pos62 := box333 :: pos59
private noncomputable def neg62 := box333 :: neg61
private noncomputable def mask62 := fullMask 1 box333 ||| mask59
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box333 ||| a) eq59
private noncomputable def box334 : List (Fin 29) := [3,10,11,16,19,23,24]
private noncomputable def box335 : List (Fin 29) := [3,7,10,12,19,23,27]
private noncomputable def box336 : List (Fin 29) := [1,8,11,17,19,24,27]
private noncomputable def box337 : List (Fin 29) := [5,6,10,11,19,24,27]
private noncomputable def box338 : List (Fin 29) := [3,6,10,12,19,24,27]
private noncomputable def box339 : List (Fin 29) := [1,7,11,18,21,23,27]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(290,box333),(29,box332),(116,box288),(29,box334),(29,box335),(174,box10),(58,box336),(29,box337),(58,box338),(29,box339)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask59 pos59 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos59 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq59 checked63
private noncomputable def box340 : List (Fin 29) := [1,6,9,12,16,19,26]
private noncomputable def pos64 := box340 :: pos62
private noncomputable def neg64 := box340 :: neg61
private noncomputable def mask64 := fullMask 1 box340 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box340 ||| a) eq62
private noncomputable def box341 : List (Fin 29) := [3,8,13,15,20,22,24]
private noncomputable def box342 : List (Fin 29) := [2,7,11,16,22,24,25]
private noncomputable def box343 : List (Fin 29) := [2,8,10,18,21,24,25]
private noncomputable def box344 : List (Fin 29) := [2,4,11,17,20,25,27]
private noncomputable def box345 : List (Fin 29) := [3,4,13,15,22,23,27]
private noncomputable def box346 : List (Fin 29) := [3,7,11,17,18,23,25]
private noncomputable def box347 : List (Fin 29) := [2,5,10,18,20,23,27]
private noncomputable def box348 : List (Fin 29) := [3,5,10,14,20,23,27]
private noncomputable def box349 : List (Fin 29) := [2,10,11,18,21,22,25]
private noncomputable def box350 : List (Fin 29) := [4,8,11,14,20,22,24]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(87,box332),(232,box340),(29,box341),(29,box342),(29,box343),(116,box10),(29,box344),(58,box345),(58,box346),(29,box347),(58,box348),(58,box349),(29,box350)] [] 203
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box351 : List (Fin 29) := [3,4,6,10,17,21,27]
private noncomputable def pos66 := box351 :: pos64
private noncomputable def neg66 := box351 :: neg61
private noncomputable def mask66 := fullMask 1 box351 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box351 ||| a) eq64
private noncomputable def box352 : List (Fin 29) := [6,9,11,15,18,20,24]
private noncomputable def box353 : List (Fin 29) := [2,9,12,18,19,22,25]
private noncomputable def box354 : List (Fin 29) := [3,10,11,17,18,20,26]
private noncomputable def box355 : List (Fin 29) := [2,8,11,14,19,24,26]
private noncomputable def box356 : List (Fin 29) := [8,11,13,14,18,19,24]
private noncomputable def box357 : List (Fin 29) := [2,11,15,18,19,22,24]
private noncomputable def box358 : List (Fin 29) := [2,7,14,17,18,22,26]
private noncomputable def box359 : List (Fin 29) := [5,10,13,17,18,19,24]
private noncomputable def box360 : List (Fin 29) := [7,9,11,16,17,19,25]
private noncomputable def box361 : List (Fin 29) := [2,8,14,16,18,24,25]
private noncomputable def box362 : List (Fin 29) := [2,9,14,16,18,20,27]
private noncomputable def box363 : List (Fin 29) := [1,9,14,18,19,23,26]
private noncomputable def box364 : List (Fin 29) := [2,8,11,15,18,24,26]
private noncomputable def box365 : List (Fin 29) := [2,10,11,17,18,22,26]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(7540,box351),(551,box332),(145,box352),(6409,box10),(638,box353),(6467,box288),(174,box354),(4524,box355),(406,box356),(348,box357),(348,box358),(203,box359),(348,box360),(261,box361),(174,box362),(1247,box363),(1276,box364),(145,box365),(754,box11)] [] 7714
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box366 : List (Fin 29) := [1,3,9,10,17,25,27]
private noncomputable def pos68 := box366 :: pos66
private noncomputable def neg68 := box366 :: neg61
private noncomputable def mask68 := fullMask 1 box366 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box366 ||| a) eq66
private noncomputable def box367 : List (Fin 29) := [2,6,14,17,18,23,26]
private noncomputable def box368 : List (Fin 29) := [2,6,14,15,18,22,27]
private noncomputable def box369 : List (Fin 29) := [4,6,11,18,20,22,24]
private noncomputable def box370 : List (Fin 29) := [4,6,12,18,19,22,24]
private noncomputable def box371 : List (Fin 29) := [4,7,11,14,19,23,24]
private noncomputable def box372 : List (Fin 29) := [2,7,12,16,19,22,26]
private noncomputable def box373 : List (Fin 29) := [2,6,11,16,20,23,26]
private noncomputable def box374 : List (Fin 29) := [4,11,14,17,18,20,23]
private noncomputable def box375 : List (Fin 29) := [3,6,13,14,19,22,26]
private noncomputable def box376 : List (Fin 29) := [3,6,12,15,18,22,26]
private noncomputable def box377 : List (Fin 29) := [4,8,12,16,19,20,24]
private noncomputable def box378 : List (Fin 29) := [5,9,12,14,18,20,24]
private noncomputable def box379 : List (Fin 29) := [6,8,12,13,18,21,24]
private noncomputable def box380 : List (Fin 29) := [4,10,14,15,18,21,23]
private noncomputable def box381 : List (Fin 29) := [4,6,14,15,20,22,24]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(174,box367),(87,box368),(1276,box10),(1334,box366),(377,box369),(29,box370),(609,box371),(725,box372),(435,box373),(87,box374),(145,box11),(29,box375),(58,box376),(29,box377),(145,box378),(116,box379),(29,box380),(116,box381),(87,box288)] [] 1421
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box382 : List (Fin 29) := [1,4,6,8,14,20,28]
private noncomputable def pos70 := box382 :: pos68
private noncomputable def neg70 := box382 :: neg61
private noncomputable def mask70 : Nat := unionDigits% 29 1 1 mask53 [3,6,10,11,16,18,22] [1,3,7,12,18,22,27] [3,4,10,11,18,19,24] [2,4,9,14,17,20,25] [1,6,9,12,16,19,26] [3,4,6,10,17,21,27] [1,3,9,10,17,25,27] [1,4,6,8,14,20,28]
private theorem cached70 : fullMask 1 box382 ||| mask68 = mask70 := by decide +kernel
private theorem eq70 : fullUnion 1 pos70 = mask70 := (congrArg (fun a => fullMask 1 box382 ||| a) eq68).trans cached70
private noncomputable def box383 : List (Fin 29) := [3,9,10,12,18,22,27]
private noncomputable def box384 : List (Fin 29) := [3,8,10,15,17,22,26]
private noncomputable def box385 : List (Fin 29) := [2,7,11,16,19,22,26]
private noncomputable def box386 : List (Fin 29) := [2,9,11,13,18,22,27]
private noncomputable def box387 : List (Fin 29) := [2,5,13,16,19,22,27]
private noncomputable def box388 : List (Fin 29) := [5,9,11,15,17,19,25]
private noncomputable def box389 : List (Fin 29) := [3,9,11,16,18,19,27]
private noncomputable def box390 : List (Fin 29) := [3,10,12,16,17,23,24]
private noncomputable def box391 : List (Fin 29) := [2,5,12,15,18,24,27]
private noncomputable def box392 : List (Fin 29) := [3,5,9,15,19,24,27]
private noncomputable def box393 : List (Fin 29) := [2,8,11,15,19,24,25]
private noncomputable def box394 : List (Fin 29) := [3,7,10,15,18,22,26]
private noncomputable def box395 : List (Fin 29) := [3,7,10,13,18,24,26]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(203,box382),(116,box288),(87,box12),(29,box383),(29,box384),(29,box385),(58,box386),(29,box387),(29,box388),(29,box389),(29,box390),(29,box391),(29,box392),(58,box393),(29,box394),(29,box395)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box396 : List (Fin 29) := [1,2,4,11,15,24,28]
private noncomputable def pos72 := box396 :: pos70
private noncomputable def neg72 := box396 :: neg61
private noncomputable def mask72 := fullMask 1 box396 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box396 ||| a) eq70
private noncomputable def box397 : List (Fin 29) := [3,6,12,15,19,21,26]
private noncomputable def box398 : List (Fin 29) := [5,8,13,16,18,20,23]
private noncomputable def box399 : List (Fin 29) := [3,9,10,14,19,22,25]
private noncomputable def box400 : List (Fin 29) := [3,7,10,15,19,20,27]
private noncomputable def box401 : List (Fin 29) := [4,7,12,14,17,19,27]
private noncomputable def box402 : List (Fin 29) := [6,8,11,14,16,18,27]
private noncomputable def box403 : List (Fin 29) := [6,8,10,15,17,18,27]
private noncomputable def box404 : List (Fin 29) := [4,8,10,13,19,20,26]
private noncomputable def box405 : List (Fin 29) := [5,6,9,13,19,21,27]
private noncomputable def box406 : List (Fin 29) := [5,7,9,13,17,22,26]
private noncomputable def box407 : List (Fin 29) := [3,8,10,16,18,22,25]
private noncomputable def box408 : List (Fin 29) := [3,8,9,13,18,22,27]
private noncomputable def box409 : List (Fin 29) := [1,9,14,17,19,21,27]
private noncomputable def box410 : List (Fin 29) := [6,9,12,17,18,21,22]
private noncomputable def box411 : List (Fin 29) := [2,8,13,16,18,21,26]
private noncomputable def box412 : List (Fin 29) := [5,8,9,14,17,21,26]
private noncomputable def box413 : List (Fin 29) := [6,7,10,13,18,20,26]
private noncomputable def box414 : List (Fin 29) := [3,6,10,14,18,22,27]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(290,box397),(116,box398),(58,box10),(1972,box396),(348,box399),(29,box400),(1479,box288),(174,box401),(58,box402),(290,box403),(203,box404),(261,box405),(145,box406),(203,box407),(406,box408),(58,box409),(174,box410),(58,box411),(638,box412),(203,box413),(493,box12),(754,box414)] [] 2030
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box415 : List (Fin 29) := [2,6,9,11,14,19,27]
private noncomputable def pos74 := box415 :: pos72
private noncomputable def neg74 := box415 :: neg61
private noncomputable def mask74 := fullMask 1 box415 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box415 ||| a) eq72
private noncomputable def box416 : List (Fin 29) := [3,4,10,17,22,25,26]
private noncomputable def box417 : List (Fin 29) := [3,9,12,15,18,22,24]
private noncomputable def box418 : List (Fin 29) := [4,7,10,12,18,22,26]
private noncomputable def box419 : List (Fin 29) := [3,5,8,17,22,24,26]
private noncomputable def box420 : List (Fin 29) := [3,8,10,16,20,21,25]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(58,box10),(29,box11),(203,box415),(116,box12),(29,box416),(116,box332),(87,box288),(58,box417),(29,box418),(29,box419),(87,box420)] [] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box421 : List (Fin 29) := [1,8,11,12,15,21,25]
private noncomputable def pos76 := box421 :: pos74
private noncomputable def neg76 := box421 :: neg61
private noncomputable def mask76 := fullMask 1 box421 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box421 ||| a) eq74
private noncomputable def box422 : List (Fin 29) := [3,9,12,14,18,22,24]
private noncomputable def box423 : List (Fin 29) := [3,6,9,17,19,22,26]
private noncomputable def box424 : List (Fin 29) := [2,5,10,16,19,23,27]
private noncomputable def box425 : List (Fin 29) := [4,5,9,14,18,23,27]
private noncomputable def box426 : List (Fin 29) := [2,5,14,17,18,22,27]
private noncomputable def box427 : List (Fin 29) := [4,7,10,14,18,20,26]
private noncomputable def box428 : List (Fin 29) := [3,6,9,14,19,22,27]
private noncomputable def box429 : List (Fin 29) := [2,5,10,14,20,24,27]
private noncomputable def box430 : List (Fin 29) := [3,7,9,14,18,23,26]
private noncomputable def box431 : List (Fin 29) := [3,6,9,16,20,22,26]
private noncomputable def box432 : List (Fin 29) := [3,6,13,16,20,22,24]
private noncomputable def box433 : List (Fin 29) := [2,6,10,16,20,23,26]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(116,box11),(464,box332),(29,box10),(29,box422),(609,box421),(319,box423),(377,box424),(29,box425),(58,box426),(58,box427),(87,box428),(58,box429),(87,box430),(29,box431),(58,box432),(116,box433)] [] 609
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box434 : List (Fin 29) := [2,4,6,12,18,24,26]
private noncomputable def pos78 := box434 :: pos76
private noncomputable def neg78 := box434 :: neg61
private noncomputable def mask78 := fullMask 1 box434 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box434 ||| a) eq76
private noncomputable def box435 : List (Fin 29) := [3,4,9,16,22,23,27]
private noncomputable def box436 : List (Fin 29) := [6,8,9,11,20,23,25]
private noncomputable def box437 : List (Fin 29) := [3,9,10,15,19,22,24]
private noncomputable def box438 : List (Fin 29) := [2,7,11,13,19,22,27]
private noncomputable def box439 : List (Fin 29) := [1,7,11,17,20,22,27]
private noncomputable def box440 : List (Fin 29) := [3,7,10,14,16,22,27]
private noncomputable def box441 : List (Fin 29) := [3,8,11,14,17,20,27]
private noncomputable def box442 : List (Fin 29) := [3,7,12,14,17,23,25]
private noncomputable def box443 : List (Fin 29) := [3,7,11,14,17,22,26]
private noncomputable def box444 : List (Fin 29) := [1,9,11,16,19,22,27]
private noncomputable def box445 : List (Fin 29) := [8,10,11,14,18,19,23]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(29,box435),(812,box10),(29,box436),(435,box437),(29,box438),(261,box439),(783,box434),(116,box440),(174,box441),(29,box442),(29,box443),(203,box444),(87,box445),(348,box288)] [] 812
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box446 : List (Fin 29) := [4,7,9,12,14,18,22]
private noncomputable def pos80 := box446 :: pos78
private noncomputable def neg80 := box446 :: neg61
private noncomputable def mask80 := fullMask 1 box446 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box446 ||| a) eq78
private noncomputable def box447 : List (Fin 29) := [2,3,11,16,22,26,27]
private noncomputable def box448 : List (Fin 29) := [2,3,11,18,21,25,27]
private noncomputable def box449 : List (Fin 29) := [1,9,10,16,20,24,26]
private noncomputable def box450 : List (Fin 29) := [1,8,10,17,19,25,26]
private noncomputable def box451 : List (Fin 29) := [2,5,12,17,20,24,25]
private noncomputable def box452 : List (Fin 29) := [2,6,11,16,20,23,25]
private noncomputable def box453 : List (Fin 29) := [2,6,10,17,20,24,25]
private noncomputable def box454 : List (Fin 29) := [1,3,18,19,20,26,27]
private noncomputable def box455 : List (Fin 29) := [1,6,11,17,19,23,27]
private noncomputable def box456 : List (Fin 29) := [3,6,11,16,19,23,24]
private noncomputable def box457 : List (Fin 29) := [1,3,14,16,23,26,27]
private noncomputable def box458 : List (Fin 29) := [3,6,10,15,19,23,25]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(29,box332),(174,box10),(174,box446),(58,box447),(29,box448),(58,box449),(29,box450),(29,box451),(29,box452),(58,box453),(29,box454),(58,box455),(29,box456),(29,box457),(29,box458)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box459 : List (Fin 29) := [1,6,9,12,19,22,27]
private noncomputable def pos82 := box459 :: pos80
private noncomputable def neg82 := box459 :: neg61
private noncomputable def mask82 := fullMask 1 box459 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box459 ||| a) eq80
private noncomputable def box460 : List (Fin 29) := [3,9,11,15,17,20,25]
private noncomputable def box461 : List (Fin 29) := [3,7,11,17,18,20,25]
private noncomputable def box462 : List (Fin 29) := [2,7,11,15,18,24,25]
private noncomputable def box463 : List (Fin 29) := [2,7,10,15,18,23,26]
private noncomputable def box464 : List (Fin 29) := [4,8,10,16,18,20,24]
private noncomputable def box465 : List (Fin 29) := [3,4,11,16,20,23,26]
private noncomputable def box466 : List (Fin 29) := [3,8,11,14,18,21,25]
private noncomputable def box467 : List (Fin 29) := [3,5,10,14,18,24,26]
private noncomputable def box468 : List (Fin 29) := [2,8,10,14,18,23,26]
private noncomputable def box469 : List (Fin 29) := [2,9,11,16,17,23,25]
private noncomputable def box470 : List (Fin 29) := [4,8,11,14,17,20,25]
private noncomputable def box471 : List (Fin 29) := [4,8,10,15,17,20,25]
private noncomputable def box472 : List (Fin 29) := [2,5,12,16,20,23,25]
private noncomputable def box473 : List (Fin 29) := [2,4,14,17,21,24,25]
private noncomputable def box474 : List (Fin 29) := [2,7,13,16,17,21,26]
private noncomputable def box475 : List (Fin 29) := [2,7,14,16,20,21,24]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(348,box10),(116,box460),(29,box461),(609,box459),(58,box462),(174,box463),(261,box332),(29,box464),(203,box465),(116,box466),(145,box467),(58,box468),(58,box469),(29,box470),(29,box471),(116,box472),(58,box473),(29,box474),(58,box475)] [] 609
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box476 : List (Fin 29) := [2,4,10,18,19,23,25]
private noncomputable def pos84 := box476 :: pos82
private noncomputable def neg84 := box476 :: neg61
private noncomputable def mask84 := fullMask 1 box476 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box476 ||| a) eq82
private noncomputable def box477 : List (Fin 29) := [3,7,9,14,17,20,27]
private noncomputable def box478 : List (Fin 29) := [3,6,9,12,20,22,27]
private noncomputable def box479 : List (Fin 29) := [2,7,11,14,16,22,27]
private noncomputable def box480 : List (Fin 29) := [1,7,10,16,19,24,26]
private noncomputable def box481 : List (Fin 29) := [1,5,10,17,19,24,27]
private noncomputable def box482 : List (Fin 29) := [1,7,10,17,19,22,27]
private noncomputable def box483 : List (Fin 29) := [2,6,12,17,19,22,24]
private noncomputable def box484 : List (Fin 29) := [3,7,10,16,17,22,24]
private noncomputable def box485 : List (Fin 29) := [1,6,11,14,18,25,27]
private noncomputable def box486 : List (Fin 29) := [1,6,11,16,20,23,26]
private noncomputable def box487 : List (Fin 29) := [3,6,9,15,19,22,25]
private noncomputable def box488 : List (Fin 29) := [1,4,12,16,22,24,26]
private noncomputable def box489 : List (Fin 29) := [4,6,9,12,17,22,27]
private noncomputable def box490 : List (Fin 29) := [3,7,9,12,17,24,26]
private noncomputable def box491 : List (Fin 29) := [3,10,11,14,16,21,24]
private noncomputable def box492 : List (Fin 29) := [3,8,10,12,19,22,25]
private noncomputable def box493 : List (Fin 29) := [1,8,11,14,17,24,27]
private noncomputable def box494 : List (Fin 29) := [2,9,12,14,18,22,24]
private noncomputable def box495 : List (Fin 29) := [3,7,12,14,17,20,25]
private noncomputable def box496 : List (Fin 29) := [3,7,11,14,16,20,26]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(29,box332),(783,box10),(145,box477),(145,box478),(87,box479),(551,box476),(58,box480),(29,box481),(58,box482),(58,box483),(58,box484),(145,box485),(319,box486),(29,box487),(116,box488),(116,box489),(174,box490),(29,box491),(29,box492),(87,box493),(116,box494),(58,box495),(145,box496)] [] 812
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box497 : List (Fin 29) := [1,6,12,16,19,22,25]
private noncomputable def box498 : List (Fin 29) := [1,6,12,15,19,23,25]
private noncomputable def box499 : List (Fin 29) := [1,3,12,17,20,22,27]
private noncomputable def box500 : List (Fin 29) := [2,6,10,13,16,24,26]
private noncomputable def box501 : List (Fin 29) := [2,4,6,8,20,26,28]
private noncomputable def box502 : List (Fin 29) := [4,5,8,9,18,24,27]
private noncomputable def box503 : List (Fin 29) := [0,5,14,17,22,24,25]
private noncomputable def box504 : List (Fin 29) := [7,9,10,11,17,18,23]
private noncomputable def box505 : List (Fin 29) := [4,7,11,15,18,19,21]
private noncomputable def box506 : List (Fin 29) := [4,8,9,14,16,19,23]
private noncomputable def box507 : List (Fin 29) := [4,9,11,14,17,18,21]
private noncomputable def box508 : List (Fin 29) := [3,5,8,11,18,25,26]
private noncomputable def box509 : List (Fin 29) := [3,5,9,11,21,22,26]
private noncomputable def box510 : List (Fin 29) := [1,5,10,14,20,24,26]
private noncomputable def box511 : List (Fin 29) := [1,3,11,14,19,21,28]
private noncomputable def box512 : List (Fin 29) := [0,3,10,11,21,26,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(116,box497),(58,box498),(232,box499),(203,box500),(87,box501),(58,box502),(116,box503),(58,box504),(116,box505),(87,box506),(58,box507),(58,box508),(29,box509),(87,box510),(29,box511),(232,box10),(58,box512)] [] 406
private theorem checked86 : leaf86.checkCount tally 6 376740 mask84 pos84 neg61 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq84 checked86
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg61 := SignCertificate.splitExcludes box476 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg61 := SignCertificate.splitExcludes box459 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg61 := SignCertificate.splitExcludes box446 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg61 := SignCertificate.splitExcludes box434 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg61 := SignCertificate.splitExcludes box421 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg61 := SignCertificate.splitExcludes box415 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg61 := SignCertificate.splitExcludes box396 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg61 := SignCertificate.splitExcludes box382 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg61 := SignCertificate.splitExcludes box366 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg61 := SignCertificate.splitExcludes box351 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg61 := SignCertificate.splitExcludes box340 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.splitExcludes box333 (by decide) ok64 ok63
private noncomputable def box513 : List (Fin 29) := [1,3,9,11,16,25,27]
private noncomputable def pos87 := box513 :: pos61
private noncomputable def neg87 := box513 :: neg50
private noncomputable def mask87 := fullMask 1 box513 ||| mask61
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box513 ||| a) eq61
private noncomputable def box514 : List (Fin 29) := [2,6,14,18,20,21,26]
private noncomputable def box515 : List (Fin 29) := [5,10,12,16,18,20,23]
private noncomputable def box516 : List (Fin 29) := [4,7,10,17,19,22,24]
private noncomputable def box517 : List (Fin 29) := [2,7,10,15,20,23,26]
private noncomputable def box518 : List (Fin 29) := [2,6,12,17,19,22,26]
private noncomputable def box519 : List (Fin 29) := [6,7,10,14,19,22,24]
private noncomputable def box520 : List (Fin 29) := [4,6,13,17,18,23,24]
private noncomputable def box521 : List (Fin 29) := [4,8,10,14,19,23,24]
private noncomputable def box522 : List (Fin 29) := [2,7,11,14,19,23,26]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(29,box514),(29,box11),(203,box513),(174,box10),(29,box515),(87,box516),(29,box517),(87,box518),(29,box519),(58,box520),(29,box521),(58,box522)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask61 pos61 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos61 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq61 checked88
private noncomputable def box523 : List (Fin 29) := [1,7,9,12,19,20,25]
private noncomputable def pos89 := box523 :: pos87
private noncomputable def neg89 := box523 :: neg50
private noncomputable def mask89 := fullMask 1 box523 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box523 ||| a) eq87
private noncomputable def box524 : List (Fin 29) := [2,6,13,14,17,23,27]
private noncomputable def box525 : List (Fin 29) := [4,10,11,15,16,23,24]
private noncomputable def box526 : List (Fin 29) := [2,4,11,17,22,23,27]
private noncomputable def box527 : List (Fin 29) := [2,4,13,17,22,24,26]
private noncomputable def box528 : List (Fin 29) := [3,4,10,18,23,24,26]
private noncomputable def box529 : List (Fin 29) := [3,6,10,15,18,23,26]
private noncomputable def box530 : List (Fin 29) := [2,6,10,16,17,24,27]
private noncomputable def box531 : List (Fin 29) := [3,6,12,14,16,22,27]
private noncomputable def box532 : List (Fin 29) := [3,4,13,16,18,24,27]
private noncomputable def box533 : List (Fin 29) := [4,9,11,14,18,21,24]
private noncomputable def box534 : List (Fin 29) := [3,6,11,14,17,24,26]
private noncomputable def box535 : List (Fin 29) := [2,10,11,14,18,22,26]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(58,box524),(609,box523),(609,box10),(29,box525),(348,box526),(58,box527),(29,box528),(348,box529),(58,box530),(58,box531),(87,box532),(58,box533),(87,box534),(87,box535)] [] 609
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box536 : List (Fin 29) := [3,4,9,10,17,22,27]
private noncomputable def pos91 := box536 :: pos89
private noncomputable def neg91 := box536 :: neg50
private noncomputable def mask91 := fullMask 1 box536 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box536 ||| a) eq89
private noncomputable def box537 : List (Fin 29) := [2,6,11,14,19,24,26]
private noncomputable def box538 : List (Fin 29) := [2,7,9,16,19,24,26]
private noncomputable def box539 : List (Fin 29) := [2,6,10,17,19,23,26]
private noncomputable def box540 : List (Fin 29) := [2,7,10,17,18,23,26]
private noncomputable def box541 : List (Fin 29) := [2,8,13,17,18,22,25]
private noncomputable def box542 : List (Fin 29) := [2,10,14,16,18,20,26]
private noncomputable def box543 : List (Fin 29) := [1,7,14,17,19,24,26]
private noncomputable def box544 : List (Fin 29) := [1,6,15,17,18,24,27]
private noncomputable def box545 : List (Fin 29) := [5,10,11,16,18,19,24]
private noncomputable def box546 : List (Fin 29) := [3,6,11,16,18,21,26]
private noncomputable def box547 : List (Fin 29) := [2,6,14,16,19,23,25]
private noncomputable def box548 : List (Fin 29) := [6,9,12,14,18,19,24]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(928,box10),(928,box536),(870,box288),(696,box537),(29,box538),(29,box539),(58,box540),(87,box541),(58,box542),(87,box11),(58,box543),(87,box544),(87,box545),(87,box546),(58,box547),(58,box548)] [] 1015
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box549 : List (Fin 29) := [2,4,7,12,20,23,26]
private noncomputable def pos93 := box549 :: pos91
private noncomputable def neg93 := box549 :: neg50
private noncomputable def mask93 : Nat := unionDigits% 29 1 1 mask53 [3,6,10,11,16,18,22] [1,3,7,12,18,22,27] [3,4,10,11,18,19,24] [0,4,7,13,17,24,28] [1,3,9,11,16,25,27] [1,7,9,12,19,20,25] [3,4,9,10,17,22,27] [2,4,7,12,20,23,26]
private theorem cached93 : fullMask 1 box549 ||| mask91 = mask93 := by decide +kernel
private theorem eq93 : fullUnion 1 pos93 = mask93 := (congrArg (fun a => fullMask 1 box549 ||| a) eq91).trans cached93
private noncomputable def box550 : List (Fin 29) := [1,6,13,17,18,23,27]
private noncomputable def box551 : List (Fin 29) := [6,9,10,14,18,19,24]
private noncomputable def box552 : List (Fin 29) := [3,6,9,16,17,22,27]
private noncomputable def box553 : List (Fin 29) := [3,8,10,16,17,19,27]
private noncomputable def box554 : List (Fin 29) := [1,9,11,17,22,24,25]
private noncomputable def box555 : List (Fin 29) := [3,6,10,16,19,22,25]
private noncomputable def box556 : List (Fin 29) := [1,7,11,16,18,24,27]
private noncomputable def box557 : List (Fin 29) := [2,6,11,16,17,22,27]
private noncomputable def box558 : List (Fin 29) := [1,6,11,16,18,25,27]
private noncomputable def box559 : List (Fin 29) := [1,9,13,17,19,24,25]
private noncomputable def box560 : List (Fin 29) := [1,10,14,17,18,22,26]
private noncomputable def box561 : List (Fin 29) := [4,9,11,14,17,20,24]
private noncomputable def box562 : List (Fin 29) := [1,10,11,14,18,24,27]
private noncomputable def box563 : List (Fin 29) := [3,9,11,14,18,22,24]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(29,box550),(29,box551),(377,box549),(29,box552),(87,box553),(406,box10),(29,box554),(174,box555),(29,box556),(29,box557),(116,box558),(87,box559),(29,box560),(29,box561),(87,box562),(116,box563)] [] 406
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box564 : List (Fin 29) := [3,6,10,14,17,19,23]
private noncomputable def pos95 := box564 :: pos93
private noncomputable def neg95 := box564 :: neg50
private noncomputable def mask95 := fullMask 1 box564 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box564 ||| a) eq93
private noncomputable def box565 : List (Fin 29) := [2,7,11,12,21,24,26]
private noncomputable def box566 : List (Fin 29) := [2,8,11,12,20,24,26]
private noncomputable def box567 : List (Fin 29) := [4,7,9,12,18,22,26]
private noncomputable def box568 : List (Fin 29) := [2,4,9,16,20,26,27]
private noncomputable def box569 : List (Fin 29) := [1,4,11,18,22,24,27]
private noncomputable def box570 : List (Fin 29) := [2,7,11,12,17,25,27]
private noncomputable def box571 : List (Fin 29) := [2,8,9,15,20,22,26]
private noncomputable def box572 : List (Fin 29) := [2,6,9,16,18,25,26]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(203,box10),(203,box564),(29,box565),(29,box566),(29,box567),(58,box568),(87,box288),(116,box569),(29,box570),(29,box571),(29,box572)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box573 : List (Fin 29) := [2,3,11,16,19,22,27]
private noncomputable def pos97 := box573 :: pos95
private noncomputable def neg97 := box573 :: neg50
private noncomputable def mask97 := fullMask 1 box573 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box573 ||| a) eq95
private noncomputable def box574 : List (Fin 29) := [1,5,9,17,22,25,26]
private noncomputable def box575 : List (Fin 29) := [4,8,10,11,18,22,25]
private noncomputable def box576 : List (Fin 29) := [2,7,9,14,19,23,26]
private noncomputable def box577 : List (Fin 29) := [4,9,10,14,16,18,26]
private noncomputable def box578 : List (Fin 29) := [4,7,9,14,17,21,25]
private noncomputable def box579 : List (Fin 29) := [1,6,9,17,19,23,27]
private noncomputable def box580 : List (Fin 29) := [2,6,10,14,18,24,26]
private noncomputable def box581 : List (Fin 29) := [1,6,10,18,20,23,26]
private noncomputable def box582 : List (Fin 29) := [4,7,9,12,15,23,26]
private noncomputable def box583 : List (Fin 29) := [4,6,9,12,19,24,25]
private noncomputable def box584 : List (Fin 29) := [1,7,11,14,20,24,26]
private noncomputable def box585 : List (Fin 29) := [4,9,11,14,17,19,24]
private noncomputable def box586 : List (Fin 29) := [1,6,10,16,20,24,26]
private noncomputable def box587 : List (Fin 29) := [4,7,10,13,18,20,25]
private noncomputable def box588 : List (Fin 29) := [1,6,12,17,20,24,25]
private noncomputable def box589 : List (Fin 29) := [1,4,12,17,20,23,27]
private noncomputable def box590 : List (Fin 29) := [3,7,10,14,17,23,25]
private noncomputable def box591 : List (Fin 29) := [1,8,12,16,18,22,26]
private noncomputable def box592 : List (Fin 29) := [3,7,9,12,17,22,27]
private noncomputable def box593 : List (Fin 29) := [4,7,9,12,18,23,25]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(29,box574),(29,box11),(2610,box10),(87,box575),(1827,box573),(116,box576),(116,box577),(261,box578),(87,box579),(696,box580),(638,box581),(203,box582),(203,box583),(319,box584),(406,box585),(377,box586),(232,box587),(638,box588),(406,box589),(493,box590),(145,box591),(319,box592),(696,box593)] [] 2639
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box594 : List (Fin 29) := [1,7,9,15,19,23,26]
private noncomputable def box595 : List (Fin 29) := [1,7,9,14,15,21,28]
private noncomputable def box596 : List (Fin 29) := [1,7,10,15,17,21,27]
private noncomputable def box597 : List (Fin 29) := [2,6,12,14,18,20,26]
private noncomputable def box598 : List (Fin 29) := [1,3,5,18,19,27,28]
private noncomputable def box599 : List (Fin 29) := [1,3,4,17,22,27,28]
private noncomputable def box600 : List (Fin 29) := [4,6,11,12,17,19,25]
private noncomputable def box601 : List (Fin 29) := [0,2,11,16,23,25,28]
private noncomputable def box602 : List (Fin 29) := [3,8,12,13,16,21,23]
private noncomputable def box603 : List (Fin 29) := [1,4,14,20,22,23,24]
private noncomputable def box604 : List (Fin 29) := [2,4,11,18,20,23,25]
private noncomputable def box605 : List (Fin 29) := [2,5,10,17,21,23,24]
private noncomputable def box606 : List (Fin 29) := [2,9,11,17,18,19,24]
private noncomputable def box607 : List (Fin 29) := [2,4,14,17,20,23,24]
private noncomputable def box608 : List (Fin 29) := [2,5,11,18,20,22,24]
private noncomputable def box609 : List (Fin 29) := [3,8,10,11,14,22,26]
private noncomputable def box610 : List (Fin 29) := [3,8,10,13,14,18,27]
private noncomputable def box611 : List (Fin 29) := [4,8,9,10,14,19,27]
private noncomputable def box612 : List (Fin 29) := [3,6,9,10,14,26,27]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(1624,box594),(29,box595),(1450,box596),(464,box597),(348,box598),(580,box599),(1682,box600),(957,box288),(2900,box10),(203,box601),(957,box602),(406,box603),(406,box604),(406,box605),(377,box606),(957,box607),(870,box608),(522,box609),(203,box610),(29,box611),(1450,box612)] [] 4060
private theorem checked99 : leaf99.checkCount tally 6 376740 mask97 pos97 neg50 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq97 checked99
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg50 := SignCertificate.splitExcludes box573 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg50 := SignCertificate.splitExcludes box564 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg50 := SignCertificate.splitExcludes box549 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg50 := SignCertificate.splitExcludes box536 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg50 := SignCertificate.splitExcludes box523 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos61 neg50 := SignCertificate.splitExcludes box513 (by decide) ok89 ok88
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg50 := SignCertificate.splitExcludes box332 (by decide) ok87 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg50 := SignCertificate.splitExcludes box324 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg50 := SignCertificate.splitExcludes box313 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg50 := SignCertificate.splitExcludes box307 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg50 := SignCertificate.splitExcludes box301 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos10 neg50 := SignCertificate.splitExcludes box289 (by decide) ok53 ok52
private noncomputable def box613 : List (Fin 29) := [3,4,7,12,17,20,24]
private noncomputable def pos100 := box613 :: pos50
private noncomputable def neg100 := box613 :: seedNeg
private noncomputable def mask100 : Nat := unionDigits% 29 1 1 seedMask [2,5,7,11,16,21,24] [1,4,9,14,17,22,25] [1,4,11,14,18,20,23] [1,5,7,10,16,23,26] [2,4,10,12,16,18,25] [0,10,12,16,18,20,25] [0,7,12,16,20,23,25] [3,4,7,12,17,20,24]
private theorem cached100 : fullMask 1 box613 ||| mask50 = mask100 := by decide +kernel
private theorem eq100 : fullUnion 1 pos100 = mask100 := (congrArg (fun a => fullMask 1 box613 ||| a) eq50).trans cached100
private noncomputable def box614 : List (Fin 29) := [1,9,11,16,19,25,27]
private noncomputable def box615 : List (Fin 29) := [2,9,11,14,21,23,26]
private noncomputable def box616 : List (Fin 29) := [2,10,11,16,19,22,26]
private noncomputable def box617 : List (Fin 29) := [2,6,10,16,19,23,27]
private noncomputable def box618 : List (Fin 29) := [2,9,10,17,18,25,26]
private noncomputable def box619 : List (Fin 29) := [2,8,10,14,18,24,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(203,box10),(232,box613),(116,box614),(58,box615),(29,box616),(58,box617),(29,box618),(87,box12),(29,box619)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask50 pos50 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos50 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq50 checked101
private noncomputable def box620 : List (Fin 29) := [1,3,6,11,19,24,27]
private noncomputable def pos102 := box620 :: pos100
private noncomputable def neg102 := box620 :: seedNeg
private noncomputable def mask102 := fullMask 1 box620 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box620 ||| a) eq100
private noncomputable def box621 : List (Fin 29) := [2,7,14,18,20,23,25]
private noncomputable def box622 : List (Fin 29) := [6,8,10,12,17,22,26]
private noncomputable def box623 : List (Fin 29) := [5,7,10,15,17,23,25]
private noncomputable def box624 : List (Fin 29) := [4,9,10,14,16,22,26]
private noncomputable def box625 : List (Fin 29) := [2,10,12,17,21,22,25]
private noncomputable def box626 : List (Fin 29) := [2,9,11,16,18,23,26]
private noncomputable def box627 : List (Fin 29) := [4,9,12,15,18,20,25]
private noncomputable def box628 : List (Fin 29) := [4,7,12,14,18,22,25]
private noncomputable def box629 : List (Fin 29) := [4,7,12,16,17,22,25]
private noncomputable def box630 : List (Fin 29) := [4,8,10,14,18,23,25]
private noncomputable def box631 : List (Fin 29) := [4,9,10,16,18,21,25]
private noncomputable def box632 : List (Fin 29) := [2,9,13,17,20,22,25]
private noncomputable def box633 : List (Fin 29) := [7,10,12,17,18,20,23]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(406,box621),(3799,box620),(377,box11),(87,box622),(290,box623),(1334,box624),(2668,box10),(754,box12),(29,box625),(870,box626),(87,box627),(29,box628),(377,box629),(290,box630),(551,box631),(986,box632),(435,box633)] [(754,box4)] 3045
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box634 : List (Fin 29) := [1,7,10,13,16,19,23]
private noncomputable def pos104 := box634 :: pos102
private noncomputable def neg104 := box634 :: seedNeg
private noncomputable def mask104 := fullMask 1 box634 ||| mask102
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box634 ||| a) eq102
private noncomputable def box635 : List (Fin 29) := [3,5,10,12,21,25,27]
private noncomputable def box636 : List (Fin 29) := [3,4,9,17,21,25,27]
private noncomputable def box637 : List (Fin 29) := [2,4,9,18,23,26,27]
private noncomputable def box638 : List (Fin 29) := [2,6,9,18,21,25,26]
private noncomputable def box639 : List (Fin 29) := [3,6,9,16,20,23,26]
private noncomputable def box640 : List (Fin 29) := [3,5,9,18,21,24,26]
private noncomputable def box641 : List (Fin 29) := [4,6,9,12,21,25,26]
private noncomputable def box642 : List (Fin 29) := [3,6,11,12,18,24,27]
private noncomputable def box643 : List (Fin 29) := [3,4,9,20,22,24,27]
private noncomputable def box644 : List (Fin 29) := [2,6,11,12,21,26,27]
private noncomputable def box645 : List (Fin 29) := [3,4,12,20,22,24,26]
private noncomputable def box646 : List (Fin 29) := [2,4,11,17,21,25,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(522,box634),(116,box11),(290,box10),(29,box635),(29,box636),(29,box637),(87,box638),(116,box639),(58,box640),(58,box641),(116,box642),(29,box330),(29,box643),(29,box644),(29,box645),(116,box646)] [] 406
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box647 : List (Fin 29) := [3,4,7,10,12,19,27]
private noncomputable def pos106 := box647 :: pos104
private noncomputable def neg106 := box647 :: seedNeg
private noncomputable def mask106 := fullMask 1 box647 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box647 ||| a) eq104
private noncomputable def box648 : List (Fin 29) := [2,11,13,16,19,22,25]
private noncomputable def box649 : List (Fin 29) := [1,10,15,17,20,23,26]
private noncomputable def box650 : List (Fin 29) := [2,9,11,18,20,23,25]
private noncomputable def box651 : List (Fin 29) := [2,8,15,17,18,24,25]
private noncomputable def box652 : List (Fin 29) := [2,9,11,16,20,24,25]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(203,box647),(29,box648),(29,box649),(174,box12),(58,box650),(203,box10),(58,box651),(58,box652),(29,box352)] [] 203
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private noncomputable def box653 : List (Fin 29) := [1,3,7,10,14,16,28]
private noncomputable def pos108 := box653 :: pos106
private noncomputable def neg108 := box653 :: seedNeg
private noncomputable def mask108 := fullMask 1 box653 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box653 ||| a) eq106
private noncomputable def box654 : List (Fin 29) := [2,7,9,15,18,24,27]
private noncomputable def box655 : List (Fin 29) := [2,6,11,15,19,22,27]
private noncomputable def box656 : List (Fin 29) := [2,8,11,17,20,24,25]
private noncomputable def box657 : List (Fin 29) := [2,9,12,17,20,22,25]
private noncomputable def box658 : List (Fin 29) := [6,8,9,15,20,22,24]
private noncomputable def box659 : List (Fin 29) := [4,9,12,16,18,20,24]
private noncomputable def box660 : List (Fin 29) := [4,6,8,12,19,25,27]
private noncomputable def box661 : List (Fin 29) := [4,8,11,12,20,23,25]
private noncomputable def box662 : List (Fin 29) := [4,8,9,15,19,22,25]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(29,box654),(203,box653),(203,box12),(116,box655),(29,box656),(29,box657),(29,box658),(58,box659),(58,box660),(58,box661),(29,box662)] [] 203
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box663 : List (Fin 29) := [1,4,9,12,17,22,27]
private noncomputable def pos110 := box663 :: pos108
private noncomputable def neg110 := box663 :: seedNeg
private noncomputable def mask110 := fullMask 1 box663 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box663 ||| a) eq108
private noncomputable def box664 : List (Fin 29) := [2,6,10,18,20,23,26]
private noncomputable def box665 : List (Fin 29) := [2,6,10,16,20,24,26]
private noncomputable def box666 : List (Fin 29) := [2,7,10,15,19,24,26]
private noncomputable def box667 : List (Fin 29) := [2,7,11,18,20,24,25]
private noncomputable def box668 : List (Fin 29) := [3,6,11,14,18,23,26]
private noncomputable def box669 : List (Fin 29) := [3,7,11,16,19,20,26]
private noncomputable def box670 : List (Fin 29) := [3,8,10,14,19,23,25]
private noncomputable def box671 : List (Fin 29) := [3,7,13,16,19,23,24]
private noncomputable def box672 : List (Fin 29) := [6,10,13,14,16,19,25]
private noncomputable def box673 : List (Fin 29) := [3,6,11,15,19,24,25]
private noncomputable def box674 : List (Fin 29) := [3,6,13,16,18,23,25]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(203,box10),(203,box663),(58,box664),(29,box665),(29,box666),(87,box667),(29,box668),(29,box443),(29,box669),(29,box670),(29,box671),(29,box672),(29,box673),(29,box674)] [] 203
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box675 : List (Fin 29) := [0,2,5,11,16,21,28]
private noncomputable def pos112 := box675 :: pos110
private noncomputable def neg112 := box675 :: seedNeg
private noncomputable def mask112 := fullMask 1 box675 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box675 ||| a) eq110
private noncomputable def box676 : List (Fin 29) := [4,8,10,14,17,20,26]
private noncomputable def box677 : List (Fin 29) := [1,7,13,18,19,23,27]
private noncomputable def box678 : List (Fin 29) := [1,8,12,14,22,24,27]
private noncomputable def box679 : List (Fin 29) := [1,7,12,17,19,24,27]
private noncomputable def box680 : List (Fin 29) := [1,9,12,15,19,24,27]
private noncomputable def box681 : List (Fin 29) := [3,8,12,13,18,23,25]
private noncomputable def box682 : List (Fin 29) := [3,6,8,15,18,24,27]
private noncomputable def box683 : List (Fin 29) := [3,7,10,15,18,24,25]
private noncomputable def box684 : List (Fin 29) := [4,7,9,15,19,22,25]
private noncomputable def box685 : List (Fin 29) := [4,7,10,14,20,23,24]
private noncomputable def box686 : List (Fin 29) := [5,7,9,14,18,22,25]
private noncomputable def box687 : List (Fin 29) := [4,7,13,14,18,20,25]
private noncomputable def box688 : List (Fin 29) := [6,8,10,15,18,20,24]
private noncomputable def box689 : List (Fin 29) := [3,8,10,13,18,22,26]
private noncomputable def box690 : List (Fin 29) := [3,6,10,13,20,23,26]
private noncomputable def box691 : List (Fin 29) := [3,6,10,13,17,23,27]
private noncomputable def box692 : List (Fin 29) := [4,8,11,14,18,20,25]
private noncomputable def box693 : List (Fin 29) := [3,6,9,14,20,23,26]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(609,box675),(145,box676),(29,box677),(58,box678),(145,box679),(203,box680),(58,box681),(29,box682),(87,box683),(232,box684),(29,box685),(29,box686),(58,box687),(58,box688),(116,box689),(29,box690),(174,box12),(145,box691),(145,box692),(145,box693)] [] 609
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box694 : List (Fin 29) := [2,4,7,10,16,23,26]
private noncomputable def pos114 := box694 :: pos112
private noncomputable def neg114 := box694 :: seedNeg
private noncomputable def mask114 := fullMask 1 box694 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box694 ||| a) eq112
private noncomputable def box695 : List (Fin 29) := [1,9,14,16,19,22,27]
private noncomputable def box696 : List (Fin 29) := [1,8,11,15,20,24,27]
private noncomputable def box697 : List (Fin 29) := [3,6,12,18,19,21,25]
private noncomputable def box698 : List (Fin 29) := [6,8,11,14,17,20,24]
private noncomputable def box699 : List (Fin 29) := [3,6,12,17,18,22,25]
private noncomputable def box700 : List (Fin 29) := [3,10,13,14,19,20,25]
private noncomputable def box701 : List (Fin 29) := [1,10,13,18,22,24,25]
private noncomputable def box702 : List (Fin 29) := [1,9,12,14,20,24,27]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(29,box11),(232,box694),(58,box695),(87,box696),(174,box10),(116,box697),(29,box698),(29,box699),(29,box700),(29,box701),(29,box702)] [] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box703 : List (Fin 29) := [1,3,11,14,17,23,27]
private noncomputable def pos116 := box703 :: pos114
private noncomputable def neg116 := box703 :: seedNeg
private noncomputable def mask116 : Nat := unionDigits% 29 1 1 mask100 [1,3,6,11,19,24,27] [1,7,10,13,16,19,23] [3,4,7,10,12,19,27] [1,3,7,10,14,16,28] [1,4,9,12,17,22,27] [0,2,5,11,16,21,28] [2,4,7,10,16,23,26] [1,3,11,14,17,23,27]
private theorem cached116 : fullMask 1 box703 ||| mask114 = mask116 := by decide +kernel
private theorem eq116 : fullUnion 1 pos116 = mask116 := (congrArg (fun a => fullMask 1 box703 ||| a) eq114).trans cached116
private noncomputable def box704 : List (Fin 29) := [4,7,10,16,18,22,24]
private noncomputable def box705 : List (Fin 29) := [6,7,9,15,19,20,25]
private noncomputable def box706 : List (Fin 29) := [4,7,10,12,19,24,25]
private noncomputable def box707 : List (Fin 29) := [4,6,10,12,20,22,26]
private noncomputable def box708 : List (Fin 29) := [2,6,9,17,20,24,26]
private noncomputable def box709 : List (Fin 29) := [4,6,10,15,18,22,25]
private noncomputable def box710 : List (Fin 29) := [2,7,10,16,20,22,26]
private noncomputable def box711 : List (Fin 29) := [2,9,12,16,19,22,25]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(29,box518),(203,box10),(29,box704),(203,box703),(29,box705),(87,box706),(29,box707),(87,box708),(29,box709),(29,box710),(58,box711),(29,box200)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box712 : List (Fin 29) := [1,3,9,18,19,22,26]
private noncomputable def pos118 := box712 :: pos116
private noncomputable def neg118 := box712 :: seedNeg
private noncomputable def mask118 := fullMask 1 box712 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box712 ||| a) eq116
private noncomputable def box713 : List (Fin 29) := [4,7,11,15,16,21,25]
private noncomputable def box714 : List (Fin 29) := [5,7,11,15,16,20,25]
private noncomputable def box715 : List (Fin 29) := [4,7,11,14,17,23,24]
private noncomputable def box716 : List (Fin 29) := [2,7,11,12,19,24,27]
private noncomputable def box717 : List (Fin 29) := [2,7,10,14,17,24,27]
private noncomputable def box718 : List (Fin 29) := [2,7,12,14,16,24,27]
private noncomputable def box719 : List (Fin 29) := [2,6,11,17,21,24,25]
private noncomputable def box720 : List (Fin 29) := [2,8,10,16,20,24,25]
private noncomputable def box721 : List (Fin 29) := [4,7,12,14,17,20,25]
private noncomputable def box722 : List (Fin 29) := [4,9,10,14,17,20,25]
private noncomputable def box723 : List (Fin 29) := [4,6,10,12,16,23,27]
private noncomputable def box724 : List (Fin 29) := [2,6,11,14,18,23,27]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(812,box712),(29,box713),(116,box714),(812,box10),(116,box715),(174,box716),(29,box717),(174,box718),(261,box719),(29,box720),(174,box721),(203,box722),(290,box723),(29,box530),(116,box724)] [] 812
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box725 : List (Fin 29) := [1,7,10,12,16,22,25]
private noncomputable def pos120 := box725 :: pos118
private noncomputable def neg120 := box725 :: seedNeg
private noncomputable def mask120 := fullMask 1 box725 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box725 ||| a) eq118
private noncomputable def box726 : List (Fin 29) := [3,6,9,13,20,23,26]
private noncomputable def box727 : List (Fin 29) := [2,5,9,19,20,23,27]
private noncomputable def box728 : List (Fin 29) := [3,6,8,17,18,24,26]
private noncomputable def box729 : List (Fin 29) := [2,6,13,17,19,23,25]
private noncomputable def box730 : List (Fin 29) := [4,8,9,15,18,19,26]
private noncomputable def box731 : List (Fin 29) := [3,4,11,16,19,24,27]
private noncomputable def box732 : List (Fin 29) := [3,6,11,16,20,23,24]
private noncomputable def box733 : List (Fin 29) := [2,4,11,18,20,24,27]
private noncomputable def box734 : List (Fin 29) := [3,6,9,14,18,21,27]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box12),(58,box11),(261,box725),(29,box726),(29,box727),(145,box10),(58,box728),(29,box729),(29,box730),(29,box731),(29,box732),(87,box733),(58,box734)] [(29,box288)] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box735 : List (Fin 29) := [1,2,7,16,23,25,27]
private noncomputable def pos122 := box735 :: pos120
private noncomputable def neg122 := box735 :: seedNeg
private noncomputable def mask122 := fullMask 1 box735 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box735 ||| a) eq120
private noncomputable def box736 : List (Fin 29) := [5,9,11,12,20,22,23]
private noncomputable def box737 : List (Fin 29) := [3,9,10,14,17,20,26]
private noncomputable def box738 : List (Fin 29) := [3,6,10,14,18,22,26]
private noncomputable def box739 : List (Fin 29) := [4,9,11,14,18,19,24]
private noncomputable def box740 : List (Fin 29) := [4,8,11,13,19,20,24]
private noncomputable def box741 : List (Fin 29) := [4,6,11,12,19,21,26]
private noncomputable def box742 : List (Fin 29) := [4,6,10,12,18,22,26]
private noncomputable def box743 : List (Fin 29) := [3,10,11,15,19,20,24]
private noncomputable def box744 : List (Fin 29) := [3,6,12,16,19,22,24]
private noncomputable def box745 : List (Fin 29) := [6,9,12,14,17,20,22]
private noncomputable def box746 : List (Fin 29) := [6,8,11,16,18,20,22]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(29,box736),(29,box11),(406,box735),(174,box737),(29,box738),(377,box10),(145,box739),(29,box740),(29,box741),(174,box742),(87,box743),(116,box744),(29,box745),(29,box746)] [] 406
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box747 : List (Fin 29) := [1,6,10,14,18,22,26]
private noncomputable def pos124 := box747 :: pos122
private noncomputable def neg124 := box747 :: seedNeg
private noncomputable def mask124 := fullMask 1 box747 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box747 ||| a) eq122
private noncomputable def box748 : List (Fin 29) := [4,8,11,12,19,20,24]
private noncomputable def box749 : List (Fin 29) := [4,7,9,12,17,23,25]
private noncomputable def box750 : List (Fin 29) := [3,7,8,12,17,23,27]
private noncomputable def box751 : List (Fin 29) := [3,7,9,13,20,22,25]
private noncomputable def box752 : List (Fin 29) := [3,9,10,12,17,24,25]
private noncomputable def box753 : List (Fin 29) := [2,4,11,15,20,24,27]
private noncomputable def box754 : List (Fin 29) := [2,4,11,17,19,24,27]
private noncomputable def box755 : List (Fin 29) := [2,7,12,15,18,23,25]
private noncomputable def box756 : List (Fin 29) := [3,4,9,16,19,24,27]
private noncomputable def box757 : List (Fin 29) := [3,7,11,15,17,20,25]
private noncomputable def box758 : List (Fin 29) := [2,8,9,12,19,23,27]
private noncomputable def box759 : List (Fin 29) := [3,8,11,12,19,21,25]
private noncomputable def box760 : List (Fin 29) := [3,5,12,16,20,23,24]
private noncomputable def box761 : List (Fin 29) := [2,7,9,17,21,23,25]
private noncomputable def box762 : List (Fin 29) := [3,5,9,16,20,24,25]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(29,box748),(348,box10),(58,box11),(406,box747),(29,box749),(87,box750),(58,box751),(29,box752),(116,box753),(116,box754),(87,box755),(58,box756),(87,box757),(29,box758),(29,box759),(29,box760),(58,box761),(29,box762)] [] 406
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box763 : List (Fin 29) := [4,7,9,11,14,18,24]
private noncomputable def pos126 := box763 :: pos124
private noncomputable def neg126 := box763 :: seedNeg
private noncomputable def mask126 := fullMask 1 box763 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box763 ||| a) eq124
private noncomputable def box764 : List (Fin 29) := [2,6,12,17,19,20,26]
private noncomputable def box765 : List (Fin 29) := [1,4,14,20,22,24,26]
private noncomputable def box766 : List (Fin 29) := [1,10,12,19,20,23,25]
private noncomputable def box767 : List (Fin 29) := [1,4,12,18,22,24,27]
private noncomputable def box768 : List (Fin 29) := [1,4,11,19,23,24,27]
private noncomputable def box769 : List (Fin 29) := [1,3,16,20,21,25,27]
private noncomputable def box770 : List (Fin 29) := [3,6,9,13,17,20,27]
private noncomputable def box771 : List (Fin 29) := [1,3,15,17,22,26,27]
private noncomputable def box772 : List (Fin 29) := [2,6,10,18,19,23,25]
private noncomputable def box773 : List (Fin 29) := [3,6,10,12,19,23,25]
private noncomputable def box774 : List (Fin 29) := [2,10,12,15,17,20,25]
private noncomputable def box775 : List (Fin 29) := [2,6,11,14,19,23,26]
private noncomputable def box776 : List (Fin 29) := [2,6,9,12,20,23,27]
private noncomputable def box777 : List (Fin 29) := [2,6,10,15,20,22,26]
private noncomputable def box778 : List (Fin 29) := [2,7,10,15,20,22,25]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(1827,box10),(319,box764),(116,box765),(261,box766),(87,box767),(174,box768),(1450,box763),(58,box769),(58,box770),(1131,box771),(290,box772),(580,box773),(261,box774),(203,box775),(319,box776),(58,box777),(377,box778)] [] 1827
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box779 : List (Fin 29) := [1,10,14,16,18,20,26]
private noncomputable def box780 : List (Fin 29) := [1,10,14,15,18,19,27]
private noncomputable def box781 : List (Fin 29) := [1,11,13,19,20,22,23]
private noncomputable def box782 : List (Fin 29) := [2,8,12,15,18,21,23]
private noncomputable def box783 : List (Fin 29) := [3,5,7,12,21,24,26]
private noncomputable def box784 : List (Fin 29) := [7,9,10,12,16,17,25]
private noncomputable def box785 : List (Fin 29) := [3,8,10,14,16,20,24]
private noncomputable def box786 : List (Fin 29) := [3,7,9,14,17,20,25]
private noncomputable def box787 : List (Fin 29) := [3,4,12,14,19,20,27]
private noncomputable def box788 : List (Fin 29) := [1,9,11,16,18,23,26]
private noncomputable def box789 : List (Fin 29) := [1,6,10,17,19,23,27]
private noncomputable def box790 : List (Fin 29) := [4,6,10,11,17,21,26]
private noncomputable def box791 : List (Fin 29) := [1,7,11,16,19,24,26]
private noncomputable def box792 : List (Fin 29) := [1,4,12,14,21,25,27]
private noncomputable def box793 : List (Fin 29) := [2,4,11,16,20,24,25]
private noncomputable def box794 : List (Fin 29) := [2,4,10,17,22,23,25]
private noncomputable def box795 : List (Fin 29) := [3,6,10,12,18,22,25]
private noncomputable def box796 : List (Fin 29) := [2,6,9,13,17,22,27]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(29,box779),(290,box780),(290,box781),(667,box782),(2842,box783),(203,box784),(9135,box10),(1566,box785),(2958,box786),(2842,box11),(1711,box787),(2610,box788),(2958,box789),(1508,box790),(4988,box791),(812,box792),(2581,box793),(2523,box794),(2900,box795),(6206,box796)] [] 11977
private theorem checked128 : leaf128.checkCount tally 6 376740 mask126 pos126 seedNeg := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box763 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box747 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box735 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box725 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box712 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box703 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box694 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box675 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box663 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box653 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 seedNeg := SignCertificate.splitExcludes box647 (by decide) ok108 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 seedNeg := SignCertificate.splitExcludes box634 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 seedNeg := SignCertificate.splitExcludes box620 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos50 seedNeg := SignCertificate.splitExcludes box613 (by decide) ok102 ok101
private theorem ok50 : SignCertificate.Excludes 28 6 pos10 seedNeg := SignCertificate.splitExcludes box288 (by decide) ok100 ok51
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 seedNeg := SignCertificate.splitExcludes box56 (by decide) ok50 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos6 seedNeg := SignCertificate.splitExcludes box48 (by decide) ok10 ok9
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 seedNeg := SignCertificate.splitExcludes box41 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 seedNeg := SignCertificate.splitExcludes box31 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box20 (by decide) ok4 ok3
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box13 (by decide) ok2 ok1

theorem region27 : SignCertificate.Excludes 28 6 [[1,4,7,11,14,19,27],[1,4,10,12,15,19,22],[3,6,8,10,13,16,22],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,8,13,15,21,28],[0,4,12,14,18,20,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
