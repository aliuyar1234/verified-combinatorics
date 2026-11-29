import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,2,13,15,19,22,28]
private noncomputable def box1 : List (Fin 29) := [0,3,7,11,19,26,28]
private noncomputable def box2 : List (Fin 29) := [2,5,6,9,13,21,26]
private noncomputable def box3 : List (Fin 29) := [1,5,8,15,16,19,23]
private noncomputable def box4 : List (Fin 29) := [1,3,6,9,19,22,27]
private noncomputable def box5 : List (Fin 29) := [2,6,8,11,15,19,24]
private noncomputable def box6 : List (Fin 29) := [1,5,8,11,17,22,25]
private noncomputable def box7 : List (Fin 29) := [0,8,9,15,17,23,27]
private noncomputable def box8 : List (Fin 29) := [0,5,8,13,15,21,28]
private noncomputable def box9 : List (Fin 29) := [1,4,7,11,14,19,27]
private noncomputable def box10 : List (Fin 29) := [1,4,10,12,15,19,22]
private noncomputable def box11 : List (Fin 29) := [3,6,8,10,13,16,22]
private noncomputable def box12 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box13 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box14 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box15 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box16 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box17 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box18 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18]
private noncomputable def box19 : List (Fin 29) := [0,5,10,13,18,24,28]
private noncomputable def box20 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box21 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box19,box20,box21]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [3,6,8,10,13,16,22] [1,4,10,12,15,19,22] [1,4,7,11,14,19,27] [0,5,8,13,15,21,28] [0,8,9,15,17,23,27] [1,5,8,11,17,22,25] [2,6,8,11,15,19,24] [1,3,6,9,19,22,27] [1,5,8,15,16,19,23] [2,5,6,9,13,21,26] [0,3,7,11,19,26,28] [0,2,13,15,19,22,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box22 : List (Fin 29) := [1,3,6,12,16,23,27]
private noncomputable def pos0 := box22 :: seedPos
private noncomputable def neg0 := box22 :: seedNeg
private noncomputable def mask0 := fullMask 1 box22 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box22 ||| a) seedEq
private noncomputable def box23 : List (Fin 29) := [6,8,9,11,17,21,28]
private noncomputable def box24 : List (Fin 29) := [4,8,10,11,19,24,26]
private noncomputable def box25 : List (Fin 29) := [2,9,11,14,19,22,26]
private noncomputable def box26 : List (Fin 29) := [2,8,10,17,20,24,25]
private noncomputable def box27 : List (Fin 29) := [6,7,9,17,18,21,25]
private noncomputable def box28 : List (Fin 29) := [6,8,9,15,17,22,25]
private noncomputable def box29 : List (Fin 29) := [5,7,10,16,17,21,25]
private noncomputable def box30 : List (Fin 29) := [2,8,11,14,20,22,26]
private noncomputable def box31 : List (Fin 29) := [2,7,11,15,20,22,26]
private noncomputable def box32 : List (Fin 29) := [2,8,11,15,19,22,26]
private noncomputable def box33 : List (Fin 29) := [4,9,10,16,19,21,24]
private noncomputable def box34 : List (Fin 29) := [5,8,9,15,19,21,25]
private noncomputable def box35 : List (Fin 29) := [4,7,10,15,19,21,25]
private noncomputable def box36 : List (Fin 29) := [4,8,9,14,19,22,25]
private noncomputable def box37 : List (Fin 29) := [4,9,11,13,17,21,25]
private noncomputable def leaf1 : SignCertificate.Tree 29 := .leaf [(3567,box22),(58,box23),(232,box24),(1305,box20),(464,box25),(290,box26),(377,box27),(348,box28),(348,box29),(377,box21),(580,box30),(1073,box31),(522,box32),(464,box33),(957,box34),(1566,box19),(348,box35),(261,box36),(319,box37)] [] 3248
private theorem checked1 : leaf1.checkCount tally 6 376740 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box38 : List (Fin 29) := [0,8,12,15,20,21,25]
private noncomputable def pos2 := box38 :: pos0
private noncomputable def neg2 := box38 :: seedNeg
private noncomputable def mask2 := fullMask 1 box38 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box38 ||| a) eq0
private noncomputable def box39 : List (Fin 29) := [2,4,6,14,16,19,26]
private noncomputable def pos3 := box39 :: pos0
private noncomputable def neg3 := box39 :: neg2
private noncomputable def mask3 := fullMask 1 box39 ||| mask0
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box39 ||| a) eq0
private noncomputable def box40 : List (Fin 29) := [6,9,11,13,20,22,23]
private noncomputable def box41 : List (Fin 29) := [1,8,11,17,20,23,27]
private noncomputable def box42 : List (Fin 29) := [3,7,9,11,22,24,27]
private noncomputable def box43 : List (Fin 29) := [3,8,9,11,18,23,28]
private noncomputable def box44 : List (Fin 29) := [3,9,10,11,20,23,27]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(290,box39),(29,box40),(174,box19),(29,box41),(29,box42),(203,box38),(29,box43),(58,box44)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask0 pos0 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos0 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq0 checked4
private noncomputable def box45 : List (Fin 29) := [2,7,9,11,15,17,24]
private noncomputable def pos5 := box45 :: pos3
private noncomputable def neg5 := box45 :: neg2
private noncomputable def mask5 := fullMask 1 box45 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box45 ||| a) eq3
private noncomputable def box46 : List (Fin 29) := [3,6,8,14,21,23,27]
private noncomputable def box47 : List (Fin 29) := [1,5,10,20,23,25,27]
private noncomputable def box48 : List (Fin 29) := [1,6,10,16,22,26,27]
private noncomputable def box49 : List (Fin 29) := [4,6,8,17,21,22,26]
private noncomputable def box50 : List (Fin 29) := [3,5,8,17,21,23,27]
private noncomputable def box51 : List (Fin 29) := [3,6,8,15,19,23,27]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(58,box46),(174,box20),(290,box45),(29,box19),(58,box47),(87,box48),(29,box38),(87,box21),(29,box49),(29,box50),(29,box51)] [(58,box7)] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box52 : List (Fin 29) := [0,4,8,14,17,26,28]
private noncomputable def pos7 := box52 :: pos5
private noncomputable def neg7 := box52 :: neg2
private noncomputable def mask7 := fullMask 1 box52 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box52 ||| a) eq5
private noncomputable def box53 : List (Fin 29) := [1,3,10,14,18,22,24]
private noncomputable def pos8 := box53 :: pos5
private noncomputable def neg8 := box53 :: neg7
private noncomputable def mask8 := fullMask 1 box53 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box53 ||| a) eq5
private noncomputable def box54 : List (Fin 29) := [2,7,11,12,20,24,27]
private noncomputable def box55 : List (Fin 29) := [5,7,9,13,17,21,27]
private noncomputable def box56 : List (Fin 29) := [5,7,11,12,16,21,27]
private noncomputable def box57 : List (Fin 29) := [4,6,9,13,19,23,26]
private noncomputable def box58 : List (Fin 29) := [2,6,9,16,20,23,27]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(29,box54),(145,box52),(87,box55),(87,box38),(290,box53),(87,box56),(58,box57),(87,box58),(58,box19)] [(58,box13),(29,box7)] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box59 : List (Fin 29) := [1,6,10,12,16,21,24]
private noncomputable def pos10 := box59 :: pos8
private noncomputable def neg10 := box59 :: neg7
private noncomputable def mask10 := fullMask 1 box59 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box59 ||| a) eq8
private noncomputable def box60 : List (Fin 29) := [2,7,11,15,17,23,27]
private noncomputable def box61 : List (Fin 29) := [2,5,8,17,20,26,27]
private noncomputable def box62 : List (Fin 29) := [3,5,9,17,20,23,26]
private noncomputable def box63 : List (Fin 29) := [3,5,9,13,22,23,27]
private noncomputable def box64 : List (Fin 29) := [3,7,11,13,19,20,27]
private noncomputable def box65 : List (Fin 29) := [3,8,12,15,17,19,27]
private noncomputable def box66 : List (Fin 29) := [5,8,9,15,18,19,27]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(29,box60),(261,box52),(754,box59),(29,box61),(203,box62),(145,box63),(29,box64),(145,box20),(29,box65),(58,box66)] [] 406
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box67 : List (Fin 29) := [2,3,6,10,16,19,28]
private noncomputable def pos12 := box67 :: pos10
private noncomputable def neg12 := box67 :: neg7
private noncomputable def mask12 := fullMask 1 box67 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box67 ||| a) eq10
private noncomputable def box68 : List (Fin 29) := [1,6,12,15,22,24,27]
private noncomputable def box69 : List (Fin 29) := [2,9,12,14,18,22,26]
private noncomputable def box70 : List (Fin 29) := [1,10,12,15,18,24,27]
private noncomputable def box71 : List (Fin 29) := [4,5,9,14,17,24,27]
private noncomputable def box72 : List (Fin 29) := [1,9,11,14,21,24,27]
private noncomputable def box73 : List (Fin 29) := [1,9,13,14,21,23,27]
private noncomputable def box74 : List (Fin 29) := [4,7,12,14,18,22,24]
private noncomputable def box75 : List (Fin 29) := [5,7,9,14,15,22,27]
private noncomputable def box76 : List (Fin 29) := [1,9,11,15,19,24,27]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(638,box67),(29,box68),(29,box52),(290,box21),(464,box38),(29,box69),(87,box70),(58,box71),(58,box72),(87,box73),(87,box74),(58,box75),(29,box76)] [(261,box0)] 406
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box77 : List (Fin 29) := [0,8,14,16,18,21,23]
private noncomputable def pos14 := box77 :: pos12
private noncomputable def neg14 := box77 :: neg7
private noncomputable def mask14 := fullMask 1 box77 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box77 ||| a) eq12
private noncomputable def box78 : List (Fin 29) := [3,5,7,11,16,22,25]
private noncomputable def pos15 := box78 :: pos12
private noncomputable def neg15 := box78 :: neg14
private noncomputable def mask15 := fullMask 1 box78 ||| mask12
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box78 ||| a) eq12
private noncomputable def box79 : List (Fin 29) := [2,7,9,13,20,24,27]
private noncomputable def box80 : List (Fin 29) := [2,6,10,13,19,24,27]
private noncomputable def box81 : List (Fin 29) := [1,8,10,15,22,24,27]
private noncomputable def box82 : List (Fin 29) := [2,5,10,13,20,23,28]
private noncomputable def box83 : List (Fin 29) := [2,8,9,12,19,23,28]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(29,box79),(174,box52),(464,box78),(174,box20),(232,box77),(319,box80),(174,box38),(58,box81),(29,box82),(29,box83)] [] 406
private theorem checked16 : leaf16.checkCount tally 6 376740 mask12 pos12 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos12 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq12 checked16
private noncomputable def box84 : List (Fin 29) := [1,6,9,11,15,22,27]
private noncomputable def pos17 := box84 :: pos15
private noncomputable def neg17 := box84 :: neg14
private noncomputable def mask17 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,12,16,23,27] [2,4,6,14,16,19,26] [2,7,9,11,15,17,24] [1,3,10,14,18,22,24] [1,6,10,12,16,21,24] [2,3,6,10,16,19,28] [3,5,7,11,16,22,25] [1,6,9,11,15,22,27]
private theorem cached17 : fullMask 1 box84 ||| mask15 = mask17 := by decide +kernel
private theorem eq17 : fullUnion 1 pos17 = mask17 := (congrArg (fun a => fullMask 1 box84 ||| a) eq15).trans cached17
private noncomputable def box85 : List (Fin 29) := [3,7,12,13,18,23,25]
private noncomputable def box86 : List (Fin 29) := [4,7,10,13,19,21,25]
private noncomputable def box87 : List (Fin 29) := [3,8,12,13,18,20,26]
private noncomputable def box88 : List (Fin 29) := [3,5,10,17,20,24,25]
private noncomputable def box89 : List (Fin 29) := [2,5,13,17,18,23,26]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(145,box52),(377,box84),(174,box77),(29,box85),(29,box86),(29,box87),(145,box88),(29,box20),(29,box19),(29,box89)] [(174,box7)] 203
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box90 : List (Fin 29) := [1,7,8,10,19,22,25]
private noncomputable def pos19 := box90 :: pos17
private noncomputable def neg19 := box90 :: neg14
private noncomputable def mask19 := fullMask 1 box90 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box90 ||| a) eq17
private noncomputable def box91 : List (Fin 29) := [3,5,11,13,15,24,28]
private noncomputable def box92 : List (Fin 29) := [3,6,12,13,17,23,26]
private noncomputable def box93 : List (Fin 29) := [3,6,11,15,17,20,27]
private noncomputable def box94 : List (Fin 29) := [5,6,11,14,16,21,26]
private noncomputable def box95 : List (Fin 29) := [5,6,10,15,16,21,26]
private noncomputable def box96 : List (Fin 29) := [3,5,12,16,18,21,26]
private noncomputable def box97 : List (Fin 29) := [2,4,9,16,21,24,27]
private noncomputable def box98 : List (Fin 29) := [2,5,9,15,21,23,27]
private noncomputable def box99 : List (Fin 29) := [2,5,11,15,18,23,27]
private noncomputable def box100 : List (Fin 29) := [2,5,11,16,17,24,27]
private noncomputable def box101 : List (Fin 29) := [3,6,11,13,20,21,26]
private noncomputable def box102 : List (Fin 29) := [2,6,9,16,21,23,26]
private noncomputable def box103 : List (Fin 29) := [2,6,9,15,20,24,26]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(290,box91),(87,box52),(638,box20),(232,box77),(58,box38),(1015,box90),(493,box92),(174,box93),(58,box94),(87,box95),(29,box96),(290,box97),(174,box98),(116,box99),(261,box100),(29,box101),(58,box102),(116,box103)] [] 1015
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box104 : List (Fin 29) := [2,3,7,15,17,22,26]
private noncomputable def pos21 := box104 :: pos19
private noncomputable def neg21 := box104 :: neg14
private noncomputable def mask21 := fullMask 1 box104 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box104 ||| a) eq19
private noncomputable def box105 : List (Fin 29) := [4,7,9,13,18,23,25]
private noncomputable def box106 : List (Fin 29) := [4,8,11,12,16,24,25]
private noncomputable def box107 : List (Fin 29) := [3,8,9,13,20,24,25]
private noncomputable def box108 : List (Fin 29) := [5,8,10,11,16,22,27]
private noncomputable def box109 : List (Fin 29) := [4,6,9,11,19,23,27]
private noncomputable def box110 : List (Fin 29) := [1,9,11,12,23,25,27]
private noncomputable def box111 : List (Fin 29) := [6,9,10,12,16,21,25]
private noncomputable def box112 : List (Fin 29) := [2,8,11,14,19,23,25]
private noncomputable def box113 : List (Fin 29) := [6,8,11,13,16,20,24]
private noncomputable def box114 : List (Fin 29) := [6,9,11,13,14,19,27]
private noncomputable def box115 : List (Fin 29) := [2,5,9,13,20,25,27]
private noncomputable def box116 : List (Fin 29) := [4,9,10,13,16,22,25]
private noncomputable def box117 : List (Fin 29) := [1,6,11,14,22,24,27]
private noncomputable def box118 : List (Fin 29) := [4,8,11,13,16,21,25]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(116,box105),(551,box106),(116,box107),(3944,box77),(3915,box20),(116,box52),(12064,box104),(261,box108),(6815,box109),(9802,box19),(58,box110),(6090,box38),(1566,box111),(116,box112),(406,box113),(1305,box114),(1653,box115),(551,box116),(2088,box117),(580,box118)] [(1653,box0)] 12180
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box119 : List (Fin 29) := [3,7,8,13,16,17,21]
private noncomputable def pos23 := box119 :: pos21
private noncomputable def neg23 := box119 :: neg14
private noncomputable def mask23 := fullMask 1 box119 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box119 ||| a) eq21
private noncomputable def box120 : List (Fin 29) := [1,5,10,15,22,25,27]
private noncomputable def box121 : List (Fin 29) := [1,5,11,18,21,23,27]
private noncomputable def box122 : List (Fin 29) := [1,6,10,18,22,24,26]
private noncomputable def box123 : List (Fin 29) := [2,6,11,15,20,23,25]
private noncomputable def box124 : List (Fin 29) := [2,6,9,12,22,24,27]
private noncomputable def box125 : List (Fin 29) := [1,5,10,19,23,25,26]
private noncomputable def box126 : List (Fin 29) := [4,6,9,11,20,24,26]
private noncomputable def box127 : List (Fin 29) := [2,9,11,15,19,21,25]
private noncomputable def box128 : List (Fin 29) := [1,8,10,15,23,24,26]
private noncomputable def box129 : List (Fin 29) := [2,6,11,12,19,24,27]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(58,box120),(203,box119),(58,box52),(29,box19),(116,box20),(29,box121),(29,box122),(58,box123),(58,box124),(58,box125),(29,box126),(29,box127),(29,box99),(29,box128),(29,box129)] [] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box130 : List (Fin 29) := [1,7,11,15,16,20,22]
private noncomputable def pos25 := box130 :: pos23
private noncomputable def neg25 := box130 :: neg14
private noncomputable def mask25 := fullMask 1 box130 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box130 ||| a) eq23
private noncomputable def box131 : List (Fin 29) := [3,6,9,14,20,24,25]
private noncomputable def box132 : List (Fin 29) := [2,4,10,16,19,24,27]
private noncomputable def box133 : List (Fin 29) := [2,4,9,16,19,25,27]
private noncomputable def box134 : List (Fin 29) := [4,6,9,12,19,21,27]
private noncomputable def box135 : List (Fin 29) := [3,5,8,12,20,25,27]
private noncomputable def box136 : List (Fin 29) := [3,5,9,12,18,25,27]
private noncomputable def box137 : List (Fin 29) := [3,8,9,12,19,23,26]
private noncomputable def box138 : List (Fin 29) := [3,6,9,13,20,23,26]
private noncomputable def box139 : List (Fin 29) := [2,6,10,18,19,24,25]
private noncomputable def box140 : List (Fin 29) := [2,6,12,14,19,24,25]
private noncomputable def box141 : List (Fin 29) := [2,5,10,13,22,23,27]
private noncomputable def box142 : List (Fin 29) := [2,6,10,13,19,23,27]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(29,box131),(116,box52),(87,box19),(29,box77),(232,box130),(29,box132),(29,box133),(29,box134),(29,box135),(58,box136),(29,box137),(58,box138),(29,box139),(29,box140),(29,box141),(29,box142)] [(29,box7)] 203
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box143 : List (Fin 29) := [2,5,7,10,16,24,27]
private noncomputable def pos27 := box143 :: pos25
private noncomputable def neg27 := box143 :: neg14
private noncomputable def mask27 := fullMask 1 box143 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box143 ||| a) eq25
private noncomputable def box144 : List (Fin 29) := [3,6,9,12,21,23,26]
private noncomputable def box145 : List (Fin 29) := [1,9,11,14,22,23,26]
private noncomputable def box146 : List (Fin 29) := [3,6,10,13,19,22,26]
private noncomputable def box147 : List (Fin 29) := [1,6,11,17,19,25,26]
private noncomputable def box148 : List (Fin 29) := [4,6,9,13,20,22,25]
private noncomputable def box149 : List (Fin 29) := [3,7,9,13,19,22,26]
private noncomputable def box150 : List (Fin 29) := [3,8,9,14,19,22,25]
private noncomputable def box151 : List (Fin 29) := [3,6,9,11,17,23,28]
private noncomputable def box152 : List (Fin 29) := [3,6,11,13,19,23,25]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(1218,box143),(29,box144),(580,box77),(696,box20),(116,box145),(551,box146),(58,box147),(638,box38),(87,box148),(348,box52),(116,box149),(116,box150),(174,box151),(319,box152)] [] 1218
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box153 : List (Fin 29) := [3,7,9,11,13,18,27]
private noncomputable def pos29 := box153 :: pos27
private noncomputable def neg29 := box153 :: neg14
private noncomputable def mask29 := fullMask 1 box153 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box153 ||| a) eq27
private noncomputable def box154 : List (Fin 29) := [2,6,10,15,20,23,25]
private noncomputable def box155 : List (Fin 29) := [2,6,10,16,20,22,25]
private noncomputable def box156 : List (Fin 29) := [4,6,10,15,19,22,23]
private noncomputable def box157 : List (Fin 29) := [2,5,10,16,21,23,25]
private noncomputable def box158 : List (Fin 29) := [2,5,12,17,21,23,24]
private noncomputable def box159 : List (Fin 29) := [1,5,6,17,22,25,28]
private noncomputable def box160 : List (Fin 29) := [1,5,12,15,21,24,26]
private noncomputable def box161 : List (Fin 29) := [1,4,12,17,22,24,26]
private noncomputable def box162 : List (Fin 29) := [1,5,8,17,19,24,28]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(58,box20),(87,box52),(203,box153),(58,box154),(87,box155),(29,box156),(87,box77),(29,box157),(29,box158),(29,box159),(87,box160),(29,box161),(29,box162)] [] 203
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box163 : List (Fin 29) := [1,5,7,16,22,23,25]
private noncomputable def pos31 := box163 :: pos29
private noncomputable def neg31 := box163 :: neg14
private noncomputable def mask31 := fullMask 1 box163 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box163 ||| a) eq29
private noncomputable def box164 : List (Fin 29) := [1,5,11,15,19,24,27]
private noncomputable def box165 : List (Fin 29) := [3,6,11,13,17,20,27]
private noncomputable def box166 : List (Fin 29) := [2,7,11,13,17,23,26]
private noncomputable def box167 : List (Fin 29) := [2,6,9,12,19,24,27]
private noncomputable def box168 : List (Fin 29) := [2,9,11,12,17,21,27]
private noncomputable def box169 : List (Fin 29) := [3,8,11,14,15,19,27]
private noncomputable def box170 : List (Fin 29) := [3,9,11,13,15,19,27]
private noncomputable def box171 : List (Fin 29) := [3,9,10,13,15,20,27]
private noncomputable def box172 : List (Fin 29) := [2,6,10,15,19,21,26]
private noncomputable def box173 : List (Fin 29) := [1,3,11,17,19,24,28]
private noncomputable def box174 : List (Fin 29) := [2,9,11,14,18,21,24]
private noncomputable def box175 : List (Fin 29) := [2,9,11,15,17,22,24]
private noncomputable def box176 : List (Fin 29) := [3,8,11,15,16,21,24]
private noncomputable def box177 : List (Fin 29) := [3,7,8,11,19,24,27]
private noncomputable def box178 : List (Fin 29) := [4,8,11,13,15,20,24]
private noncomputable def box179 : List (Fin 29) := [6,8,11,12,15,19,24]
private noncomputable def box180 : List (Fin 29) := [3,9,10,13,18,21,24]
private noncomputable def box181 : List (Fin 29) := [3,8,10,12,17,23,25]
private noncomputable def box182 : List (Fin 29) := [3,8,10,13,18,19,26]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(58,box164),(203,box38),(435,box19),(2755,box52),(2784,box20),(1566,box165),(203,box166),(1479,box167),(1131,box168),(5829,box163),(377,box169),(116,box170),(986,box171),(2378,box172),(116,box173),(638,box174),(261,box175),(261,box176),(377,box177),(551,box178),(435,box179),(1479,box180),(58,box181),(754,box182)] [] 6090
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box183 : List (Fin 29) := [1,4,7,11,22,27,28]
private noncomputable def box184 : List (Fin 29) := [3,9,11,12,15,19,27]
private noncomputable def box185 : List (Fin 29) := [3,8,10,12,15,20,27]
private noncomputable def box186 : List (Fin 29) := [3,6,10,12,19,20,26]
private noncomputable def box187 : List (Fin 29) := [5,7,9,13,16,19,24]
private noncomputable def box188 : List (Fin 29) := [6,7,9,12,15,19,25]
private noncomputable def box189 : List (Fin 29) := [3,6,10,13,15,23,26]
private noncomputable def box190 : List (Fin 29) := [1,3,9,17,22,25,27]
private noncomputable def box191 : List (Fin 29) := [3,6,11,13,16,22,25]
private noncomputable def box192 : List (Fin 29) := [2,6,11,13,18,21,26]
private noncomputable def box193 : List (Fin 29) := [1,5,8,11,21,25,28]
private noncomputable def box194 : List (Fin 29) := [2,5,11,14,18,21,26]
private noncomputable def box195 : List (Fin 29) := [2,6,11,12,18,23,26]
private noncomputable def box196 : List (Fin 29) := [2,5,9,12,20,25,26]
private noncomputable def box197 : List (Fin 29) := [2,4,8,15,21,23,27]
private noncomputable def box198 : List (Fin 29) := [4,8,10,12,15,22,23]
private noncomputable def box199 : List (Fin 29) := [1,4,10,15,21,24,27]
private noncomputable def box200 : List (Fin 29) := [3,7,11,15,17,20,23]
private noncomputable def box201 : List (Fin 29) := [1,5,7,13,22,24,28]
private noncomputable def box202 : List (Fin 29) := [2,6,11,15,18,22,24]
private noncomputable def box203 : List (Fin 29) := [2,7,11,13,19,22,24]
private noncomputable def box204 : List (Fin 29) := [1,6,10,16,19,22,27]
private noncomputable def box205 : List (Fin 29) := [2,5,10,12,16,23,28]
private noncomputable def box206 : List (Fin 29) := [2,6,10,13,19,23,25]
private noncomputable def box207 : List (Fin 29) := [2,6,10,13,17,21,27]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(63568,box183),(8120,box184),(146595,box185),(291247,box186),(131457,box19),(560454,box77),(593427,box52),(385149,box20),(539893,box187),(206799,box188),(12760,box189),(544881,box190),(190182,box191),(165474,box192),(166112,box193),(131457,box194),(105328,box195),(370794,box196),(167069,box197),(36830,box198),(424444,box199),(476702,box200),(211149,box201),(191168,box202),(172376,box203),(260333,box204),(119625,box205),(191719,box206),(55477,box207)] [] 1670487
private theorem checked33 : leaf33.checkCount tally 6 376740 mask31 pos31 neg14 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq31 checked33
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg14 := SignCertificate.splitExcludes box163 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg14 := SignCertificate.splitExcludes box153 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg14 := SignCertificate.splitExcludes box143 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg14 := SignCertificate.splitExcludes box130 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg14 := SignCertificate.splitExcludes box119 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg14 := SignCertificate.splitExcludes box104 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg14 := SignCertificate.splitExcludes box90 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg14 := SignCertificate.splitExcludes box84 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.splitExcludes box78 (by decide) ok17 ok16
private noncomputable def box208 : List (Fin 29) := [1,2,6,11,22,25,27]
private noncomputable def pos34 := box208 :: pos14
private noncomputable def neg34 := box208 :: neg7
private noncomputable def mask34 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,12,16,23,27] [2,4,6,14,16,19,26] [2,7,9,11,15,17,24] [1,3,10,14,18,22,24] [1,6,10,12,16,21,24] [2,3,6,10,16,19,28] [0,8,14,16,18,21,23] [1,2,6,11,22,25,27]
private theorem cached34 : fullMask 1 box208 ||| mask14 = mask34 := by decide +kernel
private theorem eq34 : fullUnion 1 pos34 = mask34 := (congrArg (fun a => fullMask 1 box208 ||| a) eq14).trans cached34
private noncomputable def box209 : List (Fin 29) := [5,8,13,14,16,20,24]
private noncomputable def box210 : List (Fin 29) := [7,9,12,15,17,19,23]
private noncomputable def box211 : List (Fin 29) := [4,8,9,13,16,22,26]
private noncomputable def box212 : List (Fin 29) := [5,9,14,15,16,19,24]
private noncomputable def box213 : List (Fin 29) := [3,8,9,15,16,24,26]
private noncomputable def box214 : List (Fin 29) := [5,8,10,15,19,21,23]
private noncomputable def box215 : List (Fin 29) := [5,7,10,16,17,21,24]
private noncomputable def box216 : List (Fin 29) := [3,8,10,13,18,21,26]
private noncomputable def box217 : List (Fin 29) := [3,7,10,13,19,21,26]
private noncomputable def box218 : List (Fin 29) := [3,9,12,16,17,21,24]
private noncomputable def box219 : List (Fin 29) := [5,7,13,16,17,21,23]
private noncomputable def box220 : List (Fin 29) := [3,7,9,16,17,22,26]
private noncomputable def box221 : List (Fin 29) := [3,8,13,15,17,22,24]
private noncomputable def box222 : List (Fin 29) := [3,7,9,13,17,24,26]
private noncomputable def box223 : List (Fin 29) := [5,8,9,15,18,19,26]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(58,box209),(58,box19),(609,box208),(87,box210),(551,box20),(58,box211),(58,box212),(87,box213),(232,box214),(145,box215),(87,box216),(87,box217),(29,box218),(29,box219),(145,box220),(58,box221),(116,box222),(29,box223)] [] 609
private theorem checked35 : leaf35.checkCount tally 6 376740 mask14 pos14 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos14 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq14 checked35
private noncomputable def box224 : List (Fin 29) := [3,6,9,12,15,19,22]
private noncomputable def pos36 := box224 :: pos34
private noncomputable def neg36 := box224 :: neg7
private noncomputable def mask36 := fullMask 1 box224 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box224 ||| a) eq34
private noncomputable def box225 : List (Fin 29) := [2,6,11,17,18,21,27]
private noncomputable def box226 : List (Fin 29) := [1,5,11,16,23,24,27]
private noncomputable def box227 : List (Fin 29) := [1,5,10,17,22,25,27]
private noncomputable def box228 : List (Fin 29) := [2,5,10,13,20,24,27]
private noncomputable def box229 : List (Fin 29) := [2,7,11,16,20,22,25]
private noncomputable def box230 : List (Fin 29) := [2,7,11,14,20,24,25]
private noncomputable def box231 : List (Fin 29) := [2,5,10,15,18,24,27]
private noncomputable def box232 : List (Fin 29) := [1,7,10,18,21,25,26]
private noncomputable def box233 : List (Fin 29) := [2,7,10,14,18,22,27]
private noncomputable def box234 : List (Fin 29) := [2,4,11,16,21,23,27]
private noncomputable def box235 : List (Fin 29) := [1,7,11,18,19,23,27]
private noncomputable def box236 : List (Fin 29) := [2,5,8,16,21,24,27]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(145,box225),(551,box52),(928,box224),(232,box38),(145,box226),(261,box19),(116,box227),(87,box228),(87,box229),(232,box230),(58,box231),(145,box232),(29,box233),(116,box21),(145,box234),(58,box235),(29,box236)] [] 812
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box237 : List (Fin 29) := [2,3,9,13,19,22,24]
private noncomputable def pos38 := box237 :: pos36
private noncomputable def neg38 := box237 :: neg7
private noncomputable def mask38 := fullMask 1 box237 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box237 ||| a) eq36
private noncomputable def box238 : List (Fin 29) := [1,6,10,18,21,23,27]
private noncomputable def box239 : List (Fin 29) := [6,7,11,13,16,18,27]
private noncomputable def box240 : List (Fin 29) := [5,7,10,11,16,23,26]
private noncomputable def box241 : List (Fin 29) := [4,6,7,16,18,22,27]
private noncomputable def box242 : List (Fin 29) := [1,6,11,15,19,25,27]
private noncomputable def box243 : List (Fin 29) := [1,6,12,16,20,23,27]
private noncomputable def box244 : List (Fin 29) := [5,6,10,15,17,21,25]
private noncomputable def box245 : List (Fin 29) := [1,7,11,17,18,24,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box238),(116,box52),(203,box237),(29,box239),(87,box38),(87,box20),(116,box240),(29,box241),(29,box242),(29,box243),(58,box244),(29,box245)] [] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box246 : List (Fin 29) := [1,4,10,11,16,22,27]
private noncomputable def pos40 := box246 :: pos38
private noncomputable def neg40 := box246 :: neg7
private noncomputable def mask40 := fullMask 1 box246 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box246 ||| a) eq38
private noncomputable def box247 : List (Fin 29) := [3,6,9,12,19,24,26]
private noncomputable def box248 : List (Fin 29) := [2,6,7,15,18,24,28]
private noncomputable def box249 : List (Fin 29) := [2,5,9,13,19,23,28]
private noncomputable def box250 : List (Fin 29) := [2,5,8,14,19,23,28]
private noncomputable def box251 : List (Fin 29) := [2,7,13,16,19,21,25]
private noncomputable def box252 : List (Fin 29) := [5,7,9,15,17,20,25]
private noncomputable def box253 : List (Fin 29) := [3,6,9,14,17,24,26]
private noncomputable def box254 : List (Fin 29) := [3,6,13,17,18,22,24]
private noncomputable def box255 : List (Fin 29) := [3,7,8,14,18,23,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(29,box21),(116,box38),(58,box20),(58,box247),(203,box246),(58,box248),(58,box249),(29,box250),(58,box251),(29,box252),(58,box253),(29,box254),(58,box255)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box256 : List (Fin 29) := [3,7,8,11,16,19,24]
private noncomputable def pos42 := box256 :: pos40
private noncomputable def neg42 := box256 :: neg7
private noncomputable def mask42 := fullMask 1 box256 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box256 ||| a) eq40
private noncomputable def box257 : List (Fin 29) := [2,5,10,15,20,22,27]
private noncomputable def box258 : List (Fin 29) := [2,6,10,12,18,25,27]
private noncomputable def box259 : List (Fin 29) := [4,6,10,14,17,22,25]
private noncomputable def box260 : List (Fin 29) := [2,6,9,16,19,23,26]
private noncomputable def box261 : List (Fin 29) := [2,6,9,15,18,23,27]
private noncomputable def box262 : List (Fin 29) := [1,6,10,14,21,25,27]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(58,box257),(116,box21),(58,box52),(116,box20),(87,box38),(203,box256),(29,box258),(29,box259),(29,box260),(58,box261),(29,box142),(29,box19),(29,box262)] [(29,box77)] 203
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box263 : List (Fin 29) := [1,5,11,15,19,21,24]
private noncomputable def pos44 := box263 :: pos42
private noncomputable def neg44 := box263 :: neg7
private noncomputable def mask44 := fullMask 1 box263 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box263 ||| a) eq42
private noncomputable def box264 : List (Fin 29) := [2,9,10,12,17,23,27]
private noncomputable def box265 : List (Fin 29) := [3,6,9,16,18,23,25]
private noncomputable def box266 : List (Fin 29) := [2,6,9,16,20,22,26]
private noncomputable def box267 : List (Fin 29) := [3,6,10,13,19,23,25]
private noncomputable def box268 : List (Fin 29) := [3,6,8,13,18,25,26]
private noncomputable def box269 : List (Fin 29) := [2,7,10,12,16,23,28]
private noncomputable def box270 : List (Fin 29) := [3,7,9,13,16,22,27]
private noncomputable def box271 : List (Fin 29) := [2,7,10,13,18,22,27]
private noncomputable def box272 : List (Fin 29) := [2,7,9,14,18,22,27]
private noncomputable def box273 : List (Fin 29) := [4,7,10,12,17,23,25]
private noncomputable def box274 : List (Fin 29) := [3,6,8,12,17,25,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(58,box20),(116,box52),(29,box264),(29,box265),(58,box266),(203,box263),(58,box267),(29,box268),(29,box269),(58,box270),(58,box271),(29,box272),(29,box273),(29,box38),(29,box274)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box275 : List (Fin 29) := [1,6,9,10,17,24,27]
private noncomputable def pos46 := box275 :: pos44
private noncomputable def neg46 := box275 :: neg7
private noncomputable def mask46 := fullMask 1 box275 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box275 ||| a) eq44
private noncomputable def box276 : List (Fin 29) := [2,6,11,15,19,21,26]
private noncomputable def box277 : List (Fin 29) := [2,6,10,15,19,22,26]
private noncomputable def box278 : List (Fin 29) := [3,5,13,16,17,22,25]
private noncomputable def box279 : List (Fin 29) := [3,5,8,13,19,25,26]
private noncomputable def box280 : List (Fin 29) := [2,5,9,16,20,23,26]
private noncomputable def box281 : List (Fin 29) := [3,8,11,15,20,21,23]
private noncomputable def box282 : List (Fin 29) := [3,5,8,16,22,23,25]
private noncomputable def box283 : List (Fin 29) := [3,7,11,13,16,21,26]
private noncomputable def box284 : List (Fin 29) := [3,5,8,13,16,23,28]
private noncomputable def box285 : List (Fin 29) := [2,5,11,13,21,23,26]
private noncomputable def box286 : List (Fin 29) := [5,8,11,14,17,19,23]
private noncomputable def box287 : List (Fin 29) := [2,8,12,15,19,22,24]
private noncomputable def box288 : List (Fin 29) := [3,5,7,15,18,23,27]
private noncomputable def box289 : List (Fin 29) := [2,7,11,14,19,22,25]
private noncomputable def box290 : List (Fin 29) := [2,7,10,13,18,23,26]
private noncomputable def box291 : List (Fin 29) := [1,8,12,16,19,22,26]
private noncomputable def box292 : List (Fin 29) := [4,7,8,13,16,22,26]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(29,box52),(493,box38),(2639,box20),(464,box276),(87,box277),(2465,box275),(116,box278),(203,box279),(377,box280),(29,box281),(1073,box282),(870,box283),(174,box284),(290,box285),(232,box286),(377,box287),(377,box288),(957,box289),(290,box290),(58,box291),(174,box292)] [] 2842
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box293 : List (Fin 29) := [2,6,8,11,17,22,27]
private noncomputable def pos48 := box293 :: pos46
private noncomputable def neg48 := box293 :: neg7
private noncomputable def mask48 := fullMask 1 box293 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box293 ||| a) eq46
private noncomputable def box294 : List (Fin 29) := [1,5,10,15,19,23,28]
private noncomputable def box295 : List (Fin 29) := [1,5,10,13,21,23,28]
private noncomputable def box296 : List (Fin 29) := [3,7,9,12,17,22,26]
private noncomputable def box297 : List (Fin 29) := [3,7,9,13,16,22,26]
private noncomputable def box298 : List (Fin 29) := [4,6,9,15,16,21,25]
private noncomputable def box299 : List (Fin 29) := [3,5,10,13,19,23,25]
private noncomputable def box300 : List (Fin 29) := [1,7,13,16,19,24,25]
private noncomputable def box301 : List (Fin 29) := [2,7,9,15,19,21,26]
private noncomputable def box302 : List (Fin 29) := [3,8,10,15,17,21,24]
private noncomputable def box303 : List (Fin 29) := [3,9,10,14,17,21,24]
private noncomputable def box304 : List (Fin 29) := [4,7,10,14,16,21,24]
private noncomputable def box305 : List (Fin 29) := [3,7,9,15,16,23,25]
private noncomputable def box306 : List (Fin 29) := [1,7,10,15,19,23,27]
private noncomputable def box307 : List (Fin 29) := [1,5,11,16,21,24,26]
private noncomputable def box308 : List (Fin 29) := [1,4,13,15,21,24,27]
private noncomputable def box309 : List (Fin 29) := [3,5,9,13,18,23,26]
private noncomputable def box310 : List (Fin 29) := [1,9,10,16,18,24,26]
private noncomputable def box311 : List (Fin 29) := [3,6,9,14,16,23,26]
private noncomputable def box312 : List (Fin 29) := [1,6,9,17,22,24,26]
private noncomputable def box313 : List (Fin 29) := [1,7,9,17,20,24,26]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(493,box294),(87,box295),(116,box52),(1218,box19),(1508,box38),(5916,box293),(116,box296),(957,box297),(5800,box20),(319,box298),(3335,box299),(928,box300),(1798,box301),(174,box302),(261,box303),(783,box304),(1624,box305),(1102,box306),(2088,box307),(696,box308),(493,box309),(261,box310),(754,box311),(725,box312),(406,box313)] [] 7714
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box314 : List (Fin 29) := [1,8,12,14,17,22,26]
private noncomputable def box315 : List (Fin 29) := [1,8,11,16,20,23,24]
private noncomputable def box316 : List (Fin 29) := [1,5,8,15,21,24,27]
private noncomputable def box317 : List (Fin 29) := [2,7,11,14,18,19,26]
private noncomputable def box318 : List (Fin 29) := [5,6,9,13,18,20,23]
private noncomputable def box319 : List (Fin 29) := [4,6,12,13,16,20,23]
private noncomputable def box320 : List (Fin 29) := [4,6,10,12,18,22,23]
private noncomputable def box321 : List (Fin 29) := [1,2,10,17,20,25,28]
private noncomputable def box322 : List (Fin 29) := [2,3,10,17,20,24,26]
private noncomputable def box323 : List (Fin 29) := [3,7,10,13,16,20,25]
private noncomputable def box324 : List (Fin 29) := [3,9,11,14,16,21,22]
private noncomputable def box325 : List (Fin 29) := [3,7,11,13,16,21,24]
private noncomputable def box326 : List (Fin 29) := [3,7,9,12,16,22,26]
private noncomputable def box327 : List (Fin 29) := [1,3,7,16,22,24,28]
private noncomputable def box328 : List (Fin 29) := [5,6,11,12,15,19,25]
private noncomputable def box329 : List (Fin 29) := [5,6,9,12,17,19,25]
private noncomputable def box330 : List (Fin 29) := [1,6,11,17,19,23,25]
private noncomputable def box331 : List (Fin 29) := [1,3,11,17,19,25,27]
private noncomputable def box332 : List (Fin 29) := [2,6,9,16,19,22,25]
private noncomputable def box333 : List (Fin 29) := [2,5,9,13,19,23,27]
private noncomputable def box334 : List (Fin 29) := [1,3,10,15,22,25,27]
private noncomputable def box335 : List (Fin 29) := [2,6,10,15,17,20,27]
private noncomputable def box336 : List (Fin 29) := [2,6,9,15,18,22,26]
private noncomputable def box337 : List (Fin 29) := [3,6,10,13,15,20,27]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(29,box314),(116,box315),(696,box316),(696,box317),(232,box318),(174,box319),(783,box320),(1073,box52),(203,box321),(29,box322),(667,box38),(261,box323),(232,box324),(435,box325),(174,box326),(464,box327),(174,box328),(29,box329),(116,box330),(261,box331),(174,box332),(609,box333),(145,box334),(290,box335),(29,box336),(29,box337),(290,box19)] [] 2030
private theorem checked50 : leaf50.checkCount tally 6 376740 mask48 pos48 neg7 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq48 checked50
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg7 := SignCertificate.splitExcludes box293 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg7 := SignCertificate.splitExcludes box275 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg7 := SignCertificate.splitExcludes box263 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg7 := SignCertificate.splitExcludes box256 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg7 := SignCertificate.splitExcludes box246 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg7 := SignCertificate.splitExcludes box237 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg7 := SignCertificate.splitExcludes box224 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos14 neg7 := SignCertificate.splitExcludes box208 (by decide) ok36 ok35
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg7 := SignCertificate.splitExcludes box77 (by decide) ok34 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box67 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box59 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box53 (by decide) ok10 ok9
private noncomputable def box338 : List (Fin 29) := [1,3,11,15,17,21,23]
private noncomputable def pos51 := box338 :: pos7
private noncomputable def neg51 := box338 :: neg2
private noncomputable def mask51 := fullMask 1 box338 ||| mask7
private theorem eq51 : fullUnion 1 pos51 = mask51 := congrArg (fun a => fullMask 1 box338 ||| a) eq7
private noncomputable def box339 : List (Fin 29) := [2,7,9,16,19,25,26]
private noncomputable def box340 : List (Fin 29) := [2,7,9,13,19,25,27]
private noncomputable def box341 : List (Fin 29) := [4,6,9,10,18,25,28]
private noncomputable def box342 : List (Fin 29) := [5,8,9,10,18,26,27]
private noncomputable def box343 : List (Fin 29) := [4,7,9,10,22,24,27]
private noncomputable def box344 : List (Fin 29) := [5,6,8,14,16,25,27]
private noncomputable def box345 : List (Fin 29) := [4,7,8,14,20,22,26]
private noncomputable def box346 : List (Fin 29) := [5,6,8,12,20,25,26]
private noncomputable def box347 : List (Fin 29) := [5,6,10,13,19,22,25]
private noncomputable def box348 : List (Fin 29) := [5,8,10,12,16,20,27]
private noncomputable def box349 : List (Fin 29) := [4,7,10,14,16,22,26]
private noncomputable def box350 : List (Fin 29) := [6,8,9,12,16,21,27]
private noncomputable def box351 : List (Fin 29) := [2,6,9,14,20,24,27]
private noncomputable def box352 : List (Fin 29) := [2,6,8,16,19,26,27]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(377,box339),(609,box340),(609,box20),(58,box341),(2146,box338),(29,box342),(58,box38),(116,box343),(1160,box19),(116,box344),(493,box345),(406,box346),(203,box347),(29,box348),(232,box349),(406,box350),(232,box351),(290,box352)] [] 1827
private theorem checked52 : leaf52.checkCount tally 6 376740 mask7 pos7 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos7 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq7 checked52
private noncomputable def box353 : List (Fin 29) := [3,5,7,9,15,22,25]
private noncomputable def pos53 := box353 :: pos51
private noncomputable def neg53 := box353 :: neg2
private noncomputable def mask53 := fullMask 1 box353 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box353 ||| a) eq51
private noncomputable def box354 : List (Fin 29) := [2,9,10,13,17,24,27]
private noncomputable def box355 : List (Fin 29) := [2,8,11,16,17,23,26]
private noncomputable def box356 : List (Fin 29) := [1,6,12,17,19,24,27]
private noncomputable def box357 : List (Fin 29) := [2,9,11,13,19,21,27]
private noncomputable def box358 : List (Fin 29) := [1,8,11,14,21,24,27]
private noncomputable def box359 : List (Fin 29) := [1,6,10,19,21,24,27]
private noncomputable def box360 : List (Fin 29) := [1,8,11,16,21,24,26]
private noncomputable def box361 : List (Fin 29) := [2,8,10,15,19,21,27]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(203,box20),(232,box353),(29,box354),(116,box355),(58,box356),(29,box357),(29,box358),(29,box359),(29,box360),(29,box19),(58,box21),(29,box361)] [(29,box52)] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box362 : List (Fin 29) := [1,5,8,10,15,24,27]
private noncomputable def pos55 := box362 :: pos53
private noncomputable def neg55 := box362 :: neg2
private noncomputable def mask55 := fullMask 1 box362 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box362 ||| a) eq53
private noncomputable def box363 : List (Fin 29) := [2,6,11,17,20,23,25]
private noncomputable def box364 : List (Fin 29) := [2,6,11,16,18,23,26]
private noncomputable def box365 : List (Fin 29) := [3,7,9,13,21,22,26]
private noncomputable def box366 : List (Fin 29) := [4,7,9,13,19,23,25]
private noncomputable def box367 : List (Fin 29) := [3,8,9,13,19,22,26]
private noncomputable def box368 : List (Fin 29) := [3,7,13,15,17,21,25]
private noncomputable def box369 : List (Fin 29) := [3,8,13,16,19,22,23]
private noncomputable def box370 : List (Fin 29) := [2,6,9,15,17,23,28]
private noncomputable def box371 : List (Fin 29) := [2,6,14,17,19,22,25]
private noncomputable def box372 : List (Fin 29) := [3,7,9,16,19,21,26]
private noncomputable def box373 : List (Fin 29) := [2,7,11,16,19,23,25]
private noncomputable def box374 : List (Fin 29) := [3,6,9,17,19,24,25]
private noncomputable def box375 : List (Fin 29) := [3,8,9,16,19,22,25]
private noncomputable def box376 : List (Fin 29) := [3,7,11,13,17,22,26]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(435,box363),(406,box364),(1421,box362),(1363,box20),(377,box365),(203,box366),(29,box367),(29,box368),(116,box369),(203,box370),(203,box38),(319,box371),(232,box372),(58,box373),(58,box374),(58,box375),(522,box376)] [(145,box52)] 1421
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box377 : List (Fin 29) := [1,3,5,9,14,27,28]
private noncomputable def pos57 := box377 :: pos55
private noncomputable def neg57 := box377 :: neg2
private noncomputable def mask57 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,12,16,23,27] [2,4,6,14,16,19,26] [2,7,9,11,15,17,24] [0,4,8,14,17,26,28] [1,3,11,15,17,21,23] [3,5,7,9,15,22,25] [1,5,8,10,15,24,27] [1,3,5,9,14,27,28]
private theorem cached57 : fullMask 1 box377 ||| mask55 = mask57 := by decide +kernel
private theorem eq57 : fullUnion 1 pos57 = mask57 := (congrArg (fun a => fullMask 1 box377 ||| a) eq55).trans cached57
private noncomputable def box378 : List (Fin 29) := [4,7,11,17,18,19,25]
private noncomputable def box379 : List (Fin 29) := [2,6,10,16,19,23,26]
private noncomputable def box380 : List (Fin 29) := [2,6,11,16,19,22,26]
private noncomputable def box381 : List (Fin 29) := [2,8,13,17,18,23,24]
private noncomputable def box382 : List (Fin 29) := [4,8,11,13,17,19,26]
private noncomputable def box383 : List (Fin 29) := [4,6,10,13,18,21,26]
private noncomputable def box384 : List (Fin 29) := [4,7,11,14,17,22,24]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(29,box20),(29,box378),(203,box377),(116,box379),(29,box380),(174,box38),(29,box19),(58,box381),(29,box382),(58,box383),(116,box384),(29,box21)] [(58,box52)] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box385 : List (Fin 29) := [1,2,4,16,19,23,28]
private noncomputable def pos59 := box385 :: pos57
private noncomputable def neg59 := box385 :: neg2
private noncomputable def mask59 := fullMask 1 box385 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box385 ||| a) eq57
private noncomputable def box386 : List (Fin 29) := [3,9,11,13,14,24,27]
private noncomputable def box387 : List (Fin 29) := [5,7,9,11,18,21,27]
private noncomputable def box388 : List (Fin 29) := [3,7,10,13,17,22,26]
private noncomputable def box389 : List (Fin 29) := [5,6,9,11,19,22,27]
private noncomputable def box390 : List (Fin 29) := [3,6,10,13,17,24,26]
private noncomputable def box391 : List (Fin 29) := [2,6,11,14,18,22,27]
private noncomputable def box392 : List (Fin 29) := [5,7,9,14,18,22,24]
private noncomputable def box393 : List (Fin 29) := [5,7,11,13,17,18,27]
private noncomputable def box394 : List (Fin 29) := [6,8,11,13,15,19,26]
private noncomputable def box395 : List (Fin 29) := [6,9,10,14,15,19,26]
private noncomputable def box396 : List (Fin 29) := [3,7,9,14,17,23,26]
private noncomputable def box397 : List (Fin 29) := [4,6,9,14,17,22,26]
private noncomputable def box398 : List (Fin 29) := [3,7,11,14,15,22,27]
private noncomputable def box399 : List (Fin 29) := [5,7,9,13,15,21,27]
private noncomputable def box400 : List (Fin 29) := [5,8,11,14,15,18,27]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(812,box385),(87,box386),(812,box38),(29,box387),(319,box388),(174,box389),(203,box390),(261,box391),(116,box392),(87,box393),(58,box394),(29,box395),(145,box396),(58,box397),(261,box19),(58,box398),(58,box399),(58,box400)] [(261,box0)] 812
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box401 : List (Fin 29) := [3,4,9,14,15,19,22]
private noncomputable def pos61 := box401 :: pos59
private noncomputable def neg61 := box401 :: neg2
private noncomputable def mask61 := fullMask 1 box401 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box401 ||| a) eq59
private noncomputable def box402 : List (Fin 29) := [2,6,7,17,20,25,27]
private noncomputable def box403 : List (Fin 29) := [2,7,11,13,18,22,27]
private noncomputable def box404 : List (Fin 29) := [1,8,11,16,20,23,26]
private noncomputable def box405 : List (Fin 29) := [2,6,8,11,21,25,28]
private noncomputable def box406 : List (Fin 29) := [1,6,12,17,21,23,26]
private noncomputable def box407 : List (Fin 29) := [2,7,8,12,21,26,27]
private noncomputable def box408 : List (Fin 29) := [2,7,11,12,17,25,27]
private noncomputable def box409 : List (Fin 29) := [1,7,11,16,20,24,26]
private noncomputable def box410 : List (Fin 29) := [5,6,8,12,17,23,27]
private noncomputable def box411 : List (Fin 29) := [2,6,10,16,17,23,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(58,box402),(203,box401),(29,box403),(58,box404),(174,box19),(58,box38),(29,box405),(58,box406),(29,box407),(29,box408),(58,box409),(29,box410),(29,box411)] [] 203
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box412 : List (Fin 29) := [3,6,8,11,15,17,26]
private noncomputable def pos63 := box412 :: pos61
private noncomputable def neg63 := box412 :: neg2
private noncomputable def mask63 := fullMask 1 box412 ||| mask61
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box412 ||| a) eq61
private noncomputable def box413 : List (Fin 29) := [2,4,9,18,22,23,27]
private noncomputable def box414 : List (Fin 29) := [1,5,10,15,24,25,27]
private noncomputable def box415 : List (Fin 29) := [1,5,10,19,21,24,27]
private noncomputable def box416 : List (Fin 29) := [2,7,9,13,19,23,27]
private noncomputable def box417 : List (Fin 29) := [2,6,9,19,22,23,25]
private noncomputable def box418 : List (Fin 29) := [1,7,10,16,22,24,26]
private noncomputable def box419 : List (Fin 29) := [2,7,9,17,21,23,25]
private noncomputable def box420 : List (Fin 29) := [2,5,9,14,22,23,27]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(232,box20),(232,box412),(29,box413),(58,box414),(58,box19),(29,box415),(29,box416),(58,box38),(29,box417),(58,box418),(58,box419),(58,box420)] [(87,box52)] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box421 : List (Fin 29) := [3,5,7,9,17,19,27]
private noncomputable def pos65 := box421 :: pos63
private noncomputable def neg65 := box421 :: neg2
private noncomputable def mask65 := fullMask 1 box421 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box421 ||| a) eq63
private noncomputable def box422 : List (Fin 29) := [2,4,10,16,22,24,26]
private noncomputable def box423 : List (Fin 29) := [2,9,11,15,16,22,26]
private noncomputable def box424 : List (Fin 29) := [2,6,10,14,22,24,25]
private noncomputable def box425 : List (Fin 29) := [4,6,13,15,16,23,24]
private noncomputable def box426 : List (Fin 29) := [1,7,11,15,22,23,26]
private noncomputable def box427 : List (Fin 29) := [1,8,10,16,21,23,26]
private noncomputable def box428 : List (Fin 29) := [1,10,11,16,20,23,25]
private noncomputable def box429 : List (Fin 29) := [2,5,11,16,21,23,25]
private noncomputable def box430 : List (Fin 29) := [2,8,11,13,20,22,25]
private noncomputable def box431 : List (Fin 29) := [2,7,11,13,20,23,25]
private noncomputable def box432 : List (Fin 29) := [2,8,11,14,16,24,26]
private noncomputable def box433 : List (Fin 29) := [1,6,13,14,22,24,26]
private noncomputable def box434 : List (Fin 29) := [2,10,13,14,16,23,25]
private noncomputable def box435 : List (Fin 29) := [2,6,11,13,17,23,27]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(1421,box421),(522,box19),(899,box20),(667,box38),(319,box422),(174,box423),(174,box424),(203,box425),(551,box426),(174,box427),(87,box428),(232,box429),(87,box430),(29,box431),(87,box432),(116,box433),(145,box434),(174,box435)] [(174,box7)] 1421
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box436 : List (Fin 29) := [1,7,11,14,16,21,23]
private noncomputable def pos67 := box436 :: pos65
private noncomputable def neg67 := box436 :: neg2
private noncomputable def mask67 := fullMask 1 box436 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box436 ||| a) eq65
private noncomputable def box437 : List (Fin 29) := [3,4,9,17,20,24,26]
private noncomputable def box438 : List (Fin 29) := [3,8,9,10,20,25,27]
private noncomputable def box439 : List (Fin 29) := [3,6,9,12,19,22,27]
private noncomputable def box440 : List (Fin 29) := [3,5,9,13,19,25,26]
private noncomputable def box441 : List (Fin 29) := [3,5,8,15,19,25,26]
private noncomputable def box442 : List (Fin 29) := [3,6,8,13,17,25,27]
private noncomputable def box443 : List (Fin 29) := [2,4,8,15,22,25,27]
private noncomputable def box444 : List (Fin 29) := [2,5,10,16,20,22,26]
private noncomputable def box445 : List (Fin 29) := [2,6,10,15,19,24,25]
private noncomputable def box446 : List (Fin 29) := [2,6,8,15,20,25,26]
private noncomputable def box447 : List (Fin 29) := [3,8,10,12,17,22,26]
private noncomputable def box448 : List (Fin 29) := [4,8,9,13,17,21,25]
private noncomputable def box449 : List (Fin 29) := [4,7,9,12,17,22,26]
private noncomputable def box450 : List (Fin 29) := [2,6,9,15,17,24,27]
private noncomputable def box451 : List (Fin 29) := [2,6,8,13,20,24,27]
private noncomputable def box452 : List (Fin 29) := [2,6,8,18,19,24,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(1334,box19),(2436,box436),(1102,box20),(261,box437),(58,box438),(841,box439),(377,box440),(174,box441),(435,box442),(319,box133),(406,box443),(551,box444),(203,box445),(319,box446),(290,box447),(145,box448),(203,box449),(232,box450),(145,box451),(261,box452)] [] 2436
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box453 : List (Fin 29) := [3,6,10,11,13,22,24]
private noncomputable def pos69 := box453 :: pos67
private noncomputable def neg69 := box453 :: neg2
private noncomputable def mask69 := fullMask 1 box453 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box453 ||| a) eq67
private noncomputable def box454 : List (Fin 29) := [1,5,13,17,19,24,26]
private noncomputable def box455 : List (Fin 29) := [1,5,14,17,21,22,26]
private noncomputable def box456 : List (Fin 29) := [2,7,8,16,19,23,26]
private noncomputable def box457 : List (Fin 29) := [2,6,8,16,19,22,27]
private noncomputable def box458 : List (Fin 29) := [1,7,9,15,19,25,27]
private noncomputable def box459 : List (Fin 29) := [4,5,9,14,17,23,26]
private noncomputable def box460 : List (Fin 29) := [2,5,8,13,21,24,27]
private noncomputable def box461 : List (Fin 29) := [2,7,10,15,17,21,27]
private noncomputable def box462 : List (Fin 29) := [2,5,9,15,18,21,28]
private noncomputable def box463 : List (Fin 29) := [2,5,11,17,19,21,26]
private noncomputable def box464 : List (Fin 29) := [3,8,9,14,17,21,26]
private noncomputable def box465 : List (Fin 29) := [2,8,9,16,19,21,26]
private noncomputable def box466 : List (Fin 29) := [2,5,9,16,18,25,26]
private noncomputable def box467 : List (Fin 29) := [1,5,8,16,23,25,27]
private noncomputable def box468 : List (Fin 29) := [2,5,14,17,19,21,25]
private noncomputable def box469 : List (Fin 29) := [3,5,9,16,17,22,27]
private noncomputable def box470 : List (Fin 29) := [2,7,9,16,17,22,27]
private noncomputable def box471 : List (Fin 29) := [4,6,9,16,17,21,25]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(580,box454),(1392,box455),(5597,box453),(899,box38),(2262,box456),(29,box457),(2233,box458),(232,box459),(5394,box20),(116,box460),(841,box461),(899,box462),(551,box463),(667,box464),(232,box465),(377,box466),(2088,box467),(29,box468),(29,box469),(957,box470),(667,box471)] [] 6293
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box472 : List (Fin 29) := [1,3,11,15,19,23,26]
private noncomputable def pos71 := box472 :: pos69
private noncomputable def neg71 := box472 :: neg2
private noncomputable def mask71 := fullMask 1 box472 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box472 ||| a) eq69
private noncomputable def box473 : List (Fin 29) := [1,5,13,16,22,24,25]
private noncomputable def box474 : List (Fin 29) := [5,7,9,11,19,22,25]
private noncomputable def box475 : List (Fin 29) := [2,7,9,14,18,21,27]
private noncomputable def box476 : List (Fin 29) := [2,8,9,14,17,22,27]
private noncomputable def box477 : List (Fin 29) := [2,7,9,13,17,23,27]
private noncomputable def box478 : List (Fin 29) := [4,6,8,13,18,24,25]
private noncomputable def box479 : List (Fin 29) := [5,6,8,16,17,22,25]
private noncomputable def box480 : List (Fin 29) := [2,6,9,14,16,22,28]
private noncomputable def box481 : List (Fin 29) := [1,4,7,16,22,25,28]
private noncomputable def box482 : List (Fin 29) := [4,6,9,13,16,21,27]
private noncomputable def box483 : List (Fin 29) := [5,7,9,14,16,20,25]
private noncomputable def box484 : List (Fin 29) := [2,6,10,15,20,22,25]
private noncomputable def box485 : List (Fin 29) := [2,6,8,14,20,22,27]
private noncomputable def box486 : List (Fin 29) := [3,5,10,13,17,22,27]
private noncomputable def box487 : List (Fin 29) := [2,6,10,12,19,22,27]
private noncomputable def box488 : List (Fin 29) := [2,6,8,16,21,22,26]
private noncomputable def box489 : List (Fin 29) := [4,7,9,11,16,25,26]
private noncomputable def box490 : List (Fin 29) := [2,4,9,12,22,25,27]
private noncomputable def box491 : List (Fin 29) := [4,7,10,12,17,21,25]
private noncomputable def box492 : List (Fin 29) := [4,7,9,16,17,21,24]
private noncomputable def box493 : List (Fin 29) := [2,5,8,12,18,24,28]
private noncomputable def box494 : List (Fin 29) := [6,8,9,12,17,21,24]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(1943,box473),(66352,box19),(30015,box20),(26651,box38),(3161,box474),(14239,box475),(4379,box476),(23635,box477),(117131,box472),(1479,box478),(20242,box479),(11774,box480),(3944,box481),(23722,box482),(14500,box483),(3741,box484),(48111,box485),(5887,box486),(2726,box487),(3161,box488),(2726,box489),(319,box490),(44312,box491),(16501,box492),(10933,box493),(8062,box494)] [] 123018
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box495 : List (Fin 29) := [1,7,11,16,19,23,24]
private noncomputable def pos73 := box495 :: pos71
private noncomputable def neg73 := box495 :: neg2
private noncomputable def mask73 : Nat := unionDigits% 29 1 1 mask57 [1,2,4,16,19,23,28] [3,4,9,14,15,19,22] [3,6,8,11,15,17,26] [3,5,7,9,17,19,27] [1,7,11,14,16,21,23] [3,6,10,11,13,22,24] [1,3,11,15,19,23,26] [1,7,11,16,19,23,24]
private theorem cached73 : fullMask 1 box495 ||| mask71 = mask73 := by decide +kernel
private theorem eq73 : fullUnion 1 pos73 = mask73 := (congrArg (fun a => fullMask 1 box495 ||| a) eq71).trans cached73
private noncomputable def box496 : List (Fin 29) := [2,8,10,12,17,21,27]
private noncomputable def box497 : List (Fin 29) := [3,8,10,13,17,21,24]
private noncomputable def box498 : List (Fin 29) := [3,8,10,13,15,21,26]
private noncomputable def box499 : List (Fin 29) := [2,6,9,12,19,22,27]
private noncomputable def box500 : List (Fin 29) := [2,5,10,15,21,22,25]
private noncomputable def box501 : List (Fin 29) := [3,6,8,11,16,23,28]
private noncomputable def box502 : List (Fin 29) := [3,5,9,11,19,23,27]
private noncomputable def box503 : List (Fin 29) := [3,7,9,11,18,23,26]
private noncomputable def box504 : List (Fin 29) := [1,4,9,15,22,25,27]
private noncomputable def box505 : List (Fin 29) := [3,7,10,13,16,22,25]
private noncomputable def box506 : List (Fin 29) := [3,7,9,13,17,22,25]
private noncomputable def box507 : List (Fin 29) := [2,5,9,13,17,24,27]
private noncomputable def box508 : List (Fin 29) := [3,6,8,11,19,25,26]
private noncomputable def box509 : List (Fin 29) := [2,6,9,11,20,23,27]
private noncomputable def box510 : List (Fin 29) := [2,5,8,15,20,23,26]
private noncomputable def box511 : List (Fin 29) := [3,6,8,15,16,22,27]
private noncomputable def box512 : List (Fin 29) := [3,7,10,12,17,21,26]
private noncomputable def box513 : List (Fin 29) := [2,5,10,14,19,22,26]
private noncomputable def box514 : List (Fin 29) := [2,6,9,16,17,21,27]
private noncomputable def box515 : List (Fin 29) := [2,6,10,15,17,22,26]
private noncomputable def box516 : List (Fin 29) := [1,5,8,15,21,25,27]
private noncomputable def box517 : List (Fin 29) := [1,6,10,16,21,23,26]
private noncomputable def box518 : List (Fin 29) := [4,6,9,11,17,22,26]
private noncomputable def box519 : List (Fin 29) := [4,6,8,14,16,21,26]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(5568,box19),(29290,box20),(20619,box495),(2349,box496),(493,box497),(6931,box498),(2987,box499),(4756,box500),(261,box501),(4118,box502),(261,box503),(812,box504),(609,box505),(13398,box506),(8120,box507),(6206,box508),(261,box38),(3277,box509),(2291,box510),(2610,box511),(232,box512),(1189,box513),(1769,box514),(8381,box515),(9077,box516),(4611,box517),(377,box518),(4640,box519)] [] 35119
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box520 : List (Fin 29) := [1,6,10,16,19,21,27]
private noncomputable def box521 : List (Fin 29) := [1,6,10,14,18,23,27]
private noncomputable def box522 : List (Fin 29) := [1,6,10,12,20,25,26]
private noncomputable def box523 : List (Fin 29) := [1,8,11,14,16,24,26]
private noncomputable def box524 : List (Fin 29) := [2,5,11,13,15,24,26]
private noncomputable def box525 : List (Fin 29) := [4,5,8,9,15,22,28]
private noncomputable def box526 : List (Fin 29) := [2,4,7,8,20,26,28]
private noncomputable def box527 : List (Fin 29) := [2,4,7,9,22,26,27]
private noncomputable def box528 : List (Fin 29) := [3,5,7,9,19,22,28]
private noncomputable def box529 : List (Fin 29) := [3,7,8,14,18,22,23]
private noncomputable def box530 : List (Fin 29) := [3,7,8,16,17,20,24]
private noncomputable def box531 : List (Fin 29) := [3,6,11,12,16,23,24]
private noncomputable def box532 : List (Fin 29) := [2,8,10,12,15,23,25]
private noncomputable def box533 : List (Fin 29) := [0,2,15,17,24,25,27]
private noncomputable def box534 : List (Fin 29) := [4,9,11,13,14,19,21]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(319,box520),(406,box521),(87,box522),(145,box523),(580,box524),(174,box525),(29,box526),(174,box527),(261,box528),(406,box529),(145,box530),(203,box531),(116,box532),(116,box533),(406,box38),(87,box534),(551,box20)] [] 1015
private theorem checked75 : leaf75.checkCount tally 6 376740 mask73 pos73 neg2 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq73 checked75
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg2 := SignCertificate.splitExcludes box495 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg2 := SignCertificate.splitExcludes box472 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg2 := SignCertificate.splitExcludes box453 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg2 := SignCertificate.splitExcludes box436 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg2 := SignCertificate.splitExcludes box421 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg2 := SignCertificate.splitExcludes box412 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg2 := SignCertificate.splitExcludes box401 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg2 := SignCertificate.splitExcludes box385 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg2 := SignCertificate.splitExcludes box377 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg2 := SignCertificate.splitExcludes box362 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg2 := SignCertificate.splitExcludes box353 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos7 neg2 := SignCertificate.splitExcludes box338 (by decide) ok53 ok52
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg2 := SignCertificate.splitExcludes box52 (by decide) ok51 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg2 := SignCertificate.splitExcludes box45 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos0 neg2 := SignCertificate.splitExcludes box39 (by decide) ok5 ok4
private noncomputable def box535 : List (Fin 29) := [1,3,6,17,19,22,24]
private noncomputable def pos76 := box535 :: pos2
private noncomputable def neg76 := box535 :: seedNeg
private noncomputable def mask76 := fullMask 1 box535 ||| mask2
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box535 ||| a) eq2
private noncomputable def box536 : List (Fin 29) := [2,7,9,15,20,24,26]
private noncomputable def box537 : List (Fin 29) := [2,7,9,14,20,23,27]
private noncomputable def box538 : List (Fin 29) := [5,7,10,13,16,20,27]
private noncomputable def box539 : List (Fin 29) := [4,8,9,13,16,21,27]
private noncomputable def box540 : List (Fin 29) := [2,8,11,13,16,25,27]
private noncomputable def box541 : List (Fin 29) := [7,8,10,11,15,23,27]
private noncomputable def box542 : List (Fin 29) := [5,9,10,11,16,25,26]
private noncomputable def box543 : List (Fin 29) := [4,8,10,13,16,21,26]
private noncomputable def box544 : List (Fin 29) := [5,9,10,13,15,21,26]
private noncomputable def box545 : List (Fin 29) := [5,7,9,12,16,22,27]
private noncomputable def box546 : List (Fin 29) := [5,8,9,15,16,23,25]
private noncomputable def box547 : List (Fin 29) := [5,8,9,14,16,21,26]
private noncomputable def box548 : List (Fin 29) := [5,8,11,12,15,23,26]
private noncomputable def box549 : List (Fin 29) := [2,7,11,15,19,22,26]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(145,box536),(290,box537),(812,box20),(1073,box535),(58,box538),(29,box539),(348,box540),(203,box19),(203,box541),(174,box542),(203,box543),(174,box544),(87,box545),(87,box546),(29,box547),(116,box548),(174,box549)] [] 1015
private theorem checked77 : leaf77.checkCount tally 6 376740 mask2 pos2 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos2 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq2 checked77
private noncomputable def box550 : List (Fin 29) := [0,5,8,11,21,25,28]
private noncomputable def pos78 := box550 :: pos76
private noncomputable def neg78 := box550 :: seedNeg
private noncomputable def mask78 := fullMask 1 box550 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box550 ||| a) eq76
private noncomputable def box551 : List (Fin 29) := [1,4,12,14,16,20,24]
private noncomputable def pos79 := box551 :: pos76
private noncomputable def neg79 := box551 :: neg78
private noncomputable def mask79 := fullMask 1 box551 ||| mask76
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box551 ||| a) eq76
private noncomputable def box552 : List (Fin 29) := [5,6,9,11,16,23,28]
private noncomputable def box553 : List (Fin 29) := [5,7,9,15,17,19,27]
private noncomputable def box554 : List (Fin 29) := [3,9,10,13,18,23,25]
private noncomputable def box555 : List (Fin 29) := [3,8,10,13,17,22,26]
private noncomputable def box556 : List (Fin 29) := [3,7,10,14,17,22,26]
private noncomputable def box557 : List (Fin 29) := [3,6,9,15,18,23,26]
private noncomputable def box558 : List (Fin 29) := [3,6,9,13,19,22,27]
private noncomputable def box559 : List (Fin 29) := [2,6,10,18,19,23,26]
private noncomputable def box560 : List (Fin 29) := [2,8,11,13,17,23,27]
private noncomputable def box561 : List (Fin 29) := [2,7,11,15,18,23,26]
private noncomputable def box562 : List (Fin 29) := [2,7,10,15,18,22,27]
private noncomputable def box563 : List (Fin 29) := [2,7,11,13,18,23,27]
private noncomputable def box564 : List (Fin 29) := [2,7,9,16,18,23,27]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(145,box20),(29,box552),(1972,box551),(1421,box550),(232,box553),(116,box554),(348,box555),(406,box556),(261,box557),(696,box558),(435,box559),(116,box21),(145,box19),(58,box560),(261,box561),(377,box562),(58,box563),(493,box564)] [] 1827
private theorem checked80 : leaf80.checkCount tally 6 376740 mask76 pos76 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos76 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq76 checked80
private noncomputable def box565 : List (Fin 29) := [1,6,9,10,13,21,27]
private noncomputable def pos81 := box565 :: pos79
private noncomputable def neg81 := box565 :: neg78
private noncomputable def mask81 := fullMask 1 box565 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box565 ||| a) eq79
private noncomputable def box566 : List (Fin 29) := [2,5,11,17,19,24,26]
private noncomputable def box567 : List (Fin 29) := [3,5,12,15,20,23,25]
private noncomputable def box568 : List (Fin 29) := [3,8,13,15,16,22,25]
private noncomputable def box569 : List (Fin 29) := [3,7,8,16,23,24,25]
private noncomputable def box570 : List (Fin 29) := [3,7,11,15,17,22,25]
private noncomputable def box571 : List (Fin 29) := [2,8,15,17,19,23,24]
private noncomputable def box572 : List (Fin 29) := [4,5,8,15,19,25,26]
private noncomputable def box573 : List (Fin 29) := [5,7,8,16,18,23,25]
private noncomputable def box574 : List (Fin 29) := [3,7,8,15,19,23,26]
private noncomputable def box575 : List (Fin 29) := [2,5,12,15,22,23,26]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(377,box20),(493,box565),(174,box566),(29,box567),(58,box568),(116,box569),(116,box570),(87,box21),(29,box550),(116,box571),(29,box572),(29,box573),(87,box574),(29,box575)] [(87,box7)] 406
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box576 : List (Fin 29) := [1,7,10,13,17,19,23]
private noncomputable def pos83 := box576 :: pos81
private noncomputable def neg83 := box576 :: neg78
private noncomputable def mask83 := fullMask 1 box576 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box576 ||| a) eq81
private noncomputable def box577 : List (Fin 29) := [2,5,8,16,22,24,27]
private noncomputable def box578 : List (Fin 29) := [3,4,9,14,20,25,27]
private noncomputable def box579 : List (Fin 29) := [2,4,8,16,24,26,27]
private noncomputable def box580 : List (Fin 29) := [4,5,12,14,16,25,26]
private noncomputable def box581 : List (Fin 29) := [3,6,10,12,19,24,26]
private noncomputable def box582 : List (Fin 29) := [3,6,11,14,16,22,27]
private noncomputable def box583 : List (Fin 29) := [2,6,9,14,18,25,27]
private noncomputable def box584 : List (Fin 29) := [3,5,9,14,20,24,26]
private noncomputable def box585 : List (Fin 29) := [3,6,9,15,19,22,26]
private noncomputable def box586 : List (Fin 29) := [2,6,9,14,22,25,26]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(116,box20),(261,box576),(58,box577),(29,box578),(29,box579),(29,box580),(29,box581),(58,box582),(87,box550),(29,box583),(29,box584),(58,box585),(29,box586)] [] 203
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box587 : List (Fin 29) := [3,6,9,12,15,17,22]
private noncomputable def pos85 := box587 :: pos83
private noncomputable def neg85 := box587 :: neg78
private noncomputable def mask85 := fullMask 1 box587 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box587 ||| a) eq83
private noncomputable def box588 : List (Fin 29) := [1,6,10,15,23,25,27]
private noncomputable def box589 : List (Fin 29) := [2,7,10,14,20,23,26]
private noncomputable def box590 : List (Fin 29) := [1,4,14,19,22,24,27]
private noncomputable def box591 : List (Fin 29) := [1,8,11,16,19,24,27]
private noncomputable def box592 : List (Fin 29) := [1,8,10,17,20,24,27]
private noncomputable def box593 : List (Fin 29) := [2,7,9,15,19,24,26]
private noncomputable def box594 : List (Fin 29) := [2,4,11,14,20,25,27]
private noncomputable def box595 : List (Fin 29) := [2,6,8,16,19,24,27]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(87,box20),(232,box587),(29,box588),(116,box550),(29,box589),(29,box590),(29,box591),(29,box592),(87,box593),(87,box21),(58,box594),(29,box595)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box596 : List (Fin 29) := [1,2,11,13,17,23,27]
private noncomputable def pos87 := box596 :: pos85
private noncomputable def neg87 := box596 :: neg78
private noncomputable def mask87 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,12,16,23,27] [0,8,12,15,20,21,25] [1,3,6,17,19,22,24] [1,4,12,14,16,20,24] [1,6,9,10,13,21,27] [1,7,10,13,17,19,23] [3,6,9,12,15,17,22] [1,2,11,13,17,23,27]
private theorem cached87 : fullMask 1 box596 ||| mask85 = mask87 := by decide +kernel
private theorem eq87 : fullUnion 1 pos87 = mask87 := (congrArg (fun a => fullMask 1 box596 ||| a) eq85).trans cached87
private noncomputable def box597 : List (Fin 29) := [5,6,8,16,20,22,25]
private noncomputable def box598 : List (Fin 29) := [3,6,10,15,16,24,26]
private noncomputable def box599 : List (Fin 29) := [4,6,10,16,19,22,24]
private noncomputable def box600 : List (Fin 29) := [5,7,9,15,18,22,24]
private noncomputable def box601 : List (Fin 29) := [3,6,9,15,19,24,25]
private noncomputable def box602 : List (Fin 29) := [3,7,10,15,19,21,25]
private noncomputable def box603 : List (Fin 29) := [3,7,9,16,19,22,25]
private noncomputable def box604 : List (Fin 29) := [3,6,8,13,20,24,26]
private noncomputable def box605 : List (Fin 29) := [4,7,10,15,16,20,26]
private noncomputable def box606 : List (Fin 29) := [4,6,8,14,19,22,26]
private noncomputable def box607 : List (Fin 29) := [3,7,9,15,19,21,26]
private noncomputable def box608 : List (Fin 29) := [4,6,10,14,16,22,26]
private noncomputable def box609 : List (Fin 29) := [5,8,10,14,18,20,24]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(29,box103),(290,box20),(58,box597),(87,box598),(609,box596),(116,box599),(29,box19),(116,box600),(319,box550),(29,box601),(29,box602),(174,box603),(29,box604),(29,box605),(29,box606),(261,box607),(145,box608),(174,box609)] [(29,box0)] 609
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box610 : List (Fin 29) := [1,3,9,13,21,22,25]
private noncomputable def pos89 := box610 :: pos87
private noncomputable def neg89 := box610 :: neg78
private noncomputable def mask89 := fullMask 1 box610 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box610 ||| a) eq87
private noncomputable def box611 : List (Fin 29) := [7,8,11,14,17,19,24]
private noncomputable def box612 : List (Fin 29) := [4,7,10,14,16,19,27]
private noncomputable def box613 : List (Fin 29) := [4,7,8,11,17,24,27]
private noncomputable def box614 : List (Fin 29) := [5,6,8,15,16,24,26]
private noncomputable def box615 : List (Fin 29) := [5,6,11,16,17,19,26]
private noncomputable def box616 : List (Fin 29) := [2,6,11,15,18,23,26]
private noncomputable def box617 : List (Fin 29) := [2,6,10,15,18,24,26]
private noncomputable def box618 : List (Fin 29) := [2,7,10,16,17,22,27]
private noncomputable def box619 : List (Fin 29) := [5,6,8,12,19,23,26]
private noncomputable def box620 : List (Fin 29) := [5,8,10,11,16,23,26]
private noncomputable def box621 : List (Fin 29) := [4,6,8,16,19,20,27]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(29,box142),(377,box20),(406,box610),(58,box611),(29,box612),(145,box613),(87,box614),(29,box615),(116,box616),(87,box617),(174,box618),(29,box619),(58,box620),(29,box621),(29,box19)] [] 406
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box622 : List (Fin 29) := [1,3,6,16,19,22,27]
private noncomputable def pos91 := box622 :: pos89
private noncomputable def neg91 := box622 :: neg78
private noncomputable def mask91 := fullMask 1 box622 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box622 ||| a) eq89
private noncomputable def box623 : List (Fin 29) := [4,8,10,14,15,23,25]
private noncomputable def box624 : List (Fin 29) := [5,8,10,14,15,21,25]
private noncomputable def box625 : List (Fin 29) := [2,7,10,13,19,24,26]
private noncomputable def box626 : List (Fin 29) := [2,9,11,13,17,24,26]
private noncomputable def box627 : List (Fin 29) := [2,8,12,13,17,24,26]
private noncomputable def box628 : List (Fin 29) := [5,7,9,12,18,22,25]
private noncomputable def box629 : List (Fin 29) := [5,8,10,15,17,22,23]
private noncomputable def box630 : List (Fin 29) := [2,7,9,14,21,23,26]
private noncomputable def box631 : List (Fin 29) := [2,7,9,15,20,23,26]
private noncomputable def box632 : List (Fin 29) := [2,7,11,15,18,22,26]
private noncomputable def box633 : List (Fin 29) := [4,7,10,15,18,21,24]
private noncomputable def box634 : List (Fin 29) := [7,9,11,13,15,21,24]
private noncomputable def box635 : List (Fin 29) := [5,7,10,13,17,20,25]
private noncomputable def box636 : List (Fin 29) := [4,8,10,12,17,22,25]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(406,box20),(609,box622),(58,box623),(116,box624),(203,box550),(87,box625),(290,box626),(58,box627),(87,box628),(116,box629),(116,box630),(29,box631),(29,box632),(87,box633),(87,box634),(87,box635),(58,box636)] [] 609
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box637 : List (Fin 29) := [1,4,6,8,19,25,27]
private noncomputable def pos93 := box637 :: pos91
private noncomputable def neg93 := box637 :: neg78
private noncomputable def mask93 := fullMask 1 box637 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box637 ||| a) eq91
private noncomputable def box638 : List (Fin 29) := [3,10,11,16,20,21,23]
private noncomputable def box639 : List (Fin 29) := [3,10,11,15,17,21,24]
private noncomputable def box640 : List (Fin 29) := [7,9,11,13,16,21,23]
private noncomputable def box641 : List (Fin 29) := [2,9,13,15,16,22,26]
private noncomputable def box642 : List (Fin 29) := [2,7,10,13,16,22,28]
private noncomputable def box643 : List (Fin 29) := [3,7,10,12,17,23,26]
private noncomputable def box644 : List (Fin 29) := [3,7,10,16,18,23,24]
private noncomputable def box645 : List (Fin 29) := [2,7,16,17,19,22,24]
private noncomputable def box646 : List (Fin 29) := [2,10,11,16,20,22,24]
private noncomputable def box647 : List (Fin 29) := [2,7,10,15,17,24,26]
private noncomputable def box648 : List (Fin 29) := [2,9,13,15,19,22,24]
private noncomputable def box649 : List (Fin 29) := [3,7,9,14,17,22,26]
private noncomputable def box650 : List (Fin 29) := [3,7,10,14,16,22,26]
private noncomputable def box651 : List (Fin 29) := [2,8,11,14,17,23,26]
private noncomputable def box652 : List (Fin 29) := [3,7,11,13,16,22,26]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(2378,box20),(3045,box637),(232,box638),(870,box639),(435,box640),(319,box641),(406,box269),(87,box642),(261,box643),(493,box644),(116,box645),(290,box646),(58,box647),(174,box19),(493,box21),(1044,box648),(522,box649),(174,box650),(725,box651),(493,box652)] [] 3045
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box653 : List (Fin 29) := [2,3,8,10,15,23,27]
private noncomputable def pos95 := box653 :: pos93
private noncomputable def neg95 := box653 :: neg78
private noncomputable def mask95 := fullMask 1 box653 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box653 ||| a) eq93
private noncomputable def box654 : List (Fin 29) := [2,5,11,16,21,24,25]
private noncomputable def box655 : List (Fin 29) := [1,6,10,17,21,24,27]
private noncomputable def box656 : List (Fin 29) := [6,8,9,12,19,20,25]
private noncomputable def box657 : List (Fin 29) := [5,7,11,13,16,22,24]
private noncomputable def box658 : List (Fin 29) := [5,6,11,13,16,22,25]
private noncomputable def box659 : List (Fin 29) := [5,7,11,15,18,19,24]
private noncomputable def box660 : List (Fin 29) := [6,7,11,18,19,21,22]
private noncomputable def box661 : List (Fin 29) := [5,7,9,11,18,21,26]
private noncomputable def box662 : List (Fin 29) := [1,7,13,16,19,25,26]
private noncomputable def box663 : List (Fin 29) := [1,7,11,16,22,24,26]
private noncomputable def box664 : List (Fin 29) := [5,6,9,17,19,21,24]
private noncomputable def box665 : List (Fin 29) := [4,7,9,14,17,21,25]
private noncomputable def box666 : List (Fin 29) := [3,7,11,13,19,21,25]
private noncomputable def box667 : List (Fin 29) := [1,9,13,16,21,22,26]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(174,box654),(5916,box653),(174,box655),(464,box550),(87,box21),(5626,box20),(464,box656),(290,box657),(2088,box658),(203,box659),(145,box660),(174,box661),(2175,box662),(2378,box663),(2871,box664),(551,box665),(174,box666),(1276,box667)] [] 6090
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box668 : List (Fin 29) := [3,5,9,13,14,19,23]
private noncomputable def pos97 := box668 :: pos95
private noncomputable def neg97 := box668 :: neg78
private noncomputable def mask97 := fullMask 1 box668 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box668 ||| a) eq95
private noncomputable def box669 : List (Fin 29) := [1,6,10,16,20,25,27]
private noncomputable def box670 : List (Fin 29) := [2,6,8,12,22,25,27]
private noncomputable def box671 : List (Fin 29) := [2,6,11,15,17,24,26]
private noncomputable def box672 : List (Fin 29) := [2,6,8,17,21,22,27]
private noncomputable def box673 : List (Fin 29) := [2,8,11,15,18,22,25]
private noncomputable def box674 : List (Fin 29) := [2,4,8,17,20,26,27]
private noncomputable def box675 : List (Fin 29) := [1,7,10,15,21,24,27]
private noncomputable def box676 : List (Fin 29) := [1,7,10,17,22,24,26]
private noncomputable def box677 : List (Fin 29) := [4,7,10,12,16,21,26]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(203,box668),(29,box669),(145,box20),(29,box670),(58,box671),(58,box550),(29,box672),(58,box673),(29,box674),(87,box675),(87,box676),(29,box677)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box678 : List (Fin 29) := [3,7,8,10,12,21,25]
private noncomputable def pos99 := box678 :: pos97
private noncomputable def neg99 := box678 :: neg78
private noncomputable def mask99 := fullMask 1 box678 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box678 ||| a) eq97
private noncomputable def box679 : List (Fin 29) := [2,5,9,14,20,23,27]
private noncomputable def box680 : List (Fin 29) := [1,8,11,15,19,23,27]
private noncomputable def box681 : List (Fin 29) := [5,6,11,15,16,22,24]
private noncomputable def box682 : List (Fin 29) := [2,6,11,15,18,22,26]
private noncomputable def box683 : List (Fin 29) := [1,5,9,19,22,24,27]
private noncomputable def box684 : List (Fin 29) := [1,8,11,16,19,24,26]
private noncomputable def box685 : List (Fin 29) := [2,6,11,16,18,24,25]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(116,box21),(203,box20),(87,box450),(203,box678),(29,box679),(58,box680),(29,box681),(58,box682),(29,box683),(29,box684),(29,box685)] [(29,box38)] 203
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box686 : List (Fin 29) := [1,4,8,12,15,20,28]
private noncomputable def pos101 := box686 :: pos99
private noncomputable def neg101 := box686 :: neg78
private noncomputable def mask101 := fullMask 1 box686 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box686 ||| a) eq99
private noncomputable def box687 : List (Fin 29) := [2,7,9,16,19,24,25]
private noncomputable def box688 : List (Fin 29) := [3,7,10,11,16,24,27]
private noncomputable def box689 : List (Fin 29) := [3,6,10,11,19,22,27]
private noncomputable def box690 : List (Fin 29) := [3,7,9,11,19,22,27]
private noncomputable def box691 : List (Fin 29) := [3,6,10,14,18,22,25]
private noncomputable def box692 : List (Fin 29) := [2,6,10,15,18,22,26]
private noncomputable def box693 : List (Fin 29) := [6,9,11,14,16,18,24]
private noncomputable def box694 : List (Fin 29) := [2,9,11,14,18,19,27]
private noncomputable def box695 : List (Fin 29) := [2,6,9,13,18,24,27]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(203,box21),(203,box686),(87,box687),(58,box688),(29,box689),(29,box690),(87,box691),(29,box692),(29,box693),(29,box694),(29,box695),(29,box289)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box696 : List (Fin 29) := [3,5,7,13,17,21,25]
private noncomputable def pos103 := box696 :: pos101
private noncomputable def neg103 := box696 :: neg78
private noncomputable def mask103 : Nat := unionDigits% 29 1 1 mask87 [1,3,9,13,21,22,25] [1,3,6,16,19,22,27] [1,4,6,8,19,25,27] [2,3,8,10,15,23,27] [3,5,9,13,14,19,23] [3,7,8,10,12,21,25] [1,4,8,12,15,20,28] [3,5,7,13,17,21,25]
private theorem cached103 : fullMask 1 box696 ||| mask101 = mask103 := by decide +kernel
private theorem eq103 : fullUnion 1 pos103 = mask103 := (congrArg (fun a => fullMask 1 box696 ||| a) eq101).trans cached103
private noncomputable def box697 : List (Fin 29) := [2,6,11,15,16,24,26]
private noncomputable def box698 : List (Fin 29) := [2,9,10,15,19,22,24]
private noncomputable def box699 : List (Fin 29) := [3,8,9,11,16,23,27]
private noncomputable def box700 : List (Fin 29) := [1,8,10,15,18,24,27]
private noncomputable def box701 : List (Fin 29) := [1,9,11,16,19,22,26]
private noncomputable def box702 : List (Fin 29) := [1,7,10,16,22,23,26]
private noncomputable def box703 : List (Fin 29) := [1,8,10,15,22,23,26]
private noncomputable def box704 : List (Fin 29) := [2,6,10,12,19,24,26]
private noncomputable def box705 : List (Fin 29) := [2,9,10,12,16,23,27]
private noncomputable def box706 : List (Fin 29) := [2,6,10,15,17,23,26]
private noncomputable def box707 : List (Fin 29) := [2,6,8,15,18,23,27]
private noncomputable def box708 : List (Fin 29) := [2,6,10,11,22,23,27]
private noncomputable def box709 : List (Fin 29) := [2,6,10,13,16,24,27]
private noncomputable def box710 : List (Fin 29) := [1,6,11,13,22,24,27]
private noncomputable def box711 : List (Fin 29) := [4,6,9,11,16,22,27]
private noncomputable def box712 : List (Fin 29) := [1,5,9,16,23,24,27]
private noncomputable def box713 : List (Fin 29) := [2,7,9,13,19,23,26]
private noncomputable def box714 : List (Fin 29) := [2,7,11,15,19,23,24]
private noncomputable def box715 : List (Fin 29) := [1,8,11,14,20,24,26]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(5597,box696),(29,box19),(899,box550),(5568,box20),(464,box697),(1740,box698),(899,box699),(1015,box700),(1798,box701),(1131,box702),(406,box703),(725,box704),(203,box705),(899,box706),(1885,box707),(58,box708),(290,box709),(435,box710),(928,box711),(783,box712),(145,box713),(87,box714),(928,box715)] [] 6496
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box716 : List (Fin 29) := [5,6,8,11,15,16,27]
private noncomputable def pos105 := box716 :: pos103
private noncomputable def neg105 := box716 :: neg78
private noncomputable def mask105 := fullMask 1 box716 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box716 ||| a) eq103
private noncomputable def box717 : List (Fin 29) := [3,8,11,13,16,22,24]
private noncomputable def box718 : List (Fin 29) := [2,7,9,15,17,22,26]
private noncomputable def box719 : List (Fin 29) := [1,7,10,17,21,23,25]
private noncomputable def box720 : List (Fin 29) := [3,5,8,13,19,24,26]
private noncomputable def box721 : List (Fin 29) := [2,4,9,15,20,24,26]
private noncomputable def box722 : List (Fin 29) := [1,3,10,18,22,25,27]
private noncomputable def box723 : List (Fin 29) := [3,6,10,12,17,22,26]
private noncomputable def box724 : List (Fin 29) := [1,6,11,16,19,23,26]
private noncomputable def box725 : List (Fin 29) := [3,6,9,12,19,22,26]
private noncomputable def box726 : List (Fin 29) := [2,6,10,13,19,22,26]
private noncomputable def box727 : List (Fin 29) := [1,3,13,17,21,24,27]
private noncomputable def box728 : List (Fin 29) := [3,5,9,15,17,23,26]
private noncomputable def box729 : List (Fin 29) := [2,5,9,17,20,23,25]
private noncomputable def box730 : List (Fin 29) := [3,4,10,17,19,23,25]
private noncomputable def box731 : List (Fin 29) := [2,5,9,16,18,23,26]
private noncomputable def box732 : List (Fin 29) := [2,6,10,16,19,23,24]
private noncomputable def box733 : List (Fin 29) := [3,7,10,13,19,22,24]
private noncomputable def box734 : List (Fin 29) := [1,9,12,15,19,22,25]
private noncomputable def box735 : List (Fin 29) := [2,7,9,14,19,23,25]
private noncomputable def box736 : List (Fin 29) := [1,4,8,19,22,24,27]
private noncomputable def box737 : List (Fin 29) := [1,7,10,16,19,23,26]
private noncomputable def box738 : List (Fin 29) := [1,6,9,17,22,23,26]
private noncomputable def box739 : List (Fin 29) := [3,8,9,11,17,23,26]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(9715,box20),(2030,box717),(1305,box718),(2668,box550),(5017,box719),(87,box720),(7018,box716),(2494,box721),(551,box722),(174,box723),(203,box724),(1421,box725),(3016,box726),(4698,box727),(319,box728),(174,box729),(58,box730),(2117,box731),(406,box732),(2552,box733),(1044,box734),(2871,box735),(116,box736),(29,box296),(609,box737),(145,box738),(464,box739)] [] 12383
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box740 : List (Fin 29) := [1,8,11,18,20,21,24]
private noncomputable def box741 : List (Fin 29) := [1,8,11,16,17,23,25]
private noncomputable def box742 : List (Fin 29) := [1,8,11,15,16,23,26]
private noncomputable def box743 : List (Fin 29) := [2,7,11,12,15,19,28]
private noncomputable def box744 : List (Fin 29) := [4,7,8,9,19,24,26]
private noncomputable def box745 : List (Fin 29) := [0,6,12,17,22,24,26]
private noncomputable def box746 : List (Fin 29) := [0,6,11,16,20,23,28]
private noncomputable def box747 : List (Fin 29) := [4,7,10,13,14,21,25]
private noncomputable def box748 : List (Fin 29) := [2,5,7,11,21,24,27]
private noncomputable def box749 : List (Fin 29) := [2,5,9,12,23,24,25]
private noncomputable def box750 : List (Fin 29) := [2,4,7,12,22,24,27]
private noncomputable def box751 : List (Fin 29) := [1,7,9,13,22,23,26]
private noncomputable def box752 : List (Fin 29) := [3,6,10,14,17,22,24]
private noncomputable def box753 : List (Fin 29) := [1,6,10,13,19,24,26]
private noncomputable def box754 : List (Fin 29) := [2,5,9,15,19,21,26]
private noncomputable def box755 : List (Fin 29) := [3,6,9,15,16,19,27]
private noncomputable def box756 : List (Fin 29) := [3,8,9,14,16,20,25]
private noncomputable def box757 : List (Fin 29) := [3,6,8,13,17,21,27]
private noncomputable def box758 : List (Fin 29) := [2,6,9,15,19,21,25]
private noncomputable def box759 : List (Fin 29) := [3,6,9,13,16,20,27]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(493,box740),(3886,box741),(2117,box742),(290,box743),(232,box744),(290,box745),(203,box746),(1189,box747),(2291,box19),(7163,box20),(2958,box748),(841,box749),(1363,box750),(2900,box751),(928,box752),(551,box753),(3857,box754),(2610,box755),(667,box756),(2552,box757),(3364,box758),(464,box759)] [] 9947
private theorem checked107 : leaf107.checkCount tally 6 376740 mask105 pos105 neg78 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq105 checked107
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg78 := SignCertificate.splitExcludes box716 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg78 := SignCertificate.splitExcludes box696 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg78 := SignCertificate.splitExcludes box686 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg78 := SignCertificate.splitExcludes box678 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg78 := SignCertificate.splitExcludes box668 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg78 := SignCertificate.splitExcludes box653 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg78 := SignCertificate.splitExcludes box637 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg78 := SignCertificate.splitExcludes box622 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg78 := SignCertificate.splitExcludes box610 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg78 := SignCertificate.splitExcludes box596 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg78 := SignCertificate.splitExcludes box587 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg78 := SignCertificate.splitExcludes box576 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg78 := SignCertificate.splitExcludes box565 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.splitExcludes box551 (by decide) ok81 ok80
private noncomputable def box760 : List (Fin 29) := [1,3,11,15,17,21,25]
private noncomputable def pos108 := box760 :: pos78
private noncomputable def neg108 := box760 :: seedNeg
private noncomputable def mask108 := fullMask 1 box760 ||| mask78
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box760 ||| a) eq78
private noncomputable def box761 : List (Fin 29) := [6,7,8,13,16,22,27]
private noncomputable def box762 : List (Fin 29) := [5,7,9,12,16,23,26]
private noncomputable def box763 : List (Fin 29) := [2,7,9,16,20,23,26]
private noncomputable def box764 : List (Fin 29) := [2,7,10,13,22,23,26]
private noncomputable def box765 : List (Fin 29) := [4,8,10,13,18,22,24]
private noncomputable def box766 : List (Fin 29) := [4,6,9,12,18,23,26]
private noncomputable def box767 : List (Fin 29) := [2,6,8,16,22,23,27]
private noncomputable def box768 : List (Fin 29) := [5,6,8,12,19,22,27]
private noncomputable def box769 : List (Fin 29) := [2,7,9,14,18,24,27]
private noncomputable def box770 : List (Fin 29) := [2,8,9,13,19,23,27]
private noncomputable def box771 : List (Fin 29) := [4,8,10,13,16,20,26]
private noncomputable def box772 : List (Fin 29) := [4,6,8,14,19,21,27]
private noncomputable def box773 : List (Fin 29) := [2,6,10,14,20,24,26]
private noncomputable def box774 : List (Fin 29) := [2,8,10,14,20,22,26]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(348,box20),(29,box618),(812,box760),(116,box761),(174,box762),(319,box763),(464,box19),(29,box764),(116,box765),(116,box766),(116,box767),(174,box768),(145,box769),(58,box770),(29,box771),(174,box772),(87,box773),(29,box608),(29,box774)] [] 812
private theorem checked109 : leaf109.checkCount tally 6 376740 mask78 pos78 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos78 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq78 checked109
private noncomputable def box775 : List (Fin 29) := [1,6,10,13,16,22,24]
private noncomputable def pos110 := box775 :: pos108
private noncomputable def neg110 := box775 :: seedNeg
private noncomputable def mask110 := fullMask 1 box775 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box775 ||| a) eq108
private noncomputable def box776 : List (Fin 29) := [3,5,9,15,19,23,26]
private noncomputable def box777 : List (Fin 29) := [2,8,9,15,19,23,26]
private noncomputable def box778 : List (Fin 29) := [3,7,9,11,19,23,27]
private noncomputable def box779 : List (Fin 29) := [3,6,8,11,21,25,27]
private noncomputable def box780 : List (Fin 29) := [3,5,8,16,17,25,27]
private noncomputable def box781 : List (Fin 29) := [2,5,9,18,20,25,26]
private noncomputable def box782 : List (Fin 29) := [5,7,8,16,17,21,26]
private noncomputable def box783 : List (Fin 29) := [2,8,11,14,17,21,27]
private noncomputable def box784 : List (Fin 29) := [2,5,8,15,20,26,27]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(203,box20),(261,box775),(58,box776),(29,box777),(58,box778),(58,box779),(29,box780),(58,box781),(29,box782),(29,box783),(29,box784)] [] 203
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box785 : List (Fin 29) := [2,3,9,12,15,19,26]
private noncomputable def pos112 := box785 :: pos110
private noncomputable def neg112 := box785 :: seedNeg
private noncomputable def mask112 := fullMask 1 box785 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box785 ||| a) eq110
private noncomputable def box786 : List (Fin 29) := [5,6,8,14,19,23,25]
private noncomputable def box787 : List (Fin 29) := [4,6,8,15,20,23,25]
private noncomputable def box788 : List (Fin 29) := [5,7,8,16,19,21,25]
private noncomputable def box789 : List (Fin 29) := [6,7,8,17,20,22,24]
private noncomputable def box790 : List (Fin 29) := [1,7,11,16,21,23,27]
private noncomputable def box791 : List (Fin 29) := [1,5,11,17,21,25,27]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(174,box20),(406,box785),(58,box786),(58,box787),(29,box788),(145,box789),(319,box790),(232,box19),(174,box259),(87,box791)] [] 406
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box792 : List (Fin 29) := [1,7,10,11,16,19,26]
private noncomputable def pos114 := box792 :: pos112
private noncomputable def neg114 := box792 :: seedNeg
private noncomputable def mask114 : Nat := unionDigits% 29 1 1 seedMask [1,3,6,12,16,23,27] [0,8,12,15,20,21,25] [1,3,6,17,19,22,24] [0,5,8,11,21,25,28] [1,3,11,15,17,21,25] [1,6,10,13,16,22,24] [2,3,9,12,15,19,26] [1,7,10,11,16,19,26]
private theorem cached114 : fullMask 1 box792 ||| mask112 = mask114 := by decide +kernel
private theorem eq114 : fullUnion 1 pos114 = mask114 := (congrArg (fun a => fullMask 1 box792 ||| a) eq112).trans cached114
private noncomputable def box793 : List (Fin 29) := [2,6,9,14,18,24,27]
private noncomputable def box794 : List (Fin 29) := [2,8,9,17,20,24,25]
private noncomputable def box795 : List (Fin 29) := [3,6,8,15,22,24,25]
private noncomputable def box796 : List (Fin 29) := [3,8,9,15,18,22,25]
private noncomputable def box797 : List (Fin 29) := [2,5,9,14,17,24,28]
private noncomputable def box798 : List (Fin 29) := [4,5,9,13,17,23,27]
private noncomputable def box799 : List (Fin 29) := [3,5,8,15,20,22,27]
private noncomputable def box800 : List (Fin 29) := [2,6,9,13,21,23,27]
private noncomputable def box801 : List (Fin 29) := [3,8,12,15,17,22,24]
private noncomputable def box802 : List (Fin 29) := [2,5,13,17,21,23,25]
private noncomputable def box803 : List (Fin 29) := [3,5,9,16,21,24,25]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(29,box793),(348,box20),(406,box792),(29,box794),(203,box795),(29,box796),(58,box797),(58,box21),(58,box798),(87,box799),(174,box800),(58,box801),(116,box802),(29,box803)] [] 406
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box804 : List (Fin 29) := [3,5,8,11,16,19,24]
private noncomputable def pos116 := box804 :: pos114
private noncomputable def neg116 := box804 :: seedNeg
private noncomputable def mask116 := fullMask 1 box804 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box804 ||| a) eq114
private noncomputable def box805 : List (Fin 29) := [2,7,10,15,21,23,25]
private noncomputable def box806 : List (Fin 29) := [1,9,10,16,22,25,26]
private noncomputable def box807 : List (Fin 29) := [2,6,10,13,17,25,27]
private noncomputable def box808 : List (Fin 29) := [1,7,13,15,20,23,27]
private noncomputable def box809 : List (Fin 29) := [1,6,9,15,23,26,27]
private noncomputable def box810 : List (Fin 29) := [1,8,10,13,22,26,27]
private noncomputable def box811 : List (Fin 29) := [2,7,9,14,19,22,27]
private noncomputable def box812 : List (Fin 29) := [2,7,10,15,17,25,26]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(174,box20),(232,box804),(58,box805),(29,box806),(29,box807),(29,box808),(29,box809),(87,box21),(29,box810),(87,box811),(29,box812),(29,box19)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box813 : List (Fin 29) := [1,3,9,11,12,22,28]
private noncomputable def pos118 := box813 :: pos116
private noncomputable def neg118 := box813 :: seedNeg
private noncomputable def mask118 := fullMask 1 box813 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box813 ||| a) eq116
private noncomputable def box814 : List (Fin 29) := [5,7,8,15,18,20,26]
private noncomputable def box815 : List (Fin 29) := [2,7,10,15,19,24,25]
private noncomputable def box816 : List (Fin 29) := [4,6,8,16,18,23,25]
private noncomputable def box817 : List (Fin 29) := [2,6,7,16,19,25,27]
private noncomputable def box818 : List (Fin 29) := [4,7,10,14,16,21,25]
private noncomputable def box819 : List (Fin 29) := [2,6,14,15,18,20,27]
private noncomputable def box820 : List (Fin 29) := [6,8,10,14,16,20,24]
private noncomputable def box821 : List (Fin 29) := [2,8,11,15,17,20,27]
private noncomputable def box822 : List (Fin 29) := [4,8,10,14,16,18,27]
private noncomputable def box823 : List (Fin 29) := [4,6,8,14,19,20,27]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(203,box813),(203,box21),(29,box20),(29,box814),(116,box815),(58,box816),(29,box817),(29,box818),(29,box819),(29,box820),(29,box821),(29,box822),(58,box823)] [(29,box550)] 203
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box824 : List (Fin 29) := [1,3,5,11,23,25,27]
private noncomputable def pos120 := box824 :: pos118
private noncomputable def neg120 := box824 :: seedNeg
private noncomputable def mask120 := fullMask 1 box824 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box824 ||| a) eq118
private noncomputable def box825 : List (Fin 29) := [6,9,10,15,17,21,22]
private noncomputable def box826 : List (Fin 29) := [2,8,10,13,19,22,26]
private noncomputable def box827 : List (Fin 29) := [2,7,10,16,19,21,26]
private noncomputable def box828 : List (Fin 29) := [6,8,9,14,17,20,24]
private noncomputable def box829 : List (Fin 29) := [2,8,9,16,17,24,26]
private noncomputable def box830 : List (Fin 29) := [5,7,9,14,17,22,24]
private noncomputable def box831 : List (Fin 29) := [6,7,9,13,16,21,25]
private noncomputable def box832 : List (Fin 29) := [6,8,13,15,17,19,22]
private noncomputable def box833 : List (Fin 29) := [6,8,12,15,16,21,22]
private noncomputable def box834 : List (Fin 29) := [6,8,11,13,15,21,24]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box19),(203,box20),(203,box824),(29,box825),(58,box826),(87,box827),(29,box828),(58,box829),(58,box830),(29,box831),(29,box832),(29,box833),(29,box834)] [(29,box550)] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box835 : List (Fin 29) := [1,7,11,14,17,21,25]
private noncomputable def pos122 := box835 :: pos120
private noncomputable def neg122 := box835 :: seedNeg
private noncomputable def mask122 := fullMask 1 box835 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box835 ||| a) eq120
private noncomputable def box836 : List (Fin 29) := [2,6,9,16,19,22,26]
private noncomputable def box837 : List (Fin 29) := [3,6,10,13,16,23,26]
private noncomputable def box838 : List (Fin 29) := [4,8,9,10,16,23,27]
private noncomputable def box839 : List (Fin 29) := [2,5,9,13,20,23,27]
private noncomputable def box840 : List (Fin 29) := [2,4,10,15,19,23,27]
private noncomputable def box841 : List (Fin 29) := [3,7,9,16,18,23,24]
private noncomputable def box842 : List (Fin 29) := [2,5,8,15,22,24,26]
private noncomputable def box843 : List (Fin 29) := [3,6,8,12,19,22,27]
private noncomputable def box844 : List (Fin 29) := [3,4,9,15,20,24,26]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(116,box20),(203,box835),(58,box836),(58,box837),(87,box19),(29,box838),(58,box839),(29,box840),(29,box841),(58,box842),(87,box843),(29,box844)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box845 : List (Fin 29) := [1,3,9,15,21,25,26]
private noncomputable def pos124 := box845 :: pos122
private noncomputable def neg124 := box845 :: seedNeg
private noncomputable def mask124 := fullMask 1 box845 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box845 ||| a) eq122
private noncomputable def box846 : List (Fin 29) := [4,6,10,13,17,22,24]
private noncomputable def box847 : List (Fin 29) := [2,7,11,16,19,22,24]
private noncomputable def box848 : List (Fin 29) := [5,7,8,11,15,22,27]
private noncomputable def box849 : List (Fin 29) := [5,7,8,10,16,23,27]
private noncomputable def box850 : List (Fin 29) := [6,8,10,16,17,19,22]
private noncomputable def box851 : List (Fin 29) := [5,8,10,14,17,19,23]
private noncomputable def box852 : List (Fin 29) := [2,5,11,13,17,23,27]
private noncomputable def box853 : List (Fin 29) := [6,7,11,13,16,20,23]
private noncomputable def box854 : List (Fin 29) := [2,6,8,15,18,22,27]
private noncomputable def box855 : List (Fin 29) := [2,6,8,12,19,24,27]
private noncomputable def box856 : List (Fin 29) := [2,7,8,12,19,23,27]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(319,box20),(406,box845),(116,box846),(145,box847),(58,box848),(87,box849),(29,box850),(87,box851),(116,box852),(87,box853),(58,box854),(58,box855),(29,box856),(87,box19)] [] 406
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box857 : List (Fin 29) := [1,8,10,15,17,23,27]
private noncomputable def pos126 := box857 :: pos124
private noncomputable def neg126 := box857 :: seedNeg
private noncomputable def mask126 := fullMask 1 box857 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box857 ||| a) eq124
private noncomputable def box858 : List (Fin 29) := [2,6,9,14,17,23,26]
private noncomputable def box859 : List (Fin 29) := [3,5,10,13,19,21,25]
private noncomputable def box860 : List (Fin 29) := [3,7,8,13,19,21,25]
private noncomputable def box861 : List (Fin 29) := [2,6,11,13,16,21,27]
private noncomputable def box862 : List (Fin 29) := [3,7,10,11,17,21,26]
private noncomputable def box863 : List (Fin 29) := [3,6,8,11,21,22,26]
private noncomputable def box864 : List (Fin 29) := [1,5,9,16,22,24,27]
private noncomputable def box865 : List (Fin 29) := [3,6,9,12,16,22,26]
private noncomputable def box866 : List (Fin 29) := [2,5,7,16,20,24,26]
private noncomputable def box867 : List (Fin 29) := [3,7,10,15,16,21,24]
private noncomputable def box868 : List (Fin 29) := [2,6,10,13,21,22,25]
private noncomputable def box869 : List (Fin 29) := [2,6,10,13,17,23,26]
private noncomputable def box870 : List (Fin 29) := [2,5,9,16,19,23,25]
private noncomputable def box871 : List (Fin 29) := [4,6,9,11,16,23,25]
private noncomputable def box872 : List (Fin 29) := [3,5,8,11,17,23,27]
private noncomputable def box873 : List (Fin 29) := [2,5,11,15,17,22,26]
private noncomputable def box874 : List (Fin 29) := [2,5,9,15,19,22,26]
private noncomputable def box875 : List (Fin 29) := [1,7,11,15,21,24,26]
private noncomputable def box876 : List (Fin 29) := [2,6,11,13,19,22,25]
private noncomputable def box877 : List (Fin 29) := [3,6,7,11,17,24,27]
private noncomputable def box878 : List (Fin 29) := [1,6,9,17,19,24,27]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(87,box19),(522,box20),(87,box858),(29,box859),(232,box860),(29,box861),(290,box857),(58,box862),(29,box863),(174,box864),(87,box865),(87,box866),(87,box867),(29,box868),(29,box869),(58,box870),(87,box871),(58,box872),(29,box873),(87,box874),(116,box875),(174,box876),(29,box877),(29,box878)] [] 609
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box879 : List (Fin 29) := [1,5,8,10,18,25,28]
private noncomputable def box880 : List (Fin 29) := [1,7,10,16,19,22,26]
private noncomputable def box881 : List (Fin 29) := [0,2,16,20,22,24,26]
private noncomputable def box882 : List (Fin 29) := [3,4,7,12,17,21,26]
private noncomputable def box883 : List (Fin 29) := [1,7,11,16,18,24,25]
private noncomputable def box884 : List (Fin 29) := [6,7,9,14,15,17,19]
private noncomputable def box885 : List (Fin 29) := [6,9,11,13,14,15,20]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(145,box879),(29,box880),(203,box881),(232,box882),(29,box883),(58,box884),(145,box885)] [] 203
private theorem checked128 : leaf128.checkCount tally 6 376740 mask126 pos126 seedNeg := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq126 checked128
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box857 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box845 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box835 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box824 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box813 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box804 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box792 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box785 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box775 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos78 seedNeg := SignCertificate.splitExcludes box760 (by decide) ok110 ok109
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 seedNeg := SignCertificate.splitExcludes box550 (by decide) ok108 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos2 seedNeg := SignCertificate.splitExcludes box535 (by decide) ok78 ok77
private theorem ok2 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box38 (by decide) ok76 ok3
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box22 (by decide) ok2 ok1

theorem region30 : SignCertificate.Excludes 28 6 [[0,2,13,15,19,22,28],[0,3,7,11,19,26,28],[2,5,6,9,13,21,26],[1,5,8,15,16,19,23],[1,3,6,9,19,22,27],[2,6,8,11,15,19,24],[1,5,8,11,17,22,25],[0,8,9,15,17,23,27],[0,5,8,13,15,21,28],[1,4,7,11,14,19,27],[1,4,10,12,15,19,22],[3,6,8,10,13,16,22],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,10,13,18,24,28],[0,4,12,14,18,20,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
