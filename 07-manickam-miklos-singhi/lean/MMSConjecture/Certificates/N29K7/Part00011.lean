import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,6,11,13,17,22,27]
private noncomputable def box1 : List (Fin 29) := [1,2,4,9,15,26,28]
private noncomputable def box2 : List (Fin 29) := [3,4,6,12,13,19,28]
private noncomputable def box3 : List (Fin 29) := [2,6,9,12,14,18,23]
private noncomputable def box4 : List (Fin 29) := [0,5,11,14,15,20,28]
private noncomputable def box5 : List (Fin 29) := [2,4,8,12,17,22,23]
private noncomputable def box6 : List (Fin 29) := [1,4,8,13,17,22,26]
private noncomputable def box7 : List (Fin 29) := [3,6,8,11,15,17,22]
private noncomputable def box8 : List (Fin 29) := [1,4,8,12,15,20,27]
private noncomputable def box9 : List (Fin 29) := [1,3,6,9,13,20,28]
private noncomputable def box10 : List (Fin 29) := [0,4,12,14,19,24,26]
private noncomputable def box11 : List (Fin 29) := [1,5,8,12,15,22,24]
private noncomputable def box12 : List (Fin 29) := [1,4,11,12,15,20,23]
private noncomputable def box13 : List (Fin 29) := [2,4,6,12,15,20,26]
private noncomputable def box14 : List (Fin 29) := [2,4,5,12,14,23,27]
private noncomputable def box15 : List (Fin 29) := [3,5,6,12,13,15,24]
private noncomputable def box16 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box17 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box18 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box19 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11,box12,box13,box14,box15,box16,box17,box18,box19]
private noncomputable def box20 : List (Fin 29) := [0,5,9,14,20,24,27]
private noncomputable def box21 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def seedNeg : List (List (Fin 29)) := [box20,box21]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [3,5,6,12,13,15,24] [2,4,5,12,14,23,27] [2,4,6,12,15,20,26] [1,4,11,12,15,20,23] [1,5,8,12,15,22,24] [0,4,12,14,19,24,26] [1,3,6,9,13,20,28] [1,4,8,12,15,20,27] [3,6,8,11,15,17,22] [1,4,8,13,17,22,26] [2,4,8,12,17,22,23] [0,5,11,14,15,20,28] [2,6,9,12,14,18,23] [3,4,6,12,13,19,28] [1,2,4,9,15,26,28] [0,6,11,13,17,22,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box22 : List (Fin 29) := [0,4,11,13,19,22,28]
private noncomputable def pos0 := box22 :: seedPos
private noncomputable def neg0 := box22 :: seedNeg
private noncomputable def mask0 := fullMask 1 box22 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box22 ||| a) seedEq
private noncomputable def box23 : List (Fin 29) := [2,6,8,12,15,22,26]
private noncomputable def pos1 := box23 :: seedPos
private noncomputable def neg1 := box23 :: neg0
private noncomputable def mask1 := fullMask 1 box23 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box23 ||| a) seedEq
private noncomputable def box24 : List (Fin 29) := [3,12,15,16,19,20,24]
private noncomputable def box25 : List (Fin 29) := [3,5,11,15,17,23,28]
private noncomputable def box26 : List (Fin 29) := [4,7,11,14,17,20,27]
private noncomputable def box27 : List (Fin 29) := [3,5,11,16,18,23,27]
private noncomputable def box28 : List (Fin 29) := [3,10,12,16,17,21,25]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(174,box22),(145,box20),(261,box23),(174,box21),(29,box24),(29,box25),(29,box26),(29,box27),(29,box28)] [(58,box0)] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box29 : List (Fin 29) := [3,6,10,12,15,18,22]
private noncomputable def pos3 := box29 :: pos1
private noncomputable def neg3 := box29 :: neg0
private noncomputable def mask3 := fullMask 1 box29 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box29 ||| a) eq1
private noncomputable def box30 : List (Fin 29) := [2,4,8,16,20,26,28]
private noncomputable def box31 : List (Fin 29) := [2,8,12,15,17,25,26]
private noncomputable def box32 : List (Fin 29) := [2,6,8,13,20,26,28]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(58,box22),(203,box20),(232,box29),(145,box21),(116,box30),(58,box31),(29,box32)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box33 : List (Fin 29) := [2,4,12,13,16,18,23]
private noncomputable def pos5 := box33 :: pos3
private noncomputable def neg5 := box33 :: neg0
private noncomputable def mask5 := fullMask 1 box33 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box33 ||| a) eq3
private noncomputable def box34 : List (Fin 29) := [3,8,10,11,16,26,28]
private noncomputable def box35 : List (Fin 29) := [1,5,8,15,22,26,28]
private noncomputable def box36 : List (Fin 29) := [3,7,8,11,19,25,28]
private noncomputable def box37 : List (Fin 29) := [3,6,11,15,19,22,26]
private noncomputable def box38 : List (Fin 29) := [6,8,10,11,14,26,28]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(145,box21),(232,box33),(203,box20),(29,box34),(87,box35),(58,box36),(87,box37),(29,box38)] [(29,box10)] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box39 : List (Fin 29) := [0,2,6,12,22,24,28]
private noncomputable def pos7 := box39 :: pos5
private noncomputable def neg7 := box39 :: neg0
private noncomputable def mask7 := fullMask 1 box39 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box39 ||| a) eq5
private noncomputable def box40 : List (Fin 29) := [3,8,11,14,16,19,23]
private noncomputable def pos8 := box40 :: pos5
private noncomputable def neg8 := box40 :: neg7
private noncomputable def mask8 := fullMask 1 box40 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box40 ||| a) eq5
private noncomputable def box41 : List (Fin 29) := [4,9,11,13,18,21,25]
private noncomputable def box42 : List (Fin 29) := [4,8,10,14,18,21,25]
private noncomputable def box43 : List (Fin 29) := [4,5,9,15,17,26,27]
private noncomputable def box44 : List (Fin 29) := [4,5,8,13,21,25,27]
private noncomputable def box45 : List (Fin 29) := [4,5,9,12,20,25,27]
private noncomputable def box46 : List (Fin 29) := [4,7,10,15,17,20,27]
private noncomputable def box47 : List (Fin 29) := [4,7,12,15,17,20,26]
private noncomputable def box48 : List (Fin 29) := [5,7,12,13,18,20,26]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(203,box39),(29,box41),(203,box40),(29,box42),(116,box21),(29,box43),(29,box44),(29,box45),(87,box20),(29,box46),(29,box47),(29,box48)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box49 : List (Fin 29) := [4,8,9,11,14,19,27]
private noncomputable def pos10 := box49 :: pos8
private noncomputable def neg10 := box49 :: neg7
private noncomputable def mask10 := fullMask 1 box49 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box49 ||| a) eq8
private noncomputable def box50 : List (Fin 29) := [2,5,12,15,20,23,26]
private noncomputable def box51 : List (Fin 29) := [1,5,16,17,20,22,27]
private noncomputable def box52 : List (Fin 29) := [3,4,11,15,17,23,28]
private noncomputable def box53 : List (Fin 29) := [3,6,13,16,17,22,26]
private noncomputable def box54 : List (Fin 29) := [3,8,12,14,17,20,27]
private noncomputable def box55 : List (Fin 29) := [3,9,12,15,17,20,26]
private noncomputable def box56 : List (Fin 29) := [5,13,14,15,17,20,23]
private noncomputable def box57 : List (Fin 29) := [4,5,13,16,17,22,26]
private noncomputable def box58 : List (Fin 29) := [5,8,13,16,19,20,23]
private noncomputable def box59 : List (Fin 29) := [3,5,13,16,17,24,26]
private noncomputable def box60 : List (Fin 29) := [3,5,11,16,18,23,26]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(348,box50),(29,box51),(580,box39),(29,box52),(522,box49),(609,box21),(29,box53),(58,box54),(87,box55),(58,box56),(58,box57),(29,box58),(29,box59),(58,box60)] [] 609
private theorem checked11 : leaf11.checkCount tally 6 376740 mask8 pos8 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq8 checked11
private noncomputable def box61 : List (Fin 29) := [3,6,9,13,15,23,27]
private noncomputable def pos12 := box61 :: pos10
private noncomputable def neg12 := box61 :: neg7
private noncomputable def mask12 := fullMask 1 box61 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box61 ||| a) eq10
private noncomputable def box62 : List (Fin 29) := [3,4,13,15,19,22,26]
private noncomputable def box63 : List (Fin 29) := [3,8,11,15,18,20,25]
private noncomputable def box64 : List (Fin 29) := [1,5,8,14,20,23,28]
private noncomputable def box65 : List (Fin 29) := [4,9,11,13,17,20,26]
private noncomputable def box66 : List (Fin 29) := [4,8,10,14,17,20,26]
private noncomputable def box67 : List (Fin 29) := [2,5,9,14,19,23,27]
private noncomputable def box68 : List (Fin 29) := [2,5,8,14,20,23,27]
private noncomputable def box69 : List (Fin 29) := [4,5,9,14,19,22,26]
private noncomputable def box70 : List (Fin 29) := [1,8,11,14,19,23,26]
private noncomputable def box71 : List (Fin 29) := [3,5,12,15,17,21,27]
private noncomputable def box72 : List (Fin 29) := [5,8,14,15,17,19,24]
private noncomputable def box73 : List (Fin 29) := [3,8,12,16,18,20,24]
private noncomputable def box74 : List (Fin 29) := [3,7,12,17,19,20,24]
private noncomputable def box75 : List (Fin 29) := [3,9,12,16,17,19,26]
private noncomputable def box76 : List (Fin 29) := [2,5,8,15,19,23,27]
private noncomputable def box77 : List (Fin 29) := [3,5,8,15,19,24,26]
private noncomputable def box78 : List (Fin 29) := [4,8,12,14,17,20,25]
private noncomputable def box79 : List (Fin 29) := [3,5,11,12,20,23,26]
private noncomputable def box80 : List (Fin 29) := [3,5,11,14,17,24,26]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(29,box62),(754,box39),(87,box63),(1102,box21),(87,box64),(261,box65),(377,box66),(174,box67),(58,box68),(58,box69),(29,box70),(551,box61),(116,box71),(116,box72),(29,box73),(29,box74),(87,box75),(377,box22),(232,box76),(87,box77),(87,box20),(116,box78),(87,box79),(116,box80)] [] 1218
private theorem checked13 : leaf13.checkCount tally 6 376740 mask10 pos10 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq10 checked13
private noncomputable def box81 : List (Fin 29) := [1,8,9,14,16,25,27]
private noncomputable def box82 : List (Fin 29) := [1,8,9,13,18,23,27]
private noncomputable def box83 : List (Fin 29) := [1,8,9,11,20,23,27]
private noncomputable def box84 : List (Fin 29) := [1,7,14,16,18,19,26]
private noncomputable def box85 : List (Fin 29) := [1,8,10,15,19,22,24]
private noncomputable def box86 : List (Fin 29) := [2,8,10,16,17,22,24]
private noncomputable def box87 : List (Fin 29) := [3,4,6,16,23,24,25]
private noncomputable def box88 : List (Fin 29) := [3,5,6,9,19,24,28]
private noncomputable def box89 : List (Fin 29) := [3,5,6,10,20,25,27]
private noncomputable def box90 : List (Fin 29) := [3,5,6,12,17,24,28]
private noncomputable def box91 : List (Fin 29) := [3,5,6,14,17,23,28]
private noncomputable def box92 : List (Fin 29) := [3,5,6,13,18,22,28]
private noncomputable def box93 : List (Fin 29) := [2,4,12,14,20,21,26]
private noncomputable def box94 : List (Fin 29) := [7,9,11,14,15,17,25]
private noncomputable def box95 : List (Fin 29) := [6,9,12,14,15,17,25]
private noncomputable def box96 : List (Fin 29) := [7,9,12,13,15,17,25]
private noncomputable def box97 : List (Fin 29) := [7,10,11,12,15,18,25]
private noncomputable def box98 : List (Fin 29) := [1,5,8,15,19,23,27]
private noncomputable def box99 : List (Fin 29) := [2,4,5,15,19,26,27]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(29,box81),(319,box82),(725,box83),(348,box84),(522,box85),(725,box86),(29,box87),(29,box88),(377,box89),(319,box90),(406,box91),(319,box92),(1131,box93),(551,box22),(174,box94),(145,box95),(464,box96),(145,box97),(1102,box21),(609,box39),(261,box98),(522,box99)] [] 2233
private theorem checked14 : leaf14.checkCount tally 6 376740 mask12 pos12 neg7 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq12 checked14
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box61 (by decide) ok14 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box49 (by decide) ok12 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box40 (by decide) ok10 ok9
private noncomputable def box100 : List (Fin 29) := [2,4,6,12,19,22,26]
private noncomputable def pos15 := box100 :: pos7
private noncomputable def neg15 := box100 :: neg0
private noncomputable def mask15 := fullMask 1 box100 ||| mask7
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box100 ||| a) eq7
private noncomputable def box101 : List (Fin 29) := [3,9,11,14,17,21,26]
private noncomputable def box102 : List (Fin 29) := [3,7,11,14,15,23,28]
private noncomputable def box103 : List (Fin 29) := [3,10,12,15,17,23,24]
private noncomputable def box104 : List (Fin 29) := [1,8,12,15,17,23,28]
private noncomputable def box105 : List (Fin 29) := [3,8,9,13,17,24,27]
private noncomputable def box106 : List (Fin 29) := [5,8,13,15,16,18,27]
private noncomputable def box107 : List (Fin 29) := [3,8,12,15,17,20,26]
private noncomputable def box108 : List (Fin 29) := [3,8,11,14,17,24,25]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(87,box22),(203,box100),(174,box21),(145,box20),(29,box101),(58,box102),(29,box103),(58,box104),(29,box105),(29,box106),(29,box107),(29,box108)] [(58,box10)] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask7 pos7 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos7 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq7 checked16
private noncomputable def box109 : List (Fin 29) := [2,4,6,12,15,23,28]
private noncomputable def pos17 := box109 :: pos15
private noncomputable def neg17 := box109 :: neg0
private noncomputable def mask17 := fullMask 1 box109 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box109 ||| a) eq15
private noncomputable def box110 : List (Fin 29) := [3,5,9,15,18,24,27]
private noncomputable def box111 : List (Fin 29) := [3,9,12,14,17,20,26]
private noncomputable def box112 : List (Fin 29) := [3,8,12,14,19,22,24]
private noncomputable def box113 : List (Fin 29) := [3,8,10,13,17,22,27]
private noncomputable def box114 : List (Fin 29) := [3,8,10,13,19,22,26]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(29,box110),(58,box111),(203,box109),(261,box21),(29,box112),(145,box20),(29,box113),(87,box114)] [] 203
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box115 : List (Fin 29) := [3,6,8,12,14,17,27]
private noncomputable def pos19 := box115 :: pos17
private noncomputable def neg19 := box115 :: neg0
private noncomputable def mask19 := fullMask 1 box115 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box115 ||| a) eq17
private noncomputable def box116 : List (Fin 29) := [4,7,9,13,18,22,26]
private noncomputable def box117 : List (Fin 29) := [2,5,11,17,21,23,26]
private noncomputable def box118 : List (Fin 29) := [2,5,13,15,20,24,26]
private noncomputable def box119 : List (Fin 29) := [2,9,11,15,21,23,24]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(203,box115),(203,box21),(116,box20),(174,box22),(29,box116),(116,box117),(58,box118),(29,box119)] [(87,box0)] 203
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box120 : List (Fin 29) := [3,5,7,10,16,23,26]
private noncomputable def pos21 := box120 :: pos19
private noncomputable def neg21 := box120 :: neg0
private noncomputable def mask21 : Nat := unionDigits% 29 1 1 seedMask [2,6,8,12,15,22,26] [3,6,10,12,15,18,22] [2,4,12,13,16,18,23] [0,2,6,12,22,24,28] [2,4,6,12,19,22,26] [2,4,6,12,15,23,28] [3,6,8,12,14,17,27] [3,5,7,10,16,23,26]
private theorem cached21 : fullMask 1 box120 ||| mask19 = mask21 := by decide +kernel
private theorem eq21 : fullUnion 1 pos21 = mask21 := (congrArg (fun a => fullMask 1 box120 ||| a) eq19).trans cached21
private noncomputable def box121 : List (Fin 29) := [2,11,13,15,17,21,25]
private noncomputable def box122 : List (Fin 29) := [2,6,14,15,18,20,28]
private noncomputable def box123 : List (Fin 29) := [2,9,12,15,18,21,25]
private noncomputable def box124 : List (Fin 29) := [2,8,13,15,19,22,24]
private noncomputable def box125 : List (Fin 29) := [2,8,13,15,17,20,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(232,box120),(174,box22),(29,box121),(116,box21),(145,box20),(29,box122),(58,box123),(29,box124),(29,box125)] [] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box126 : List (Fin 29) := [1,2,4,13,22,24,28]
private noncomputable def pos23 := box126 :: pos21
private noncomputable def neg23 := box126 :: neg0
private noncomputable def mask23 := fullMask 1 box126 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box126 ||| a) eq21
private noncomputable def box127 : List (Fin 29) := [2,5,11,15,19,23,27]
private noncomputable def box128 : List (Fin 29) := [3,8,11,12,20,23,25]
private noncomputable def box129 : List (Fin 29) := [5,8,12,13,14,23,26]
private noncomputable def box130 : List (Fin 29) := [5,9,12,14,18,19,23]
private noncomputable def box131 : List (Fin 29) := [3,8,12,15,17,19,26]
private noncomputable def box132 : List (Fin 29) := [3,6,12,17,18,20,26]
private noncomputable def box133 : List (Fin 29) := [3,6,11,14,17,22,27]
private noncomputable def box134 : List (Fin 29) := [3,5,11,15,17,23,27]
private noncomputable def box135 : List (Fin 29) := [6,8,9,12,17,20,27]
private noncomputable def box136 : List (Fin 29) := [5,8,10,12,17,19,27]
private noncomputable def box137 : List (Fin 29) := [4,6,9,15,17,23,26]
private noncomputable def box138 : List (Fin 29) := [3,6,11,15,19,21,26]
private noncomputable def box139 : List (Fin 29) := [6,9,10,12,16,20,26]
private noncomputable def box140 : List (Fin 29) := [4,7,11,14,17,19,26]
private noncomputable def box141 : List (Fin 29) := [5,8,11,15,17,20,23]
private noncomputable def box142 : List (Fin 29) := [5,7,11,14,16,20,25]
private noncomputable def box143 : List (Fin 29) := [6,8,11,14,15,19,26]
private noncomputable def box144 : List (Fin 29) := [3,5,8,16,20,23,27]
private noncomputable def box145 : List (Fin 29) := [3,6,9,14,18,23,27]
private noncomputable def box146 : List (Fin 29) := [3,7,9,12,19,23,27]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(4466,box127),(4466,box22),(75516,box126),(986,box128),(20068,box20),(59914,box21),(9512,box129),(3248,box130),(20271,box131),(1247,box132),(6148,box133),(4147,box134),(13833,box135),(4205,box136),(580,box137),(20068,box138),(15863,box139),(5771,box140),(23780,box141),(3480,box142),(6670,box143),(725,box144),(15573,box145),(10817,box146)] [] 79982
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box147 : List (Fin 29) := [3,8,10,12,15,17,23]
private noncomputable def pos25 := box147 :: pos23
private noncomputable def neg25 := box147 :: neg0
private noncomputable def mask25 := fullMask 1 box147 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box147 ||| a) eq23
private noncomputable def box148 : List (Fin 29) := [2,5,11,16,20,23,26]
private noncomputable def box149 : List (Fin 29) := [2,5,11,15,18,23,27]
private noncomputable def box150 : List (Fin 29) := [2,5,12,16,20,24,25]
private noncomputable def box151 : List (Fin 29) := [1,6,7,20,22,26,27]
private noncomputable def box152 : List (Fin 29) := [2,5,9,17,21,24,26]
private noncomputable def box153 : List (Fin 29) := [3,6,13,14,18,21,26]
private noncomputable def box154 : List (Fin 29) := [4,6,9,14,18,22,26]
private noncomputable def box155 : List (Fin 29) := [2,6,7,16,18,25,28]
private noncomputable def box156 : List (Fin 29) := [2,5,7,16,19,25,28]
private noncomputable def box157 : List (Fin 29) := [2,4,7,19,24,25,27]
private noncomputable def box158 : List (Fin 29) := [1,6,13,15,20,24,26]
private noncomputable def box159 : List (Fin 29) := [2,6,9,16,21,23,26]
private noncomputable def box160 : List (Fin 29) := [2,6,12,16,19,21,26]
private noncomputable def box161 : List (Fin 29) := [2,6,11,13,22,24,26]
private noncomputable def box162 : List (Fin 29) := [2,5,8,14,21,26,27]
private noncomputable def box163 : List (Fin 29) := [1,4,7,18,22,26,28]
private noncomputable def box164 : List (Fin 29) := [2,4,8,16,22,25,27]
private noncomputable def box165 : List (Fin 29) := [2,6,8,17,21,25,26]
private noncomputable def box166 : List (Fin 29) := [3,5,6,15,21,25,28]
private noncomputable def box167 : List (Fin 29) := [4,5,7,13,22,25,27]
private noncomputable def box168 : List (Fin 29) := [2,6,7,17,20,25,27]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(58,box148),(29,box149),(493,box150),(232,box151),(10498,box22),(13572,box147),(1102,box152),(6815,box21),(10411,box20),(2233,box153),(2146,box154),(1247,box155),(2552,box156),(928,box157),(2204,box158),(2175,box159),(1856,box160),(696,box161),(1044,box162),(1508,box163),(638,box164),(580,box165),(29,box166),(116,box167),(2436,box168)] [] 15834
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box169 : List (Fin 29) := [2,4,6,9,14,26,28]
private noncomputable def pos27 := box169 :: pos25
private noncomputable def neg27 := box169 :: neg0
private noncomputable def mask27 := fullMask 1 box169 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box169 ||| a) eq25
private noncomputable def box170 : List (Fin 29) := [1,5,13,16,20,22,27]
private noncomputable def box171 : List (Fin 29) := [1,5,13,18,19,24,26]
private noncomputable def box172 : List (Fin 29) := [1,5,8,15,19,26,28]
private noncomputable def box173 : List (Fin 29) := [4,9,10,12,15,20,28]
private noncomputable def box174 : List (Fin 29) := [3,8,9,14,18,23,25]
private noncomputable def box175 : List (Fin 29) := [2,9,12,17,20,21,23]
private noncomputable def box176 : List (Fin 29) := [1,5,12,15,20,23,27]
private noncomputable def box177 : List (Fin 29) := [2,8,11,15,19,22,24]
private noncomputable def box178 : List (Fin 29) := [2,8,13,15,17,19,27]
private noncomputable def box179 : List (Fin 29) := [4,8,11,13,17,19,26]
private noncomputable def box180 : List (Fin 29) := [5,7,11,13,17,19,26]
private noncomputable def box181 : List (Fin 29) := [6,8,12,13,17,19,24]
private noncomputable def box182 : List (Fin 29) := [3,10,12,15,19,20,23]
private noncomputable def box183 : List (Fin 29) := [3,9,11,14,17,20,25]
private noncomputable def box184 : List (Fin 29) := [3,10,13,15,17,21,23]
private noncomputable def box185 : List (Fin 29) := [3,8,11,15,17,22,24]
private noncomputable def box186 : List (Fin 29) := [3,7,9,13,17,23,27]
private noncomputable def box187 : List (Fin 29) := [3,8,13,14,19,20,24]
private noncomputable def box188 : List (Fin 29) := [3,7,12,13,20,21,25]
private noncomputable def box189 : List (Fin 29) := [3,8,11,13,20,22,24]
private noncomputable def box190 : List (Fin 29) := [3,5,12,17,19,23,24]
private noncomputable def box191 : List (Fin 29) := [1,6,13,17,19,21,27]
private noncomputable def box192 : List (Fin 29) := [1,5,12,16,19,23,27]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(174,box170),(3393,box171),(87,box172),(464,box173),(33495,box169),(1334,box174),(493,box175),(4727,box22),(34046,box21),(17400,box176),(3625,box177),(1160,box178),(87,box179),(1711,box180),(1015,box136),(2262,box181),(435,box182),(1682,box183),(2813,box184),(12789,box185),(1305,box186),(2262,box187),(1711,box188),(14152,box189),(290,box190),(3016,box191),(14703,box192)] [] 38773
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box193 : List (Fin 29) := [2,3,9,12,17,24,27]
private noncomputable def pos29 := box193 :: pos27
private noncomputable def neg29 := box193 :: neg0
private noncomputable def mask29 := fullMask 1 box193 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box193 ||| a) eq27
private noncomputable def box194 : List (Fin 29) := [1,5,12,16,18,24,27]
private noncomputable def box195 : List (Fin 29) := [1,5,13,15,18,22,28]
private noncomputable def box196 : List (Fin 29) := [5,6,11,14,15,22,26]
private noncomputable def box197 : List (Fin 29) := [3,6,8,13,20,23,27]
private noncomputable def box198 : List (Fin 29) := [2,8,13,14,20,21,24]
private noncomputable def box199 : List (Fin 29) := [6,8,11,14,15,20,24]
private noncomputable def box200 : List (Fin 29) := [4,6,10,14,16,22,26]
private noncomputable def box201 : List (Fin 29) := [1,5,9,15,20,23,28]
private noncomputable def box202 : List (Fin 29) := [2,6,12,15,17,23,26]
private noncomputable def box203 : List (Fin 29) := [3,5,8,16,21,23,26]
private noncomputable def box204 : List (Fin 29) := [5,7,12,14,17,20,23]
private noncomputable def box205 : List (Fin 29) := [3,6,8,14,20,24,26]
private noncomputable def box206 : List (Fin 29) := [4,6,8,14,19,22,26]
private noncomputable def box207 : List (Fin 29) := [1,8,13,15,17,23,26]
private noncomputable def box208 : List (Fin 29) := [5,7,12,14,15,20,25]
private noncomputable def box209 : List (Fin 29) := [5,8,11,13,15,20,25]
private noncomputable def box210 : List (Fin 29) := [2,5,14,15,20,21,26]
private noncomputable def box211 : List (Fin 29) := [1,5,8,15,19,25,28]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(203,box194),(348,box195),(5336,box21),(4814,box193),(841,box196),(870,box197),(29,box198),(812,box199),(174,box200),(3741,box22),(1450,box201),(377,box202),(174,box203),(348,box204),(29,box205),(2784,box206),(348,box207),(203,box208),(493,box209),(667,box210),(348,box211)] [] 5887
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box212 : List (Fin 29) := [5,7,8,12,16,18,23]
private noncomputable def pos31 := box212 :: pos29
private noncomputable def neg31 := box212 :: neg0
private noncomputable def mask31 := fullMask 1 box212 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box212 ||| a) eq29
private noncomputable def box213 : List (Fin 29) := [3,6,9,13,19,23,26]
private noncomputable def box214 : List (Fin 29) := [3,8,9,14,17,21,26]
private noncomputable def box215 : List (Fin 29) := [2,6,12,14,17,24,26]
private noncomputable def box216 : List (Fin 29) := [2,8,13,14,17,23,24]
private noncomputable def box217 : List (Fin 29) := [2,9,13,15,17,20,24]
private noncomputable def box218 : List (Fin 29) := [2,3,9,16,20,24,28]
private noncomputable def box219 : List (Fin 29) := [1,3,11,15,23,26,27]
private noncomputable def box220 : List (Fin 29) := [1,4,11,15,21,24,27]
private noncomputable def box221 : List (Fin 29) := [1,3,9,15,21,26,28]
private noncomputable def box222 : List (Fin 29) := [2,3,11,15,21,25,27]
private noncomputable def box223 : List (Fin 29) := [2,3,8,15,20,26,28]
private noncomputable def box224 : List (Fin 29) := [2,6,10,15,20,21,26]
private noncomputable def box225 : List (Fin 29) := [2,4,10,15,19,24,27]
private noncomputable def box226 : List (Fin 29) := [1,3,10,17,22,25,27]
private noncomputable def box227 : List (Fin 29) := [1,8,11,15,17,24,26]
private noncomputable def box228 : List (Fin 29) := [3,6,10,15,17,23,25]
private noncomputable def box229 : List (Fin 29) := [2,4,9,15,20,25,27]
private noncomputable def box230 : List (Fin 29) := [2,3,12,17,21,25,26]
private noncomputable def box231 : List (Fin 29) := [2,6,12,15,19,21,25]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(2146,box21),(638,box213),(1131,box214),(1769,box215),(116,box216),(348,box217),(4988,box22),(3944,box212),(87,box218),(58,box219),(319,box220),(261,box221),(667,box222),(754,box223),(1276,box224),(3074,box20),(232,box225),(1189,box226),(145,box227),(1247,box228),(551,box229),(58,box230),(232,box231)] [] 6090
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box232 : List (Fin 29) := [3,6,8,14,19,23,25]
private noncomputable def box233 : List (Fin 29) := [4,7,10,12,16,21,26]
private noncomputable def box234 : List (Fin 29) := [2,7,10,14,16,23,26]
private noncomputable def box235 : List (Fin 29) := [2,5,8,12,18,25,28]
private noncomputable def box236 : List (Fin 29) := [2,7,10,15,17,21,25]
private noncomputable def box237 : List (Fin 29) := [2,6,9,13,20,23,26]
private noncomputable def box238 : List (Fin 29) := [3,6,12,14,16,20,26]
private noncomputable def box239 : List (Fin 29) := [3,5,11,15,17,20,26]
private noncomputable def box240 : List (Fin 29) := [1,8,12,14,17,23,25]
private noncomputable def box241 : List (Fin 29) := [3,6,9,12,17,24,27]
private noncomputable def box242 : List (Fin 29) := [2,7,10,14,18,23,24]
private noncomputable def box243 : List (Fin 29) := [1,4,8,15,20,24,28]
private noncomputable def box244 : List (Fin 29) := [1,5,8,15,21,24,27]
private noncomputable def box245 : List (Fin 29) := [4,6,9,13,17,23,25]
private noncomputable def box246 : List (Fin 29) := [3,8,12,14,17,20,23]
private noncomputable def box247 : List (Fin 29) := [2,6,9,15,18,22,26]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(29,box232),(319,box22),(87,box20),(29,box233),(87,box234),(58,box235),(29,box236),(232,box21),(58,box237),(58,box238),(87,box239),(29,box240),(145,box241),(29,box242),(58,box76),(29,box243),(116,box244),(29,box245),(87,box246),(87,box247)] [] 406
private theorem checked33 : leaf33.checkCount tally 6 376740 mask31 pos31 neg0 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq31 checked33
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg0 := SignCertificate.splitExcludes box212 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg0 := SignCertificate.splitExcludes box193 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg0 := SignCertificate.splitExcludes box169 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg0 := SignCertificate.splitExcludes box147 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg0 := SignCertificate.splitExcludes box126 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg0 := SignCertificate.splitExcludes box120 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg0 := SignCertificate.splitExcludes box115 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg0 := SignCertificate.splitExcludes box109 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box100 (by decide) ok17 ok16
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box39 (by decide) ok15 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box33 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box29 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box23 (by decide) ok3 ok2
private noncomputable def box248 : List (Fin 29) := [1,3,5,8,22,23,27]
private noncomputable def pos34 := box248 :: pos0
private noncomputable def neg34 := box248 :: seedNeg
private noncomputable def mask34 := fullMask 1 box248 ||| mask0
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box248 ||| a) eq0
private noncomputable def box249 : List (Fin 29) := [4,9,12,13,17,20,26]
private noncomputable def box250 : List (Fin 29) := [6,9,14,15,17,19,24]
private noncomputable def box251 : List (Fin 29) := [2,6,13,14,17,23,28]
private noncomputable def box252 : List (Fin 29) := [2,6,11,15,17,23,28]
private noncomputable def box253 : List (Fin 29) := [4,11,12,14,15,19,28]
private noncomputable def box254 : List (Fin 29) := [6,9,12,14,15,20,26]
private noncomputable def box255 : List (Fin 29) := [2,11,14,15,19,20,26]
private noncomputable def box256 : List (Fin 29) := [2,6,11,13,18,24,28]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(232,box248),(203,box21),(116,box249),(29,box250),(29,box251),(29,box252),(58,box253),(29,box254),(58,box255),(58,box256)] [] 203
private theorem checked35 : leaf35.checkCount tally 6 376740 mask0 pos0 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos0 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq0 checked35
private noncomputable def box257 : List (Fin 29) := [0,9,13,15,17,19,25]
private noncomputable def pos36 := box257 :: pos34
private noncomputable def neg36 := box257 :: seedNeg
private noncomputable def mask36 := fullMask 1 box257 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box257 ||| a) eq34
private noncomputable def box258 : List (Fin 29) := [0,3,7,17,22,24,27]
private noncomputable def pos37 := box258 :: pos34
private noncomputable def neg37 := box258 :: neg36
private noncomputable def mask37 := fullMask 1 box258 ||| mask34
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box258 ||| a) eq34
private noncomputable def box259 : List (Fin 29) := [1,4,7,14,18,21,25]
private noncomputable def pos38 := box259 :: pos34
private noncomputable def neg38 := box259 :: neg37
private noncomputable def mask38 := fullMask 1 box259 ||| mask34
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box259 ||| a) eq34
private noncomputable def box260 : List (Fin 29) := [2,7,12,13,18,22,28]
private noncomputable def box261 : List (Fin 29) := [4,8,10,11,16,23,28]
private noncomputable def box262 : List (Fin 29) := [3,6,10,12,17,24,28]
private noncomputable def box263 : List (Fin 29) := [3,8,12,13,15,22,28]
private noncomputable def box264 : List (Fin 29) := [3,7,10,12,16,24,28]
private noncomputable def box265 : List (Fin 29) := [3,6,10,13,17,23,28]
private noncomputable def box266 : List (Fin 29) := [6,10,11,12,20,22,24]
private noncomputable def box267 : List (Fin 29) := [5,6,10,12,16,23,28]
private noncomputable def box268 : List (Fin 29) := [2,8,11,12,22,23,27]
private noncomputable def box269 : List (Fin 29) := [3,6,11,12,20,23,27]
private noncomputable def box270 : List (Fin 29) := [2,10,11,13,16,23,28]
private noncomputable def box271 : List (Fin 29) := [2,8,11,12,17,24,28]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box260),(957,box259),(87,box258),(58,box261),(290,box257),(116,box262),(29,box263),(58,box264),(87,box265),(87,box266),(29,box267),(29,box268),(232,box269),(261,box20),(174,box270),(29,box271)] [(29,box10)] 609
private theorem checked39 : leaf39.checkCount tally 6 376740 mask34 pos34 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos34 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq34 checked39
private noncomputable def box272 : List (Fin 29) := [3,5,8,12,13,20,26]
private noncomputable def pos40 := box272 :: pos38
private noncomputable def neg40 := box272 :: neg37
private noncomputable def mask40 := fullMask 1 box272 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box272 ||| a) eq38
private noncomputable def box273 : List (Fin 29) := [4,6,11,15,22,23,24]
private noncomputable def box274 : List (Fin 29) := [1,6,10,15,21,24,28]
private noncomputable def box275 : List (Fin 29) := [2,8,11,14,16,23,28]
private noncomputable def box276 : List (Fin 29) := [2,6,10,14,18,23,28]
private noncomputable def box277 : List (Fin 29) := [2,6,11,14,19,22,28]
private noncomputable def box278 : List (Fin 29) := [2,6,10,15,19,23,27]
private noncomputable def box279 : List (Fin 29) := [2,4,11,16,21,23,28]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(145,box258),(203,box272),(145,box21),(87,box257),(29,box273),(29,box274),(29,box275),(29,box276),(87,box277),(29,box278),(29,box279)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box280 : List (Fin 29) := [4,8,10,12,13,16,21]
private noncomputable def pos42 := box280 :: pos40
private noncomputable def neg42 := box280 :: neg37
private noncomputable def mask42 := fullMask 1 box280 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box280 ||| a) eq40
private noncomputable def box281 : List (Fin 29) := [4,5,9,15,18,22,28]
private noncomputable def box282 : List (Fin 29) := [2,6,11,17,19,23,26]
private noncomputable def box283 : List (Fin 29) := [2,6,11,15,19,24,26]
private noncomputable def box284 : List (Fin 29) := [2,9,11,14,18,20,28]
private noncomputable def box285 : List (Fin 29) := [2,6,13,15,19,23,26]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(812,box258),(87,box281),(841,box280),(493,box282),(58,box283),(58,box284),(667,box20),(145,box257),(203,box285)] [] 812
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box286 : List (Fin 29) := [2,6,10,11,17,19,23]
private noncomputable def pos44 := box286 :: pos42
private noncomputable def neg44 := box286 :: neg37
private noncomputable def mask44 := fullMask 1 box286 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box286 ||| a) eq42
private noncomputable def box287 : List (Fin 29) := [3,4,13,15,16,26,28]
private noncomputable def box288 : List (Fin 29) := [4,8,12,14,15,22,26]
private noncomputable def box289 : List (Fin 29) := [3,4,8,13,21,26,28]
private noncomputable def box290 : List (Fin 29) := [3,8,11,13,16,22,27]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(58,box258),(203,box286),(29,box287),(145,box21),(87,box288),(203,box20),(87,box289),(29,box290)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box291 : List (Fin 29) := [3,5,9,12,14,20,24]
private noncomputable def pos46 := box291 :: pos44
private noncomputable def neg46 := box291 :: neg37
private noncomputable def mask46 := fullMask 1 box291 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box291 ||| a) eq44
private noncomputable def box292 : List (Fin 29) := [2,6,13,14,19,22,27]
private noncomputable def box293 : List (Fin 29) := [2,4,8,13,22,27,28]
private noncomputable def box294 : List (Fin 29) := [2,6,10,13,19,23,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(29,box292),(145,box258),(232,box291),(29,box104),(29,box257),(203,box21),(29,box293),(145,box294)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box295 : List (Fin 29) := [2,3,4,8,20,24,28]
private noncomputable def pos48 := box295 :: pos46
private noncomputable def neg48 := box295 :: neg37
private noncomputable def mask48 : Nat := unionDigits% 29 1 1 seedMask [0,4,11,13,19,22,28] [1,3,5,8,22,23,27] [1,4,7,14,18,21,25] [3,5,8,12,13,20,26] [4,8,10,12,13,16,21] [2,6,10,11,17,19,23] [3,5,9,12,14,20,24] [2,3,4,8,20,24,28]
private theorem cached48 : fullMask 1 box295 ||| mask46 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box295 ||| a) eq46).trans cached48
private noncomputable def box296 : List (Fin 29) := [2,6,10,19,22,23,25]
private noncomputable def box297 : List (Fin 29) := [2,6,10,17,18,25,26]
private noncomputable def box298 : List (Fin 29) := [3,6,12,13,21,24,25]
private noncomputable def box299 : List (Fin 29) := [1,6,11,14,19,24,28]
private noncomputable def box300 : List (Fin 29) := [2,5,14,18,19,21,27]
private noncomputable def box301 : List (Fin 29) := [5,9,12,14,17,22,23]
private noncomputable def box302 : List (Fin 29) := [6,8,12,14,18,21,23]
private noncomputable def box303 : List (Fin 29) := [5,9,12,13,14,22,27]
private noncomputable def box304 : List (Fin 29) := [6,9,11,12,14,23,27]
private noncomputable def box305 : List (Fin 29) := [1,6,10,14,21,26,27]
private noncomputable def box306 : List (Fin 29) := [5,7,12,13,15,23,26]
private noncomputable def box307 : List (Fin 29) := [5,6,12,14,16,22,26]
private noncomputable def box308 : List (Fin 29) := [5,6,7,14,21,23,27]
private noncomputable def box309 : List (Fin 29) := [5,6,11,14,15,23,27]
private noncomputable def box310 : List (Fin 29) := [1,6,12,15,22,23,27]
private noncomputable def box311 : List (Fin 29) := [5,6,10,13,18,22,26]
private noncomputable def box312 : List (Fin 29) := [5,6,10,11,19,23,27]
private noncomputable def box313 : List (Fin 29) := [4,6,9,12,19,23,27]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(58,box296),(29,box297),(116,box298),(116,box299),(29,box300),(3741,box295),(1073,box301),(116,box302),(3509,box21),(2755,box257),(812,box303),(348,box304),(377,box305),(116,box20),(87,box306),(348,box307),(261,box308),(174,box309),(841,box310),(174,box311),(783,box312),(116,box313)] [] 3857
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box314 : List (Fin 29) := [4,6,8,12,13,16,26]
private noncomputable def pos50 := box314 :: pos48
private noncomputable def neg50 := box314 :: neg37
private noncomputable def mask50 := fullMask 1 box314 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box314 ||| a) eq48
private noncomputable def box315 : List (Fin 29) := [3,9,11,12,18,21,27]
private noncomputable def box316 : List (Fin 29) := [3,5,10,15,18,21,28]
private noncomputable def box317 : List (Fin 29) := [1,4,11,20,22,23,28]
private noncomputable def box318 : List (Fin 29) := [2,9,11,14,19,21,26]
private noncomputable def box319 : List (Fin 29) := [2,6,11,15,17,22,28]
private noncomputable def box320 : List (Fin 29) := [2,5,9,14,20,23,28]
private noncomputable def box321 : List (Fin 29) := [2,5,11,14,18,23,28]
private noncomputable def box322 : List (Fin 29) := [3,9,10,15,19,22,24]
private noncomputable def box323 : List (Fin 29) := [3,10,12,15,19,22,23]
private noncomputable def box324 : List (Fin 29) := [4,9,11,15,19,21,23]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(493,box258),(29,box315),(551,box314),(29,box316),(29,box317),(377,box21),(232,box257),(58,box318),(29,box319),(87,box20),(87,box320),(435,box321),(29,box322),(29,box323),(29,box324)] [] 609
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box325 : List (Fin 29) := [2,4,8,11,15,23,28]
private noncomputable def pos52 := box325 :: pos50
private noncomputable def neg52 := box325 :: neg37
private noncomputable def mask52 := fullMask 1 box325 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box325 ||| a) eq50
private noncomputable def box326 : List (Fin 29) := [4,5,10,15,20,22,26]
private noncomputable def box327 : List (Fin 29) := [5,6,10,12,18,24,26]
private noncomputable def box328 : List (Fin 29) := [5,6,11,14,19,20,26]
private noncomputable def box329 : List (Fin 29) := [5,6,11,12,19,21,27]
private noncomputable def box330 : List (Fin 29) := [3,6,12,13,20,22,26]
private noncomputable def box331 : List (Fin 29) := [4,9,11,13,18,22,24]
private noncomputable def box332 : List (Fin 29) := [4,6,13,14,20,22,24]
private noncomputable def box333 : List (Fin 29) := [3,6,10,14,18,22,27]
private noncomputable def box334 : List (Fin 29) := [3,6,10,13,19,22,27]
private noncomputable def box335 : List (Fin 29) := [3,6,12,14,19,21,26]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(29,box326),(203,box257),(116,box258),(406,box325),(29,box327),(29,box328),(29,box329),(290,box21),(203,box20),(116,box330),(29,box331),(29,box332),(29,box333),(29,box334),(116,box335)] [] 406
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box336 : List (Fin 29) := [4,6,8,12,16,19,23]
private noncomputable def pos54 := box336 :: pos52
private noncomputable def neg54 := box336 :: neg37
private noncomputable def mask54 := fullMask 1 box336 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box336 ||| a) eq52
private noncomputable def box337 : List (Fin 29) := [2,3,11,14,20,26,28]
private noncomputable def box338 : List (Fin 29) := [1,5,9,13,21,26,28]
private noncomputable def box339 : List (Fin 29) := [2,7,11,14,18,22,26]
private noncomputable def box340 : List (Fin 29) := [2,8,10,13,15,25,28]
private noncomputable def box341 : List (Fin 29) := [3,5,11,13,18,22,28]
private noncomputable def box342 : List (Fin 29) := [2,5,9,11,22,25,28]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(174,box258),(116,box21),(203,box257),(406,box336),(174,box337),(87,box338),(232,box20),(145,box339),(58,box340),(58,box341),(29,box342)] [] 406
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box343 : List (Fin 29) := [3,5,6,8,19,22,26]
private noncomputable def pos56 := box343 :: pos54
private noncomputable def neg56 := box343 :: neg37
private noncomputable def mask56 := fullMask 1 box343 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box343 ||| a) eq54
private noncomputable def box344 : List (Fin 29) := [4,7,10,14,15,23,26]
private noncomputable def box345 : List (Fin 29) := [1,4,12,15,20,24,28]
private noncomputable def box346 : List (Fin 29) := [2,8,11,14,17,20,27]
private noncomputable def box347 : List (Fin 29) := [2,4,12,14,18,24,28]
private noncomputable def box348 : List (Fin 29) := [1,10,12,13,18,23,27]
private noncomputable def box349 : List (Fin 29) := [2,9,11,13,16,22,27]
private noncomputable def box350 : List (Fin 29) := [1,10,11,14,16,23,28]
private noncomputable def box351 : List (Fin 29) := [1,7,10,14,20,23,27]
private noncomputable def box352 : List (Fin 29) := [4,8,11,14,17,21,24]
private noncomputable def box353 : List (Fin 29) := [2,7,12,14,21,23,24]
private noncomputable def box354 : List (Fin 29) := [2,7,11,13,17,23,27]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(29,box258),(29,box344),(609,box343),(348,box21),(319,box345),(261,box257),(145,box346),(174,box347),(87,box348),(145,box349),(116,box350),(58,box351),(58,box352),(29,box353),(116,box354)] [] 609
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box355 : List (Fin 29) := [2,5,11,12,16,20,26]
private noncomputable def pos58 := box355 :: pos56
private noncomputable def neg58 := box355 :: neg37
private noncomputable def mask58 := fullMask 1 box355 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box355 ||| a) eq56
private noncomputable def box356 : List (Fin 29) := [4,6,9,14,15,23,28]
private noncomputable def box357 : List (Fin 29) := [4,8,10,13,19,21,24]
private noncomputable def box358 : List (Fin 29) := [4,6,10,14,18,22,25]
private noncomputable def box359 : List (Fin 29) := [1,6,13,14,19,22,28]
private noncomputable def box360 : List (Fin 29) := [3,6,10,13,19,21,27]
private noncomputable def box361 : List (Fin 29) := [3,6,8,13,18,23,28]
private noncomputable def box362 : List (Fin 29) := [1,4,8,15,22,25,28]
private noncomputable def box363 : List (Fin 29) := [1,9,10,14,19,21,28]
private noncomputable def box364 : List (Fin 29) := [4,8,10,13,14,23,27]
private noncomputable def box365 : List (Fin 29) := [1,6,9,14,21,23,28]
private noncomputable def box366 : List (Fin 29) := [1,8,10,14,19,23,27]
private noncomputable def box367 : List (Fin 29) := [1,8,10,15,19,22,27]
private noncomputable def box368 : List (Fin 29) := [3,6,8,15,19,22,27]
private noncomputable def box369 : List (Fin 29) := [3,7,10,14,19,23,24]
private noncomputable def box370 : List (Fin 29) := [4,7,10,13,15,20,28]
private noncomputable def box371 : List (Fin 29) := [3,6,8,14,18,23,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(1827,box355),(1160,box258),(580,box21),(725,box257),(580,box356),(609,box357),(116,box358),(58,box359),(87,box360),(232,box361),(406,box362),(58,box363),(87,box364),(464,box365),(145,box366),(58,box367),(29,box368),(58,box369),(29,box370),(261,box371)] [] 1827
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box372 : List (Fin 29) := [1,8,10,13,16,21,23]
private noncomputable def pos60 := box372 :: pos58
private noncomputable def neg60 := box372 :: neg37
private noncomputable def mask60 := fullMask 1 box372 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box372 ||| a) eq58
private noncomputable def box373 : List (Fin 29) := [2,4,10,12,22,26,27]
private noncomputable def box374 : List (Fin 29) := [3,7,9,15,19,21,25]
private noncomputable def box375 : List (Fin 29) := [2,6,9,11,18,25,28]
private noncomputable def box376 : List (Fin 29) := [2,6,11,12,18,23,28]
private noncomputable def box377 : List (Fin 29) := [4,6,11,12,19,22,26]
private noncomputable def box378 : List (Fin 29) := [3,5,12,15,18,20,27]
private noncomputable def box379 : List (Fin 29) := [4,6,12,14,17,20,26]
private noncomputable def box380 : List (Fin 29) := [4,6,11,15,18,20,25]
private noncomputable def box381 : List (Fin 29) := [2,5,9,17,19,24,26]
private noncomputable def box382 : List (Fin 29) := [2,5,7,15,18,25,28]
private noncomputable def box383 : List (Fin 29) := [2,5,6,15,19,26,28]
private noncomputable def box384 : List (Fin 29) := [2,5,7,14,18,26,28]
private noncomputable def box385 : List (Fin 29) := [3,4,9,12,19,25,28]
private noncomputable def box386 : List (Fin 29) := [3,11,12,14,15,20,26]
private noncomputable def box387 : List (Fin 29) := [2,5,12,15,19,20,28]
private noncomputable def box388 : List (Fin 29) := [2,6,7,11,20,26,28]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(290,box373),(870,box20),(203,box374),(667,box257),(1914,box258),(493,box375),(203,box376),(3654,box372),(841,box377),(377,box378),(406,box379),(1160,box380),(261,box381),(174,box382),(290,box383),(1102,box384),(754,box385),(203,box386),(377,box387),(58,box388)] [] 3451
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box389 : List (Fin 29) := [1,2,6,13,20,26,28]
private noncomputable def pos62 := box389 :: pos60
private noncomputable def neg62 := box389 :: neg37
private noncomputable def mask62 := fullMask 1 box389 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box389 ||| a) eq60
private noncomputable def box390 : List (Fin 29) := [3,8,11,15,17,20,24]
private noncomputable def box391 : List (Fin 29) := [3,7,11,15,17,21,24]
private noncomputable def box392 : List (Fin 29) := [2,5,9,15,19,22,27]
private noncomputable def box393 : List (Fin 29) := [4,6,10,12,19,23,25]
private noncomputable def box394 : List (Fin 29) := [4,8,11,13,15,22,25]
private noncomputable def box395 : List (Fin 29) := [4,6,9,11,16,23,28]
private noncomputable def box396 : List (Fin 29) := [4,8,11,12,19,22,24]
private noncomputable def box397 : List (Fin 29) := [5,8,9,12,14,23,27]
private noncomputable def box398 : List (Fin 29) := [4,5,8,12,19,24,27]
private noncomputable def box399 : List (Fin 29) := [3,5,10,14,18,23,26]
private noncomputable def box400 : List (Fin 29) := [3,5,9,14,18,22,27]
private noncomputable def box401 : List (Fin 29) := [1,5,12,15,19,23,27]
private noncomputable def box402 : List (Fin 29) := [3,8,11,14,17,21,24]
private noncomputable def box403 : List (Fin 29) := [4,7,10,14,17,22,24]
private noncomputable def box404 : List (Fin 29) := [4,9,11,15,16,22,23]
private noncomputable def box405 : List (Fin 29) := [4,8,12,14,17,21,23]
private noncomputable def box406 : List (Fin 29) := [3,7,11,12,16,22,27]
private noncomputable def box407 : List (Fin 29) := [4,8,12,15,18,19,23]
private noncomputable def box408 : List (Fin 29) := [3,5,11,12,17,23,28]
private noncomputable def box409 : List (Fin 29) := [3,7,10,12,16,23,27]
private noncomputable def box410 : List (Fin 29) := [4,9,12,15,17,19,23]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(1305,box21),(464,box257),(1769,box389),(232,box390),(145,box391),(261,box392),(145,box393),(116,box394),(116,box395),(377,box396),(261,box397),(406,box398),(232,box258),(29,box20),(261,box399),(406,box400),(261,box401),(435,box402),(174,box403),(435,box404),(145,box405),(29,box406),(58,box407),(145,box408),(145,box409),(58,box410)] [] 2030
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box411 : List (Fin 29) := [1,6,10,12,16,24,28]
private noncomputable def pos64 := box411 :: pos62
private noncomputable def neg64 := box411 :: neg37
private noncomputable def mask64 : Nat := unionDigits% 29 1 1 mask48 [4,6,8,12,13,16,26] [2,4,8,11,15,23,28] [4,6,8,12,16,19,23] [3,5,6,8,19,22,26] [2,5,11,12,16,20,26] [1,8,10,13,16,21,23] [1,2,6,13,20,26,28] [1,6,10,12,16,24,28]
private theorem cached64 : fullMask 1 box411 ||| mask62 = mask64 := by decide +kernel
private theorem eq64 : fullUnion 1 pos64 = mask64 := (congrArg (fun a => fullMask 1 box411 ||| a) eq62).trans cached64
private noncomputable def box412 : List (Fin 29) := [2,5,11,14,18,21,27]
private noncomputable def box413 : List (Fin 29) := [4,5,9,13,17,20,28]
private noncomputable def box414 : List (Fin 29) := [1,5,10,17,19,23,26]
private noncomputable def box415 : List (Fin 29) := [2,6,9,13,19,23,26]
private noncomputable def box416 : List (Fin 29) := [4,8,11,13,15,19,26]
private noncomputable def box417 : List (Fin 29) := [1,6,8,12,20,24,28]
private noncomputable def box418 : List (Fin 29) := [3,6,8,15,17,22,26]
private noncomputable def box419 : List (Fin 29) := [2,4,11,14,18,23,27]
private noncomputable def box420 : List (Fin 29) := [2,4,9,16,18,23,27]
private noncomputable def box421 : List (Fin 29) := [1,4,11,15,20,22,28]
private noncomputable def box422 : List (Fin 29) := [2,4,11,15,20,23,25]
private noncomputable def box423 : List (Fin 29) := [1,5,9,15,18,23,28]
private noncomputable def box424 : List (Fin 29) := [1,5,9,14,19,23,28]
private noncomputable def box425 : List (Fin 29) := [3,4,9,14,19,22,27]
private noncomputable def box426 : List (Fin 29) := [3,5,11,14,17,20,27]
private noncomputable def box427 : List (Fin 29) := [3,8,9,12,17,22,26]
private noncomputable def box428 : List (Fin 29) := [2,5,12,14,18,22,26]
private noncomputable def box429 : List (Fin 29) := [3,7,9,13,17,21,26]
private noncomputable def box430 : List (Fin 29) := [3,5,12,14,17,21,26]
private noncomputable def box431 : List (Fin 29) := [3,8,12,13,15,20,26]
private noncomputable def box432 : List (Fin 29) := [2,8,9,13,19,21,26]
private noncomputable def box433 : List (Fin 29) := [3,6,11,13,17,22,25]
private noncomputable def box434 : List (Fin 29) := [5,8,12,13,17,20,22]
private noncomputable def box435 : List (Fin 29) := [4,6,8,13,17,21,27]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(10817,box258),(5771,box412),(609,box413),(609,box414),(4640,box415),(870,box257),(7569,box416),(5133,box417),(13195,box411),(17458,box21),(4611,box418),(2001,box419),(609,box420),(812,box421),(11890,box422),(2117,box20),(1450,box423),(10063,box424),(5133,box425),(2175,box426),(406,box427),(3973,box428),(2987,box429),(29,box430),(4060,box431),(2378,box432),(1044,box433),(4466,box434),(2639,box435)] [] 31262
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box436 : List (Fin 29) := [1,5,9,14,19,23,25]
private noncomputable def box437 : List (Fin 29) := [1,5,9,12,19,24,27]
private noncomputable def box438 : List (Fin 29) := [1,4,13,15,16,22,27]
private noncomputable def box439 : List (Fin 29) := [2,5,8,12,19,23,26]
private noncomputable def box440 : List (Fin 29) := [3,7,11,13,17,20,21]
private noncomputable def box441 : List (Fin 29) := [0,6,8,17,18,23,28]
private noncomputable def box442 : List (Fin 29) := [0,6,9,12,21,24,28]
private noncomputable def box443 : List (Fin 29) := [3,8,9,10,15,24,25]
private noncomputable def box444 : List (Fin 29) := [4,8,10,12,17,18,23]
private noncomputable def box445 : List (Fin 29) := [3,4,7,10,18,25,27]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(203,box436),(29,box437),(145,box438),(29,box439),(145,box440),(87,box441),(116,box442),(29,box443),(29,box444),(29,box445)] [] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask64 pos64 neg37 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq64 checked66
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg37 := SignCertificate.splitExcludes box411 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg37 := SignCertificate.splitExcludes box389 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg37 := SignCertificate.splitExcludes box372 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg37 := SignCertificate.splitExcludes box355 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg37 := SignCertificate.splitExcludes box343 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg37 := SignCertificate.splitExcludes box336 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg37 := SignCertificate.splitExcludes box325 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg37 := SignCertificate.splitExcludes box314 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg37 := SignCertificate.splitExcludes box295 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg37 := SignCertificate.splitExcludes box291 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg37 := SignCertificate.splitExcludes box286 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg37 := SignCertificate.splitExcludes box280 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg37 := SignCertificate.splitExcludes box272 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos34 neg37 := SignCertificate.splitExcludes box259 (by decide) ok40 ok39
private noncomputable def box446 : List (Fin 29) := [2,3,6,11,19,23,28]
private noncomputable def pos67 := box446 :: pos37
private noncomputable def neg67 := box446 :: neg36
private noncomputable def mask67 := fullMask 1 box446 ||| mask37
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box446 ||| a) eq37
private noncomputable def box447 : List (Fin 29) := [5,8,10,12,15,22,27]
private noncomputable def box448 : List (Fin 29) := [4,5,12,15,18,22,26]
private noncomputable def box449 : List (Fin 29) := [4,8,13,15,17,20,24]
private noncomputable def box450 : List (Fin 29) := [4,7,12,13,17,22,25]
private noncomputable def box451 : List (Fin 29) := [3,7,12,13,17,21,27]
private noncomputable def box452 : List (Fin 29) := [4,8,11,13,16,21,26]
private noncomputable def box453 : List (Fin 29) := [5,7,8,13,17,23,27]
private noncomputable def box454 : List (Fin 29) := [4,8,12,14,15,21,26]
private noncomputable def box455 : List (Fin 29) := [3,5,12,14,17,24,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(290,box20),(406,box446),(377,box21),(29,box447),(145,box257),(29,box448),(58,box449),(116,box450),(29,box451),(29,box452),(29,box453),(116,box454),(29,box455)] [] 406
private theorem checked68 : leaf68.checkCount tally 6 376740 mask37 pos37 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos37 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq37 checked68
private noncomputable def box456 : List (Fin 29) := [0,8,9,14,18,21,25]
private noncomputable def pos69 := box456 :: pos67
private noncomputable def neg69 := box456 :: neg36
private noncomputable def mask69 := fullMask 1 box456 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box456 ||| a) eq67
private noncomputable def box457 : List (Fin 29) := [3,4,5,11,16,24,27]
private noncomputable def pos70 := box457 :: pos67
private noncomputable def neg70 := box457 :: neg69
private noncomputable def mask70 := fullMask 1 box457 ||| mask67
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box457 ||| a) eq67
private noncomputable def box458 : List (Fin 29) := [2,6,12,14,20,23,26]
private noncomputable def box459 : List (Fin 29) := [2,7,12,13,17,22,28]
private noncomputable def box460 : List (Fin 29) := [2,7,11,13,20,23,26]
private noncomputable def box461 : List (Fin 29) := [1,7,11,15,20,22,28]
private noncomputable def box462 : List (Fin 29) := [6,7,10,15,19,22,23]
private noncomputable def box463 : List (Fin 29) := [2,6,9,15,19,22,28]
private noncomputable def box464 : List (Fin 29) := [1,6,10,17,20,23,28]
private noncomputable def box465 : List (Fin 29) := [1,6,11,18,20,22,28]
private noncomputable def box466 : List (Fin 29) := [2,6,13,15,18,23,26]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(29,box458),(203,box457),(29,box21),(203,box456),(58,box257),(58,box459),(58,box460),(29,box461),(29,box462),(29,box463),(58,box464),(29,box465),(29,box466)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask67 pos67 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos67 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq67 checked71
private noncomputable def box467 : List (Fin 29) := [2,3,11,13,19,20,23]
private noncomputable def pos72 := box467 :: pos70
private noncomputable def neg72 := box467 :: neg69
private noncomputable def mask72 := fullMask 1 box467 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box467 ||| a) eq70
private noncomputable def box468 : List (Fin 29) := [1,6,12,15,17,26,28]
private noncomputable def box469 : List (Fin 29) := [4,5,10,15,16,22,28]
private noncomputable def box470 : List (Fin 29) := [4,5,12,15,17,22,26]
private noncomputable def box471 : List (Fin 29) := [5,7,8,16,17,22,26]
private noncomputable def box472 : List (Fin 29) := [4,7,8,11,16,26,28]
private noncomputable def box473 : List (Fin 29) := [5,6,8,11,17,25,28]
private noncomputable def box474 : List (Fin 29) := [4,7,8,12,17,23,28]
private noncomputable def box475 : List (Fin 29) := [4,6,7,15,17,24,28]
private noncomputable def box476 : List (Fin 29) := [4,6,8,13,17,25,27]
private noncomputable def box477 : List (Fin 29) := [4,6,9,12,16,26,27]
private noncomputable def leaf73 : SignCertificate.Tree 29 := .leaf [(261,box468),(87,box469),(58,box470),(522,box20),(435,box21),(406,box456),(841,box467),(29,box471),(87,box472),(116,box473),(87,box474),(174,box475),(87,box476),(174,box477)] [] 812
private theorem checked73 : leaf73.checkCount tally 6 376740 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box478 : List (Fin 29) := [3,4,8,12,15,23,26]
private noncomputable def pos74 := box478 :: pos72
private noncomputable def neg74 := box478 :: neg69
private noncomputable def mask74 := fullMask 1 box478 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box478 ||| a) eq72
private noncomputable def box479 : List (Fin 29) := [2,6,11,13,19,22,28]
private noncomputable def box480 : List (Fin 29) := [5,6,13,16,17,21,24]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(174,box479),(203,box478),(174,box20),(203,box21),(58,box257),(29,box480)] [] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box481 : List (Fin 29) := [3,5,8,11,13,20,26]
private noncomputable def pos76 := box481 :: pos74
private noncomputable def neg76 := box481 :: neg69
private noncomputable def mask76 : Nat := unionDigits% 29 1 1 seedMask [0,4,11,13,19,22,28] [1,3,5,8,22,23,27] [0,3,7,17,22,24,27] [2,3,6,11,19,23,28] [3,4,5,11,16,24,27] [2,3,11,13,19,20,23] [3,4,8,12,15,23,26] [3,5,8,11,13,20,26]
private theorem cached76 : fullMask 1 box481 ||| mask74 = mask76 := by decide +kernel
private theorem eq76 : fullUnion 1 pos76 = mask76 := (congrArg (fun a => fullMask 1 box481 ||| a) eq74).trans cached76
private noncomputable def box482 : List (Fin 29) := [1,6,11,16,18,23,28]
private noncomputable def box483 : List (Fin 29) := [2,10,11,16,18,22,24]
private noncomputable def box484 : List (Fin 29) := [2,4,12,17,20,22,28]
private noncomputable def box485 : List (Fin 29) := [1,4,12,19,23,24,27]
private noncomputable def box486 : List (Fin 29) := [1,4,13,18,21,23,28]
private noncomputable def box487 : List (Fin 29) := [2,7,12,13,15,24,28]
private noncomputable def box488 : List (Fin 29) := [2,7,12,16,19,23,24]
private noncomputable def box489 : List (Fin 29) := [2,4,11,17,18,24,28]
private noncomputable def box490 : List (Fin 29) := [2,4,14,16,18,23,28]
private noncomputable def box491 : List (Fin 29) := [2,4,15,17,19,23,27]
private noncomputable def box492 : List (Fin 29) := [1,7,12,14,19,22,28]
private noncomputable def box493 : List (Fin 29) := [1,7,10,15,17,24,28]
private noncomputable def box494 : List (Fin 29) := [2,6,10,15,17,22,28]
private noncomputable def box495 : List (Fin 29) := [2,6,9,15,17,23,28]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(58,box482),(5336,box481),(29,box483),(1856,box20),(1305,box257),(3364,box21),(609,box484),(1769,box485),(406,box486),(87,box487),(638,box488),(261,box489),(580,box490),(377,box491),(551,box492),(29,box493),(1247,box494),(841,box495)] [] 4669
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box496 : List (Fin 29) := [3,4,8,15,17,21,22]
private noncomputable def pos78 := box496 :: pos76
private noncomputable def neg78 := box496 :: neg69
private noncomputable def mask78 := fullMask 1 box496 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box496 ||| a) eq76
private noncomputable def box497 : List (Fin 29) := [1,6,11,13,18,26,28]
private noncomputable def box498 : List (Fin 29) := [3,7,12,13,19,20,26]
private noncomputable def box499 : List (Fin 29) := [2,7,11,12,15,26,28]
private noncomputable def box500 : List (Fin 29) := [2,6,11,12,19,23,28]
private noncomputable def box501 : List (Fin 29) := [2,6,12,13,19,25,26]
private noncomputable def box502 : List (Fin 29) := [3,10,12,13,16,19,27]
private noncomputable def box503 : List (Fin 29) := [1,5,10,13,20,26,28]
private noncomputable def box504 : List (Fin 29) := [2,7,10,13,16,26,27]
private noncomputable def box505 : List (Fin 29) := [1,6,10,13,19,26,28]
private noncomputable def box506 : List (Fin 29) := [3,7,10,12,16,24,27]
private noncomputable def box507 : List (Fin 29) := [4,7,11,12,16,22,26]
private noncomputable def box508 : List (Fin 29) := [2,7,11,13,18,24,26]
private noncomputable def box509 : List (Fin 29) := [4,7,12,13,17,19,26]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(203,box497),(87,box257),(783,box496),(754,box20),(29,box498),(116,box499),(493,box21),(58,box456),(377,box500),(174,box501),(29,box502),(58,box503),(58,box504),(58,box505),(29,box506),(29,box507),(87,box508),(29,box509)] [(29,box16),(58,box258)] 812
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box510 : List (Fin 29) := [1,3,5,12,20,26,28]
private noncomputable def pos80 := box510 :: pos78
private noncomputable def neg80 := box510 :: neg69
private noncomputable def mask80 := fullMask 1 box510 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box510 ||| a) eq78
private noncomputable def box511 : List (Fin 29) := [1,6,10,13,21,24,28]
private noncomputable def box512 : List (Fin 29) := [5,9,10,15,16,22,23]
private noncomputable def box513 : List (Fin 29) := [3,7,11,15,17,23,24]
private noncomputable def box514 : List (Fin 29) := [4,6,12,13,15,22,27]
private noncomputable def box515 : List (Fin 29) := [6,8,11,13,17,19,24]
private noncomputable def box516 : List (Fin 29) := [4,8,11,14,16,20,24]
private noncomputable def box517 : List (Fin 29) := [4,10,11,15,16,19,24]
private noncomputable def box518 : List (Fin 29) := [2,7,11,15,16,22,27]
private noncomputable def box519 : List (Fin 29) := [2,7,10,13,18,22,27]
private noncomputable def box520 : List (Fin 29) := [2,8,10,13,17,23,27]
private noncomputable def box521 : List (Fin 29) := [4,7,11,15,18,21,23]
private noncomputable def box522 : List (Fin 29) := [4,6,11,14,18,23,24]
private noncomputable def box523 : List (Fin 29) := [4,6,10,16,19,21,24]
private noncomputable def box524 : List (Fin 29) := [4,6,11,13,17,23,25]
private noncomputable def box525 : List (Fin 29) := [2,7,12,16,18,23,24]
private noncomputable def box526 : List (Fin 29) := [2,6,13,17,21,22,24]
private noncomputable def box527 : List (Fin 29) := [4,6,9,12,17,23,27]
private noncomputable def box528 : List (Fin 29) := [4,7,13,15,17,19,24]
private noncomputable def box529 : List (Fin 29) := [2,6,10,16,17,23,27]
private noncomputable def box530 : List (Fin 29) := [2,6,11,15,17,23,27]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(203,box511),(116,box512),(87,box20),(812,box21),(3364,box456),(203,box513),(203,box200),(174,box514),(4060,box510),(290,box515),(116,box516),(899,box517),(899,box518),(696,box519),(493,box520),(580,box521),(493,box522),(319,box523),(87,box524),(377,box525),(580,box526),(696,box527),(696,box528),(522,box529),(696,box530)] [] 4263
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box531 : List (Fin 29) := [3,6,8,12,15,19,26]
private noncomputable def pos82 := box531 :: pos80
private noncomputable def neg82 := box531 :: neg69
private noncomputable def mask82 := fullMask 1 box531 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box531 ||| a) eq80
private noncomputable def box532 : List (Fin 29) := [2,7,10,11,20,22,28]
private noncomputable def box533 : List (Fin 29) := [3,7,9,11,17,22,28]
private noncomputable def box534 : List (Fin 29) := [2,5,11,16,21,23,25]
private noncomputable def box535 : List (Fin 29) := [2,7,11,15,17,23,25]
private noncomputable def box536 : List (Fin 29) := [2,5,11,13,18,23,28]
private noncomputable def box537 : List (Fin 29) := [2,4,10,17,21,23,27]
private noncomputable def box538 : List (Fin 29) := [2,7,11,13,17,24,26]
private noncomputable def box539 : List (Fin 29) := [4,10,11,13,17,20,23]
private noncomputable def box540 : List (Fin 29) := [2,10,12,13,17,22,25]
private noncomputable def box541 : List (Fin 29) := [4,7,9,13,19,22,24]
private noncomputable def box542 : List (Fin 29) := [2,4,11,15,20,22,28]
private noncomputable def box543 : List (Fin 29) := [1,4,13,16,20,23,28]
private noncomputable def box544 : List (Fin 29) := [4,7,11,13,20,21,23]
private noncomputable def box545 : List (Fin 29) := [2,7,11,14,17,19,28]
private noncomputable def box546 : List (Fin 29) := [2,6,11,13,17,24,27]
private noncomputable def box547 : List (Fin 29) := [2,6,10,14,17,21,28]
private noncomputable def box548 : List (Fin 29) := [2,4,11,14,22,24,27]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(406,box456),(29,box532),(261,box533),(2755,box20),(3393,box531),(58,box534),(2552,box21),(377,box535),(841,box536),(348,box537),(261,box538),(377,box539),(261,box540),(87,box541),(812,box542),(1595,box543),(58,box544),(29,box545),(174,box546),(87,box547),(377,box548)] [] 3654
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box549 : List (Fin 29) := [1,4,10,15,18,22,26]
private noncomputable def pos84 := box549 :: pos82
private noncomputable def neg84 := box549 :: neg69
private noncomputable def mask84 := fullMask 1 box549 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box549 ||| a) eq82
private noncomputable def box550 : List (Fin 29) := [3,6,8,13,17,23,28]
private noncomputable def box551 : List (Fin 29) := [3,7,10,12,17,21,27]
private noncomputable def box552 : List (Fin 29) := [3,7,12,15,17,20,24]
private noncomputable def box553 : List (Fin 29) := [2,6,11,12,19,23,27]
private noncomputable def box554 : List (Fin 29) := [2,6,8,14,17,24,28]
private noncomputable def box555 : List (Fin 29) := [2,6,11,12,16,24,28]
private noncomputable def box556 : List (Fin 29) := [2,5,7,14,19,25,28]
private noncomputable def box557 : List (Fin 29) := [5,7,12,13,17,20,23]
private noncomputable def box558 : List (Fin 29) := [2,6,12,13,17,21,28]
private noncomputable def box559 : List (Fin 29) := [3,5,9,13,19,23,27]
private noncomputable def box560 : List (Fin 29) := [3,7,11,13,16,23,25]
private noncomputable def box561 : List (Fin 29) := [2,5,8,16,19,24,27]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(58,box20),(58,box21),(87,box456),(58,box550),(203,box549),(29,box551),(29,box552),(29,box553),(29,box554),(58,box555),(29,box556),(29,box557),(29,box558),(58,box559),(29,box560),(29,box561)] [] 203
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box562 : List (Fin 29) := [3,6,10,13,15,19,26]
private noncomputable def pos86 := box562 :: pos84
private noncomputable def neg86 := box562 :: neg69
private noncomputable def mask86 := fullMask 1 box562 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box562 ||| a) eq84
private noncomputable def box563 : List (Fin 29) := [4,7,11,12,17,22,23]
private noncomputable def box564 : List (Fin 29) := [2,4,8,12,22,25,28]
private noncomputable def box565 : List (Fin 29) := [1,2,12,16,23,26,28]
private noncomputable def box566 : List (Fin 29) := [1,4,11,17,20,23,28]
private noncomputable def box567 : List (Fin 29) := [2,6,10,13,17,23,27]
private noncomputable def box568 : List (Fin 29) := [2,5,8,13,21,24,27]
private noncomputable def box569 : List (Fin 29) := [2,8,12,16,17,21,23]
private noncomputable def box570 : List (Fin 29) := [2,6,8,16,17,24,27]
private noncomputable def box571 : List (Fin 29) := [2,7,8,12,19,22,28]
private noncomputable def box572 : List (Fin 29) := [2,4,7,15,22,24,28]
private noncomputable def box573 : List (Fin 29) := [3,6,7,12,18,24,28]
private noncomputable def box574 : List (Fin 29) := [1,3,11,17,21,24,28]
private noncomputable def box575 : List (Fin 29) := [1,5,12,16,20,22,27]
private noncomputable def box576 : List (Fin 29) := [2,5,8,16,19,23,27]
private noncomputable def box577 : List (Fin 29) := [2,5,12,16,18,22,26]
private noncomputable def box578 : List (Fin 29) := [2,4,12,17,18,23,27]
private noncomputable def box579 : List (Fin 29) := [2,6,11,12,16,23,28]
private noncomputable def box580 : List (Fin 29) := [1,6,12,13,18,23,28]
private noncomputable def box581 : List (Fin 29) := [1,7,11,13,16,23,28]
private noncomputable def box582 : List (Fin 29) := [2,7,8,13,17,23,28]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(1856,box21),(2871,box20),(2001,box456),(4118,box562),(1508,box563),(1015,box564),(116,box565),(1305,box566),(116,box567),(29,box568),(319,box569),(348,box570),(116,box571),(870,box572),(58,box573),(696,box574),(696,box575),(638,box576),(638,box577),(174,box578),(87,box579),(145,box580),(58,box581),(406,box582)] [] 4872
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box583 : List (Fin 29) := [1,9,11,13,16,23,26]
private noncomputable def box584 : List (Fin 29) := [3,6,11,15,19,21,23]
private noncomputable def box585 : List (Fin 29) := [3,6,12,15,18,21,23]
private noncomputable def box586 : List (Fin 29) := [2,11,12,14,16,20,23]
private noncomputable def box587 : List (Fin 29) := [3,5,13,16,17,20,26]
private noncomputable def box588 : List (Fin 29) := [3,5,10,15,16,20,28]
private noncomputable def box589 : List (Fin 29) := [4,6,10,12,17,19,27]
private noncomputable def box590 : List (Fin 29) := [2,7,11,16,17,20,24]
private noncomputable def box591 : List (Fin 29) := [4,7,10,13,16,19,24]
private noncomputable def box592 : List (Fin 29) := [3,5,7,12,17,24,28]
private noncomputable def box593 : List (Fin 29) := [1,3,10,16,22,25,27]
private noncomputable def box594 : List (Fin 29) := [1,5,11,13,20,24,27]
private noncomputable def box595 : List (Fin 29) := [1,6,8,15,20,23,27]
private noncomputable def box596 : List (Fin 29) := [2,4,8,13,20,26,27]
private noncomputable def box597 : List (Fin 29) := [2,7,11,13,18,20,26]
private noncomputable def box598 : List (Fin 29) := [1,4,11,13,18,26,28]
private noncomputable def box599 : List (Fin 29) := [2,4,6,13,22,26,28]
private noncomputable def box600 : List (Fin 29) := [2,4,6,15,20,26,28]
private noncomputable def box601 : List (Fin 29) := [1,6,10,15,20,23,26]
private noncomputable def box602 : List (Fin 29) := [1,4,12,17,19,23,27]
private noncomputable def box603 : List (Fin 29) := [2,5,10,14,17,23,27]
private noncomputable def box604 : List (Fin 29) := [2,5,10,12,19,23,27]
private noncomputable def box605 : List (Fin 29) := [1,5,11,15,20,22,27]
private noncomputable def box606 : List (Fin 29) := [2,5,12,15,16,22,27]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(3277,box583),(7424,box584),(377,box585),(26651,box456),(2668,box586),(145,box587),(1740,box588),(2784,box257),(1914,box589),(5713,box590),(8265,box591),(13775,box592),(5974,box593),(1682,box594),(2436,box595),(348,box596),(1682,box597),(725,box598),(10527,box599),(2668,box600),(4089,box601),(4988,box602),(116,box603),(4060,box604),(6264,box605),(1653,box606)] [] 29435
private theorem checked88 : leaf88.checkCount tally 6 376740 mask86 pos86 neg69 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq86 checked88
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg69 := SignCertificate.splitExcludes box562 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg69 := SignCertificate.splitExcludes box549 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg69 := SignCertificate.splitExcludes box531 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg69 := SignCertificate.splitExcludes box510 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg69 := SignCertificate.splitExcludes box496 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg69 := SignCertificate.splitExcludes box481 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos72 neg69 := SignCertificate.splitExcludes box478 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg69 := SignCertificate.splitExcludes box467 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.splitExcludes box457 (by decide) ok72 ok71
private noncomputable def box607 : List (Fin 29) := [1,4,9,12,19,21,26]
private noncomputable def pos89 := box607 :: pos69
private noncomputable def neg89 := box607 :: neg36
private noncomputable def mask89 := fullMask 1 box607 ||| mask69
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box607 ||| a) eq69
private noncomputable def box608 : List (Fin 29) := [2,6,13,14,17,23,27]
private noncomputable def box609 : List (Fin 29) := [5,8,12,14,15,23,24]
private noncomputable def box610 : List (Fin 29) := [4,5,8,15,17,23,28]
private noncomputable def box611 : List (Fin 29) := [3,6,8,14,18,22,28]
private noncomputable def box612 : List (Fin 29) := [3,6,8,13,17,24,28]
private noncomputable def box613 : List (Fin 29) := [2,7,8,15,19,23,28]
private noncomputable def box614 : List (Fin 29) := [3,7,11,15,18,23,24]
private noncomputable def box615 : List (Fin 29) := [2,5,14,15,17,24,27]
private noncomputable def box616 : List (Fin 29) := [3,8,11,14,15,20,28]
private noncomputable def box617 : List (Fin 29) := [3,6,7,15,20,23,28]
private noncomputable def box618 : List (Fin 29) := [2,6,12,14,16,23,28]
private noncomputable def box619 : List (Fin 29) := [3,8,13,15,18,20,24]
private noncomputable def box620 : List (Fin 29) := [5,6,8,15,20,23,25]
private noncomputable def box621 : List (Fin 29) := [3,6,12,15,17,23,25]
private noncomputable def box622 : List (Fin 29) := [3,5,8,15,19,24,27]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(116,box608),(29,box609),(290,box20),(841,box607),(522,box21),(29,box610),(29,box611),(261,box612),(29,box613),(29,box614),(145,box615),(145,box616),(29,box617),(87,box618),(29,box619),(29,box620),(58,box621),(29,box622)] [(203,box10)] 609
private theorem checked90 : leaf90.checkCount tally 6 376740 mask69 pos69 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos69 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq69 checked90
private noncomputable def box623 : List (Fin 29) := [2,4,8,11,16,22,28]
private noncomputable def pos91 := box623 :: pos89
private noncomputable def neg91 := box623 :: neg36
private noncomputable def mask91 := fullMask 1 box623 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box623 ||| a) eq89
private noncomputable def box624 : List (Fin 29) := [3,6,11,13,18,23,26]
private noncomputable def box625 : List (Fin 29) := [1,7,14,15,21,23,26]
private noncomputable def box626 : List (Fin 29) := [3,6,10,15,18,21,26]
private noncomputable def box627 : List (Fin 29) := [3,6,11,15,20,23,24]
private noncomputable def box628 : List (Fin 29) := [3,7,12,15,18,19,26]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(174,box20),(58,box257),(145,box21),(203,box623),(29,box514),(116,box624),(29,box625),(29,box626),(29,box627),(29,box628)] [] 203
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box629 : List (Fin 29) := [1,3,6,18,19,21,26]
private noncomputable def pos93 := box629 :: pos91
private noncomputable def neg93 := box629 :: neg36
private noncomputable def mask93 : Nat := unionDigits% 29 1 1 seedMask [0,4,11,13,19,22,28] [1,3,5,8,22,23,27] [0,3,7,17,22,24,27] [2,3,6,11,19,23,28] [0,8,9,14,18,21,25] [1,4,9,12,19,21,26] [2,4,8,11,16,22,28] [1,3,6,18,19,21,26]
private theorem cached93 : fullMask 1 box629 ||| mask91 = mask93 := by decide +kernel
private theorem eq93 : fullUnion 1 pos93 = mask93 := (congrArg (fun a => fullMask 1 box629 ||| a) eq91).trans cached93
private noncomputable def box630 : List (Fin 29) := [2,8,11,12,17,23,28]
private noncomputable def box631 : List (Fin 29) := [2,7,10,12,17,24,28]
private noncomputable def box632 : List (Fin 29) := [2,8,11,13,16,22,28]
private noncomputable def box633 : List (Fin 29) := [5,7,11,13,15,22,25]
private noncomputable def box634 : List (Fin 29) := [4,7,10,12,15,22,27]
private noncomputable def box635 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def box636 : List (Fin 29) := [4,7,10,15,16,23,24]
private noncomputable def box637 : List (Fin 29) := [4,5,12,15,17,23,25]
private noncomputable def box638 : List (Fin 29) := [4,7,10,14,16,21,25]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(145,box20),(58,box257),(203,box629),(87,box630),(29,box631),(87,box632),(29,box633),(58,box634),(29,box635),(29,box636),(29,box637),(58,box638)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box639 : List (Fin 29) := [4,7,8,11,13,18,22]
private noncomputable def pos95 := box639 :: pos93
private noncomputable def neg95 := box639 :: neg36
private noncomputable def mask95 := fullMask 1 box639 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box639 ||| a) eq93
private noncomputable def box640 : List (Fin 29) := [2,5,14,16,19,24,25]
private noncomputable def box641 : List (Fin 29) := [2,5,13,16,19,21,27]
private noncomputable def box642 : List (Fin 29) := [1,6,10,16,19,23,28]
private noncomputable def box643 : List (Fin 29) := [1,3,14,16,20,26,28]
private noncomputable def box644 : List (Fin 29) := [2,3,12,17,22,25,27]
private noncomputable def box645 : List (Fin 29) := [1,3,12,16,21,26,28]
private noncomputable def box646 : List (Fin 29) := [2,6,11,15,19,22,26]
private noncomputable def box647 : List (Fin 29) := [2,6,12,15,19,23,25]
private noncomputable def box648 : List (Fin 29) := [2,6,12,15,17,24,26]
private noncomputable def box649 : List (Fin 29) := [2,5,10,16,21,23,26]
private noncomputable def box650 : List (Fin 29) := [3,6,10,16,17,21,26]
private noncomputable def box651 : List (Fin 29) := [2,3,10,15,23,25,28]
private noncomputable def box652 : List (Fin 29) := [2,4,14,17,19,23,27]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(145,box640),(203,box641),(2059,box642),(6844,box639),(58,box643),(319,box644),(3770,box645),(6322,box20),(1479,box257),(1334,box21),(812,box646),(377,box150),(2233,box647),(667,box648),(464,box649),(1740,box650),(1624,box651),(667,box652)] [] 7511
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box653 : List (Fin 29) := [1,3,11,14,17,20,27]
private noncomputable def pos97 := box653 :: pos95
private noncomputable def neg97 := box653 :: neg36
private noncomputable def mask97 := fullMask 1 box653 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box653 ||| a) eq95
private noncomputable def box654 : List (Fin 29) := [5,7,8,12,15,23,28]
private noncomputable def box655 : List (Fin 29) := [4,6,9,13,18,22,26]
private noncomputable def box656 : List (Fin 29) := [4,6,8,13,21,22,26]
private noncomputable def box657 : List (Fin 29) := [4,6,9,15,20,22,24]
private noncomputable def box658 : List (Fin 29) := [2,7,9,12,19,23,28]
private noncomputable def box659 : List (Fin 29) := [2,5,9,13,19,24,28]
private noncomputable def box660 : List (Fin 29) := [5,6,11,13,15,22,26]
private noncomputable def box661 : List (Fin 29) := [4,6,11,12,16,23,26]
private noncomputable def box662 : List (Fin 29) := [4,7,8,12,19,23,26]
private noncomputable def box663 : List (Fin 29) := [4,7,10,12,15,24,26]
private noncomputable def box664 : List (Fin 29) := [2,6,8,15,23,24,26]
private noncomputable def box665 : List (Fin 29) := [3,5,10,15,19,23,25]
private noncomputable def box666 : List (Fin 29) := [3,6,9,15,18,23,25]
private noncomputable def box667 : List (Fin 29) := [4,6,11,12,19,22,25]
private noncomputable def box668 : List (Fin 29) := [4,6,10,13,20,23,24]
private noncomputable def box669 : List (Fin 29) := [2,6,8,15,19,23,28]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(15573,box653),(3190,box20),(11745,box21),(754,box654),(232,box655),(3306,box656),(841,box657),(1218,box658),(7134,box659),(1827,box660),(1856,box661),(3712,box662),(58,box663),(2610,box664),(696,box665),(986,box666),(174,box667),(1102,box668),(667,box669)] [(1334,box258)] 13601
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box670 : List (Fin 29) := [3,5,9,11,13,22,24]
private noncomputable def pos99 := box670 :: pos97
private noncomputable def neg99 := box670 :: neg36
private noncomputable def mask99 := fullMask 1 box670 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box670 ||| a) eq97
private noncomputable def box671 : List (Fin 29) := [1,6,8,17,20,26,27]
private noncomputable def box672 : List (Fin 29) := [2,4,8,14,20,26,28]
private noncomputable def box673 : List (Fin 29) := [2,4,11,15,20,23,28]
private noncomputable def box674 : List (Fin 29) := [1,6,12,14,19,23,28]
private noncomputable def box675 : List (Fin 29) := [1,4,14,16,21,23,28]
private noncomputable def box676 : List (Fin 29) := [1,4,8,15,22,27,28]
private noncomputable def box677 : List (Fin 29) := [2,4,12,18,19,23,27]
private noncomputable def box678 : List (Fin 29) := [4,6,11,14,17,19,26]
private noncomputable def box679 : List (Fin 29) := [2,7,8,15,19,23,27]
private noncomputable def box680 : List (Fin 29) := [2,7,11,15,17,20,27]
private noncomputable def box681 : List (Fin 29) := [2,6,12,15,18,23,25]
private noncomputable def box682 : List (Fin 29) := [2,6,15,16,18,20,26]
private noncomputable def box683 : List (Fin 29) := [2,6,12,15,16,21,28]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(377,box671),(812,box670),(232,box257),(638,box21),(203,box672),(145,box673),(174,box674),(87,box675),(116,box676),(145,box677),(116,box678),(116,box679),(58,box680),(29,box681),(29,box682),(87,box683)] [] 812
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box684 : List (Fin 29) := [1,3,6,12,20,26,28]
private noncomputable def pos101 := box684 :: pos99
private noncomputable def neg101 := box684 :: neg36
private noncomputable def mask101 := fullMask 1 box684 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box684 ||| a) eq99
private noncomputable def box685 : List (Fin 29) := [4,8,10,13,16,22,24]
private noncomputable def box686 : List (Fin 29) := [4,8,11,13,17,22,23]
private noncomputable def box687 : List (Fin 29) := [2,9,11,15,17,23,24]
private noncomputable def box688 : List (Fin 29) := [2,7,11,15,16,21,27]
private noncomputable def box689 : List (Fin 29) := [4,7,9,13,15,21,27]
private noncomputable def box690 : List (Fin 29) := [4,7,10,14,15,19,27]
private noncomputable def box691 : List (Fin 29) := [2,5,11,15,19,23,26]
private noncomputable def box692 : List (Fin 29) := [2,5,14,16,19,22,25]
private noncomputable def box693 : List (Fin 29) := [2,5,9,14,19,24,27]
private noncomputable def box694 : List (Fin 29) := [2,5,11,14,17,23,28]
private noncomputable def box695 : List (Fin 29) := [3,5,8,15,18,23,27]
private noncomputable def box696 : List (Fin 29) := [2,8,12,15,18,21,24]
private noncomputable def box697 : List (Fin 29) := [5,6,9,15,18,22,24]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(58,box20),(87,box257),(290,box21),(377,box684),(58,box685),(261,box686),(29,box687),(29,box688),(29,box689),(58,box690),(58,box691),(29,box692),(174,box693),(29,box694),(29,box695),(58,box696),(29,box697)] [] 406
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box698 : List (Fin 29) := [1,9,11,13,15,19,25]
private noncomputable def pos103 := box698 :: pos101
private noncomputable def neg103 := box698 :: neg36
private noncomputable def mask103 := fullMask 1 box698 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box698 ||| a) eq101
private noncomputable def box699 : List (Fin 29) := [3,6,8,14,19,21,26]
private noncomputable def box700 : List (Fin 29) := [1,4,12,17,21,23,27]
private noncomputable def box701 : List (Fin 29) := [1,4,8,19,22,24,28]
private noncomputable def box702 : List (Fin 29) := [2,4,12,15,18,22,28]
private noncomputable def box703 : List (Fin 29) := [4,6,12,13,17,20,24]
private noncomputable def box704 : List (Fin 29) := [3,6,8,12,17,23,27]
private noncomputable def box705 : List (Fin 29) := [2,5,7,15,20,23,28]
private noncomputable def box706 : List (Fin 29) := [3,5,10,14,17,22,26]
private noncomputable def box707 : List (Fin 29) := [3,5,8,13,18,22,28]
private noncomputable def box708 : List (Fin 29) := [2,4,11,16,20,23,26]
private noncomputable def box709 : List (Fin 29) := [2,6,10,14,18,22,26]
private noncomputable def box710 : List (Fin 29) := [2,4,8,14,22,24,28]
private noncomputable def box711 : List (Fin 29) := [3,6,11,12,17,21,26]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(87,box20),(145,box21),(29,box699),(29,box700),(29,box701),(29,box702),(29,box703),(145,box698),(87,box704),(58,box705),(29,box706),(29,box707),(29,box708),(29,box709),(58,box710),(29,box711)] [(29,box456)] 203
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box712 : List (Fin 29) := [1,10,11,15,17,24,25]
private noncomputable def box713 : List (Fin 29) := [2,8,12,13,15,19,28]
private noncomputable def box714 : List (Fin 29) := [1,5,11,15,20,23,26]
private noncomputable def box715 : List (Fin 29) := [2,6,11,12,20,23,25]
private noncomputable def box716 : List (Fin 29) := [2,5,9,14,19,23,26]
private noncomputable def box717 : List (Fin 29) := [1,5,11,18,20,23,25]
private noncomputable def box718 : List (Fin 29) := [3,4,10,14,16,24,27]
private noncomputable def box719 : List (Fin 29) := [4,8,10,11,15,22,25]
private noncomputable def box720 : List (Fin 29) := [2,7,9,12,18,22,27]
private noncomputable def box721 : List (Fin 29) := [3,7,9,12,18,21,25]
private noncomputable def box722 : List (Fin 29) := [1,4,11,16,18,24,28]
private noncomputable def box723 : List (Fin 29) := [1,4,12,17,19,22,28]
private noncomputable def box724 : List (Fin 29) := [3,5,10,13,14,23,28]
private noncomputable def box725 : List (Fin 29) := [3,6,8,13,15,22,28]
private noncomputable def box726 : List (Fin 29) := [3,6,12,13,19,21,23]
private noncomputable def box727 : List (Fin 29) := [3,6,10,13,17,20,25]
private noncomputable def box728 : List (Fin 29) := [3,8,11,13,17,20,23]
private noncomputable def box729 : List (Fin 29) := [3,6,8,12,17,23,26]
private noncomputable def box730 : List (Fin 29) := [2,8,11,13,15,21,27]
private noncomputable def box731 : List (Fin 29) := [2,4,11,15,19,23,26]
private noncomputable def box732 : List (Fin 29) := [2,4,11,13,19,24,27]
private noncomputable def box733 : List (Fin 29) := [2,7,11,12,17,22,26]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(87,box712),(1972,box713),(725,box714),(783,box715),(7627,box716),(174,box717),(23490,box20),(1943,box718),(870,box719),(1392,box720),(377,box721),(5887,box722),(9947,box723),(24650,box21),(464,box724),(14210,box725),(2871,box726),(5539,box727),(1769,box728),(9077,box729),(4582,box730),(8990,box731),(1073,box732),(6061,box733)] [] 32480
private theorem checked105 : leaf105.checkCount tally 6 376740 mask103 pos103 neg36 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq103 checked105
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg36 := SignCertificate.splitExcludes box698 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg36 := SignCertificate.splitExcludes box684 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg36 := SignCertificate.splitExcludes box670 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg36 := SignCertificate.splitExcludes box653 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg36 := SignCertificate.splitExcludes box639 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg36 := SignCertificate.splitExcludes box629 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg36 := SignCertificate.splitExcludes box623 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos69 neg36 := SignCertificate.splitExcludes box607 (by decide) ok91 ok90
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg36 := SignCertificate.splitExcludes box456 (by decide) ok89 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos37 neg36 := SignCertificate.splitExcludes box446 (by decide) ok69 ok68
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.splitExcludes box258 (by decide) ok67 ok38
private noncomputable def box734 : List (Fin 29) := [2,6,11,13,15,19,23]
private noncomputable def pos106 := box734 :: pos36
private noncomputable def neg106 := box734 :: seedNeg
private noncomputable def mask106 := fullMask 1 box734 ||| mask36
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box734 ||| a) eq36
private noncomputable def box735 : List (Fin 29) := [3,5,6,15,22,26,28]
private noncomputable def box736 : List (Fin 29) := [1,4,9,17,22,26,28]
private noncomputable def box737 : List (Fin 29) := [3,4,10,15,17,26,28]
private noncomputable def box738 : List (Fin 29) := [4,5,8,12,21,26,27]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(29,box735),(348,box734),(203,box21),(145,box20),(145,box736),(29,box737),(29,box738)] [(87,box257)] 203
private theorem checked107 : leaf107.checkCount tally 6 376740 mask36 pos36 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos36 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq36 checked107
private noncomputable def box739 : List (Fin 29) := [2,3,6,12,17,22,28]
private noncomputable def pos108 := box739 :: pos106
private noncomputable def neg108 := box739 :: seedNeg
private noncomputable def mask108 := fullMask 1 box739 ||| mask106
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box739 ||| a) eq106
private noncomputable def box740 : List (Fin 29) := [4,8,12,15,19,22,23]
private noncomputable def box741 : List (Fin 29) := [5,8,12,13,15,21,26]
private noncomputable def box742 : List (Fin 29) := [4,8,10,13,15,25,26]
private noncomputable def box743 : List (Fin 29) := [4,8,11,13,15,21,27]
private noncomputable def box744 : List (Fin 29) := [4,10,11,15,18,19,25]
private noncomputable def box745 : List (Fin 29) := [4,9,10,13,15,24,26]
private noncomputable def box746 : List (Fin 29) := [4,8,10,13,18,20,26]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(203,box739),(174,box20),(232,box21),(58,box740),(29,box741),(29,box742),(29,box743),(29,box744),(29,box745),(29,box746)] [] 203
private theorem checked109 : leaf109.checkCount tally 6 376740 mask106 pos106 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos106 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq106 checked109
private noncomputable def box747 : List (Fin 29) := [3,4,8,14,17,19,23]
private noncomputable def pos110 := box747 :: pos108
private noncomputable def neg110 := box747 :: seedNeg
private noncomputable def mask110 := fullMask 1 box747 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box747 ||| a) eq108
private noncomputable def box748 : List (Fin 29) := [2,6,12,13,16,25,28]
private noncomputable def box749 : List (Fin 29) := [1,6,11,15,21,24,27]
private noncomputable def box750 : List (Fin 29) := [2,10,11,12,18,22,28]
private noncomputable def box751 : List (Fin 29) := [2,7,11,13,18,22,28]
private noncomputable def box752 : List (Fin 29) := [2,7,11,13,15,26,28]
private noncomputable def box753 : List (Fin 29) := [4,6,11,13,15,22,28]
private noncomputable def box754 : List (Fin 29) := [5,6,11,12,18,22,26]
private noncomputable def box755 : List (Fin 29) := [2,9,12,13,20,22,26]
private noncomputable def box756 : List (Fin 29) := [2,6,11,13,21,25,26]
private noncomputable def box757 : List (Fin 29) := [2,6,11,12,18,24,28]
private noncomputable def box758 : List (Fin 29) := [1,6,10,12,21,26,28]
private noncomputable def box759 : List (Fin 29) := [5,6,11,13,16,21,27]
private noncomputable def box760 : List (Fin 29) := [2,5,11,13,21,24,27]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(145,box748),(58,box749),(812,box747),(609,box20),(609,box21),(29,box750),(87,box751),(116,box752),(29,box753),(29,box754),(203,box755),(87,box756),(58,box757),(348,box758),(58,box759),(87,box760)] [] 812
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box761 : List (Fin 29) := [1,3,5,12,13,27,28]
private noncomputable def pos112 := box761 :: pos110
private noncomputable def neg112 := box761 :: seedNeg
private noncomputable def mask112 := fullMask 1 box761 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box761 ||| a) eq110
private noncomputable def box762 : List (Fin 29) := [4,9,13,15,17,22,23]
private noncomputable def box763 : List (Fin 29) := [4,8,9,14,20,23,24]
private noncomputable def box764 : List (Fin 29) := [4,8,9,15,19,22,24]
private noncomputable def box765 : List (Fin 29) := [2,6,11,15,19,23,26]
private noncomputable def box766 : List (Fin 29) := [6,9,10,15,17,20,24]
private noncomputable def box767 : List (Fin 29) := [4,6,11,16,19,22,24]
private noncomputable def box768 : List (Fin 29) := [2,8,14,17,19,22,24]
private noncomputable def box769 : List (Fin 29) := [4,6,11,14,19,20,26]
private noncomputable def box770 : List (Fin 29) := [2,8,9,16,20,22,26]
private noncomputable def box771 : List (Fin 29) := [4,8,9,14,17,21,26]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box761),(203,box21),(29,box762),(58,box763),(29,box764),(116,box765),(29,box766),(29,box767),(58,box768),(29,box769),(29,box770),(29,box771)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box772 : List (Fin 29) := [2,4,6,13,19,22,26]
private noncomputable def pos114 := box772 :: pos112
private noncomputable def neg114 := box772 :: seedNeg
private noncomputable def mask114 : Nat := unionDigits% 29 1 1 seedMask [0,4,11,13,19,22,28] [1,3,5,8,22,23,27] [0,9,13,15,17,19,25] [2,6,11,13,15,19,23] [2,3,6,12,17,22,28] [3,4,8,14,17,19,23] [1,3,5,12,13,27,28] [2,4,6,13,19,22,26]
private theorem cached114 : fullMask 1 box772 ||| mask112 = mask114 := by decide +kernel
private theorem eq114 : fullUnion 1 pos114 = mask114 := (congrArg (fun a => fullMask 1 box772 ||| a) eq112).trans cached114
private noncomputable def box773 : List (Fin 29) := [4,5,10,14,17,21,28]
private noncomputable def box774 : List (Fin 29) := [2,10,13,14,15,24,27]
private noncomputable def box775 : List (Fin 29) := [5,8,11,12,15,20,27]
private noncomputable def box776 : List (Fin 29) := [7,10,12,14,16,17,27]
private noncomputable def box777 : List (Fin 29) := [3,8,12,14,16,19,28]
private noncomputable def box778 : List (Fin 29) := [3,8,11,15,17,19,27]
private noncomputable def box779 : List (Fin 29) := [3,9,11,13,17,19,28]
private noncomputable def box780 : List (Fin 29) := [3,9,11,16,17,23,24]
private noncomputable def box781 : List (Fin 29) := [3,8,9,12,17,23,27]
private noncomputable def box782 : List (Fin 29) := [3,7,11,12,15,23,28]
private noncomputable def box783 : List (Fin 29) := [3,8,11,12,17,23,26]
private noncomputable def box784 : List (Fin 29) := [2,5,12,15,17,23,28]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(58,box773),(754,box20),(1015,box21),(29,box774),(1015,box772),(58,box775),(29,box776),(29,box777),(87,box778),(87,box779),(145,box780),(29,box781),(493,box782),(29,box783),(261,box104),(87,box784)] [] 1015
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box785 : List (Fin 29) := [1,2,5,15,20,24,28]
private noncomputable def pos116 := box785 :: pos114
private noncomputable def neg116 := box785 :: seedNeg
private noncomputable def mask116 := fullMask 1 box785 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box785 ||| a) eq114
private noncomputable def box786 : List (Fin 29) := [6,8,11,13,14,21,26]
private noncomputable def box787 : List (Fin 29) := [4,6,9,13,17,22,27]
private noncomputable def box788 : List (Fin 29) := [3,6,9,12,19,23,27]
private noncomputable def box789 : List (Fin 29) := [3,6,9,13,19,22,27]
private noncomputable def box790 : List (Fin 29) := [3,5,11,14,17,23,27]
private noncomputable def box791 : List (Fin 29) := [4,9,11,12,14,22,27]
private noncomputable def box792 : List (Fin 29) := [4,6,10,13,17,22,26]
private noncomputable def box793 : List (Fin 29) := [4,6,8,14,17,23,27]
private noncomputable def box794 : List (Fin 29) := [4,8,12,14,18,22,23]
private noncomputable def box795 : List (Fin 29) := [3,8,13,14,16,22,25]
private noncomputable def box796 : List (Fin 29) := [3,9,11,12,17,22,26]
private noncomputable def box797 : List (Fin 29) := [3,7,11,13,17,22,26]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(406,box785),(377,box21),(58,box786),(29,box787),(174,box788),(29,box789),(29,box790),(29,box20),(87,box791),(29,box792),(29,box793),(145,box179),(87,box794),(87,box795),(58,box796),(29,box797)] [] 406
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box798 : List (Fin 29) := [2,5,8,11,13,19,28]
private noncomputable def pos118 := box798 :: pos116
private noncomputable def neg118 := box798 :: seedNeg
private noncomputable def mask118 := fullMask 1 box798 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box798 ||| a) eq116
private noncomputable def box799 : List (Fin 29) := [3,4,13,15,20,22,27]
private noncomputable def box800 : List (Fin 29) := [3,4,9,17,23,24,26]
private noncomputable def box801 : List (Fin 29) := [1,6,13,16,20,23,26]
private noncomputable def box802 : List (Fin 29) := [3,6,12,15,16,22,26]
private noncomputable def box803 : List (Fin 29) := [1,4,12,15,22,26,27]
private noncomputable def box804 : List (Fin 29) := [2,4,13,17,21,23,26]
private noncomputable def box805 : List (Fin 29) := [3,9,15,16,17,22,23]
private noncomputable def box806 : List (Fin 29) := [3,11,14,15,17,22,23]
private noncomputable def box807 : List (Fin 29) := [4,8,12,14,17,22,23]
private noncomputable def box808 : List (Fin 29) := [3,4,10,15,20,23,27]
private noncomputable def box809 : List (Fin 29) := [3,6,12,15,20,22,24]
private noncomputable def leaf119 : SignCertificate.Tree 29 := .leaf [(29,box799),(406,box798),(203,box20),(406,box21),(116,box800),(58,box801),(58,box802),(145,box803),(29,box804),(29,box805),(29,box806),(58,box807),(29,box808),(87,box809)] [] 406
private theorem checked119 : leaf119.checkCount tally 6 376740 mask116 pos116 neg118 := by decide +kernel
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf119 thresholdOK eq116 checked119
private noncomputable def box810 : List (Fin 29) := [1,3,6,14,19,24,28]
private noncomputable def pos120 := box810 :: pos118
private noncomputable def neg120 := box810 :: seedNeg
private noncomputable def mask120 := fullMask 1 box810 ||| mask118
private theorem eq120 : fullUnion 1 pos120 = mask120 := congrArg (fun a => fullMask 1 box810 ||| a) eq118
private noncomputable def box811 : List (Fin 29) := [2,7,11,15,17,22,26]
private noncomputable def box812 : List (Fin 29) := [4,8,12,15,17,20,23]
private noncomputable def box813 : List (Fin 29) := [2,5,12,13,20,23,27]
private noncomputable def box814 : List (Fin 29) := [4,5,9,13,17,23,27]
private noncomputable def box815 : List (Fin 29) := [4,8,9,13,17,20,26]
private noncomputable def box816 : List (Fin 29) := [4,7,9,11,18,22,26]
private noncomputable def box817 : List (Fin 29) := [4,8,10,12,15,22,26]
private noncomputable def leaf121 : SignCertificate.Tree 29 := .leaf [(29,box20),(203,box21),(203,box810),(87,box811),(29,box812),(116,box813),(58,box814),(29,box815),(29,box816),(87,box817)] [(29,box10)] 203
private theorem checked121 : leaf121.checkCount tally 6 376740 mask118 pos118 neg120 := by decide +kernel
private theorem ok121 : SignCertificate.Excludes 28 6 pos118 neg120 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf121 thresholdOK eq118 checked121
private noncomputable def box818 : List (Fin 29) := [1,4,12,15,17,20,26]
private noncomputable def pos122 := box818 :: pos120
private noncomputable def neg122 := box818 :: seedNeg
private noncomputable def mask122 := fullMask 1 box818 ||| mask120
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box818 ||| a) eq120
private noncomputable def box819 : List (Fin 29) := [3,7,11,13,14,22,28]
private noncomputable def box820 : List (Fin 29) := [2,7,9,12,16,24,28]
private noncomputable def box821 : List (Fin 29) := [3,8,9,11,16,22,28]
private noncomputable def box822 : List (Fin 29) := [3,6,9,11,18,22,28]
private noncomputable def box823 : List (Fin 29) := [2,6,11,13,16,23,28]
private noncomputable def box824 : List (Fin 29) := [3,6,8,13,18,23,27]
private noncomputable def box825 : List (Fin 29) := [2,6,8,13,21,24,27]
private noncomputable def box826 : List (Fin 29) := [2,6,11,13,19,22,27]
private noncomputable def box827 : List (Fin 29) := [3,8,10,13,18,23,24]
private noncomputable def box828 : List (Fin 29) := [3,7,11,13,18,23,24]
private noncomputable def box829 : List (Fin 29) := [3,5,11,14,19,23,25]
private noncomputable def box830 : List (Fin 29) := [5,7,8,13,16,22,26]
private noncomputable def box831 : List (Fin 29) := [3,6,9,14,19,21,26]
private noncomputable def box832 : List (Fin 29) := [3,7,9,13,16,23,26]
private noncomputable def box833 : List (Fin 29) := [2,5,9,14,19,23,28]
private noncomputable def box834 : List (Fin 29) := [3,8,10,14,17,23,24]
private noncomputable def box835 : List (Fin 29) := [4,7,10,11,14,22,28]
private noncomputable def box836 : List (Fin 29) := [5,6,8,11,15,24,28]
private noncomputable def box837 : List (Fin 29) := [2,5,8,11,22,25,28]
private noncomputable def box838 : List (Fin 29) := [5,8,10,13,14,22,25]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(24302,box818),(19256,box21),(8062,box20),(1363,box819),(1276,box820),(2726,box821),(4466,box822),(1450,box823),(5945,box824),(7076,box825),(4495,box826),(3045,box827),(1537,box828),(3857,box829),(377,box830),(406,box831),(493,box832),(8613,box833),(1740,box834),(1276,box835),(1740,box836),(2668,box837),(261,box838)] [(464,box257)] 25578
private theorem checked123 : leaf123.checkCount tally 6 376740 mask120 pos120 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos120 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq120 checked123
private noncomputable def box839 : List (Fin 29) := [2,5,8,12,19,20,26]
private noncomputable def pos124 := box839 :: pos122
private noncomputable def neg124 := box839 :: seedNeg
private noncomputable def mask124 := fullMask 1 box839 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box839 ||| a) eq122
private noncomputable def box840 : List (Fin 29) := [4,6,13,15,16,21,24]
private noncomputable def box841 : List (Fin 29) := [1,4,13,15,23,24,27]
private noncomputable def box842 : List (Fin 29) := [1,4,10,15,22,24,28]
private noncomputable def box843 : List (Fin 29) := [1,3,11,15,22,25,28]
private noncomputable def box844 : List (Fin 29) := [3,4,11,13,17,24,28]
private noncomputable def box845 : List (Fin 29) := [3,6,9,12,17,22,27]
private noncomputable def box846 : List (Fin 29) := [1,7,11,14,17,23,28]
private noncomputable def box847 : List (Fin 29) := [1,9,11,14,17,23,27]
private noncomputable def box848 : List (Fin 29) := [3,4,12,14,17,23,28]
private noncomputable def box849 : List (Fin 29) := [4,6,9,13,14,23,27]
private noncomputable def box850 : List (Fin 29) := [3,6,9,12,15,23,28]
private noncomputable def box851 : List (Fin 29) := [3,6,11,15,18,22,24]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(203,box839),(174,box21),(29,box840),(29,box841),(58,box842),(29,box843),(29,box844),(29,box20),(58,box845),(29,box846),(58,box847),(29,box848),(29,box849),(29,box850),(29,box851)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box852 : List (Fin 29) := [1,6,8,12,17,22,28]
private noncomputable def pos126 := box852 :: pos124
private noncomputable def neg126 := box852 :: seedNeg
private noncomputable def mask126 := fullMask 1 box852 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box852 ||| a) eq124
private noncomputable def box853 : List (Fin 29) := [2,3,11,14,21,26,27]
private noncomputable def box854 : List (Fin 29) := [2,3,13,16,21,23,27]
private noncomputable def box855 : List (Fin 29) := [4,9,10,13,14,19,26]
private noncomputable def box856 : List (Fin 29) := [4,6,12,13,14,22,26]
private noncomputable def box857 : List (Fin 29) := [3,5,7,14,19,24,27]
private noncomputable def box858 : List (Fin 29) := [2,5,12,15,18,23,26]
private noncomputable def box859 : List (Fin 29) := [2,4,9,15,20,24,27]
private noncomputable def box860 : List (Fin 29) := [3,7,11,13,18,20,25]
private noncomputable def box861 : List (Fin 29) := [3,4,11,14,20,24,26]
private noncomputable def box862 : List (Fin 29) := [3,4,10,13,20,23,27]
private noncomputable def box863 : List (Fin 29) := [3,5,13,15,19,22,24]
private noncomputable def box864 : List (Fin 29) := [3,4,13,16,19,23,25]
private noncomputable def box865 : List (Fin 29) := [3,5,11,13,19,24,25]
private noncomputable def box866 : List (Fin 29) := [3,7,11,14,17,21,24]
private noncomputable def box867 : List (Fin 29) := [3,4,9,14,18,23,28]
private noncomputable def box868 : List (Fin 29) := [3,7,9,13,14,23,27]
private noncomputable def box869 : List (Fin 29) := [4,7,10,13,15,19,26]
private noncomputable def box870 : List (Fin 29) := [3,8,12,14,16,20,24]
private noncomputable def box871 : List (Fin 29) := [3,8,10,13,15,21,26]
private noncomputable def box872 : List (Fin 29) := [3,8,13,14,15,19,26]
private noncomputable def box873 : List (Fin 29) := [3,6,13,14,18,21,24]
private noncomputable def box874 : List (Fin 29) := [3,6,11,13,16,22,26]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(116,box853),(1450,box854),(8468,box21),(2349,box855),(406,box856),(3944,box20),(10324,box852),(145,box857),(580,box858),(5452,box691),(3770,box859),(1015,box860),(783,box861),(1682,box862),(261,box863),(899,box864),(986,box865),(1044,box866),(1044,box867),(261,box868),(435,box869),(174,box870),(29,box871),(841,box872),(261,box873),(377,box874)] [] 11368
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box875 : List (Fin 29) := [2,3,6,13,22,26,28]
private noncomputable def pos128 := box875 :: pos126
private noncomputable def neg128 := box875 :: seedNeg
private noncomputable def mask128 := fullMask 1 box875 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box875 ||| a) eq126
private noncomputable def box876 : List (Fin 29) := [1,9,13,14,16,22,27]
private noncomputable def box877 : List (Fin 29) := [2,8,10,15,17,20,26]
private noncomputable def box878 : List (Fin 29) := [4,6,11,12,15,21,25]
private noncomputable def box879 : List (Fin 29) := [3,6,11,12,16,24,25]
private noncomputable def box880 : List (Fin 29) := [3,4,9,14,19,22,28]
private noncomputable def box881 : List (Fin 29) := [4,8,11,12,17,19,23]
private noncomputable def box882 : List (Fin 29) := [1,6,10,15,19,22,28]
private noncomputable def box883 : List (Fin 29) := [3,7,12,15,16,21,23]
private noncomputable def box884 : List (Fin 29) := [1,2,13,14,22,26,28]
private noncomputable def box885 : List (Fin 29) := [2,4,11,13,19,23,28]
private noncomputable def box886 : List (Fin 29) := [3,10,13,14,15,19,24]
private noncomputable def box887 : List (Fin 29) := [3,8,9,14,15,19,27]
private noncomputable def box888 : List (Fin 29) := [3,8,13,14,15,17,27]
private noncomputable def box889 : List (Fin 29) := [4,8,11,13,15,18,24]
private noncomputable def box890 : List (Fin 29) := [4,8,10,13,15,20,23]
private noncomputable def box891 : List (Fin 29) := [4,7,11,14,15,20,23]
private noncomputable def box892 : List (Fin 29) := [4,6,8,14,15,22,26]
private noncomputable def box893 : List (Fin 29) := [1,6,11,15,17,23,28]
private noncomputable def box894 : List (Fin 29) := [2,6,11,15,16,22,27]
private noncomputable def box895 : List (Fin 29) := [2,8,14,15,17,22,23]
private noncomputable def box896 : List (Fin 29) := [2,5,12,15,17,23,26]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(116,box876),(2233,box877),(1363,box878),(232,box879),(3016,box880),(35525,box20),(28188,box881),(3045,box882),(232,box883),(39208,box21),(928,box884),(30073,box875),(957,box885),(3103,box886),(2146,box887),(2001,box888),(1943,box889),(1682,box890),(1363,box891),(2291,box892),(2784,box893),(1015,box894),(319,box895),(5278,box896)] [] 40803
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box897 : List (Fin 29) := [1,4,13,17,21,22,23]
private noncomputable def box898 : List (Fin 29) := [1,4,13,15,18,20,28]
private noncomputable def box899 : List (Fin 29) := [1,4,13,14,19,23,26]
private noncomputable def box900 : List (Fin 29) := [1,4,12,16,19,21,26]
private noncomputable def box901 : List (Fin 29) := [0,11,15,16,17,20,26]
private noncomputable def box902 : List (Fin 29) := [2,4,7,12,20,23,28]
private noncomputable def box903 : List (Fin 29) := [6,7,9,10,11,19,25]
private noncomputable def box904 : List (Fin 29) := [6,8,9,11,15,18,19]
private noncomputable def box905 : List (Fin 29) := [7,8,9,10,11,16,27]
private noncomputable def box906 : List (Fin 29) := [0,3,10,18,21,23,27]
private noncomputable def box907 : List (Fin 29) := [2,3,8,16,17,25,27]
private noncomputable def box908 : List (Fin 29) := [2,3,9,17,18,21,27]
private noncomputable def box909 : List (Fin 29) := [4,5,6,11,15,22,27]
private noncomputable def box910 : List (Fin 29) := [4,6,10,11,14,16,25]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(261,box897),(232,box898),(1102,box899),(29,box900),(493,box901),(754,box902),(638,box903),(754,box904),(116,box905),(1131,box906),(783,box907),(87,box908),(145,box909),(203,box910)] [] 1624
private theorem checked130 : leaf130.checkCount tally 6 376740 mask128 pos128 seedNeg := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq128 checked130
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 seedNeg := SignCertificate.splitExcludes box875 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 seedNeg := SignCertificate.splitExcludes box852 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 seedNeg := SignCertificate.splitExcludes box839 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos120 seedNeg := SignCertificate.splitExcludes box818 (by decide) ok124 ok123
private theorem ok120 : SignCertificate.Excludes 28 6 pos118 seedNeg := SignCertificate.splitExcludes box810 (by decide) ok122 ok121
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box798 (by decide) ok120 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box785 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box772 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box761 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box747 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box739 (by decide) ok110 ok109
private theorem ok106 : SignCertificate.Excludes 28 6 pos36 seedNeg := SignCertificate.splitExcludes box734 (by decide) ok108 ok107
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 seedNeg := SignCertificate.splitExcludes box257 (by decide) ok106 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box248 (by decide) ok36 ok35
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box22 (by decide) ok34 ok1

theorem region11 : SignCertificate.Excludes 28 6 [[0,6,11,13,17,22,27],[1,2,4,9,15,26,28],[3,4,6,12,13,19,28],[2,6,9,12,14,18,23],[0,5,11,14,15,20,28],[2,4,8,12,17,22,23],[1,4,8,13,17,22,26],[3,6,8,11,15,17,22],[1,4,8,12,15,20,27],[1,3,6,9,13,20,28],[0,4,12,14,19,24,26],[1,5,8,12,15,22,24],[1,4,11,12,15,20,23],[2,4,6,12,15,20,26],[2,4,5,12,14,23,27],[3,5,6,12,13,15,24],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,9,14,20,24,27],[0,7,10,16,18,21,25]] := ok0

end MMSConjecture.N29K7
