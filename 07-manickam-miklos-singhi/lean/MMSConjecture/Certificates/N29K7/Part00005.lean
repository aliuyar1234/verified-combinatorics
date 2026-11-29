import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00002
import MMSConjecture.Certificates.N29K7.Part00003
import MMSConjecture.Certificates.N29K7.Part00004

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,9,11,12,14,19,24]
private noncomputable def box1 : List (Fin 29) := [1,4,9,12,17,21,24]
private noncomputable def box2 : List (Fin 29) := [2,3,10,11,13,16,28]
private noncomputable def box3 : List (Fin 29) := [3,6,10,13,14,19,23]
private noncomputable def box4 : List (Fin 29) := [1,6,9,13,16,19,23]
private noncomputable def box5 : List (Fin 29) := [0,5,9,14,19,22,26]
private noncomputable def box6 : List (Fin 29) := [1,5,7,12,14,19,27]
private noncomputable def box7 : List (Fin 29) := [1,2,6,10,16,23,25]
private noncomputable def box8 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def box9 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box10 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box11 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11]
private noncomputable def box12 : List (Fin 29) := [0,5,7,15,18,25,27]
private noncomputable def box13 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box12,box13]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [2,6,10,12,15,18,24] [1,2,6,10,16,23,25] [1,5,7,12,14,19,27] [0,5,9,14,19,22,26] [1,6,9,13,16,19,23] [3,6,10,13,14,19,23] [2,3,10,11,13,16,28] [1,4,9,12,17,21,24] [1,9,11,12,14,19,24]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box14 : List (Fin 29) := [0,6,12,16,19,20,26]
private noncomputable def pos0 := box14 :: seedPos
private noncomputable def neg0 := box14 :: seedNeg
private noncomputable def mask0 := fullMask 1 box14 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box14 ||| a) seedEq
private noncomputable def box15 : List (Fin 29) := [0,8,11,13,19,22,25]
private noncomputable def pos1 := box15 :: seedPos
private noncomputable def neg1 := box15 :: neg0
private noncomputable def mask1 := fullMask 1 box15 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box15 ||| a) seedEq
private noncomputable def box16 : List (Fin 29) := [2,4,7,11,16,20,25]
private noncomputable def pos2 := box16 :: seedPos
private noncomputable def neg2 := box16 :: neg1
private noncomputable def mask2 := fullMask 1 box16 ||| seedMask
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box16 ||| a) seedEq
private noncomputable def box17 : List (Fin 29) := [1,6,13,15,19,24,28]
private noncomputable def box18 : List (Fin 29) := [6,10,13,14,19,23,24]
private noncomputable def box19 : List (Fin 29) := [1,10,13,14,18,24,28]
private noncomputable def box20 : List (Fin 29) := [1,9,10,15,22,23,28]
private noncomputable def leaf3 : SignCertificate.Tree 29 := .leaf [(116,box13),(406,box16),(58,box17),(29,box18),(116,box19),(87,box15),(29,box20)] [] 203
private theorem checked3 : leaf3.checkCount tally 6 376740 seedMask seedPos neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 28 6 seedPos neg2 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf3 thresholdOK seedEq checked3
private noncomputable def box21 : List (Fin 29) := [2,3,6,9,16,21,28]
private noncomputable def pos4 := box21 :: pos2
private noncomputable def neg4 := box21 :: neg1
private noncomputable def mask4 := fullMask 1 box21 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box21 ||| a) eq2
private noncomputable def box22 : List (Fin 29) := [5,7,12,15,18,20,27]
private noncomputable def box23 : List (Fin 29) := [4,7,10,14,17,23,27]
private noncomputable def box24 : List (Fin 29) := [5,12,13,15,18,22,24]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(203,box21),(116,box13),(232,box15),(58,box22),(87,box23),(58,box12),(87,box24)] [] 203
private theorem checked5 : leaf5.checkCount tally 6 376740 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq2 checked5
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 neg1 := SignCertificate.splitExcludes box21 (by decide) region2 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.splitExcludes box16 (by decide) ok4 ok3
private noncomputable def box25 : List (Fin 29) := [2,3,5,10,13,21,28]
private noncomputable def pos7 := box25 :: pos1
private noncomputable def neg7 := box25 :: neg0
private noncomputable def mask7 := fullMask 1 box25 ||| mask1
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box25 ||| a) eq1
private noncomputable def box26 : List (Fin 29) := [5,9,11,16,19,23,24]
private noncomputable def box27 : List (Fin 29) := [9,11,13,14,18,22,24]
private noncomputable def box28 : List (Fin 29) := [9,11,12,15,17,23,24]
private noncomputable def box29 : List (Fin 29) := [4,9,11,15,18,23,25]
private noncomputable def box30 : List (Fin 29) := [4,8,11,14,19,24,25]
private noncomputable def box31 : List (Fin 29) := [8,9,13,14,16,24,25]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(203,box25),(145,box13),(145,box14),(116,box12),(29,box26),(58,box27),(58,box28),(29,box29),(29,box30),(29,box31)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask1 pos1 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos1 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq1 checked8
private noncomputable def box32 : List (Fin 29) := [0,7,8,11,18,24,27]
private noncomputable def pos9 := box32 :: pos7
private noncomputable def neg9 := box32 :: neg0
private noncomputable def mask9 := fullMask 1 box32 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box32 ||| a) eq7
private noncomputable def box33 : List (Fin 29) := [1,3,7,11,15,23,27]
private noncomputable def pos10 := box33 :: pos7
private noncomputable def neg10 := box33 :: neg9
private noncomputable def mask10 := fullMask 1 box33 ||| mask7
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box33 ||| a) eq7
private noncomputable def box34 : List (Fin 29) := [6,10,12,17,18,21,24]
private noncomputable def box35 : List (Fin 29) := [5,9,12,14,19,21,25]
private noncomputable def box36 : List (Fin 29) := [6,8,13,14,19,21,25]
private noncomputable def box37 : List (Fin 29) := [5,10,13,14,18,21,25]
private noncomputable def box38 : List (Fin 29) := [2,8,10,14,19,22,28]
private noncomputable def leaf11 : SignCertificate.Tree 29 := .leaf [(145,box13),(377,box33),(58,box14),(116,box34),(29,box35),(29,box36),(58,box37),(29,box38)] [] 203
private theorem checked11 : leaf11.checkCount tally 6 376740 mask7 pos7 neg10 := by decide +kernel
private theorem ok11 : SignCertificate.Excludes 28 6 pos7 neg10 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf11 thresholdOK eq7 checked11
private noncomputable def box39 : List (Fin 29) := [0,3,8,15,16,23,28]
private noncomputable def pos12 := box39 :: pos10
private noncomputable def neg12 := box39 :: neg9
private noncomputable def mask12 := fullMask 1 box39 ||| mask10
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box39 ||| a) eq10
private noncomputable def box40 : List (Fin 29) := [2,5,11,14,18,20,23]
private noncomputable def pos13 := box40 :: pos10
private noncomputable def neg13 := box40 :: neg12
private noncomputable def mask13 := fullMask 1 box40 ||| mask10
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box40 ||| a) eq10
private noncomputable def box41 : List (Fin 29) := [5,8,10,13,17,22,27]
private noncomputable def box42 : List (Fin 29) := [6,9,10,13,17,21,27]
private noncomputable def box43 : List (Fin 29) := [4,6,10,13,20,25,26]
private noncomputable def box44 : List (Fin 29) := [4,7,9,13,17,25,27]
private noncomputable def box45 : List (Fin 29) := [6,7,12,13,18,22,26]
private noncomputable def box46 : List (Fin 29) := [4,6,10,13,16,24,28]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(116,box32),(174,box39),(232,box40),(29,box41),(29,box42),(116,box13),(29,box43),(29,box44),(58,box45),(29,box46)] [] 203
private theorem checked14 : leaf14.checkCount tally 6 376740 mask10 pos10 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos10 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq10 checked14
private noncomputable def box47 : List (Fin 29) := [4,5,10,13,17,21,22]
private noncomputable def pos15 := box47 :: pos13
private noncomputable def neg15 := box47 :: neg12
private noncomputable def mask15 := fullMask 1 box47 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box47 ||| a) eq13
private noncomputable def box48 : List (Fin 29) := [2,7,14,17,20,24,25]
private noncomputable def box49 : List (Fin 29) := [3,6,10,14,20,25,26]
private noncomputable def box50 : List (Fin 29) := [2,10,13,14,18,25,26]
private noncomputable def box51 : List (Fin 29) := [2,9,11,14,20,24,26]
private noncomputable def box52 : List (Fin 29) := [2,6,12,15,21,24,26]
private noncomputable def box53 : List (Fin 29) := [2,5,12,14,20,25,27]
private noncomputable def box54 : List (Fin 29) := [2,6,8,14,19,25,28]
private noncomputable def leaf16 : SignCertificate.Tree 29 := .leaf [(29,box48),(174,box39),(203,box47),(87,box14),(174,box32),(29,box49),(29,box50),(29,box51),(29,box52),(29,box53),(29,box54)] [] 203
private theorem checked16 : leaf16.checkCount tally 6 376740 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box55 : List (Fin 29) := [1,4,7,11,19,22,26]
private noncomputable def pos17 := box55 :: pos15
private noncomputable def neg17 := box55 :: neg12
private noncomputable def mask17 := fullMask 1 box55 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box55 ||| a) eq15
private noncomputable def box56 : List (Fin 29) := [5,10,12,14,18,21,25]
private noncomputable def box57 : List (Fin 29) := [6,10,12,14,17,21,25]
private noncomputable def box58 : List (Fin 29) := [6,9,13,16,17,20,25]
private noncomputable def box59 : List (Fin 29) := [2,6,14,17,18,24,26]
private noncomputable def box60 : List (Fin 29) := [5,9,13,17,18,21,24]
private noncomputable def leaf18 : SignCertificate.Tree 29 := .leaf [(203,box39),(319,box55),(116,box56),(29,box32),(29,box14),(58,box57),(29,box58),(29,box59),(29,box60)] [] 203
private theorem checked18 : leaf18.checkCount tally 6 376740 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 28 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box61 : List (Fin 29) := [3,5,9,13,14,23,25]
private noncomputable def pos19 := box61 :: pos17
private noncomputable def neg19 := box61 :: neg12
private noncomputable def mask19 := fullMask 1 box61 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box61 ||| a) eq17
private noncomputable def box62 : List (Fin 29) := [2,8,10,15,17,22,28]
private noncomputable def box63 : List (Fin 29) := [2,7,11,15,18,21,28]
private noncomputable def box64 : List (Fin 29) := [6,8,12,15,19,22,24]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(58,box39),(203,box61),(145,box13),(174,box14),(29,box62),(87,box63),(116,box32),(29,box64)] [] 203
private theorem checked20 : leaf20.checkCount tally 6 376740 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box65 : List (Fin 29) := [5,7,10,11,13,19,25]
private noncomputable def pos21 := box65 :: pos19
private noncomputable def neg21 := box65 :: neg12
private noncomputable def mask21 : Nat := unionDigits% 29 1 1 seedMask [0,8,11,13,19,22,25] [2,3,5,10,13,21,28] [1,3,7,11,15,23,27] [2,5,11,14,18,20,23] [4,5,10,13,17,21,22] [1,4,7,11,19,22,26] [3,5,9,13,14,23,25] [5,7,10,11,13,19,25]
private theorem cached21 : fullMask 1 box65 ||| mask19 = mask21 := by decide +kernel
private theorem eq21 : fullUnion 1 pos21 = mask21 := (congrArg (fun a => fullMask 1 box65 ||| a) eq19).trans cached21
private noncomputable def box66 : List (Fin 29) := [2,6,13,17,19,21,27]
private noncomputable def box67 : List (Fin 29) := [2,6,12,17,18,22,27]
private noncomputable def box68 : List (Fin 29) := [2,4,14,17,21,24,26]
private noncomputable def box69 : List (Fin 29) := [1,6,12,14,22,24,27]
private noncomputable def box70 : List (Fin 29) := [2,11,14,16,21,23,24]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(87,box66),(29,box67),(203,box39),(232,box65),(29,box68),(29,box32),(174,box13),(58,box69),(29,box70)] [(29,box15)] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box71 : List (Fin 29) := [3,9,10,12,16,19,23]
private noncomputable def pos23 := box71 :: pos21
private noncomputable def neg23 := box71 :: neg12
private noncomputable def mask23 := fullMask 1 box71 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box71 ||| a) eq21
private noncomputable def box72 : List (Fin 29) := [1,6,13,14,21,22,28]
private noncomputable def box73 : List (Fin 29) := [2,6,13,14,15,25,28]
private noncomputable def box74 : List (Fin 29) := [2,6,11,14,21,24,26]
private noncomputable def box75 : List (Fin 29) := [2,5,12,13,21,22,28]
private noncomputable def box76 : List (Fin 29) := [2,4,7,14,21,25,28]
private noncomputable def box77 : List (Fin 29) := [2,6,10,14,18,22,28]
private noncomputable def box78 : List (Fin 29) := [1,5,10,13,21,24,28]
private noncomputable def box79 : List (Fin 29) := [2,6,8,14,21,24,27]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(29,box39),(232,box71),(29,box72),(145,box12),(29,box32),(29,box14),(116,box13),(29,box73),(58,box74),(29,box75),(29,box76),(29,box77),(29,box78),(29,box79)] [] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box80 : List (Fin 29) := [5,7,11,13,14,18,25]
private noncomputable def pos25 := box80 :: pos23
private noncomputable def neg25 := box80 :: neg12
private noncomputable def mask25 := fullMask 1 box80 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box80 ||| a) eq23
private noncomputable def box81 : List (Fin 29) := [2,5,10,12,20,23,28]
private noncomputable def box82 : List (Fin 29) := [2,6,12,17,21,23,25]
private noncomputable def box83 : List (Fin 29) := [2,6,8,15,19,24,27]
private noncomputable def box84 : List (Fin 29) := [3,6,10,11,21,24,27]
private noncomputable def box85 : List (Fin 29) := [2,6,10,13,21,23,27]
private noncomputable def box86 : List (Fin 29) := [6,9,12,14,19,21,24]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(174,box39),(174,box80),(58,box14),(203,box13),(29,box81),(58,box32),(29,box82),(29,box83),(29,box84),(29,box85),(29,box86)] [] 203
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box87 : List (Fin 29) := [1,2,7,10,17,25,27]
private noncomputable def pos27 := box87 :: pos25
private noncomputable def neg27 := box87 :: neg12
private noncomputable def mask27 := fullMask 1 box87 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box87 ||| a) eq25
private noncomputable def box88 : List (Fin 29) := [6,10,12,14,18,21,24]
private noncomputable def box89 : List (Fin 29) := [4,8,11,13,18,22,26]
private noncomputable def box90 : List (Fin 29) := [5,9,11,15,20,21,24]
private noncomputable def box91 : List (Fin 29) := [3,5,9,13,19,22,28]
private noncomputable def box92 : List (Fin 29) := [4,5,11,13,18,21,28]
private noncomputable def box93 : List (Fin 29) := [5,9,13,16,19,21,23]
private noncomputable def box94 : List (Fin 29) := [5,9,11,14,19,23,24]
private noncomputable def box95 : List (Fin 29) := [4,6,12,14,18,22,26]
private noncomputable def box96 : List (Fin 29) := [3,6,11,14,19,23,26]
private noncomputable def box97 : List (Fin 29) := [4,8,13,15,20,21,24]
private noncomputable def box98 : List (Fin 29) := [5,10,12,14,20,21,24]
private noncomputable def leaf28 : SignCertificate.Tree 29 := .leaf [(232,box39),(116,box14),(58,box13),(406,box87),(116,box88),(58,box89),(58,box90),(145,box91),(29,box92),(58,box93),(87,box94),(145,box95),(29,box96),(116,box97),(29,box98)] [] 406
private theorem checked28 : leaf28.checkCount tally 6 376740 mask25 pos25 neg27 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf28 thresholdOK eq25 checked28
private noncomputable def box99 : List (Fin 29) := [2,5,10,13,17,21,26]
private noncomputable def pos29 := box99 :: pos27
private noncomputable def neg29 := box99 :: neg12
private noncomputable def mask29 := fullMask 1 box99 ||| mask27
private theorem eq29 : fullUnion 1 pos29 = mask29 := congrArg (fun a => fullMask 1 box99 ||| a) eq27
private noncomputable def box100 : List (Fin 29) := [4,9,12,14,18,21,25]
private noncomputable def box101 : List (Fin 29) := [5,6,12,14,20,22,25]
private noncomputable def box102 : List (Fin 29) := [3,7,12,14,20,23,25]
private noncomputable def box103 : List (Fin 29) := [2,6,12,14,19,20,28]
private noncomputable def box104 : List (Fin 29) := [4,11,13,14,19,20,25]
private noncomputable def box105 : List (Fin 29) := [4,6,12,15,19,22,25]
private noncomputable def box106 : List (Fin 29) := [4,6,11,16,19,22,25]
private noncomputable def box107 : List (Fin 29) := [4,6,13,17,19,22,24]
private noncomputable def leaf30 : SignCertificate.Tree 29 := .leaf [(174,box39),(58,box13),(174,box32),(29,box100),(58,box101),(174,box99),(29,box102),(29,box103),(29,box104),(29,box105),(29,box106),(29,box107)] [] 203
private theorem checked30 : leaf30.checkCount tally 6 376740 mask27 pos27 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 28 6 pos27 neg29 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf30 thresholdOK eq27 checked30
private noncomputable def box108 : List (Fin 29) := [1,6,10,14,15,21,26]
private noncomputable def pos31 := box108 :: pos29
private noncomputable def neg31 := box108 :: neg12
private noncomputable def mask31 := fullMask 1 box108 ||| mask29
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box108 ||| a) eq29
private noncomputable def box109 : List (Fin 29) := [2,4,9,13,20,23,28]
private noncomputable def box110 : List (Fin 29) := [2,4,9,12,18,25,28]
private noncomputable def box111 : List (Fin 29) := [4,9,12,15,17,20,25]
private noncomputable def box112 : List (Fin 29) := [3,5,12,16,19,23,25]
private noncomputable def box113 : List (Fin 29) := [3,5,13,17,19,22,25]
private noncomputable def box114 : List (Fin 29) := [2,10,12,15,20,22,24]
private noncomputable def box115 : List (Fin 29) := [2,5,11,12,20,22,28]
private noncomputable def box116 : List (Fin 29) := [4,9,13,17,19,20,23]
private noncomputable def box117 : List (Fin 29) := [4,5,7,12,19,23,28]
private noncomputable def leaf32 : SignCertificate.Tree 29 := .leaf [(58,box109),(29,box110),(58,box39),(174,box32),(29,box111),(203,box108),(29,box13),(29,box112),(116,box113),(29,box114),(29,box115),(29,box116),(29,box117)] [] 203
private theorem checked32 : leaf32.checkCount tally 6 376740 mask29 pos29 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 28 6 pos29 neg31 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf32 thresholdOK eq29 checked32
private noncomputable def box118 : List (Fin 29) := [1,3,9,12,16,21,28]
private noncomputable def pos33 := box118 :: pos31
private noncomputable def neg33 := box118 :: neg12
private noncomputable def mask33 := fullMask 1 box118 ||| mask31
private theorem eq33 : fullUnion 1 pos33 = mask33 := congrArg (fun a => fullMask 1 box118 ||| a) eq31
private noncomputable def box119 : List (Fin 29) := [4,5,10,14,17,23,27]
private noncomputable def box120 : List (Fin 29) := [2,6,11,15,20,24,25]
private noncomputable def box121 : List (Fin 29) := [3,7,11,14,19,23,25]
private noncomputable def box122 : List (Fin 29) := [5,7,12,14,18,23,24]
private noncomputable def box123 : List (Fin 29) := [5,7,10,14,18,23,25]
private noncomputable def box124 : List (Fin 29) := [4,6,11,14,19,22,26]
private noncomputable def box125 : List (Fin 29) := [4,6,10,13,19,23,26]
private noncomputable def box126 : List (Fin 29) := [2,5,11,15,19,24,26]
private noncomputable def box127 : List (Fin 29) := [2,6,10,15,19,24,26]
private noncomputable def box128 : List (Fin 29) := [4,8,13,15,19,20,24]
private noncomputable def box129 : List (Fin 29) := [6,10,13,14,15,20,26]
private noncomputable def box130 : List (Fin 29) := [2,4,10,14,22,23,27]
private noncomputable def box131 : List (Fin 29) := [6,10,13,14,19,20,23]
private noncomputable def box132 : List (Fin 29) := [2,7,10,13,20,22,27]
private noncomputable def box133 : List (Fin 29) := [5,10,13,15,17,21,23]
private noncomputable def box134 : List (Fin 29) := [2,8,12,15,18,23,25]
private noncomputable def box135 : List (Fin 29) := [2,6,13,17,19,22,25]
private noncomputable def leaf34 : SignCertificate.Tree 29 := .leaf [(4872,box118),(1015,box119),(899,box120),(1131,box12),(2204,box32),(174,box121),(348,box122),(899,box123),(493,box124),(464,box125),(2059,box13),(1102,box126),(58,box127),(261,box128),(696,box129),(406,box130),(841,box131),(116,box132),(377,box133),(348,box134),(1421,box135)] [] 4872
private theorem checked34 : leaf34.checkCount tally 6 376740 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 28 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box136 : List (Fin 29) := [3,7,10,12,14,16,28]
private noncomputable def pos35 := box136 :: pos33
private noncomputable def neg35 := box136 :: neg12
private noncomputable def mask35 := fullMask 1 box136 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box136 ||| a) eq33
private noncomputable def box137 : List (Fin 29) := [2,6,10,15,20,24,25]
private noncomputable def box138 : List (Fin 29) := [1,5,9,15,19,24,27]
private noncomputable def box139 : List (Fin 29) := [2,5,11,13,22,24,26]
private noncomputable def box140 : List (Fin 29) := [1,5,12,13,17,24,28]
private noncomputable def box141 : List (Fin 29) := [2,9,11,14,19,23,25]
private noncomputable def box142 : List (Fin 29) := [2,5,12,16,19,24,25]
private noncomputable def box143 : List (Fin 29) := [1,6,11,18,20,23,25]
private noncomputable def box144 : List (Fin 29) := [2,6,13,15,21,23,24]
private noncomputable def box145 : List (Fin 29) := [2,6,11,15,18,21,27]
private noncomputable def box146 : List (Fin 29) := [2,6,13,17,19,21,25]
private noncomputable def box147 : List (Fin 29) := [5,9,11,15,18,21,23]
private noncomputable def box148 : List (Fin 29) := [2,6,9,13,19,23,27]
private noncomputable def box149 : List (Fin 29) := [1,5,11,13,20,24,27]
private noncomputable def box150 : List (Fin 29) := [1,5,10,13,21,24,27]
private noncomputable def box151 : List (Fin 29) := [3,5,12,15,19,23,25]
private noncomputable def box152 : List (Fin 29) := [3,6,11,15,18,23,25]
private noncomputable def box153 : List (Fin 29) := [5,6,11,14,18,23,25]
private noncomputable def box154 : List (Fin 29) := [4,5,11,15,19,23,25]
private noncomputable def box155 : List (Fin 29) := [1,6,12,15,21,24,25]
private noncomputable def leaf36 : SignCertificate.Tree 29 := .leaf [(1131,box39),(4640,box136),(58,box137),(5539,box13),(1073,box138),(348,box12),(551,box139),(319,box140),(1044,box141),(319,box142),(174,box143),(174,box144),(609,box145),(2088,box146),(1044,box147),(1247,box148),(319,box149),(1102,box32),(1392,box150),(29,box151),(551,box152),(406,box153),(290,box154),(783,box155)] [] 6090
private theorem checked36 : leaf36.checkCount tally 6 376740 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 28 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box156 : List (Fin 29) := [3,5,12,17,19,21,22]
private noncomputable def pos37 := box156 :: pos35
private noncomputable def neg37 := box156 :: neg12
private noncomputable def mask37 : Nat := unionDigits% 29 1 1 mask21 [3,9,10,12,16,19,23] [5,7,11,13,14,18,25] [1,2,7,10,17,25,27] [2,5,10,13,17,21,26] [1,6,10,14,15,21,26] [1,3,9,12,16,21,28] [3,7,10,12,14,16,28] [3,5,12,17,19,21,22]
private theorem cached37 : fullMask 1 box156 ||| mask35 = mask37 := by decide +kernel
private theorem eq37 : fullUnion 1 pos37 = mask37 := (congrArg (fun a => fullMask 1 box156 ||| a) eq35).trans cached37
private noncomputable def box157 : List (Fin 29) := [2,6,9,13,18,23,27]
private noncomputable def box158 : List (Fin 29) := [5,10,12,14,17,20,23]
private noncomputable def box159 : List (Fin 29) := [2,6,10,13,14,25,28]
private noncomputable def box160 : List (Fin 29) := [2,6,12,16,19,21,25]
private noncomputable def box161 : List (Fin 29) := [5,7,11,13,18,20,26]
private noncomputable def box162 : List (Fin 29) := [5,7,10,14,15,21,27]
private noncomputable def box163 : List (Fin 29) := [2,6,11,15,20,22,25]
private noncomputable def box164 : List (Fin 29) := [4,10,12,14,16,20,25]
private noncomputable def box165 : List (Fin 29) := [6,10,12,13,15,21,25]
private noncomputable def box166 : List (Fin 29) := [2,5,13,14,21,23,25]
private noncomputable def box167 : List (Fin 29) := [2,4,10,13,20,23,27]
private noncomputable def box168 : List (Fin 29) := [4,6,13,14,18,21,25]
private noncomputable def box169 : List (Fin 29) := [2,5,11,14,19,24,26]
private noncomputable def box170 : List (Fin 29) := [2,4,7,13,18,24,28]
private noncomputable def box171 : List (Fin 29) := [2,4,10,15,19,24,26]
private noncomputable def box172 : List (Fin 29) := [4,5,10,13,19,23,26]
private noncomputable def box173 : List (Fin 29) := [5,7,9,14,19,21,25]
private noncomputable def box174 : List (Fin 29) := [5,7,9,13,16,23,26]
private noncomputable def leaf38 : SignCertificate.Tree 29 := .leaf [(406,box13),(58,box157),(493,box39),(58,box158),(609,box32),(290,box159),(87,box160),(348,box156),(29,box161),(87,box162),(58,box163),(87,box164),(116,box165),(58,box166),(58,box167),(116,box14),(87,box168),(116,box169),(29,box170),(58,box171),(58,box172),(29,box173),(29,box174)] [] 812
private theorem checked38 : leaf38.checkCount tally 6 376740 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 28 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box175 : List (Fin 29) := [1,7,10,14,18,20,28]
private noncomputable def box176 : List (Fin 29) := [1,7,10,13,17,23,27]
private noncomputable def box177 : List (Fin 29) := [1,7,10,11,18,22,28]
private noncomputable def box178 : List (Fin 29) := [2,7,12,14,19,21,25]
private noncomputable def box179 : List (Fin 29) := [1,3,6,19,21,25,26]
private noncomputable def box180 : List (Fin 29) := [1,5,6,16,20,23,27]
private noncomputable def box181 : List (Fin 29) := [2,5,6,16,19,21,28]
private noncomputable def box182 : List (Fin 29) := [3,10,15,16,17,18,24]
private noncomputable def box183 : List (Fin 29) := [0,9,13,16,18,24,25]
private noncomputable def box184 : List (Fin 29) := [5,9,11,15,17,18,24]
private noncomputable def box185 : List (Fin 29) := [5,9,12,15,16,18,24]
private noncomputable def box186 : List (Fin 29) := [2,4,11,15,17,24,26]
private noncomputable def box187 : List (Fin 29) := [3,6,9,13,14,24,27]
private noncomputable def box188 : List (Fin 29) := [2,5,11,13,21,23,25]
private noncomputable def box189 : List (Fin 29) := [3,9,10,11,13,25,27]
private noncomputable def box190 : List (Fin 29) := [4,5,9,11,13,24,28]
private noncomputable def box191 : List (Fin 29) := [3,5,11,13,19,22,26]
private noncomputable def box192 : List (Fin 29) := [3,5,11,12,19,21,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(406,box175),(1363,box176),(2233,box177),(3567,box178),(522,box179),(1363,box180),(696,box181),(174,box182),(29,box183),(406,box184),(1885,box185),(957,box186),(1740,box39),(4118,box13),(2639,box187),(667,box188),(87,box189),(812,box190),(290,box191),(435,box192)] [] 5887
private theorem checked39 : leaf39.checkCount tally 6 376740 mask37 pos37 neg12 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos37 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq37 checked39
private theorem ok37 : SignCertificate.Excludes 28 6 pos35 neg12 := SignCertificate.splitExcludes box156 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 28 6 pos33 neg12 := SignCertificate.splitExcludes box136 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 28 6 pos31 neg12 := SignCertificate.splitExcludes box118 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 28 6 pos29 neg12 := SignCertificate.splitExcludes box108 (by decide) ok33 ok32
private theorem ok29 : SignCertificate.Excludes 28 6 pos27 neg12 := SignCertificate.splitExcludes box99 (by decide) ok31 ok30
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg12 := SignCertificate.splitExcludes box87 (by decide) ok29 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg12 := SignCertificate.splitExcludes box80 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg12 := SignCertificate.splitExcludes box71 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg12 := SignCertificate.splitExcludes box65 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos17 neg12 := SignCertificate.splitExcludes box61 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 28 6 pos15 neg12 := SignCertificate.splitExcludes box55 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg12 := SignCertificate.splitExcludes box47 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos10 neg12 := SignCertificate.splitExcludes box40 (by decide) ok15 ok14
private noncomputable def box193 : List (Fin 29) := [1,3,9,14,18,21,25]
private noncomputable def pos40 := box193 :: pos12
private noncomputable def neg40 := box193 :: neg9
private noncomputable def mask40 := fullMask 1 box193 ||| mask12
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box193 ||| a) eq12
private noncomputable def box194 : List (Fin 29) := [7,11,13,14,17,22,24]
private noncomputable def box195 : List (Fin 29) := [8,12,13,16,17,20,24]
private noncomputable def box196 : List (Fin 29) := [5,6,12,13,16,24,27]
private noncomputable def box197 : List (Fin 29) := [5,6,10,13,16,23,28]
private noncomputable def box198 : List (Fin 29) := [5,6,10,12,17,23,28]
private noncomputable def box199 : List (Fin 29) := [5,7,11,13,15,23,28]
private noncomputable def box200 : List (Fin 29) := [6,9,10,12,16,23,27]
private noncomputable def box201 : List (Fin 29) := [2,7,11,13,17,24,28]
private noncomputable def box202 : List (Fin 29) := [2,5,12,16,17,24,28]
private noncomputable def box203 : List (Fin 29) := [2,7,12,15,17,24,27]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(174,box13),(29,box194),(29,box195),(638,box193),(29,box196),(203,box197),(58,box198),(87,box199),(29,box200),(87,box14),(203,box32),(29,box201),(29,box202),(58,box203)] [] 406
private theorem checked41 : leaf41.checkCount tally 6 376740 mask12 pos12 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos12 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq12 checked41
private noncomputable def box204 : List (Fin 29) := [3,5,7,10,14,15,28]
private noncomputable def pos42 := box204 :: pos40
private noncomputable def neg42 := box204 :: neg9
private noncomputable def mask42 := fullMask 1 box204 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box204 ||| a) eq40
private noncomputable def box205 : List (Fin 29) := [2,11,13,18,19,22,25]
private noncomputable def box206 : List (Fin 29) := [2,11,13,15,19,24,25]
private noncomputable def box207 : List (Fin 29) := [6,9,12,13,21,23,24]
private noncomputable def box208 : List (Fin 29) := [2,10,13,16,21,22,25]
private noncomputable def box209 : List (Fin 29) := [2,10,12,15,21,23,25]
private noncomputable def box210 : List (Fin 29) := [2,6,13,17,22,24,25]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(203,box204),(203,box13),(87,box32),(58,box205),(29,box206),(116,box14),(29,box207),(29,box208),(29,box209),(58,box210)] [] 203
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box211 : List (Fin 29) := [2,3,7,10,14,23,28]
private noncomputable def pos44 := box211 :: pos42
private noncomputable def neg44 := box211 :: neg9
private noncomputable def mask44 := fullMask 1 box211 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box211 ||| a) eq42
private noncomputable def box212 : List (Fin 29) := [6,10,12,15,16,21,25]
private noncomputable def box213 : List (Fin 29) := [5,9,11,13,17,24,25]
private noncomputable def box214 : List (Fin 29) := [4,9,13,15,18,22,24]
private noncomputable def box215 : List (Fin 29) := [5,9,13,15,17,20,25]
private noncomputable def box216 : List (Fin 29) := [5,11,13,15,19,20,24]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(145,box13),(203,box211),(29,box212),(174,box14),(87,box213),(58,box12),(29,box32),(58,box214),(29,box215),(29,box216)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box217 : List (Fin 29) := [3,5,9,11,13,21,25]
private noncomputable def pos46 := box217 :: pos44
private noncomputable def neg46 := box217 :: neg9
private noncomputable def mask46 : Nat := unionDigits% 29 1 1 seedMask [0,8,11,13,19,22,25] [2,3,5,10,13,21,28] [1,3,7,11,15,23,27] [0,3,8,15,16,23,28] [1,3,9,14,18,21,25] [3,5,7,10,14,15,28] [2,3,7,10,14,23,28] [3,5,9,11,13,21,25]
private theorem cached46 : fullMask 1 box217 ||| mask44 = mask46 := by decide +kernel
private theorem eq46 : fullUnion 1 pos46 = mask46 := (congrArg (fun a => fullMask 1 box217 ||| a) eq44).trans cached46
private noncomputable def box218 : List (Fin 29) := [2,10,12,15,16,22,28]
private noncomputable def box219 : List (Fin 29) := [2,7,10,14,17,24,28]
private noncomputable def box220 : List (Fin 29) := [2,4,11,16,19,24,28]
private noncomputable def box221 : List (Fin 29) := [2,7,11,15,19,21,28]
private noncomputable def box222 : List (Fin 29) := [2,6,10,15,18,23,28]
private noncomputable def box223 : List (Fin 29) := [4,12,14,15,17,22,24]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(145,box13),(203,box217),(29,box218),(29,box219),(116,box32),(145,box14),(29,box220),(29,box221),(87,box222),(29,box223)] [] 203
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box224 : List (Fin 29) := [3,10,11,12,14,17,22]
private noncomputable def pos48 := box224 :: pos46
private noncomputable def neg48 := box224 :: neg9
private noncomputable def mask48 := fullMask 1 box224 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box224 ||| a) eq46
private noncomputable def box225 : List (Fin 29) := [2,6,9,14,21,24,27]
private noncomputable def box226 : List (Fin 29) := [2,6,9,13,19,24,28]
private noncomputable def box227 : List (Fin 29) := [4,6,9,16,21,24,25]
private noncomputable def box228 : List (Fin 29) := [2,4,8,16,23,24,28]
private noncomputable def box229 : List (Fin 29) := [2,5,9,16,20,23,28]
private noncomputable def box230 : List (Fin 29) := [2,4,9,14,21,25,28]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(116,box13),(203,box224),(145,box12),(29,box225),(58,box32),(58,box226),(87,box14),(29,box227),(29,box228),(58,box229),(29,box230)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box231 : List (Fin 29) := [1,5,12,14,16,19,24]
private noncomputable def pos50 := box231 :: pos48
private noncomputable def neg50 := box231 :: neg9
private noncomputable def mask50 := fullMask 1 box231 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box231 ||| a) eq48
private noncomputable def box232 : List (Fin 29) := [5,7,10,13,15,23,28]
private noncomputable def box233 : List (Fin 29) := [2,11,12,13,21,23,26]
private noncomputable def box234 : List (Fin 29) := [2,7,10,13,19,23,28]
private noncomputable def box235 : List (Fin 29) := [2,6,11,13,19,23,28]
private noncomputable def box236 : List (Fin 29) := [2,6,9,15,21,23,27]
private noncomputable def box237 : List (Fin 29) := [3,4,9,15,22,23,28]
private noncomputable def box238 : List (Fin 29) := [3,6,9,10,21,26,28]
private noncomputable def box239 : List (Fin 29) := [3,8,10,13,18,21,28]
private noncomputable def box240 : List (Fin 29) := [4,7,9,11,21,22,28]
private noncomputable def box241 : List (Fin 29) := [3,7,10,15,18,23,26]
private noncomputable def box242 : List (Fin 29) := [3,10,11,13,20,22,26]
private noncomputable def box243 : List (Fin 29) := [3,9,10,13,17,23,27]
private noncomputable def box244 : List (Fin 29) := [3,6,11,12,21,23,27]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(1653,box13),(145,box232),(3567,box231),(1740,box32),(58,box233),(203,box234),(203,box235),(493,box236),(754,box237),(522,box238),(580,box239),(232,box240),(319,box241),(58,box242),(58,box243),(348,box244)] [] 2639
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box245 : List (Fin 29) := [0,2,8,15,20,23,28]
private noncomputable def pos52 := box245 :: pos50
private noncomputable def neg52 := box245 :: neg9
private noncomputable def mask52 := fullMask 1 box245 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box245 ||| a) eq50
private noncomputable def box246 : List (Fin 29) := [5,7,10,13,14,18,24]
private noncomputable def pos53 := box246 :: pos50
private noncomputable def neg53 := box246 :: neg52
private noncomputable def mask53 := fullMask 1 box246 ||| mask50
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box246 ||| a) eq50
private noncomputable def box247 : List (Fin 29) := [3,6,10,12,19,24,27]
private noncomputable def box248 : List (Fin 29) := [3,9,12,14,16,22,27]
private noncomputable def box249 : List (Fin 29) := [2,6,11,16,17,24,27]
private noncomputable def box250 : List (Fin 29) := [3,4,12,15,18,25,27]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(203,box245),(232,box246),(29,box14),(174,box13),(116,box247),(29,box248),(29,box249),(29,box250)] [] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask50 pos50 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos50 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq50 checked54
private noncomputable def box251 : List (Fin 29) := [1,3,5,10,15,25,28]
private noncomputable def pos55 := box251 :: pos53
private noncomputable def neg55 := box251 :: neg52
private noncomputable def mask55 := fullMask 1 box251 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box251 ||| a) eq53
private noncomputable def box252 : List (Fin 29) := [2,7,12,14,17,23,27]
private noncomputable def box253 : List (Fin 29) := [4,9,13,14,19,22,24]
private noncomputable def box254 : List (Fin 29) := [6,9,12,14,18,21,24]
private noncomputable def box255 : List (Fin 29) := [7,9,12,16,18,21,23]
private noncomputable def box256 : List (Fin 29) := [7,10,13,16,17,21,23]
private noncomputable def box257 : List (Fin 29) := [4,11,13,16,18,22,23]
private noncomputable def box258 : List (Fin 29) := [6,8,13,16,19,21,23]
private noncomputable def box259 : List (Fin 29) := [2,9,11,14,19,21,27]
private noncomputable def box260 : List (Fin 29) := [2,6,11,13,20,23,27]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(203,box251),(87,box32),(58,box252),(87,box14),(116,box13),(58,box253),(58,box254),(29,box255),(29,box256),(29,box257),(29,box258),(29,box259),(29,box260)] [] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box261 : List (Fin 29) := [3,5,10,14,16,21,25]
private noncomputable def pos57 := box261 :: pos55
private noncomputable def neg57 := box261 :: neg52
private noncomputable def mask57 := fullMask 1 box261 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box261 ||| a) eq55
private noncomputable def box262 : List (Fin 29) := [4,5,11,13,19,22,27]
private noncomputable def box263 : List (Fin 29) := [3,7,12,13,19,22,26]
private noncomputable def box264 : List (Fin 29) := [4,9,12,13,17,21,26]
private noncomputable def box265 : List (Fin 29) := [4,9,13,17,18,22,23]
private noncomputable def box266 : List (Fin 29) := [4,6,9,13,17,22,28]
private noncomputable def box267 : List (Fin 29) := [2,4,12,13,19,24,28]
private noncomputable def box268 : List (Fin 29) := [2,6,13,15,19,22,26]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(29,box262),(145,box245),(232,box261),(174,box32),(29,box263),(29,box264),(87,box14),(29,box265),(29,box266),(29,box267),(29,box268)] [] 203
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box269 : List (Fin 29) := [1,5,9,10,14,24,27]
private noncomputable def pos59 := box269 :: pos57
private noncomputable def neg59 := box269 :: neg52
private noncomputable def mask59 := fullMask 1 box269 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box269 ||| a) eq57
private noncomputable def box270 : List (Fin 29) := [4,6,12,16,19,21,25]
private noncomputable def box271 : List (Fin 29) := [4,8,12,13,17,21,26]
private noncomputable def box272 : List (Fin 29) := [4,8,11,13,19,22,25]
private noncomputable def box273 : List (Fin 29) := [3,6,8,12,18,23,28]
private noncomputable def box274 : List (Fin 29) := [3,6,10,13,16,23,28]
private noncomputable def box275 : List (Fin 29) := [2,7,13,16,17,22,26]
private noncomputable def box276 : List (Fin 29) := [2,6,12,15,18,23,26]
private noncomputable def box277 : List (Fin 29) := [2,6,12,16,18,22,26]
private noncomputable def box278 : List (Fin 29) := [3,7,13,17,18,21,25]
private noncomputable def box279 : List (Fin 29) := [3,7,11,15,19,22,25]
private noncomputable def box280 : List (Fin 29) := [7,11,13,16,18,19,23]
private noncomputable def box281 : List (Fin 29) := [2,7,11,13,18,21,28]
private noncomputable def box282 : List (Fin 29) := [3,4,11,15,17,23,28]
private noncomputable def box283 : List (Fin 29) := [4,11,12,15,19,21,23]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(174,box245),(406,box269),(116,box270),(29,box271),(29,box272),(29,box273),(58,box274),(29,box275),(29,box276),(87,box277),(87,box14),(145,box13),(145,box278),(116,box279),(29,box280),(87,box281),(58,box282),(29,box283)] [] 406
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private noncomputable def box284 : List (Fin 29) := [1,5,9,15,19,21,23]
private noncomputable def pos61 := box284 :: pos59
private noncomputable def neg61 := box284 :: neg52
private noncomputable def mask61 := fullMask 1 box284 ||| mask59
private theorem eq61 : fullUnion 1 pos61 = mask61 := congrArg (fun a => fullMask 1 box284 ||| a) eq59
private noncomputable def box285 : List (Fin 29) := [3,6,10,12,17,24,27]
private noncomputable def box286 : List (Fin 29) := [4,7,9,13,14,25,28]
private noncomputable def box287 : List (Fin 29) := [3,7,12,14,17,22,26]
private noncomputable def box288 : List (Fin 29) := [2,8,11,13,16,22,28]
private noncomputable def box289 : List (Fin 29) := [4,9,11,13,16,20,27]
private noncomputable def box290 : List (Fin 29) := [3,6,10,13,18,22,27]
private noncomputable def box291 : List (Fin 29) := [3,6,11,13,18,20,28]
private noncomputable def box292 : List (Fin 29) := [2,4,11,13,20,24,27]
private noncomputable def box293 : List (Fin 29) := [2,4,12,14,17,24,28]
private noncomputable def box294 : List (Fin 29) := [4,6,11,14,16,25,26]
private noncomputable def box295 : List (Fin 29) := [2,6,11,14,18,25,26]
private noncomputable def box296 : List (Fin 29) := [3,8,12,13,20,22,25]
private noncomputable def box297 : List (Fin 29) := [3,7,10,13,17,25,26]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(1363,box284),(377,box245),(87,box285),(609,box32),(58,box286),(290,box287),(203,box288),(116,box289),(319,box290),(232,box291),(87,box292),(348,box293),(377,box294),(58,box295),(29,box296),(261,box297),(232,box13)] [] 1218
private theorem checked62 : leaf62.checkCount tally 6 376740 mask59 pos59 neg61 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos59 neg61 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq59 checked62
private noncomputable def box298 : List (Fin 29) := [3,5,10,14,17,22,25]
private noncomputable def pos63 := box298 :: pos61
private noncomputable def neg63 := box298 :: neg52
private noncomputable def mask63 : Nat := unionDigits% 29 1 1 mask46 [3,10,11,12,14,17,22] [1,5,12,14,16,19,24] [5,7,10,13,14,18,24] [1,3,5,10,15,25,28] [3,5,10,14,16,21,25] [1,5,9,10,14,24,27] [1,5,9,15,19,21,23] [3,5,10,14,17,22,25]
private theorem cached63 : fullMask 1 box298 ||| mask61 = mask63 := by decide +kernel
private theorem eq63 : fullUnion 1 pos63 = mask63 := (congrArg (fun a => fullMask 1 box298 ||| a) eq61).trans cached63
private noncomputable def box299 : List (Fin 29) := [4,8,9,12,16,21,28]
private noncomputable def box300 : List (Fin 29) := [4,8,9,13,16,22,27]
private noncomputable def box301 : List (Fin 29) := [4,6,12,13,16,20,28]
private noncomputable def box302 : List (Fin 29) := [4,7,12,13,15,20,28]
private noncomputable def box303 : List (Fin 29) := [4,9,11,13,17,19,27]
private noncomputable def box304 : List (Fin 29) := [4,9,12,14,18,21,24]
private noncomputable def box305 : List (Fin 29) := [3,4,10,13,19,24,27]
private noncomputable def box306 : List (Fin 29) := [4,7,9,13,17,23,26]
private noncomputable def box307 : List (Fin 29) := [2,4,11,13,19,23,28]
private noncomputable def box308 : List (Fin 29) := [2,4,12,16,19,24,26]
private noncomputable def box309 : List (Fin 29) := [4,7,12,15,16,21,26]
private noncomputable def box310 : List (Fin 29) := [4,7,11,13,18,21,26]
private noncomputable def box311 : List (Fin 29) := [5,8,11,13,16,21,26]
private noncomputable def box312 : List (Fin 29) := [4,6,9,13,15,23,28]
private noncomputable def box313 : List (Fin 29) := [4,9,12,13,16,24,25]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(1769,box245),(2349,box298),(1595,box32),(1508,box14),(58,box299),(87,box300),(319,box301),(87,box302),(29,box303),(348,box304),(493,box148),(232,box305),(58,box306),(87,box307),(87,box308),(203,box309),(493,box310),(87,box311),(116,box312),(87,box313)] [] 2436
private theorem checked64 : leaf64.checkCount tally 6 376740 mask61 pos61 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos61 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq61 checked64
private noncomputable def box314 : List (Fin 29) := [3,10,12,14,16,19,23]
private noncomputable def pos65 := box314 :: pos63
private noncomputable def neg65 := box314 :: neg52
private noncomputable def mask65 := fullMask 1 box314 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box314 ||| a) eq63
private noncomputable def box315 : List (Fin 29) := [5,6,9,12,22,24,25]
private noncomputable def box316 : List (Fin 29) := [5,6,10,14,18,24,25]
private noncomputable def box317 : List (Fin 29) := [1,9,11,16,17,24,26]
private noncomputable def box318 : List (Fin 29) := [3,6,9,11,21,24,26]
private noncomputable def box319 : List (Fin 29) := [5,6,11,12,16,22,27]
private noncomputable def box320 : List (Fin 29) := [4,6,10,13,15,21,28]
private noncomputable def box321 : List (Fin 29) := [6,7,11,13,15,22,26]
private noncomputable def box322 : List (Fin 29) := [2,6,9,14,17,22,28]
private noncomputable def box323 : List (Fin 29) := [2,5,6,13,20,25,28]
private noncomputable def box324 : List (Fin 29) := [2,6,11,13,17,21,28]
private noncomputable def box325 : List (Fin 29) := [5,9,13,14,16,21,24]
private noncomputable def box326 : List (Fin 29) := [5,9,11,13,18,20,25]
private noncomputable def box327 : List (Fin 29) := [2,6,9,12,21,25,26]
private noncomputable def box328 : List (Fin 29) := [2,5,8,13,19,25,27]
private noncomputable def box329 : List (Fin 29) := [2,6,12,13,18,24,26]
private noncomputable def box330 : List (Fin 29) := [2,6,12,15,19,24,25]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(3596,box245),(1073,box315),(58,box316),(58,box317),(9425,box13),(754,box318),(10817,box314),(5945,box32),(174,box319),(2146,box320),(725,box321),(4901,box12),(174,box322),(3741,box323),(1914,box324),(522,box325),(551,box326),(493,box327),(551,box328),(116,box329),(203,box330)] [] 11571
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box331 : List (Fin 29) := [5,9,11,12,17,19,25]
private noncomputable def pos67 := box331 :: pos65
private noncomputable def neg67 := box331 :: neg52
private noncomputable def mask67 := fullMask 1 box331 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box331 ||| a) eq65
private noncomputable def box332 : List (Fin 29) := [2,6,9,13,18,22,27]
private noncomputable def box333 : List (Fin 29) := [2,6,14,16,18,21,25]
private noncomputable def box334 : List (Fin 29) := [2,6,10,13,17,22,27]
private noncomputable def box335 : List (Fin 29) := [1,3,11,16,20,24,26]
private noncomputable def box336 : List (Fin 29) := [3,7,10,13,15,22,27]
private noncomputable def box337 : List (Fin 29) := [1,5,9,13,18,23,28]
private noncomputable def box338 : List (Fin 29) := [1,4,7,14,22,24,27]
private noncomputable def box339 : List (Fin 29) := [1,6,12,16,19,23,25]
private noncomputable def box340 : List (Fin 29) := [3,6,12,16,19,21,24]
private noncomputable def box341 : List (Fin 29) := [3,6,9,13,17,21,27]
private noncomputable def box342 : List (Fin 29) := [2,6,10,14,15,24,27]
private noncomputable def box343 : List (Fin 29) := [2,5,9,14,19,24,26]
private noncomputable def box344 : List (Fin 29) := [1,4,10,15,18,24,27]
private noncomputable def box345 : List (Fin 29) := [3,7,10,13,19,23,25]
private noncomputable def box346 : List (Fin 29) := [4,7,10,13,16,21,26]
private noncomputable def box347 : List (Fin 29) := [5,6,11,14,18,21,25]
private noncomputable def box348 : List (Fin 29) := [1,5,10,14,21,24,26]
private noncomputable def box349 : List (Fin 29) := [1,3,11,14,18,24,28]
private noncomputable def box350 : List (Fin 29) := [2,5,12,14,18,21,27]
private noncomputable def box351 : List (Fin 29) := [2,7,10,14,18,22,26]
private noncomputable def box352 : List (Fin 29) := [3,6,9,12,18,23,26]
private noncomputable def box353 : List (Fin 29) := [2,3,10,14,20,23,27]
private noncomputable def box354 : List (Fin 29) := [3,6,9,14,16,22,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(1450,box32),(14471,box245),(2842,box332),(1624,box333),(1015,box334),(261,box335),(9048,box13),(4988,box336),(13398,box331),(3277,box337),(3944,box338),(4321,box339),(5887,box340),(1508,box341),(1885,box342),(696,box343),(1305,box344),(667,box345),(10672,box346),(2639,box347),(2320,box348),(7221,box349),(319,box350),(2320,box12),(928,box351),(1044,box352),(1189,box353),(2204,box354)] [] 24969
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box355 : List (Fin 29) := [1,5,6,18,20,23,25]
private noncomputable def box356 : List (Fin 29) := [1,5,6,14,20,22,27]
private noncomputable def box357 : List (Fin 29) := [1,6,11,13,21,23,24]
private noncomputable def box358 : List (Fin 29) := [2,5,8,9,20,22,27]
private noncomputable def box359 : List (Fin 29) := [8,10,13,16,17,18,20]
private noncomputable def box360 : List (Fin 29) := [8,10,13,14,16,19,21]
private noncomputable def box361 : List (Fin 29) := [8,11,12,15,17,19,20]
private noncomputable def box362 : List (Fin 29) := [1,3,4,13,20,25,28]
private noncomputable def box363 : List (Fin 29) := [1,2,4,17,21,25,27]
private noncomputable def box364 : List (Fin 29) := [0,5,8,15,20,24,26]
private noncomputable def box365 : List (Fin 29) := [0,5,9,12,19,23,28]
private noncomputable def box366 : List (Fin 29) := [3,9,11,14,16,18,26]
private noncomputable def box367 : List (Fin 29) := [3,7,9,10,16,18,28]
private noncomputable def box368 : List (Fin 29) := [3,7,11,14,15,17,27]
private noncomputable def box369 : List (Fin 29) := [3,7,9,11,16,19,27]
private noncomputable def box370 : List (Fin 29) := [3,7,11,15,16,18,26]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(609,box355),(261,box356),(609,box357),(377,box358),(406,box359),(174,box360),(290,box361),(638,box362),(580,box363),(899,box364),(928,box365),(841,box366),(261,box367),(551,box368),(58,box369),(87,box370)] [] 1827
private theorem checked69 : leaf69.checkCount tally 6 376740 mask67 pos67 neg52 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq67 checked69
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg52 := SignCertificate.splitExcludes box331 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg52 := SignCertificate.splitExcludes box314 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos61 neg52 := SignCertificate.splitExcludes box298 (by decide) ok65 ok64
private theorem ok61 : SignCertificate.Excludes 28 6 pos59 neg52 := SignCertificate.splitExcludes box284 (by decide) ok63 ok62
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg52 := SignCertificate.splitExcludes box269 (by decide) ok61 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg52 := SignCertificate.splitExcludes box261 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg52 := SignCertificate.splitExcludes box251 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.splitExcludes box246 (by decide) ok55 ok54
private noncomputable def box371 : List (Fin 29) := [1,3,7,8,13,25,28]
private noncomputable def pos70 := box371 :: pos52
private noncomputable def neg70 := box371 :: neg9
private noncomputable def mask70 := fullMask 1 box371 ||| mask52
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box371 ||| a) eq52
private noncomputable def box372 : List (Fin 29) := [2,6,13,14,18,23,27]
private noncomputable def box373 : List (Fin 29) := [4,10,12,15,18,21,24]
private noncomputable def box374 : List (Fin 29) := [4,9,11,15,18,22,24]
private noncomputable def box375 : List (Fin 29) := [2,5,11,14,19,24,27]
private noncomputable def box376 : List (Fin 29) := [2,5,11,16,19,23,27]
private noncomputable def box377 : List (Fin 29) := [2,6,10,16,18,23,27]
private noncomputable def box378 : List (Fin 29) := [2,10,12,15,17,21,27]
private noncomputable def box379 : List (Fin 29) := [2,5,11,15,20,23,27]
private noncomputable def box380 : List (Fin 29) := [5,9,13,15,19,21,23]
private noncomputable def box381 : List (Fin 29) := [5,8,11,16,18,21,24]
private noncomputable def box382 : List (Fin 29) := [6,10,11,14,17,22,24]
private noncomputable def box383 : List (Fin 29) := [2,5,12,16,18,23,27]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(116,box13),(203,box371),(87,box14),(29,box372),(58,box373),(29,box374),(29,box375),(29,box376),(29,box377),(29,box378),(29,box379),(58,box380),(29,box381),(58,box382),(29,box383)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask52 pos52 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos52 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq52 checked71
private noncomputable def box384 : List (Fin 29) := [0,4,8,13,17,25,27]
private noncomputable def pos72 := box384 :: pos70
private noncomputable def neg72 := box384 :: neg9
private noncomputable def mask72 := fullMask 1 box384 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box384 ||| a) eq70
private noncomputable def box385 : List (Fin 29) := [3,5,9,13,16,20,24]
private noncomputable def pos73 := box385 :: pos70
private noncomputable def neg73 := box385 :: neg72
private noncomputable def mask73 := fullMask 1 box385 ||| mask70
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box385 ||| a) eq70
private noncomputable def box386 : List (Fin 29) := [2,6,13,15,21,22,26]
private noncomputable def box387 : List (Fin 29) := [1,6,12,15,19,23,28]
private noncomputable def box388 : List (Fin 29) := [2,7,10,15,19,22,27]
private noncomputable def box389 : List (Fin 29) := [2,9,10,14,18,21,28]
private noncomputable def box390 : List (Fin 29) := [2,7,11,12,18,23,28]
private noncomputable def box391 : List (Fin 29) := [2,7,11,15,19,23,26]
private noncomputable def box392 : List (Fin 29) := [2,10,11,14,20,22,26]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(29,box386),(87,box384),(232,box385),(116,box387),(87,box13),(29,box388),(29,box389),(87,box32),(58,box390),(29,box14),(29,box391),(29,box392)] [] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask70 pos70 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos70 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq70 checked74
private noncomputable def box393 : List (Fin 29) := [3,5,10,14,18,21,23]
private noncomputable def pos75 := box393 :: pos73
private noncomputable def neg75 := box393 :: neg72
private noncomputable def mask75 := fullMask 1 box393 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box393 ||| a) eq73
private noncomputable def box394 : List (Fin 29) := [2,6,10,14,16,25,28]
private noncomputable def box395 : List (Fin 29) := [2,8,11,15,19,22,26]
private noncomputable def box396 : List (Fin 29) := [2,6,12,15,21,22,26]
private noncomputable def box397 : List (Fin 29) := [2,8,12,14,15,24,28]
private noncomputable def box398 : List (Fin 29) := [2,7,10,15,16,23,28]
private noncomputable def box399 : List (Fin 29) := [2,8,9,15,16,24,28]
private noncomputable def box400 : List (Fin 29) := [2,7,9,13,20,22,28]
private noncomputable def box401 : List (Fin 29) := [6,9,12,15,16,20,25]
private noncomputable def box402 : List (Fin 29) := [2,7,10,12,17,24,28]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(29,box394),(435,box32),(696,box384),(841,box393),(406,box14),(58,box395),(261,box396),(29,box397),(232,box398),(58,box399),(116,box400),(87,box401),(29,box402),(87,box13)] [] 812
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box403 : List (Fin 29) := [5,7,9,11,15,18,23]
private noncomputable def pos77 := box403 :: pos75
private noncomputable def neg77 := box403 :: neg72
private noncomputable def mask77 := fullMask 1 box403 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box403 ||| a) eq75
private noncomputable def box404 : List (Fin 29) := [2,3,10,18,20,24,28]
private noncomputable def box405 : List (Fin 29) := [3,8,11,14,21,22,25]
private noncomputable def box406 : List (Fin 29) := [2,6,10,14,16,24,28]
private noncomputable def box407 : List (Fin 29) := [2,3,13,14,22,24,28]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(203,box403),(174,box384),(174,box14),(87,box404),(58,box13),(29,box405),(29,box406),(87,box407)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box408 : List (Fin 29) := [1,3,7,9,18,24,27]
private noncomputable def pos79 := box408 :: pos77
private noncomputable def neg79 := box408 :: neg72
private noncomputable def mask79 : Nat := unionDigits% 29 1 1 mask46 [3,10,11,12,14,17,22] [1,5,12,14,16,19,24] [0,2,8,15,20,23,28] [1,3,7,8,13,25,28] [3,5,9,13,16,20,24] [3,5,10,14,18,21,23] [5,7,9,11,15,18,23] [1,3,7,9,18,24,27]
private theorem cached79 : fullMask 1 box408 ||| mask77 = mask79 := by decide +kernel
private theorem eq79 : fullUnion 1 pos79 = mask79 := (congrArg (fun a => fullMask 1 box408 ||| a) eq77).trans cached79
private noncomputable def box409 : List (Fin 29) := [2,5,13,16,21,23,25]
private noncomputable def box410 : List (Fin 29) := [4,5,11,14,15,23,28]
private noncomputable def box411 : List (Fin 29) := [2,5,11,12,19,23,28]
private noncomputable def box412 : List (Fin 29) := [5,8,10,12,14,22,28]
private noncomputable def box413 : List (Fin 29) := [2,6,12,14,16,22,28]
private noncomputable def box414 : List (Fin 29) := [2,8,11,15,16,22,27]
private noncomputable def box415 : List (Fin 29) := [2,8,13,15,16,23,26]
private noncomputable def box416 : List (Fin 29) := [2,8,12,15,19,22,25]
private noncomputable def box417 : List (Fin 29) := [4,10,11,14,17,21,25]
private noncomputable def box418 : List (Fin 29) := [5,10,13,15,17,22,23]
private noncomputable def box419 : List (Fin 29) := [5,10,13,14,16,20,25]
private noncomputable def box420 : List (Fin 29) := [2,6,11,13,19,21,28]
private noncomputable def box421 : List (Fin 29) := [2,6,10,13,20,21,28]
private noncomputable def box422 : List (Fin 29) := [2,6,12,15,20,23,25]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(609,box408),(232,box13),(29,box384),(348,box14),(29,box409),(145,box410),(87,box411),(116,box412),(29,box413),(87,box414),(29,box415),(116,box416),(232,box417),(116,box418),(87,box419),(58,box420),(58,box421),(116,box422)] [] 609
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box423 : List (Fin 29) := [2,5,9,10,14,23,28]
private noncomputable def pos81 := box423 :: pos79
private noncomputable def neg81 := box423 :: neg72
private noncomputable def mask81 := fullMask 1 box423 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box423 ||| a) eq79
private noncomputable def box424 : List (Fin 29) := [3,5,9,17,21,24,25]
private noncomputable def box425 : List (Fin 29) := [3,7,10,13,16,21,28]
private noncomputable def box426 : List (Fin 29) := [3,10,13,15,18,21,24]
private noncomputable def box427 : List (Fin 29) := [1,7,14,18,19,23,25]
private noncomputable def box428 : List (Fin 29) := [3,7,11,16,19,23,24]
private noncomputable def box429 : List (Fin 29) := [3,7,13,17,18,22,24]
private noncomputable def box430 : List (Fin 29) := [5,7,13,15,16,21,25]
private noncomputable def box431 : List (Fin 29) := [3,6,12,15,19,22,25]
private noncomputable def box432 : List (Fin 29) := [4,7,12,15,17,21,25]
private noncomputable def box433 : List (Fin 29) := [3,7,11,13,16,22,27]
private noncomputable def box434 : List (Fin 29) := [4,7,12,14,18,21,25]
private noncomputable def box435 : List (Fin 29) := [2,7,15,16,20,22,24]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(406,box424),(1015,box425),(4785,box13),(7917,box423),(3683,box426),(319,box427),(696,box428),(290,box429),(2871,box32),(377,box430),(5510,box14),(2523,box431),(1131,box12),(3248,box384),(203,box432),(319,box433),(696,box434),(1015,box435)] [] 8932
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box436 : List (Fin 29) := [3,6,10,11,14,19,28]
private noncomputable def pos83 := box436 :: pos81
private noncomputable def neg83 := box436 :: neg72
private noncomputable def mask83 := fullMask 1 box436 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box436 ||| a) eq81
private noncomputable def box437 : List (Fin 29) := [1,5,7,15,21,24,28]
private noncomputable def box438 : List (Fin 29) := [2,9,12,15,18,23,24]
private noncomputable def box439 : List (Fin 29) := [2,7,13,16,18,21,25]
private noncomputable def box440 : List (Fin 29) := [5,9,12,13,16,23,24]
private noncomputable def box441 : List (Fin 29) := [2,5,10,16,21,24,25]
private noncomputable def box442 : List (Fin 29) := [2,4,13,16,21,23,25]
private noncomputable def box443 : List (Fin 29) := [3,7,12,15,20,21,24]
private noncomputable def box444 : List (Fin 29) := [1,5,9,16,21,23,27]
private noncomputable def box445 : List (Fin 29) := [2,5,9,15,21,23,26]
private noncomputable def box446 : List (Fin 29) := [1,5,12,15,21,22,27]
private noncomputable def box447 : List (Fin 29) := [2,7,10,14,16,23,27]
private noncomputable def box448 : List (Fin 29) := [2,6,13,15,22,23,24]
private noncomputable def box449 : List (Fin 29) := [1,11,13,15,21,23,24]
private noncomputable def box450 : List (Fin 29) := [1,8,14,16,20,23,24]
private noncomputable def box451 : List (Fin 29) := [1,9,13,15,20,22,25]
private noncomputable def box452 : List (Fin 29) := [1,7,12,13,16,24,28]
private noncomputable def box453 : List (Fin 29) := [3,9,12,14,16,22,25]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(116,box437),(3074,box13),(986,box32),(3654,box436),(1131,box438),(986,box384),(1044,box439),(406,box14),(580,box440),(203,box441),(696,box442),(319,box443),(435,box444),(580,box445),(551,box446),(899,box12),(203,box447),(203,box448),(116,box449),(116,box450),(145,box451),(290,box452),(87,box453)] [] 4060
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box454 : List (Fin 29) := [2,3,7,13,20,23,28]
private noncomputable def pos85 := box454 :: pos83
private noncomputable def neg85 := box454 :: neg72
private noncomputable def mask85 := fullMask 1 box454 ||| mask83
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box454 ||| a) eq83
private noncomputable def box455 : List (Fin 29) := [5,9,12,14,15,21,24]
private noncomputable def box456 : List (Fin 29) := [3,6,14,15,19,21,24]
private noncomputable def box457 : List (Fin 29) := [2,6,10,14,19,22,26]
private noncomputable def box458 : List (Fin 29) := [5,7,10,12,16,21,26]
private noncomputable def box459 : List (Fin 29) := [3,9,11,15,16,21,25]
private noncomputable def box460 : List (Fin 29) := [1,6,10,16,18,21,28]
private noncomputable def box461 : List (Fin 29) := [1,6,12,15,19,22,26]
private noncomputable def box462 : List (Fin 29) := [5,9,12,15,16,19,24]
private noncomputable def box463 : List (Fin 29) := [4,9,10,15,19,21,23]
private noncomputable def box464 : List (Fin 29) := [5,10,11,15,18,19,23]
private noncomputable def box465 : List (Fin 29) := [3,5,9,14,18,24,26]
private noncomputable def box466 : List (Fin 29) := [1,6,10,14,16,24,28]
private noncomputable def box467 : List (Fin 29) := [1,5,11,16,18,21,28]
private noncomputable def box468 : List (Fin 29) := [3,6,10,12,16,22,28]
private noncomputable def box469 : List (Fin 29) := [1,5,10,12,19,24,28]
private noncomputable def box470 : List (Fin 29) := [3,5,10,14,16,22,28]
private noncomputable def box471 : List (Fin 29) := [3,10,11,15,17,21,24]
private noncomputable def box472 : List (Fin 29) := [2,6,10,15,18,22,26]
private noncomputable def box473 : List (Fin 29) := [3,7,10,14,18,22,25]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(5133,box32),(7859,box384),(5365,box455),(116,box456),(4147,box457),(638,box458),(2146,box459),(377,box460),(7134,box454),(319,box461),(899,box340),(2900,box339),(29,box462),(1073,box14),(348,box463),(2610,box464),(4785,box13),(319,box465),(232,box466),(2755,box467),(1218,box468),(551,box469),(725,box470),(348,box471),(1711,box472),(87,box473)] [] 12992
private theorem checked86 : leaf86.checkCount tally 6 376740 mask83 pos83 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos83 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq83 checked86
private noncomputable def box474 : List (Fin 29) := [1,7,8,16,18,23,26]
private noncomputable def box475 : List (Fin 29) := [1,10,12,16,19,20,23]
private noncomputable def box476 : List (Fin 29) := [3,4,6,11,18,26,28]
private noncomputable def box477 : List (Fin 29) := [2,5,6,16,20,24,26]
private noncomputable def box478 : List (Fin 29) := [5,7,10,11,17,21,25]
private noncomputable def box479 : List (Fin 29) := [3,8,11,15,18,21,22]
private noncomputable def box480 : List (Fin 29) := [3,7,13,15,18,20,22]
private noncomputable def box481 : List (Fin 29) := [3,8,12,14,19,21,22]
private noncomputable def box482 : List (Fin 29) := [3,11,13,14,15,20,24]
private noncomputable def box483 : List (Fin 29) := [1,4,11,14,17,23,28]
private noncomputable def box484 : List (Fin 29) := [2,4,9,15,21,23,25]
private noncomputable def box485 : List (Fin 29) := [2,6,9,11,17,23,28]
private noncomputable def box486 : List (Fin 29) := [1,4,9,13,18,24,28]
private noncomputable def box487 : List (Fin 29) := [2,6,10,12,16,24,26]
private noncomputable def box488 : List (Fin 29) := [1,6,10,15,16,21,28]
private noncomputable def box489 : List (Fin 29) := [1,6,7,12,16,26,28]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(174,box474),(2900,box475),(609,box476),(2871,box477),(1305,box478),(1769,box479),(2639,box480),(3393,box481),(725,box482),(899,box483),(3654,box484),(1508,box485),(3074,box486),(6815,box384),(145,box487),(348,box488),(2320,box32),(2697,box489)] [] 9135
private theorem checked87 : leaf87.checkCount tally 6 376740 mask85 pos85 neg72 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq85 checked87
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg72 := SignCertificate.splitExcludes box454 (by decide) ok87 ok86
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg72 := SignCertificate.splitExcludes box436 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg72 := SignCertificate.splitExcludes box423 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg72 := SignCertificate.splitExcludes box408 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg72 := SignCertificate.splitExcludes box403 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg72 := SignCertificate.splitExcludes box393 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.splitExcludes box385 (by decide) ok75 ok74
private noncomputable def box490 : List (Fin 29) := [3,4,10,14,17,21,23]
private noncomputable def pos88 := box490 :: pos72
private noncomputable def neg88 := box490 :: neg9
private noncomputable def mask88 := fullMask 1 box490 ||| mask72
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box490 ||| a) eq72
private noncomputable def box491 : List (Fin 29) := [2,9,11,13,15,25,28]
private noncomputable def box492 : List (Fin 29) := [2,6,9,14,22,25,26]
private noncomputable def box493 : List (Fin 29) := [2,5,9,13,20,24,28]
private noncomputable def box494 : List (Fin 29) := [6,8,12,13,16,22,25]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(29,box13),(87,box12),(145,box14),(145,box32),(203,box490),(58,box491),(29,box492),(29,box399),(58,box75),(29,box493),(29,box494)] [] 203
private theorem checked89 : leaf89.checkCount tally 6 376740 mask72 pos72 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos72 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq72 checked89
private noncomputable def box495 : List (Fin 29) := [1,5,7,13,14,21,28]
private noncomputable def pos90 := box495 :: pos88
private noncomputable def neg90 := box495 :: neg9
private noncomputable def mask90 := fullMask 1 box495 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box495 ||| a) eq88
private noncomputable def box496 : List (Fin 29) := [3,6,11,15,16,23,27]
private noncomputable def box497 : List (Fin 29) := [3,9,12,15,18,23,24]
private noncomputable def box498 : List (Fin 29) := [2,4,10,16,19,25,27]
private noncomputable def box499 : List (Fin 29) := [3,6,10,12,19,23,27]
private noncomputable def box500 : List (Fin 29) := [4,8,10,14,17,23,25]
private noncomputable def box501 : List (Fin 29) := [2,8,11,16,19,23,25]
private noncomputable def box502 : List (Fin 29) := [3,6,10,15,17,22,27]
private noncomputable def box503 : List (Fin 29) := [4,9,11,15,16,22,25]
private noncomputable def box504 : List (Fin 29) := [3,6,12,15,18,24,25]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(406,box495),(174,box32),(116,box14),(290,box13),(29,box496),(116,box497),(58,box498),(58,box499),(29,box500),(174,box501),(87,box502),(29,box503),(116,box504)] [] 406
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box505 : List (Fin 29) := [5,9,10,11,13,16,23]
private noncomputable def pos92 := box505 :: pos90
private noncomputable def neg92 := box505 :: neg9
private noncomputable def mask92 : Nat := unionDigits% 29 1 1 mask46 [3,10,11,12,14,17,22] [1,5,12,14,16,19,24] [0,2,8,15,20,23,28] [1,3,7,8,13,25,28] [0,4,8,13,17,25,27] [3,4,10,14,17,21,23] [1,5,7,13,14,21,28] [5,9,10,11,13,16,23]
private theorem cached92 : fullMask 1 box505 ||| mask90 = mask92 := by decide +kernel
private theorem eq92 : fullUnion 1 pos92 = mask92 := (congrArg (fun a => fullMask 1 box505 ||| a) eq90).trans cached92
private noncomputable def box506 : List (Fin 29) := [2,6,7,14,19,25,28]
private noncomputable def box507 : List (Fin 29) := [1,6,10,16,19,24,27]
private noncomputable def box508 : List (Fin 29) := [2,3,13,19,22,23,27]
private noncomputable def box509 : List (Fin 29) := [1,3,14,18,20,24,28]
private noncomputable def box510 : List (Fin 29) := [1,3,12,19,22,25,27]
private noncomputable def box511 : List (Fin 29) := [2,3,12,15,21,24,28]
private noncomputable def box512 : List (Fin 29) := [1,4,14,17,19,25,27]
private noncomputable def box513 : List (Fin 29) := [3,7,14,17,19,21,24]
private noncomputable def box514 : List (Fin 29) := [3,6,12,14,19,24,25]
private noncomputable def box515 : List (Fin 29) := [2,3,10,19,21,25,27]
private noncomputable def box516 : List (Fin 29) := [2,7,12,14,19,21,27]
private noncomputable def box517 : List (Fin 29) := [2,4,13,15,19,22,28]
private noncomputable def box518 : List (Fin 29) := [2,8,13,15,18,19,28]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(4263,box506),(29,box507),(18676,box505),(9657,box12),(2088,box32),(3219,box14),(17748,box13),(1015,box508),(5394,box509),(116,box510),(8352,box511),(1131,box512),(290,box513),(3538,box514),(986,box515),(3393,box516),(812,box517),(870,box518)] [] 19691
private theorem checked93 : leaf93.checkCount tally 6 376740 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box519 : List (Fin 29) := [3,6,10,13,16,19,25]
private noncomputable def pos94 := box519 :: pos92
private noncomputable def neg94 := box519 :: neg9
private noncomputable def mask94 := fullMask 1 box519 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box519 ||| a) eq92
private noncomputable def box520 : List (Fin 29) := [2,5,11,14,21,22,27]
private noncomputable def box521 : List (Fin 29) := [2,5,11,13,17,24,28]
private noncomputable def box522 : List (Fin 29) := [2,5,12,15,18,21,28]
private noncomputable def box523 : List (Fin 29) := [1,5,12,15,21,23,27]
private noncomputable def box524 : List (Fin 29) := [2,9,12,14,15,22,28]
private noncomputable def box525 : List (Fin 29) := [2,7,13,14,17,23,26]
private noncomputable def box526 : List (Fin 29) := [5,7,13,14,18,21,24]
private noncomputable def box527 : List (Fin 29) := [2,4,8,14,21,24,28]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(87,box520),(29,box521),(58,box522),(174,box523),(29,box12),(290,box32),(435,box519),(377,box13),(145,box524),(29,box525),(29,box526),(58,box527)] [(58,box384)] 406
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box528 : List (Fin 29) := [1,4,11,13,19,22,25]
private noncomputable def pos96 := box528 :: pos94
private noncomputable def neg96 := box528 :: neg9
private noncomputable def mask96 := fullMask 1 box528 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box528 ||| a) eq94
private noncomputable def box529 : List (Fin 29) := [2,5,7,15,21,24,27]
private noncomputable def box530 : List (Fin 29) := [3,9,10,13,15,23,27]
private noncomputable def box531 : List (Fin 29) := [3,6,10,14,15,23,28]
private noncomputable def box532 : List (Fin 29) := [3,7,12,14,15,21,28]
private noncomputable def box533 : List (Fin 29) := [2,5,9,14,18,23,28]
private noncomputable def box534 : List (Fin 29) := [3,7,10,16,20,21,25]
private noncomputable def box535 : List (Fin 29) := [3,8,12,16,17,21,25]
private noncomputable def box536 : List (Fin 29) := [2,8,9,15,17,21,28]
private noncomputable def box537 : List (Fin 29) := [5,9,12,15,16,21,24]
private noncomputable def box538 : List (Fin 29) := [3,8,9,14,17,20,28]
private noncomputable def box539 : List (Fin 29) := [2,6,10,14,16,23,28]
private noncomputable def box540 : List (Fin 29) := [3,9,10,15,17,21,26]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(87,box529),(493,box14),(493,box13),(1131,box32),(58,box530),(406,box531),(58,box532),(145,box148),(290,box533),(1769,box528),(145,box534),(203,box535),(174,box536),(203,box537),(116,box538),(377,box539),(435,box540)] [(696,box15)] 1421
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box541 : List (Fin 29) := [2,5,10,13,17,22,25]
private noncomputable def pos98 := box541 :: pos96
private noncomputable def neg98 := box541 :: neg9
private noncomputable def mask98 := fullMask 1 box541 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box541 ||| a) eq96
private noncomputable def box542 : List (Fin 29) := [2,4,10,15,19,24,27]
private noncomputable def box543 : List (Fin 29) := [2,4,10,11,19,26,28]
private noncomputable def box544 : List (Fin 29) := [3,7,9,14,16,21,28]
private noncomputable def box545 : List (Fin 29) := [3,4,9,14,16,26,28]
private noncomputable def box546 : List (Fin 29) := [3,9,13,14,19,21,24]
private noncomputable def box547 : List (Fin 29) := [3,8,11,15,20,21,24]
private noncomputable def box548 : List (Fin 29) := [4,9,12,14,15,19,27]
private noncomputable def box549 : List (Fin 29) := [4,6,9,12,16,23,27]
private noncomputable def box550 : List (Fin 29) := [4,6,9,12,19,21,27]
private noncomputable def box551 : List (Fin 29) := [3,6,9,14,15,23,28]
private noncomputable def box552 : List (Fin 29) := [2,3,11,15,21,23,28]
private noncomputable def box553 : List (Fin 29) := [3,4,13,15,20,21,27]
private noncomputable def box554 : List (Fin 29) := [1,4,11,15,21,23,28]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(87,box542),(87,box543),(2117,box14),(957,box13),(2552,box32),(3509,box541),(899,box544),(232,box545),(725,box546),(87,box547),(174,box548),(203,box549),(145,box550),(928,box551),(29,box552),(290,box553),(1276,box554)] [] 3451
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box555 : List (Fin 29) := [3,6,9,12,14,18,28]
private noncomputable def pos100 := box555 :: pos98
private noncomputable def neg100 := box555 :: neg9
private noncomputable def mask100 := fullMask 1 box555 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box555 ||| a) eq98
private noncomputable def box556 : List (Fin 29) := [2,10,11,15,19,21,25]
private noncomputable def box557 : List (Fin 29) := [1,5,10,15,21,23,27]
private noncomputable def box558 : List (Fin 29) := [5,8,13,15,16,21,23]
private noncomputable def box559 : List (Fin 29) := [2,5,11,16,20,24,25]
private noncomputable def box560 : List (Fin 29) := [2,7,11,13,16,23,27]
private noncomputable def box561 : List (Fin 29) := [1,7,13,15,21,23,25]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(87,box32),(203,box13),(203,box555),(29,box556),(58,box557),(29,box558),(29,box559),(87,box142),(58,box560),(58,box561)] [] 203
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box562 : List (Fin 29) := [1,6,10,14,16,21,28]
private noncomputable def pos102 := box562 :: pos100
private noncomputable def neg102 := box562 :: neg9
private noncomputable def mask102 := fullMask 1 box562 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box562 ||| a) eq100
private noncomputable def box563 : List (Fin 29) := [2,5,11,14,19,23,26]
private noncomputable def box564 : List (Fin 29) := [2,3,9,14,19,24,28]
private noncomputable def box565 : List (Fin 29) := [5,9,11,13,15,20,25]
private noncomputable def box566 : List (Fin 29) := [3,7,13,15,17,20,25]
private noncomputable def box567 : List (Fin 29) := [2,6,10,13,17,23,27]
private noncomputable def box568 : List (Fin 29) := [2,6,13,15,19,23,24]
private noncomputable def box569 : List (Fin 29) := [2,5,12,13,19,22,27]
private noncomputable def box570 : List (Fin 29) := [3,6,12,13,19,23,25]
private noncomputable def box571 : List (Fin 29) := [3,5,12,15,19,22,25]
private noncomputable def box572 : List (Fin 29) := [2,5,8,13,18,23,28]
private noncomputable def box573 : List (Fin 29) := [2,5,13,16,18,23,25]
private noncomputable def box574 : List (Fin 29) := [2,6,9,15,21,23,25]
private noncomputable def box575 : List (Fin 29) := [2,7,9,15,19,21,26]
private noncomputable def box576 : List (Fin 29) := [2,9,12,15,20,21,23]
private noncomputable def box577 : List (Fin 29) := [3,7,10,13,16,23,26]
private noncomputable def box578 : List (Fin 29) := [3,9,12,14,17,21,24]
private noncomputable def box579 : List (Fin 29) := [2,4,9,13,19,25,27]
private noncomputable def box580 : List (Fin 29) := [2,5,10,12,18,24,27]
private noncomputable def box581 : List (Fin 29) := [3,4,9,12,19,24,27]
private noncomputable def box582 : List (Fin 29) := [3,5,9,13,18,23,27]
private noncomputable def box583 : List (Fin 29) := [2,4,9,12,20,23,28]
private noncomputable def box584 : List (Fin 29) := [3,7,12,15,16,22,25]
private noncomputable def box585 : List (Fin 29) := [2,4,11,15,19,23,26]
private noncomputable def box586 : List (Fin 29) := [2,7,12,15,17,23,25]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(8613,box32),(8671,box13),(1247,box563),(29,box564),(2059,box565),(2407,box566),(11136,box562),(377,box567),(609,box568),(928,box569),(1682,box570),(4379,box571),(2175,box572),(1508,box573),(406,box574),(667,box575),(203,box576),(1334,box577),(1798,box578),(580,box579),(1363,box580),(1798,box581),(551,box582),(870,box583),(232,box584),(2291,box585),(957,box586)] [] 14210
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box587 : List (Fin 29) := [1,6,13,15,18,22,25]
private noncomputable def box588 : List (Fin 29) := [1,6,13,14,20,21,26]
private noncomputable def box589 : List (Fin 29) := [1,6,12,17,19,21,24]
private noncomputable def box590 : List (Fin 29) := [2,6,12,17,20,21,22]
private noncomputable def box591 : List (Fin 29) := [2,3,5,18,21,25,26]
private noncomputable def box592 : List (Fin 29) := [2,3,5,15,18,26,28]
private noncomputable def box593 : List (Fin 29) := [2,3,5,13,20,25,28]
private noncomputable def box594 : List (Fin 29) := [7,9,11,12,15,16,27]
private noncomputable def box595 : List (Fin 29) := [7,9,11,12,14,17,26]
private noncomputable def box596 : List (Fin 29) := [7,9,10,15,16,17,23]
private noncomputable def box597 : List (Fin 29) := [0,4,11,12,23,24,28]
private noncomputable def box598 : List (Fin 29) := [0,4,12,18,21,22,26]
private noncomputable def box599 : List (Fin 29) := [0,4,10,16,22,23,27]
private noncomputable def box600 : List (Fin 29) := [0,4,10,14,21,24,28]
private noncomputable def box601 : List (Fin 29) := [4,8,12,13,16,19,23]
private noncomputable def box602 : List (Fin 29) := [3,4,6,11,22,23,27]
private noncomputable def box603 : List (Fin 29) := [4,9,10,13,15,22,23]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(2813,box587),(3741,box588),(5423,box589),(1218,box590),(899,box591),(5104,box592),(7192,box593),(1798,box594),(1334,box595),(4176,box596),(58,box597),(10382,box32),(1073,box598),(1015,box599),(2059,box600),(2262,box13),(3132,box601),(1218,box602),(4814,box603)] [] 14413
private theorem checked104 : leaf104.checkCount tally 6 376740 mask102 pos102 neg9 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq102 checked104
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 neg9 := SignCertificate.splitExcludes box562 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 neg9 := SignCertificate.splitExcludes box555 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 neg9 := SignCertificate.splitExcludes box541 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg9 := SignCertificate.splitExcludes box528 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg9 := SignCertificate.splitExcludes box519 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg9 := SignCertificate.splitExcludes box505 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg9 := SignCertificate.splitExcludes box495 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos72 neg9 := SignCertificate.splitExcludes box490 (by decide) ok90 ok89
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg9 := SignCertificate.splitExcludes box384 (by decide) ok88 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos52 neg9 := SignCertificate.splitExcludes box371 (by decide) ok72 ok71
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg9 := SignCertificate.splitExcludes box245 (by decide) ok70 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg9 := SignCertificate.splitExcludes box231 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg9 := SignCertificate.splitExcludes box224 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg9 := SignCertificate.splitExcludes box217 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg9 := SignCertificate.splitExcludes box211 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg9 := SignCertificate.splitExcludes box204 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos12 neg9 := SignCertificate.splitExcludes box193 (by decide) ok42 ok41
private theorem ok12 : SignCertificate.Excludes 28 6 pos10 neg9 := SignCertificate.splitExcludes box39 (by decide) ok40 ok13
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.splitExcludes box33 (by decide) ok12 ok11
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box32 (by decide) region3 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box25 (by decide) ok9 ok8
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box15 (by decide) ok7 ok2
private noncomputable def box604 : List (Fin 29) := [0,2,9,11,20,26,27]
private noncomputable def pos106 := box604 :: pos0
private noncomputable def neg106 := box604 :: seedNeg
private noncomputable def mask106 := fullMask 1 box604 ||| mask0
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box604 ||| a) eq0
private noncomputable def box605 : List (Fin 29) := [5,7,10,13,14,16,19]
private noncomputable def pos107 := box605 :: pos0
private noncomputable def neg107 := box605 :: neg106
private noncomputable def mask107 := fullMask 1 box605 ||| mask0
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box605 ||| a) eq0
private noncomputable def box606 : List (Fin 29) := [1,3,14,18,24,25,28]
private noncomputable def box607 : List (Fin 29) := [3,6,12,19,21,23,25]
private noncomputable def box608 : List (Fin 29) := [3,6,12,17,21,24,25]
private noncomputable def box609 : List (Fin 29) := [2,4,12,14,20,24,28]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(174,box604),(261,box605),(58,box606),(29,box607),(174,box13),(116,box608),(29,box609)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask0 pos0 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos0 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq0 checked108
private noncomputable def box610 : List (Fin 29) := [3,7,10,12,16,19,21]
private noncomputable def pos109 := box610 :: pos107
private noncomputable def neg109 := box610 :: neg106
private noncomputable def mask109 := fullMask 1 box610 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box610 ||| a) eq107
private noncomputable def box611 : List (Fin 29) := [1,6,12,15,19,24,28]
private noncomputable def box612 : List (Fin 29) := [1,5,13,14,22,24,28]
private noncomputable def box613 : List (Fin 29) := [4,6,11,15,21,24,25]
private noncomputable def box614 : List (Fin 29) := [2,6,9,14,18,24,28]
private noncomputable def box615 : List (Fin 29) := [5,6,13,14,22,23,25]
private noncomputable def box616 : List (Fin 29) := [2,6,11,13,17,25,28]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(29,box611),(87,box604),(261,box610),(116,box12),(58,box612),(116,box13),(29,box613),(87,box614),(29,box615),(29,box616)] [] 203
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box617 : List (Fin 29) := [1,2,6,9,16,21,28]
private noncomputable def pos111 := box617 :: pos109
private noncomputable def neg111 := box617 :: neg106
private noncomputable def mask111 := fullMask 1 box617 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box617 ||| a) eq109
private noncomputable def box618 : List (Fin 29) := [7,11,13,14,18,22,24]
private noncomputable def box619 : List (Fin 29) := [8,10,11,14,19,23,24]
private noncomputable def box620 : List (Fin 29) := [3,10,13,14,19,23,25]
private noncomputable def box621 : List (Fin 29) := [3,5,12,14,19,23,27]
private noncomputable def box622 : List (Fin 29) := [3,5,10,14,19,24,27]
private noncomputable def box623 : List (Fin 29) := [3,7,11,13,18,23,27]
private noncomputable def box624 : List (Fin 29) := [5,9,12,13,18,20,27]
private noncomputable def box625 : List (Fin 29) := [3,10,12,15,18,23,25]
private noncomputable def box626 : List (Fin 29) := [4,7,11,15,19,23,25]
private noncomputable def box627 : List (Fin 29) := [4,7,12,14,19,24,25]
private noncomputable def box628 : List (Fin 29) := [5,8,12,14,17,20,27]
private noncomputable def box629 : List (Fin 29) := [3,7,10,12,19,24,27]
private noncomputable def box630 : List (Fin 29) := [4,9,12,13,15,24,27]
private noncomputable def box631 : List (Fin 29) := [3,8,11,13,19,24,26]
private noncomputable def box632 : List (Fin 29) := [5,10,12,15,19,22,24]
private noncomputable def box633 : List (Fin 29) := [3,9,11,14,17,24,26]
private noncomputable def box634 : List (Fin 29) := [3,7,11,14,19,23,26]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(1015,box13),(1421,box617),(406,box12),(348,box618),(29,box619),(319,box620),(116,box621),(58,box622),(174,box623),(203,box624),(290,box625),(290,box626),(116,box627),(203,box628),(58,box629),(203,box630),(174,box631),(232,box632),(203,box633),(29,box634)] [] 1421
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box635 : List (Fin 29) := [0,2,12,15,21,24,26]
private noncomputable def pos113 := box635 :: pos111
private noncomputable def neg113 := box635 :: neg106
private noncomputable def mask113 := fullMask 1 box635 ||| mask111
private theorem eq113 : fullUnion 1 pos113 = mask113 := congrArg (fun a => fullMask 1 box635 ||| a) eq111
private noncomputable def box636 : List (Fin 29) := [3,6,12,14,16,18,23]
private noncomputable def pos114 := box636 :: pos111
private noncomputable def neg114 := box636 :: neg113
private noncomputable def mask114 := fullMask 1 box636 ||| mask111
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box636 ||| a) eq111
private noncomputable def box637 : List (Fin 29) := [6,7,10,13,21,24,25]
private noncomputable def box638 : List (Fin 29) := [5,9,12,13,19,22,25]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(203,box604),(319,box636),(87,box637),(174,box13),(29,box638),(87,box12)] [(58,box14)] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask111 pos111 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos111 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq111 checked115
private noncomputable def box639 : List (Fin 29) := [5,6,9,11,14,18,25]
private noncomputable def pos116 := box639 :: pos114
private noncomputable def neg116 := box639 :: neg113
private noncomputable def mask116 := fullMask 1 box639 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box639 ||| a) eq114
private noncomputable def box640 : List (Fin 29) := [3,7,10,13,16,23,28]
private noncomputable def box641 : List (Fin 29) := [1,7,11,15,19,23,28]
private noncomputable def box642 : List (Fin 29) := [3,9,13,17,18,19,28]
private noncomputable def box643 : List (Fin 29) := [3,10,15,16,19,23,24]
private noncomputable def box644 : List (Fin 29) := [3,7,12,15,18,21,27]
private noncomputable def box645 : List (Fin 29) := [2,7,9,13,19,23,28]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(203,box639),(203,box13),(174,box635),(116,box640),(29,box641),(29,box642),(29,box643),(29,box644),(29,box645)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box646 : List (Fin 29) := [0,3,11,14,19,23,27]
private noncomputable def pos118 := box646 :: pos116
private noncomputable def neg118 := box646 :: neg113
private noncomputable def mask118 := fullMask 1 box646 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box646 ||| a) eq116
private noncomputable def box647 : List (Fin 29) := [1,3,6,7,13,24,28]
private noncomputable def pos119 := box647 :: pos116
private noncomputable def neg119 := box647 :: neg118
private noncomputable def mask119 := fullMask 1 box647 ||| mask116
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box647 ||| a) eq116
private noncomputable def box648 : List (Fin 29) := [4,9,11,14,19,22,25]
private noncomputable def box649 : List (Fin 29) := [4,10,11,15,19,21,25]
private noncomputable def box650 : List (Fin 29) := [5,9,12,15,18,19,27]
private noncomputable def box651 : List (Fin 29) := [2,10,11,16,18,21,27]
private noncomputable def box652 : List (Fin 29) := [2,5,12,15,19,23,27]
private noncomputable def box653 : List (Fin 29) := [2,8,10,14,18,23,27]
private noncomputable def box654 : List (Fin 29) := [2,9,13,16,19,23,25]
private noncomputable def box655 : List (Fin 29) := [2,10,12,16,19,23,25]
private noncomputable def box656 : List (Fin 29) := [5,9,11,15,16,22,26]
private noncomputable def box657 : List (Fin 29) := [5,10,12,15,17,21,25]
private noncomputable def box658 : List (Fin 29) := [5,9,12,16,17,21,25]
private noncomputable def box659 : List (Fin 29) := [8,12,14,15,19,21,23]
private noncomputable def box660 : List (Fin 29) := [5,9,13,16,18,20,25]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(87,box604),(87,box648),(29,box649),(754,box13),(1015,box647),(116,box650),(319,box651),(58,box652),(203,box646),(232,box653),(116,box654),(174,box655),(174,box656),(377,box657),(58,box658),(232,box659),(174,box660)] [] 1015
private theorem checked120 : leaf120.checkCount tally 6 376740 mask116 pos116 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos116 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq116 checked120
private noncomputable def box661 : List (Fin 29) := [6,9,10,12,15,17,22]
private noncomputable def pos121 := box661 :: pos119
private noncomputable def neg121 := box661 :: neg118
private noncomputable def mask121 : Nat := unionDigits% 29 1 1 seedMask [0,6,12,16,19,20,26] [5,7,10,13,14,16,19] [3,7,10,12,16,19,21] [1,2,6,9,16,21,28] [3,6,12,14,16,18,23] [5,6,9,11,14,18,25] [1,3,6,7,13,24,28] [6,9,10,12,15,17,22]
private theorem cached121 : fullMask 1 box661 ||| mask119 = mask121 := by decide +kernel
private theorem eq121 : fullUnion 1 pos121 = mask121 := (congrArg (fun a => fullMask 1 box661 ||| a) eq119).trans cached121
private noncomputable def box662 : List (Fin 29) := [2,5,8,13,20,24,28]
private noncomputable def box663 : List (Fin 29) := [3,5,7,13,21,24,28]
private noncomputable def box664 : List (Fin 29) := [5,7,11,16,20,21,25]
private noncomputable def box665 : List (Fin 29) := [2,4,8,14,20,25,28]
private noncomputable def box666 : List (Fin 29) := [4,7,8,14,19,21,28]
private noncomputable def box667 : List (Fin 29) := [2,4,10,13,19,25,28]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(203,box661),(116,box13),(87,box12),(145,box646),(29,box662),(58,box663),(87,box635),(29,box664),(29,box665),(29,box666),(29,box667)] [] 203
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box668 : List (Fin 29) := [2,5,8,12,18,20,25]
private noncomputable def pos123 := box668 :: pos121
private noncomputable def neg123 := box668 :: neg118
private noncomputable def mask123 := fullMask 1 box668 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box668 ||| a) eq121
private noncomputable def box669 : List (Fin 29) := [1,7,13,14,17,24,28]
private noncomputable def box670 : List (Fin 29) := [3,7,10,12,16,23,28]
private noncomputable def box671 : List (Fin 29) := [5,7,10,15,16,24,26]
private noncomputable def box672 : List (Fin 29) := [4,7,9,13,16,22,28]
private noncomputable def box673 : List (Fin 29) := [6,9,14,15,17,22,24]
private noncomputable def box674 : List (Fin 29) := [5,6,10,13,16,22,28]
private noncomputable def box675 : List (Fin 29) := [1,8,10,15,17,24,28]
private noncomputable def box676 : List (Fin 29) := [5,7,10,13,16,21,28]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(116,box13),(203,box668),(29,box669),(29,box670),(203,box646),(58,box671),(29,box672),(29,box673),(29,box674),(29,box635),(29,box675),(58,box676)] [] 203
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box677 : List (Fin 29) := [5,6,7,10,13,18,28]
private noncomputable def pos125 := box677 :: pos123
private noncomputable def neg125 := box677 :: neg118
private noncomputable def mask125 := fullMask 1 box677 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box677 ||| a) eq123
private noncomputable def box678 : List (Fin 29) := [4,9,11,16,17,22,25]
private noncomputable def box679 : List (Fin 29) := [2,9,16,17,20,21,25]
private noncomputable def box680 : List (Fin 29) := [2,8,13,16,18,24,25]
private noncomputable def box681 : List (Fin 29) := [4,8,9,15,20,23,25]
private noncomputable def box682 : List (Fin 29) := [7,9,13,14,16,22,25]
private noncomputable def box683 : List (Fin 29) := [3,8,12,16,20,23,24]
private noncomputable def box684 : List (Fin 29) := [3,9,12,16,19,21,25]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(203,box677),(58,box678),(145,box635),(116,box13),(145,box646),(29,box679),(29,box680),(29,box681),(29,box682),(29,box683),(29,box684)] [] 203
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box685 : List (Fin 29) := [1,4,6,9,18,22,27]
private noncomputable def pos127 := box685 :: pos125
private noncomputable def neg127 := box685 :: neg118
private noncomputable def mask127 := fullMask 1 box685 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box685 ||| a) eq125
private noncomputable def box686 : List (Fin 29) := [6,10,12,15,17,20,25]
private noncomputable def box687 : List (Fin 29) := [8,11,13,16,17,19,25]
private noncomputable def box688 : List (Fin 29) := [3,8,11,14,16,24,26]
private noncomputable def box689 : List (Fin 29) := [3,7,13,16,20,21,25]
private noncomputable def box690 : List (Fin 29) := [3,8,11,13,16,21,28]
private noncomputable def box691 : List (Fin 29) := [4,10,13,14,16,21,26]
private noncomputable def box692 : List (Fin 29) := [3,5,13,15,20,24,25]
private noncomputable def box693 : List (Fin 29) := [5,9,12,15,17,22,24]
private noncomputable def box694 : List (Fin 29) := [5,10,14,15,19,20,24]
private noncomputable def box695 : List (Fin 29) := [5,11,13,15,17,21,24]
private noncomputable def box696 : List (Fin 29) := [5,8,12,15,16,23,25]
private noncomputable def box697 : List (Fin 29) := [7,10,13,14,17,20,25]
private noncomputable def box698 : List (Fin 29) := [3,7,12,14,17,20,28]
private noncomputable def box699 : List (Fin 29) := [5,10,13,14,19,20,25]
private noncomputable def box700 : List (Fin 29) := [5,9,12,14,17,21,25]
private noncomputable def box701 : List (Fin 29) := [5,8,13,15,19,20,25]
private noncomputable def box702 : List (Fin 29) := [2,8,13,15,17,20,28]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(783,box686),(638,box687),(1189,box646),(638,box13),(5655,box685),(1160,box688),(2233,box635),(580,box689),(783,box690),(29,box691),(87,box692),(232,box693),(58,box694),(290,box695),(406,box696),(841,box697),(261,box698),(377,box699),(145,box700),(203,box701),(232,box702)] [] 4060
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box703 : List (Fin 29) := [2,3,9,11,13,22,26]
private noncomputable def pos129 := box703 :: pos127
private noncomputable def neg129 := box703 :: neg118
private noncomputable def mask129 := fullMask 1 box703 ||| mask127
private theorem eq129 : fullUnion 1 pos129 = mask129 := congrArg (fun a => fullMask 1 box703 ||| a) eq127
private noncomputable def box704 : List (Fin 29) := [1,7,12,16,19,21,28]
private noncomputable def box705 : List (Fin 29) := [6,10,12,16,18,20,24]
private noncomputable def box706 : List (Fin 29) := [6,10,11,14,19,21,24]
private noncomputable def box707 : List (Fin 29) := [6,8,13,16,17,21,24]
private noncomputable def box708 : List (Fin 29) := [4,9,10,15,19,21,25]
private noncomputable def box709 : List (Fin 29) := [1,5,10,14,21,23,28]
private noncomputable def leaf130 : SignCertificate.Tree 29 := .leaf [(203,box703),(29,box704),(174,box12),(116,box13),(87,box705),(29,box706),(87,box707),(29,box708),(58,box646),(29,box709)] [] 203
private theorem checked130 : leaf130.checkCount tally 6 376740 mask127 pos127 neg129 := by decide +kernel
private theorem ok130 : SignCertificate.Excludes 28 6 pos127 neg129 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf130 thresholdOK eq127 checked130
private noncomputable def box710 : List (Fin 29) := [1,2,6,12,16,24,28]
private noncomputable def pos131 := box710 :: pos129
private noncomputable def neg131 := box710 :: neg118
private noncomputable def mask131 := fullMask 1 box710 ||| mask129
private theorem eq131 : fullUnion 1 pos131 = mask131 := congrArg (fun a => fullMask 1 box710 ||| a) eq129
private noncomputable def box711 : List (Fin 29) := [8,11,13,15,19,20,23]
private noncomputable def box712 : List (Fin 29) := [5,9,10,14,19,21,25]
private noncomputable def box713 : List (Fin 29) := [5,9,13,14,15,22,26]
private noncomputable def box714 : List (Fin 29) := [3,7,9,15,18,23,26]
private noncomputable def box715 : List (Fin 29) := [3,7,10,13,18,22,27]
private noncomputable def box716 : List (Fin 29) := [3,7,11,13,17,22,27]
private noncomputable def box717 : List (Fin 29) := [5,8,9,13,18,21,27]
private noncomputable def box718 : List (Fin 29) := [4,8,10,13,17,21,27]
private noncomputable def box719 : List (Fin 29) := [3,8,12,13,17,21,27]
private noncomputable def box720 : List (Fin 29) := [7,10,14,15,17,19,25]
private noncomputable def box721 : List (Fin 29) := [5,9,11,14,15,21,27]
private noncomputable def box722 : List (Fin 29) := [3,10,11,15,19,21,25]
private noncomputable def box723 : List (Fin 29) := [7,11,12,15,18,21,23]
private noncomputable def box724 : List (Fin 29) := [5,12,14,15,18,21,23]
private noncomputable def box725 : List (Fin 29) := [4,9,11,14,19,20,26]
private noncomputable def box726 : List (Fin 29) := [4,7,12,15,19,21,25]
private noncomputable def box727 : List (Fin 29) := [5,7,9,15,19,20,27]
private noncomputable def box728 : List (Fin 29) := [5,8,13,15,18,20,25]
private noncomputable def leaf132 : SignCertificate.Tree 29 := .leaf [(3306,box711),(31059,box710),(3190,box712),(12528,box123),(1624,box713),(22359,box13),(5394,box714),(2726,box715),(4350,box716),(6844,box717),(3364,box718),(812,box719),(174,box720),(2987,box721),(9077,box722),(957,box723),(174,box724),(8700,box646),(1682,box725),(3654,box726),(1276,box727),(2436,box728)] [] 31059
private theorem checked132 : leaf132.checkCount tally 6 376740 mask129 pos129 neg131 := by decide +kernel
private theorem ok132 : SignCertificate.Excludes 28 6 pos129 neg131 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf132 thresholdOK eq129 checked132
private noncomputable def box729 : List (Fin 29) := [2,5,11,13,17,21,23]
private noncomputable def pos133 := box729 :: pos131
private noncomputable def neg133 := box729 :: neg118
private noncomputable def mask133 := fullMask 1 box729 ||| mask131
private theorem eq133 : fullUnion 1 pos133 = mask133 := congrArg (fun a => fullMask 1 box729 ||| a) eq131
private noncomputable def box730 : List (Fin 29) := [4,9,10,15,19,22,24]
private noncomputable def box731 : List (Fin 29) := [1,8,9,14,19,25,27]
private noncomputable def box732 : List (Fin 29) := [4,8,9,12,16,24,27]
private noncomputable def box733 : List (Fin 29) := [1,7,9,15,20,22,28]
private noncomputable def box734 : List (Fin 29) := [6,8,10,14,16,24,25]
private noncomputable def box735 : List (Fin 29) := [3,8,10,14,16,24,26]
private noncomputable def box736 : List (Fin 29) := [5,9,10,14,15,20,28]
private noncomputable def box737 : List (Fin 29) := [4,6,9,13,15,24,28]
private noncomputable def box738 : List (Fin 29) := [3,8,10,12,16,22,28]
private noncomputable def box739 : List (Fin 29) := [1,6,10,12,19,25,28]
private noncomputable def box740 : List (Fin 29) := [4,9,10,13,16,20,28]
private noncomputable def box741 : List (Fin 29) := [4,8,12,15,19,20,25]
private noncomputable def box742 : List (Fin 29) := [4,8,10,15,16,22,26]
private noncomputable def box743 : List (Fin 29) := [3,9,12,15,16,24,25]
private noncomputable def box744 : List (Fin 29) := [4,9,11,14,16,19,28]
private noncomputable def box745 : List (Fin 29) := [3,7,9,12,16,24,28]
private noncomputable def leaf134 : SignCertificate.Tree 29 := .leaf [(145,box730),(1827,box13),(841,box646),(2842,box729),(58,box731),(58,box732),(435,box733),(116,box734),(986,box735),(116,box736),(87,box737),(1885,box12),(406,box738),(638,box739),(406,box740),(58,box741),(29,box742),(87,box743),(232,box744),(522,box745)] [] 2842
private theorem checked134 : leaf134.checkCount tally 6 376740 mask131 pos131 neg133 := by decide +kernel
private theorem ok134 : SignCertificate.Excludes 28 6 pos131 neg133 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf134 thresholdOK eq131 checked134
private noncomputable def box746 : List (Fin 29) := [1,6,9,13,16,23,25]
private noncomputable def pos135 := box746 :: pos133
private noncomputable def neg135 := box746 :: neg118
private noncomputable def mask135 := fullMask 1 box746 ||| mask133
private theorem eq135 : fullUnion 1 pos135 = mask135 := congrArg (fun a => fullMask 1 box746 ||| a) eq133
private noncomputable def box747 : List (Fin 29) := [3,5,11,12,17,23,28]
private noncomputable def box748 : List (Fin 29) := [3,4,10,15,18,22,28]
private noncomputable def box749 : List (Fin 29) := [3,8,12,15,18,20,26]
private noncomputable def box750 : List (Fin 29) := [3,6,11,14,18,20,28]
private noncomputable def box751 : List (Fin 29) := [4,8,11,14,15,20,28]
private noncomputable def box752 : List (Fin 29) := [3,7,10,12,19,22,27]
private noncomputable def box753 : List (Fin 29) := [2,7,10,15,19,21,27]
private noncomputable def box754 : List (Fin 29) := [5,7,12,15,19,21,24]
private noncomputable def box755 : List (Fin 29) := [5,7,10,12,18,21,27]
private noncomputable def box756 : List (Fin 29) := [4,5,11,14,17,21,28]
private noncomputable def box757 : List (Fin 29) := [3,8,10,12,17,21,28]
private noncomputable def box758 : List (Fin 29) := [2,5,10,15,18,22,28]
private noncomputable def box759 : List (Fin 29) := [2,7,8,12,18,24,28]
private noncomputable def leaf136 : SignCertificate.Tree 29 := .leaf [(261,box747),(261,box604),(2900,box746),(1624,box13),(174,box748),(493,box749),(145,box750),(116,box751),(203,box752),(580,box753),(638,box754),(1218,box646),(377,box755),(377,box92),(348,box756),(145,box757),(174,box281),(638,box758),(261,box759)] [] 2639
private theorem checked136 : leaf136.checkCount tally 6 376740 mask133 pos133 neg135 := by decide +kernel
private theorem ok136 : SignCertificate.Excludes 28 6 pos133 neg135 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf136 thresholdOK eq133 checked136
private noncomputable def box760 : List (Fin 29) := [2,7,10,13,16,21,25]
private noncomputable def pos137 := box760 :: pos135
private noncomputable def neg137 := box760 :: neg118
private noncomputable def mask137 : Nat := unionDigits% 29 1 1 mask121 [2,5,8,12,18,20,25] [5,6,7,10,13,18,28] [1,4,6,9,18,22,27] [2,3,9,11,13,22,26] [1,2,6,12,16,24,28] [2,5,11,13,17,21,23] [1,6,9,13,16,23,25] [2,7,10,13,16,21,25]
private theorem cached137 : fullMask 1 box760 ||| mask135 = mask137 := by decide +kernel
private theorem eq137 : fullUnion 1 pos137 = mask137 := (congrArg (fun a => fullMask 1 box760 ||| a) eq135).trans cached137
private noncomputable def box761 : List (Fin 29) := [4,6,12,15,18,22,25]
private noncomputable def box762 : List (Fin 29) := [4,5,9,14,15,24,28]
private noncomputable def box763 : List (Fin 29) := [1,6,10,15,17,24,28]
private noncomputable def box764 : List (Fin 29) := [3,6,9,12,16,24,28]
private noncomputable def box765 : List (Fin 29) := [4,5,8,12,17,24,28]
private noncomputable def box766 : List (Fin 29) := [6,9,11,13,17,18,28]
private noncomputable def box767 : List (Fin 29) := [5,6,11,14,18,19,28]
private noncomputable def box768 : List (Fin 29) := [5,8,12,14,18,21,24]
private noncomputable def box769 : List (Fin 29) := [4,6,9,12,18,23,27]
private noncomputable def box770 : List (Fin 29) := [4,6,7,12,18,24,28]
private noncomputable def box771 : List (Fin 29) := [4,7,11,15,18,23,24]
private noncomputable def box772 : List (Fin 29) := [5,6,12,15,19,20,26]
private noncomputable def box773 : List (Fin 29) := [1,6,9,15,18,24,28]
private noncomputable def box774 : List (Fin 29) := [5,8,9,12,17,20,28]
private noncomputable def leaf138 : SignCertificate.Tree 29 := .leaf [(58,box604),(580,box13),(145,box761),(754,box760),(696,box646),(87,box762),(29,box312),(58,box763),(116,box764),(116,box765),(29,box766),(29,box767),(145,box768),(58,box769),(29,box770),(29,box771),(87,box772),(232,box773),(87,box774)] [] 812
private theorem checked138 : leaf138.checkCount tally 6 376740 mask135 pos135 neg137 := by decide +kernel
private theorem ok138 : SignCertificate.Excludes 28 6 pos135 neg137 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf138 thresholdOK eq135 checked138
private noncomputable def box775 : List (Fin 29) := [1,3,7,13,18,21,28]
private noncomputable def pos139 := box775 :: pos137
private noncomputable def neg139 := box775 :: neg118
private noncomputable def mask139 := fullMask 1 box775 ||| mask137
private theorem eq139 : fullUnion 1 pos139 = mask139 := congrArg (fun a => fullMask 1 box775 ||| a) eq137
private noncomputable def box776 : List (Fin 29) := [1,6,11,15,16,24,28]
private noncomputable def box777 : List (Fin 29) := [5,6,10,13,17,23,26]
private noncomputable def box778 : List (Fin 29) := [4,7,8,15,19,24,25]
private noncomputable def box779 : List (Fin 29) := [5,6,10,16,19,23,24]
private noncomputable def box780 : List (Fin 29) := [6,10,13,15,16,20,24]
private noncomputable def box781 : List (Fin 29) := [6,9,11,15,17,20,24]
private noncomputable def box782 : List (Fin 29) := [6,8,12,15,17,20,24]
private noncomputable def box783 : List (Fin 29) := [5,8,10,15,16,23,25]
private noncomputable def box784 : List (Fin 29) := [2,6,9,14,17,24,27]
private noncomputable def box785 : List (Fin 29) := [4,9,12,14,16,22,25]
private noncomputable def box786 : List (Fin 29) := [4,6,10,14,16,22,27]
private noncomputable def box787 : List (Fin 29) := [5,8,11,14,17,23,24]
private noncomputable def box788 : List (Fin 29) := [4,5,12,14,19,24,25]
private noncomputable def box789 : List (Fin 29) := [2,5,10,15,19,24,26]
private noncomputable def box790 : List (Fin 29) := [2,6,11,12,19,23,27]
private noncomputable def box791 : List (Fin 29) := [5,10,12,15,17,19,25]
private noncomputable def box792 : List (Fin 29) := [4,6,10,15,19,22,25]
private noncomputable def leaf140 : SignCertificate.Tree 29 := .leaf [(5510,box604),(1682,box635),(377,box776),(725,box646),(13021,box775),(319,box777),(377,box778),(2175,box779),(986,box780),(812,box781),(609,box782),(4089,box783),(2668,box784),(4408,box785),(1363,box786),(2842,box787),(464,box788),(5481,box13),(406,box789),(3132,box790),(3103,box791),(957,box792)] [] 13398
private theorem checked140 : leaf140.checkCount tally 6 376740 mask137 pos137 neg139 := by decide +kernel
private theorem ok140 : SignCertificate.Excludes 28 6 pos137 neg139 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf140 thresholdOK eq137 checked140
private noncomputable def box793 : List (Fin 29) := [2,3,7,14,19,23,25]
private noncomputable def pos141 := box793 :: pos139
private noncomputable def neg141 := box793 :: neg118
private noncomputable def mask141 := fullMask 1 box793 ||| mask139
private theorem eq141 : fullUnion 1 pos141 = mask141 := congrArg (fun a => fullMask 1 box793 ||| a) eq139
private noncomputable def box794 : List (Fin 29) := [5,8,13,14,16,22,24]
private noncomputable def box795 : List (Fin 29) := [5,6,12,15,16,21,26]
private noncomputable def box796 : List (Fin 29) := [3,5,9,13,17,22,28]
private noncomputable def box797 : List (Fin 29) := [1,6,10,12,17,25,28]
private noncomputable def box798 : List (Fin 29) := [1,6,10,15,18,22,28]
private noncomputable def box799 : List (Fin 29) := [7,9,11,13,17,21,24]
private noncomputable def box800 : List (Fin 29) := [5,10,12,14,16,21,24]
private noncomputable def box801 : List (Fin 29) := [4,6,10,12,16,21,28]
private noncomputable def box802 : List (Fin 29) := [5,9,13,15,16,20,24]
private noncomputable def box803 : List (Fin 29) := [1,8,11,16,18,23,26]
private noncomputable def box804 : List (Fin 29) := [6,9,10,13,16,19,27]
private noncomputable def box805 : List (Fin 29) := [4,9,12,13,16,18,28]
private noncomputable def box806 : List (Fin 29) := [1,6,11,12,18,24,28]
private noncomputable def box807 : List (Fin 29) := [5,9,12,13,17,18,27]
private noncomputable def box808 : List (Fin 29) := [5,8,11,13,15,22,26]
private noncomputable def box809 : List (Fin 29) := [5,9,10,13,15,22,26]
private noncomputable def box810 : List (Fin 29) := [3,8,10,13,16,22,27]
private noncomputable def box811 : List (Fin 29) := [8,10,12,13,16,21,24]
private noncomputable def box812 : List (Fin 29) := [1,7,10,13,17,24,28]
private noncomputable def leaf142 : SignCertificate.Tree 29 := .leaf [(9715,box604),(696,box794),(2320,box795),(1160,box796),(203,box797),(28246,box793),(11339,box798),(9512,box12),(22330,box13),(8120,box799),(3306,box800),(13920,box801),(10150,box802),(1479,box803),(1479,box804),(8236,box646),(1711,box805),(8700,box806),(5220,box807),(1711,box808),(406,box809),(3480,box150),(319,box810),(2581,box811),(928,box812)] [] 37961
private theorem checked142 : leaf142.checkCount tally 6 376740 mask139 pos139 neg141 := by decide +kernel
private theorem ok142 : SignCertificate.Excludes 28 6 pos139 neg141 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf142 thresholdOK eq139 checked142
private noncomputable def box813 : List (Fin 29) := [2,7,9,13,16,19,28]
private noncomputable def pos143 := box813 :: pos141
private noncomputable def neg143 := box813 :: neg118
private noncomputable def mask143 := fullMask 1 box813 ||| mask141
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box813 ||| a) eq141
private noncomputable def box814 : List (Fin 29) := [5,8,11,12,18,21,25]
private noncomputable def box815 : List (Fin 29) := [3,9,11,12,18,24,25]
private noncomputable def box816 : List (Fin 29) := [3,6,12,13,16,24,26]
private noncomputable def box817 : List (Fin 29) := [3,5,10,13,15,25,27]
private noncomputable def box818 : List (Fin 29) := [3,6,12,14,18,23,25]
private noncomputable def box819 : List (Fin 29) := [5,6,10,12,20,23,25]
private noncomputable def box820 : List (Fin 29) := [4,6,10,16,18,21,25]
private noncomputable def box821 : List (Fin 29) := [4,6,10,14,18,23,25]
private noncomputable def box822 : List (Fin 29) := [6,8,10,14,16,21,25]
private noncomputable def box823 : List (Fin 29) := [5,9,11,14,17,20,24]
private noncomputable def box824 : List (Fin 29) := [3,9,12,15,17,21,24]
private noncomputable def box825 : List (Fin 29) := [5,7,11,14,17,22,24]
private noncomputable def box826 : List (Fin 29) := [4,6,10,12,15,23,27]
private noncomputable def box827 : List (Fin 29) := [3,6,11,13,18,22,26]
private noncomputable def box828 : List (Fin 29) := [1,6,10,12,18,24,28]
private noncomputable def box829 : List (Fin 29) := [3,6,11,12,16,21,28]
private noncomputable def box830 : List (Fin 29) := [3,6,9,13,15,22,28]
private noncomputable def box831 : List (Fin 29) := [1,6,10,13,18,23,28]
private noncomputable def box832 : List (Fin 29) := [6,10,12,13,16,21,24]
private noncomputable def box833 : List (Fin 29) := [5,8,10,13,18,22,24]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(58,box814),(29,box815),(3393,box13),(2987,box813),(1885,box635),(58,box816),(2668,box646),(58,box817),(1798,box12),(145,box818),(1015,box819),(696,box820),(435,box821),(638,box822),(899,box823),(493,box824),(87,box825),(348,box826),(145,box827),(348,box828),(986,box829),(290,box830),(261,box831),(116,box832),(957,box833)] [(609,box14)] 4872
private theorem checked144 : leaf144.checkCount tally 6 376740 mask141 pos141 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos141 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq141 checked144
private noncomputable def box834 : List (Fin 29) := [1,7,12,14,18,24,25]
private noncomputable def box835 : List (Fin 29) := [5,7,10,12,13,24,26]
private noncomputable def box836 : List (Fin 29) := [3,7,8,12,13,24,28]
private noncomputable def box837 : List (Fin 29) := [3,4,6,16,17,23,28]
private noncomputable def box838 : List (Fin 29) := [3,6,12,14,17,21,25]
private noncomputable def box839 : List (Fin 29) := [3,6,11,15,17,21,25]
private noncomputable def box840 : List (Fin 29) := [4,6,12,15,16,20,25]
private noncomputable def box841 : List (Fin 29) := [0,5,12,13,20,24,27]
private noncomputable def box842 : List (Fin 29) := [2,8,10,15,18,21,25]
private noncomputable def box843 : List (Fin 29) := [2,6,10,15,16,21,28]
private noncomputable def box844 : List (Fin 29) := [2,5,10,14,19,21,27]
private noncomputable def box845 : List (Fin 29) := [2,6,9,10,18,23,28]
private noncomputable def box846 : List (Fin 29) := [5,8,11,13,16,22,23]
private noncomputable def box847 : List (Fin 29) := [5,9,10,14,16,21,23]
private noncomputable def box848 : List (Fin 29) := [1,9,13,15,19,22,23]
private noncomputable def box849 : List (Fin 29) := [0,5,8,13,18,26,28]
private noncomputable def box850 : List (Fin 29) := [4,7,12,14,18,19,24]
private noncomputable def box851 : List (Fin 29) := [4,8,12,15,16,19,24]
private noncomputable def box852 : List (Fin 29) := [4,8,13,14,16,19,24]
private noncomputable def leaf145 : SignCertificate.Tree 29 := .leaf [(3712,box834),(2494,box835),(4814,box836),(580,box837),(377,box838),(6293,box839),(1160,box840),(2262,box841),(1073,box842),(4582,box843),(4147,box844),(4669,box845),(3190,box604),(2581,box846),(696,box847),(3538,box848),(435,box849),(1595,box850),(1247,box851),(5046,box12),(1537,box852),(5597,box646),(11542,box13)] [] 17661
private theorem checked145 : leaf145.checkCount tally 6 376740 mask143 pos143 neg118 := by decide +kernel
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg118 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf145 thresholdOK eq143 checked145
private theorem ok143 : SignCertificate.Excludes 28 6 pos141 neg118 := SignCertificate.splitExcludes box813 (by decide) ok145 ok144
private theorem ok141 : SignCertificate.Excludes 28 6 pos139 neg118 := SignCertificate.splitExcludes box793 (by decide) ok143 ok142
private theorem ok139 : SignCertificate.Excludes 28 6 pos137 neg118 := SignCertificate.splitExcludes box775 (by decide) ok141 ok140
private theorem ok137 : SignCertificate.Excludes 28 6 pos135 neg118 := SignCertificate.splitExcludes box760 (by decide) ok139 ok138
private theorem ok135 : SignCertificate.Excludes 28 6 pos133 neg118 := SignCertificate.splitExcludes box746 (by decide) ok137 ok136
private theorem ok133 : SignCertificate.Excludes 28 6 pos131 neg118 := SignCertificate.splitExcludes box729 (by decide) ok135 ok134
private theorem ok131 : SignCertificate.Excludes 28 6 pos129 neg118 := SignCertificate.splitExcludes box710 (by decide) ok133 ok132
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg118 := SignCertificate.splitExcludes box703 (by decide) ok131 ok130
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg118 := SignCertificate.splitExcludes box685 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg118 := SignCertificate.splitExcludes box677 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg118 := SignCertificate.splitExcludes box668 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg118 := SignCertificate.splitExcludes box661 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.splitExcludes box647 (by decide) ok121 ok120
private noncomputable def box853 : List (Fin 29) := [1,3,6,11,14,23,28]
private noncomputable def pos146 := box853 :: pos118
private noncomputable def neg146 := box853 :: neg113
private noncomputable def mask146 : Nat := unionDigits% 29 1 1 seedMask [0,6,12,16,19,20,26] [5,7,10,13,14,16,19] [3,7,10,12,16,19,21] [1,2,6,9,16,21,28] [3,6,12,14,16,18,23] [5,6,9,11,14,18,25] [0,3,11,14,19,23,27] [1,3,6,11,14,23,28]
private theorem cached146 : fullMask 1 box853 ||| mask118 = mask146 := by decide +kernel
private theorem eq146 : fullUnion 1 pos146 = mask146 := (congrArg (fun a => fullMask 1 box853 ||| a) eq118).trans cached146
private noncomputable def box854 : List (Fin 29) := [7,9,13,15,16,21,25]
private noncomputable def box855 : List (Fin 29) := [5,9,12,15,18,20,25]
private noncomputable def box856 : List (Fin 29) := [5,9,10,17,19,22,24]
private noncomputable def box857 : List (Fin 29) := [5,6,12,16,18,21,26]
private noncomputable def box858 : List (Fin 29) := [2,8,13,16,19,21,26]
private noncomputable def box859 : List (Fin 29) := [6,8,11,16,19,21,24]
private noncomputable def box860 : List (Fin 29) := [2,7,8,15,19,24,27]
private noncomputable def box861 : List (Fin 29) := [5,8,13,16,18,21,24]
private noncomputable def box862 : List (Fin 29) := [4,9,10,16,19,21,25]
private noncomputable def box863 : List (Fin 29) := [2,9,11,13,19,22,27]
private noncomputable def box864 : List (Fin 29) := [2,7,10,13,18,24,27]
private noncomputable def box865 : List (Fin 29) := [5,7,12,16,17,22,25]
private noncomputable def box866 : List (Fin 29) := [5,10,11,15,17,19,27]
private noncomputable def leaf147 : SignCertificate.Tree 29 := .leaf [(232,box854),(580,box855),(1827,box853),(29,box856),(58,box857),(1247,box13),(203,box12),(145,box858),(29,box859),(174,box860),(377,box635),(406,box861),(580,box862),(232,box863),(812,box864),(87,box388),(232,box865),(319,box866)] [] 1827
private theorem checked147 : leaf147.checkCount tally 6 376740 mask118 pos118 neg146 := by decide +kernel
private theorem ok147 : SignCertificate.Excludes 28 6 pos118 neg146 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf147 thresholdOK eq118 checked147
private noncomputable def box867 : List (Fin 29) := [1,6,10,14,19,20,23]
private noncomputable def pos148 := box867 :: pos146
private noncomputable def neg148 := box867 :: neg113
private noncomputable def mask148 := fullMask 1 box867 ||| mask146
private theorem eq148 : fullUnion 1 pos148 = mask148 := congrArg (fun a => fullMask 1 box867 ||| a) eq146
private noncomputable def box868 : List (Fin 29) := [3,7,9,13,17,22,28]
private noncomputable def box869 : List (Fin 29) := [3,8,10,13,17,22,27]
private noncomputable def box870 : List (Fin 29) := [5,9,11,13,16,22,26]
private noncomputable def box871 : List (Fin 29) := [4,8,11,15,16,22,26]
private noncomputable def box872 : List (Fin 29) := [4,5,9,13,17,23,28]
private noncomputable def box873 : List (Fin 29) := [3,4,9,13,18,25,28]
private noncomputable def box874 : List (Fin 29) := [4,7,10,12,16,22,28]
private noncomputable def box875 : List (Fin 29) := [4,7,12,13,16,22,27]
private noncomputable def box876 : List (Fin 29) := [4,8,11,13,16,24,26]
private noncomputable def box877 : List (Fin 29) := [3,5,8,12,18,25,28]
private noncomputable def box878 : List (Fin 29) := [2,5,11,12,17,26,28]
private noncomputable def box879 : List (Fin 29) := [3,9,12,15,17,21,26]
private noncomputable def box880 : List (Fin 29) := [3,5,12,16,17,21,28]
private noncomputable def leaf149 : SignCertificate.Tree 29 := .leaf [(203,box604),(1972,box867),(957,box12),(290,box13),(493,box868),(58,box869),(58,box870),(58,box871),(29,box872),(261,box873),(261,box874),(203,box875),(319,box876),(203,box877),(145,box878),(377,box879),(29,box880),(522,box635)] [(551,box14)] 1421
private theorem checked149 : leaf149.checkCount tally 6 376740 mask146 pos146 neg148 := by decide +kernel
private theorem ok149 : SignCertificate.Excludes 28 6 pos146 neg148 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf149 thresholdOK eq146 checked149
private noncomputable def box881 : List (Fin 29) := [5,7,10,13,15,18,23]
private noncomputable def pos150 := box881 :: pos148
private noncomputable def neg150 := box881 :: neg113
private noncomputable def mask150 := fullMask 1 box881 ||| mask148
private theorem eq150 : fullUnion 1 pos150 = mask150 := congrArg (fun a => fullMask 1 box881 ||| a) eq148
private noncomputable def box882 : List (Fin 29) := [1,6,11,14,19,24,28]
private noncomputable def box883 : List (Fin 29) := [3,4,9,13,19,24,28]
private noncomputable def box884 : List (Fin 29) := [3,4,9,12,20,24,28]
private noncomputable def box885 : List (Fin 29) := [3,6,13,14,20,24,25]
private noncomputable def box886 : List (Fin 29) := [3,4,6,15,22,25,28]
private noncomputable def box887 : List (Fin 29) := [2,6,9,12,17,25,28]
private noncomputable def box888 : List (Fin 29) := [3,6,11,17,19,23,25]
private noncomputable def box889 : List (Fin 29) := [3,6,9,12,19,22,28]
private noncomputable def box890 : List (Fin 29) := [3,6,9,14,19,21,28]
private noncomputable def box891 : List (Fin 29) := [3,4,11,14,17,24,28]
private noncomputable def leaf151 : SignCertificate.Tree 29 := .leaf [(493,box882),(725,box604),(2900,box881),(1856,box635),(1711,box13),(348,box883),(29,box884),(145,box885),(29,box886),(174,box887),(232,box888),(493,box889),(319,box890),(116,box891)] [(319,box14)] 2233
private theorem checked151 : leaf151.checkCount tally 6 376740 mask148 pos148 neg150 := by decide +kernel
private theorem ok151 : SignCertificate.Excludes 28 6 pos148 neg150 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf151 thresholdOK eq148 checked151
private noncomputable def box892 : List (Fin 29) := [2,6,11,12,14,23,24]
private noncomputable def pos152 := box892 :: pos150
private noncomputable def neg152 := box892 :: neg113
private noncomputable def mask152 := fullMask 1 box892 ||| mask150
private theorem eq152 : fullUnion 1 pos152 = mask152 := congrArg (fun a => fullMask 1 box892 ||| a) eq150
private noncomputable def box893 : List (Fin 29) := [3,8,10,13,18,21,27]
private noncomputable def box894 : List (Fin 29) := [3,10,13,15,16,19,28]
private noncomputable def box895 : List (Fin 29) := [3,8,9,15,16,21,28]
private noncomputable def box896 : List (Fin 29) := [3,8,9,13,17,21,28]
private noncomputable def box897 : List (Fin 29) := [1,8,13,15,19,21,28]
private noncomputable def box898 : List (Fin 29) := [3,7,9,12,19,21,28]
private noncomputable def box899 : List (Fin 29) := [5,9,10,15,18,21,25]
private noncomputable def leaf153 : SignCertificate.Tree 29 := .leaf [(203,box892),(203,box13),(174,box12),(29,box893),(58,box894),(29,box895),(58,box896),(29,box897),(29,box898),(29,box899)] [] 203
private theorem checked153 : leaf153.checkCount tally 6 376740 mask150 pos150 neg152 := by decide +kernel
private theorem ok153 : SignCertificate.Excludes 28 6 pos150 neg152 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf153 thresholdOK eq150 checked153
private noncomputable def box900 : List (Fin 29) := [1,2,7,11,12,25,28]
private noncomputable def pos154 := box900 :: pos152
private noncomputable def neg154 := box900 :: neg113
private noncomputable def mask154 := fullMask 1 box900 ||| mask152
private theorem eq154 : fullUnion 1 pos154 = mask154 := congrArg (fun a => fullMask 1 box900 ||| a) eq152
private noncomputable def box901 : List (Fin 29) := [5,10,12,14,16,19,27]
private noncomputable def box902 : List (Fin 29) := [5,10,14,15,19,21,23]
private noncomputable def box903 : List (Fin 29) := [3,5,10,14,18,23,27]
private noncomputable def box904 : List (Fin 29) := [3,10,13,15,18,23,24]
private noncomputable def box905 : List (Fin 29) := [3,6,9,16,19,21,27]
private noncomputable def box906 : List (Fin 29) := [6,12,15,16,18,19,24]
private noncomputable def box907 : List (Fin 29) := [5,9,12,15,18,21,24]
private noncomputable def box908 : List (Fin 29) := [6,10,14,15,16,22,24]
private noncomputable def box909 : List (Fin 29) := [3,6,12,14,16,23,27]
private noncomputable def box910 : List (Fin 29) := [6,9,10,14,19,23,24]
private noncomputable def leaf155 : SignCertificate.Tree 29 := .leaf [(203,box13),(203,box900),(29,box901),(29,box902),(58,box903),(29,box904),(87,box905),(29,box906),(87,box907),(29,box908),(29,box909),(29,box910)] [] 203
private theorem checked155 : leaf155.checkCount tally 6 376740 mask152 pos152 neg154 := by decide +kernel
private theorem ok155 : SignCertificate.Excludes 28 6 pos152 neg154 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf155 thresholdOK eq152 checked155
private noncomputable def box911 : List (Fin 29) := [3,9,11,13,16,19,23]
private noncomputable def pos156 := box911 :: pos154
private noncomputable def neg156 := box911 :: neg113
private noncomputable def mask156 := fullMask 1 box911 ||| mask154
private theorem eq156 : fullUnion 1 pos156 = mask156 := congrArg (fun a => fullMask 1 box911 ||| a) eq154
private noncomputable def box912 : List (Fin 29) := [1,6,8,14,21,24,28]
private noncomputable def box913 : List (Fin 29) := [2,5,7,12,23,24,28]
private noncomputable def box914 : List (Fin 29) := [5,6,7,14,21,24,26]
private noncomputable def box915 : List (Fin 29) := [4,5,6,12,21,25,28]
private noncomputable def box916 : List (Fin 29) := [2,6,8,10,21,25,28]
private noncomputable def box917 : List (Fin 29) := [2,6,9,14,18,22,28]
private noncomputable def box918 : List (Fin 29) := [2,6,10,13,16,24,28]
private noncomputable def box919 : List (Fin 29) := [2,6,12,13,17,22,28]
private noncomputable def box920 : List (Fin 29) := [3,6,7,14,20,22,28]
private noncomputable def box921 : List (Fin 29) := [5,6,7,12,21,22,28]
private noncomputable def leaf157 : SignCertificate.Tree 29 := .leaf [(116,box604),(812,box911),(145,box912),(464,box12),(348,box13),(29,box913),(29,box914),(29,box915),(116,box916),(145,box917),(29,box918),(29,box919),(145,box635),(29,box920),(58,box921)] [] 609
private theorem checked157 : leaf157.checkCount tally 6 376740 mask154 pos154 neg156 := by decide +kernel
private theorem ok157 : SignCertificate.Excludes 28 6 pos154 neg156 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf157 thresholdOK eq154 checked157
private noncomputable def box922 : List (Fin 29) := [3,5,9,10,13,19,28]
private noncomputable def pos158 := box922 :: pos156
private noncomputable def neg158 := box922 :: neg113
private noncomputable def mask158 := fullMask 1 box922 ||| mask156
private theorem eq158 : fullUnion 1 pos158 = mask158 := congrArg (fun a => fullMask 1 box922 ||| a) eq156
private noncomputable def box923 : List (Fin 29) := [4,7,12,16,18,23,24]
private noncomputable def box924 : List (Fin 29) := [7,11,13,15,17,21,23]
private noncomputable def box925 : List (Fin 29) := [2,6,11,14,18,22,27]
private noncomputable def box926 : List (Fin 29) := [5,7,13,16,17,23,24]
private noncomputable def box927 : List (Fin 29) := [6,8,11,14,16,23,25]
private noncomputable def box928 : List (Fin 29) := [1,7,14,18,20,23,25]
private noncomputable def box929 : List (Fin 29) := [4,7,11,15,18,21,25]
private noncomputable def box930 : List (Fin 29) := [1,11,12,16,20,23,25]
private noncomputable def leaf159 : SignCertificate.Tree 29 := .leaf [(203,box922),(29,box923),(145,box635),(145,box13),(29,box924),(58,box12),(58,box925),(29,box926),(58,box927),(29,box928),(29,box929),(29,box930)] [] 203
private theorem checked159 : leaf159.checkCount tally 6 376740 mask156 pos156 neg158 := by decide +kernel
private theorem ok159 : SignCertificate.Excludes 28 6 pos156 neg158 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf159 thresholdOK eq156 checked159
private noncomputable def box931 : List (Fin 29) := [1,5,7,9,19,20,28]
private noncomputable def pos160 := box931 :: pos158
private noncomputable def neg160 := box931 :: neg113
private noncomputable def mask160 := fullMask 1 box931 ||| mask158
private theorem eq160 : fullUnion 1 pos160 = mask160 := congrArg (fun a => fullMask 1 box931 ||| a) eq158
private noncomputable def box932 : List (Fin 29) := [3,8,12,14,17,22,25]
private noncomputable def box933 : List (Fin 29) := [4,6,11,14,16,23,26]
private noncomputable def box934 : List (Fin 29) := [3,6,8,13,18,23,27]
private noncomputable def box935 : List (Fin 29) := [4,10,12,16,17,18,27]
private noncomputable def box936 : List (Fin 29) := [2,8,12,16,17,23,25]
private noncomputable def box937 : List (Fin 29) := [3,10,13,16,17,22,24]
private noncomputable def box938 : List (Fin 29) := [3,10,11,14,17,22,25]
private noncomputable def box939 : List (Fin 29) := [2,9,11,14,16,22,27]
private noncomputable def box940 : List (Fin 29) := [3,9,11,13,16,21,27]
private noncomputable def box941 : List (Fin 29) := [4,8,12,15,17,22,24]
private noncomputable def leaf161 : SignCertificate.Tree 29 := .leaf [(29,box932),(203,box931),(145,box635),(29,box933),(29,box13),(58,box934),(29,box935),(29,box12),(87,box821),(29,box936),(29,box937),(29,box938),(29,box939),(58,box940),(29,box941)] [] 203
private theorem checked161 : leaf161.checkCount tally 6 376740 mask158 pos158 neg160 := by decide +kernel
private theorem ok161 : SignCertificate.Excludes 28 6 pos158 neg160 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf161 thresholdOK eq158 checked161
private noncomputable def box942 : List (Fin 29) := [1,8,11,14,16,20,25]
private noncomputable def pos162 := box942 :: pos160
private noncomputable def neg162 := box942 :: neg113
private noncomputable def mask162 : Nat := unionDigits% 29 1 1 mask146 [1,6,10,14,19,20,23] [5,7,10,13,15,18,23] [2,6,11,12,14,23,24] [1,2,7,11,12,25,28] [3,9,11,13,16,19,23] [3,5,9,10,13,19,28] [1,5,7,9,19,20,28] [1,8,11,14,16,20,25]
private theorem cached162 : fullMask 1 box942 ||| mask160 = mask162 := by decide +kernel
private theorem eq162 : fullUnion 1 pos162 = mask162 := (congrArg (fun a => fullMask 1 box942 ||| a) eq160).trans cached162
private noncomputable def box943 : List (Fin 29) := [3,6,10,14,15,24,27]
private noncomputable def box944 : List (Fin 29) := [3,6,12,17,19,22,24]
private noncomputable def box945 : List (Fin 29) := [2,5,9,15,18,23,27]
private noncomputable def box946 : List (Fin 29) := [2,5,10,15,18,22,27]
private noncomputable def box947 : List (Fin 29) := [3,5,9,15,18,23,26]
private noncomputable def box948 : List (Fin 29) := [3,6,7,12,19,23,28]
private noncomputable def box949 : List (Fin 29) := [1,6,10,13,19,23,28]
private noncomputable def box950 : List (Fin 29) := [4,7,10,13,18,19,28]
private noncomputable def box951 : List (Fin 29) := [3,7,10,16,19,23,24]
private noncomputable def box952 : List (Fin 29) := [3,6,9,11,17,23,28]
private noncomputable def box953 : List (Fin 29) := [3,6,9,13,17,21,28]
private noncomputable def box954 : List (Fin 29) := [4,6,10,13,19,21,26]
private noncomputable def box955 : List (Fin 29) := [4,6,7,13,17,24,27]
private noncomputable def box956 : List (Fin 29) := [3,6,10,13,18,23,26]
private noncomputable def box957 : List (Fin 29) := [3,6,9,12,18,21,28]
private noncomputable def box958 : List (Fin 29) := [3,5,10,13,18,22,27]
private noncomputable def box959 : List (Fin 29) := [4,9,10,14,19,22,24]
private noncomputable def box960 : List (Fin 29) := [6,7,10,14,19,22,24]
private noncomputable def box961 : List (Fin 29) := [2,5,9,12,19,23,28]
private noncomputable def leaf163 : SignCertificate.Tree 29 := .leaf [(29,box943),(1102,box942),(87,box117),(522,box13),(58,box944),(203,box945),(232,box946),(58,box947),(261,box948),(580,box635),(116,box12),(116,box949),(232,box950),(145,box951),(116,box952),(174,box953),(29,box954),(319,box955),(29,box956),(29,box957),(319,box958),(29,box959),(58,box960),(203,box961)] [] 1218
private theorem checked163 : leaf163.checkCount tally 6 376740 mask160 pos160 neg162 := by decide +kernel
private theorem ok163 : SignCertificate.Excludes 28 6 pos160 neg162 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf163 thresholdOK eq160 checked163
private noncomputable def box962 : List (Fin 29) := [7,10,12,13,14,19,21]
private noncomputable def pos164 := box962 :: pos162
private noncomputable def neg164 := box962 :: neg113
private noncomputable def mask164 := fullMask 1 box962 ||| mask162
private theorem eq164 : fullUnion 1 pos164 = mask164 := congrArg (fun a => fullMask 1 box962 ||| a) eq162
private noncomputable def box963 : List (Fin 29) := [3,5,11,17,18,22,25]
private noncomputable def box964 : List (Fin 29) := [1,5,9,15,17,24,28]
private noncomputable def box965 : List (Fin 29) := [2,6,13,15,18,23,25]
private noncomputable def box966 : List (Fin 29) := [3,6,11,16,19,23,24]
private noncomputable def box967 : List (Fin 29) := [4,6,9,14,18,23,25]
private noncomputable def box968 : List (Fin 29) := [3,6,9,11,16,23,28]
private noncomputable def box969 : List (Fin 29) := [2,5,8,14,17,23,28]
private noncomputable def box970 : List (Fin 29) := [2,6,10,12,16,23,28]
private noncomputable def box971 : List (Fin 29) := [3,5,8,12,16,24,28]
private noncomputable def box972 : List (Fin 29) := [1,3,9,16,20,24,28]
private noncomputable def box973 : List (Fin 29) := [2,5,9,13,16,24,28]
private noncomputable def box974 : List (Fin 29) := [2,5,6,13,20,24,28]
private noncomputable def box975 : List (Fin 29) := [1,4,9,14,19,24,28]
private noncomputable def box976 : List (Fin 29) := [1,6,11,14,16,24,28]
private noncomputable def box977 : List (Fin 29) := [3,5,8,13,18,23,27]
private noncomputable def box978 : List (Fin 29) := [3,5,10,16,19,22,25]
private noncomputable def box979 : List (Fin 29) := [2,3,9,15,18,24,28]
private noncomputable def box980 : List (Fin 29) := [3,6,9,15,18,24,25]
private noncomputable def leaf165 : SignCertificate.Tree 29 := .leaf [(2175,box604),(5568,box962),(1102,box963),(493,box964),(6554,box13),(1276,box965),(2407,box635),(3567,box12),(1392,box966),(348,box967),(2697,box968),(377,box969),(1189,box970),(87,box971),(348,box972),(609,box973),(174,box974),(551,box820),(1073,box975),(1160,box976),(899,box977),(1218,box978),(319,box979),(464,box980)] [(725,box14)] 8526
private theorem checked165 : leaf165.checkCount tally 6 376740 mask162 pos162 neg164 := by decide +kernel
private theorem ok165 : SignCertificate.Excludes 28 6 pos162 neg164 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf165 thresholdOK eq162 checked165
private noncomputable def box981 : List (Fin 29) := [1,5,11,12,16,23,28]
private noncomputable def pos166 := box981 :: pos164
private noncomputable def neg166 := box981 :: neg113
private noncomputable def mask166 := fullMask 1 box981 ||| mask164
private theorem eq166 : fullUnion 1 pos166 = mask166 := congrArg (fun a => fullMask 1 box981 ||| a) eq164
private noncomputable def box982 : List (Fin 29) := [1,10,13,16,20,21,25]
private noncomputable def box983 : List (Fin 29) := [1,10,13,15,19,20,27]
private noncomputable def box984 : List (Fin 29) := [3,6,13,16,17,21,25]
private noncomputable def box985 : List (Fin 29) := [3,7,13,14,18,22,24]
private noncomputable def box986 : List (Fin 29) := [3,7,11,15,18,22,24]
private noncomputable def box987 : List (Fin 29) := [2,7,9,14,19,24,25]
private noncomputable def box988 : List (Fin 29) := [4,7,9,14,18,21,25]
private noncomputable def box989 : List (Fin 29) := [1,5,10,15,18,24,27]
private noncomputable def box990 : List (Fin 29) := [3,7,10,15,18,19,27]
private noncomputable def box991 : List (Fin 29) := [2,6,9,15,18,21,27]
private noncomputable def box992 : List (Fin 29) := [3,6,8,13,18,23,26]
private noncomputable def box993 : List (Fin 29) := [3,9,13,14,18,20,25]
private noncomputable def box994 : List (Fin 29) := [3,9,10,15,17,21,25]
private noncomputable def box995 : List (Fin 29) := [3,6,10,15,19,23,24]
private noncomputable def box996 : List (Fin 29) := [6,9,13,15,17,19,24]
private noncomputable def box997 : List (Fin 29) := [3,6,10,13,15,21,28]
private noncomputable def box998 : List (Fin 29) := [2,6,10,13,19,21,27]
private noncomputable def box999 : List (Fin 29) := [3,6,9,12,15,24,27]
private noncomputable def box1000 : List (Fin 29) := [2,7,10,16,18,22,25]
private noncomputable def box1001 : List (Fin 29) := [2,4,9,13,18,24,27]
private noncomputable def box1002 : List (Fin 29) := [3,6,8,14,15,24,27]
private noncomputable def box1003 : List (Fin 29) := [2,7,10,14,18,24,25]
private noncomputable def leaf167 : SignCertificate.Tree 29 := .leaf [(232,box982),(609,box983),(6119,box604),(2291,box984),(9918,box985),(2378,box986),(68237,box981),(58464,box13),(23461,box987),(17458,box988),(6090,box989),(6206,box12),(10382,box990),(609,box991),(4640,box992),(7511,box635),(11310,box993),(8845,box994),(3857,box995),(7134,box996),(8497,box997),(31291,box998),(986,box999),(5974,box1000),(812,box1001),(13630,box1002),(957,box1003)] [] 76734
private theorem checked167 : leaf167.checkCount tally 6 376740 mask164 pos164 neg166 := by decide +kernel
private theorem ok167 : SignCertificate.Excludes 28 6 pos164 neg166 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf167 thresholdOK eq164 checked167
private noncomputable def box1004 : List (Fin 29) := [1,6,10,14,19,23,26]
private noncomputable def box1005 : List (Fin 29) := [1,6,10,13,18,24,26]
private noncomputable def box1006 : List (Fin 29) := [1,6,10,11,20,24,26]
private noncomputable def box1007 : List (Fin 29) := [1,6,9,17,18,24,25]
private noncomputable def box1008 : List (Fin 29) := [1,6,11,17,20,21,25]
private noncomputable def box1009 : List (Fin 29) := [2,6,7,14,16,22,28]
private noncomputable def box1010 : List (Fin 29) := [2,4,5,16,18,23,28]
private noncomputable def box1011 : List (Fin 29) := [2,4,5,12,22,23,28]
private noncomputable def box1012 : List (Fin 29) := [0,10,11,15,18,21,28]
private noncomputable def box1013 : List (Fin 29) := [0,11,14,15,21,23,24]
private noncomputable def box1014 : List (Fin 29) := [3,10,11,16,17,20,23]
private noncomputable def box1015 : List (Fin 29) := [5,7,12,13,16,17,27]
private noncomputable def box1016 : List (Fin 29) := [4,9,11,13,16,17,27]
private noncomputable def box1017 : List (Fin 29) := [3,5,9,15,19,20,25]
private noncomputable def box1018 : List (Fin 29) := [3,7,9,12,18,21,25]
private noncomputable def box1019 : List (Fin 29) := [3,7,8,12,19,21,25]
private noncomputable def box1020 : List (Fin 29) := [3,8,9,13,14,21,27]
private noncomputable def box1021 : List (Fin 29) := [0,4,9,14,20,24,28]
private noncomputable def box1022 : List (Fin 29) := [2,4,9,14,18,22,26]
private noncomputable def leaf168 : SignCertificate.Tree 29 := .leaf [(7424,box1004),(10092,box1005),(319,box1006),(1682,box1007),(1189,box1008),(7946,box1009),(899,box1010),(6728,box1011),(3422,box1012),(1827,box1013),(3828,box1014),(2291,box1015),(5742,box1016),(7685,box1017),(2088,box1018),(5365,box1019),(1740,box1020),(1711,box1021),(58,box1022),(2697,box12),(5075,box635),(5974,box13)] [] 20706
private theorem checked168 : leaf168.checkCount tally 6 376740 mask166 pos166 neg113 := by decide +kernel
private theorem ok168 : SignCertificate.Excludes 28 6 pos166 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf168 thresholdOK eq166 checked168
private theorem ok166 : SignCertificate.Excludes 28 6 pos164 neg113 := SignCertificate.splitExcludes box981 (by decide) ok168 ok167
private theorem ok164 : SignCertificate.Excludes 28 6 pos162 neg113 := SignCertificate.splitExcludes box962 (by decide) ok166 ok165
private theorem ok162 : SignCertificate.Excludes 28 6 pos160 neg113 := SignCertificate.splitExcludes box942 (by decide) ok164 ok163
private theorem ok160 : SignCertificate.Excludes 28 6 pos158 neg113 := SignCertificate.splitExcludes box931 (by decide) ok162 ok161
private theorem ok158 : SignCertificate.Excludes 28 6 pos156 neg113 := SignCertificate.splitExcludes box922 (by decide) ok160 ok159
private theorem ok156 : SignCertificate.Excludes 28 6 pos154 neg113 := SignCertificate.splitExcludes box911 (by decide) ok158 ok157
private theorem ok154 : SignCertificate.Excludes 28 6 pos152 neg113 := SignCertificate.splitExcludes box900 (by decide) ok156 ok155
private theorem ok152 : SignCertificate.Excludes 28 6 pos150 neg113 := SignCertificate.splitExcludes box892 (by decide) ok154 ok153
private theorem ok150 : SignCertificate.Excludes 28 6 pos148 neg113 := SignCertificate.splitExcludes box881 (by decide) ok152 ok151
private theorem ok148 : SignCertificate.Excludes 28 6 pos146 neg113 := SignCertificate.splitExcludes box867 (by decide) ok150 ok149
private theorem ok146 : SignCertificate.Excludes 28 6 pos118 neg113 := SignCertificate.splitExcludes box853 (by decide) ok148 ok147
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 neg113 := SignCertificate.splitExcludes box646 (by decide) ok146 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 neg113 := SignCertificate.splitExcludes box639 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.splitExcludes box636 (by decide) ok116 ok115
private noncomputable def box1023 : List (Fin 29) := [0,4,9,12,19,22,28]
private noncomputable def pos169 := box1023 :: pos113
private noncomputable def neg169 := box1023 :: neg106
private noncomputable def mask169 := fullMask 1 box1023 ||| mask113
private theorem eq169 : fullUnion 1 pos169 = mask169 := congrArg (fun a => fullMask 1 box1023 ||| a) eq113
private noncomputable def box1024 : List (Fin 29) := [2,6,11,14,17,20,24]
private noncomputable def pos170 := box1024 :: pos113
private noncomputable def neg170 := box1024 :: neg169
private noncomputable def mask170 := fullMask 1 box1024 ||| mask113
private theorem eq170 : fullUnion 1 pos170 = mask170 := congrArg (fun a => fullMask 1 box1024 ||| a) eq113
private noncomputable def box1025 : List (Fin 29) := [5,8,10,14,16,23,26]
private noncomputable def box1026 : List (Fin 29) := [7,8,12,13,16,22,26]
private noncomputable def box1027 : List (Fin 29) := [3,8,10,13,20,23,26]
private noncomputable def box1028 : List (Fin 29) := [3,8,10,15,16,23,27]
private noncomputable def box1029 : List (Fin 29) := [3,7,10,16,21,23,25]
private noncomputable def leaf171 : SignCertificate.Tree 29 := .leaf [(58,box604),(261,box1024),(203,box1023),(116,box12),(58,box1025),(29,box1026),(29,box1027),(29,box13),(29,box1028),(29,box1029)] [] 203
private theorem checked171 : leaf171.checkCount tally 6 376740 mask113 pos113 neg170 := by decide +kernel
private theorem ok171 : SignCertificate.Excludes 28 6 pos113 neg170 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf171 thresholdOK eq113 checked171
private noncomputable def box1030 : List (Fin 29) := [1,3,6,13,17,23,26]
private noncomputable def pos172 := box1030 :: pos170
private noncomputable def neg172 := box1030 :: neg169
private noncomputable def mask172 := fullMask 1 box1030 ||| mask170
private theorem eq172 : fullUnion 1 pos172 = mask172 := congrArg (fun a => fullMask 1 box1030 ||| a) eq170
private noncomputable def box1031 : List (Fin 29) := [7,9,11,15,16,22,25]
private noncomputable def box1032 : List (Fin 29) := [8,11,12,14,16,21,25]
private noncomputable def box1033 : List (Fin 29) := [8,9,14,15,19,20,24]
private noncomputable def box1034 : List (Fin 29) := [6,9,11,16,19,21,24]
private noncomputable def box1035 : List (Fin 29) := [4,8,11,16,19,21,25]
private noncomputable def box1036 : List (Fin 29) := [5,9,10,16,18,21,25]
private noncomputable def box1037 : List (Fin 29) := [8,10,11,14,19,20,25]
private noncomputable def box1038 : List (Fin 29) := [2,7,9,16,20,21,28]
private noncomputable def box1039 : List (Fin 29) := [7,8,10,14,20,21,25]
private noncomputable def box1040 : List (Fin 29) := [2,8,9,15,20,21,28]
private noncomputable def leaf173 : SignCertificate.Tree 29 := .leaf [(116,box604),(58,box13),(1740,box1030),(145,box1031),(348,box1032),(841,box1023),(203,box1033),(58,box1034),(174,box1035),(232,box1036),(87,box1037),(58,box1038),(29,box1039),(116,box1040)] [] 1015
private theorem checked173 : leaf173.checkCount tally 6 376740 mask170 pos170 neg172 := by decide +kernel
private theorem ok173 : SignCertificate.Excludes 28 6 pos170 neg172 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf173 thresholdOK eq170 checked173
private noncomputable def box1041 : List (Fin 29) := [5,6,7,14,15,16,25]
private noncomputable def pos174 := box1041 :: pos172
private noncomputable def neg174 := box1041 :: neg169
private noncomputable def mask174 : Nat := unionDigits% 29 1 1 seedMask [0,6,12,16,19,20,26] [5,7,10,13,14,16,19] [3,7,10,12,16,19,21] [1,2,6,9,16,21,28] [0,2,12,15,21,24,26] [2,6,11,14,17,20,24] [1,3,6,13,17,23,26] [5,6,7,14,15,16,25]
private theorem cached174 : fullMask 1 box1041 ||| mask172 = mask174 := by decide +kernel
private theorem eq174 : fullUnion 1 pos174 = mask174 := (congrArg (fun a => fullMask 1 box1041 ||| a) eq172).trans cached174
private noncomputable def box1042 : List (Fin 29) := [3,11,15,17,18,22,24]
private noncomputable def box1043 : List (Fin 29) := [2,8,12,13,18,21,28]
private noncomputable def box1044 : List (Fin 29) := [3,8,13,18,19,23,24]
private noncomputable def box1045 : List (Fin 29) := [3,8,12,17,20,23,24]
private noncomputable def box1046 : List (Fin 29) := [1,10,13,16,18,21,28]
private noncomputable def leaf175 : SignCertificate.Tree 29 := .leaf [(174,box604),(203,box1041),(29,box1042),(29,box1043),(145,box1023),(58,box13),(116,box1044),(58,box1045),(29,box1046)] [] 203
private theorem checked175 : leaf175.checkCount tally 6 376740 mask172 pos172 neg174 := by decide +kernel
private theorem ok175 : SignCertificate.Excludes 28 6 pos172 neg174 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf175 thresholdOK eq172 checked175
private noncomputable def box1047 : List (Fin 29) := [3,6,10,12,14,19,25]
private noncomputable def pos176 := box1047 :: pos174
private noncomputable def neg176 := box1047 :: neg169
private noncomputable def mask176 := fullMask 1 box1047 ||| mask174
private theorem eq176 : fullUnion 1 pos176 = mask176 := congrArg (fun a => fullMask 1 box1047 ||| a) eq174
private noncomputable def box1048 : List (Fin 29) := [1,7,11,15,18,23,28]
private noncomputable def box1049 : List (Fin 29) := [5,7,11,16,19,23,24]
private noncomputable def box1050 : List (Fin 29) := [5,9,13,15,18,21,24]
private noncomputable def box1051 : List (Fin 29) := [2,5,12,15,16,24,28]
private noncomputable def box1052 : List (Fin 29) := [2,7,9,14,16,24,28]
private noncomputable def box1053 : List (Fin 29) := [6,7,13,15,18,23,24]
private noncomputable def box1054 : List (Fin 29) := [2,5,13,16,18,23,27]
private noncomputable def leaf177 : SignCertificate.Tree 29 := .leaf [(87,box604),(203,box1047),(203,box13),(87,box1048),(29,box1049),(58,box1050),(58,box1051),(29,box1023),(29,box1052),(29,box1053),(29,box1054)] [] 203
private theorem checked177 : leaf177.checkCount tally 6 376740 mask174 pos174 neg176 := by decide +kernel
private theorem ok177 : SignCertificate.Excludes 28 6 pos174 neg176 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf177 thresholdOK eq174 checked177
private noncomputable def box1055 : List (Fin 29) := [1,2,8,15,20,23,24]
private noncomputable def pos178 := box1055 :: pos176
private noncomputable def neg178 := box1055 :: neg169
private noncomputable def mask178 := fullMask 1 box1055 ||| mask176
private theorem eq178 : fullUnion 1 pos178 = mask178 := congrArg (fun a => fullMask 1 box1055 ||| a) eq176
private noncomputable def box1056 : List (Fin 29) := [3,7,12,13,17,22,27]
private noncomputable def box1057 : List (Fin 29) := [4,7,12,14,18,21,26]
private noncomputable def box1058 : List (Fin 29) := [6,11,14,16,17,19,25]
private noncomputable def box1059 : List (Fin 29) := [5,10,13,15,17,19,26]
private noncomputable def box1060 : List (Fin 29) := [6,10,11,13,16,21,26]
private noncomputable def box1061 : List (Fin 29) := [3,9,12,13,18,22,26]
private noncomputable def box1062 : List (Fin 29) := [3,7,11,15,18,22,26]
private noncomputable def box1063 : List (Fin 29) := [3,6,9,13,17,25,27]
private noncomputable def box1064 : List (Fin 29) := [5,7,12,14,17,21,26]
private noncomputable def box1065 : List (Fin 29) := [3,6,11,14,17,21,28]
private noncomputable def box1066 : List (Fin 29) := [3,5,10,14,17,25,27]
private noncomputable def box1067 : List (Fin 29) := [5,10,13,14,16,19,27]
private noncomputable def box1068 : List (Fin 29) := [3,6,11,13,19,25,26]
private noncomputable def leaf179 : SignCertificate.Tree 29 := .leaf [(1363,box1055),(29,box1056),(319,box1057),(609,box12),(899,box1023),(29,box1058),(58,box1059),(609,box1060),(145,box1061),(145,box1062),(145,box1063),(116,box1064),(319,box1065),(319,box1066),(116,box1067),(116,box1068)] [(290,box635)] 1218
private theorem checked179 : leaf179.checkCount tally 6 376740 mask176 pos176 neg178 := by decide +kernel
private theorem ok179 : SignCertificate.Excludes 28 6 pos176 neg178 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf179 thresholdOK eq176 checked179
private noncomputable def box1069 : List (Fin 29) := [3,7,12,14,16,17,24]
private noncomputable def pos180 := box1069 :: pos178
private noncomputable def neg180 := box1069 :: neg169
private noncomputable def mask180 := fullMask 1 box1069 ||| mask178
private theorem eq180 : fullUnion 1 pos180 = mask180 := congrArg (fun a => fullMask 1 box1069 ||| a) eq178
private noncomputable def box1070 : List (Fin 29) := [2,6,9,13,19,25,27]
private noncomputable def box1071 : List (Fin 29) := [6,7,10,16,19,21,25]
private noncomputable def box1072 : List (Fin 29) := [4,9,10,15,20,21,25]
private noncomputable def box1073 : List (Fin 29) := [5,6,11,15,21,22,25]
private noncomputable def box1074 : List (Fin 29) := [6,10,12,15,19,21,23]
private noncomputable def box1075 : List (Fin 29) := [2,6,8,15,18,23,28]
private noncomputable def box1076 : List (Fin 29) := [2,6,13,18,21,23,25]
private noncomputable def box1077 : List (Fin 29) := [5,6,10,13,19,21,27]
private noncomputable def leaf181 : SignCertificate.Tree 29 := .leaf [(87,box1070),(754,box604),(1218,box1069),(957,box1023),(580,box13),(116,box1071),(174,box1072),(261,box12),(464,box1073),(58,box1074),(261,box1075),(116,box1076),(116,box1077)] [(116,box14)] 1218
private theorem checked181 : leaf181.checkCount tally 6 376740 mask178 pos178 neg180 := by decide +kernel
private theorem ok181 : SignCertificate.Excludes 28 6 pos178 neg180 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf181 thresholdOK eq178 checked181
private noncomputable def box1078 : List (Fin 29) := [1,5,11,14,18,20,25]
private noncomputable def pos182 := box1078 :: pos180
private noncomputable def neg182 := box1078 :: neg169
private noncomputable def mask182 := fullMask 1 box1078 ||| mask180
private theorem eq182 : fullUnion 1 pos182 = mask182 := congrArg (fun a => fullMask 1 box1078 ||| a) eq180
private noncomputable def box1079 : List (Fin 29) := [3,6,9,13,17,24,27]
private noncomputable def box1080 : List (Fin 29) := [3,7,8,14,17,24,27]
private noncomputable def box1081 : List (Fin 29) := [3,7,10,14,16,23,27]
private noncomputable def box1082 : List (Fin 29) := [2,7,10,13,16,23,28]
private noncomputable def box1083 : List (Fin 29) := [5,9,10,15,19,22,24]
private noncomputable def box1084 : List (Fin 29) := [5,7,13,15,19,22,24]
private noncomputable def box1085 : List (Fin 29) := [3,6,8,13,16,24,28]
private noncomputable def box1086 : List (Fin 29) := [3,8,10,12,16,24,27]
private noncomputable def leaf183 : SignCertificate.Tree 29 := .leaf [(29,box604),(116,box13),(261,box1078),(58,box1079),(29,box1080),(58,box1081),(87,box1082),(29,box1083),(29,box1084),(87,box1023),(29,box1085),(29,box1086)] [] 203
private theorem checked183 : leaf183.checkCount tally 6 376740 mask180 pos180 neg182 := by decide +kernel
private theorem ok183 : SignCertificate.Excludes 28 6 pos180 neg182 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf183 thresholdOK eq180 checked183
private noncomputable def box1087 : List (Fin 29) := [1,5,9,13,15,19,27]
private noncomputable def pos184 := box1087 :: pos182
private noncomputable def neg184 := box1087 :: neg169
private noncomputable def mask184 := fullMask 1 box1087 ||| mask182
private theorem eq184 : fullUnion 1 pos184 = mask184 := congrArg (fun a => fullMask 1 box1087 ||| a) eq182
private noncomputable def box1088 : List (Fin 29) := [3,7,8,11,18,23,28]
private noncomputable def box1089 : List (Fin 29) := [3,6,7,12,18,24,28]
private noncomputable def box1090 : List (Fin 29) := [3,7,10,16,20,23,25]
private noncomputable def box1091 : List (Fin 29) := [3,7,11,16,19,23,25]
private noncomputable def box1092 : List (Fin 29) := [2,7,11,17,20,24,25]
private noncomputable def box1093 : List (Fin 29) := [3,11,12,16,18,23,24]
private noncomputable def box1094 : List (Fin 29) := [2,9,12,16,18,24,25]
private noncomputable def box1095 : List (Fin 29) := [2,7,12,15,21,24,25]
private noncomputable def box1096 : List (Fin 29) := [3,7,11,12,19,24,26]
private noncomputable def box1097 : List (Fin 29) := [3,10,13,14,18,22,25]
private noncomputable def box1098 : List (Fin 29) := [3,6,12,14,23,24,25]
private noncomputable def box1099 : List (Fin 29) := [4,7,12,14,18,23,25]
private noncomputable def box1100 : List (Fin 29) := [3,8,13,14,18,23,25]
private noncomputable def box1101 : List (Fin 29) := [6,7,11,13,18,23,25]
private noncomputable def box1102 : List (Fin 29) := [2,6,9,12,18,23,28]
private noncomputable def leaf185 : SignCertificate.Tree 29 := .leaf [(203,box604),(406,box1023),(4814,box1087),(406,box1088),(406,box1089),(2726,box13),(261,box1090),(319,box1091),(696,box1092),(667,box1093),(435,box1094),(87,box1095),(406,box1096),(116,box1097),(551,box1098),(116,box1099),(116,box1100),(551,box1101),(261,box1102)] [(87,box14)] 3248
private theorem checked185 : leaf185.checkCount tally 6 376740 mask182 pos182 neg184 := by decide +kernel
private theorem ok185 : SignCertificate.Excludes 28 6 pos182 neg184 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf185 thresholdOK eq182 checked185
private noncomputable def box1103 : List (Fin 29) := [2,5,8,12,14,23,25]
private noncomputable def pos186 := box1103 :: pos184
private noncomputable def neg186 := box1103 :: neg169
private noncomputable def mask186 := fullMask 1 box1103 ||| mask184
private theorem eq186 : fullUnion 1 pos186 = mask186 := congrArg (fun a => fullMask 1 box1103 ||| a) eq184
private noncomputable def box1104 : List (Fin 29) := [1,7,11,15,17,23,28]
private noncomputable def box1105 : List (Fin 29) := [6,7,13,16,18,21,24]
private noncomputable def box1106 : List (Fin 29) := [7,10,13,16,18,19,24]
private noncomputable def box1107 : List (Fin 29) := [1,7,15,16,18,21,28]
private noncomputable def box1108 : List (Fin 29) := [3,6,11,15,18,20,28]
private noncomputable def box1109 : List (Fin 29) := [3,6,11,14,19,21,27]
private noncomputable def box1110 : List (Fin 29) := [6,9,11,16,17,21,24]
private noncomputable def box1111 : List (Fin 29) := [3,7,11,16,19,20,27]
private noncomputable def box1112 : List (Fin 29) := [3,7,9,11,18,24,27]
private noncomputable def box1113 : List (Fin 29) := [3,9,11,15,16,21,27]
private noncomputable def box1114 : List (Fin 29) := [1,7,12,15,18,24,27]
private noncomputable def box1115 : List (Fin 29) := [1,6,10,17,19,24,27]
private noncomputable def box1116 : List (Fin 29) := [3,6,10,17,18,21,27]
private noncomputable def leaf187 : SignCertificate.Tree 29 := .leaf [(116,box1104),(899,box13),(1914,box1103),(377,box1105),(174,box1106),(638,box1107),(725,box1023),(145,box1108),(203,box1109),(116,box1110),(145,box1111),(116,box1112),(174,box1113),(435,box604),(58,box1114),(377,box1115),(116,box1116)] [] 1624
private theorem checked187 : leaf187.checkCount tally 6 376740 mask184 pos184 neg186 := by decide +kernel
private theorem ok187 : SignCertificate.Excludes 28 6 pos184 neg186 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf187 thresholdOK eq184 checked187
private noncomputable def box1117 : List (Fin 29) := [1,3,6,11,16,25,27]
private noncomputable def pos188 := box1117 :: pos186
private noncomputable def neg188 := box1117 :: neg169
private noncomputable def mask188 := fullMask 1 box1117 ||| mask186
private theorem eq188 : fullUnion 1 pos188 = mask188 := congrArg (fun a => fullMask 1 box1117 ||| a) eq186
private noncomputable def box1118 : List (Fin 29) := [2,8,13,15,20,21,26]
private noncomputable def box1119 : List (Fin 29) := [5,8,12,14,19,21,24]
private noncomputable def box1120 : List (Fin 29) := [2,7,11,15,18,24,26]
private noncomputable def box1121 : List (Fin 29) := [6,7,14,15,18,21,24]
private noncomputable def box1122 : List (Fin 29) := [7,10,13,14,17,20,24]
private noncomputable def box1123 : List (Fin 29) := [7,10,13,15,18,19,24]
private noncomputable def box1124 : List (Fin 29) := [5,10,13,14,19,20,24]
private noncomputable def box1125 : List (Fin 29) := [6,10,13,14,18,21,23]
private noncomputable def box1126 : List (Fin 29) := [2,8,10,15,18,24,26]
private noncomputable def box1127 : List (Fin 29) := [2,8,9,14,18,21,28]
private noncomputable def box1128 : List (Fin 29) := [5,9,12,13,18,23,24]
private noncomputable def box1129 : List (Fin 29) := [5,9,12,15,19,21,23]
private noncomputable def box1130 : List (Fin 29) := [2,6,9,13,17,23,28]
private noncomputable def box1131 : List (Fin 29) := [2,5,7,13,20,24,28]
private noncomputable def box1132 : List (Fin 29) := [2,7,10,15,17,21,28]
private noncomputable def box1133 : List (Fin 29) := [2,5,10,14,17,23,28]
private noncomputable def leaf189 : SignCertificate.Tree 29 := .leaf [(609,box1117),(261,box1023),(348,box13),(87,box1118),(29,box1119),(87,box1120),(87,box1121),(29,box1122),(58,box1123),(87,box1124),(145,box1125),(87,box1126),(58,box1127),(87,box1128),(174,box1129),(29,box1130),(58,box1131),(29,box1132),(174,box1133)] [] 609
private theorem checked189 : leaf189.checkCount tally 6 376740 mask186 pos186 neg188 := by decide +kernel
private theorem ok189 : SignCertificate.Excludes 28 6 pos186 neg188 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf189 thresholdOK eq186 checked189
private noncomputable def box1134 : List (Fin 29) := [1,4,6,14,16,21,28]
private noncomputable def pos190 := box1134 :: pos188
private noncomputable def neg190 := box1134 :: neg169
private noncomputable def mask190 : Nat := unionDigits% 29 1 1 mask174 [3,6,10,12,14,19,25] [1,2,8,15,20,23,24] [3,7,12,14,16,17,24] [1,5,11,14,18,20,25] [1,5,9,13,15,19,27] [2,5,8,12,14,23,25] [1,3,6,11,16,25,27] [1,4,6,14,16,21,28]
private theorem cached190 : fullMask 1 box1134 ||| mask188 = mask190 := by decide +kernel
private theorem eq190 : fullUnion 1 pos190 = mask190 := (congrArg (fun a => fullMask 1 box1134 ||| a) eq188).trans cached190
private noncomputable def box1135 : List (Fin 29) := [5,8,11,13,17,22,25]
private noncomputable def box1136 : List (Fin 29) := [6,8,10,13,19,22,24]
private noncomputable def box1137 : List (Fin 29) := [7,10,12,15,18,19,24]
private noncomputable def box1138 : List (Fin 29) := [3,8,12,15,17,23,25]
private noncomputable def box1139 : List (Fin 29) := [2,10,13,17,19,22,24]
private noncomputable def box1140 : List (Fin 29) := [2,7,10,12,19,23,27]
private noncomputable def box1141 : List (Fin 29) := [3,7,10,15,19,23,25]
private noncomputable def box1142 : List (Fin 29) := [5,8,13,15,18,20,24]
private noncomputable def box1143 : List (Fin 29) := [3,9,12,13,18,23,25]
private noncomputable def box1144 : List (Fin 29) := [3,8,12,16,19,22,24]
private noncomputable def box1145 : List (Fin 29) := [3,5,10,13,18,23,27]
private noncomputable def box1146 : List (Fin 29) := [5,8,12,15,17,21,24]
private noncomputable def box1147 : List (Fin 29) := [5,10,12,15,17,20,24]
private noncomputable def box1148 : List (Fin 29) := [5,7,11,15,18,22,24]
private noncomputable def box1149 : List (Fin 29) := [2,8,11,17,18,24,25]
private noncomputable def box1150 : List (Fin 29) := [2,8,13,17,18,22,25]
private noncomputable def box1151 : List (Fin 29) := [2,8,10,13,19,24,26]
private noncomputable def box1152 : List (Fin 29) := [7,10,13,15,17,19,24]
private noncomputable def leaf191 : SignCertificate.Tree 29 := .leaf [(870,box604),(1421,box1134),(174,box1135),(87,box1136),(116,box1137),(435,box13),(116,box1138),(58,box1139),(261,box1140),(348,box1141),(58,box1142),(551,box1143),(261,box1144),(145,box12),(145,box1145),(58,box1146),(87,box1147),(319,box1148),(58,box1149),(29,box1150),(145,box1151),(174,box1152)] [(29,box14)] 1421
private theorem checked191 : leaf191.checkCount tally 6 376740 mask188 pos188 neg190 := by decide +kernel
private theorem ok191 : SignCertificate.Excludes 28 6 pos188 neg190 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf191 thresholdOK eq188 checked191
private noncomputable def box1153 : List (Fin 29) := [3,5,11,14,18,21,23]
private noncomputable def pos192 := box1153 :: pos190
private noncomputable def neg192 := box1153 :: neg169
private noncomputable def mask192 := fullMask 1 box1153 ||| mask190
private theorem eq192 : fullUnion 1 pos192 = mask192 := congrArg (fun a => fullMask 1 box1153 ||| a) eq190
private noncomputable def box1154 : List (Fin 29) := [6,8,12,15,16,21,24]
private noncomputable def box1155 : List (Fin 29) := [7,10,12,13,16,21,24]
private noncomputable def box1156 : List (Fin 29) := [1,7,12,14,16,24,28]
private noncomputable def box1157 : List (Fin 29) := [5,8,10,13,16,23,25]
private noncomputable def box1158 : List (Fin 29) := [2,6,9,13,16,24,28]
private noncomputable def box1159 : List (Fin 29) := [2,8,10,13,16,22,28]
private noncomputable def box1160 : List (Fin 29) := [6,10,12,15,16,19,25]
private noncomputable def box1161 : List (Fin 29) := [8,10,13,15,17,19,23]
private noncomputable def box1162 : List (Fin 29) := [2,7,10,14,17,23,27]
private noncomputable def box1163 : List (Fin 29) := [2,8,9,15,16,24,27]
private noncomputable def box1164 : List (Fin 29) := [3,8,10,15,17,24,25]
private noncomputable def box1165 : List (Fin 29) := [7,10,12,13,17,19,25]
private noncomputable def box1166 : List (Fin 29) := [2,6,11,13,15,24,28]
private noncomputable def box1167 : List (Fin 29) := [2,7,10,13,15,24,28]
private noncomputable def leaf193 : SignCertificate.Tree 29 := .leaf [(812,box604),(29,box1154),(348,box1155),(1421,box13),(1856,box1153),(1160,box12),(261,box1156),(116,box1157),(928,box1158),(87,box1159),(319,box1160),(812,box1023),(58,box1161),(116,box1162),(145,box1163),(377,box1164),(261,box1165),(58,box1166),(87,box1167)] [] 2233
private theorem checked193 : leaf193.checkCount tally 6 376740 mask190 pos190 neg192 := by decide +kernel
private theorem ok193 : SignCertificate.Excludes 28 6 pos190 neg192 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf193 thresholdOK eq190 checked193
private noncomputable def box1168 : List (Fin 29) := [3,6,8,10,16,21,26]
private noncomputable def pos194 := box1168 :: pos192
private noncomputable def neg194 := box1168 :: neg169
private noncomputable def mask194 := fullMask 1 box1168 ||| mask192
private theorem eq194 : fullUnion 1 pos194 = mask194 := congrArg (fun a => fullMask 1 box1168 ||| a) eq192
private noncomputable def box1169 : List (Fin 29) := [1,8,13,17,18,24,25]
private noncomputable def box1170 : List (Fin 29) := [1,7,13,17,19,24,25]
private noncomputable def box1171 : List (Fin 29) := [5,7,12,14,17,23,24]
private noncomputable def box1172 : List (Fin 29) := [2,3,11,14,20,23,28]
private noncomputable def box1173 : List (Fin 29) := [5,9,13,15,17,20,23]
private noncomputable def box1174 : List (Fin 29) := [4,10,13,14,18,20,24]
private noncomputable def box1175 : List (Fin 29) := [2,11,14,15,18,22,24]
private noncomputable def box1176 : List (Fin 29) := [2,5,9,13,20,23,27]
private noncomputable def box1177 : List (Fin 29) := [2,6,11,13,17,23,27]
private noncomputable def box1178 : List (Fin 29) := [2,5,13,16,20,24,25]
private noncomputable def box1179 : List (Fin 29) := [1,10,14,17,20,22,24]
private noncomputable def box1180 : List (Fin 29) := [3,11,13,14,19,20,25]
private noncomputable def box1181 : List (Fin 29) := [2,9,12,14,18,23,25]
private noncomputable def box1182 : List (Fin 29) := [5,8,13,14,16,20,25]
private noncomputable def box1183 : List (Fin 29) := [2,7,13,14,17,21,27]
private noncomputable def leaf195 : SignCertificate.Tree 29 := .leaf [(116,box604),(58,box13),(1044,box1168),(58,box1169),(1073,box1023),(261,box1170),(116,box1171),(667,box12),(145,box1172),(174,box1173),(87,box1174),(377,box1175),(87,box1176),(174,box1177),(116,box1178),(203,box1179),(29,box1180),(29,box1181),(58,box1182),(174,box1183)] [] 1218
private theorem checked195 : leaf195.checkCount tally 6 376740 mask192 pos192 neg194 := by decide +kernel
private theorem ok195 : SignCertificate.Excludes 28 6 pos192 neg194 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf195 thresholdOK eq192 checked195
private noncomputable def box1184 : List (Fin 29) := [6,8,10,14,17,18,21]
private noncomputable def pos196 := box1184 :: pos194
private noncomputable def neg196 := box1184 :: neg169
private noncomputable def mask196 := fullMask 1 box1184 ||| mask194
private theorem eq196 : fullUnion 1 pos196 = mask196 := congrArg (fun a => fullMask 1 box1184 ||| a) eq194
private noncomputable def box1185 : List (Fin 29) := [2,3,10,16,17,24,28]
private noncomputable def box1186 : List (Fin 29) := [5,7,12,15,16,22,24]
private noncomputable def box1187 : List (Fin 29) := [3,7,8,15,18,23,26]
private noncomputable def box1188 : List (Fin 29) := [3,6,12,16,20,22,24]
private noncomputable def box1189 : List (Fin 29) := [2,6,13,16,21,23,24]
private noncomputable def box1190 : List (Fin 29) := [2,5,13,16,19,23,25]
private noncomputable def box1191 : List (Fin 29) := [3,6,10,15,19,23,25]
private noncomputable def box1192 : List (Fin 29) := [1,4,7,14,21,24,28]
private noncomputable def box1193 : List (Fin 29) := [1,5,13,14,16,24,28]
private noncomputable def box1194 : List (Fin 29) := [3,8,11,15,16,24,25]
private noncomputable def box1195 : List (Fin 29) := [3,7,11,14,16,23,26]
private noncomputable def box1196 : List (Fin 29) := [3,5,10,12,17,24,27]
private noncomputable def box1197 : List (Fin 29) := [3,11,12,13,16,23,25]
private noncomputable def box1198 : List (Fin 29) := [1,5,7,13,21,24,28]
private noncomputable def box1199 : List (Fin 29) := [3,4,12,13,17,24,27]
private noncomputable def box1200 : List (Fin 29) := [2,3,11,15,21,23,27]
private noncomputable def box1201 : List (Fin 29) := [3,7,10,15,20,23,24]
private noncomputable def box1202 : List (Fin 29) := [3,7,13,15,18,21,25]
private noncomputable def box1203 : List (Fin 29) := [2,4,6,13,21,24,28]
private noncomputable def box1204 : List (Fin 29) := [2,7,11,13,15,24,27]
private noncomputable def box1205 : List (Fin 29) := [3,5,11,12,15,23,28]
private noncomputable def leaf197 : SignCertificate.Tree 29 := .leaf [(116,box1185),(10295,box604),(1711,box1186),(5626,box13),(1073,box1187),(11600,box1184),(5017,box12),(10092,box1023),(1856,box1188),(1392,box1189),(5104,box1190),(4089,box1191),(2146,box1192),(3335,box1193),(986,box1194),(2291,box1195),(870,box1196),(2494,box1197),(2059,box1198),(1073,box1199),(145,box1200),(1508,box1201),(1595,box1202),(348,box1203),(1885,box1204),(1189,box1205)] [] 19285
private theorem checked197 : leaf197.checkCount tally 6 376740 mask194 pos194 neg196 := by decide +kernel
private theorem ok197 : SignCertificate.Excludes 28 6 pos194 neg196 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf197 thresholdOK eq194 checked197
private noncomputable def box1206 : List (Fin 29) := [1,9,11,14,21,22,25]
private noncomputable def box1207 : List (Fin 29) := [2,6,7,15,19,22,27]
private noncomputable def box1208 : List (Fin 29) := [2,6,7,13,16,23,28]
private noncomputable def box1209 : List (Fin 29) := [2,3,7,13,18,25,28]
private noncomputable def box1210 : List (Fin 29) := [5,6,13,15,19,20,24]
private noncomputable def box1211 : List (Fin 29) := [3,10,13,15,18,19,24]
private noncomputable def box1212 : List (Fin 29) := [3,5,10,14,15,21,28]
private noncomputable def box1213 : List (Fin 29) := [1,3,11,12,19,24,28]
private noncomputable def box1214 : List (Fin 29) := [1,5,8,14,19,24,27]
private noncomputable def box1215 : List (Fin 29) := [1,4,11,13,19,24,27]
private noncomputable def box1216 : List (Fin 29) := [3,7,10,12,16,21,27]
private noncomputable def box1217 : List (Fin 29) := [5,9,12,14,16,21,23]
private noncomputable def box1218 : List (Fin 29) := [5,9,10,12,15,22,25]
private noncomputable def box1219 : List (Fin 29) := [3,5,10,12,16,23,27]
private noncomputable def box1220 : List (Fin 29) := [6,7,11,12,17,21,25]
private noncomputable def box1221 : List (Fin 29) := [6,10,11,14,15,19,25]
private noncomputable def box1222 : List (Fin 29) := [5,7,11,15,17,19,25]
private noncomputable def box1223 : List (Fin 29) := [4,7,10,14,17,21,25]
private noncomputable def box1224 : List (Fin 29) := [1,9,14,15,18,21,25]
private noncomputable def box1225 : List (Fin 29) := [2,5,8,13,18,23,27]
private noncomputable def box1226 : List (Fin 29) := [2,6,9,11,17,24,27]
private noncomputable def leaf198 : SignCertificate.Tree 29 := .leaf [(493,box1206),(29,box1207),(5278,box1208),(522,box1209),(7946,box13),(899,box1210),(1798,box1211),(667,box1212),(3074,box1213),(1943,box1214),(377,box1215),(667,box1216),(783,box1217),(1073,box1218),(2813,box1219),(1131,box1220),(754,box1221),(667,box1222),(1247,box1223),(3654,box1224),(667,box1225),(1450,box1226),(1595,box604)] [] 9541
private theorem checked198 : leaf198.checkCount tally 6 376740 mask196 pos196 neg169 := by decide +kernel
private theorem ok198 : SignCertificate.Excludes 28 6 pos196 neg169 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf198 thresholdOK eq196 checked198
private theorem ok196 : SignCertificate.Excludes 28 6 pos194 neg169 := SignCertificate.splitExcludes box1184 (by decide) ok198 ok197
private theorem ok194 : SignCertificate.Excludes 28 6 pos192 neg169 := SignCertificate.splitExcludes box1168 (by decide) ok196 ok195
private theorem ok192 : SignCertificate.Excludes 28 6 pos190 neg169 := SignCertificate.splitExcludes box1153 (by decide) ok194 ok193
private theorem ok190 : SignCertificate.Excludes 28 6 pos188 neg169 := SignCertificate.splitExcludes box1134 (by decide) ok192 ok191
private theorem ok188 : SignCertificate.Excludes 28 6 pos186 neg169 := SignCertificate.splitExcludes box1117 (by decide) ok190 ok189
private theorem ok186 : SignCertificate.Excludes 28 6 pos184 neg169 := SignCertificate.splitExcludes box1103 (by decide) ok188 ok187
private theorem ok184 : SignCertificate.Excludes 28 6 pos182 neg169 := SignCertificate.splitExcludes box1087 (by decide) ok186 ok185
private theorem ok182 : SignCertificate.Excludes 28 6 pos180 neg169 := SignCertificate.splitExcludes box1078 (by decide) ok184 ok183
private theorem ok180 : SignCertificate.Excludes 28 6 pos178 neg169 := SignCertificate.splitExcludes box1069 (by decide) ok182 ok181
private theorem ok178 : SignCertificate.Excludes 28 6 pos176 neg169 := SignCertificate.splitExcludes box1055 (by decide) ok180 ok179
private theorem ok176 : SignCertificate.Excludes 28 6 pos174 neg169 := SignCertificate.splitExcludes box1047 (by decide) ok178 ok177
private theorem ok174 : SignCertificate.Excludes 28 6 pos172 neg169 := SignCertificate.splitExcludes box1041 (by decide) ok176 ok175
private theorem ok172 : SignCertificate.Excludes 28 6 pos170 neg169 := SignCertificate.splitExcludes box1030 (by decide) ok174 ok173
private theorem ok170 : SignCertificate.Excludes 28 6 pos113 neg169 := SignCertificate.splitExcludes box1024 (by decide) ok172 ok171
private noncomputable def box1227 : List (Fin 29) := [1,4,6,10,15,23,27]
private noncomputable def pos199 := box1227 :: pos169
private noncomputable def neg199 := box1227 :: neg106
private noncomputable def mask199 := fullMask 1 box1227 ||| mask169
private theorem eq199 : fullUnion 1 pos199 = mask199 := congrArg (fun a => fullMask 1 box1227 ||| a) eq169
private noncomputable def box1228 : List (Fin 29) := [3,11,13,17,19,21,24]
private noncomputable def box1229 : List (Fin 29) := [2,8,12,13,19,21,28]
private noncomputable def box1230 : List (Fin 29) := [8,12,13,14,18,19,25]
private noncomputable def box1231 : List (Fin 29) := [3,8,14,16,18,21,25]
private noncomputable def box1232 : List (Fin 29) := [3,8,12,16,19,21,25]
private noncomputable def box1233 : List (Fin 29) := [3,9,13,14,18,22,25]
private noncomputable def leaf200 : SignCertificate.Tree 29 := .leaf [(29,box604),(319,box1227),(58,box1228),(174,box13),(58,box1229),(58,box1230),(58,box1231),(29,box1232),(58,box1233)] [] 203
private theorem checked200 : leaf200.checkCount tally 6 376740 mask169 pos169 neg199 := by decide +kernel
private theorem ok200 : SignCertificate.Excludes 28 6 pos169 neg199 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf200 thresholdOK eq169 checked200
private noncomputable def box1234 : List (Fin 29) := [3,5,7,11,16,19,25]
private noncomputable def pos201 := box1234 :: pos199
private noncomputable def neg201 := box1234 :: neg106
private noncomputable def mask201 : Nat := unionDigits% 29 1 1 seedMask [0,6,12,16,19,20,26] [5,7,10,13,14,16,19] [3,7,10,12,16,19,21] [1,2,6,9,16,21,28] [0,2,12,15,21,24,26] [0,4,9,12,19,22,28] [1,4,6,10,15,23,27] [3,5,7,11,16,19,25]
private theorem cached201 : fullMask 1 box1234 ||| mask199 = mask201 := by decide +kernel
private theorem eq201 : fullUnion 1 pos201 = mask201 := (congrArg (fun a => fullMask 1 box1234 ||| a) eq199).trans cached201
private noncomputable def box1235 : List (Fin 29) := [1,9,12,14,18,23,28]
private noncomputable def box1236 : List (Fin 29) := [6,8,11,14,18,22,24]
private noncomputable def box1237 : List (Fin 29) := [2,6,10,13,18,23,28]
private noncomputable def box1238 : List (Fin 29) := [1,6,11,15,19,24,28]
private noncomputable def box1239 : List (Fin 29) := [4,8,13,15,19,21,24]
private noncomputable def box1240 : List (Fin 29) := [4,10,12,15,17,23,24]
private noncomputable def box1241 : List (Fin 29) := [6,9,13,15,16,23,24]
private noncomputable def box1242 : List (Fin 29) := [6,10,14,15,17,20,24]
private noncomputable def box1243 : List (Fin 29) := [1,6,13,14,21,23,28]
private noncomputable def box1244 : List (Fin 29) := [6,10,12,13,18,22,24]
private noncomputable def leaf202 : SignCertificate.Tree 29 := .leaf [(261,box604),(406,box1234),(145,box1235),(29,box1236),(348,box13),(87,box1237),(29,box1238),(29,box1239),(29,box1240),(58,box1241),(145,box1242),(58,box397),(87,box1243),(29,box1244)] [(58,box14)] 406
private theorem checked202 : leaf202.checkCount tally 6 376740 mask199 pos199 neg201 := by decide +kernel
private theorem ok202 : SignCertificate.Excludes 28 6 pos199 neg201 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf202 thresholdOK eq199 checked202
private noncomputable def box1245 : List (Fin 29) := [4,6,10,14,16,18,21]
private noncomputable def pos203 := box1245 :: pos201
private noncomputable def neg203 := box1245 :: neg106
private noncomputable def mask203 := fullMask 1 box1245 ||| mask201
private theorem eq203 : fullUnion 1 pos203 = mask203 := congrArg (fun a => fullMask 1 box1245 ||| a) eq201
private noncomputable def box1246 : List (Fin 29) := [1,6,11,13,21,24,28]
private noncomputable def box1247 : List (Fin 29) := [3,8,12,16,19,23,24]
private noncomputable def box1248 : List (Fin 29) := [3,8,13,15,19,23,24]
private noncomputable def box1249 : List (Fin 29) := [1,3,13,17,22,25,28]
private noncomputable def box1250 : List (Fin 29) := [3,7,12,13,21,24,25]
private noncomputable def leaf204 : SignCertificate.Tree 29 := .leaf [(58,box1246),(203,box604),(290,box1245),(58,box13),(87,box12),(58,box1247),(29,box1248),(58,box1249),(58,box1250)] [(58,box14)] 203
private theorem checked204 : leaf204.checkCount tally 6 376740 mask201 pos201 neg203 := by decide +kernel
private theorem ok204 : SignCertificate.Excludes 28 6 pos201 neg203 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf204 thresholdOK eq201 checked204
private noncomputable def box1251 : List (Fin 29) := [4,6,8,13,16,19,23]
private noncomputable def pos205 := box1251 :: pos203
private noncomputable def neg205 := box1251 :: neg106
private noncomputable def mask205 := fullMask 1 box1251 ||| mask203
private theorem eq205 : fullUnion 1 pos205 = mask205 := congrArg (fun a => fullMask 1 box1251 ||| a) eq203
private noncomputable def box1252 : List (Fin 29) := [3,9,12,15,18,21,25]
private noncomputable def box1253 : List (Fin 29) := [3,10,11,14,17,24,25]
private noncomputable def box1254 : List (Fin 29) := [1,3,14,18,22,24,28]
private noncomputable def box1255 : List (Fin 29) := [1,7,11,15,20,22,28]
private noncomputable def box1256 : List (Fin 29) := [1,3,13,17,21,25,28]
private noncomputable def leaf206 : SignCertificate.Tree 29 := .leaf [(203,box604),(319,box1251),(87,box1252),(29,box1253),(58,box1254),(58,box12),(29,box1255),(29,box13),(29,box1256)] [] 203
private theorem checked206 : leaf206.checkCount tally 6 376740 mask203 pos203 neg205 := by decide +kernel
private theorem ok206 : SignCertificate.Excludes 28 6 pos203 neg205 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf206 thresholdOK eq203 checked206
private noncomputable def box1257 : List (Fin 29) := [1,3,6,15,18,23,25]
private noncomputable def pos207 := box1257 :: pos205
private noncomputable def neg207 := box1257 :: neg106
private noncomputable def mask207 := fullMask 1 box1257 ||| mask205
private theorem eq207 : fullUnion 1 pos207 = mask207 := congrArg (fun a => fullMask 1 box1257 ||| a) eq205
private noncomputable def box1258 : List (Fin 29) := [2,6,11,13,18,22,28]
private noncomputable def box1259 : List (Fin 29) := [6,10,12,14,17,21,24]
private noncomputable def box1260 : List (Fin 29) := [5,7,9,13,16,21,28]
private noncomputable def box1261 : List (Fin 29) := [4,10,12,14,18,22,24]
private noncomputable def box1262 : List (Fin 29) := [4,5,8,13,17,24,28]
private noncomputable def leaf208 : SignCertificate.Tree 29 := .leaf [(58,box1258),(116,box604),(232,box1257),(87,box1259),(116,box1260),(87,box13),(58,box1261),(58,box901),(29,box1262)] [] 203
private theorem checked208 : leaf208.checkCount tally 6 376740 mask205 pos205 neg207 := by decide +kernel
private theorem ok208 : SignCertificate.Excludes 28 6 pos205 neg207 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf208 thresholdOK eq205 checked208
private noncomputable def box1263 : List (Fin 29) := [3,6,10,13,15,21,24]
private noncomputable def pos209 := box1263 :: pos207
private noncomputable def neg209 := box1263 :: neg106
private noncomputable def mask209 := fullMask 1 box1263 ||| mask207
private theorem eq209 : fullUnion 1 pos209 = mask209 := congrArg (fun a => fullMask 1 box1263 ||| a) eq207
private noncomputable def box1264 : List (Fin 29) := [4,11,14,17,18,19,25]
private noncomputable def box1265 : List (Fin 29) := [5,8,12,15,16,19,27]
private noncomputable def box1266 : List (Fin 29) := [2,5,8,16,19,23,28]
private noncomputable def box1267 : List (Fin 29) := [1,9,12,14,17,23,28]
private noncomputable def box1268 : List (Fin 29) := [1,7,12,14,18,23,28]
private noncomputable def box1269 : List (Fin 29) := [1,8,12,13,19,23,28]
private noncomputable def box1270 : List (Fin 29) := [2,9,12,14,19,23,25]
private noncomputable def box1271 : List (Fin 29) := [5,9,11,12,18,19,28]
private noncomputable def box1272 : List (Fin 29) := [1,5,12,17,19,23,28]
private noncomputable def box1273 : List (Fin 29) := [2,4,11,17,19,22,28]
private noncomputable def box1274 : List (Fin 29) := [2,10,12,16,18,19,28]
private noncomputable def leaf210 : SignCertificate.Tree 29 := .leaf [(435,box604),(29,box1264),(667,box13),(1276,box1263),(58,box1265),(232,box1266),(493,box12),(116,box1267),(261,box1268),(58,box1269),(290,box1270),(174,box1271),(58,box1272),(58,box1273),(58,box1274)] [(58,box635)] 1015
private theorem checked210 : leaf210.checkCount tally 6 376740 mask207 pos207 neg209 := by decide +kernel
private theorem ok210 : SignCertificate.Excludes 28 6 pos207 neg209 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf210 thresholdOK eq207 checked210
private noncomputable def box1275 : List (Fin 29) := [3,9,11,12,14,19,24]
private noncomputable def pos211 := box1275 :: pos209
private noncomputable def neg211 := box1275 :: neg106
private noncomputable def mask211 := fullMask 1 box1275 ||| mask209
private theorem eq211 : fullUnion 1 pos211 = mask211 := congrArg (fun a => fullMask 1 box1275 ||| a) eq209
private noncomputable def box1276 : List (Fin 29) := [2,6,9,15,20,21,28]
private noncomputable def box1277 : List (Fin 29) := [1,6,11,16,20,23,27]
private noncomputable def box1278 : List (Fin 29) := [2,6,12,16,18,21,27]
private noncomputable def box1279 : List (Fin 29) := [2,6,12,15,16,22,28]
private noncomputable def box1280 : List (Fin 29) := [1,5,13,16,18,23,28]
private noncomputable def box1281 : List (Fin 29) := [2,5,9,13,19,23,28]
private noncomputable def box1282 : List (Fin 29) := [4,6,10,16,20,22,25]
private noncomputable def box1283 : List (Fin 29) := [2,6,9,10,21,25,28]
private noncomputable def leaf212 : SignCertificate.Tree 29 := .leaf [(145,box12),(203,box1275),(203,box13),(58,box1082),(29,box1276),(29,box1277),(29,box1278),(29,box1279),(29,box1280),(29,box1281),(29,box1282),(29,box1283)] [] 203
private theorem checked212 : leaf212.checkCount tally 6 376740 mask209 pos209 neg211 := by decide +kernel
private theorem ok212 : SignCertificate.Excludes 28 6 pos209 neg211 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf212 thresholdOK eq209 checked212
private noncomputable def box1284 : List (Fin 29) := [1,2,5,13,14,25,28]
private noncomputable def pos213 := box1284 :: pos211
private noncomputable def neg213 := box1284 :: neg106
private noncomputable def mask213 := fullMask 1 box1284 ||| mask211
private theorem eq213 : fullUnion 1 pos213 = mask213 := congrArg (fun a => fullMask 1 box1284 ||| a) eq211
private noncomputable def box1285 : List (Fin 29) := [5,7,10,15,19,23,24]
private noncomputable def box1286 : List (Fin 29) := [7,8,10,15,19,21,24]
private noncomputable def box1287 : List (Fin 29) := [7,10,12,16,18,19,24]
private noncomputable def box1288 : List (Fin 29) := [6,9,11,16,18,20,24]
private noncomputable def box1289 : List (Fin 29) := [3,9,11,16,19,22,24]
private noncomputable def box1290 : List (Fin 29) := [6,8,12,15,19,21,23]
private noncomputable def box1291 : List (Fin 29) := [3,7,10,13,16,23,27]
private noncomputable def box1292 : List (Fin 29) := [3,7,9,12,17,24,27]
private noncomputable def box1293 : List (Fin 29) := [4,7,9,11,18,23,27]
private noncomputable def box1294 : List (Fin 29) := [7,10,12,14,18,21,23]
private noncomputable def box1295 : List (Fin 29) := [4,6,10,12,17,23,27]
private noncomputable def box1296 : List (Fin 29) := [4,6,10,15,17,21,27]
private noncomputable def box1297 : List (Fin 29) := [3,5,11,16,18,21,27]
private noncomputable def box1298 : List (Fin 29) := [3,6,11,15,17,21,27]
private noncomputable def box1299 : List (Fin 29) := [3,6,9,15,19,21,27]
private noncomputable def leaf214 : SignCertificate.Tree 29 := .leaf [(696,box604),(2639,box1284),(319,box1285),(29,box1286),(1943,box13),(754,box1287),(609,box1288),(696,box1289),(667,box1290),(435,box1291),(232,box1292),(232,box1293),(638,box1294),(348,box1295),(116,box1296),(145,box1297),(261,box1298),(174,box1299)] [] 2639
private theorem checked214 : leaf214.checkCount tally 6 376740 mask211 pos211 neg213 := by decide +kernel
private theorem ok214 : SignCertificate.Excludes 28 6 pos211 neg213 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf214 thresholdOK eq211 checked214
private noncomputable def box1300 : List (Fin 29) := [1,4,8,16,19,22,24]
private noncomputable def pos215 := box1300 :: pos213
private noncomputable def neg215 := box1300 :: neg106
private noncomputable def mask215 := fullMask 1 box1300 ||| mask213
private theorem eq215 : fullUnion 1 pos215 = mask215 := congrArg (fun a => fullMask 1 box1300 ||| a) eq213
private noncomputable def box1301 : List (Fin 29) := [5,6,12,13,15,21,28]
private noncomputable def box1302 : List (Fin 29) := [3,7,11,14,18,23,25]
private noncomputable def box1303 : List (Fin 29) := [3,7,12,15,17,23,25]
private noncomputable def box1304 : List (Fin 29) := [3,6,10,14,18,20,28]
private noncomputable def box1305 : List (Fin 29) := [2,7,10,13,18,21,28]
private noncomputable def box1306 : List (Fin 29) := [3,5,9,15,18,21,28]
private noncomputable def box1307 : List (Fin 29) := [5,6,12,14,17,21,26]
private noncomputable def box1308 : List (Fin 29) := [5,9,11,14,17,20,25]
private noncomputable def box1309 : List (Fin 29) := [5,10,12,14,17,21,24]
private noncomputable def box1310 : List (Fin 29) := [5,10,13,16,17,21,23]
private noncomputable def box1311 : List (Fin 29) := [6,8,10,14,17,21,25]
private noncomputable def box1312 : List (Fin 29) := [7,10,13,14,17,21,23]
private noncomputable def box1313 : List (Fin 29) := [2,6,10,13,18,23,27]
private noncomputable def box1314 : List (Fin 29) := [3,9,10,14,17,19,28]
private noncomputable def box1315 : List (Fin 29) := [3,6,11,13,18,23,26]
private noncomputable def box1316 : List (Fin 29) := [3,6,9,13,17,22,28]
private noncomputable def box1317 : List (Fin 29) := [1,12,13,14,17,21,28]
private noncomputable def leaf216 : SignCertificate.Tree 29 := .leaf [(2407,box604),(3161,box1300),(957,box1301),(841,box12),(638,box1302),(725,box1303),(174,box1304),(725,box1305),(232,box1306),(319,box1307),(667,box1308),(87,box1309),(87,box417),(145,box1310),(290,box1311),(319,box1312),(116,box1313),(87,box1314),(522,box1315),(377,box1316),(87,box1317),(493,box531)] [] 3248
private theorem checked216 : leaf216.checkCount tally 6 376740 mask213 pos213 neg215 := by decide +kernel
private theorem ok216 : SignCertificate.Excludes 28 6 pos213 neg215 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf216 thresholdOK eq213 checked216
private noncomputable def box1318 : List (Fin 29) := [3,6,10,12,19,21,23]
private noncomputable def pos217 := box1318 :: pos215
private noncomputable def neg217 := box1318 :: neg106
private noncomputable def mask217 : Nat := unionDigits% 29 1 1 mask201 [4,6,10,14,16,18,21] [4,6,8,13,16,19,23] [1,3,6,15,18,23,25] [3,6,10,13,15,21,24] [3,9,11,12,14,19,24] [1,2,5,13,14,25,28] [1,4,8,16,19,22,24] [3,6,10,12,19,21,23]
private theorem cached217 : fullMask 1 box1318 ||| mask215 = mask217 := by decide +kernel
private theorem eq217 : fullUnion 1 pos217 = mask217 := (congrArg (fun a => fullMask 1 box1318 ||| a) eq215).trans cached217
private noncomputable def box1319 : List (Fin 29) := [4,9,11,13,16,24,25]
private noncomputable def box1320 : List (Fin 29) := [2,8,12,14,16,24,26]
private noncomputable def box1321 : List (Fin 29) := [2,8,11,14,16,22,27]
private noncomputable def box1322 : List (Fin 29) := [2,9,11,14,16,20,28]
private noncomputable def box1323 : List (Fin 29) := [2,7,12,14,15,22,28]
private noncomputable def box1324 : List (Fin 29) := [2,4,12,14,18,24,27]
private noncomputable def box1325 : List (Fin 29) := [1,9,13,14,18,24,26]
private noncomputable def box1326 : List (Fin 29) := [1,9,11,13,16,24,28]
private noncomputable def box1327 : List (Fin 29) := [2,5,10,13,16,24,28]
private noncomputable def box1328 : List (Fin 29) := [2,6,13,14,17,24,26]
private noncomputable def box1329 : List (Fin 29) := [2,8,13,14,17,19,28]
private noncomputable def leaf218 : SignCertificate.Tree 29 := .leaf [(638,box1318),(493,box13),(551,box12),(58,box1319),(116,box1320),(29,box1321),(203,box1322),(58,box1323),(29,box1324),(29,box1325),(232,box1326),(58,box1327),(58,box1328),(58,box1329)] [(87,box14)] 609
private theorem checked218 : leaf218.checkCount tally 6 376740 mask215 pos215 neg217 := by decide +kernel
private theorem ok218 : SignCertificate.Excludes 28 6 pos215 neg217 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf218 thresholdOK eq215 checked218
private noncomputable def box1330 : List (Fin 29) := [1,7,10,13,16,23,25]
private noncomputable def pos219 := box1330 :: pos217
private noncomputable def neg219 := box1330 :: neg106
private noncomputable def mask219 := fullMask 1 box1330 ||| mask217
private theorem eq219 : fullUnion 1 pos219 = mask219 := congrArg (fun a => fullMask 1 box1330 ||| a) eq217
private noncomputable def box1331 : List (Fin 29) := [3,10,12,15,19,21,24]
private noncomputable def box1332 : List (Fin 29) := [2,5,9,14,18,22,28]
private noncomputable def box1333 : List (Fin 29) := [3,6,9,13,14,24,28]
private noncomputable def box1334 : List (Fin 29) := [3,5,6,14,19,24,28]
private noncomputable def box1335 : List (Fin 29) := [3,5,9,12,18,24,27]
private noncomputable def box1336 : List (Fin 29) := [2,6,11,12,17,24,27]
private noncomputable def box1337 : List (Fin 29) := [2,5,12,15,19,21,27]
private noncomputable def box1338 : List (Fin 29) := [2,8,11,14,17,19,28]
private noncomputable def box1339 : List (Fin 29) := [3,6,12,17,18,19,27]
private noncomputable def box1340 : List (Fin 29) := [4,9,12,15,18,20,24]
private noncomputable def box1341 : List (Fin 29) := [5,6,10,15,18,19,27]
private noncomputable def box1342 : List (Fin 29) := [4,6,11,14,15,20,28]
private noncomputable def box1343 : List (Fin 29) := [3,5,8,14,19,21,28]
private noncomputable def box1344 : List (Fin 29) := [2,6,9,15,17,21,28]
private noncomputable def box1345 : List (Fin 29) := [3,6,8,14,17,21,28]
private noncomputable def leaf220 : SignCertificate.Tree 29 := .leaf [(87,box604),(116,box1331),(406,box1330),(87,box1332),(58,box1333),(58,box1334),(319,box13),(87,box1335),(58,box1336),(87,box1337),(29,box1338),(29,box1339),(29,box1340),(58,box1341),(58,box1342),(29,box1343),(58,box1344),(29,box1345)] [] 406
private theorem checked220 : leaf220.checkCount tally 6 376740 mask217 pos217 neg219 := by decide +kernel
private theorem ok220 : SignCertificate.Excludes 28 6 pos217 neg219 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf220 thresholdOK eq217 checked220
private noncomputable def box1346 : List (Fin 29) := [1,5,12,13,16,19,28]
private noncomputable def pos221 := box1346 :: pos219
private noncomputable def neg221 := box1346 :: neg106
private noncomputable def mask221 := fullMask 1 box1346 ||| mask219
private theorem eq221 : fullUnion 1 pos221 = mask221 := congrArg (fun a => fullMask 1 box1346 ||| a) eq219
private noncomputable def box1347 : List (Fin 29) := [4,7,11,14,19,22,24]
private noncomputable def box1348 : List (Fin 29) := [3,6,9,15,21,23,25]
private noncomputable def box1349 : List (Fin 29) := [2,7,12,14,18,24,25]
private noncomputable def box1350 : List (Fin 29) := [6,9,10,14,17,21,24]
private noncomputable def box1351 : List (Fin 29) := [2,6,8,14,18,21,28]
private noncomputable def box1352 : List (Fin 29) := [2,6,10,11,18,24,27]
private noncomputable def box1353 : List (Fin 29) := [3,5,10,14,18,21,27]
private noncomputable def box1354 : List (Fin 29) := [2,7,13,15,20,23,24]
private noncomputable def box1355 : List (Fin 29) := [2,7,9,15,16,23,27]
private noncomputable def box1356 : List (Fin 29) := [3,7,10,15,16,20,27]
private noncomputable def box1357 : List (Fin 29) := [3,7,10,16,21,23,24]
private noncomputable def box1358 : List (Fin 29) := [3,7,8,14,18,23,26]
private noncomputable def box1359 : List (Fin 29) := [3,7,10,15,19,22,25]
private noncomputable def box1360 : List (Fin 29) := [4,7,11,15,18,20,25]
private noncomputable def box1361 : List (Fin 29) := [4,8,11,15,16,21,25]
private noncomputable def box1362 : List (Fin 29) := [6,10,12,14,16,21,23]
private noncomputable def box1363 : List (Fin 29) := [6,7,11,15,17,21,24]
private noncomputable def leaf222 : SignCertificate.Tree 29 := .leaf [(1073,box604),(261,box1347),(290,box12),(2349,box1346),(1885,box13),(551,box1348),(638,box818),(116,box1349),(667,box1350),(87,box1351),(667,box1352),(145,box1353),(348,box1354),(145,box1355),(116,box1356),(232,box1357),(203,box1358),(551,box1359),(29,box1360),(261,box1361),(58,box1362),(145,box1363)] [(725,box14)] 2436
private theorem checked222 : leaf222.checkCount tally 6 376740 mask219 pos219 neg221 := by decide +kernel
private theorem ok222 : SignCertificate.Excludes 28 6 pos219 neg221 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf222 thresholdOK eq219 checked222
private noncomputable def box1364 : List (Fin 29) := [1,10,13,15,19,23,24]
private noncomputable def box1365 : List (Fin 29) := [3,7,11,14,18,21,25]
private noncomputable def box1366 : List (Fin 29) := [1,5,8,13,19,24,28]
private noncomputable def box1367 : List (Fin 29) := [2,5,9,12,15,24,28]
private noncomputable def box1368 : List (Fin 29) := [6,10,12,14,16,19,23]
private noncomputable def box1369 : List (Fin 29) := [3,6,11,13,16,21,27]
private noncomputable def box1370 : List (Fin 29) := [1,9,13,16,18,22,25]
private noncomputable def box1371 : List (Fin 29) := [1,3,10,13,21,24,28]
private noncomputable def box1372 : List (Fin 29) := [3,8,12,16,18,21,23]
private noncomputable def box1373 : List (Fin 29) := [3,6,9,13,15,21,28]
private noncomputable def box1374 : List (Fin 29) := [3,6,9,10,15,23,28]
private noncomputable def box1375 : List (Fin 29) := [3,5,7,13,16,23,28]
private noncomputable def box1376 : List (Fin 29) := [2,4,10,12,18,24,27]
private noncomputable def box1377 : List (Fin 29) := [2,6,8,13,16,24,27]
private noncomputable def box1378 : List (Fin 29) := [1,4,11,14,19,23,28]
private noncomputable def box1379 : List (Fin 29) := [2,5,12,16,18,23,25]
private noncomputable def box1380 : List (Fin 29) := [3,6,8,10,16,23,28]
private noncomputable def box1381 : List (Fin 29) := [2,6,11,15,19,22,25]
private noncomputable def box1382 : List (Fin 29) := [5,9,12,14,17,19,23]
private noncomputable def box1383 : List (Fin 29) := [4,7,11,14,18,21,24]
private noncomputable def box1384 : List (Fin 29) := [1,9,13,17,18,21,25]
private noncomputable def leaf223 : SignCertificate.Tree 29 := .leaf [(145,box1364),(2146,box13),(638,box1365),(319,box1216),(29,box975),(203,box1366),(696,box1367),(899,box604),(1218,box1368),(87,box1369),(1073,box12),(145,box1370),(841,box1371),(87,box1372),(203,box1373),(174,box1374),(551,box1375),(203,box1376),(464,box1377),(203,box1378),(29,box1379),(145,box1380),(754,box1381),(493,box1382),(464,box1383),(406,box1384)] [] 3045
private theorem checked223 : leaf223.checkCount tally 6 376740 mask221 pos221 neg106 := by decide +kernel
private theorem ok223 : SignCertificate.Excludes 28 6 pos221 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf223 thresholdOK eq221 checked223
private theorem ok221 : SignCertificate.Excludes 28 6 pos219 neg106 := SignCertificate.splitExcludes box1346 (by decide) ok223 ok222
private theorem ok219 : SignCertificate.Excludes 28 6 pos217 neg106 := SignCertificate.splitExcludes box1330 (by decide) ok221 ok220
private theorem ok217 : SignCertificate.Excludes 28 6 pos215 neg106 := SignCertificate.splitExcludes box1318 (by decide) ok219 ok218
private theorem ok215 : SignCertificate.Excludes 28 6 pos213 neg106 := SignCertificate.splitExcludes box1300 (by decide) ok217 ok216
private theorem ok213 : SignCertificate.Excludes 28 6 pos211 neg106 := SignCertificate.splitExcludes box1284 (by decide) ok215 ok214
private theorem ok211 : SignCertificate.Excludes 28 6 pos209 neg106 := SignCertificate.splitExcludes box1275 (by decide) ok213 ok212
private theorem ok209 : SignCertificate.Excludes 28 6 pos207 neg106 := SignCertificate.splitExcludes box1263 (by decide) ok211 ok210
private theorem ok207 : SignCertificate.Excludes 28 6 pos205 neg106 := SignCertificate.splitExcludes box1257 (by decide) ok209 ok208
private theorem ok205 : SignCertificate.Excludes 28 6 pos203 neg106 := SignCertificate.splitExcludes box1251 (by decide) ok207 ok206
private theorem ok203 : SignCertificate.Excludes 28 6 pos201 neg106 := SignCertificate.splitExcludes box1245 (by decide) ok205 ok204
private theorem ok201 : SignCertificate.Excludes 28 6 pos199 neg106 := SignCertificate.splitExcludes box1234 (by decide) ok203 ok202
private theorem ok199 : SignCertificate.Excludes 28 6 pos169 neg106 := SignCertificate.splitExcludes box1227 (by decide) ok201 ok200
private theorem ok169 : SignCertificate.Excludes 28 6 pos113 neg106 := SignCertificate.splitExcludes box1023 (by decide) ok199 ok170
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg106 := SignCertificate.splitExcludes box635 (by decide) ok169 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg106 := SignCertificate.splitExcludes box617 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg106 := SignCertificate.splitExcludes box610 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos0 neg106 := SignCertificate.splitExcludes box605 (by decide) ok109 ok108
private noncomputable def box1385 : List (Fin 29) := [1,3,6,11,14,21,28]
private noncomputable def pos224 := box1385 :: pos106
private noncomputable def neg224 := box1385 :: seedNeg
private noncomputable def mask224 := fullMask 1 box1385 ||| mask106
private theorem eq224 : fullUnion 1 pos224 = mask224 := congrArg (fun a => fullMask 1 box1385 ||| a) eq106
private noncomputable def box1386 : List (Fin 29) := [5,9,12,15,16,23,25]
private noncomputable def box1387 : List (Fin 29) := [2,7,11,13,19,24,27]
private noncomputable def box1388 : List (Fin 29) := [2,9,13,17,19,23,25]
private noncomputable def box1389 : List (Fin 29) := [2,9,10,13,19,24,27]
private noncomputable def box1390 : List (Fin 29) := [4,8,10,13,16,23,27]
private noncomputable def box1391 : List (Fin 29) := [6,9,10,16,19,23,24]
private noncomputable def box1392 : List (Fin 29) := [5,9,12,15,18,22,24]
private noncomputable def box1393 : List (Fin 29) := [5,10,11,15,18,23,24]
private noncomputable def box1394 : List (Fin 29) := [5,10,12,16,17,23,24]
private noncomputable def box1395 : List (Fin 29) := [6,9,12,15,18,20,25]
private noncomputable def box1396 : List (Fin 29) := [4,7,12,16,18,22,25]
private noncomputable def box1397 : List (Fin 29) := [2,9,13,16,19,24,25]
private noncomputable def box1398 : List (Fin 29) := [7,10,13,16,18,20,24]
private noncomputable def box1399 : List (Fin 29) := [4,7,10,13,19,23,26]
private noncomputable def box1400 : List (Fin 29) := [2,8,11,16,19,23,26]
private noncomputable def box1401 : List (Fin 29) := [2,9,12,16,19,22,26]
private noncomputable def leaf225 : SignCertificate.Tree 29 := .leaf [(435,box13),(609,box1385),(87,box1386),(58,box1387),(116,box1388),(290,box12),(145,box1389),(116,box1390),(29,box1391),(58,box1392),(116,box1393),(58,box1394),(58,box1395),(29,box1396),(29,box1397),(116,box1398),(29,box1399),(58,box1400),(87,box1401)] [] 609
private theorem checked225 : leaf225.checkCount tally 6 376740 mask106 pos106 neg224 := by decide +kernel
private theorem ok225 : SignCertificate.Excludes 28 6 pos106 neg224 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf225 thresholdOK eq106 checked225
private theorem ok224 : SignCertificate.Excludes 28 6 pos106 seedNeg := SignCertificate.splitExcludes box1385 (by decide) region4 ok225
private theorem ok106 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box604 (by decide) ok224 ok107
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box14 (by decide) ok106 ok1

theorem region5 : SignCertificate.Excludes 28 6 [[1,9,11,12,14,19,24],[1,4,9,12,17,21,24],[2,3,10,11,13,16,28],[3,6,10,13,14,19,23],[1,6,9,13,16,19,23],[0,5,9,14,19,22,26],[1,5,7,12,14,19,27],[1,2,6,10,16,23,25],[2,6,10,12,15,18,24],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,7,15,18,25,27],[0,4,8,17,20,22,26]] := ok0

end MMSConjecture.N29K7
