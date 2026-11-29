import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00017
import MMSConjecture.Certificates.N29K7.Part00019
import MMSConjecture.Certificates.N29K7.Part00020
import MMSConjecture.Certificates.N29K7.Part00021
import MMSConjecture.Certificates.N29K7.Part00022
import MMSConjecture.Certificates.N29K7.Part00023
import MMSConjecture.Certificates.N29K7.Part00024
import MMSConjecture.Certificates.N29K7.Part00025
import MMSConjecture.Certificates.N29K7.Part00026
import MMSConjecture.Certificates.N29K7.Part00032
import MMSConjecture.Certificates.N29K7.Part00033
import MMSConjecture.Certificates.N29K7.Part00034
import MMSConjecture.Certificates.N29K7.Part00035
import MMSConjecture.Certificates.N29K7.Part00036
import MMSConjecture.Certificates.N29K7.Part00044
import MMSConjecture.Certificates.N29K7.Part00053

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box1 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box2 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box3 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box4 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4]
private noncomputable def seedNeg : List (List (Fin 29)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box5 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def pos0 := box5 :: seedPos
private noncomputable def neg0 := box5 :: seedNeg
private noncomputable def mask0 := fullMask 1 box5 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box5 ||| a) seedEq
private noncomputable def box6 : List (Fin 29) := [2,6,8,12,16,18,23]
private noncomputable def pos1 := box6 :: seedPos
private noncomputable def neg1 := box6 :: neg0
private noncomputable def mask1 := fullMask 1 box6 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box6 ||| a) seedEq
private noncomputable def box7 : List (Fin 29) := [5,8,14,15,19,20,26]
private noncomputable def box8 : List (Fin 29) := [1,9,16,18,20,22,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(377,box5),(29,box7),(406,box6),(29,box8)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box9 : List (Fin 29) := [0,2,9,15,19,23,28]
private noncomputable def pos3 := box9 :: pos1
private noncomputable def neg3 := box9 :: neg0
private noncomputable def mask3 := fullMask 1 box9 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box9 ||| a) eq1
private noncomputable def box10 : List (Fin 29) := [1,5,7,11,16,21,26]
private noncomputable def pos4 := box10 :: pos1
private noncomputable def neg4 := box10 :: neg3
private noncomputable def mask4 := fullMask 1 box10 ||| mask1
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box10 ||| a) eq1
private noncomputable def box11 : List (Fin 29) := [4,9,13,14,18,24,25]
private noncomputable def box12 : List (Fin 29) := [8,10,13,15,19,20,25]
private noncomputable def box13 : List (Fin 29) := [3,11,14,15,18,20,27]
private noncomputable def box14 : List (Fin 29) := [4,10,13,18,20,22,24]
private noncomputable def box15 : List (Fin 29) := [4,6,13,16,20,24,25]
private noncomputable def leaf5 : SignCertificate.Tree 29 := .leaf [(203,box9),(377,box10),(145,box11),(29,box12),(29,box13),(29,box14),(29,box15)] [] 203
private theorem checked5 : leaf5.checkCount tally 6 376740 mask1 pos1 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 28 6 pos1 neg4 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf5 thresholdOK eq1 checked5
private noncomputable def box16 : List (Fin 29) := [4,7,8,12,16,17,22]
private noncomputable def pos6 := box16 :: pos4
private noncomputable def neg6 := box16 :: neg3
private noncomputable def mask6 := fullMask 1 box16 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box16 ||| a) eq4
private noncomputable def box17 : List (Fin 29) := [5,6,14,18,20,22,25]
private noncomputable def box18 : List (Fin 29) := [4,6,11,18,20,22,26]
private noncomputable def box19 : List (Fin 29) := [5,6,12,13,19,25,26]
private noncomputable def leaf7 : SignCertificate.Tree 29 := .leaf [(406,box9),(29,box17),(174,box18),(522,box16),(406,box5),(145,box19)] [] 406
private theorem checked7 : leaf7.checkCount tally 6 376740 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 28 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf7 thresholdOK eq4 checked7
private theorem ok6 : SignCertificate.Excludes 28 6 pos4 neg3 := SignCertificate.splitExcludes box16 (by decide) region17 ok7
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.splitExcludes box10 (by decide) ok6 ok5
private noncomputable def box20 : List (Fin 29) := [1,4,7,9,15,20,26]
private noncomputable def pos9 := box20 :: pos3
private noncomputable def neg9 := box20 :: neg0
private noncomputable def mask9 := fullMask 1 box20 ||| mask3
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box20 ||| a) eq3
private noncomputable def box21 : List (Fin 29) := [2,10,15,17,19,24,25]
private noncomputable def box22 : List (Fin 29) := [8,12,13,18,19,22,23]
private noncomputable def box23 : List (Fin 29) := [4,6,12,16,19,24,25]
private noncomputable def box24 : List (Fin 29) := [5,6,13,18,19,22,25]
private noncomputable def box25 : List (Fin 29) := [3,10,14,15,18,19,28]
private noncomputable def box26 : List (Fin 29) := [3,9,13,15,18,23,25]
private noncomputable def box27 : List (Fin 29) := [12,13,16,17,18,19,25]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(29,box21),(1595,box20),(812,box5),(174,box22),(29,box23),(261,box24),(29,box25),(232,box26),(203,box27)] [] 812
private theorem checked10 : leaf10.checkCount tally 6 376740 mask3 pos3 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos3 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq3 checked10
private noncomputable def box28 : List (Fin 29) := [0,4,12,14,20,24,26]
private noncomputable def pos11 := box28 :: pos9
private noncomputable def neg11 := box28 :: neg0
private noncomputable def mask11 := fullMask 1 box28 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box28 ||| a) eq9
private noncomputable def box29 : List (Fin 29) := [1,5,11,13,16,18,22]
private noncomputable def pos12 := box29 :: pos9
private noncomputable def neg12 := box29 :: neg11
private noncomputable def mask12 := fullMask 1 box29 ||| mask9
private theorem eq12 : fullUnion 1 pos12 = mask12 := congrArg (fun a => fullMask 1 box29 ||| a) eq9
private noncomputable def box30 : List (Fin 29) := [7,8,9,13,19,23,26]
private noncomputable def box31 : List (Fin 29) := [4,8,9,14,20,23,26]
private noncomputable def box32 : List (Fin 29) := [4,7,9,14,19,24,26]
private noncomputable def box33 : List (Fin 29) := [2,6,9,12,21,26,28]
private noncomputable def box34 : List (Fin 29) := [2,6,8,17,19,25,28]
private noncomputable def box35 : List (Fin 29) := [2,6,8,15,19,26,28]
private noncomputable def box36 : List (Fin 29) := [3,7,8,12,19,25,28]
private noncomputable def box37 : List (Fin 29) := [2,6,9,16,20,23,28]
private noncomputable def leaf13 : SignCertificate.Tree 29 := .leaf [(29,box30),(203,box5),(290,box29),(29,box31),(87,box32),(29,box33),(29,box34),(29,box35),(87,box36),(29,box37)] [] 203
private theorem checked13 : leaf13.checkCount tally 6 376740 mask9 pos9 neg12 := by decide +kernel
private theorem ok13 : SignCertificate.Excludes 28 6 pos9 neg12 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf13 thresholdOK eq9 checked13
private noncomputable def box38 : List (Fin 29) := [1,5,8,10,15,18,27]
private noncomputable def pos14 := box38 :: pos12
private noncomputable def neg14 := box38 :: neg11
private noncomputable def mask14 := fullMask 1 box38 ||| mask12
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box38 ||| a) eq12
private noncomputable def box39 : List (Fin 29) := [2,10,12,18,21,23,25]
private noncomputable def box40 : List (Fin 29) := [3,7,14,16,21,22,25]
private noncomputable def box41 : List (Fin 29) := [8,12,15,17,18,22,23]
private noncomputable def box42 : List (Fin 29) := [7,10,13,17,20,22,23]
private noncomputable def box43 : List (Fin 29) := [3,7,11,16,22,23,25]
private noncomputable def box44 : List (Fin 29) := [3,6,13,15,21,22,26]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(29,box39),(406,box28),(783,box38),(116,box40),(29,box41),(29,box42),(261,box43),(29,box44)] [] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask12 pos12 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos12 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq12 checked15
private noncomputable def box45 : List (Fin 29) := [5,6,8,9,13,17,22]
private noncomputable def pos16 := box45 :: pos14
private noncomputable def neg16 := box45 :: neg11
private noncomputable def mask16 := fullMask 1 box45 ||| mask14
private theorem eq16 : fullUnion 1 pos16 = mask16 := congrArg (fun a => fullMask 1 box45 ||| a) eq14
private noncomputable def box46 : List (Fin 29) := [2,10,12,17,19,20,28]
private noncomputable def box47 : List (Fin 29) := [2,7,15,16,19,23,26]
private noncomputable def box48 : List (Fin 29) := [2,4,14,16,19,24,28]
private noncomputable def box49 : List (Fin 29) := [2,6,12,16,17,23,28]
private noncomputable def box50 : List (Fin 29) := [1,10,11,18,19,23,28]
private noncomputable def box51 : List (Fin 29) := [2,7,11,14,19,22,28]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(29,box46),(203,box5),(232,box45),(29,box47),(174,box28),(29,box48),(29,box49),(29,box50),(87,box51)] [] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box52 : List (Fin 29) := [0,5,9,13,18,24,27]
private noncomputable def pos18 := box52 :: pos16
private noncomputable def neg18 := box52 :: neg11
private noncomputable def mask18 := fullMask 1 box52 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box52 ||| a) eq16
private noncomputable def box53 : List (Fin 29) := [0,8,12,16,20,21,25]
private noncomputable def pos20 := box53 :: pos18
private noncomputable def neg20 := box53 :: neg11
private noncomputable def mask20 : Nat := unionDigits% 29 1 1 seedMask [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [1,5,11,13,16,18,22] [1,5,8,10,15,18,27] [5,6,8,9,13,17,22] [0,5,9,13,18,24,27] [0,8,12,16,20,21,25]
private theorem cached20 : fullMask 1 box53 ||| mask18 = mask20 := by decide +kernel
private theorem eq20 : fullUnion 1 pos20 = mask20 := (congrArg (fun a => fullMask 1 box53 ||| a) eq18).trans cached20
private noncomputable def box54 : List (Fin 29) := [1,3,8,13,18,21,23]
private noncomputable def pos21 := box54 :: pos18
private noncomputable def neg21 := box54 :: neg20
private noncomputable def mask21 : Nat := unionDigits% 29 1 1 seedMask [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [1,5,11,13,16,18,22] [1,5,8,10,15,18,27] [5,6,8,9,13,17,22] [0,5,9,13,18,24,27] [1,3,8,13,18,21,23]
private theorem cached21 : fullMask 1 box54 ||| mask18 = mask21 := by decide +kernel
private theorem eq21 : fullUnion 1 pos21 = mask21 := (congrArg (fun a => fullMask 1 box54 ||| a) eq18).trans cached21
private noncomputable def box55 : List (Fin 29) := [3,5,7,13,22,26,28]
private noncomputable def box56 : List (Fin 29) := [6,7,10,13,17,20,28]
private noncomputable def box57 : List (Fin 29) := [5,7,9,11,17,24,28]
private noncomputable def box58 : List (Fin 29) := [4,7,9,12,16,24,28]
private noncomputable def box59 : List (Fin 29) := [4,7,9,11,16,27,28]
private noncomputable def box60 : List (Fin 29) := [2,6,12,16,17,25,27]
private noncomputable def box61 : List (Fin 29) := [2,6,12,15,17,26,27]
private noncomputable def box62 : List (Fin 29) := [2,7,11,15,17,22,28]
private noncomputable def box63 : List (Fin 29) := [2,6,9,15,17,26,28]
private noncomputable def box64 : List (Fin 29) := [7,8,11,15,17,19,27]
private noncomputable def box65 : List (Fin 29) := [6,9,11,14,17,19,27]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(58,box55),(232,box5),(232,box56),(1189,box28),(2378,box54),(261,box57),(87,box58),(522,box59),(116,box60),(87,box61),(174,box62),(87,box63),(87,box64),(377,box65)] [] 1421
private theorem checked22 : leaf22.checkCount tally 6 376740 mask18 pos18 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos18 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq18 checked22
private noncomputable def box66 : List (Fin 29) := [2,5,8,9,13,18,26]
private noncomputable def pos23 := box66 :: pos21
private noncomputable def neg23 := box66 :: neg20
private noncomputable def mask23 := fullMask 1 box66 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box66 ||| a) eq21
private noncomputable def box67 : List (Fin 29) := [4,7,13,16,17,22,25]
private noncomputable def box68 : List (Fin 29) := [1,7,12,15,21,23,28]
private noncomputable def box69 : List (Fin 29) := [1,7,11,17,20,23,28]
private noncomputable def box70 : List (Fin 29) := [1,6,13,17,20,23,28]
private noncomputable def box71 : List (Fin 29) := [3,7,12,16,19,22,25]
private noncomputable def box72 : List (Fin 29) := [4,7,15,16,19,22,24]
private noncomputable def box73 : List (Fin 29) := [4,6,12,16,19,22,25]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(174,box5),(261,box66),(29,box67),(58,box53),(29,box68),(58,box69),(87,box70),(58,box71),(29,box72),(58,box73)] [] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box74 : List (Fin 29) := [1,6,8,11,15,21,25]
private noncomputable def pos25 := box74 :: pos23
private noncomputable def neg25 := box74 :: neg20
private noncomputable def mask25 := fullMask 1 box74 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box74 ||| a) eq23
private noncomputable def box75 : List (Fin 29) := [4,6,9,16,18,22,27]
private noncomputable def box76 : List (Fin 29) := [5,9,13,17,19,22,23]
private noncomputable def box77 : List (Fin 29) := [2,5,10,16,19,23,28]
private noncomputable def box78 : List (Fin 29) := [4,8,10,15,18,19,28]
private noncomputable def box79 : List (Fin 29) := [3,8,13,16,17,19,28]
private noncomputable def box80 : List (Fin 29) := [4,9,15,16,18,19,26]
private noncomputable def box81 : List (Fin 29) := [3,5,10,16,19,23,27]
private noncomputable def box82 : List (Fin 29) := [3,5,13,16,18,22,27]
private noncomputable def box83 : List (Fin 29) := [3,5,9,14,19,23,28]
private noncomputable def box84 : List (Fin 29) := [4,7,12,15,17,19,28]
private noncomputable def box85 : List (Fin 29) := [3,7,10,16,18,20,28]
private noncomputable def leaf26 : SignCertificate.Tree 29 := .leaf [(290,box5),(29,box75),(1943,box74),(174,box76),(493,box77),(928,box28),(58,box78),(87,box79),(29,box80),(87,box81),(348,box82),(116,box83),(174,box84),(290,box85)] [] 1218
private theorem checked26 : leaf26.checkCount tally 6 376740 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf26 thresholdOK eq23 checked26
private noncomputable def box86 : List (Fin 29) := [0,4,7,13,21,25,27]
private noncomputable def pos27 := box86 :: pos25
private noncomputable def neg27 := box86 :: neg20
private noncomputable def mask27 := fullMask 1 box86 ||| mask25
private theorem eq27 : fullUnion 1 pos27 = mask27 := congrArg (fun a => fullMask 1 box86 ||| a) eq25
private noncomputable def box87 : List (Fin 29) := [1,3,5,11,18,23,26]
private noncomputable def pos28 := box87 :: pos25
private noncomputable def neg28 := box87 :: neg27
private noncomputable def mask28 := fullMask 1 box87 ||| mask25
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box87 ||| a) eq25
private noncomputable def box88 : List (Fin 29) := [7,10,14,15,17,20,24]
private noncomputable def box89 : List (Fin 29) := [2,6,10,14,21,22,28]
private noncomputable def box90 : List (Fin 29) := [6,9,10,15,16,19,28]
private noncomputable def box91 : List (Fin 29) := [5,7,9,13,16,22,28]
private noncomputable def box92 : List (Fin 29) := [4,8,9,14,17,22,27]
private noncomputable def box93 : List (Fin 29) := [6,9,10,14,15,22,27]
private noncomputable def box94 : List (Fin 29) := [2,8,11,14,17,22,28]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(145,box88),(29,box89),(667,box87),(145,box90),(29,box91),(319,box53),(87,box86),(58,box92),(87,box93),(116,box94)] [] 406
private theorem checked29 : leaf29.checkCount tally 6 376740 mask25 pos25 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos25 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq25 checked29
private noncomputable def box95 : List (Fin 29) := [2,4,5,7,15,19,28]
private noncomputable def pos30 := box95 :: pos28
private noncomputable def neg30 := box95 :: neg27
private noncomputable def mask30 := fullMask 1 box95 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box95 ||| a) eq28
private noncomputable def box96 : List (Fin 29) := [5,8,10,12,18,23,26]
private noncomputable def box97 : List (Fin 29) := [1,9,16,17,18,24,27]
private noncomputable def box98 : List (Fin 29) := [6,10,13,16,17,18,27]
private noncomputable def box99 : List (Fin 29) := [3,8,11,14,17,23,26]
private noncomputable def box100 : List (Fin 29) := [8,10,11,13,18,23,24]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(261,box95),(145,box5),(290,box53),(58,box96),(29,box97),(29,box98),(58,box99),(29,box100)] [(58,box9)] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box101 : List (Fin 29) := [2,5,9,13,15,18,24]
private noncomputable def pos32 := box101 :: pos30
private noncomputable def neg32 := box101 :: neg27
private noncomputable def mask32 := fullMask 1 box101 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box101 ||| a) eq30
private noncomputable def box102 : List (Fin 29) := [3,5,11,12,21,23,28]
private noncomputable def box103 : List (Fin 29) := [4,6,10,11,19,23,28]
private noncomputable def box104 : List (Fin 29) := [3,6,11,12,19,22,28]
private noncomputable def box105 : List (Fin 29) := [3,7,8,12,22,23,28]
private noncomputable def box106 : List (Fin 29) := [1,8,11,18,20,22,28]
private noncomputable def box107 : List (Fin 29) := [1,7,12,17,22,23,27]
private noncomputable def box108 : List (Fin 29) := [1,7,11,16,20,23,28]
private noncomputable def box109 : List (Fin 29) := [1,6,12,16,21,23,28]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(58,box99),(87,box5),(580,box101),(29,box102),(145,box103),(29,box104),(29,box105),(58,box106),(261,box53),(29,box107),(87,box108),(29,box109),(261,box86)] [] 406
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box110 : List (Fin 29) := [4,7,8,11,15,17,20]
private noncomputable def pos34 := box110 :: pos32
private noncomputable def neg34 := box110 :: neg27
private noncomputable def mask34 := fullMask 1 box110 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box110 ||| a) eq32
private noncomputable def box111 : List (Fin 29) := [2,8,11,15,19,23,26]
private noncomputable def box112 : List (Fin 29) := [2,6,13,17,19,23,26]
private noncomputable def box113 : List (Fin 29) := [2,6,11,13,19,23,28]
private noncomputable def box114 : List (Fin 29) := [1,6,12,16,18,25,28]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(29,box111),(203,box5),(232,box110),(58,box28),(116,box112),(58,box113),(116,box86),(29,box114)] [] 203
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box115 : List (Fin 29) := [2,6,9,15,17,19,22]
private noncomputable def pos36 := box115 :: pos34
private noncomputable def neg36 := box115 :: neg27
private noncomputable def mask36 := fullMask 1 box115 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box115 ||| a) eq34
private noncomputable def box116 : List (Fin 29) := [4,8,10,11,16,24,28]
private noncomputable def box117 : List (Fin 29) := [5,9,11,12,16,24,26]
private noncomputable def box118 : List (Fin 29) := [5,10,11,15,17,18,28]
private noncomputable def box119 : List (Fin 29) := [1,7,11,14,18,26,28]
private noncomputable def box120 : List (Fin 29) := [3,8,10,12,16,23,28]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(58,box5),(290,box115),(29,box116),(203,box86),(29,box117),(116,box28),(29,box118),(29,box119),(58,box120)] [] 203
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box121 : List (Fin 29) := [3,8,9,10,15,17,23]
private noncomputable def pos38 := box121 :: pos36
private noncomputable def neg38 := box121 :: neg27
private noncomputable def mask38 : Nat := unionDigits% 29 1 1 mask21 [2,5,8,9,13,18,26] [1,6,8,11,15,21,25] [1,3,5,11,18,23,26] [2,4,5,7,15,19,28] [2,5,9,13,15,18,24] [4,7,8,11,15,17,20] [2,6,9,15,17,19,22] [3,8,9,10,15,17,23]
private theorem cached38 : fullMask 1 box121 ||| mask36 = mask38 := by decide +kernel
private theorem eq38 : fullUnion 1 pos38 = mask38 := (congrArg (fun a => fullMask 1 box121 ||| a) eq36).trans cached38
private noncomputable def box122 : List (Fin 29) := [1,6,15,16,19,25,27]
private noncomputable def box123 : List (Fin 29) := [2,6,13,15,19,22,27]
private noncomputable def box124 : List (Fin 29) := [2,5,13,16,18,22,28]
private noncomputable def box125 : List (Fin 29) := [2,6,12,16,18,21,28]
private noncomputable def box126 : List (Fin 29) := [2,5,11,16,19,22,28]
private noncomputable def box127 : List (Fin 29) := [5,6,14,15,19,20,26]
private noncomputable def box128 : List (Fin 29) := [1,7,13,16,19,22,28]
private noncomputable def box129 : List (Fin 29) := [2,7,13,16,19,22,26]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(58,box122),(667,box121),(522,box86),(29,box123),(87,box124),(58,box125),(406,box126),(29,box127),(551,box28),(29,box53),(58,box128),(29,box129)] [] 609
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg27 := SignCertificate.splitExcludes box121 (by decide) region20 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg27 := SignCertificate.splitExcludes box115 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg27 := SignCertificate.splitExcludes box110 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg27 := SignCertificate.splitExcludes box101 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg27 := SignCertificate.splitExcludes box95 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos25 neg27 := SignCertificate.splitExcludes box87 (by decide) ok30 ok29
private theorem ok27 : SignCertificate.Excludes 28 6 pos25 neg20 := SignCertificate.splitExcludes box86 (by decide) region21 ok28
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg20 := SignCertificate.splitExcludes box74 (by decide) ok27 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg20 := SignCertificate.splitExcludes box66 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.splitExcludes box54 (by decide) ok23 ok22
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 neg11 := SignCertificate.splitExcludes box53 (by decide) region22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg11 := SignCertificate.splitExcludes box52 (by decide) ok20 region19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg11 := SignCertificate.splitExcludes box45 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos12 neg11 := SignCertificate.splitExcludes box38 (by decide) ok16 ok15
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.splitExcludes box29 (by decide) ok14 ok13
private noncomputable def box130 : List (Fin 29) := [4,6,8,9,12,17,20]
private noncomputable def pos43 := box130 :: pos11
private noncomputable def neg43 := box130 :: neg0
private noncomputable def mask43 := fullMask 1 box130 ||| mask11
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box130 ||| a) eq11
private noncomputable def box131 : List (Fin 29) := [1,7,13,14,19,25,28]
private noncomputable def box132 : List (Fin 29) := [2,10,13,15,18,23,26]
private noncomputable def box133 : List (Fin 29) := [2,7,14,16,19,23,26]
private noncomputable def leaf44 : SignCertificate.Tree 29 := .leaf [(29,box131),(377,box5),(232,box130),(58,box132),(145,box133)] [] 203
private theorem checked44 : leaf44.checkCount tally 6 376740 mask11 pos11 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 28 6 pos11 neg43 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf44 thresholdOK eq11 checked44
private noncomputable def box134 : List (Fin 29) := [1,4,11,15,16,19,22]
private noncomputable def pos45 := box134 :: pos43
private noncomputable def neg45 := box134 :: neg0
private noncomputable def mask45 := fullMask 1 box134 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box134 ||| a) eq43
private noncomputable def box135 : List (Fin 29) := [2,6,7,17,21,25,28]
private noncomputable def box136 : List (Fin 29) := [2,8,9,12,20,24,28]
private noncomputable def box137 : List (Fin 29) := [2,6,8,12,23,26,28]
private noncomputable def box138 : List (Fin 29) := [6,7,9,12,18,21,28]
private noncomputable def box139 : List (Fin 29) := [6,7,9,16,17,23,26]
private noncomputable def box140 : List (Fin 29) := [2,7,9,13,17,26,28]
private noncomputable def box141 : List (Fin 29) := [6,8,9,13,18,23,26]
private noncomputable def box142 : List (Fin 29) := [4,6,8,12,18,25,28]
private noncomputable def box143 : List (Fin 29) := [5,7,9,13,19,24,26]
private noncomputable def box144 : List (Fin 29) := [2,7,8,13,20,25,28]
private noncomputable def leaf46 : SignCertificate.Tree 29 := .leaf [(29,box135),(609,box5),(870,box134),(29,box136),(58,box137),(29,box138),(58,box139),(116,box140),(174,box141),(232,box142),(203,box143),(116,box144)] [] 609
private theorem checked46 : leaf46.checkCount tally 6 376740 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 28 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box145 : List (Fin 29) := [0,7,9,14,18,22,27]
private noncomputable def pos47 := box145 :: pos45
private noncomputable def neg47 := box145 :: neg0
private noncomputable def mask47 := fullMask 1 box145 ||| mask45
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box145 ||| a) eq45
private noncomputable def box146 : List (Fin 29) := [0,5,7,15,17,25,28]
private noncomputable def pos48 := box146 :: pos45
private noncomputable def neg48 := box146 :: neg47
private noncomputable def mask48 := fullMask 1 box146 ||| mask45
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box146 ||| a) eq45
private noncomputable def box147 : List (Fin 29) := [2,4,6,11,17,21,24]
private noncomputable def pos49 := box147 :: pos45
private noncomputable def neg49 := box147 :: neg48
private noncomputable def mask49 := fullMask 1 box147 ||| mask45
private theorem eq49 : fullUnion 1 pos49 = mask49 := congrArg (fun a => fullMask 1 box147 ||| a) eq45
private noncomputable def box148 : List (Fin 29) := [1,7,12,13,20,26,28]
private noncomputable def box149 : List (Fin 29) := [5,11,13,15,16,20,26]
private noncomputable def box150 : List (Fin 29) := [3,11,13,15,19,20,26]
private noncomputable def leaf50 : SignCertificate.Tree 29 := .leaf [(899,box147),(58,box148),(232,box5),(319,box149),(928,box145),(87,box150)] [] 609
private theorem checked50 : leaf50.checkCount tally 6 376740 mask45 pos45 neg49 := by decide +kernel
private theorem ok50 : SignCertificate.Excludes 28 6 pos45 neg49 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf50 thresholdOK eq45 checked50
private noncomputable def box151 : List (Fin 29) := [1,4,6,12,16,23,26]
private noncomputable def pos51 := box151 :: pos49
private noncomputable def neg51 := box151 :: neg48
private noncomputable def mask51 : Nat := unionDigits% 29 1 1 seedMask [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [0,4,12,14,20,24,26] [4,6,8,9,12,17,20] [1,4,11,15,16,19,22] [2,4,6,11,17,21,24] [1,4,6,12,16,23,26]
private theorem cached51 : fullMask 1 box151 ||| mask49 = mask51 := by decide +kernel
private theorem eq51 : fullUnion 1 pos51 = mask51 := (congrArg (fun a => fullMask 1 box151 ||| a) eq49).trans cached51
private noncomputable def box152 : List (Fin 29) := [3,9,12,16,20,21,25]
private noncomputable def box153 : List (Fin 29) := [2,9,12,16,18,20,28]
private noncomputable def box154 : List (Fin 29) := [5,8,13,15,19,20,25]
private noncomputable def box155 : List (Fin 29) := [5,11,13,15,17,20,25]
private noncomputable def box156 : List (Fin 29) := [5,10,14,16,19,20,24]
private noncomputable def leaf52 : SignCertificate.Tree 29 := .leaf [(87,box152),(58,box153),(319,box5),(754,box151),(29,box146),(406,box145),(29,box154),(261,box155),(87,box156)] [(348,box28)] 406
private theorem checked52 : leaf52.checkCount tally 6 376740 mask49 pos49 neg51 := by decide +kernel
private theorem ok52 : SignCertificate.Excludes 28 6 pos49 neg51 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf52 thresholdOK eq49 checked52
private noncomputable def box157 : List (Fin 29) := [1,6,9,12,15,20,25]
private noncomputable def pos53 := box157 :: pos51
private noncomputable def neg53 := box157 :: neg48
private noncomputable def mask53 := fullMask 1 box157 ||| mask51
private theorem eq53 : fullUnion 1 pos53 = mask53 := congrArg (fun a => fullMask 1 box157 ||| a) eq51
private noncomputable def box158 : List (Fin 29) := [2,5,12,14,19,23,28]
private noncomputable def box159 : List (Fin 29) := [3,5,8,16,19,23,28]
private noncomputable def box160 : List (Fin 29) := [4,8,13,17,18,22,24]
private noncomputable def box161 : List (Fin 29) := [3,4,11,16,18,24,28]
private noncomputable def box162 : List (Fin 29) := [4,5,13,18,19,22,26]
private noncomputable def leaf54 : SignCertificate.Tree 29 := .leaf [(145,box5),(377,box157),(29,box158),(145,box159),(58,box145),(29,box160),(29,box161),(29,box162)] [] 203
private theorem checked54 : leaf54.checkCount tally 6 376740 mask51 pos51 neg53 := by decide +kernel
private theorem ok54 : SignCertificate.Excludes 28 6 pos51 neg53 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf54 thresholdOK eq51 checked54
private noncomputable def box163 : List (Fin 29) := [2,4,10,12,16,21,24]
private noncomputable def pos55 := box163 :: pos53
private noncomputable def neg55 := box163 :: neg48
private noncomputable def mask55 := fullMask 1 box163 ||| mask53
private theorem eq55 : fullUnion 1 pos55 = mask55 := congrArg (fun a => fullMask 1 box163 ||| a) eq53
private noncomputable def box164 : List (Fin 29) := [3,8,11,15,18,19,28]
private noncomputable def box165 : List (Fin 29) := [1,12,16,18,20,23,26]
private noncomputable def box166 : List (Fin 29) := [5,6,14,17,19,20,26]
private noncomputable def leaf56 : SignCertificate.Tree 29 := .leaf [(29,box164),(377,box163),(174,box146),(203,box145),(29,box165),(29,box166)] [] 203
private theorem checked56 : leaf56.checkCount tally 6 376740 mask53 pos53 neg55 := by decide +kernel
private theorem ok56 : SignCertificate.Excludes 28 6 pos53 neg55 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf56 thresholdOK eq53 checked56
private noncomputable def box167 : List (Fin 29) := [1,4,5,8,16,19,28]
private noncomputable def pos57 := box167 :: pos55
private noncomputable def neg57 := box167 :: neg48
private noncomputable def mask57 := fullMask 1 box167 ||| mask55
private theorem eq57 : fullUnion 1 pos57 = mask57 := congrArg (fun a => fullMask 1 box167 ||| a) eq55
private noncomputable def box168 : List (Fin 29) := [3,7,11,15,20,24,25]
private noncomputable def box169 : List (Fin 29) := [2,10,12,17,20,23,25]
private noncomputable def box170 : List (Fin 29) := [6,9,11,15,19,21,24]
private noncomputable def box171 : List (Fin 29) := [5,10,12,15,18,21,24]
private noncomputable def box172 : List (Fin 29) := [2,9,13,15,18,23,26]
private noncomputable def box173 : List (Fin 29) := [6,7,12,13,18,21,26]
private noncomputable def box174 : List (Fin 29) := [6,9,12,15,17,20,25]
private noncomputable def box175 : List (Fin 29) := [6,10,11,13,17,22,25]
private noncomputable def box176 : List (Fin 29) := [3,6,13,15,18,23,26]
private noncomputable def box177 : List (Fin 29) := [2,7,12,15,21,23,26]
private noncomputable def box178 : List (Fin 29) := [3,7,11,13,20,23,26]
private noncomputable def box179 : List (Fin 29) := [2,7,11,16,20,24,26]
private noncomputable def box180 : List (Fin 29) := [3,6,12,15,20,22,26]
private noncomputable def box181 : List (Fin 29) := [3,6,12,16,20,24,25]
private noncomputable def box182 : List (Fin 29) := [6,9,12,13,21,22,24]
private noncomputable def box183 : List (Fin 29) := [2,9,13,16,20,23,25]
private noncomputable def leaf58 : SignCertificate.Tree 29 := .leaf [(667,box5),(1218,box167),(551,box145),(116,box168),(406,box169),(116,box170),(29,box171),(435,box172),(145,box173),(58,box174),(464,box175),(58,box176),(232,box177),(58,box178),(116,box179),(174,box180),(145,box181),(29,box182),(29,box183)] [] 1218
private theorem checked58 : leaf58.checkCount tally 6 376740 mask55 pos55 neg57 := by decide +kernel
private theorem ok58 : SignCertificate.Excludes 28 6 pos55 neg57 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf58 thresholdOK eq55 checked58
private noncomputable def box184 : List (Fin 29) := [2,8,9,12,13,19,23]
private noncomputable def pos59 := box184 :: pos57
private noncomputable def neg59 := box184 :: neg48
private noncomputable def mask59 := fullMask 1 box184 ||| mask57
private theorem eq59 : fullUnion 1 pos59 = mask59 := congrArg (fun a => fullMask 1 box184 ||| a) eq57
private noncomputable def box185 : List (Fin 29) := [4,11,13,16,17,20,25]
private noncomputable def box186 : List (Fin 29) := [5,6,13,16,19,20,26]
private noncomputable def box187 : List (Fin 29) := [4,6,12,16,18,21,26]
private noncomputable def box188 : List (Fin 29) := [1,10,11,17,19,22,28]
private noncomputable def box189 : List (Fin 29) := [4,6,11,16,19,21,26]
private noncomputable def leaf60 : SignCertificate.Tree 29 := .leaf [(377,box5),(29,box185),(435,box184),(29,box186),(116,box187),(377,box146),(29,box188),(261,box189),(29,box145)] [] 406
private theorem checked60 : leaf60.checkCount tally 6 376740 mask57 pos57 neg59 := by decide +kernel
private theorem ok60 : SignCertificate.Excludes 28 6 pos57 neg59 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf60 thresholdOK eq57 checked60
private theorem ok59 : SignCertificate.Excludes 28 6 pos57 neg48 := SignCertificate.splitExcludes box184 (by decide) region23 ok60
private theorem ok57 : SignCertificate.Excludes 28 6 pos55 neg48 := SignCertificate.splitExcludes box167 (by decide) ok59 ok58
private theorem ok55 : SignCertificate.Excludes 28 6 pos53 neg48 := SignCertificate.splitExcludes box163 (by decide) ok57 ok56
private theorem ok53 : SignCertificate.Excludes 28 6 pos51 neg48 := SignCertificate.splitExcludes box157 (by decide) ok55 ok54
private theorem ok51 : SignCertificate.Excludes 28 6 pos49 neg48 := SignCertificate.splitExcludes box151 (by decide) ok53 ok52
private theorem ok49 : SignCertificate.Excludes 28 6 pos45 neg48 := SignCertificate.splitExcludes box147 (by decide) ok51 ok50
private noncomputable def box190 : List (Fin 29) := [1,3,7,12,18,23,25]
private noncomputable def pos62 := box190 :: pos48
private noncomputable def neg62 := box190 :: neg47
private noncomputable def mask62 : Nat := unionDigits% 29 1 1 seedMask [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [0,4,12,14,20,24,26] [4,6,8,9,12,17,20] [1,4,11,15,16,19,22] [0,5,7,15,17,25,28] [1,3,7,12,18,23,25]
private theorem cached62 : fullMask 1 box190 ||| mask48 = mask62 := by decide +kernel
private theorem eq62 : fullUnion 1 pos62 = mask62 := (congrArg (fun a => fullMask 1 box190 ||| a) eq48).trans cached62
private noncomputable def box191 : List (Fin 29) := [4,6,13,15,16,20,28]
private noncomputable def box192 : List (Fin 29) := [5,9,10,15,17,20,26]
private noncomputable def box193 : List (Fin 29) := [4,6,10,14,16,21,28]
private noncomputable def box194 : List (Fin 29) := [2,8,11,15,17,21,28]
private noncomputable def box195 : List (Fin 29) := [6,10,13,16,17,20,24]
private noncomputable def box196 : List (Fin 29) := [5,6,11,14,17,22,26]
private noncomputable def box197 : List (Fin 29) := [5,6,13,15,17,21,26]
private noncomputable def box198 : List (Fin 29) := [2,5,10,16,20,22,28]
private noncomputable def box199 : List (Fin 29) := [4,6,10,15,17,20,28]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(58,box5),(319,box190),(29,box191),(29,box192),(145,box145),(58,box193),(58,box194),(29,box195),(29,box196),(29,box197),(29,box198),(29,box199)] [] 203
private theorem checked63 : leaf63.checkCount tally 6 376740 mask48 pos48 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos48 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq48 checked63
private noncomputable def box200 : List (Fin 29) := [1,2,7,11,16,21,28]
private noncomputable def pos64 := box200 :: pos62
private noncomputable def neg64 := box200 :: neg47
private noncomputable def mask64 := fullMask 1 box200 ||| mask62
private theorem eq64 : fullUnion 1 pos64 = mask64 := congrArg (fun a => fullMask 1 box200 ||| a) eq62
private noncomputable def box201 : List (Fin 29) := [5,6,10,13,18,23,26]
private noncomputable def box202 : List (Fin 29) := [4,6,10,15,17,23,26]
private noncomputable def box203 : List (Fin 29) := [5,8,12,15,17,20,25]
private noncomputable def box204 : List (Fin 29) := [3,8,13,15,18,20,26]
private noncomputable def box205 : List (Fin 29) := [4,5,10,17,19,23,26]
private noncomputable def box206 : List (Fin 29) := [5,9,10,13,19,20,26]
private noncomputable def box207 : List (Fin 29) := [4,5,13,17,20,23,25]
private noncomputable def box208 : List (Fin 29) := [5,9,12,16,18,20,24]
private noncomputable def box209 : List (Fin 29) := [3,6,13,15,19,24,25]
private noncomputable def box210 : List (Fin 29) := [4,6,10,13,19,23,26]
private noncomputable def box211 : List (Fin 29) := [4,6,12,18,20,23,24]
private noncomputable def box212 : List (Fin 29) := [4,6,9,13,20,24,26]
private noncomputable def box213 : List (Fin 29) := [3,5,12,15,19,24,26]
private noncomputable def box214 : List (Fin 29) := [3,5,11,17,19,23,26]
private noncomputable def box215 : List (Fin 29) := [4,9,12,15,18,20,25]
private noncomputable def leaf65 : SignCertificate.Tree 29 := .leaf [(2030,box5),(4872,box200),(319,box201),(2842,box145),(406,box202),(1943,box203),(87,box204),(290,box205),(29,box206),(551,box207),(435,box208),(1450,box209),(1798,box210),(261,box211),(638,box212),(58,box213),(1247,box214),(928,box215)] [] 4872
private theorem checked65 : leaf65.checkCount tally 6 376740 mask62 pos62 neg64 := by decide +kernel
private theorem ok65 : SignCertificate.Excludes 28 6 pos62 neg64 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf65 thresholdOK eq62 checked65
private noncomputable def box216 : List (Fin 29) := [2,4,6,13,16,19,26]
private noncomputable def pos66 := box216 :: pos64
private noncomputable def neg66 := box216 :: neg47
private noncomputable def mask66 := fullMask 1 box216 ||| mask64
private theorem eq66 : fullUnion 1 pos66 = mask66 := congrArg (fun a => fullMask 1 box216 ||| a) eq64
private noncomputable def box217 : List (Fin 29) := [3,6,11,17,21,22,25]
private noncomputable def box218 : List (Fin 29) := [5,8,12,15,17,22,24]
private noncomputable def box219 : List (Fin 29) := [5,8,10,12,20,23,25]
private noncomputable def box220 : List (Fin 29) := [5,11,12,16,17,19,25]
private noncomputable def leaf67 : SignCertificate.Tree 29 := .leaf [(29,box217),(203,box216),(174,box5),(232,box145),(29,box218),(116,box219),(58,box220)] [] 203
private theorem checked67 : leaf67.checkCount tally 6 376740 mask64 pos64 neg66 := by decide +kernel
private theorem ok67 : SignCertificate.Excludes 28 6 pos64 neg66 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf67 thresholdOK eq64 checked67
private noncomputable def box221 : List (Fin 29) := [2,6,9,12,15,19,22]
private noncomputable def pos68 := box221 :: pos66
private noncomputable def neg68 := box221 :: neg47
private noncomputable def mask68 := fullMask 1 box221 ||| mask66
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box221 ||| a) eq66
private noncomputable def box222 : List (Fin 29) := [1,7,15,17,18,25,27]
private noncomputable def box223 : List (Fin 29) := [1,5,8,18,24,26,28]
private noncomputable def box224 : List (Fin 29) := [4,5,12,16,17,25,26]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(203,box5),(406,box221),(58,box222),(145,box223),(29,box224)] [] 203
private theorem checked69 : leaf69.checkCount tally 6 376740 mask66 pos66 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos66 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq66 checked69
private noncomputable def box225 : List (Fin 29) := [2,4,10,12,16,20,24]
private noncomputable def pos70 := box225 :: pos68
private noncomputable def neg70 := box225 :: neg47
private noncomputable def mask70 := fullMask 1 box225 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box225 ||| a) eq68
private noncomputable def box226 : List (Fin 29) := [5,7,8,16,19,22,26]
private noncomputable def box227 : List (Fin 29) := [1,6,12,14,19,26,28]
private noncomputable def box228 : List (Fin 29) := [1,6,8,18,23,25,28]
private noncomputable def box229 : List (Fin 29) := [5,6,8,14,22,23,26]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(29,box5),(377,box225),(29,box226),(58,box227),(232,box145),(87,box228),(29,box229)] [] 203
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg47 := SignCertificate.splitExcludes box225 (by decide) region24 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos66 neg47 := SignCertificate.splitExcludes box221 (by decide) ok70 ok69
private theorem ok66 : SignCertificate.Excludes 28 6 pos64 neg47 := SignCertificate.splitExcludes box216 (by decide) ok68 ok67
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg47 := SignCertificate.splitExcludes box200 (by decide) ok66 ok65
private theorem ok62 : SignCertificate.Excludes 28 6 pos48 neg47 := SignCertificate.splitExcludes box190 (by decide) ok64 ok63
private theorem ok48 : SignCertificate.Excludes 28 6 pos45 neg47 := SignCertificate.splitExcludes box146 (by decide) ok62 ok49
private noncomputable def box230 : List (Fin 29) := [1,5,7,15,18,20,23]
private noncomputable def pos73 := box230 :: pos47
private noncomputable def neg73 := box230 :: neg0
private noncomputable def mask73 : Nat := unionDigits% 29 1 1 seedMask [2,6,8,12,16,18,23] [0,2,9,15,19,23,28] [1,4,7,9,15,20,26] [0,4,12,14,20,24,26] [4,6,8,9,12,17,20] [1,4,11,15,16,19,22] [0,7,9,14,18,22,27] [1,5,7,15,18,20,23]
private theorem cached73 : fullMask 1 box230 ||| mask47 = mask73 := by decide +kernel
private theorem eq73 : fullUnion 1 pos73 = mask73 := (congrArg (fun a => fullMask 1 box230 ||| a) eq47).trans cached73
private noncomputable def box231 : List (Fin 29) := [6,7,9,12,16,22,28]
private noncomputable def box232 : List (Fin 29) := [3,8,10,12,17,22,28]
private noncomputable def box233 : List (Fin 29) := [4,9,11,12,17,24,26]
private noncomputable def box234 : List (Fin 29) := [4,9,11,13,16,23,26]
private noncomputable def box235 : List (Fin 29) := [4,9,12,13,18,22,25]
private noncomputable def box236 : List (Fin 29) := [4,9,12,13,17,19,28]
private noncomputable def box237 : List (Fin 29) := [2,6,11,13,17,25,28]
private noncomputable def box238 : List (Fin 29) := [2,7,10,12,17,26,28]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(203,box5),(319,box230),(29,box231),(29,box232),(29,box233),(58,box234),(29,box235),(58,box236),(58,box237),(29,box238)] [] 203
private theorem checked74 : leaf74.checkCount tally 6 376740 mask47 pos47 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos47 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq47 checked74
private noncomputable def box239 : List (Fin 29) := [2,5,8,12,15,18,25]
private noncomputable def pos75 := box239 :: pos73
private noncomputable def neg75 := box239 :: neg0
private noncomputable def mask75 := fullMask 1 box239 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box239 ||| a) eq73
private noncomputable def box240 : List (Fin 29) := [6,8,16,19,20,21,23]
private noncomputable def box241 : List (Fin 29) := [1,10,12,15,21,22,28]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(174,box69),(203,box5),(29,box240),(406,box239),(29,box241)] [] 203
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box242 : List (Fin 29) := [1,4,6,9,15,18,28]
private noncomputable def pos77 := box242 :: pos75
private noncomputable def neg77 := box242 :: neg0
private noncomputable def mask77 := fullMask 1 box242 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box242 ||| a) eq75
private noncomputable def box243 : List (Fin 29) := [5,7,11,13,19,23,25]
private noncomputable def box244 : List (Fin 29) := [7,11,13,17,19,20,23]
private noncomputable def box245 : List (Fin 29) := [2,7,13,16,20,22,26]
private noncomputable def box246 : List (Fin 29) := [5,8,12,13,19,21,25]
private noncomputable def box247 : List (Fin 29) := [5,10,12,15,17,20,25]
private noncomputable def box248 : List (Fin 29) := [2,8,11,16,19,23,26]
private noncomputable def box249 : List (Fin 29) := [5,8,11,15,17,21,25]
private noncomputable def box250 : List (Fin 29) := [2,7,12,15,20,23,26]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(203,box5),(203,box242),(29,box243),(29,box244),(58,box245),(87,box246),(29,box247),(58,box248),(58,box249),(87,box250)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box251 : List (Fin 29) := [0,9,12,18,19,20,25]
private noncomputable def pos79 := box251 :: pos77
private noncomputable def neg79 := box251 :: neg0
private noncomputable def mask79 := fullMask 1 box251 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box251 ||| a) eq77
private noncomputable def box252 : List (Fin 29) := [2,4,6,8,13,23,26]
private noncomputable def pos80 := box252 :: pos77
private noncomputable def neg80 := box252 :: neg79
private noncomputable def mask80 := fullMask 1 box252 ||| mask77
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box252 ||| a) eq77
private noncomputable def box253 : List (Fin 29) := [4,10,12,16,17,22,24]
private noncomputable def box254 : List (Fin 29) := [1,10,12,16,19,22,28]
private noncomputable def box255 : List (Fin 29) := [1,9,11,16,21,22,28]
private noncomputable def box256 : List (Fin 29) := [4,7,11,12,17,22,27]
private noncomputable def box257 : List (Fin 29) := [3,7,11,15,17,20,28]
private noncomputable def box258 : List (Fin 29) := [1,10,14,16,18,22,28]
private noncomputable def box259 : List (Fin 29) := [5,7,12,16,17,21,25]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(116,box5),(261,box252),(145,box251),(29,box253),(58,box254),(29,box255),(29,box256),(58,box257),(58,box258),(58,box259)] [] 203
private theorem checked81 : leaf81.checkCount tally 6 376740 mask77 pos77 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos77 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq77 checked81
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.splitExcludes box252 (by decide) region25 ok81
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg0 := SignCertificate.splitExcludes box251 (by decide) region26 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg0 := SignCertificate.splitExcludes box242 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg0 := SignCertificate.splitExcludes box239 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos47 neg0 := SignCertificate.splitExcludes box230 (by decide) ok75 ok74
private theorem ok47 : SignCertificate.Excludes 28 6 pos45 neg0 := SignCertificate.splitExcludes box145 (by decide) ok73 ok48
private theorem ok45 : SignCertificate.Excludes 28 6 pos43 neg0 := SignCertificate.splitExcludes box134 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 28 6 pos11 neg0 := SignCertificate.splitExcludes box130 (by decide) ok45 ok44
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg0 := SignCertificate.splitExcludes box28 (by decide) ok43 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box20 (by decide) ok11 ok10
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box9 (by decide) ok9 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box6 (by decide) ok3 ok2
private noncomputable def box260 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def pos84 := box260 :: pos0
private noncomputable def neg84 := box260 :: seedNeg
private noncomputable def mask84 := fullMask 1 box260 ||| mask0
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box260 ||| a) eq0
private noncomputable def box261 : List (Fin 29) := [0,12,13,15,18,23,27]
private noncomputable def pos85 := box261 :: pos0
private noncomputable def neg85 := box261 :: neg84
private noncomputable def mask85 := fullMask 1 box261 ||| mask0
private theorem eq85 : fullUnion 1 pos85 = mask85 := congrArg (fun a => fullMask 1 box261 ||| a) eq0
private noncomputable def box262 : List (Fin 29) := [1,8,11,15,21,24,28]
private noncomputable def box263 : List (Fin 29) := [1,11,13,16,21,22,28]
private noncomputable def box264 : List (Fin 29) := [1,6,12,14,22,26,28]
private noncomputable def box265 : List (Fin 29) := [1,6,11,15,21,26,28]
private noncomputable def leaf86 : SignCertificate.Tree 29 := .leaf [(203,box261),(435,box260),(29,box262),(29,box263),(87,box264),(58,box265)] [] 203
private theorem checked86 : leaf86.checkCount tally 6 376740 mask0 pos0 neg85 := by decide +kernel
private theorem ok86 : SignCertificate.Excludes 28 6 pos0 neg85 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf86 thresholdOK eq0 checked86
private noncomputable def box266 : List (Fin 29) := [0,6,12,14,15,26,28]
private noncomputable def pos87 := box266 :: pos85
private noncomputable def neg87 := box266 :: neg84
private noncomputable def mask87 := fullMask 1 box266 ||| mask85
private theorem eq87 : fullUnion 1 pos87 = mask87 := congrArg (fun a => fullMask 1 box266 ||| a) eq85
private noncomputable def box267 : List (Fin 29) := [1,11,13,17,22,23,27]
private noncomputable def box268 : List (Fin 29) := [1,12,17,20,21,22,27]
private noncomputable def box269 : List (Fin 29) := [7,9,15,17,18,21,23]
private noncomputable def leaf88 : SignCertificate.Tree 29 := .leaf [(406,box260),(203,box266),(174,box267),(29,box268),(29,box269)] [] 203
private theorem checked88 : leaf88.checkCount tally 6 376740 mask85 pos85 neg87 := by decide +kernel
private theorem ok88 : SignCertificate.Excludes 28 6 pos85 neg87 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf88 thresholdOK eq85 checked88
private noncomputable def box270 : List (Fin 29) := [0,1,14,21,22,27,28]
private noncomputable def pos89 := box270 :: pos87
private noncomputable def neg89 := box270 :: neg84
private noncomputable def mask89 := fullMask 1 box270 ||| mask87
private theorem eq89 : fullUnion 1 pos89 = mask89 := congrArg (fun a => fullMask 1 box270 ||| a) eq87
private noncomputable def box271 : List (Fin 29) := [9,10,13,15,16,18,26]
private noncomputable def box272 : List (Fin 29) := [8,10,11,16,17,18,26]
private noncomputable def box273 : List (Fin 29) := [6,10,12,15,17,22,23]
private noncomputable def box274 : List (Fin 29) := [6,10,11,13,15,22,25]
private noncomputable def leaf90 : SignCertificate.Tree 29 := .leaf [(203,box270),(435,box260),(29,box271),(29,box272),(29,box273),(116,box274)] [] 203
private theorem checked90 : leaf90.checkCount tally 6 376740 mask87 pos87 neg89 := by decide +kernel
private theorem ok90 : SignCertificate.Excludes 28 6 pos87 neg89 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf90 thresholdOK eq87 checked90
private noncomputable def box275 : List (Fin 29) := [0,5,12,17,21,23,28]
private noncomputable def pos91 := box275 :: pos89
private noncomputable def neg91 := box275 :: neg84
private noncomputable def mask91 := fullMask 1 box275 ||| mask89
private theorem eq91 : fullUnion 1 pos91 = mask91 := congrArg (fun a => fullMask 1 box275 ||| a) eq89
private noncomputable def box276 : List (Fin 29) := [5,8,9,13,15,20,27]
private noncomputable def box277 : List (Fin 29) := [5,6,11,13,15,22,26]
private noncomputable def box278 : List (Fin 29) := [6,8,11,12,14,21,27]
private noncomputable def box279 : List (Fin 29) := [7,9,11,13,14,21,26]
private noncomputable def box280 : List (Fin 29) := [1,11,14,15,18,25,27]
private noncomputable def box281 : List (Fin 29) := [1,11,14,19,21,22,26]
private noncomputable def box282 : List (Fin 29) := [1,8,13,15,21,23,27]
private noncomputable def box283 : List (Fin 29) := [1,10,13,16,21,22,27]
private noncomputable def box284 : List (Fin 29) := [1,7,11,14,22,26,27]
private noncomputable def box285 : List (Fin 29) := [1,10,13,14,20,24,27]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(1015,box275),(87,box276),(1595,box260),(377,box277),(29,box278),(87,box279),(406,box280),(116,box281),(145,box282),(29,box283),(87,box284),(232,box285)] [] 1015
private theorem checked92 : leaf92.checkCount tally 6 376740 mask89 pos89 neg91 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos89 neg91 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq89 checked92
private noncomputable def box286 : List (Fin 29) := [0,5,12,15,22,26,28]
private noncomputable def pos93 := box286 :: pos91
private noncomputable def neg93 := box286 :: neg84
private noncomputable def mask93 := fullMask 1 box286 ||| mask91
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box286 ||| a) eq91
private noncomputable def box287 : List (Fin 29) := [1,12,14,16,18,22,27]
private noncomputable def box288 : List (Fin 29) := [1,9,11,14,22,23,27]
private noncomputable def box289 : List (Fin 29) := [1,9,11,18,21,23,26]
private noncomputable def box290 : List (Fin 29) := [5,8,10,14,18,21,23]
private noncomputable def box291 : List (Fin 29) := [1,10,13,18,20,21,27]
private noncomputable def box292 : List (Fin 29) := [6,9,12,13,14,21,25]
private noncomputable def box293 : List (Fin 29) := [1,6,12,14,21,25,27]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(203,box286),(348,box260),(58,box287),(29,box288),(29,box289),(58,box290),(58,box291),(29,box292),(29,box293)] [] 203
private theorem checked94 : leaf94.checkCount tally 6 376740 mask91 pos91 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos91 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq91 checked94
private noncomputable def box294 : List (Fin 29) := [0,11,13,18,21,23,28]
private noncomputable def pos95 := box294 :: pos93
private noncomputable def neg95 := box294 :: neg84
private noncomputable def mask95 := fullMask 1 box294 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box294 ||| a) eq93
private noncomputable def box295 : List (Fin 29) := [1,6,12,15,22,25,26]
private noncomputable def box296 : List (Fin 29) := [1,6,13,15,21,25,26]
private noncomputable def box297 : List (Fin 29) := [1,8,12,14,17,26,27]
private noncomputable def box298 : List (Fin 29) := [4,6,9,14,15,22,25]
private noncomputable def box299 : List (Fin 29) := [4,6,8,14,15,20,27]
private noncomputable def box300 : List (Fin 29) := [1,6,13,17,19,22,27]
private noncomputable def box301 : List (Fin 29) := [4,5,10,12,15,21,27]
private noncomputable def box302 : List (Fin 29) := [1,6,10,14,20,25,27]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(203,box294),(319,box260),(58,box295),(29,box296),(58,box297),(29,box298),(29,box299),(29,box300),(58,box301),(29,box302)] [] 203
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box303 : List (Fin 29) := [0,11,14,20,22,25,28]
private noncomputable def pos97 := box303 :: pos95
private noncomputable def neg97 := box303 :: neg84
private noncomputable def mask97 : Nat := unionDigits% 29 1 1 seedMask [0,3,10,14,21,24,27] [0,12,13,15,18,23,27] [0,6,12,14,15,26,28] [0,1,14,21,22,27,28] [0,5,12,17,21,23,28] [0,5,12,15,22,26,28] [0,11,13,18,21,23,28] [0,11,14,20,22,25,28]
private theorem cached97 : fullMask 1 box303 ||| mask95 = mask97 := by decide +kernel
private theorem eq97 : fullUnion 1 pos97 = mask97 := (congrArg (fun a => fullMask 1 box303 ||| a) eq95).trans cached97
private noncomputable def box304 : List (Fin 29) := [1,6,10,14,18,23,27]
private noncomputable def box305 : List (Fin 29) := [1,6,12,13,18,23,27]
private noncomputable def box306 : List (Fin 29) := [4,5,12,13,15,18,27]
private noncomputable def box307 : List (Fin 29) := [5,6,9,13,15,18,26]
private noncomputable def box308 : List (Fin 29) := [4,5,8,13,15,21,26]
private noncomputable def box309 : List (Fin 29) := [1,8,12,15,17,23,26]
private noncomputable def box310 : List (Fin 29) := [1,8,11,16,17,21,27]
private noncomputable def box311 : List (Fin 29) := [5,6,10,12,17,21,23]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(203,box303),(290,box260),(58,box304),(87,box305),(29,box306),(29,box307),(58,box308),(29,box309),(29,box310),(29,box311)] [] 203
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box312 : List (Fin 29) := [0,5,18,22,25,26,28]
private noncomputable def pos99 := box312 :: pos97
private noncomputable def neg99 := box312 :: neg84
private noncomputable def mask99 := fullMask 1 box312 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box312 ||| a) eq97
private noncomputable def box313 : List (Fin 29) := [4,8,11,12,13,21,23]
private noncomputable def box314 : List (Fin 29) := [1,8,13,14,15,21,26]
private noncomputable def box315 : List (Fin 29) := [5,8,10,12,15,17,23]
private noncomputable def box316 : List (Fin 29) := [4,7,11,14,15,17,23]
private noncomputable def box317 : List (Fin 29) := [1,6,10,13,17,20,27]
private noncomputable def box318 : List (Fin 29) := [4,6,11,12,15,18,23]
private noncomputable def box319 : List (Fin 29) := [4,10,12,14,15,19,21]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(203,box312),(203,box260),(116,box313),(58,box314),(29,box315),(29,box316),(145,box317),(29,box318),(29,box319)] [] 203
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box320 : List (Fin 29) := [2,5,9,11,14,17,26]
private noncomputable def box321 : List (Fin 29) := [1,5,9,10,18,21,26]
private noncomputable def box322 : List (Fin 29) := [1,5,9,10,16,23,26]
private noncomputable def box323 : List (Fin 29) := [2,7,10,12,13,18,24]
private noncomputable def box324 : List (Fin 29) := [4,5,8,12,13,17,25]
private noncomputable def box325 : List (Fin 29) := [3,6,9,11,13,19,23]
private noncomputable def box326 : List (Fin 29) := [3,4,8,11,13,20,25]
private noncomputable def box327 : List (Fin 29) := [0,15,20,21,26,27,28]
private noncomputable def box328 : List (Fin 29) := [0,15,18,22,26,27,28]
private noncomputable def box329 : List (Fin 29) := [0,14,21,22,25,27,28]
private noncomputable def box330 : List (Fin 29) := [2,4,7,11,17,21,24]
private noncomputable def box331 : List (Fin 29) := [2,4,7,12,16,21,24]
private noncomputable def box332 : List (Fin 29) := [1,4,11,14,17,22,24]
private noncomputable def box333 : List (Fin 29) := [5,8,9,12,15,16,22]
private noncomputable def box334 : List (Fin 29) := [4,7,8,12,15,17,22]
private noncomputable def box335 : List (Fin 29) := [2,6,10,14,15,17,23]
private noncomputable def box336 : List (Fin 29) := [1,6,12,14,17,20,23]
private noncomputable def box337 : List (Fin 29) := [2,6,10,13,16,17,23]
private noncomputable def box338 : List (Fin 29) := [1,6,10,12,15,20,25]
private noncomputable def box339 : List (Fin 29) := [4,8,10,11,14,16,23]
private noncomputable def box340 : List (Fin 29) := [5,6,8,11,13,18,23]
private noncomputable def box341 : List (Fin 29) := [1,5,11,13,15,20,25]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(2494,box320),(15921,box321),(406,box322),(1015,box323),(13746,box324),(10730,box325),(7598,box326),(10904,box327),(21431,box328),(18821,box329),(41441,box260),(3770,box330),(1740,box331),(3190,box332),(1102,box333),(6612,box334),(116,box335),(20648,box336),(580,box337),(6293,box338),(5887,box339),(12789,box340),(4698,box341)] [] 51156
private theorem checked101 : leaf101.checkCount tally 6 376740 mask99 pos99 neg84 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq99 checked101
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg84 := SignCertificate.splitExcludes box312 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg84 := SignCertificate.splitExcludes box303 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg84 := SignCertificate.splitExcludes box294 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos91 neg84 := SignCertificate.splitExcludes box286 (by decide) ok95 ok94
private theorem ok91 : SignCertificate.Excludes 28 6 pos89 neg84 := SignCertificate.splitExcludes box275 (by decide) ok93 ok92
private theorem ok89 : SignCertificate.Excludes 28 6 pos87 neg84 := SignCertificate.splitExcludes box270 (by decide) ok91 ok90
private theorem ok87 : SignCertificate.Excludes 28 6 pos85 neg84 := SignCertificate.splitExcludes box266 (by decide) ok89 ok88
private theorem ok85 : SignCertificate.Excludes 28 6 pos0 neg84 := SignCertificate.splitExcludes box261 (by decide) ok87 ok86
private noncomputable def box342 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def pos102 := box342 :: pos84
private noncomputable def neg102 := box342 :: seedNeg
private noncomputable def mask102 := fullMask 1 box342 ||| mask84
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box342 ||| a) eq84
private noncomputable def box343 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def pos103 := box343 :: pos84
private noncomputable def neg103 := box343 :: neg102
private noncomputable def mask103 := fullMask 1 box343 ||| mask84
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box343 ||| a) eq84
private noncomputable def box344 : List (Fin 29) := [3,6,8,10,13,16,22]
private noncomputable def pos104 := box344 :: pos84
private noncomputable def neg104 := box344 :: neg103
private noncomputable def mask104 := fullMask 1 box344 ||| mask84
private theorem eq104 : fullUnion 1 pos104 = mask104 := congrArg (fun a => fullMask 1 box344 ||| a) eq84
private noncomputable def box345 : List (Fin 29) := [2,5,9,19,23,25,27]
private noncomputable def box346 : List (Fin 29) := [2,7,10,18,22,24,26]
private noncomputable def box347 : List (Fin 29) := [1,7,11,21,22,25,27]
private noncomputable def box348 : List (Fin 29) := [2,9,11,15,19,25,26]
private noncomputable def box349 : List (Fin 29) := [1,7,11,18,24,25,27]
private noncomputable def box350 : List (Fin 29) := [2,7,9,17,20,24,27]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(232,box344),(203,box343),(58,box345),(29,box346),(116,box342),(29,box347),(58,box348),(58,box349),(58,box350)] [] 203
private theorem checked105 : leaf105.checkCount tally 6 376740 mask84 pos84 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos84 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq84 checked105
private noncomputable def box351 : List (Fin 29) := [1,4,10,12,15,19,22]
private noncomputable def pos106 := box351 :: pos104
private noncomputable def neg106 := box351 :: neg103
private noncomputable def mask106 := fullMask 1 box351 ||| mask104
private theorem eq106 : fullUnion 1 pos106 = mask106 := congrArg (fun a => fullMask 1 box351 ||| a) eq104
private noncomputable def box352 : List (Fin 29) := [3,7,8,11,24,25,28]
private noncomputable def box353 : List (Fin 29) := [5,6,9,17,18,25,26]
private noncomputable def box354 : List (Fin 29) := [2,7,9,18,21,23,27]
private noncomputable def box355 : List (Fin 29) := [2,7,9,16,20,24,27]
private noncomputable def box356 : List (Fin 29) := [3,7,9,14,18,24,27]
private noncomputable def box357 : List (Fin 29) := [3,7,9,15,18,23,27]
private noncomputable def box358 : List (Fin 29) := [4,7,9,11,17,25,28]
private noncomputable def box359 : List (Fin 29) := [5,8,9,11,19,26,27]
private noncomputable def box360 : List (Fin 29) := [3,8,9,11,20,24,28]
private noncomputable def box361 : List (Fin 29) := [2,6,9,16,21,25,27]
private noncomputable def box362 : List (Fin 29) := [3,6,8,16,21,24,27]
private noncomputable def box363 : List (Fin 29) := [3,8,9,15,17,24,27]
private noncomputable def box364 : List (Fin 29) := [2,6,8,16,18,26,28]
private noncomputable def leaf107 : SignCertificate.Tree 29 := .leaf [(406,box352),(319,box343),(1450,box351),(29,box353),(696,box342),(174,box354),(116,box355),(261,box356),(29,box357),(29,box358),(87,box359),(58,box360),(87,box361),(116,box362),(145,box363),(203,box364)] [] 1015
private theorem checked107 : leaf107.checkCount tally 6 376740 mask104 pos104 neg106 := by decide +kernel
private theorem ok107 : SignCertificate.Excludes 28 6 pos104 neg106 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf107 thresholdOK eq104 checked107
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 neg103 := SignCertificate.splitExcludes box351 (by decide) region32 ok107
private theorem ok104 : SignCertificate.Excludes 28 6 pos84 neg103 := SignCertificate.splitExcludes box344 (by decide) ok106 ok105
private noncomputable def box365 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def pos109 := box365 :: pos103
private noncomputable def neg109 := box365 :: neg102
private noncomputable def mask109 := fullMask 1 box365 ||| mask103
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box365 ||| a) eq103
private noncomputable def box366 : List (Fin 29) := [1,6,9,13,16,20,24]
private noncomputable def pos110 := box366 :: pos103
private noncomputable def neg110 := box366 :: neg109
private noncomputable def mask110 := fullMask 1 box366 ||| mask103
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box366 ||| a) eq103
private noncomputable def box367 : List (Fin 29) := [3,5,12,15,18,23,27]
private noncomputable def box368 : List (Fin 29) := [4,9,13,15,17,19,27]
private noncomputable def box369 : List (Fin 29) := [4,8,12,14,17,19,28]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(174,box365),(406,box366),(174,box367),(29,box368),(29,box342),(29,box369)] [] 203
private theorem checked111 : leaf111.checkCount tally 6 376740 mask103 pos103 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos103 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq103 checked111
private noncomputable def box370 : List (Fin 29) := [2,6,9,12,15,18,24]
private noncomputable def pos112 := box370 :: pos110
private noncomputable def neg112 := box370 :: neg109
private noncomputable def mask112 := fullMask 1 box370 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box370 ||| a) eq110
private noncomputable def box371 : List (Fin 29) := [5,11,14,16,19,22,23]
private noncomputable def box372 : List (Fin 29) := [1,13,16,17,21,22,27]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box365),(29,box371),(406,box370),(29,box372),(174,box342)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box373 : List (Fin 29) := [1,4,7,10,15,19,27]
private noncomputable def pos114 := box373 :: pos112
private noncomputable def neg114 := box373 :: neg109
private noncomputable def mask114 := fullMask 1 box373 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box373 ||| a) eq112
private noncomputable def box374 : List (Fin 29) := [3,9,11,15,20,22,25]
private noncomputable def box375 : List (Fin 29) := [7,9,12,14,18,22,24]
private noncomputable def box376 : List (Fin 29) := [3,9,13,14,18,23,25]
private noncomputable def box377 : List (Fin 29) := [3,10,12,14,18,23,25]
private noncomputable def box378 : List (Fin 29) := [3,10,14,16,18,21,25]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(406,box373),(87,box374),(29,box375),(203,box342),(58,box376),(29,box377),(29,box378)] [] 203
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box379 : List (Fin 29) := [0,10,12,13,18,21,26]
private noncomputable def pos116 := box379 :: pos114
private noncomputable def neg116 := box379 :: neg109
private noncomputable def mask116 := fullMask 1 box379 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box379 ||| a) eq114
private noncomputable def box380 : List (Fin 29) := [2,4,7,9,16,22,25]
private noncomputable def pos117 := box380 :: pos114
private noncomputable def neg117 := box380 :: neg116
private noncomputable def mask117 := fullMask 1 box380 ||| mask114
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box380 ||| a) eq114
private noncomputable def box381 : List (Fin 29) := [1,8,15,18,19,23,27]
private noncomputable def box382 : List (Fin 29) := [3,6,12,15,19,20,28]
private noncomputable def box383 : List (Fin 29) := [6,9,14,15,19,20,24]
private noncomputable def box384 : List (Fin 29) := [1,6,13,15,20,24,28]
private noncomputable def box385 : List (Fin 29) := [1,6,12,17,19,24,28]
private noncomputable def box386 : List (Fin 29) := [1,5,13,17,20,24,28]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(377,box380),(29,box381),(203,box379),(29,box382),(29,box383),(116,box384),(29,box385),(29,box386)] [] 203
private theorem checked118 : leaf118.checkCount tally 6 376740 mask114 pos114 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos114 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq114 checked118
private noncomputable def box387 : List (Fin 29) := [4,6,7,10,14,15,22]
private noncomputable def pos119 := box387 :: pos117
private noncomputable def neg119 := box387 :: neg116
private noncomputable def mask119 : Nat := unionDigits% 29 1 1 seedMask [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [1,6,9,13,16,20,24] [2,6,9,12,15,18,24] [1,4,7,10,15,19,27] [2,4,7,9,16,22,25] [4,6,7,10,14,15,22]
private theorem cached119 : fullMask 1 box387 ||| mask117 = mask119 := by decide +kernel
private theorem eq119 : fullUnion 1 pos119 = mask119 := (congrArg (fun a => fullMask 1 box387 ||| a) eq117).trans cached119
private noncomputable def box388 : List (Fin 29) := [2,9,15,16,19,23,25]
private noncomputable def box389 : List (Fin 29) := [2,11,12,18,19,23,25]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(203,box365),(232,box387),(174,box342),(29,box379),(145,box388),(58,box389)] [] 203
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box390 : List (Fin 29) := [0,8,12,15,19,23,24]
private noncomputable def pos121 := box390 :: pos119
private noncomputable def neg121 := box390 :: neg116
private noncomputable def mask121 := fullMask 1 box390 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box390 ||| a) eq119
private noncomputable def box391 : List (Fin 29) := [4,5,7,13,16,18,22]
private noncomputable def pos122 := box391 :: pos119
private noncomputable def neg122 := box391 :: neg121
private noncomputable def mask122 := fullMask 1 box391 ||| mask119
private theorem eq122 : fullUnion 1 pos122 = mask122 := congrArg (fun a => fullMask 1 box391 ||| a) eq119
private noncomputable def box392 : List (Fin 29) := [2,9,10,13,21,23,27]
private noncomputable def box393 : List (Fin 29) := [2,6,10,14,19,25,27]
private noncomputable def box394 : List (Fin 29) := [2,6,14,16,17,24,27]
private noncomputable def box395 : List (Fin 29) := [2,6,9,16,19,25,27]
private noncomputable def leaf123 : SignCertificate.Tree 29 := .leaf [(29,box392),(203,box365),(232,box391),(29,box379),(203,box390),(29,box393),(58,box394),(58,box395)] [] 203
private theorem checked123 : leaf123.checkCount tally 6 376740 mask119 pos119 neg122 := by decide +kernel
private theorem ok123 : SignCertificate.Excludes 28 6 pos119 neg122 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf123 thresholdOK eq119 checked123
private noncomputable def box396 : List (Fin 29) := [1,3,6,9,17,23,27]
private noncomputable def pos124 := box396 :: pos122
private noncomputable def neg124 := box396 :: neg121
private noncomputable def mask124 := fullMask 1 box396 ||| mask122
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box396 ||| a) eq122
private noncomputable def box397 : List (Fin 29) := [4,8,10,13,15,22,28]
private noncomputable def box398 : List (Fin 29) := [5,8,10,12,15,22,28]
private noncomputable def box399 : List (Fin 29) := [5,8,14,16,17,20,25]
private noncomputable def box400 : List (Fin 29) := [4,8,13,14,18,21,25]
private noncomputable def box401 : List (Fin 29) := [5,7,11,15,16,22,26]
private noncomputable def box402 : List (Fin 29) := [2,12,14,15,16,21,28]
private noncomputable def box403 : List (Fin 29) := [2,5,15,16,20,21,28]
private noncomputable def box404 : List (Fin 29) := [4,7,11,14,20,22,25]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(899,box396),(29,box397),(29,box398),(232,box390),(435,box379),(174,box399),(29,box400),(174,box401),(29,box402),(116,box403),(116,box124),(261,box404)] [] 609
private theorem checked125 : leaf125.checkCount tally 6 376740 mask122 pos122 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos122 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq122 checked125
private noncomputable def box405 : List (Fin 29) := [2,4,6,11,16,20,27]
private noncomputable def pos126 := box405 :: pos124
private noncomputable def neg126 := box405 :: neg121
private noncomputable def mask126 := fullMask 1 box405 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box405 ||| a) eq124
private noncomputable def box406 : List (Fin 29) := [5,7,9,17,20,22,25]
private noncomputable def box407 : List (Fin 29) := [4,7,10,16,18,23,25]
private noncomputable def box408 : List (Fin 29) := [4,9,10,15,18,22,25]
private noncomputable def box409 : List (Fin 29) := [5,8,10,14,18,22,25]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(116,box365),(290,box405),(87,box379),(203,box390),(29,box406),(58,box407),(29,box408),(29,box409)] [] 203
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box410 : List (Fin 29) := [1,3,5,7,16,24,28]
private noncomputable def pos128 := box410 :: pos126
private noncomputable def neg128 := box410 :: neg121
private noncomputable def mask128 := fullMask 1 box410 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box410 ||| a) eq126
private noncomputable def box411 : List (Fin 29) := [4,6,12,14,17,21,27]
private noncomputable def box412 : List (Fin 29) := [4,8,12,15,19,20,25]
private noncomputable def box413 : List (Fin 29) := [2,6,11,17,19,22,27]
private noncomputable def box414 : List (Fin 29) := [4,8,11,14,18,20,26]
private noncomputable def box415 : List (Fin 29) := [4,10,13,17,19,21,23]
private noncomputable def box416 : List (Fin 29) := [4,6,9,14,19,22,27]
private noncomputable def box417 : List (Fin 29) := [2,9,11,14,18,22,27]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(261,box410),(29,box411),(29,box412),(145,box390),(145,box379),(58,box413),(58,box414),(58,box415),(58,box416),(87,box417)] [(58,box343),(29,box5)] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box418 : List (Fin 29) := [1,4,7,13,16,21,27]
private noncomputable def pos130 := box418 :: pos128
private noncomputable def neg130 := box418 :: neg121
private noncomputable def mask130 := fullMask 1 box418 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box418 ||| a) eq128
private noncomputable def box419 : List (Fin 29) := [2,6,10,16,20,25,26]
private noncomputable def box420 : List (Fin 29) := [5,6,11,15,18,23,25]
private noncomputable def box421 : List (Fin 29) := [6,9,11,14,17,20,25]
private noncomputable def box422 : List (Fin 29) := [3,7,10,18,20,22,25]
private noncomputable def box423 : List (Fin 29) := [3,8,10,14,19,24,25]
private noncomputable def box424 : List (Fin 29) := [3,7,10,15,18,22,26]
private noncomputable def box425 : List (Fin 29) := [3,6,11,14,18,23,26]
private noncomputable def box426 : List (Fin 29) := [3,6,12,16,20,22,25]
private noncomputable def box427 : List (Fin 29) := [3,6,10,17,21,23,25]
private noncomputable def box428 : List (Fin 29) := [3,6,10,14,19,24,26]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(116,box419),(580,box365),(1914,box418),(116,box420),(58,box379),(841,box390),(145,box421),(29,box422),(174,box423),(58,box424),(174,box425),(116,box426),(319,box427),(29,box428)] [(464,box5)] 1015
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box429 : List (Fin 29) := [4,6,7,9,14,17,25]
private noncomputable def pos132 := box429 :: pos130
private noncomputable def neg132 := box429 :: neg121
private noncomputable def mask132 := fullMask 1 box429 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box429 ||| a) eq130
private noncomputable def box430 : List (Fin 29) := [2,5,14,17,19,22,27]
private noncomputable def box431 : List (Fin 29) := [2,5,12,17,21,22,27]
private noncomputable def box432 : List (Fin 29) := [2,5,14,15,18,22,28]
private noncomputable def box433 : List (Fin 29) := [3,5,13,16,19,22,26]
private noncomputable def box434 : List (Fin 29) := [2,13,14,16,21,22,24]
private noncomputable def box435 : List (Fin 29) := [2,5,11,16,20,23,27]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(174,box365),(174,box390),(203,box429),(58,box430),(58,box431),(29,box432),(58,box379),(29,box433),(29,box434),(29,box435)] [] 203
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 neg121 := SignCertificate.splitExcludes box429 (by decide) region33 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 neg121 := SignCertificate.splitExcludes box418 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 neg121 := SignCertificate.splitExcludes box410 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 neg121 := SignCertificate.splitExcludes box405 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos122 neg121 := SignCertificate.splitExcludes box396 (by decide) ok126 ok125
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.splitExcludes box391 (by decide) ok124 ok123
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg116 := SignCertificate.splitExcludes box390 (by decide) region34 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg116 := SignCertificate.splitExcludes box387 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.splitExcludes box380 (by decide) ok119 ok118
private noncomputable def box436 : List (Fin 29) := [1,7,12,14,15,18,21]
private noncomputable def pos136 := box436 :: pos116
private noncomputable def neg136 := box436 :: neg109
private noncomputable def mask136 : Nat := unionDigits% 29 1 1 seedMask [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [1,6,9,13,16,20,24] [2,6,9,12,15,18,24] [1,4,7,10,15,19,27] [0,10,12,13,18,21,26] [1,7,12,14,15,18,21]
private theorem cached136 : fullMask 1 box436 ||| mask116 = mask136 := by decide +kernel
private theorem eq136 : fullUnion 1 pos136 = mask136 := (congrArg (fun a => fullMask 1 box436 ||| a) eq116).trans cached136
private noncomputable def box437 : List (Fin 29) := [4,6,9,18,21,23,25]
private noncomputable def box438 : List (Fin 29) := [4,6,10,15,19,24,25]
private noncomputable def box439 : List (Fin 29) := [2,4,10,17,23,25,27]
private noncomputable def box440 : List (Fin 29) := [4,5,10,13,18,24,27]
private noncomputable def box441 : List (Fin 29) := [4,5,9,13,20,24,27]
private noncomputable def box442 : List (Fin 29) := [2,6,10,12,20,24,28]
private noncomputable def box443 : List (Fin 29) := [4,6,10,12,18,23,27]
private noncomputable def box444 : List (Fin 29) := [2,5,10,13,19,25,28]
private noncomputable def leaf137 : SignCertificate.Tree 29 := .leaf [(232,box365),(319,box436),(29,box437),(116,box438),(29,box439),(29,box440),(29,box441),(29,box442),(116,box342),(29,box443),(29,box444)] [(58,box379),(87,box343)] 203
private theorem checked137 : leaf137.checkCount tally 6 376740 mask116 pos116 neg136 := by decide +kernel
private theorem ok137 : SignCertificate.Excludes 28 6 pos116 neg136 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf137 thresholdOK eq116 checked137
private noncomputable def box445 : List (Fin 29) := [4,6,7,10,12,16,21]
private noncomputable def pos138 := box445 :: pos136
private noncomputable def neg138 := box445 :: neg109
private noncomputable def mask138 := fullMask 1 box445 ||| mask136
private theorem eq138 : fullUnion 1 pos138 = mask138 := congrArg (fun a => fullMask 1 box445 ||| a) eq136
private noncomputable def box446 : List (Fin 29) := [2,9,13,17,19,23,25]
private noncomputable def box447 : List (Fin 29) := [2,10,13,15,19,24,25]
private noncomputable def box448 : List (Fin 29) := [1,12,13,17,18,24,27]
private noncomputable def leaf139 : SignCertificate.Tree 29 := .leaf [(203,box365),(232,box445),(174,box342),(145,box446),(58,box447),(29,box448)] [] 203
private theorem checked139 : leaf139.checkCount tally 6 376740 mask136 pos136 neg138 := by decide +kernel
private theorem ok139 : SignCertificate.Excludes 28 6 pos136 neg138 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf139 thresholdOK eq136 checked139
private noncomputable def box449 : List (Fin 29) := [1,5,10,14,17,21,23]
private noncomputable def pos140 := box449 :: pos138
private noncomputable def neg140 := box449 :: neg109
private noncomputable def mask140 := fullMask 1 box449 ||| mask138
private theorem eq140 : fullUnion 1 pos140 = mask140 := congrArg (fun a => fullMask 1 box449 ||| a) eq138
private noncomputable def box450 : List (Fin 29) := [5,7,9,13,16,23,27]
private noncomputable def box451 : List (Fin 29) := [4,7,9,13,19,23,26]
private noncomputable def box452 : List (Fin 29) := [4,9,12,15,17,19,27]
private noncomputable def box453 : List (Fin 29) := [4,6,9,15,16,24,27]
private noncomputable def box454 : List (Fin 29) := [4,7,12,13,18,24,25]
private noncomputable def leaf141 : SignCertificate.Tree 29 := .leaf [(203,box365),(406,box449),(29,box450),(58,box451),(58,box452),(58,box453),(29,box454)] [] 203
private theorem checked141 : leaf141.checkCount tally 6 376740 mask138 pos138 neg140 := by decide +kernel
private theorem ok141 : SignCertificate.Excludes 28 6 pos138 neg140 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf141 thresholdOK eq138 checked141
private noncomputable def box455 : List (Fin 29) := [0,6,13,18,21,22,24]
private noncomputable def pos142 := box455 :: pos140
private noncomputable def neg142 := box455 :: neg109
private noncomputable def mask142 := fullMask 1 box455 ||| mask140
private theorem eq142 : fullUnion 1 pos142 = mask142 := congrArg (fun a => fullMask 1 box455 ||| a) eq140
private noncomputable def box456 : List (Fin 29) := [2,5,7,10,15,16,27]
private noncomputable def pos143 := box456 :: pos140
private noncomputable def neg143 := box456 :: neg142
private noncomputable def mask143 := fullMask 1 box456 ||| mask140
private theorem eq143 : fullUnion 1 pos143 = mask143 := congrArg (fun a => fullMask 1 box456 ||| a) eq140
private noncomputable def box457 : List (Fin 29) := [4,9,11,13,18,22,25]
private noncomputable def box458 : List (Fin 29) := [4,9,12,16,18,20,25]
private noncomputable def box459 : List (Fin 29) := [4,8,14,17,18,19,26]
private noncomputable def box460 : List (Fin 29) := [3,10,13,14,17,23,25]
private noncomputable def box461 : List (Fin 29) := [4,10,11,15,16,23,25]
private noncomputable def leaf144 : SignCertificate.Tree 29 := .leaf [(174,box365),(232,box456),(87,box457),(29,box458),(232,box455),(29,box459),(29,box460),(29,box461)] [] 203
private theorem checked144 : leaf144.checkCount tally 6 376740 mask140 pos140 neg143 := by decide +kernel
private theorem ok144 : SignCertificate.Excludes 28 6 pos140 neg143 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf144 thresholdOK eq140 checked144
private noncomputable def box462 : List (Fin 29) := [4,7,10,12,14,16,19]
private noncomputable def pos145 := box462 :: pos143
private noncomputable def neg145 := box462 :: neg142
private noncomputable def mask145 := fullMask 1 box462 ||| mask143
private theorem eq145 : fullUnion 1 pos145 = mask145 := congrArg (fun a => fullMask 1 box462 ||| a) eq143
private noncomputable def box463 : List (Fin 29) := [2,4,13,14,24,25,27]
private noncomputable def box464 : List (Fin 29) := [2,5,11,15,21,23,27]
private noncomputable def box465 : List (Fin 29) := [2,5,8,17,21,25,27]
private noncomputable def box466 : List (Fin 29) := [2,9,13,15,17,24,26]
private noncomputable def leaf146 : SignCertificate.Tree 29 := .leaf [(406,box365),(464,box462),(406,box455),(29,box463),(29,box464),(290,box465),(58,box466)] [] 406
private theorem checked146 : leaf146.checkCount tally 6 376740 mask143 pos143 neg145 := by decide +kernel
private theorem ok146 : SignCertificate.Excludes 28 6 pos143 neg145 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf146 thresholdOK eq143 checked146
private theorem ok145 : SignCertificate.Excludes 28 6 pos143 neg142 := SignCertificate.splitExcludes box462 (by decide) region35 ok146
private theorem ok143 : SignCertificate.Excludes 28 6 pos140 neg142 := SignCertificate.splitExcludes box456 (by decide) ok145 ok144
private theorem ok142 : SignCertificate.Excludes 28 6 pos140 neg109 := SignCertificate.splitExcludes box455 (by decide) region36 ok143
private theorem ok140 : SignCertificate.Excludes 28 6 pos138 neg109 := SignCertificate.splitExcludes box449 (by decide) ok142 ok141
private theorem ok138 : SignCertificate.Excludes 28 6 pos136 neg109 := SignCertificate.splitExcludes box445 (by decide) ok140 ok139
private theorem ok136 : SignCertificate.Excludes 28 6 pos116 neg109 := SignCertificate.splitExcludes box436 (by decide) ok138 ok137
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 neg109 := SignCertificate.splitExcludes box379 (by decide) ok136 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 neg109 := SignCertificate.splitExcludes box373 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 neg109 := SignCertificate.splitExcludes box370 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos103 neg109 := SignCertificate.splitExcludes box366 (by decide) ok112 ok111
private noncomputable def box467 : List (Fin 29) := [1,4,8,11,14,19,27]
private noncomputable def pos149 := box467 :: pos109
private noncomputable def neg149 := box467 :: neg102
private noncomputable def mask149 := fullMask 1 box467 ||| mask109
private theorem eq149 : fullUnion 1 pos149 = mask149 := congrArg (fun a => fullMask 1 box467 ||| a) eq109
private noncomputable def box468 : List (Fin 29) := [3,8,14,16,21,22,24]
private noncomputable def box469 : List (Fin 29) := [3,7,14,16,18,22,25]
private noncomputable def box470 : List (Fin 29) := [3,7,10,17,19,24,25]
private noncomputable def box471 : List (Fin 29) := [6,7,9,16,18,24,25]
private noncomputable def leaf150 : SignCertificate.Tree 29 := .leaf [(29,box468),(203,box342),(406,box467),(58,box469),(116,box470),(29,box471)] [] 203
private theorem checked150 : leaf150.checkCount tally 6 376740 mask109 pos109 neg149 := by decide +kernel
private theorem ok150 : SignCertificate.Excludes 28 6 pos109 neg149 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf150 thresholdOK eq109 checked150
private theorem ok149 : SignCertificate.Excludes 28 6 pos109 neg102 := SignCertificate.splitExcludes box467 (by decide) region44 ok150
private theorem ok109 : SignCertificate.Excludes 28 6 pos103 neg102 := SignCertificate.splitExcludes box365 (by decide) ok149 ok110
private theorem ok103 : SignCertificate.Excludes 28 6 pos84 neg102 := SignCertificate.splitExcludes box343 (by decide) ok109 ok104
private theorem ok102 : SignCertificate.Excludes 28 6 pos84 seedNeg := SignCertificate.splitExcludes box342 (by decide) region53 ok103
private theorem ok84 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box260 (by decide) ok102 ok85
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box5 (by decide) ok84 ok1

theorem region54 : SignCertificate.Excludes 28 6 [[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [] := ok0

end MMSConjecture.N29K7
