import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00046
import MMSConjecture.Certificates.N29K7.Part00047
import MMSConjecture.Certificates.N29K7.Part00048

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,3,5,9,11,19,28]
private noncomputable def box1 : List (Fin 29) := [2,5,8,11,14,18,22]
private noncomputable def box2 : List (Fin 29) := [1,5,10,12,14,20,24]
private noncomputable def box3 : List (Fin 29) := [0,5,8,10,20,24,28]
private noncomputable def box4 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def box5 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box6 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box7 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box8 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box9 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box10 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box11 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9,box10,box11]
private noncomputable def box12 : List (Fin 29) := [0,6,12,16,20,24,27]
private noncomputable def seedNeg : List (List (Fin 29)) := [box12]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,5,13,17,21,23,26] [0,5,8,10,20,24,28] [1,5,10,12,14,20,24] [2,5,8,11,14,18,22] [1,3,5,9,11,19,28]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box13 : List (Fin 29) := [0,4,7,11,22,25,28]
private noncomputable def pos0 := box13 :: seedPos
private noncomputable def neg0 := box13 :: seedNeg
private noncomputable def mask0 := fullMask 1 box13 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box13 ||| a) seedEq
private noncomputable def box14 : List (Fin 29) := [1,6,12,13,16,18,23]
private noncomputable def pos1 := box14 :: seedPos
private noncomputable def neg1 := box14 :: neg0
private noncomputable def mask1 := fullMask 1 box14 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box14 ||| a) seedEq
private noncomputable def box15 : List (Fin 29) := [4,5,10,17,19,21,27]
private noncomputable def box16 : List (Fin 29) := [3,8,9,17,20,21,26]
private noncomputable def box17 : List (Fin 29) := [2,8,10,16,20,21,27]
private noncomputable def box18 : List (Fin 29) := [2,8,10,14,20,24,26]
private noncomputable def box19 : List (Fin 29) := [3,7,10,15,19,21,26]
private noncomputable def box20 : List (Fin 29) := [3,5,9,14,19,24,27]
private noncomputable def box21 : List (Fin 29) := [2,5,10,14,20,26,27]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(203,box13),(290,box14),(29,box15),(58,box16),(29,box17),(29,box18),(58,box19),(87,box20),(58,box21)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box22 : List (Fin 29) := [3,6,8,12,13,15,20]
private noncomputable def pos3 := box22 :: pos1
private noncomputable def neg3 := box22 :: neg0
private noncomputable def mask3 := fullMask 1 box22 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box22 ||| a) eq1
private noncomputable def box23 : List (Fin 29) := [2,5,10,18,19,24,27]
private noncomputable def box24 : List (Fin 29) := [2,5,16,18,21,23,26]
private noncomputable def box25 : List (Fin 29) := [1,10,14,16,19,23,27]
private noncomputable def box26 : List (Fin 29) := [1,9,14,17,19,23,27]
private noncomputable def box27 : List (Fin 29) := [1,9,14,17,21,24,26]
private noncomputable def box28 : List (Fin 29) := [2,8,10,17,18,24,26]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(203,box13),(232,box22),(87,box23),(87,box24),(87,box25),(29,box26),(87,box27),(29,box28)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box29 : List (Fin 29) := [2,5,8,14,17,19,21]
private noncomputable def pos5 := box29 :: pos3
private noncomputable def neg5 := box29 :: neg0
private noncomputable def mask5 := fullMask 1 box29 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box29 ||| a) eq3
private noncomputable def box30 : List (Fin 29) := [1,10,12,13,22,26,27]
private noncomputable def box31 : List (Fin 29) := [7,8,12,13,16,20,26]
private noncomputable def box32 : List (Fin 29) := [1,9,13,15,18,26,27]
private noncomputable def box33 : List (Fin 29) := [1,10,13,15,23,25,26]
private noncomputable def box34 : List (Fin 29) := [1,10,13,16,22,24,26]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(203,box13),(406,box29),(87,box30),(29,box31),(58,box32),(58,box12),(29,box33),(29,box34)] [(58,box4)] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box29 (by decide) region46 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box22 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box14 (by decide) ok3 ok2
private noncomputable def box35 : List (Fin 29) := [0,4,11,17,19,25,27]
private noncomputable def pos8 := box35 :: pos0
private noncomputable def neg8 := box35 :: seedNeg
private noncomputable def mask8 := fullMask 1 box35 ||| mask0
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box35 ||| a) eq0
private noncomputable def box36 : List (Fin 29) := [1,4,8,11,15,19,26]
private noncomputable def pos9 := box36 :: pos0
private noncomputable def neg9 := box36 :: neg8
private noncomputable def mask9 := fullMask 1 box36 ||| mask0
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box36 ||| a) eq0
private noncomputable def box37 : List (Fin 29) := [4,10,13,16,18,22,23]
private noncomputable def box38 : List (Fin 29) := [3,6,15,16,18,22,25]
private noncomputable def box39 : List (Fin 29) := [3,9,14,15,18,22,24]
private noncomputable def box40 : List (Fin 29) := [3,7,10,14,20,23,25]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(406,box36),(29,box37),(29,box38),(29,box39),(203,box12),(145,box40)] [] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask0 pos0 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos0 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq0 checked10
private noncomputable def box41 : List (Fin 29) := [2,6,8,10,14,20,23]
private noncomputable def pos11 := box41 :: pos9
private noncomputable def neg11 := box41 :: neg8
private noncomputable def mask11 := fullMask 1 box41 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box41 ||| a) eq9
private noncomputable def box42 : List (Fin 29) := [1,7,12,14,18,26,28]
private noncomputable def box43 : List (Fin 29) := [1,13,16,17,18,21,28]
private noncomputable def box44 : List (Fin 29) := [1,5,11,16,20,26,28]
private noncomputable def box45 : List (Fin 29) := [4,5,12,16,18,22,26]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(29,box42),(290,box35),(406,box41),(29,box43),(58,box44),(29,box45)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box46 : List (Fin 29) := [1,3,7,9,16,22,26]
private noncomputable def pos13 := box46 :: pos11
private noncomputable def neg13 := box46 :: neg8
private noncomputable def mask13 := fullMask 1 box46 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box46 ||| a) eq11
private noncomputable def box47 : List (Fin 29) := [2,8,9,15,19,21,28]
private noncomputable def box48 : List (Fin 29) := [4,10,12,13,19,20,25]
private noncomputable def box49 : List (Fin 29) := [5,10,13,14,19,21,23]
private noncomputable def box50 : List (Fin 29) := [5,10,12,15,18,21,23]
private noncomputable def box51 : List (Fin 29) := [6,8,12,14,15,23,25]
private noncomputable def box52 : List (Fin 29) := [8,9,13,14,15,21,25]
private noncomputable def box53 : List (Fin 29) := [2,6,11,14,19,21,28]
private noncomputable def box54 : List (Fin 29) := [5,9,12,15,17,20,24]
private noncomputable def box55 : List (Fin 29) := [5,8,12,14,15,24,25]
private noncomputable def leaf14 : SignCertificate.Tree 29 := .leaf [(29,box47),(29,box48),(203,box35),(609,box46),(203,box12),(58,box49),(116,box50),(29,box51),(29,box52),(174,box53),(87,box54),(116,box55)] [] 406
private theorem checked14 : leaf14.checkCount tally 6 376740 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 28 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box56 : List (Fin 29) := [0,8,14,16,20,23,24]
private noncomputable def pos15 := box56 :: pos13
private noncomputable def neg15 := box56 :: neg8
private noncomputable def mask15 := fullMask 1 box56 ||| mask13
private theorem eq15 : fullUnion 1 pos15 = mask15 := congrArg (fun a => fullMask 1 box56 ||| a) eq13
private noncomputable def box57 : List (Fin 29) := [3,5,7,10,14,18,22]
private noncomputable def pos16 := box57 :: pos13
private noncomputable def neg16 := box57 :: neg15
private noncomputable def mask16 := fullMask 1 box57 ||| mask13
private theorem eq16 : fullUnion 1 pos16 = mask16 := congrArg (fun a => fullMask 1 box57 ||| a) eq13
private noncomputable def box58 : List (Fin 29) := [1,4,13,16,23,25,28]
private noncomputable def box59 : List (Fin 29) := [2,6,12,14,17,24,27]
private noncomputable def box60 : List (Fin 29) := [1,6,9,16,20,26,28]
private noncomputable def box61 : List (Fin 29) := [2,6,9,12,20,24,28]
private noncomputable def box62 : List (Fin 29) := [2,8,12,13,20,23,26]
private noncomputable def box63 : List (Fin 29) := [2,8,12,13,17,21,28]
private noncomputable def box64 : List (Fin 29) := [2,9,12,15,19,21,26]
private noncomputable def box65 : List (Fin 29) := [1,9,12,14,21,24,27]
private noncomputable def box66 : List (Fin 29) := [1,6,13,15,18,25,28]
private noncomputable def box67 : List (Fin 29) := [2,8,11,13,15,26,28]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(493,box35),(696,box57),(29,box58),(290,box56),(29,box59),(232,box60),(116,box61),(290,box62),(87,box63),(29,box64),(29,box65),(58,box12),(87,box66),(58,box67)] [] 609
private theorem checked17 : leaf17.checkCount tally 6 376740 mask13 pos13 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos13 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq13 checked17
private theorem ok16 : SignCertificate.Excludes 28 6 pos13 neg15 := SignCertificate.splitExcludes box57 (by decide) region47 ok17
private noncomputable def box68 : List (Fin 29) := [3,5,8,10,13,16,23]
private noncomputable def pos19 := box68 :: pos15
private noncomputable def neg19 := box68 :: neg8
private noncomputable def mask19 := fullMask 1 box68 ||| mask15
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box68 ||| a) eq15
private noncomputable def box69 : List (Fin 29) := [2,7,9,14,22,24,26]
private noncomputable def box70 : List (Fin 29) := [2,6,12,16,20,22,26]
private noncomputable def box71 : List (Fin 29) := [2,6,14,15,20,22,26]
private noncomputable def box72 : List (Fin 29) := [1,6,11,14,21,24,28]
private noncomputable def box73 : List (Fin 29) := [2,7,9,15,18,21,28]
private noncomputable def box74 : List (Fin 29) := [1,7,13,15,20,22,28]
private noncomputable def box75 : List (Fin 29) := [1,9,12,14,20,22,28]
private noncomputable def box76 : List (Fin 29) := [1,9,11,18,22,24,26]
private noncomputable def box77 : List (Fin 29) := [1,7,14,19,21,24,26]
private noncomputable def leaf20 : SignCertificate.Tree 29 := .leaf [(174,box35),(232,box68),(29,box69),(58,box70),(29,box71),(58,box72),(87,box73),(29,box74),(29,box75),(29,box12),(29,box76),(58,box77)] [] 203
private theorem checked20 : leaf20.checkCount tally 6 376740 mask15 pos15 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 28 6 pos15 neg19 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf20 thresholdOK eq15 checked20
private noncomputable def box78 : List (Fin 29) := [1,3,10,14,16,21,23]
private noncomputable def pos21 := box78 :: pos19
private noncomputable def neg21 := box78 :: neg8
private noncomputable def mask21 := fullMask 1 box78 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box78 ||| a) eq19
private noncomputable def box79 : List (Fin 29) := [5,6,9,13,19,20,27]
private noncomputable def box80 : List (Fin 29) := [4,6,9,13,17,20,28]
private noncomputable def box81 : List (Fin 29) := [2,7,8,12,20,24,28]
private noncomputable def box82 : List (Fin 29) := [6,7,8,12,15,23,28]
private noncomputable def box83 : List (Fin 29) := [6,7,9,13,16,22,26]
private noncomputable def box84 : List (Fin 29) := [5,8,9,13,15,25,26]
private noncomputable def box85 : List (Fin 29) := [2,6,8,15,20,22,28]
private noncomputable def leaf22 : SignCertificate.Tree 29 := .leaf [(203,box35),(290,box78),(29,box79),(29,box80),(87,box81),(29,box82),(87,box83),(58,box84),(29,box85)] [] 203
private theorem checked22 : leaf22.checkCount tally 6 376740 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 28 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box86 : List (Fin 29) := [1,5,7,13,18,21,24]
private noncomputable def pos23 := box86 :: pos21
private noncomputable def neg23 := box86 :: neg8
private noncomputable def mask23 : Nat := unionDigits% 29 1 1 seedMask [0,4,7,11,22,25,28] [1,4,8,11,15,19,26] [2,6,8,10,14,20,23] [1,3,7,9,16,22,26] [0,8,14,16,20,23,24] [3,5,8,10,13,16,23] [1,3,10,14,16,21,23] [1,5,7,13,18,21,24]
private theorem cached23 : fullMask 1 box86 ||| mask21 = mask23 := by decide +kernel
private theorem eq23 : fullUnion 1 pos23 = mask23 := (congrArg (fun a => fullMask 1 box86 ||| a) eq21).trans cached23
private noncomputable def box87 : List (Fin 29) := [2,7,10,13,16,23,28]
private noncomputable def box88 : List (Fin 29) := [3,9,10,14,16,22,26]
private noncomputable def box89 : List (Fin 29) := [3,8,9,12,15,23,28]
private noncomputable def box90 : List (Fin 29) := [3,6,9,12,16,23,28]
private noncomputable def box91 : List (Fin 29) := [3,10,12,15,16,20,26]
private noncomputable def box92 : List (Fin 29) := [3,6,11,14,16,20,28]
private noncomputable def box93 : List (Fin 29) := [8,10,12,15,16,22,23]
private noncomputable def leaf24 : SignCertificate.Tree 29 := .leaf [(58,box87),(203,box35),(348,box86),(29,box88),(87,box89),(29,box90),(29,box91),(29,box92),(29,box93)] [] 203
private theorem checked24 : leaf24.checkCount tally 6 376740 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 28 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box94 : List (Fin 29) := [0,9,10,13,17,19,28]
private noncomputable def pos25 := box94 :: pos23
private noncomputable def neg25 := box94 :: neg8
private noncomputable def mask25 := fullMask 1 box94 ||| mask23
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box94 ||| a) eq23
private noncomputable def box95 : List (Fin 29) := [1,4,6,9,16,21,27]
private noncomputable def pos26 := box95 :: pos23
private noncomputable def neg26 := box95 :: neg25
private noncomputable def mask26 := fullMask 1 box95 ||| mask23
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box95 ||| a) eq23
private noncomputable def box96 : List (Fin 29) := [3,6,8,15,20,23,26]
private noncomputable def box97 : List (Fin 29) := [3,7,12,15,20,22,24]
private noncomputable def box98 : List (Fin 29) := [3,5,11,14,18,24,26]
private noncomputable def box99 : List (Fin 29) := [2,8,13,18,22,23,24]
private noncomputable def box100 : List (Fin 29) := [2,5,13,14,23,24,26]
private noncomputable def box101 : List (Fin 29) := [2,8,12,15,19,23,25]
private noncomputable def box102 : List (Fin 29) := [4,8,12,13,18,22,24]
private noncomputable def box103 : List (Fin 29) := [5,7,8,15,20,22,25]
private noncomputable def box104 : List (Fin 29) := [5,7,11,13,18,23,24]
private noncomputable def box105 : List (Fin 29) := [2,8,12,14,18,22,26]
private noncomputable def box106 : List (Fin 29) := [2,7,14,17,18,23,25]
private noncomputable def box107 : List (Fin 29) := [3,7,11,14,18,22,25]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(812,box95),(319,box35),(493,box94),(203,box96),(319,box97),(174,box98),(58,box99),(203,box100),(232,box101),(29,box102),(58,box103),(29,box104),(232,box105),(87,box106),(116,box107)] [] 812
private theorem checked27 : leaf27.checkCount tally 6 376740 mask23 pos23 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos23 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq23 checked27
private noncomputable def box108 : List (Fin 29) := [1,6,9,12,15,22,24]
private noncomputable def pos28 := box108 :: pos26
private noncomputable def neg28 := box108 :: neg25
private noncomputable def mask28 := fullMask 1 box108 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box108 ||| a) eq26
private noncomputable def box109 : List (Fin 29) := [3,5,8,16,19,21,28]
private noncomputable def box110 : List (Fin 29) := [3,7,13,14,17,20,26]
private noncomputable def box111 : List (Fin 29) := [3,6,11,14,18,21,26]
private noncomputable def box112 : List (Fin 29) := [3,5,8,14,17,23,28]
private noncomputable def box113 : List (Fin 29) := [4,7,8,13,18,21,27]
private noncomputable def box114 : List (Fin 29) := [2,5,13,17,19,23,26]
private noncomputable def box115 : List (Fin 29) := [2,8,13,14,19,21,26]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(348,box35),(667,box108),(232,box109),(87,box94),(58,box110),(29,box111),(87,box112),(58,box113),(87,box114),(58,box115)] [(29,box56)] 406
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box116 : List (Fin 29) := [1,2,5,8,23,25,27]
private noncomputable def pos30 := box116 :: pos28
private noncomputable def neg30 := box116 :: neg25
private noncomputable def mask30 := fullMask 1 box116 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box116 ||| a) eq28
private noncomputable def box117 : List (Fin 29) := [4,7,12,16,19,20,24]
private noncomputable def box118 : List (Fin 29) := [4,7,11,15,16,21,25]
private noncomputable def box119 : List (Fin 29) := [3,8,11,16,18,22,24]
private noncomputable def box120 : List (Fin 29) := [3,7,12,15,19,22,24]
private noncomputable def box121 : List (Fin 29) := [5,13,15,16,18,20,22]
private noncomputable def box122 : List (Fin 29) := [4,7,13,14,17,22,24]
private noncomputable def box123 : List (Fin 29) := [4,6,12,15,19,22,24]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(203,box116),(203,box94),(29,box117),(87,box118),(116,box111),(29,box119),(58,box120),(29,box121),(29,box122),(58,box123)] [] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box124 : List (Fin 29) := [1,3,7,14,20,22,26]
private noncomputable def pos32 := box124 :: pos30
private noncomputable def neg32 := box124 :: neg25
private noncomputable def mask32 := fullMask 1 box124 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box124 ||| a) eq30
private noncomputable def box125 : List (Fin 29) := [4,6,11,15,16,23,25]
private noncomputable def box126 : List (Fin 29) := [4,8,11,12,18,21,25]
private noncomputable def box127 : List (Fin 29) := [5,6,11,16,19,21,24]
private noncomputable def box128 : List (Fin 29) := [5,6,10,16,18,23,24]
private noncomputable def box129 : List (Fin 29) := [2,6,8,16,18,25,27]
private noncomputable def box130 : List (Fin 29) := [5,8,11,12,18,23,24]
private noncomputable def box131 : List (Fin 29) := [2,5,12,15,17,24,27]
private noncomputable def box132 : List (Fin 29) := [3,5,12,16,18,24,25]
private noncomputable def box133 : List (Fin 29) := [5,6,10,13,18,22,25]
private noncomputable def box134 : List (Fin 29) := [2,5,9,13,18,24,28]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(29,box35),(522,box94),(899,box124),(203,box125),(203,box126),(58,box127),(58,box128),(58,box129),(58,box130),(174,box131),(145,box12),(29,box132),(87,box133),(87,box134)] [(87,box4)] 609
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box135 : List (Fin 29) := [3,6,7,10,15,18,22]
private noncomputable def pos34 := box135 :: pos32
private noncomputable def neg34 := box135 :: neg25
private noncomputable def mask34 := fullMask 1 box135 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box135 ||| a) eq32
private noncomputable def box136 : List (Fin 29) := [1,4,13,16,19,26,28]
private noncomputable def box137 : List (Fin 29) := [1,5,12,16,21,23,28]
private noncomputable def box138 : List (Fin 29) := [1,5,13,14,22,24,28]
private noncomputable def box139 : List (Fin 29) := [2,5,9,14,20,24,27]
private noncomputable def box140 : List (Fin 29) := [1,9,13,15,21,24,26]
private noncomputable def box141 : List (Fin 29) := [2,8,9,13,21,24,26]
private noncomputable def box142 : List (Fin 29) := [2,5,12,14,20,25,26]
private noncomputable def box143 : List (Fin 29) := [2,8,12,14,19,21,26]
private noncomputable def box144 : List (Fin 29) := [2,8,11,14,19,24,25]
private noncomputable def box145 : List (Fin 29) := [2,8,12,14,16,24,26]
private noncomputable def box146 : List (Fin 29) := [2,8,9,14,21,23,26]
private noncomputable def box147 : List (Fin 29) := [2,5,8,14,20,23,28]
private noncomputable def box148 : List (Fin 29) := [1,9,14,17,20,23,26]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(29,box136),(667,box35),(928,box135),(377,box137),(145,box138),(145,box139),(116,box140),(232,box141),(203,box94),(87,box142),(58,box143),(29,box144),(174,box145),(29,box146),(58,box147),(87,box148)] [] 812
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box149 : List (Fin 29) := [2,4,5,8,12,23,27]
private noncomputable def pos36 := box149 :: pos34
private noncomputable def neg36 := box149 :: neg25
private noncomputable def mask36 := fullMask 1 box149 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box149 ||| a) eq34
private noncomputable def box150 : List (Fin 29) := [1,6,14,18,21,25,26]
private noncomputable def box151 : List (Fin 29) := [1,6,15,19,21,24,26]
private noncomputable def box152 : List (Fin 29) := [1,9,14,18,21,22,26]
private noncomputable def box153 : List (Fin 29) := [1,10,14,18,20,22,26]
private noncomputable def box154 : List (Fin 29) := [3,7,13,16,17,20,25]
private noncomputable def box155 : List (Fin 29) := [3,7,11,16,18,22,24]
private noncomputable def box156 : List (Fin 29) := [3,7,12,15,18,22,24]
private noncomputable def box157 : List (Fin 29) := [5,7,11,14,15,22,25]
private noncomputable def box158 : List (Fin 29) := [1,7,12,16,22,25,26]
private noncomputable def box159 : List (Fin 29) := [3,6,12,13,21,22,25]
private noncomputable def box160 : List (Fin 29) := [3,6,15,16,19,20,25]
private noncomputable def box161 : List (Fin 29) := [3,9,11,15,16,21,25]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(58,box150),(232,box151),(406,box149),(29,box152),(29,box153),(406,box94),(87,box154),(174,box155),(29,box156),(58,box157),(58,box158),(29,box159),(29,box160),(58,box161)] [] 406
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box162 : List (Fin 29) := [2,5,9,13,15,20,23]
private noncomputable def pos38 := box162 :: pos36
private noncomputable def neg38 := box162 :: neg25
private noncomputable def mask38 := fullMask 1 box162 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box162 ||| a) eq36
private noncomputable def box163 : List (Fin 29) := [1,7,8,15,19,26,28]
private noncomputable def box164 : List (Fin 29) := [1,6,10,16,18,24,28]
private noncomputable def box165 : List (Fin 29) := [1,8,11,12,18,26,28]
private noncomputable def box166 : List (Fin 29) := [1,8,10,12,20,25,28]
private noncomputable def box167 : List (Fin 29) := [4,7,8,12,21,22,26]
private noncomputable def box168 : List (Fin 29) := [1,7,12,17,22,24,26]
private noncomputable def box169 : List (Fin 29) := [1,7,12,16,18,22,28]
private noncomputable def box170 : List (Fin 29) := [1,6,8,18,21,24,28]
private noncomputable def box171 : List (Fin 29) := [3,7,8,13,19,24,26]
private noncomputable def box172 : List (Fin 29) := [3,7,10,12,18,22,26]
private noncomputable def box173 : List (Fin 29) := [3,7,8,14,17,22,27]
private noncomputable def box174 : List (Fin 29) := [3,6,8,14,18,25,26]
private noncomputable def box175 : List (Fin 29) := [1,6,8,14,22,26,28]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box163),(29,box164),(348,box35),(609,box162),(58,box165),(29,box166),(58,box167),(29,box168),(29,box94),(116,box169),(58,box170),(29,box12),(58,box171),(87,box172),(29,box173),(29,box174),(58,box175)] [] 406
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box176 : List (Fin 29) := [1,2,5,15,17,20,28]
private noncomputable def pos40 := box176 :: pos38
private noncomputable def neg40 := box176 :: neg25
private noncomputable def mask40 : Nat := unionDigits% 29 1 1 mask23 [1,4,6,9,16,21,27] [1,6,9,12,15,22,24] [1,2,5,8,23,25,27] [1,3,7,14,20,22,26] [3,6,7,10,15,18,22] [2,4,5,8,12,23,27] [2,5,9,13,15,20,23] [1,2,5,15,17,20,28]
private theorem cached40 : fullMask 1 box176 ||| mask38 = mask40 := by decide +kernel
private theorem eq40 : fullUnion 1 pos40 = mask40 := (congrArg (fun a => fullMask 1 box176 ||| a) eq38).trans cached40
private noncomputable def box177 : List (Fin 29) := [5,8,9,13,16,22,25]
private noncomputable def box178 : List (Fin 29) := [3,8,10,14,19,23,24]
private noncomputable def box179 : List (Fin 29) := [3,9,10,14,19,22,24]
private noncomputable def box180 : List (Fin 29) := [3,8,9,11,21,23,26]
private noncomputable def box181 : List (Fin 29) := [6,7,9,11,18,21,26]
private noncomputable def box182 : List (Fin 29) := [6,7,11,12,16,21,25]
private noncomputable def box183 : List (Fin 29) := [6,7,11,12,14,23,26]
private noncomputable def box184 : List (Fin 29) := [1,10,12,13,22,23,27]
private noncomputable def box185 : List (Fin 29) := [6,7,10,14,20,22,23]
private noncomputable def box186 : List (Fin 29) := [2,7,10,14,18,23,26]
private noncomputable def box187 : List (Fin 29) := [4,9,10,14,21,22,23]
private noncomputable def box188 : List (Fin 29) := [4,9,11,13,15,22,25]
private noncomputable def box189 : List (Fin 29) := [4,8,9,13,21,23,24]
private noncomputable def box190 : List (Fin 29) := [4,8,9,14,19,22,24]
private noncomputable def box191 : List (Fin 29) := [3,7,9,13,18,22,26]
private noncomputable def box192 : List (Fin 29) := [1,7,10,14,21,25,27]
private noncomputable def box193 : List (Fin 29) := [4,8,10,13,16,21,25]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(2726,box35),(5684,box176),(899,box177),(203,box94),(2958,box12),(2146,box178),(261,box179),(522,box180),(87,box181),(232,box182),(406,box172),(2117,box183),(174,box184),(29,box185),(203,box186),(638,box187),(203,box188),(58,box189),(464,box190),(2552,box191),(29,box192),(1798,box193)] [] 5887
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box194 : List (Fin 29) := [2,5,7,10,14,21,26]
private noncomputable def pos42 := box194 :: pos40
private noncomputable def neg42 := box194 :: neg25
private noncomputable def mask42 := fullMask 1 box194 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box194 ||| a) eq40
private noncomputable def box195 : List (Fin 29) := [1,6,13,16,20,23,27]
private noncomputable def box196 : List (Fin 29) := [3,8,13,16,18,22,23]
private noncomputable def box197 : List (Fin 29) := [1,8,16,18,22,23,25]
private noncomputable def box198 : List (Fin 29) := [4,8,9,15,18,22,24]
private noncomputable def box199 : List (Fin 29) := [1,4,15,18,22,24,27]
private noncomputable def box200 : List (Fin 29) := [1,6,8,18,20,24,28]
private noncomputable def box201 : List (Fin 29) := [3,6,12,16,18,23,24]
private noncomputable def box202 : List (Fin 29) := [3,6,9,14,20,23,25]
private noncomputable def box203 : List (Fin 29) := [1,8,12,20,22,24,25]
private noncomputable def box204 : List (Fin 29) := [1,4,13,20,22,24,27]
private noncomputable def box205 : List (Fin 29) := [1,4,12,16,21,24,28]
private noncomputable def box206 : List (Fin 29) := [1,4,12,18,21,23,28]
private noncomputable def box207 : List (Fin 29) := [3,8,12,15,20,22,23]
private noncomputable def box208 : List (Fin 29) := [3,6,14,15,18,23,24]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(638,box195),(1102,box35),(1334,box94),(2552,box194),(435,box196),(232,box197),(290,box198),(145,box199),(232,box200),(319,box201),(406,box202),(290,box203),(29,box204),(406,box205),(58,box206),(29,box207),(319,box208)] [(406,box4)] 2030
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box209 : List (Fin 29) := [1,4,6,12,20,24,26]
private noncomputable def pos44 := box209 :: pos42
private noncomputable def neg44 := box209 :: neg25
private noncomputable def mask44 := fullMask 1 box209 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box209 ||| a) eq42
private noncomputable def box210 : List (Fin 29) := [3,7,12,14,16,22,25]
private noncomputable def box211 : List (Fin 29) := [3,5,10,14,18,21,27]
private noncomputable def box212 : List (Fin 29) := [5,8,11,15,16,21,23]
private noncomputable def box213 : List (Fin 29) := [2,8,11,15,18,22,25]
private noncomputable def box214 : List (Fin 29) := [3,7,8,13,17,22,27]
private noncomputable def box215 : List (Fin 29) := [2,5,10,15,18,23,27]
private noncomputable def box216 : List (Fin 29) := [2,5,8,16,22,23,27]
private noncomputable def box217 : List (Fin 29) := [3,6,11,15,18,21,25]
private noncomputable def box218 : List (Fin 29) := [2,7,13,15,20,21,25]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(203,box209),(58,box210),(29,box211),(203,box94),(29,box212),(29,box213),(29,box214),(29,box215),(116,box216),(87,box217),(29,box218)] [] 203
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box219 : List (Fin 29) := [1,5,8,13,16,23,26]
private noncomputable def pos46 := box219 :: pos44
private noncomputable def neg46 := box219 :: neg25
private noncomputable def mask46 := fullMask 1 box219 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box219 ||| a) eq44
private noncomputable def box220 : List (Fin 29) := [3,4,9,17,20,22,27]
private noncomputable def box221 : List (Fin 29) := [2,8,9,12,21,22,27]
private noncomputable def box222 : List (Fin 29) := [3,7,12,14,17,22,24]
private noncomputable def box223 : List (Fin 29) := [3,7,11,14,18,22,24]
private noncomputable def box224 : List (Fin 29) := [2,4,7,17,21,24,28]
private noncomputable def box225 : List (Fin 29) := [3,7,12,15,19,20,24]
private noncomputable def box226 : List (Fin 29) := [3,7,10,15,19,21,24]
private noncomputable def box227 : List (Fin 29) := [4,6,10,14,20,21,24]
private noncomputable def box228 : List (Fin 29) := [2,6,12,15,21,22,25]
private noncomputable def box229 : List (Fin 29) := [3,6,9,14,15,21,28]
private noncomputable def box230 : List (Fin 29) := [4,6,7,12,18,22,28]
private noncomputable def box231 : List (Fin 29) := [3,6,7,15,21,22,27]
private noncomputable def box232 : List (Fin 29) := [2,4,11,15,20,23,27]
private noncomputable def box233 : List (Fin 29) := [2,6,11,12,18,21,28]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(16385,box219),(29,box12),(8903,box35),(6670,box94),(812,box220),(435,box221),(2871,box222),(232,box223),(1218,box224),(1508,box225),(4727,box226),(1392,box227),(3886,box228),(841,box229),(435,box230),(1798,box231),(29,box232),(3625,box233)] [(2813,box4)] 12789
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box234 : List (Fin 29) := [2,4,7,11,20,22,24]
private noncomputable def pos48 := box234 :: pos46
private noncomputable def neg48 := box234 :: neg25
private noncomputable def mask48 := fullMask 1 box234 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box234 ||| a) eq46
private noncomputable def box235 : List (Fin 29) := [4,8,13,14,15,18,26]
private noncomputable def box236 : List (Fin 29) := [1,6,12,15,18,25,27]
private noncomputable def box237 : List (Fin 29) := [1,8,13,15,21,23,26]
private noncomputable def box238 : List (Fin 29) := [3,5,13,14,16,21,27]
private noncomputable def box239 : List (Fin 29) := [3,6,12,15,16,23,25]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(348,box234),(203,box94),(29,box235),(174,box236),(29,box237),(29,box238),(29,box239)] [] 203
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box240 : List (Fin 29) := [0,1,5,18,24,26,27]
private noncomputable def pos50 := box240 :: pos48
private noncomputable def neg50 := box240 :: neg25
private noncomputable def mask50 := fullMask 1 box240 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box240 ||| a) eq48
private noncomputable def box241 : List (Fin 29) := [2,5,8,13,21,23,28]
private noncomputable def box242 : List (Fin 29) := [3,7,11,15,19,22,23]
private noncomputable def box243 : List (Fin 29) := [3,9,13,15,17,20,23]
private noncomputable def box244 : List (Fin 29) := [3,9,12,15,17,21,23]
private noncomputable def box245 : List (Fin 29) := [3,6,12,14,17,21,25]
private noncomputable def box246 : List (Fin 29) := [2,8,12,15,17,22,25]
private noncomputable def box247 : List (Fin 29) := [2,6,12,15,19,21,26]
private noncomputable def box248 : List (Fin 29) := [4,7,11,14,18,20,23]
private noncomputable def box249 : List (Fin 29) := [4,7,9,12,16,21,26]
private noncomputable def box250 : List (Fin 29) := [4,8,11,14,16,21,23]
private noncomputable def box251 : List (Fin 29) := [4,6,9,13,17,23,25]
private noncomputable def box252 : List (Fin 29) := [2,6,11,16,20,22,25]
private noncomputable def box253 : List (Fin 29) := [2,6,9,14,16,22,28]
private noncomputable def box254 : List (Fin 29) := [4,8,10,13,16,21,24]
private noncomputable def box255 : List (Fin 29) := [5,8,11,13,17,20,23]
private noncomputable def box256 : List (Fin 29) := [4,8,10,14,17,21,23]
private noncomputable def box257 : List (Fin 29) := [3,6,10,13,19,22,25]
private noncomputable def box258 : List (Fin 29) := [4,7,10,13,16,20,25]
private noncomputable def box259 : List (Fin 29) := [3,7,10,13,17,20,26]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(3219,box241),(12064,box240),(5452,box94),(4321,box242),(290,box243),(986,box244),(3973,box245),(2610,box246),(2523,box247),(2030,box248),(1595,box249),(3799,box250),(435,box251),(319,box252),(3219,box253),(348,box254),(1798,box255),(638,box256),(1508,box257),(3132,box258),(899,box259)] [(5104,box4),(435,box56)] 11977
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box260 : List (Fin 29) := [1,3,7,11,18,25,27]
private noncomputable def pos52 := box260 :: pos50
private noncomputable def neg52 := box260 :: neg25
private noncomputable def mask52 := fullMask 1 box260 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box260 ||| a) eq50
private noncomputable def box261 : List (Fin 29) := [5,6,8,15,21,22,24]
private noncomputable def box262 : List (Fin 29) := [4,6,8,16,20,23,24]
private noncomputable def box263 : List (Fin 29) := [2,5,12,16,19,22,26]
private noncomputable def box264 : List (Fin 29) := [2,5,13,14,20,23,26]
private noncomputable def box265 : List (Fin 29) := [2,5,14,15,19,22,26]
private noncomputable def box266 : List (Fin 29) := [2,5,12,15,19,23,26]
private noncomputable def box267 : List (Fin 29) := [4,6,12,14,16,22,24]
private noncomputable def box268 : List (Fin 29) := [4,7,12,15,16,21,23]
private noncomputable def box269 : List (Fin 29) := [4,5,8,14,21,22,26]
private noncomputable def box270 : List (Fin 29) := [2,6,11,15,19,21,26]
private noncomputable def box271 : List (Fin 29) := [2,7,13,15,20,22,24]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(203,box260),(29,box261),(87,box262),(203,box94),(29,box263),(29,box264),(29,box265),(58,box266),(58,box267),(29,box268),(29,box269),(29,box270),(29,box271)] [] 203
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box272 : List (Fin 29) := [0,1,10,15,20,25,28]
private noncomputable def pos54 := box272 :: pos52
private noncomputable def neg54 := box272 :: neg25
private noncomputable def mask54 := fullMask 1 box272 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box272 ||| a) eq52
private noncomputable def box273 : List (Fin 29) := [2,4,11,14,19,24,27]
private noncomputable def box274 : List (Fin 29) := [3,7,11,13,18,21,24]
private noncomputable def box275 : List (Fin 29) := [2,7,12,16,18,23,24]
private noncomputable def box276 : List (Fin 29) := [4,5,11,12,19,21,26]
private noncomputable def box277 : List (Fin 29) := [4,6,8,13,17,22,26]
private noncomputable def box278 : List (Fin 29) := [4,6,8,12,18,22,26]
private noncomputable def box279 : List (Fin 29) := [4,7,11,16,17,19,23]
private noncomputable def box280 : List (Fin 29) := [5,8,11,13,16,19,23]
private noncomputable def box281 : List (Fin 29) := [3,6,9,14,17,21,26]
private noncomputable def box282 : List (Fin 29) := [2,5,12,16,17,21,27]
private noncomputable def box283 : List (Fin 29) := [3,5,8,14,17,23,27]
private noncomputable def box284 : List (Fin 29) := [2,7,11,13,16,21,27]
private noncomputable def box285 : List (Fin 29) := [2,7,9,16,19,21,26]
private noncomputable def box286 : List (Fin 29) := [2,7,9,12,18,23,27]
private noncomputable def box287 : List (Fin 29) := [2,6,9,12,21,23,27]
private noncomputable def box288 : List (Fin 29) := [4,6,9,14,18,22,24]
private noncomputable def box289 : List (Fin 29) := [5,7,11,13,16,19,24]
private noncomputable def box290 : List (Fin 29) := [3,5,9,12,19,22,27]
private noncomputable def box291 : List (Fin 29) := [3,5,9,14,19,22,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(174,box273),(1015,box272),(290,box274),(319,box275),(87,box276),(435,box277),(87,box278),(29,box279),(290,box280),(232,box281),(116,box282),(203,box283),(116,box284),(116,box285),(116,box286),(58,box287),(203,box288),(29,box289),(232,box290),(58,box291)] [] 1015
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box292 : List (Fin 29) := [2,7,10,13,16,18,22]
private noncomputable def pos56 := box292 :: pos54
private noncomputable def neg56 := box292 :: neg25
private noncomputable def mask56 : Nat := unionDigits% 29 1 1 mask40 [2,5,7,10,14,21,26] [1,4,6,12,20,24,26] [1,5,8,13,16,23,26] [2,4,7,11,20,22,24] [0,1,5,18,24,26,27] [1,3,7,11,18,25,27] [0,1,10,15,20,25,28] [2,7,10,13,16,18,22]
private theorem cached56 : fullMask 1 box292 ||| mask54 = mask56 := by decide +kernel
private theorem eq56 : fullUnion 1 pos56 = mask56 := (congrArg (fun a => fullMask 1 box292 ||| a) eq54).trans cached56
private noncomputable def box293 : List (Fin 29) := [3,5,12,13,19,22,25]
private noncomputable def box294 : List (Fin 29) := [3,6,8,12,14,24,28]
private noncomputable def box295 : List (Fin 29) := [1,5,9,14,21,24,28]
private noncomputable def box296 : List (Fin 29) := [3,6,9,12,18,22,26]
private noncomputable def box297 : List (Fin 29) := [3,5,8,15,21,22,26]
private noncomputable def box298 : List (Fin 29) := [3,6,8,14,20,21,26]
private noncomputable def box299 : List (Fin 29) := [3,6,8,12,20,23,26]
private noncomputable def box300 : List (Fin 29) := [1,6,12,15,20,22,27]
private noncomputable def box301 : List (Fin 29) := [1,8,12,15,20,22,26]
private noncomputable def box302 : List (Fin 29) := [4,6,8,14,15,24,26]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(203,box292),(29,box94),(29,box293),(174,box35),(29,box294),(145,box295),(29,box296),(29,box297),(29,box298),(58,box299),(29,box300),(29,box301),(29,box302)] [] 203
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box303 : List (Fin 29) := [2,4,7,8,23,24,26]
private noncomputable def pos58 := box303 :: pos56
private noncomputable def neg58 := box303 :: neg25
private noncomputable def mask58 := fullMask 1 box303 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box303 ||| a) eq56
private noncomputable def box304 : List (Fin 29) := [1,5,12,17,20,22,27]
private noncomputable def box305 : List (Fin 29) := [1,5,12,15,20,23,27]
private noncomputable def box306 : List (Fin 29) := [3,6,11,14,16,21,25]
private noncomputable def box307 : List (Fin 29) := [2,5,14,15,18,21,26]
private noncomputable def box308 : List (Fin 29) := [4,7,14,15,18,19,22]
private noncomputable def box309 : List (Fin 29) := [1,8,12,14,18,21,27]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(116,box304),(58,box305),(203,box94),(174,box303),(203,box306),(29,box307),(29,box308),(29,box309)] [] 203
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box310 : List (Fin 29) := [2,5,8,14,18,21,25]
private noncomputable def pos60 := box310 :: pos58
private noncomputable def neg60 := box310 :: neg25
private noncomputable def mask60 := fullMask 1 box310 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box310 ||| a) eq58
private noncomputable def box311 : List (Fin 29) := [2,3,10,17,20,24,27]
private noncomputable def box312 : List (Fin 29) := [4,7,10,12,18,22,23]
private noncomputable def box313 : List (Fin 29) := [3,7,11,14,16,21,24]
private noncomputable def box314 : List (Fin 29) := [1,3,10,16,22,24,28]
private noncomputable def box315 : List (Fin 29) := [3,6,9,12,16,23,26]
private noncomputable def box316 : List (Fin 29) := [3,7,8,12,17,22,26]
private noncomputable def box317 : List (Fin 29) := [2,6,7,12,20,23,28]
private noncomputable def box318 : List (Fin 29) := [1,4,7,15,22,26,28]
private noncomputable def box319 : List (Fin 29) := [3,6,7,12,15,23,28]
private noncomputable def box320 : List (Fin 29) := [1,7,11,15,18,21,27]
private noncomputable def box321 : List (Fin 29) := [3,7,9,13,15,22,26]
private noncomputable def box322 : List (Fin 29) := [1,7,11,13,19,23,27]
private noncomputable def box323 : List (Fin 29) := [1,7,12,15,19,22,26]
private noncomputable def box324 : List (Fin 29) := [3,6,12,13,17,22,24]
private noncomputable def box325 : List (Fin 29) := [4,6,11,15,16,21,23]
private noncomputable def box326 : List (Fin 29) := [4,6,10,13,16,22,24]
private noncomputable def box327 : List (Fin 29) := [1,4,10,15,19,24,28]
private noncomputable def box328 : List (Fin 29) := [3,5,10,15,19,22,24]
private noncomputable def box329 : List (Fin 29) := [4,7,9,12,19,20,24]
private noncomputable def box330 : List (Fin 29) := [1,4,9,14,22,24,28]
private noncomputable def box331 : List (Fin 29) := [3,6,9,15,18,22,24]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(377,box311),(58,box312),(1885,box35),(1305,box12),(2697,box94),(5394,box310),(435,box313),(580,box314),(2117,box315),(493,box316),(116,box317),(609,box318),(290,box319),(261,box320),(493,box321),(2059,box322),(783,box323),(435,box324),(1247,box325),(203,box326),(1479,box327),(493,box328),(290,box329),(116,box330),(174,box331)] [] 5887
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box332 : List (Fin 29) := [4,5,7,14,16,21,25]
private noncomputable def pos62 := box332 :: pos60
private noncomputable def neg62 := box332 :: neg25
private noncomputable def mask62 := fullMask 1 box332 ||| mask60
private theorem eq62 : fullUnion 1 pos62 = mask62 := congrArg (fun a => fullMask 1 box332 ||| a) eq60
private noncomputable def box333 : List (Fin 29) := [2,3,11,15,20,23,27]
private noncomputable def box334 : List (Fin 29) := [3,6,8,12,17,22,26]
private noncomputable def box335 : List (Fin 29) := [3,6,9,12,15,22,26]
private noncomputable def box336 : List (Fin 29) := [1,2,13,16,23,24,28]
private noncomputable def box337 : List (Fin 29) := [1,5,11,16,20,24,26]
private noncomputable def box338 : List (Fin 29) := [1,5,8,15,19,23,28]
private noncomputable def box339 : List (Fin 29) := [1,4,11,15,19,24,27]
private noncomputable def box340 : List (Fin 29) := [1,8,12,15,19,20,26]
private noncomputable def box341 : List (Fin 29) := [2,4,12,15,20,24,25]
private noncomputable def box342 : List (Fin 29) := [1,7,12,14,18,23,26]
private noncomputable def box343 : List (Fin 29) := [1,4,12,18,21,23,26]
private noncomputable def box344 : List (Fin 29) := [1,3,12,21,22,24,26]
private noncomputable def box345 : List (Fin 29) := [1,7,11,14,21,24,25]
private noncomputable def box346 : List (Fin 29) := [1,8,12,16,20,23,24]
private noncomputable def box347 : List (Fin 29) := [1,7,10,15,19,23,26]
private noncomputable def box348 : List (Fin 29) := [1,6,10,16,20,23,26]
private noncomputable def box349 : List (Fin 29) := [3,8,11,13,15,20,24]
private noncomputable def box350 : List (Fin 29) := [1,6,11,15,21,22,26]
private noncomputable def box351 : List (Fin 29) := [2,7,11,15,18,22,24]
private noncomputable def box352 : List (Fin 29) := [1,6,10,13,20,23,27]
private noncomputable def box353 : List (Fin 29) := [1,3,11,18,21,24,27]
private noncomputable def box354 : List (Fin 29) := [2,5,8,14,20,23,27]
private noncomputable def box355 : List (Fin 29) := [2,6,8,12,18,24,27]
private noncomputable def leaf63 : SignCertificate.Tree 29 := .leaf [(5597,box332),(1044,box333),(3741,box334),(1972,box335),(6960,box94),(1334,box336),(58,box337),(638,box338),(261,box339),(87,box340),(1044,box341),(377,box342),(58,box343),(58,box344),(319,box345),(1972,box35),(870,box346),(493,box347),(1073,box348),(232,box349),(1015,box350),(2146,box351),(406,box352),(1885,box353),(2639,box354),(725,box355)] [] 8932
private theorem checked63 : leaf63.checkCount tally 6 376740 mask60 pos60 neg62 := by decide +kernel
private theorem ok63 : SignCertificate.Excludes 28 6 pos60 neg62 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf63 thresholdOK eq60 checked63
private noncomputable def box356 : List (Fin 29) := [1,6,9,16,18,19,27]
private noncomputable def box357 : List (Fin 29) := [1,6,9,15,17,24,26]
private noncomputable def box358 : List (Fin 29) := [1,6,9,14,18,24,26]
private noncomputable def box359 : List (Fin 29) := [1,6,9,13,20,23,26]
private noncomputable def box360 : List (Fin 29) := [1,6,9,13,16,19,28]
private noncomputable def box361 : List (Fin 29) := [1,3,13,19,20,22,25]
private noncomputable def box362 : List (Fin 29) := [2,5,11,12,18,24,25]
private noncomputable def box363 : List (Fin 29) := [0,6,12,14,19,25,27]
private noncomputable def box364 : List (Fin 29) := [0,6,12,18,21,25,26]
private noncomputable def box365 : List (Fin 29) := [4,6,7,8,17,21,28]
private noncomputable def box366 : List (Fin 29) := [3,4,7,8,15,27,28]
private noncomputable def box367 : List (Fin 29) := [3,4,6,8,20,25,28]
private noncomputable def box368 : List (Fin 29) := [5,8,10,11,14,17,23]
private noncomputable def box369 : List (Fin 29) := [3,4,12,16,17,22,23]
private noncomputable def box370 : List (Fin 29) := [4,5,13,16,17,20,21]
private noncomputable def box371 : List (Fin 29) := [4,5,12,15,16,21,22]
private noncomputable def box372 : List (Fin 29) := [0,2,11,18,21,26,28]
private noncomputable def box373 : List (Fin 29) := [0,2,9,18,21,27,28]
private noncomputable def box374 : List (Fin 29) := [0,2,10,19,21,26,28]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(986,box356),(1015,box357),(4785,box358),(1624,box359),(1015,box360),(5684,box361),(3509,box362),(2030,box363),(3277,box12),(725,box364),(203,box365),(4176,box366),(638,box367),(8613,box368),(2349,box369),(406,box370),(4553,box371),(464,box372),(2117,box373),(3973,box374)] [] 12586
private theorem checked64 : leaf64.checkCount tally 6 376740 mask62 pos62 neg25 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos62 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq62 checked64
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg25 := SignCertificate.splitExcludes box332 (by decide) ok64 ok63
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg25 := SignCertificate.splitExcludes box310 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg25 := SignCertificate.splitExcludes box303 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg25 := SignCertificate.splitExcludes box292 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg25 := SignCertificate.splitExcludes box272 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg25 := SignCertificate.splitExcludes box260 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg25 := SignCertificate.splitExcludes box240 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg25 := SignCertificate.splitExcludes box234 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg25 := SignCertificate.splitExcludes box219 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg25 := SignCertificate.splitExcludes box209 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg25 := SignCertificate.splitExcludes box194 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg25 := SignCertificate.splitExcludes box176 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg25 := SignCertificate.splitExcludes box162 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg25 := SignCertificate.splitExcludes box149 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg25 := SignCertificate.splitExcludes box135 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg25 := SignCertificate.splitExcludes box124 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg25 := SignCertificate.splitExcludes box116 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg25 := SignCertificate.splitExcludes box108 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos23 neg25 := SignCertificate.splitExcludes box95 (by decide) ok28 ok27
private noncomputable def box375 : List (Fin 29) := [2,4,7,10,15,21,25]
private noncomputable def pos65 := box375 :: pos25
private noncomputable def neg65 := box375 :: neg8
private noncomputable def mask65 := fullMask 1 box375 ||| mask25
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box375 ||| a) eq25
private noncomputable def box376 : List (Fin 29) := [1,9,12,15,18,22,28]
private noncomputable def box377 : List (Fin 29) := [5,9,12,14,19,20,23]
private noncomputable def box378 : List (Fin 29) := [3,9,13,14,17,19,26]
private noncomputable def box379 : List (Fin 29) := [1,9,11,14,18,23,28]
private noncomputable def box380 : List (Fin 29) := [1,8,12,14,18,23,28]
private noncomputable def box381 : List (Fin 29) := [1,5,15,17,19,23,28]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(348,box375),(58,box376),(29,box377),(203,box12),(58,box378),(58,box379),(58,box380),(29,box381)] [] 203
private theorem checked66 : leaf66.checkCount tally 6 376740 mask25 pos25 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos25 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq25 checked66
private noncomputable def box382 : List (Fin 29) := [3,7,9,10,13,16,21]
private noncomputable def pos67 := box382 :: pos65
private noncomputable def neg67 := box382 :: neg8
private noncomputable def mask67 := fullMask 1 box382 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box382 ||| a) eq65
private noncomputable def box383 : List (Fin 29) := [1,6,14,18,22,24,26]
private noncomputable def box384 : List (Fin 29) := [1,5,12,15,19,24,28]
private noncomputable def box385 : List (Fin 29) := [1,5,13,15,21,23,28]
private noncomputable def box386 : List (Fin 29) := [1,6,8,17,22,24,28]
private noncomputable def box387 : List (Fin 29) := [1,5,8,21,23,24,28]
private noncomputable def box388 : List (Fin 29) := [2,5,8,15,19,23,28]
private noncomputable def box389 : List (Fin 29) := [2,6,8,17,23,24,26]
private noncomputable def box390 : List (Fin 29) := [1,6,12,14,20,23,28]
private noncomputable def box391 : List (Fin 29) := [1,8,13,18,20,23,26]
private noncomputable def box392 : List (Fin 29) := [2,6,11,14,18,24,26]
private noncomputable def box393 : List (Fin 29) := [2,6,11,15,20,22,26]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(145,box383),(609,box35),(696,box382),(116,box384),(116,box385),(58,box386),(58,box387),(232,box388),(87,box389),(29,box390),(87,box391),(145,box392),(145,box393)] [] 609
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box394 : List (Fin 29) := [1,5,6,9,13,22,28]
private noncomputable def pos69 := box394 :: pos67
private noncomputable def neg69 := box394 :: neg8
private noncomputable def mask69 := fullMask 1 box394 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box394 ||| a) eq67
private noncomputable def box395 : List (Fin 29) := [4,10,11,14,17,20,24]
private noncomputable def box396 : List (Fin 29) := [3,8,12,15,18,21,24]
private noncomputable def box397 : List (Fin 29) := [3,7,14,16,18,21,24]
private noncomputable def box398 : List (Fin 29) := [3,8,12,15,16,20,26]
private noncomputable def box399 : List (Fin 29) := [2,7,10,13,20,23,26]
private noncomputable def box400 : List (Fin 29) := [2,8,10,15,20,23,25]
private noncomputable def box401 : List (Fin 29) := [2,7,10,15,18,23,26]
private noncomputable def box402 : List (Fin 29) := [2,8,13,15,16,23,26]
private noncomputable def box403 : List (Fin 29) := [2,7,12,16,18,21,26]
private noncomputable def box404 : List (Fin 29) := [3,9,14,16,19,21,23]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(174,box35),(203,box394),(29,box12),(29,box395),(116,box396),(29,box397),(29,box398),(87,box399),(29,box400),(29,box401),(29,box402),(29,box403),(29,box404)] [] 203
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box405 : List (Fin 29) := [1,3,5,11,17,21,28]
private noncomputable def pos71 := box405 :: pos69
private noncomputable def neg71 := box405 :: neg8
private noncomputable def mask71 := fullMask 1 box405 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box405 ||| a) eq69
private noncomputable def box406 : List (Fin 29) := [2,8,9,14,19,23,26]
private noncomputable def box407 : List (Fin 29) := [4,7,9,14,15,23,26]
private noncomputable def box408 : List (Fin 29) := [4,8,9,13,15,23,26]
private noncomputable def box409 : List (Fin 29) := [4,7,10,14,18,22,24]
private noncomputable def box410 : List (Fin 29) := [2,6,12,15,18,22,26]
private noncomputable def box411 : List (Fin 29) := [7,9,10,13,18,22,23]
private noncomputable def box412 : List (Fin 29) := [6,8,12,13,15,20,25]
private noncomputable def box413 : List (Fin 29) := [7,9,10,14,15,20,25]
private noncomputable def box414 : List (Fin 29) := [2,7,10,16,18,22,26]
private noncomputable def box415 : List (Fin 29) := [2,8,10,15,19,23,25]
private noncomputable def box416 : List (Fin 29) := [4,7,9,13,16,22,26]
private noncomputable def box417 : List (Fin 29) := [2,8,13,14,19,22,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(58,box35),(203,box405),(58,box406),(29,box407),(29,box408),(145,box12),(58,box409),(29,box410),(29,box411),(29,box412),(29,box413),(29,box414),(58,box415),(29,box416),(29,box417)] [] 203
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box418 : List (Fin 29) := [0,6,10,15,18,22,28]
private noncomputable def pos73 := box418 :: pos71
private noncomputable def neg73 := box418 :: neg8
private noncomputable def mask73 := fullMask 1 box418 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box418 ||| a) eq71
private noncomputable def box419 : List (Fin 29) := [3,5,8,10,13,21,24]
private noncomputable def pos74 := box419 :: pos71
private noncomputable def neg74 := box419 :: neg73
private noncomputable def mask74 := fullMask 1 box419 ||| mask71
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box419 ||| a) eq71
private noncomputable def box420 : List (Fin 29) := [1,8,14,16,20,23,26]
private noncomputable def box421 : List (Fin 29) := [2,7,14,16,17,21,26]
private noncomputable def box422 : List (Fin 29) := [2,7,9,13,16,23,28]
private noncomputable def box423 : List (Fin 29) := [1,7,9,16,20,23,28]
private noncomputable def box424 : List (Fin 29) := [1,7,12,15,20,23,27]
private noncomputable def box425 : List (Fin 29) := [2,6,11,14,20,22,26]
private noncomputable def leaf75 : SignCertificate.Tree 29 := .leaf [(203,box35),(232,box419),(58,box420),(87,box418),(29,box421),(29,box422),(29,box186),(87,box410),(87,box423),(29,box424),(29,box425)] [(29,box6),(29,box4)] 203
private theorem checked75 : leaf75.checkCount tally 6 376740 mask71 pos71 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 28 6 pos71 neg74 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf75 thresholdOK eq71 checked75
private noncomputable def box426 : List (Fin 29) := [1,2,5,8,23,26,27]
private noncomputable def pos76 := box426 :: pos74
private noncomputable def neg76 := box426 :: neg73
private noncomputable def mask76 := fullMask 1 box426 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box426 ||| a) eq74
private noncomputable def box427 : List (Fin 29) := [4,6,14,16,20,21,23]
private noncomputable def box428 : List (Fin 29) := [2,9,14,16,18,22,24]
private noncomputable def box429 : List (Fin 29) := [3,9,12,13,18,20,25]
private noncomputable def box430 : List (Fin 29) := [3,8,12,13,17,21,25]
private noncomputable def box431 : List (Fin 29) := [3,7,11,13,19,21,25]
private noncomputable def box432 : List (Fin 29) := [3,9,12,14,16,21,25]
private noncomputable def box433 : List (Fin 29) := [5,7,11,15,16,21,24]
private noncomputable def box434 : List (Fin 29) := [3,10,12,16,17,20,24]
private noncomputable def box435 : List (Fin 29) := [2,7,11,14,17,20,28]
private noncomputable def box436 : List (Fin 29) := [4,7,12,14,17,19,25]
private noncomputable def box437 : List (Fin 29) := [3,7,11,14,17,20,26]
private noncomputable def box438 : List (Fin 29) := [4,7,11,14,17,21,24]
private noncomputable def box439 : List (Fin 29) := [1,13,15,18,19,21,26]
private noncomputable def box440 : List (Fin 29) := [1,9,13,16,20,21,27]
private noncomputable def box441 : List (Fin 29) := [4,9,12,14,16,20,24]
private noncomputable def box442 : List (Fin 29) := [4,9,11,13,16,20,25]
private noncomputable def leaf77 : SignCertificate.Tree 29 := .leaf [(58,box427),(29,box428),(29,box35),(4002,box426),(2262,box429),(58,box430),(522,box431),(667,box432),(58,box433),(4524,box418),(522,box434),(29,box435),(754,box436),(29,box437),(2639,box438),(29,box439),(29,box440),(812,box441),(261,box442)] [(493,box13)] 4060
private theorem checked77 : leaf77.checkCount tally 6 376740 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 28 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box443 : List (Fin 29) := [3,4,5,13,17,20,24]
private noncomputable def pos78 := box443 :: pos76
private noncomputable def neg78 := box443 :: neg73
private noncomputable def mask78 : Nat := unionDigits% 29 1 1 mask23 [0,9,10,13,17,19,28] [2,4,7,10,15,21,25] [3,7,9,10,13,16,21] [1,5,6,9,13,22,28] [1,3,5,11,17,21,28] [3,5,8,10,13,21,24] [1,2,5,8,23,26,27] [3,4,5,13,17,20,24]
private theorem cached78 : fullMask 1 box443 ||| mask76 = mask78 := by decide +kernel
private theorem eq78 : fullUnion 1 pos78 = mask78 := (congrArg (fun a => fullMask 1 box443 ||| a) eq76).trans cached78
private noncomputable def box444 : List (Fin 29) := [1,6,12,16,21,25,26]
private noncomputable def box445 : List (Fin 29) := [2,9,12,14,16,22,26]
private noncomputable def box446 : List (Fin 29) := [2,8,11,12,19,23,26]
private noncomputable def box447 : List (Fin 29) := [2,8,9,12,18,23,27]
private noncomputable def box448 : List (Fin 29) := [1,8,9,15,21,24,27]
private noncomputable def box449 : List (Fin 29) := [2,6,9,14,19,24,26]
private noncomputable def box450 : List (Fin 29) := [1,7,9,14,22,25,27]
private noncomputable def box451 : List (Fin 29) := [2,8,10,14,19,21,26]
private noncomputable def box452 : List (Fin 29) := [1,8,11,14,16,25,28]
private noncomputable def box453 : List (Fin 29) := [1,9,11,14,21,25,26]
private noncomputable def box454 : List (Fin 29) := [1,7,11,15,19,23,27]
private noncomputable def box455 : List (Fin 29) := [6,8,9,13,16,21,25]
private noncomputable def box456 : List (Fin 29) := [2,7,9,14,20,22,26]
private noncomputable def box457 : List (Fin 29) := [2,7,9,12,19,23,27]
private noncomputable def leaf79 : SignCertificate.Tree 29 := .leaf [(87,box444),(609,box443),(493,box418),(58,box445),(145,box446),(116,box447),(29,box448),(29,box449),(29,box450),(116,box451),(116,box452),(116,box453),(232,box454),(116,box12),(87,box455),(58,box456),(87,box457)] [] 609
private theorem checked79 : leaf79.checkCount tally 6 376740 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 28 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box458 : List (Fin 29) := [2,4,8,12,15,20,26]
private noncomputable def pos80 := box458 :: pos78
private noncomputable def neg80 := box458 :: neg73
private noncomputable def mask80 := fullMask 1 box458 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box458 ||| a) eq78
private noncomputable def box459 : List (Fin 29) := [1,6,9,14,20,24,28]
private noncomputable def box460 : List (Fin 29) := [1,11,13,17,19,23,25]
private noncomputable def box461 : List (Fin 29) := [3,7,9,13,18,24,25]
private noncomputable def box462 : List (Fin 29) := [3,6,11,13,18,23,25]
private noncomputable def box463 : List (Fin 29) := [3,7,9,14,18,22,25]
private noncomputable def box464 : List (Fin 29) := [3,7,12,14,17,23,24]
private noncomputable def box465 : List (Fin 29) := [3,7,9,17,19,23,24]
private noncomputable def box466 : List (Fin 29) := [1,9,11,17,22,24,25]
private noncomputable def box467 : List (Fin 29) := [1,5,11,17,20,24,27]
private noncomputable def box468 : List (Fin 29) := [1,7,11,14,21,23,27]
private noncomputable def box469 : List (Fin 29) := [1,9,13,18,20,23,25]
private noncomputable def box470 : List (Fin 29) := [1,5,12,14,19,24,28]
private noncomputable def box471 : List (Fin 29) := [5,6,10,14,19,21,24]
private noncomputable def box472 : List (Fin 29) := [3,7,10,13,17,23,25]
private noncomputable def leaf81 : SignCertificate.Tree 29 := .leaf [(116,box35),(522,box458),(29,box459),(290,box418),(29,box460),(29,box461),(29,box462),(58,box463),(29,box464),(87,box465),(58,box466),(29,box467),(145,box468),(29,box469),(87,box470),(58,box471),(58,box472)] [] 406
private theorem checked81 : leaf81.checkCount tally 6 376740 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 28 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box473 : List (Fin 29) := [0,1,5,15,20,27,28]
private noncomputable def pos82 := box473 :: pos80
private noncomputable def neg82 := box473 :: neg73
private noncomputable def mask82 := fullMask 1 box473 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box473 ||| a) eq80
private noncomputable def box474 : List (Fin 29) := [4,8,10,15,16,21,24]
private noncomputable def box475 : List (Fin 29) := [3,8,12,14,16,23,24]
private noncomputable def box476 : List (Fin 29) := [4,9,10,13,16,22,24]
private noncomputable def box477 : List (Fin 29) := [3,6,9,15,19,22,25]
private noncomputable def box478 : List (Fin 29) := [3,7,10,12,16,23,26]
private noncomputable def box479 : List (Fin 29) := [2,8,10,12,19,23,26]
private noncomputable def box480 : List (Fin 29) := [4,7,11,13,17,21,24]
private noncomputable def box481 : List (Fin 29) := [4,9,12,13,17,21,23]
private noncomputable def box482 : List (Fin 29) := [6,8,10,13,17,21,23]
private noncomputable def box483 : List (Fin 29) := [3,7,9,14,17,23,25]
private noncomputable def box484 : List (Fin 29) := [3,6,9,12,18,24,26]
private noncomputable def box485 : List (Fin 29) := [2,6,11,14,18,22,26]
private noncomputable def box486 : List (Fin 29) := [4,8,12,14,17,19,24]
private noncomputable def box487 : List (Fin 29) := [2,8,11,16,18,21,25]
private noncomputable def box488 : List (Fin 29) := [2,8,12,15,19,22,24]
private noncomputable def box489 : List (Fin 29) := [3,8,11,14,18,21,24]
private noncomputable def box490 : List (Fin 29) := [3,9,12,16,18,19,24]
private noncomputable def box491 : List (Fin 29) := [4,6,9,13,16,22,26]
private noncomputable def box492 : List (Fin 29) := [4,6,9,12,19,21,26]
private noncomputable def box493 : List (Fin 29) := [4,7,10,13,19,21,24]
private noncomputable def box494 : List (Fin 29) := [4,7,9,12,18,22,25]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(4466,box473),(58,box474),(145,box475),(522,box476),(522,box477),(754,box478),(1073,box479),(1102,box480),(348,box481),(638,box482),(1508,box483),(348,box484),(1827,box485),(870,box486),(1421,box487),(145,box488),(116,box489),(406,box490),(435,box491),(29,box492),(754,box493),(667,box257),(348,box494)] [] 4466
private theorem checked83 : leaf83.checkCount tally 6 376740 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box495 : List (Fin 29) := [1,7,9,13,17,19,25]
private noncomputable def pos84 := box495 :: pos82
private noncomputable def neg84 := box495 :: neg73
private noncomputable def mask84 := fullMask 1 box495 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box495 ||| a) eq82
private noncomputable def box496 : List (Fin 29) := [2,4,8,15,20,23,28]
private noncomputable def box497 : List (Fin 29) := [3,5,11,12,16,24,27]
private noncomputable def box498 : List (Fin 29) := [3,5,8,14,21,23,26]
private noncomputable def box499 : List (Fin 29) := [2,4,11,16,22,23,26]
private noncomputable def box500 : List (Fin 29) := [2,4,12,14,19,23,27]
private noncomputable def box501 : List (Fin 29) := [2,4,12,15,20,24,26]
private noncomputable def box502 : List (Fin 29) := [2,4,12,16,21,23,26]
private noncomputable def box503 : List (Fin 29) := [4,8,10,12,19,21,24]
private noncomputable def box504 : List (Fin 29) := [2,4,11,13,20,24,27]
private noncomputable def box505 : List (Fin 29) := [2,4,8,16,21,24,27]
private noncomputable def box506 : List (Fin 29) := [3,5,10,11,20,23,27]
private noncomputable def box507 : List (Fin 29) := [3,6,11,16,19,21,24]
private noncomputable def box508 : List (Fin 29) := [5,8,11,14,16,20,23]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(29,box35),(29,box496),(928,box495),(783,box418),(348,box497),(406,box498),(29,box499),(145,box500),(87,box501),(145,box502),(87,box503),(116,box504),(145,box505),(29,box506),(29,box507),(29,box508)] [] 812
private theorem checked85 : leaf85.checkCount tally 6 376740 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box509 : List (Fin 29) := [1,5,8,12,19,23,26]
private noncomputable def pos86 := box509 :: pos84
private noncomputable def neg86 := box509 :: neg73
private noncomputable def mask86 := fullMask 1 box509 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box509 ||| a) eq84
private noncomputable def box510 : List (Fin 29) := [4,7,11,14,16,21,24]
private noncomputable def box511 : List (Fin 29) := [3,9,11,13,17,20,25]
private noncomputable def box512 : List (Fin 29) := [2,4,9,14,17,24,28]
private noncomputable def box513 : List (Fin 29) := [2,7,13,15,18,21,25]
private noncomputable def box514 : List (Fin 29) := [2,4,13,15,18,22,27]
private noncomputable def box515 : List (Fin 29) := [3,7,9,13,17,20,27]
private noncomputable def box516 : List (Fin 29) := [3,7,10,14,16,22,25]
private noncomputable def box517 : List (Fin 29) := [3,7,10,14,20,21,24]
private noncomputable def box518 : List (Fin 29) := [3,9,10,14,16,21,25]
private noncomputable def box519 : List (Fin 29) := [2,9,13,14,18,22,24]
private noncomputable def box520 : List (Fin 29) := [2,8,11,13,16,21,27]
private noncomputable def box521 : List (Fin 29) := [2,6,9,13,17,24,27]
private noncomputable def box522 : List (Fin 29) := [3,6,13,14,19,21,24]
private noncomputable def box523 : List (Fin 29) := [2,8,13,16,18,21,24]
private noncomputable def box524 : List (Fin 29) := [3,7,11,15,16,21,25]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(319,box35),(551,box418),(116,box510),(29,box511),(870,box509),(261,box512),(87,box513),(116,box514),(145,box515),(116,box516),(116,box517),(29,box518),(29,box519),(116,box520),(116,box521),(145,box522),(29,box523),(232,box524)] [(58,box4)] 812
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box525 : List (Fin 29) := [1,4,8,16,20,23,25]
private noncomputable def pos88 := box525 :: pos86
private noncomputable def neg88 := box525 :: neg73
private noncomputable def mask88 := fullMask 1 box525 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box525 ||| a) eq86
private noncomputable def box526 : List (Fin 29) := [2,7,13,14,17,20,26]
private noncomputable def box527 : List (Fin 29) := [2,7,12,14,15,21,27]
private noncomputable def box528 : List (Fin 29) := [3,7,11,13,14,21,27]
private noncomputable def box529 : List (Fin 29) := [3,7,9,12,17,22,26]
private noncomputable def box530 : List (Fin 29) := [2,9,12,14,18,21,24]
private noncomputable def box531 : List (Fin 29) := [3,5,9,13,14,24,28]
private noncomputable def box532 : List (Fin 29) := [5,7,10,13,16,19,24]
private noncomputable def box533 : List (Fin 29) := [2,5,11,13,19,24,26]
private noncomputable def box534 : List (Fin 29) := [3,5,11,12,17,21,27]
private noncomputable def box535 : List (Fin 29) := [2,7,9,12,15,23,28]
private noncomputable def box536 : List (Fin 29) := [2,8,12,14,19,21,24]
private noncomputable def box537 : List (Fin 29) := [3,6,9,12,17,21,27]
private noncomputable def box538 : List (Fin 29) := [3,7,10,14,17,19,26]
private noncomputable def box539 : List (Fin 29) := [2,7,9,14,15,24,27]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(116,box35),(319,box418),(406,box525),(29,box526),(29,box527),(116,box528),(87,box529),(116,box530),(58,box531),(58,box532),(145,box533),(29,box534),(29,box535),(29,box536),(87,box537),(29,box538),(29,box539)] [(29,box56)] 406
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box540 : List (Fin 29) := [1,2,8,14,19,25,28]
private noncomputable def pos90 := box540 :: pos88
private noncomputable def neg90 := box540 :: neg73
private noncomputable def mask90 := fullMask 1 box540 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box540 ||| a) eq88
private noncomputable def box541 : List (Fin 29) := [4,7,9,14,18,20,23]
private noncomputable def box542 : List (Fin 29) := [1,7,12,16,20,22,26]
private noncomputable def box543 : List (Fin 29) := [4,7,11,13,16,20,23]
private noncomputable def box544 : List (Fin 29) := [3,8,11,13,16,20,24]
private noncomputable def box545 : List (Fin 29) := [1,5,10,15,21,24,27]
private noncomputable def box546 : List (Fin 29) := [4,7,9,11,15,21,26]
private noncomputable def box547 : List (Fin 29) := [4,8,10,13,15,21,23]
private noncomputable def box548 : List (Fin 29) := [2,8,12,15,18,21,23]
private noncomputable def box549 : List (Fin 29) := [3,5,10,12,18,22,26]
private noncomputable def box550 : List (Fin 29) := [3,5,11,14,16,21,26]
private noncomputable def box551 : List (Fin 29) := [3,5,10,12,16,21,27]
private noncomputable def box552 : List (Fin 29) := [3,5,10,14,17,21,26]
private noncomputable def box553 : List (Fin 29) := [3,7,11,15,17,20,23]
private noncomputable def box554 : List (Fin 29) := [3,7,12,15,16,21,23]
private noncomputable def box555 : List (Fin 29) := [4,6,9,13,17,21,24]
private noncomputable def box556 : List (Fin 29) := [5,8,9,13,16,20,23]
private noncomputable def box557 : List (Fin 29) := [3,5,9,13,17,23,26]
private noncomputable def box558 : List (Fin 29) := [2,7,10,15,18,23,24]
private noncomputable def box559 : List (Fin 29) := [5,7,8,11,15,22,26]
private noncomputable def box560 : List (Fin 29) := [2,7,10,14,21,22,24]
private noncomputable def box561 : List (Fin 29) := [1,7,11,15,18,22,27]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(2001,box418),(290,box541),(4901,box540),(580,box542),(2001,box35),(2900,box12),(1102,box543),(232,box544),(319,box545),(1276,box546),(232,box547),(551,box548),(2059,box549),(319,box550),(580,box551),(261,box552),(841,box553),(232,box554),(2001,box555),(957,box556),(2378,box557),(319,box558),(29,box559),(1131,box560),(1102,box561)] [] 6902
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box562 : List (Fin 29) := [2,3,11,14,20,23,27]
private noncomputable def box563 : List (Fin 29) := [2,5,8,12,19,21,28]
private noncomputable def box564 : List (Fin 29) := [1,5,8,17,22,24,27]
private noncomputable def box565 : List (Fin 29) := [2,5,8,15,19,21,27]
private noncomputable def box566 : List (Fin 29) := [2,5,8,14,18,22,27]
private noncomputable def box567 : List (Fin 29) := [3,5,9,13,19,21,25]
private noncomputable def box568 : List (Fin 29) := [3,7,9,13,17,21,24]
private noncomputable def box569 : List (Fin 29) := [3,5,10,13,20,21,24]
private noncomputable def box570 : List (Fin 29) := [1,7,11,13,20,24,26]
private noncomputable def box571 : List (Fin 29) := [2,6,10,12,16,24,26]
private noncomputable def box572 : List (Fin 29) := [2,6,10,14,16,23,25]
private noncomputable def box573 : List (Fin 29) := [2,5,9,12,17,23,27]
private noncomputable def box574 : List (Fin 29) := [3,5,9,12,16,23,26]
private noncomputable def box575 : List (Fin 29) := [1,4,8,16,23,26,27]
private noncomputable def box576 : List (Fin 29) := [1,7,9,14,20,23,27]
private noncomputable def box577 : List (Fin 29) := [1,4,9,13,21,25,28]
private noncomputable def box578 : List (Fin 29) := [1,8,11,14,19,22,26]
private noncomputable def box579 : List (Fin 29) := [1,4,11,15,18,23,28]
private noncomputable def box580 : List (Fin 29) := [2,7,12,15,18,20,23]
private noncomputable def box581 : List (Fin 29) := [1,8,12,15,18,23,25]
private noncomputable def box582 : List (Fin 29) := [2,8,11,16,17,20,23]
private noncomputable def box583 : List (Fin 29) := [2,7,12,14,17,20,24]
private noncomputable def box584 : List (Fin 29) := [3,6,8,14,16,21,26]
private noncomputable def box585 : List (Fin 29) := [1,8,12,15,16,21,27]
private noncomputable def box586 : List (Fin 29) := [4,7,8,13,16,19,25]
private noncomputable def leaf92 : SignCertificate.Tree 29 := .leaf [(1943,box562),(1218,box563),(3422,box564),(3335,box565),(3799,box566),(812,box12),(14210,box35),(20300,box418),(3393,box567),(5771,box568),(6960,box569),(4176,box570),(5771,box571),(2291,box572),(2088,box573),(11107,box574),(319,box575),(4930,box576),(8033,box577),(7801,box578),(5771,box579),(5046,box580),(406,box581),(1421,box582),(8410,box583),(6148,box584),(464,box585),(6989,box586)] [] 35322
private theorem checked92 : leaf92.checkCount tally 6 376740 mask90 pos90 neg73 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf92 thresholdOK eq90 checked92
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg73 := SignCertificate.splitExcludes box540 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg73 := SignCertificate.splitExcludes box525 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg73 := SignCertificate.splitExcludes box509 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos82 neg73 := SignCertificate.splitExcludes box495 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 28 6 pos80 neg73 := SignCertificate.splitExcludes box473 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 28 6 pos78 neg73 := SignCertificate.splitExcludes box458 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 28 6 pos76 neg73 := SignCertificate.splitExcludes box443 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 28 6 pos74 neg73 := SignCertificate.splitExcludes box426 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.splitExcludes box419 (by decide) ok76 ok75
private noncomputable def box587 : List (Fin 29) := [2,5,7,9,12,16,28]
private noncomputable def pos93 := box587 :: pos73
private noncomputable def neg93 := box587 :: neg8
private noncomputable def mask93 := fullMask 1 box587 ||| mask73
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box587 ||| a) eq73
private noncomputable def box588 : List (Fin 29) := [1,6,14,18,21,23,26]
private noncomputable def box589 : List (Fin 29) := [3,8,13,14,16,23,24]
private noncomputable def box590 : List (Fin 29) := [3,8,12,15,19,21,23]
private noncomputable def box591 : List (Fin 29) := [3,6,10,15,19,23,24]
private noncomputable def box592 : List (Fin 29) := [3,8,10,17,21,22,23]
private noncomputable def box593 : List (Fin 29) := [3,6,12,14,19,22,24]
private noncomputable def box594 : List (Fin 29) := [3,8,11,14,17,22,24]
private noncomputable def box595 : List (Fin 29) := [3,9,11,14,20,22,23]
private noncomputable def box596 : List (Fin 29) := [1,8,14,15,20,23,26]
private noncomputable def box597 : List (Fin 29) := [1,8,13,18,20,22,26]
private noncomputable def box598 : List (Fin 29) := [1,10,13,15,21,22,26]
private noncomputable def box599 : List (Fin 29) := [4,8,10,15,17,20,24]
private noncomputable def box600 : List (Fin 29) := [4,8,10,14,18,22,23]
private noncomputable def box601 : List (Fin 29) := [3,8,10,14,18,20,25]
private noncomputable def leaf94 : SignCertificate.Tree 29 := .leaf [(290,box588),(1044,box35),(1218,box587),(29,box589),(58,box590),(493,box591),(29,box592),(261,box593),(145,box594),(29,box595),(232,box596),(377,box597),(319,box598),(116,box599),(58,box600),(174,box12),(174,box601)] [] 1218
private theorem checked94 : leaf94.checkCount tally 6 376740 mask73 pos73 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 28 6 pos73 neg93 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf94 thresholdOK eq73 checked94
private noncomputable def box602 : List (Fin 29) := [0,1,9,12,17,27,28]
private noncomputable def pos95 := box602 :: pos93
private noncomputable def neg95 := box602 :: neg8
private noncomputable def mask95 : Nat := unionDigits% 29 1 1 mask23 [0,9,10,13,17,19,28] [2,4,7,10,15,21,25] [3,7,9,10,13,16,21] [1,5,6,9,13,22,28] [1,3,5,11,17,21,28] [0,6,10,15,18,22,28] [2,5,7,9,12,16,28] [0,1,9,12,17,27,28]
private theorem cached95 : fullMask 1 box602 ||| mask93 = mask95 := by decide +kernel
private theorem eq95 : fullUnion 1 pos95 = mask95 := (congrArg (fun a => fullMask 1 box602 ||| a) eq93).trans cached95
private noncomputable def box603 : List (Fin 29) := [3,8,11,15,20,21,23]
private noncomputable def box604 : List (Fin 29) := [2,5,10,14,21,23,26]
private noncomputable def box605 : List (Fin 29) := [2,5,14,16,19,23,25]
private noncomputable def box606 : List (Fin 29) := [2,5,12,15,19,22,26]
private noncomputable def box607 : List (Fin 29) := [4,7,10,13,16,21,25]
private noncomputable def box608 : List (Fin 29) := [4,7,12,15,16,20,24]
private noncomputable def box609 : List (Fin 29) := [4,7,11,16,18,20,23]
private noncomputable def box610 : List (Fin 29) := [4,8,10,14,17,20,24]
private noncomputable def box611 : List (Fin 29) := [5,7,10,13,18,20,24]
private noncomputable def box612 : List (Fin 29) := [3,5,8,16,20,22,26]
private noncomputable def box613 : List (Fin 29) := [3,6,11,15,18,22,24]
private noncomputable def box614 : List (Fin 29) := [4,6,10,13,19,22,24]
private noncomputable def box615 : List (Fin 29) := [2,7,13,14,18,22,25]
private noncomputable def box616 : List (Fin 29) := [2,6,11,16,18,23,25]
private noncomputable def box617 : List (Fin 29) := [2,7,8,15,20,23,26]
private noncomputable def box618 : List (Fin 29) := [2,7,11,14,19,22,25]
private noncomputable def box619 : List (Fin 29) := [4,6,8,13,19,23,25]
private noncomputable def box620 : List (Fin 29) := [5,8,11,14,16,21,23]
private noncomputable def box621 : List (Fin 29) := [4,7,10,13,18,21,24]
private noncomputable def box622 : List (Fin 29) := [3,5,11,14,18,23,25]
private noncomputable def box623 : List (Fin 29) := [3,6,10,14,19,21,25]
private noncomputable def leaf96 : SignCertificate.Tree 29 := .leaf [(5887,box602),(174,box603),(406,box604),(899,box605),(348,box606),(1015,box607),(899,box608),(58,box609),(1508,box270),(899,box610),(232,box611),(2088,box612),(1421,box613),(1160,box614),(377,box615),(319,box616),(1537,box617),(493,box618),(580,box619),(609,box620),(1276,box621),(1305,box622),(899,box623)] [] 5887
private theorem checked96 : leaf96.checkCount tally 6 376740 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 28 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box624 : List (Fin 29) := [0,1,6,16,21,26,28]
private noncomputable def pos97 := box624 :: pos95
private noncomputable def neg97 := box624 :: neg8
private noncomputable def mask97 := fullMask 1 box624 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box624 ||| a) eq95
private noncomputable def box625 : List (Fin 29) := [4,7,11,13,18,20,24]
private noncomputable def box626 : List (Fin 29) := [4,8,12,14,17,20,23]
private noncomputable def box627 : List (Fin 29) := [3,8,12,13,15,23,25]
private noncomputable def box628 : List (Fin 29) := [2,5,10,14,19,22,27]
private noncomputable def box629 : List (Fin 29) := [3,5,9,12,18,23,27]
private noncomputable def box630 : List (Fin 29) := [3,5,10,12,17,23,27]
private noncomputable def box631 : List (Fin 29) := [3,7,10,12,19,22,25]
private noncomputable def box632 : List (Fin 29) := [4,8,11,12,15,22,25]
private noncomputable def box633 : List (Fin 29) := [4,7,12,15,17,19,24]
private noncomputable def box634 : List (Fin 29) := [4,9,12,15,17,19,23]
private noncomputable def box635 : List (Fin 29) := [5,8,12,14,17,19,23]
private noncomputable def box636 : List (Fin 29) := [3,7,9,13,18,22,25]
private noncomputable def box637 : List (Fin 29) := [3,8,10,14,17,22,24]
private noncomputable def box638 : List (Fin 29) := [2,9,10,13,19,23,25]
private noncomputable def box639 : List (Fin 29) := [2,5,9,15,18,23,27]
private noncomputable def box640 : List (Fin 29) := [3,7,9,13,15,22,27]
private noncomputable def box641 : List (Fin 29) := [3,8,11,13,15,21,26]
private noncomputable def box642 : List (Fin 29) := [5,7,11,13,15,20,25]
private noncomputable def box643 : List (Fin 29) := [3,9,12,14,17,20,24]
private noncomputable def box644 : List (Fin 29) := [5,8,11,12,17,20,24]
private noncomputable def leaf98 : SignCertificate.Tree 29 := .leaf [(6496,box624),(2378,box625),(1682,box626),(435,box627),(1885,box628),(406,box629),(145,box630),(957,box631),(464,box632),(928,box35),(725,box633),(116,box634),(232,box635),(957,box636),(2059,box637),(1450,box638),(2755,box639),(174,box640),(725,box641),(1102,box642),(435,box643),(696,box644)] [(928,box4),(203,box418)] 6293
private theorem checked98 : leaf98.checkCount tally 6 376740 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 28 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box645 : List (Fin 29) := [2,5,10,13,15,20,22]
private noncomputable def pos99 := box645 :: pos97
private noncomputable def neg99 := box645 :: neg8
private noncomputable def mask99 := fullMask 1 box645 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box645 ||| a) eq97
private noncomputable def box646 : List (Fin 29) := [1,6,11,17,21,24,26]
private noncomputable def box647 : List (Fin 29) := [1,7,9,13,20,24,28]
private noncomputable def box648 : List (Fin 29) := [1,7,9,12,19,27,28]
private noncomputable def box649 : List (Fin 29) := [3,6,8,13,18,23,26]
private noncomputable def box650 : List (Fin 29) := [3,7,8,15,18,21,26]
private noncomputable def box651 : List (Fin 29) := [1,6,8,15,19,26,28]
private noncomputable def box652 : List (Fin 29) := [1,7,8,17,19,24,28]
private noncomputable def box653 : List (Fin 29) := [1,8,10,14,18,23,28]
private noncomputable def box654 : List (Fin 29) := [3,8,9,11,17,24,26]
private noncomputable def box655 : List (Fin 29) := [1,7,9,18,23,24,26]
private noncomputable def box656 : List (Fin 29) := [1,4,9,16,21,25,28]
private noncomputable def box657 : List (Fin 29) := [3,7,8,12,16,22,28]
private noncomputable def box658 : List (Fin 29) := [1,7,9,14,18,25,28]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(87,box646),(1566,box35),(2726,box645),(435,box647),(29,box648),(319,box649),(174,box650),(174,box651),(261,box652),(87,box653),(464,box12),(290,box278),(493,box654),(290,box655),(174,box656),(348,box657),(493,box658)] [] 2030
private theorem checked100 : leaf100.checkCount tally 6 376740 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box659 : List (Fin 29) := [3,5,7,9,14,22,24]
private noncomputable def pos101 := box659 :: pos99
private noncomputable def neg101 := box659 :: neg8
private noncomputable def mask101 := fullMask 1 box659 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box659 ||| a) eq99
private noncomputable def box660 : List (Fin 29) := [2,8,12,14,16,20,27]
private noncomputable def box661 : List (Fin 29) := [1,6,12,16,17,23,28]
private noncomputable def box662 : List (Fin 29) := [1,9,12,15,18,23,26]
private noncomputable def box663 : List (Fin 29) := [1,8,12,16,19,21,27]
private noncomputable def box664 : List (Fin 29) := [2,8,10,13,20,21,26]
private noncomputable def box665 : List (Fin 29) := [2,6,11,14,16,21,28]
private noncomputable def box666 : List (Fin 29) := [2,6,13,16,17,21,26]
private noncomputable def box667 : List (Fin 29) := [1,6,13,15,18,22,28]
private noncomputable def box668 : List (Fin 29) := [4,8,10,15,18,20,23]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(174,box35),(203,box659),(29,box660),(58,box661),(58,box662),(29,box663),(116,box664),(29,box12),(29,box665),(29,box666),(58,box667),(29,box668)] [] 203
private theorem checked102 : leaf102.checkCount tally 6 376740 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box669 : List (Fin 29) := [3,7,9,12,14,17,23]
private noncomputable def pos103 := box669 :: pos101
private noncomputable def neg103 := box669 :: neg8
private noncomputable def mask103 := fullMask 1 box669 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box669 ||| a) eq101
private noncomputable def box670 : List (Fin 29) := [1,6,10,15,20,22,28]
private noncomputable def box671 : List (Fin 29) := [2,5,10,16,20,24,25]
private noncomputable def box672 : List (Fin 29) := [1,5,13,16,21,24,26]
private noncomputable def box673 : List (Fin 29) := [2,6,10,15,19,21,26]
private noncomputable def box674 : List (Fin 29) := [2,6,8,16,21,22,26]
private noncomputable def box675 : List (Fin 29) := [2,5,8,14,19,22,28]
private noncomputable def box676 : List (Fin 29) := [1,5,8,13,21,26,28]
private noncomputable def box677 : List (Fin 29) := [2,5,8,13,21,22,28]
private noncomputable def box678 : List (Fin 29) := [1,6,11,16,20,24,26]
private noncomputable def box679 : List (Fin 29) := [2,7,10,14,16,24,26]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(87,box670),(174,box35),(232,box669),(29,box671),(58,box672),(29,box12),(29,box673),(29,box674),(29,box675),(29,box676),(58,box677),(29,box678),(29,box679)] [] 203
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box680 : List (Fin 29) := [1,4,6,14,15,22,28]
private noncomputable def pos105 := box680 :: pos103
private noncomputable def neg105 := box680 :: neg8
private noncomputable def mask105 := fullMask 1 box680 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box680 ||| a) eq103
private noncomputable def box681 : List (Fin 29) := [2,8,9,12,18,23,26]
private noncomputable def box682 : List (Fin 29) := [2,7,11,13,18,21,26]
private noncomputable def box683 : List (Fin 29) := [3,7,11,16,19,21,23]
private noncomputable def box684 : List (Fin 29) := [3,10,11,13,17,21,24]
private noncomputable def box685 : List (Fin 29) := [3,8,10,12,18,21,25]
private noncomputable def box686 : List (Fin 29) := [3,9,10,13,19,21,24]
private noncomputable def box687 : List (Fin 29) := [2,8,12,16,17,20,25]
private noncomputable def box688 : List (Fin 29) := [2,7,10,16,19,23,24]
private noncomputable def box689 : List (Fin 29) := [3,7,9,15,17,21,25]
private noncomputable def box690 : List (Fin 29) := [2,8,10,13,16,23,26]
private noncomputable def box691 : List (Fin 29) := [3,7,8,13,19,21,26]
private noncomputable def box692 : List (Fin 29) := [5,8,10,13,17,19,24]
private noncomputable def box693 : List (Fin 29) := [3,5,10,13,18,22,26]
private noncomputable def box694 : List (Fin 29) := [2,5,9,16,18,23,26]
private noncomputable def box695 : List (Fin 29) := [3,7,9,16,18,20,25]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(493,box12),(928,box35),(1421,box680),(609,box681),(232,box682),(203,box683),(58,box684),(203,box685),(493,box686),(116,box687),(174,box688),(87,box689),(145,box690),(145,box691),(203,box692),(145,box693),(145,box694),(87,box695)] [] 1421
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box696 : List (Fin 29) := [3,5,8,12,16,21,24]
private noncomputable def pos107 := box696 :: pos105
private noncomputable def neg107 := box696 :: neg8
private noncomputable def mask107 := fullMask 1 box696 ||| mask105
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box696 ||| a) eq105
private noncomputable def box697 : List (Fin 29) := [7,10,13,14,15,20,22]
private noncomputable def box698 : List (Fin 29) := [2,7,10,13,15,22,28]
private noncomputable def box699 : List (Fin 29) := [1,7,12,15,18,23,26]
private noncomputable def box700 : List (Fin 29) := [2,6,10,15,17,20,27]
private noncomputable def box701 : List (Fin 29) := [2,6,9,14,18,22,26]
private noncomputable def box702 : List (Fin 29) := [1,6,10,13,19,23,28]
private noncomputable def box703 : List (Fin 29) := [1,6,9,14,19,23,28]
private noncomputable def box704 : List (Fin 29) := [1,8,10,14,20,23,26]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(29,box697),(203,box696),(203,box35),(58,box698),(58,box699),(29,box700),(116,box701),(58,box702),(58,box703),(29,box704)] [] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box705 : List (Fin 29) := [1,3,10,12,20,23,26]
private noncomputable def pos109 := box705 :: pos107
private noncomputable def neg109 := box705 :: neg8
private noncomputable def mask109 := fullMask 1 box705 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box705 ||| a) eq107
private noncomputable def box706 : List (Fin 29) := [5,8,9,14,16,20,24]
private noncomputable def box707 : List (Fin 29) := [5,6,9,15,17,21,24]
private noncomputable def box708 : List (Fin 29) := [4,6,9,14,19,21,24]
private noncomputable def box709 : List (Fin 29) := [2,5,8,13,18,22,28]
private noncomputable def box710 : List (Fin 29) := [2,7,8,13,16,22,28]
private noncomputable def box711 : List (Fin 29) := [5,7,12,13,15,18,25]
private noncomputable def box712 : List (Fin 29) := [6,8,11,14,16,19,22]
private noncomputable def box713 : List (Fin 29) := [5,7,9,14,18,21,23]
private noncomputable def box714 : List (Fin 29) := [2,6,7,14,18,22,28]
private noncomputable def box715 : List (Fin 29) := [5,8,10,15,16,18,24]
private noncomputable def box716 : List (Fin 29) := [1,7,9,15,18,22,28]
private noncomputable def box717 : List (Fin 29) := [5,7,11,15,16,18,24]
private noncomputable def box718 : List (Fin 29) := [3,7,9,14,16,18,28]
private noncomputable def box719 : List (Fin 29) := [2,8,9,14,15,21,28]
private noncomputable def box720 : List (Fin 29) := [2,6,9,15,18,21,26]
private noncomputable def box721 : List (Fin 29) := [4,7,9,13,15,22,25]
private noncomputable def box722 : List (Fin 29) := [2,6,13,15,18,22,24]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(464,box35),(580,box705),(87,box706),(145,box707),(87,box708),(145,box709),(174,box710),(87,box711),(58,box712),(29,box713),(116,box714),(145,box12),(29,box715),(29,box716),(87,box717),(29,box718),(116,box719),(29,box720),(58,box721),(29,box722)] [] 609
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box723 : List (Fin 29) := [3,7,10,14,16,20,23]
private noncomputable def pos111 := box723 :: pos109
private noncomputable def neg111 := box723 :: neg8
private noncomputable def mask111 : Nat := unionDigits% 29 1 1 mask95 [0,1,6,16,21,26,28] [2,5,10,13,15,20,22] [3,5,7,9,14,22,24] [3,7,9,12,14,17,23] [1,4,6,14,15,22,28] [3,5,8,12,16,21,24] [1,3,10,12,20,23,26] [3,7,10,14,16,20,23]
private theorem cached111 : fullMask 1 box723 ||| mask109 = mask111 := by decide +kernel
private theorem eq111 : fullUnion 1 pos111 = mask111 := (congrArg (fun a => fullMask 1 box723 ||| a) eq109).trans cached111
private noncomputable def box724 : List (Fin 29) := [5,6,9,11,13,24,26]
private noncomputable def box725 : List (Fin 29) := [2,6,9,12,15,22,28]
private noncomputable def box726 : List (Fin 29) := [2,5,8,13,19,24,26]
private noncomputable def box727 : List (Fin 29) := [1,7,9,13,18,22,28]
private noncomputable def box728 : List (Fin 29) := [1,8,11,13,16,21,28]
private noncomputable def box729 : List (Fin 29) := [1,5,10,15,18,22,28]
private noncomputable def box730 : List (Fin 29) := [1,5,8,15,18,24,28]
private noncomputable def box731 : List (Fin 29) := [1,8,11,14,18,21,26]
private noncomputable def box732 : List (Fin 29) := [3,6,10,12,15,22,26]
private noncomputable def box733 : List (Fin 29) := [1,8,12,15,18,21,25]
private noncomputable def box734 : List (Fin 29) := [1,5,9,15,22,24,26]
private noncomputable def box735 : List (Fin 29) := [2,4,8,12,18,23,28]
private noncomputable def box736 : List (Fin 29) := [2,6,12,13,21,22,24]
private noncomputable def box737 : List (Fin 29) := [5,6,9,13,17,20,24]
private noncomputable def box738 : List (Fin 29) := [3,6,9,12,17,21,26]
private noncomputable def box739 : List (Fin 29) := [2,5,8,14,21,22,26]
private noncomputable def box740 : List (Fin 29) := [2,6,9,13,15,21,28]
private noncomputable def box741 : List (Fin 29) := [2,6,8,13,18,23,26]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(116,box724),(812,box35),(203,box12),(783,box723),(29,box725),(203,box726),(232,box727),(29,box728),(174,box729),(116,box730),(58,box731),(58,box732),(203,box733),(203,box734),(203,box735),(145,box736),(29,box737),(174,box738),(174,box739),(232,box740),(29,box741)] [] 1015
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box742 : List (Fin 29) := [1,6,8,10,22,25,26]
private noncomputable def box743 : List (Fin 29) := [1,6,8,10,16,24,28]
private noncomputable def box744 : List (Fin 29) := [1,6,7,16,21,23,25]
private noncomputable def box745 : List (Fin 29) := [1,6,7,15,19,23,26]
private noncomputable def box746 : List (Fin 29) := [2,5,8,10,14,23,28]
private noncomputable def box747 : List (Fin 29) := [6,8,9,14,17,18,20]
private noncomputable def box748 : List (Fin 29) := [6,8,10,11,13,21,22]
private noncomputable def box749 : List (Fin 29) := [0,6,15,17,21,25,26]
private noncomputable def box750 : List (Fin 29) := [0,7,8,19,22,23,28]
private noncomputable def box751 : List (Fin 29) := [2,4,5,14,17,25,27]
private noncomputable def box752 : List (Fin 29) := [2,4,5,15,17,24,27]
private noncomputable def box753 : List (Fin 29) := [3,5,13,16,17,21,22]
private noncomputable def box754 : List (Fin 29) := [2,3,11,14,17,20,27]
private noncomputable def box755 : List (Fin 29) := [3,4,9,13,17,20,26]
private noncomputable def box756 : List (Fin 29) := [3,4,11,12,17,20,26]
private noncomputable def box757 : List (Fin 29) := [2,3,11,15,19,20,26]
private noncomputable def box758 : List (Fin 29) := [0,10,12,16,19,24,26]
private noncomputable def box759 : List (Fin 29) := [1,5,12,13,18,24,25]
private noncomputable def box760 : List (Fin 29) := [0,9,11,13,20,25,27]
private noncomputable def box761 : List (Fin 29) := [1,5,13,15,16,24,25]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(58,box742),(5539,box743),(2175,box744),(3364,box745),(2726,box746),(3393,box747),(6032,box748),(638,box749),(10208,box750),(4756,box751),(1479,box752),(2175,box753),(8729,box754),(2088,box755),(7424,box756),(783,box757),(4118,box758),(2871,box759),(3509,box760),(4466,box761)] [] 18473
private theorem checked113 : leaf113.checkCount tally 6 376740 mask111 pos111 neg8 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq111 checked113
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg8 := SignCertificate.splitExcludes box723 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg8 := SignCertificate.splitExcludes box705 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos105 neg8 := SignCertificate.splitExcludes box696 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg8 := SignCertificate.splitExcludes box680 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg8 := SignCertificate.splitExcludes box669 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos99 neg8 := SignCertificate.splitExcludes box659 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 28 6 pos97 neg8 := SignCertificate.splitExcludes box645 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 28 6 pos95 neg8 := SignCertificate.splitExcludes box624 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 28 6 pos93 neg8 := SignCertificate.splitExcludes box602 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 28 6 pos73 neg8 := SignCertificate.splitExcludes box587 (by decide) ok95 ok94
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg8 := SignCertificate.splitExcludes box418 (by decide) ok93 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg8 := SignCertificate.splitExcludes box405 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg8 := SignCertificate.splitExcludes box394 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg8 := SignCertificate.splitExcludes box382 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos25 neg8 := SignCertificate.splitExcludes box375 (by decide) ok67 ok66
private theorem ok25 : SignCertificate.Excludes 28 6 pos23 neg8 := SignCertificate.splitExcludes box94 (by decide) ok65 ok26
private theorem ok23 : SignCertificate.Excludes 28 6 pos21 neg8 := SignCertificate.splitExcludes box86 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 28 6 pos19 neg8 := SignCertificate.splitExcludes box78 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 28 6 pos15 neg8 := SignCertificate.splitExcludes box68 (by decide) ok21 ok20
private theorem ok15 : SignCertificate.Excludes 28 6 pos13 neg8 := SignCertificate.splitExcludes box56 (by decide) ok19 ok16
private theorem ok13 : SignCertificate.Excludes 28 6 pos11 neg8 := SignCertificate.splitExcludes box46 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg8 := SignCertificate.splitExcludes box41 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos0 neg8 := SignCertificate.splitExcludes box36 (by decide) ok11 ok10
private noncomputable def box762 : List (Fin 29) := [2,6,9,11,16,19,21]
private noncomputable def pos114 := box762 :: pos8
private noncomputable def neg114 := box762 :: seedNeg
private noncomputable def mask114 := fullMask 1 box762 ||| mask8
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box762 ||| a) eq8
private noncomputable def box763 : List (Fin 29) := [1,4,8,14,18,23,26]
private noncomputable def pos115 := box763 :: pos8
private noncomputable def neg115 := box763 :: neg114
private noncomputable def mask115 := fullMask 1 box763 ||| mask8
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box763 ||| a) eq8
private noncomputable def box764 : List (Fin 29) := [3,5,12,13,19,25,26]
private noncomputable def box765 : List (Fin 29) := [4,5,11,13,15,24,28]
private noncomputable def box766 : List (Fin 29) := [3,5,12,15,22,24,25]
private noncomputable def box767 : List (Fin 29) := [3,9,10,12,15,22,28]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(203,box12),(203,box762),(290,box763),(29,box764),(29,box765),(29,box766),(58,box767)] [] 203
private theorem checked116 : leaf116.checkCount tally 6 376740 mask8 pos8 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos8 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq8 checked116
private noncomputable def box768 : List (Fin 29) := [0,1,14,15,25,27,28]
private noncomputable def pos117 := box768 :: pos115
private noncomputable def neg117 := box768 :: neg114
private noncomputable def mask117 := fullMask 1 box768 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box768 ||| a) eq115
private noncomputable def box769 : List (Fin 29) := [4,5,11,13,18,24,26]
private noncomputable def box770 : List (Fin 29) := [4,5,8,17,22,23,26]
private noncomputable def box771 : List (Fin 29) := [4,5,13,18,21,23,24]
private noncomputable def box772 : List (Fin 29) := [4,7,8,13,19,23,26]
private noncomputable def box773 : List (Fin 29) := [5,7,8,13,17,23,26]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(203,box768),(406,box762),(58,box769),(87,box770),(29,box771),(29,box772),(29,box773)] [] 203
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box774 : List (Fin 29) := [3,4,8,13,15,22,25]
private noncomputable def pos119 := box774 :: pos117
private noncomputable def neg119 := box774 :: neg114
private noncomputable def mask119 := fullMask 1 box774 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box774 ||| a) eq117
private noncomputable def box775 : List (Fin 29) := [1,8,10,14,17,27,28]
private noncomputable def box776 : List (Fin 29) := [1,5,11,14,22,26,28]
private noncomputable def box777 : List (Fin 29) := [1,4,10,18,22,26,28]
private noncomputable def box778 : List (Fin 29) := [1,10,14,17,18,25,26]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(406,box12),(464,box774),(406,box762),(29,box775),(58,box379),(87,box776),(203,box777),(29,box778)] [] 406
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box779 : List (Fin 29) := [1,3,5,15,23,25,28]
private noncomputable def pos121 := box779 :: pos119
private noncomputable def neg121 := box779 :: neg114
private noncomputable def mask121 := fullMask 1 box779 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box779 ||| a) eq119
private noncomputable def box780 : List (Fin 29) := [4,8,10,12,14,24,26]
private noncomputable def box781 : List (Fin 29) := [4,9,11,12,14,22,26]
private noncomputable def box782 : List (Fin 29) := [4,9,10,14,16,18,26]
private noncomputable def box783 : List (Fin 29) := [5,8,12,14,17,18,24]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(290,box762),(203,box779),(203,box12),(58,box780),(29,box781),(29,box782),(29,box783)] [] 203
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box784 : List (Fin 29) := [1,3,10,14,18,25,27]
private noncomputable def pos123 := box784 :: pos121
private noncomputable def neg123 := box784 :: neg114
private noncomputable def mask123 := fullMask 1 box784 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box784 ||| a) eq121
private noncomputable def box785 : List (Fin 29) := [3,5,10,13,17,23,26]
private noncomputable def box786 : List (Fin 29) := [4,5,7,15,19,24,26]
private noncomputable def box787 : List (Fin 29) := [4,5,12,13,15,24,26]
private noncomputable def box788 : List (Fin 29) := [4,5,8,13,18,24,26]
private noncomputable def box789 : List (Fin 29) := [4,5,8,15,21,23,25]
private noncomputable def box790 : List (Fin 29) := [4,5,8,14,19,22,26]
private noncomputable def box791 : List (Fin 29) := [4,5,11,14,15,23,26]
private noncomputable def box792 : List (Fin 29) := [4,7,8,12,15,24,26]
private noncomputable def box793 : List (Fin 29) := [3,5,7,13,17,23,28]
private noncomputable def box794 : List (Fin 29) := [1,8,13,15,17,23,26]
private noncomputable def box795 : List (Fin 29) := [0,8,13,15,23,25,28]
private noncomputable def box796 : List (Fin 29) := [0,8,13,19,22,23,28]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(667,box762),(522,box784),(29,box785),(87,box786),(58,box787),(87,box788),(29,box789),(116,box790),(116,box791),(29,box792),(87,box793),(348,box12),(87,box794),(58,box795),(203,box796)] [] 609
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box797 : List (Fin 29) := [0,8,13,15,17,25,27]
private noncomputable def pos125 := box797 :: pos123
private noncomputable def neg125 := box797 :: neg114
private noncomputable def mask125 : Nat := unionDigits% 29 1 1 seedMask [0,4,7,11,22,25,28] [0,4,11,17,19,25,27] [1,4,8,14,18,23,26] [0,1,14,15,25,27,28] [3,4,8,13,15,22,25] [1,3,5,15,23,25,28] [1,3,10,14,18,25,27] [0,8,13,15,17,25,27]
private theorem cached125 : fullMask 1 box797 ||| mask123 = mask125 := by decide +kernel
private theorem eq125 : fullUnion 1 pos125 = mask125 := (congrArg (fun a => fullMask 1 box797 ||| a) eq123).trans cached125
private noncomputable def box798 : List (Fin 29) := [3,4,7,14,18,25,28]
private noncomputable def box799 : List (Fin 29) := [1,6,10,13,20,22,28]
private noncomputable def box800 : List (Fin 29) := [3,5,10,15,18,21,25]
private noncomputable def box801 : List (Fin 29) := [3,5,10,13,18,23,25]
private noncomputable def box802 : List (Fin 29) := [1,4,10,14,23,26,28]
private noncomputable def box803 : List (Fin 29) := [1,4,13,15,20,25,28]
private noncomputable def box804 : List (Fin 29) := [1,4,12,15,22,24,28]
private noncomputable def box805 : List (Fin 29) := [3,5,8,12,18,22,27]
private noncomputable def box806 : List (Fin 29) := [4,5,8,13,18,22,26]
private noncomputable def box807 : List (Fin 29) := [1,5,10,14,20,24,28]
private noncomputable def box808 : List (Fin 29) := [1,7,8,14,20,23,28]
private noncomputable def box809 : List (Fin 29) := [3,5,8,14,18,23,26]
private noncomputable def box810 : List (Fin 29) := [3,5,7,14,20,24,26]
private noncomputable def box811 : List (Fin 29) := [1,4,10,18,20,25,28]
private noncomputable def box812 : List (Fin 29) := [1,7,13,15,18,22,26]
private noncomputable def box813 : List (Fin 29) := [0,4,14,22,23,26,28]
private noncomputable def box814 : List (Fin 29) := [1,7,13,15,21,22,25]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(58,box798),(29,box799),(754,box12),(145,box800),(406,box801),(1885,box762),(609,box802),(29,box803),(522,box804),(87,box805),(232,box806),(783,box797),(87,box807),(116,box808),(406,box809),(261,box810),(87,box811),(29,box812),(87,box813),(116,box814)] [] 1624
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box815 : List (Fin 29) := [1,8,11,12,14,23,28]
private noncomputable def box816 : List (Fin 29) := [1,8,10,15,17,23,25]
private noncomputable def box817 : List (Fin 29) := [1,8,10,14,20,21,25]
private noncomputable def box818 : List (Fin 29) := [2,4,5,15,21,26,28]
private noncomputable def box819 : List (Fin 29) := [3,4,5,12,21,26,28]
private noncomputable def box820 : List (Fin 29) := [0,8,13,17,20,23,28]
private noncomputable def box821 : List (Fin 29) := [0,8,13,20,22,25,26]
private noncomputable def box822 : List (Fin 29) := [0,2,14,21,26,27,28]
private noncomputable def box823 : List (Fin 29) := [4,7,10,12,13,20,23]
private noncomputable def box824 : List (Fin 29) := [1,7,14,16,17,20,25]
private noncomputable def box825 : List (Fin 29) := [1,6,7,19,20,23,27]
private noncomputable def box826 : List (Fin 29) := [3,5,8,14,18,19,26]
private noncomputable def box827 : List (Fin 29) := [3,5,11,13,16,18,26]
private noncomputable def box828 : List (Fin 29) := [3,5,10,14,16,19,25]
private noncomputable def box829 : List (Fin 29) := [3,5,11,15,18,19,23]
private noncomputable def box830 : List (Fin 29) := [3,5,10,12,16,19,26]
private noncomputable def box831 : List (Fin 29) := [3,4,7,13,18,24,27]
private noncomputable def box832 : List (Fin 29) := [0,4,14,15,25,27,28]
private noncomputable def box833 : List (Fin 29) := [3,4,7,14,15,24,28]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(1740,box815),(4785,box816),(3248,box817),(3596,box818),(1479,box819),(1682,box820),(377,box821),(290,box822),(1798,box823),(638,box824),(8120,box12),(145,box825),(2610,box826),(1740,box827),(261,box828),(406,box829),(464,box830),(6670,box762),(1914,box831),(87,box832),(1682,box833)] [] 10556
private theorem checked127 : leaf127.checkCount tally 6 376740 mask125 pos125 neg114 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq125 checked127
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg114 := SignCertificate.splitExcludes box797 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg114 := SignCertificate.splitExcludes box784 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg114 := SignCertificate.splitExcludes box779 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg114 := SignCertificate.splitExcludes box774 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg114 := SignCertificate.splitExcludes box768 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos8 neg114 := SignCertificate.splitExcludes box763 (by decide) ok117 ok116
private noncomputable def box834 : List (Fin 29) := [3,5,7,9,13,17,21]
private noncomputable def pos128 := box834 :: pos114
private noncomputable def neg128 := box834 :: seedNeg
private noncomputable def mask128 := fullMask 1 box834 ||| mask114
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box834 ||| a) eq114
private noncomputable def box835 : List (Fin 29) := [1,4,12,15,23,26,28]
private noncomputable def box836 : List (Fin 29) := [2,8,10,14,18,24,26]
private noncomputable def box837 : List (Fin 29) := [2,9,11,14,18,22,26]
private noncomputable def box838 : List (Fin 29) := [1,7,11,15,19,23,28]
private noncomputable def box839 : List (Fin 29) := [2,4,15,18,23,24,26]
private noncomputable def box840 : List (Fin 29) := [2,9,10,15,19,22,26]
private noncomputable def box841 : List (Fin 29) := [1,8,14,17,22,23,26]
private noncomputable def box842 : List (Fin 29) := [1,4,11,19,22,25,28]
private noncomputable def box843 : List (Fin 29) := [1,4,11,18,23,25,28]
private noncomputable def box844 : List (Fin 29) := [2,4,10,15,19,24,28]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(203,box12),(232,box834),(29,box835),(29,box836),(58,box837),(58,box838),(29,box839),(29,box840),(29,box841),(58,box842),(29,box843),(29,box844),(29,box101)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask114 pos114 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos114 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq114 checked129
private noncomputable def box845 : List (Fin 29) := [1,3,5,8,14,22,28]
private noncomputable def pos130 := box845 :: pos128
private noncomputable def neg130 := box845 :: seedNeg
private noncomputable def mask130 := fullMask 1 box845 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box845 ||| a) eq128
private noncomputable def box846 : List (Fin 29) := [2,7,11,17,18,22,26]
private noncomputable def box847 : List (Fin 29) := [4,10,13,15,17,19,25]
private noncomputable def box848 : List (Fin 29) := [2,9,12,14,19,21,26]
private noncomputable def box849 : List (Fin 29) := [6,9,11,15,19,21,23]
private noncomputable def box850 : List (Fin 29) := [2,8,11,13,19,23,26]
private noncomputable def box851 : List (Fin 29) := [4,7,10,14,19,21,25]
private noncomputable def box852 : List (Fin 29) := [2,7,10,17,18,23,26]
private noncomputable def box853 : List (Fin 29) := [4,9,11,13,17,21,25]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(29,box846),(203,box845),(203,box12),(58,box847),(29,box848),(29,box849),(29,box837),(29,box850),(58,box851),(87,box852),(87,box853)] [] 203
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box854 : List (Fin 29) := [1,5,8,11,15,21,25]
private noncomputable def pos132 := box854 :: pos130
private noncomputable def neg132 := box854 :: seedNeg
private noncomputable def mask132 := fullMask 1 box854 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box854 ||| a) eq130
private noncomputable def box855 : List (Fin 29) := [3,4,10,14,18,23,28]
private noncomputable def box856 : List (Fin 29) := [3,4,9,15,19,23,28]
private noncomputable def box857 : List (Fin 29) := [3,10,13,18,19,22,23]
private noncomputable def box858 : List (Fin 29) := [2,10,13,15,17,19,28]
private noncomputable def box859 : List (Fin 29) := [4,7,13,15,17,19,26]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(377,box854),(145,box855),(29,box856),(203,box12),(29,box857),(29,box858),(29,box859)] [] 203
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 seedNeg := SignCertificate.splitExcludes box854 (by decide) region48 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 seedNeg := SignCertificate.splitExcludes box845 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box834 (by decide) ok130 ok129
private theorem ok114 : SignCertificate.Excludes 28 6 pos8 seedNeg := SignCertificate.splitExcludes box762 (by decide) ok128 ok115
private theorem ok8 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box35 (by decide) ok114 ok9
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box13 (by decide) ok8 ok1

theorem region49 : SignCertificate.Excludes 28 6 [[1,3,5,9,11,19,28],[2,5,8,11,14,18,22],[1,5,10,12,14,20,24],[0,5,8,10,20,24,28],[0,5,13,17,21,23,26],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,6,12,16,20,24,27]] := ok0

end MMSConjecture.N29K7
