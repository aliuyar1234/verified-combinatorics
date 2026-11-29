import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00037
import MMSConjecture.Certificates.N29K7.Part00038
import MMSConjecture.Certificates.N29K7.Part00039
import MMSConjecture.Certificates.N29K7.Part00040
import MMSConjecture.Certificates.N29K7.Part00041
import MMSConjecture.Certificates.N29K7.Part00043

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,4,8,11,14,19,27]
private noncomputable def box1 : List (Fin 29) := [0,3,8,11,20,26,28]
private noncomputable def box2 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box3 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box4 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box5 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box6 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box7 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box8 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box9 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8,box9]
private noncomputable def box10 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box10]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [0,4,12,14,18,20,28] [0,3,8,11,20,26,28] [1,4,8,11,14,19,27]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box11 : List (Fin 29) := [0,9,10,14,15,23,27]
private noncomputable def pos0 := box11 :: seedPos
private noncomputable def neg0 := box11 :: seedNeg
private noncomputable def mask0 := fullMask 1 box11 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box11 ||| a) seedEq
private noncomputable def box12 : List (Fin 29) := [1,5,7,12,17,21,25]
private noncomputable def pos1 := box12 :: seedPos
private noncomputable def neg1 := box12 :: neg0
private noncomputable def mask1 := fullMask 1 box12 ||| seedMask
private theorem eq1 : fullUnion 1 pos1 = mask1 := congrArg (fun a => fullMask 1 box12 ||| a) seedEq
private noncomputable def box13 : List (Fin 29) := [3,8,12,15,19,20,26]
private noncomputable def box14 : List (Fin 29) := [3,4,12,16,18,24,28]
private noncomputable def box15 : List (Fin 29) := [2,4,11,18,20,24,28]
private noncomputable def box16 : List (Fin 29) := [4,11,13,16,19,20,24]
private noncomputable def box17 : List (Fin 29) := [3,6,11,14,16,22,28]
private noncomputable def leaf2 : SignCertificate.Tree 29 := .leaf [(29,box13),(377,box12),(203,box11),(29,box14),(145,box15),(29,box16),(29,box17)] [] 203
private theorem checked2 : leaf2.checkCount tally 6 376740 seedMask seedPos neg1 := by decide +kernel
private theorem ok2 : SignCertificate.Excludes 28 6 seedPos neg1 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf2 thresholdOK seedEq checked2
private noncomputable def box18 : List (Fin 29) := [3,6,7,11,12,16,20]
private noncomputable def pos3 := box18 :: pos1
private noncomputable def neg3 := box18 :: neg0
private noncomputable def mask3 := fullMask 1 box18 ||| mask1
private theorem eq3 : fullUnion 1 pos3 = mask3 := congrArg (fun a => fullMask 1 box18 ||| a) eq1
private noncomputable def box19 : List (Fin 29) := [2,4,10,17,20,25,28]
private noncomputable def box20 : List (Fin 29) := [1,4,15,19,22,25,28]
private noncomputable def box21 : List (Fin 29) := [2,6,8,15,19,25,28]
private noncomputable def box22 : List (Fin 29) := [2,8,9,14,19,24,27]
private noncomputable def leaf4 : SignCertificate.Tree 29 := .leaf [(203,box10),(232,box18),(116,box11),(87,box19),(87,box20),(29,box21),(87,box22)] [] 203
private theorem checked4 : leaf4.checkCount tally 6 376740 mask1 pos1 neg3 := by decide +kernel
private theorem ok4 : SignCertificate.Excludes 28 6 pos1 neg3 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf4 thresholdOK eq1 checked4
private noncomputable def box23 : List (Fin 29) := [2,5,8,10,14,19,24]
private noncomputable def pos5 := box23 :: pos3
private noncomputable def neg5 := box23 :: neg0
private noncomputable def mask5 := fullMask 1 box23 ||| mask3
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box23 ||| a) eq3
private noncomputable def box24 : List (Fin 29) := [1,4,13,18,21,27,28]
private noncomputable def box25 : List (Fin 29) := [1,4,14,18,21,26,28]
private noncomputable def box26 : List (Fin 29) := [1,4,12,18,22,27,28]
private noncomputable def box27 : List (Fin 29) := [1,7,13,17,21,22,28]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(145,box10),(435,box23),(29,box24),(116,box25),(29,box26),(58,box11),(29,box27)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask3 pos3 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos3 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq3 checked6
private noncomputable def box28 : List (Fin 29) := [0,6,8,14,20,24,27]
private noncomputable def pos7 := box28 :: pos5
private noncomputable def neg7 := box28 :: neg0
private noncomputable def mask7 := fullMask 1 box28 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box28 ||| a) eq5
private noncomputable def box29 : List (Fin 29) := [1,4,11,15,16,18,23]
private noncomputable def pos8 := box29 :: pos5
private noncomputable def neg8 := box29 :: neg7
private noncomputable def mask8 := fullMask 1 box29 ||| mask5
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box29 ||| a) eq5
private noncomputable def box30 : List (Fin 29) := [2,9,10,13,22,25,26]
private noncomputable def box31 : List (Fin 29) := [3,7,10,17,19,21,26]
private noncomputable def box32 : List (Fin 29) := [3,7,10,12,22,24,26]
private noncomputable def box33 : List (Fin 29) := [3,5,9,13,18,24,28]
private noncomputable def box34 : List (Fin 29) := [3,5,9,12,19,25,28]
private noncomputable def box35 : List (Fin 29) := [3,7,9,13,17,22,28]
private noncomputable def box36 : List (Fin 29) := [3,7,9,13,19,21,28]
private noncomputable def box37 : List (Fin 29) := [5,7,10,12,19,22,26]
private noncomputable def box38 : List (Fin 29) := [2,7,10,13,20,22,28]
private noncomputable def leaf9 : SignCertificate.Tree 29 := .leaf [(58,box30),(290,box29),(203,box28),(29,box31),(29,box32),(29,box33),(58,box34),(29,box35),(29,box36),(29,box37),(58,box38)] [] 203
private theorem checked9 : leaf9.checkCount tally 6 376740 mask5 pos5 neg8 := by decide +kernel
private theorem ok9 : SignCertificate.Excludes 28 6 pos5 neg8 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf9 thresholdOK eq5 checked9
private noncomputable def box39 : List (Fin 29) := [0,8,12,15,17,20,26]
private noncomputable def pos10 := box39 :: pos8
private noncomputable def neg10 := box39 :: neg7
private noncomputable def mask10 := fullMask 1 box39 ||| mask8
private theorem eq10 : fullUnion 1 pos10 = mask10 := congrArg (fun a => fullMask 1 box39 ||| a) eq8
private noncomputable def box40 : List (Fin 29) := [1,3,5,11,21,22,27]
private noncomputable def pos11 := box40 :: pos8
private noncomputable def neg11 := box40 :: neg10
private noncomputable def mask11 := fullMask 1 box40 ||| mask8
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box40 ||| a) eq8
private noncomputable def box41 : List (Fin 29) := [2,9,10,14,17,22,28]
private noncomputable def box42 : List (Fin 29) := [4,6,12,16,18,19,28]
private noncomputable def box43 : List (Fin 29) := [7,8,14,15,18,19,25]
private noncomputable def box44 : List (Fin 29) := [4,7,10,14,18,24,25]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(29,box41),(29,box42),(377,box40),(232,box39),(145,box11),(29,box43),(174,box44)] [(145,box4),(29,box1)] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask8 pos8 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos8 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq8 checked12
private theorem ok11 : SignCertificate.Excludes 28 6 pos8 neg10 := SignCertificate.splitExcludes box40 (by decide) region37 ok12
private noncomputable def box45 : List (Fin 29) := [3,7,9,11,15,16,19]
private noncomputable def pos14 := box45 :: pos10
private noncomputable def neg14 := box45 :: neg7
private noncomputable def mask14 := fullMask 1 box45 ||| mask10
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box45 ||| a) eq10
private noncomputable def box46 : List (Fin 29) := [2,8,10,17,22,24,25]
private noncomputable def box47 : List (Fin 29) := [2,4,11,17,20,23,28]
private noncomputable def box48 : List (Fin 29) := [2,4,12,17,20,25,27]
private noncomputable def box49 : List (Fin 29) := [2,4,11,13,22,25,28]
private noncomputable def box50 : List (Fin 29) := [2,5,10,18,22,25,26]
private noncomputable def box51 : List (Fin 29) := [2,5,10,12,20,26,28]
private noncomputable def box52 : List (Fin 29) := [2,4,8,18,21,25,28]
private noncomputable def box53 : List (Fin 29) := [1,4,12,18,22,25,28]
private noncomputable def box54 : List (Fin 29) := [2,6,10,15,17,23,28]
private noncomputable def box55 : List (Fin 29) := [2,4,10,17,22,23,28]
private noncomputable def box56 : List (Fin 29) := [2,8,10,12,18,23,28]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(29,box46),(725,box10),(1160,box45),(58,box47),(29,box48),(319,box49),(986,box28),(261,box50),(29,box51),(58,box52),(319,box53),(29,box54),(87,box55),(116,box56)] [] 1015
private theorem checked15 : leaf15.checkCount tally 6 376740 mask10 pos10 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos10 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq10 checked15
private noncomputable def box57 : List (Fin 29) := [1,4,7,12,16,19,28]
private noncomputable def pos16 := box57 :: pos14
private noncomputable def neg16 := box57 :: neg7
private noncomputable def mask16 := fullMask 1 box57 ||| mask14
private theorem eq16 : fullUnion 1 pos16 = mask16 := congrArg (fun a => fullMask 1 box57 ||| a) eq14
private noncomputable def box58 : List (Fin 29) := [3,10,11,16,18,21,25]
private noncomputable def box59 : List (Fin 29) := [3,9,11,14,18,22,25]
private noncomputable def box60 : List (Fin 29) := [3,6,11,15,18,22,26]
private noncomputable def box61 : List (Fin 29) := [3,6,11,14,20,24,25]
private noncomputable def box62 : List (Fin 29) := [2,10,13,15,20,22,25]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(174,box10),(377,box57),(116,box28),(87,box11),(29,box58),(116,box59),(58,box60),(29,box61),(29,box62)] [(145,box2),(29,box1)] 203
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box63 : List (Fin 29) := [1,3,6,15,19,22,25]
private noncomputable def pos18 := box63 :: pos16
private noncomputable def neg18 := box63 :: neg7
private noncomputable def mask18 : Nat := unionDigits% 29 1 1 seedMask [1,5,7,12,17,21,25] [3,6,7,11,12,16,20] [2,5,8,10,14,19,24] [1,4,11,15,16,18,23] [0,8,12,15,17,20,26] [3,7,9,11,15,16,19] [1,4,7,12,16,19,28] [1,3,6,15,19,22,25]
private theorem cached18 : fullMask 1 box63 ||| mask16 = mask18 := by decide +kernel
private theorem eq18 : fullUnion 1 pos18 = mask18 := (congrArg (fun a => fullMask 1 box63 ||| a) eq16).trans cached18
private noncomputable def box64 : List (Fin 29) := [5,7,10,12,17,20,28]
private noncomputable def box65 : List (Fin 29) := [4,5,9,12,18,23,28]
private noncomputable def box66 : List (Fin 29) := [2,5,12,13,18,24,28]
private noncomputable def box67 : List (Fin 29) := [4,8,11,13,17,21,26]
private noncomputable def box68 : List (Fin 29) := [2,7,11,14,18,21,28]
private noncomputable def box69 : List (Fin 29) := [2,9,11,13,18,21,28]
private noncomputable def box70 : List (Fin 29) := [5,7,11,17,18,21,24]
private noncomputable def box71 : List (Fin 29) := [4,9,11,12,18,21,26]
private noncomputable def box72 : List (Fin 29) := [2,5,11,12,21,24,28]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(1102,box63),(261,box64),(551,box11),(29,box65),(348,box66),(261,box28),(377,box67),(58,box68),(87,box69),(116,box70),(145,box71),(29,box72)] [] 812
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 neg7 := SignCertificate.splitExcludes box63 (by decide) region38 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 neg7 := SignCertificate.splitExcludes box57 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos10 neg7 := SignCertificate.splitExcludes box45 (by decide) ok16 ok15
private theorem ok10 : SignCertificate.Excludes 28 6 pos8 neg7 := SignCertificate.splitExcludes box39 (by decide) ok14 ok11
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.splitExcludes box29 (by decide) ok10 ok9
private noncomputable def box73 : List (Fin 29) := [0,2,14,18,20,24,26]
private noncomputable def pos21 := box73 :: pos7
private noncomputable def neg21 := box73 :: neg0
private noncomputable def mask21 := fullMask 1 box73 ||| mask7
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box73 ||| a) eq7
private noncomputable def box74 : List (Fin 29) := [4,6,9,11,13,16,22]
private noncomputable def pos22 := box74 :: pos7
private noncomputable def neg22 := box74 :: neg21
private noncomputable def mask22 := fullMask 1 box74 ||| mask7
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box74 ||| a) eq7
private noncomputable def box75 : List (Fin 29) := [3,7,8,12,20,23,28]
private noncomputable def box76 : List (Fin 29) := [3,6,8,11,21,25,28]
private noncomputable def box77 : List (Fin 29) := [1,5,11,17,19,27,28]
private noncomputable def box78 : List (Fin 29) := [1,8,9,16,19,27,28]
private noncomputable def box79 : List (Fin 29) := [1,7,8,19,23,25,28]
private noncomputable def box80 : List (Fin 29) := [1,5,8,19,25,27,28]
private noncomputable def box81 : List (Fin 29) := [3,5,8,16,17,25,28]
private noncomputable def box82 : List (Fin 29) := [3,5,9,17,20,21,28]
private noncomputable def box83 : List (Fin 29) := [3,7,9,10,21,26,28]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(1218,box73),(1334,box74),(145,box75),(87,box76),(58,box77),(29,box78),(145,box79),(174,box80),(29,box81),(29,box82),(116,box83)] [] 812
private theorem checked23 : leaf23.checkCount tally 6 376740 mask7 pos7 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos7 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq7 checked23
private noncomputable def pos24 := box57 :: pos22
private noncomputable def neg24 := box57 :: neg21
private noncomputable def mask24 := fullMask 1 box57 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box57 ||| a) eq22
private noncomputable def box84 : List (Fin 29) := [3,7,11,14,17,21,27]
private noncomputable def box85 : List (Fin 29) := [3,9,11,14,19,21,25]
private noncomputable def box86 : List (Fin 29) := [5,9,11,12,17,24,25]
private noncomputable def box87 : List (Fin 29) := [3,9,11,15,20,22,24]
private noncomputable def box88 : List (Fin 29) := [5,9,10,16,18,21,24]
private noncomputable def box89 : List (Fin 29) := [6,8,11,12,18,22,25]
private noncomputable def box90 : List (Fin 29) := [5,7,8,11,22,24,27]
private noncomputable def box91 : List (Fin 29) := [5,6,11,15,18,22,25]
private noncomputable def box92 : List (Fin 29) := [3,6,10,16,20,23,25]
private noncomputable def box93 : List (Fin 29) := [4,6,11,16,21,23,24]
private noncomputable def box94 : List (Fin 29) := [5,6,12,13,21,22,25]
private noncomputable def box95 : List (Fin 29) := [3,6,11,13,21,22,26]
private noncomputable def leaf25 : SignCertificate.Tree 29 := .leaf [(29,box84),(5568,box73),(1363,box85),(58,box86),(29,box87),(870,box88),(1044,box89),(5191,box11),(12151,box57),(290,box90),(2668,box91),(232,box92),(87,box93),(1537,box94),(1334,box95),(1392,box10)] [(5249,box2)] 6902
private theorem checked25 : leaf25.checkCount tally 6 376740 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box96 : List (Fin 29) := [1,5,10,13,15,17,25]
private noncomputable def pos26 := box96 :: pos24
private noncomputable def neg26 := box96 :: neg21
private noncomputable def mask26 := fullMask 1 box96 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box96 ||| a) eq24
private noncomputable def box97 : List (Fin 29) := [2,8,9,11,23,24,28]
private noncomputable def box98 : List (Fin 29) := [3,7,10,12,18,21,28]
private noncomputable def box99 : List (Fin 29) := [3,6,9,15,21,22,26]
private noncomputable def box100 : List (Fin 29) := [2,6,8,17,21,24,27]
private noncomputable def box101 : List (Fin 29) := [3,7,8,18,19,23,26]
private noncomputable def box102 : List (Fin 29) := [3,4,8,16,22,26,27]
private noncomputable def box103 : List (Fin 29) := [3,4,8,18,22,23,28]
private noncomputable def box104 : List (Fin 29) := [4,7,9,11,19,23,27]
private noncomputable def box105 : List (Fin 29) := [3,7,8,12,19,23,28]
private noncomputable def box106 : List (Fin 29) := [4,6,9,12,21,22,27]
private noncomputable def box107 : List (Fin 29) := [3,7,11,17,20,22,24]
private noncomputable def box108 : List (Fin 29) := [3,6,8,16,20,21,28]
private noncomputable def box109 : List (Fin 29) := [4,7,8,11,18,24,28]
private noncomputable def box110 : List (Fin 29) := [6,7,8,11,20,22,28]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(87,box97),(377,box98),(174,box99),(7627,box73),(13166,box96),(232,box100),(116,box101),(2929,box11),(29,box102),(2059,box103),(1276,box104),(4089,box105),(6090,box106),(1537,box107),(2204,box108),(1073,box109),(667,box110)] [] 10556
private theorem checked27 : leaf27.checkCount tally 6 376740 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box111 : List (Fin 29) := [2,4,6,11,17,22,24]
private noncomputable def pos28 := box111 :: pos26
private noncomputable def neg28 := box111 :: neg21
private noncomputable def mask28 : Nat := unionDigits% 29 1 1 seedMask [1,5,7,12,17,21,25] [3,6,7,11,12,16,20] [2,5,8,10,14,19,24] [0,6,8,14,20,24,27] [4,6,9,11,13,16,22] [1,4,7,12,16,19,28] [1,5,10,13,15,17,25] [2,4,6,11,17,22,24]
private theorem cached28 : fullMask 1 box111 ||| mask26 = mask28 := by decide +kernel
private theorem eq28 : fullUnion 1 pos28 = mask28 := (congrArg (fun a => fullMask 1 box111 ||| a) eq26).trans cached28
private noncomputable def box112 : List (Fin 29) := [1,7,10,16,18,26,28]
private noncomputable def box113 : List (Fin 29) := [1,10,13,16,19,21,28]
private noncomputable def box114 : List (Fin 29) := [1,9,14,16,19,21,28]
private noncomputable def box115 : List (Fin 29) := [1,8,13,16,20,24,26]
private noncomputable def box116 : List (Fin 29) := [5,8,12,13,16,20,26]
private noncomputable def box117 : List (Fin 29) := [1,7,12,15,19,26,27]
private noncomputable def box118 : List (Fin 29) := [1,8,13,18,20,21,28]
private noncomputable def box119 : List (Fin 29) := [3,5,11,16,19,21,27]
private noncomputable def box120 : List (Fin 29) := [5,7,8,15,18,21,27]
private noncomputable def box121 : List (Fin 29) := [3,7,8,16,18,21,28]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(1334,box111),(58,box112),(145,box73),(87,box113),(145,box114),(667,box11),(29,box115),(232,box116),(87,box117),(406,box118),(29,box119),(29,box120),(116,box121)] [] 812
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box122 : List (Fin 29) := [1,3,8,14,18,21,24]
private noncomputable def pos30 := box122 :: pos28
private noncomputable def neg30 := box122 :: neg21
private noncomputable def mask30 := fullMask 1 box122 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box122 ||| a) eq28
private noncomputable def box123 : List (Fin 29) := [5,6,11,12,16,23,27]
private noncomputable def box124 : List (Fin 29) := [4,6,11,12,15,23,28]
private noncomputable def box125 : List (Fin 29) := [4,5,10,12,16,25,28]
private noncomputable def box126 : List (Fin 29) := [4,7,11,13,17,20,27]
private noncomputable def box127 : List (Fin 29) := [6,7,10,12,16,20,28]
private noncomputable def box128 : List (Fin 29) := [5,6,7,13,17,26,28]
private noncomputable def box129 : List (Fin 29) := [5,6,11,13,18,20,27]
private noncomputable def box130 : List (Fin 29) := [4,6,10,11,19,22,28]
private noncomputable def box131 : List (Fin 29) := [4,7,11,13,19,20,26]
private noncomputable def box132 : List (Fin 29) := [2,7,11,12,17,24,28]
private noncomputable def box133 : List (Fin 29) := [2,6,11,12,20,26,27]
private noncomputable def box134 : List (Fin 29) := [5,6,9,12,16,25,27]
private noncomputable def box135 : List (Fin 29) := [4,6,7,13,18,25,28]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(58,box73),(899,box122),(29,box123),(29,box124),(58,box125),(290,box11),(58,box126),(145,box127),(58,box64),(87,box128),(87,box129),(58,box130),(261,box10),(87,box131),(145,box132),(116,box133),(29,box134),(29,box135)] [] 609
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box136 : List (Fin 29) := [3,4,6,11,16,21,25]
private noncomputable def pos32 := box136 :: pos30
private noncomputable def neg32 := box136 :: neg21
private noncomputable def mask32 := fullMask 1 box136 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box136 ||| a) eq30
private noncomputable def box137 : List (Fin 29) := [2,7,11,13,20,22,27]
private noncomputable def box138 : List (Fin 29) := [1,8,10,15,20,23,28]
private noncomputable def box139 : List (Fin 29) := [1,8,12,15,18,23,28]
private noncomputable def box140 : List (Fin 29) := [6,7,9,12,17,20,28]
private noncomputable def box141 : List (Fin 29) := [1,9,12,17,19,22,27]
private noncomputable def box142 : List (Fin 29) := [1,9,12,13,19,24,28]
private noncomputable def box143 : List (Fin 29) := [2,8,9,13,19,22,28]
private noncomputable def box144 : List (Fin 29) := [1,8,10,16,19,23,28]
private noncomputable def box145 : List (Fin 29) := [7,8,13,15,18,19,24]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(116,box137),(1653,box136),(696,box73),(145,box138),(87,box139),(522,box11),(58,box140),(145,box141),(261,box142),(203,box143),(261,box144),(145,box145)] [(87,box4)] 1015
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box146 : List (Fin 29) := [1,6,9,12,17,19,23]
private noncomputable def pos34 := box146 :: pos32
private noncomputable def neg34 := box146 :: neg21
private noncomputable def mask34 := fullMask 1 box146 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box146 ||| a) eq32
private noncomputable def box147 : List (Fin 29) := [3,5,11,15,16,25,27]
private noncomputable def box148 : List (Fin 29) := [3,5,8,11,21,26,28]
private noncomputable def box149 : List (Fin 29) := [3,5,8,12,21,24,28]
private noncomputable def box150 : List (Fin 29) := [3,4,11,13,22,25,27]
private noncomputable def box151 : List (Fin 29) := [4,5,11,14,16,22,28]
private noncomputable def box152 : List (Fin 29) := [2,4,8,15,22,25,28]
private noncomputable def box153 : List (Fin 29) := [3,7,11,13,16,22,27]
private noncomputable def box154 : List (Fin 29) := [4,7,11,13,16,22,26]
private noncomputable def box155 : List (Fin 29) := [3,7,11,14,16,21,27]
private noncomputable def box156 : List (Fin 29) := [4,7,8,11,19,25,27]
private noncomputable def box157 : List (Fin 29) := [4,5,7,16,20,25,27]
private noncomputable def box158 : List (Fin 29) := [4,5,8,16,18,22,28]
private noncomputable def box159 : List (Fin 29) := [4,5,8,14,20,22,28]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(261,box73),(522,box146),(29,box147),(145,box11),(58,box148),(116,box149),(29,box150),(29,box151),(58,box152),(58,box153),(87,box154),(87,box155),(29,box156),(29,box157),(29,box158),(116,box159)] [] 406
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box160 : List (Fin 29) := [1,4,7,13,18,22,25]
private noncomputable def pos36 := box160 :: pos34
private noncomputable def neg36 := box160 :: neg21
private noncomputable def mask36 := fullMask 1 box160 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box160 ||| a) eq34
private noncomputable def box161 : List (Fin 29) := [3,6,11,15,17,22,26]
private noncomputable def box162 : List (Fin 29) := [2,6,12,16,17,21,28]
private noncomputable def box163 : List (Fin 29) := [2,6,10,15,19,21,28]
private noncomputable def box164 : List (Fin 29) := [5,6,11,12,18,21,27]
private noncomputable def box165 : List (Fin 29) := [5,6,9,12,18,21,28]
private noncomputable def box166 : List (Fin 29) := [3,8,12,15,20,21,24]
private noncomputable def box167 : List (Fin 29) := [3,5,9,12,20,23,28]
private noncomputable def box168 : List (Fin 29) := [3,10,12,17,19,20,24]
private noncomputable def box169 : List (Fin 29) := [3,8,11,12,16,21,28]
private noncomputable def box170 : List (Fin 29) := [3,6,10,16,17,20,28]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(87,box73),(319,box11),(87,box161),(638,box160),(29,box162),(58,box163),(87,box164),(58,box165),(29,box166),(29,box167),(29,box168),(145,box169),(87,box170)] [] 406
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box171 : List (Fin 29) := [3,5,7,11,16,19,25]
private noncomputable def pos38 := box171 :: pos36
private noncomputable def neg38 := box171 :: neg21
private noncomputable def mask38 := fullMask 1 box171 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box171 ||| a) eq36
private noncomputable def box172 : List (Fin 29) := [2,7,10,12,20,22,28]
private noncomputable def box173 : List (Fin 29) := [1,7,12,13,20,24,28]
private noncomputable def box174 : List (Fin 29) := [1,8,13,15,18,22,28]
private noncomputable def box175 : List (Fin 29) := [2,6,9,12,22,23,28]
private noncomputable def box176 : List (Fin 29) := [1,6,11,18,21,22,28]
private noncomputable def box177 : List (Fin 29) := [1,4,13,17,21,24,28]
private noncomputable def box178 : List (Fin 29) := [4,8,10,13,21,23,24]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(29,box172),(29,box173),(145,box73),(348,box171),(29,box174),(145,box11),(29,box175),(58,box176),(29,box177),(29,box178)] [(29,box28)] 203
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box179 : List (Fin 29) := [1,3,5,7,20,24,28]
private noncomputable def pos40 := box179 :: pos38
private noncomputable def neg40 := box179 :: neg21
private noncomputable def mask40 := fullMask 1 box179 ||| mask38
private theorem eq40 : fullUnion 1 pos40 = mask40 := congrArg (fun a => fullMask 1 box179 ||| a) eq38
private noncomputable def box180 : List (Fin 29) := [4,9,12,15,17,19,25]
private noncomputable def box181 : List (Fin 29) := [2,7,12,17,18,21,26]
private noncomputable def box182 : List (Fin 29) := [2,8,11,14,18,22,26]
private noncomputable def box183 : List (Fin 29) := [5,10,13,16,18,21,22]
private noncomputable def box184 : List (Fin 29) := [4,6,12,15,17,22,25]
private noncomputable def box185 : List (Fin 29) := [4,8,11,13,18,21,25]
private noncomputable def box186 : List (Fin 29) := [4,8,13,16,17,19,25]
private noncomputable def box187 : List (Fin 29) := [2,6,12,15,19,22,26]
private noncomputable def box188 : List (Fin 29) := [2,6,13,17,19,21,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(29,box180),(203,box179),(203,box11),(29,box181),(29,box182),(29,box183),(29,box184),(116,box185),(29,box186),(116,box187),(29,box188)] [] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box189 : List (Fin 29) := [1,3,6,12,19,21,28]
private noncomputable def pos42 := box189 :: pos40
private noncomputable def neg42 := box189 :: neg21
private noncomputable def mask42 := fullMask 1 box189 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box189 ||| a) eq40
private noncomputable def box190 : List (Fin 29) := [4,8,10,13,16,20,27]
private noncomputable def box191 : List (Fin 29) := [4,8,9,15,17,23,25]
private noncomputable def box192 : List (Fin 29) := [4,8,12,15,17,20,24]
private noncomputable def box193 : List (Fin 29) := [5,8,11,15,17,19,25]
private noncomputable def box194 : List (Fin 29) := [4,8,10,11,17,22,27]
private noncomputable def box195 : List (Fin 29) := [2,8,11,13,18,23,26]
private noncomputable def box196 : List (Fin 29) := [4,7,8,13,18,22,27]
private noncomputable def box197 : List (Fin 29) := [4,7,10,13,16,22,26]
private noncomputable def box198 : List (Fin 29) := [4,7,10,15,17,22,25]
private noncomputable def box199 : List (Fin 29) := [4,7,11,15,16,22,25]
private noncomputable def box200 : List (Fin 29) := [5,7,9,11,16,24,27]
private noncomputable def box201 : List (Fin 29) := [5,8,11,16,17,18,26]
private noncomputable def box202 : List (Fin 29) := [5,7,9,13,18,23,25]
private noncomputable def box203 : List (Fin 29) := [4,7,10,13,17,24,25]
private noncomputable def box204 : List (Fin 29) := [4,5,11,13,17,23,27]
private noncomputable def box205 : List (Fin 29) := [5,8,9,13,18,22,25]
private noncomputable def box206 : List (Fin 29) := [5,8,10,13,16,22,25]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(1334,box73),(58,box190),(1218,box11),(2552,box189),(87,box191),(290,box192),(348,box193),(29,box194),(174,box195),(116,box196),(116,box197),(261,box198),(464,box199),(203,box200),(406,box201),(145,box202),(203,box203),(406,box204),(377,box205),(145,box206)] [(522,box2)] 2030
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box207 : List (Fin 29) := [3,5,6,9,12,19,28]
private noncomputable def pos44 := box207 :: pos42
private noncomputable def neg44 := box207 :: neg21
private noncomputable def mask44 : Nat := unionDigits% 29 1 1 mask28 [1,3,8,14,18,21,24] [3,4,6,11,16,21,25] [1,6,9,12,17,19,23] [1,4,7,13,18,22,25] [3,5,7,11,16,19,25] [1,3,5,7,20,24,28] [1,3,6,12,19,21,28] [3,5,6,9,12,19,28]
private theorem cached44 : fullMask 1 box207 ||| mask42 = mask44 := by decide +kernel
private theorem eq44 : fullUnion 1 pos44 = mask44 := (congrArg (fun a => fullMask 1 box207 ||| a) eq42).trans cached44
private noncomputable def box208 : List (Fin 29) := [1,7,9,16,22,25,27]
private noncomputable def box209 : List (Fin 29) := [1,8,13,17,21,24,25]
private noncomputable def box210 : List (Fin 29) := [4,8,11,13,16,22,25]
private noncomputable def box211 : List (Fin 29) := [6,7,10,15,21,22,23]
private noncomputable def box212 : List (Fin 29) := [4,8,12,16,17,22,23]
private noncomputable def box213 : List (Fin 29) := [1,8,10,16,21,23,27]
private noncomputable def box214 : List (Fin 29) := [1,7,11,15,21,23,27]
private noncomputable def box215 : List (Fin 29) := [1,8,13,17,18,22,27]
private noncomputable def box216 : List (Fin 29) := [4,7,11,16,17,20,25]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(29,box208),(406,box73),(435,box207),(29,box209),(174,box210),(29,box211),(87,box212),(29,box213),(116,box214),(145,box11),(87,box215),(145,box216)] [(29,box2)] 406
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box217 : List (Fin 29) := [0,8,12,15,20,22,23]
private noncomputable def pos46 := box217 :: pos44
private noncomputable def neg46 := box217 :: neg21
private noncomputable def mask46 := fullMask 1 box217 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box217 ||| a) eq44
private noncomputable def box218 : List (Fin 29) := [0,1,11,16,23,25,27]
private noncomputable def pos47 := box218 :: pos44
private noncomputable def neg47 := box218 :: neg46
private noncomputable def mask47 := fullMask 1 box218 ||| mask44
private theorem eq47 : fullUnion 1 pos47 = mask47 := congrArg (fun a => fullMask 1 box218 ||| a) eq44
private noncomputable def box219 : List (Fin 29) := [4,6,8,12,14,20,24]
private noncomputable def pos48 := box219 :: pos44
private noncomputable def neg48 := box219 :: neg47
private noncomputable def mask48 := fullMask 1 box219 ||| mask44
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box219 ||| a) eq44
private noncomputable def box220 : List (Fin 29) := [2,5,10,17,19,21,28]
private noncomputable def box221 : List (Fin 29) := [3,8,9,13,18,22,26]
private noncomputable def box222 : List (Fin 29) := [2,7,10,15,18,21,27]
private noncomputable def box223 : List (Fin 29) := [3,8,10,14,17,19,28]
private noncomputable def box224 : List (Fin 29) := [2,7,10,16,18,22,26]
private noncomputable def box225 : List (Fin 29) := [3,6,9,16,18,22,26]
private noncomputable def box226 : List (Fin 29) := [3,7,9,13,19,20,28]
private noncomputable def box227 : List (Fin 29) := [3,6,9,13,19,22,27]
private noncomputable def box228 : List (Fin 29) := [3,7,10,12,17,22,27]
private noncomputable def box229 : List (Fin 29) := [3,5,9,14,18,22,28]
private noncomputable def box230 : List (Fin 29) := [5,7,9,13,17,19,28]
private noncomputable def box231 : List (Fin 29) := [1,7,11,16,19,22,28]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(1044,box218),(493,box220),(1682,box219),(58,box221),(87,box222),(87,box223),(116,box224),(232,box225),(522,box73),(203,box226),(203,box227),(232,box228),(203,box11),(203,box229),(58,box230),(174,box231)] [(551,box28)] 1218
private theorem checked49 : leaf49.checkCount tally 6 376740 mask44 pos44 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos44 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq44 checked49
private noncomputable def box232 : List (Fin 29) := [3,7,10,14,15,18,20]
private noncomputable def pos50 := box232 :: pos48
private noncomputable def neg50 := box232 :: neg47
private noncomputable def mask50 := fullMask 1 box232 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box232 ||| a) eq48
private noncomputable def box233 : List (Fin 29) := [3,5,9,13,21,24,26]
private noncomputable def box234 : List (Fin 29) := [2,5,9,13,19,23,28]
private noncomputable def box235 : List (Fin 29) := [2,5,8,16,21,22,28]
private noncomputable def box236 : List (Fin 29) := [5,6,11,12,19,21,26]
private noncomputable def box237 : List (Fin 29) := [4,6,12,13,16,22,26]
private noncomputable def box238 : List (Fin 29) := [2,6,8,12,20,24,28]
private noncomputable def box239 : List (Fin 29) := [4,8,9,12,18,22,26]
private noncomputable def box240 : List (Fin 29) := [2,8,9,13,19,24,26]
private noncomputable def box241 : List (Fin 29) := [4,5,9,16,19,22,26]
private noncomputable def box242 : List (Fin 29) := [5,6,9,12,17,21,28]
private noncomputable def box243 : List (Fin 29) := [4,6,9,16,19,22,25]
private noncomputable def box244 : List (Fin 29) := [2,6,9,15,19,22,27]
private noncomputable def box245 : List (Fin 29) := [4,7,9,13,18,21,26]
private noncomputable def box246 : List (Fin 29) := [1,5,9,13,22,26,28]
private noncomputable def box247 : List (Fin 29) := [5,6,8,13,18,22,27]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(5423,box218),(5829,box232),(609,box233),(1798,box234),(580,box235),(29,box236),(1943,box237),(3016,box238),(29,box239),(29,box240),(2059,box241),(58,box242),(58,box243),(58,box244),(406,box217),(754,box245),(29,box246),(319,box247)] [(319,box4)] 5481
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box248 : List (Fin 29) := [3,5,9,10,12,21,27]
private noncomputable def pos52 := box248 :: pos50
private noncomputable def neg52 := box248 :: neg47
private noncomputable def mask52 := fullMask 1 box248 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box248 ||| a) eq50
private noncomputable def box249 : List (Fin 29) := [2,7,13,17,18,22,24]
private noncomputable def box250 : List (Fin 29) := [4,8,14,15,17,19,24]
private noncomputable def box251 : List (Fin 29) := [3,6,7,15,19,22,28]
private noncomputable def box252 : List (Fin 29) := [4,6,8,16,19,24,25]
private noncomputable def box253 : List (Fin 29) := [4,7,12,14,16,21,25]
private noncomputable def box254 : List (Fin 29) := [2,6,7,14,19,24,28]
private noncomputable def box255 : List (Fin 29) := [4,5,8,14,17,22,28]
private noncomputable def box256 : List (Fin 29) := [3,7,11,14,18,21,25]
private noncomputable def box257 : List (Fin 29) := [4,7,8,15,19,21,26]
private noncomputable def box258 : List (Fin 29) := [4,8,11,14,17,21,24]
private noncomputable def box259 : List (Fin 29) := [3,7,11,17,18,21,24]
private noncomputable def box260 : List (Fin 29) := [4,7,13,15,16,22,24]
private noncomputable def box261 : List (Fin 29) := [1,7,12,17,19,22,26]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(319,box218),(551,box248),(29,box249),(145,box250),(87,box251),(319,box73),(87,box217),(29,box252),(29,box253),(58,box254),(87,box255),(29,box256),(29,box257),(29,box258),(29,box259),(58,box260),(58,box261)] [(290,box4)] 406
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box262 : List (Fin 29) := [3,6,7,11,13,19,28]
private noncomputable def pos54 := box262 :: pos52
private noncomputable def neg54 := box262 :: neg47
private noncomputable def mask54 := fullMask 1 box262 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box262 ||| a) eq52
private noncomputable def box263 : List (Fin 29) := [1,5,14,17,22,24,25]
private noncomputable def box264 : List (Fin 29) := [4,9,12,13,16,21,24]
private noncomputable def box265 : List (Fin 29) := [2,5,10,16,18,22,27]
private noncomputable def box266 : List (Fin 29) := [4,5,9,15,18,22,26]
private noncomputable def box267 : List (Fin 29) := [2,5,10,17,19,22,26]
private noncomputable def box268 : List (Fin 29) := [3,8,10,14,18,21,25]
private noncomputable def box269 : List (Fin 29) := [4,9,10,16,17,19,25]
private noncomputable def box270 : List (Fin 29) := [4,5,8,17,20,21,27]
private noncomputable def box271 : List (Fin 29) := [1,4,10,17,21,25,27]
private noncomputable def box272 : List (Fin 29) := [4,7,10,16,17,20,25]
private noncomputable def box273 : List (Fin 29) := [4,8,10,14,16,21,25]
private noncomputable def box274 : List (Fin 29) := [2,5,9,15,20,21,28]
private noncomputable def box275 : List (Fin 29) := [2,4,9,17,21,24,26]
private noncomputable def box276 : List (Fin 29) := [5,8,9,15,18,21,24]
private noncomputable def box277 : List (Fin 29) := [4,6,9,14,17,21,27]
private noncomputable def box278 : List (Fin 29) := [4,5,9,14,17,24,26]
private noncomputable def box279 : List (Fin 29) := [2,9,10,13,17,21,27]
private noncomputable def box280 : List (Fin 29) := [2,9,10,15,17,21,26]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(174,box263),(1334,box218),(87,box264),(2755,box262),(957,box73),(870,box265),(232,box266),(58,box267),(1508,box217),(261,box268),(145,box269),(87,box270),(377,box271),(87,box272),(464,box273),(87,box274),(290,box275),(522,box276),(87,box277),(812,box278),(87,box279),(493,box280)] [] 2842
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box281 : List (Fin 29) := [1,5,7,9,19,24,28]
private noncomputable def pos56 := box281 :: pos54
private noncomputable def neg56 := box281 :: neg47
private noncomputable def mask56 := fullMask 1 box281 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box281 ||| a) eq54
private noncomputable def box282 : List (Fin 29) := [2,4,10,16,18,23,27]
private noncomputable def box283 : List (Fin 29) := [2,4,10,14,18,25,27]
private noncomputable def box284 : List (Fin 29) := [2,4,11,16,18,24,26]
private noncomputable def box285 : List (Fin 29) := [3,6,10,13,17,21,27]
private noncomputable def box286 : List (Fin 29) := [5,8,11,13,16,18,26]
private noncomputable def box287 : List (Fin 29) := [2,8,12,14,16,21,26]
private noncomputable def box288 : List (Fin 29) := [3,8,12,14,16,19,26]
private noncomputable def box289 : List (Fin 29) := [4,6,11,14,17,21,25]
private noncomputable def box290 : List (Fin 29) := [4,9,11,14,16,18,26]
private noncomputable def box291 : List (Fin 29) := [3,8,10,16,17,20,25]
private noncomputable def box292 : List (Fin 29) := [3,4,10,15,17,22,28]
private noncomputable def box293 : List (Fin 29) := [3,7,11,14,16,22,25]
private noncomputable def box294 : List (Fin 29) := [4,6,11,13,16,22,26]
private noncomputable def box295 : List (Fin 29) := [2,4,13,16,18,23,26]
private noncomputable def box296 : List (Fin 29) := [2,4,11,13,17,24,28]
private noncomputable def box297 : List (Fin 29) := [2,4,11,15,18,23,27]
private noncomputable def box298 : List (Fin 29) := [2,8,11,15,17,21,25]
private noncomputable def box299 : List (Fin 29) := [3,6,12,15,18,20,25]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(29,box282),(116,box283),(58,box284),(58,box218),(551,box281),(377,box285),(29,box11),(406,box217),(58,box286),(87,box287),(58,box288),(174,box73),(116,box289),(29,box290),(29,box291),(29,box292),(58,box293),(116,box294),(29,box295),(29,box296),(58,box297),(29,box298),(58,box299)] [(58,box28)] 609
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box300 : List (Fin 29) := [3,6,8,12,19,21,24]
private noncomputable def pos58 := box300 :: pos56
private noncomputable def neg58 := box300 :: neg47
private noncomputable def mask58 := fullMask 1 box300 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box300 ||| a) eq56
private noncomputable def box301 : List (Fin 29) := [2,4,8,14,17,26,28]
private noncomputable def box302 : List (Fin 29) := [5,7,10,13,15,20,26]
private noncomputable def box303 : List (Fin 29) := [2,8,13,15,17,20,24]
private noncomputable def box304 : List (Fin 29) := [2,6,9,13,17,22,28]
private noncomputable def box305 : List (Fin 29) := [2,4,10,15,18,22,28]
private noncomputable def box306 : List (Fin 29) := [2,4,10,16,17,22,28]
private noncomputable def box307 : List (Fin 29) := [4,5,12,14,17,20,26]
private noncomputable def box308 : List (Fin 29) := [3,5,11,14,18,22,25]
private noncomputable def box309 : List (Fin 29) := [4,5,10,14,18,22,25]
private noncomputable def box310 : List (Fin 29) := [4,7,9,16,17,20,25]
private noncomputable def box311 : List (Fin 29) := [2,4,9,17,20,23,26]
private noncomputable def box312 : List (Fin 29) := [4,6,9,14,18,20,26]
private noncomputable def box313 : List (Fin 29) := [2,7,9,13,17,21,28]
private noncomputable def box314 : List (Fin 29) := [1,9,11,15,18,21,26]
private noncomputable def box315 : List (Fin 29) := [2,8,11,14,18,19,26]
private noncomputable def box316 : List (Fin 29) := [2,5,9,13,19,22,28]
private noncomputable def box317 : List (Fin 29) := [2,5,9,15,18,22,27]
private noncomputable def box318 : List (Fin 29) := [4,7,9,14,17,18,28]
private noncomputable def box319 : List (Fin 29) := [1,7,10,14,18,22,28]
private noncomputable def box320 : List (Fin 29) := [4,7,11,14,17,20,24]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(464,box301),(14674,box218),(7366,box302),(1073,box303),(3886,box304),(16153,box300),(3538,box305),(2088,box306),(4843,box307),(1711,box308),(377,box309),(1102,box310),(580,box311),(1856,box312),(1334,box73),(406,box217),(2204,box11),(812,box313),(899,box314),(522,box315),(1189,box316),(2378,box317),(2958,box318),(2291,box319),(58,box320)] [(754,box28)] 17864
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box321 : List (Fin 29) := [2,7,8,13,16,19,28]
private noncomputable def pos60 := box321 :: pos58
private noncomputable def neg60 := box321 :: neg47
private noncomputable def mask60 := fullMask 1 box321 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box321 ||| a) eq58
private noncomputable def box322 : List (Fin 29) := [3,6,9,14,15,21,28]
private noncomputable def box323 : List (Fin 29) := [5,7,10,12,18,21,24]
private noncomputable def box324 : List (Fin 29) := [3,5,10,13,18,22,26]
private noncomputable def box325 : List (Fin 29) := [2,4,10,15,18,22,27]
private noncomputable def box326 : List (Fin 29) := [1,4,9,17,20,24,27]
private noncomputable def box327 : List (Fin 29) := [3,6,10,14,17,20,26]
private noncomputable def box328 : List (Fin 29) := [1,6,9,15,21,24,26]
private noncomputable def box329 : List (Fin 29) := [2,6,10,14,19,22,25]
private noncomputable def box330 : List (Fin 29) := [1,7,10,15,19,22,26]
private noncomputable def box331 : List (Fin 29) := [4,5,11,15,18,21,24]
private noncomputable def box332 : List (Fin 29) := [4,6,11,14,18,20,24]
private noncomputable def box333 : List (Fin 29) := [4,5,9,14,18,21,26]
private noncomputable def box334 : List (Fin 29) := [3,5,12,14,18,21,25]
private noncomputable def box335 : List (Fin 29) := [2,4,9,14,20,24,26]
private noncomputable def box336 : List (Fin 29) := [1,5,9,12,20,25,28]
private noncomputable def box337 : List (Fin 29) := [4,6,11,12,15,22,26]
private noncomputable def box338 : List (Fin 29) := [2,4,9,13,19,24,27]
private noncomputable def box339 : List (Fin 29) := [3,6,9,12,17,21,28]
private noncomputable def box340 : List (Fin 29) := [4,6,9,12,15,21,28]
private noncomputable def box341 : List (Fin 29) := [3,5,9,12,17,24,27]
private noncomputable def box342 : List (Fin 29) := [3,5,9,13,17,22,27]
private noncomputable def box343 : List (Fin 29) := [3,4,9,12,19,24,27]
private noncomputable def box344 : List (Fin 29) := [3,4,7,14,18,24,28]
private noncomputable def box345 : List (Fin 29) := [3,6,10,15,17,21,25]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(1334,box218),(29,box322),(1334,box321),(348,box323),(435,box324),(696,box217),(29,box325),(203,box326),(522,box327),(203,box328),(348,box329),(232,box330),(377,box331),(261,box332),(290,box333),(174,box334),(290,box335),(58,box336),(58,box337),(29,box338),(203,box339),(290,box340),(116,box341),(232,box342),(87,box343),(116,box344),(116,box345)] [] 2030
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box346 : List (Fin 29) := [1,7,9,14,17,22,27]
private noncomputable def box347 : List (Fin 29) := [1,7,9,13,19,21,28]
private noncomputable def box348 : List (Fin 29) := [1,7,9,11,21,22,28]
private noncomputable def box349 : List (Fin 29) := [2,6,11,18,19,21,22]
private noncomputable def box350 : List (Fin 29) := [3,4,5,16,20,24,27]
private noncomputable def box351 : List (Fin 29) := [2,4,5,15,18,25,28]
private noncomputable def box352 : List (Fin 29) := [2,4,5,16,19,26,27]
private noncomputable def box353 : List (Fin 29) := [3,4,5,18,20,23,27]
private noncomputable def box354 : List (Fin 29) := [0,6,12,17,20,24,26]
private noncomputable def box355 : List (Fin 29) := [7,8,10,12,15,19,22]
private noncomputable def box356 : List (Fin 29) := [6,8,9,12,15,19,24]
private noncomputable def box357 : List (Fin 29) := [6,7,11,12,15,18,24]
private noncomputable def box358 : List (Fin 29) := [5,8,11,12,15,17,24]
private noncomputable def box359 : List (Fin 29) := [7,8,10,11,14,20,24]
private noncomputable def box360 : List (Fin 29) := [3,6,10,14,17,20,25]
private noncomputable def box361 : List (Fin 29) := [3,5,10,13,17,21,26]
private noncomputable def box362 : List (Fin 29) := [2,9,10,14,17,21,23]
private noncomputable def box363 : List (Fin 29) := [3,4,9,13,19,22,26]
private noncomputable def box364 : List (Fin 29) := [2,4,8,14,19,24,26]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(5133,box346),(5249,box347),(493,box348),(261,box349),(2726,box350),(2523,box351),(2726,box352),(29,box353),(1218,box354),(7250,box218),(638,box355),(870,box356),(2233,box357),(3509,box358),(261,box359),(4234,box360),(7685,box361),(1189,box362),(1073,box363),(5539,box217),(3190,box364)] [] 14007
private theorem checked62 : leaf62.checkCount tally 6 376740 mask60 pos60 neg47 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg47 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq60 checked62
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg47 := SignCertificate.splitExcludes box321 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg47 := SignCertificate.splitExcludes box300 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg47 := SignCertificate.splitExcludes box281 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg47 := SignCertificate.splitExcludes box262 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg47 := SignCertificate.splitExcludes box248 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg47 := SignCertificate.splitExcludes box232 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos44 neg47 := SignCertificate.splitExcludes box219 (by decide) ok50 ok49
private noncomputable def box365 : List (Fin 29) := [1,2,6,15,16,23,28]
private noncomputable def pos63 := box365 :: pos47
private noncomputable def neg63 := box365 :: neg46
private noncomputable def mask63 := fullMask 1 box365 ||| mask47
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box365 ||| a) eq47
private noncomputable def box366 : List (Fin 29) := [4,8,11,12,17,22,25]
private noncomputable def box367 : List (Fin 29) := [4,7,9,11,18,22,27]
private noncomputable def box368 : List (Fin 29) := [4,5,9,13,19,22,27]
private noncomputable def box369 : List (Fin 29) := [4,8,11,12,16,21,26]
private noncomputable def box370 : List (Fin 29) := [4,8,11,13,16,21,25]
private noncomputable def box371 : List (Fin 29) := [3,8,11,13,17,20,26]
private noncomputable def box372 : List (Fin 29) := [4,8,11,13,14,21,27]
private noncomputable def box373 : List (Fin 29) := [5,7,10,12,19,21,25]
private noncomputable def box374 : List (Fin 29) := [4,7,9,13,19,22,25]
private noncomputable def box375 : List (Fin 29) := [5,8,9,12,18,22,25]
private noncomputable def box376 : List (Fin 29) := [3,8,10,13,18,22,25]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(232,box73),(406,box365),(29,box366),(58,box217),(116,box11),(116,box367),(116,box368),(29,box369),(29,box370),(145,box371),(58,box372),(261,box373),(29,box374),(29,box375),(29,box376)] [] 406
private theorem checked64 : leaf64.checkCount tally 6 376740 mask47 pos47 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos47 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq47 checked64
private noncomputable def box377 : List (Fin 29) := [1,3,6,11,17,26,27]
private noncomputable def pos65 := box377 :: pos63
private noncomputable def neg65 := box377 :: neg46
private noncomputable def mask65 := fullMask 1 box377 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box377 ||| a) eq63
private noncomputable def box378 : List (Fin 29) := [4,8,9,14,18,21,25]
private noncomputable def box379 : List (Fin 29) := [5,7,12,13,16,20,25]
private noncomputable def box380 : List (Fin 29) := [5,7,11,13,16,21,25]
private noncomputable def box381 : List (Fin 29) := [2,4,10,13,19,25,28]
private noncomputable def box382 : List (Fin 29) := [5,7,9,15,19,21,24]
private noncomputable def box383 : List (Fin 29) := [2,9,13,16,18,21,24]
private noncomputable def box384 : List (Fin 29) := [2,5,9,15,17,24,28]
private noncomputable def box385 : List (Fin 29) := [4,5,10,14,16,21,28]
private noncomputable def box386 : List (Fin 29) := [4,8,13,14,18,19,24]
private noncomputable def box387 : List (Fin 29) := [5,7,10,14,16,23,24]
private noncomputable def box388 : List (Fin 29) := [4,7,10,14,16,22,25]
private noncomputable def box389 : List (Fin 29) := [4,7,9,15,18,21,25]
private noncomputable def box390 : List (Fin 29) := [5,7,10,13,18,20,25]
private noncomputable def box391 : List (Fin 29) := [3,7,9,14,18,24,25]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(2059,box73),(9425,box377),(1595,box378),(7743,box217),(290,box379),(2030,box380),(4524,box381),(1653,box11),(2784,box382),(87,box383),(1247,box384),(986,box385),(609,box386),(319,box387),(174,box388),(29,box389),(261,box390),(522,box391)] [(2030,box1),(1508,box218)] 7917
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box392 : List (Fin 29) := [1,2,7,16,20,22,26]
private noncomputable def pos67 := box392 :: pos65
private noncomputable def neg67 := box392 :: neg46
private noncomputable def mask67 := fullMask 1 box392 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box392 ||| a) eq65
private noncomputable def box393 : List (Fin 29) := [5,6,12,16,18,19,25]
private noncomputable def box394 : List (Fin 29) := [4,6,9,16,19,21,25]
private noncomputable def box395 : List (Fin 29) := [3,8,11,13,17,21,25]
private noncomputable def box396 : List (Fin 29) := [4,6,10,13,17,24,25]
private noncomputable def box397 : List (Fin 29) := [3,5,8,13,18,24,28]
private noncomputable def box398 : List (Fin 29) := [3,6,11,13,19,23,25]
private noncomputable def box399 : List (Fin 29) := [3,4,11,12,18,25,28]
private noncomputable def box400 : List (Fin 29) := [4,5,8,12,19,25,27]
private noncomputable def box401 : List (Fin 29) := [5,8,11,14,17,19,24]
private noncomputable def box402 : List (Fin 29) := [3,5,11,13,17,21,28]
private noncomputable def box403 : List (Fin 29) := [4,6,10,14,18,21,25]
private noncomputable def box404 : List (Fin 29) := [4,6,8,12,19,21,28]
private noncomputable def box405 : List (Fin 29) := [5,9,11,13,17,19,24]
private noncomputable def box406 : List (Fin 29) := [4,8,11,15,18,19,24]
private noncomputable def box407 : List (Fin 29) := [4,5,9,12,18,24,27]
private noncomputable def leaf68 : SignCertificate.Tree 29 := .leaf [(203,box73),(7105,box392),(203,box10),(5829,box11),(870,box217),(1769,box393),(232,box394),(899,box395),(1044,box396),(1682,box397),(1189,box398),(1305,box399),(87,box400),(493,box401),(1827,box402),(580,box403),(2291,box404),(261,box405),(783,box406),(783,box407)] [] 7105
private theorem checked68 : leaf68.checkCount tally 6 376740 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box408 : List (Fin 29) := [2,4,7,13,18,20,25]
private noncomputable def pos69 := box408 :: pos67
private noncomputable def neg69 := box408 :: neg46
private noncomputable def mask69 := fullMask 1 box408 ||| mask67
private theorem eq69 : fullUnion 1 pos69 = mask69 := congrArg (fun a => fullMask 1 box408 ||| a) eq67
private noncomputable def box409 : List (Fin 29) := [1,6,10,17,19,25,27]
private noncomputable def box410 : List (Fin 29) := [1,6,10,19,22,24,26]
private noncomputable def box411 : List (Fin 29) := [1,6,11,14,19,24,28]
private noncomputable def box412 : List (Fin 29) := [4,5,8,15,17,24,27]
private noncomputable def box413 : List (Fin 29) := [3,8,11,12,16,22,26]
private noncomputable def box414 : List (Fin 29) := [3,8,9,12,17,20,28]
private noncomputable def box415 : List (Fin 29) := [3,6,11,12,15,22,28]
private noncomputable def box416 : List (Fin 29) := [3,6,10,12,16,22,28]
private noncomputable def box417 : List (Fin 29) := [1,5,12,17,21,23,27]
private noncomputable def box418 : List (Fin 29) := [1,5,9,16,22,24,28]
private noncomputable def box419 : List (Fin 29) := [1,6,11,16,22,24,26]
private noncomputable def box420 : List (Fin 29) := [4,6,12,14,17,22,24]
private noncomputable def leaf70 : SignCertificate.Tree 29 := .leaf [(58,box409),(29,box410),(986,box411),(29,box412),(2987,box408),(1566,box11),(493,box413),(232,box414),(203,box415),(377,box416),(377,box417),(232,box418),(348,box419),(145,box10),(29,box420),(319,box217)] [] 2030
private theorem checked70 : leaf70.checkCount tally 6 376740 mask67 pos67 neg69 := by decide +kernel
private theorem ok70 : SignCertificate.Excludes 28 6 pos67 neg69 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf70 thresholdOK eq67 checked70
private noncomputable def box421 : List (Fin 29) := [1,5,10,11,15,22,27]
private noncomputable def pos71 := box421 :: pos69
private noncomputable def neg71 := box421 :: neg46
private noncomputable def mask71 := fullMask 1 box421 ||| mask69
private theorem eq71 : fullUnion 1 pos71 = mask71 := congrArg (fun a => fullMask 1 box421 ||| a) eq69
private noncomputable def box422 : List (Fin 29) := [3,7,9,12,16,21,28]
private noncomputable def box423 : List (Fin 29) := [3,8,9,12,17,23,26]
private noncomputable def box424 : List (Fin 29) := [3,6,9,17,19,22,25]
private noncomputable def box425 : List (Fin 29) := [4,6,11,12,18,23,25]
private noncomputable def box426 : List (Fin 29) := [4,7,8,15,18,23,25]
private noncomputable def box427 : List (Fin 29) := [4,7,12,14,17,19,25]
private noncomputable def box428 : List (Fin 29) := [2,6,13,16,19,21,25]
private noncomputable def box429 : List (Fin 29) := [3,8,12,17,18,20,23]
private noncomputable def box430 : List (Fin 29) := [3,6,9,13,17,21,28]
private noncomputable def box431 : List (Fin 29) := [3,4,8,17,19,23,28]
private noncomputable def box432 : List (Fin 29) := [4,6,8,13,19,23,26]
private noncomputable def box433 : List (Fin 29) := [3,6,8,12,16,24,28]
private noncomputable def box434 : List (Fin 29) := [4,8,9,12,17,21,26]
private noncomputable def box435 : List (Fin 29) := [4,8,9,16,17,20,25]
private noncomputable def box436 : List (Fin 29) := [2,6,8,12,18,25,28]
private noncomputable def box437 : List (Fin 29) := [2,7,8,13,18,23,28]
private noncomputable def box438 : List (Fin 29) := [4,7,9,13,19,21,25]
private noncomputable def leaf72 : SignCertificate.Tree 29 := .leaf [(21373,box73),(6670,box422),(812,box423),(28623,box421),(2813,box424),(464,box425),(2958,box426),(8178,box427),(3596,box428),(29,box429),(2900,box10),(4350,box217),(7888,box430),(3161,box431),(3422,box432),(7250,box433),(116,box434),(2871,box435),(290,box436),(3364,box437),(7453,box438)] [] 28623
private theorem checked72 : leaf72.checkCount tally 6 376740 mask69 pos69 neg71 := by decide +kernel
private theorem ok72 : SignCertificate.Excludes 28 6 pos69 neg71 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf72 thresholdOK eq69 checked72
private noncomputable def box439 : List (Fin 29) := [4,7,8,11,16,19,22]
private noncomputable def pos73 := box439 :: pos71
private noncomputable def neg73 := box439 :: neg46
private noncomputable def mask73 := fullMask 1 box439 ||| mask71
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box439 ||| a) eq71
private noncomputable def box440 : List (Fin 29) := [2,5,9,15,17,23,28]
private noncomputable def box441 : List (Fin 29) := [2,5,9,13,21,24,27]
private noncomputable def box442 : List (Fin 29) := [2,7,10,15,19,22,25]
private noncomputable def box443 : List (Fin 29) := [1,5,13,15,17,25,28]
private noncomputable def box444 : List (Fin 29) := [1,4,11,16,21,24,28]
private noncomputable def box445 : List (Fin 29) := [3,6,12,13,17,23,25]
private noncomputable def box446 : List (Fin 29) := [3,5,9,12,17,23,28]
private noncomputable def box447 : List (Fin 29) := [1,6,12,15,21,24,26]
private noncomputable def box448 : List (Fin 29) := [1,6,10,14,18,25,28]
private noncomputable def box449 : List (Fin 29) := [1,5,12,13,20,25,28]
private noncomputable def box450 : List (Fin 29) := [1,6,8,15,21,25,28]
private noncomputable def box451 : List (Fin 29) := [1,6,9,13,21,25,28]
private noncomputable def box452 : List (Fin 29) := [3,5,10,15,19,23,25]
private noncomputable def box453 : List (Fin 29) := [1,5,10,15,23,25,27]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(87,box440),(609,box441),(29,box442),(4147,box73),(1392,box11),(1972,box285),(4843,box439),(116,box443),(29,box444),(493,box445),(2204,box446),(1073,box447),(725,box448),(1102,box449),(29,box450),(580,box451),(203,box452),(551,box453)] [] 4872
private theorem checked74 : leaf74.checkCount tally 6 376740 mask71 pos71 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos71 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq71 checked74
private noncomputable def box454 : List (Fin 29) := [3,6,9,12,15,19,23]
private noncomputable def pos75 := box454 :: pos73
private noncomputable def neg75 := box454 :: neg46
private noncomputable def mask75 : Nat := unionDigits% 29 1 1 mask44 [0,1,11,16,23,25,27] [1,2,6,15,16,23,28] [1,3,6,11,17,26,27] [1,2,7,16,20,22,26] [2,4,7,13,18,20,25] [1,5,10,11,15,22,27] [4,7,8,11,16,19,22] [3,6,9,12,15,19,23]
private theorem cached75 : fullMask 1 box454 ||| mask73 = mask75 := by decide +kernel
private theorem eq75 : fullUnion 1 pos75 = mask75 := (congrArg (fun a => fullMask 1 box454 ||| a) eq73).trans cached75
private noncomputable def box455 : List (Fin 29) := [1,5,11,17,19,22,28]
private noncomputable def box456 : List (Fin 29) := [4,5,8,11,20,25,27]
private noncomputable def box457 : List (Fin 29) := [2,5,8,16,18,25,27]
private noncomputable def box458 : List (Fin 29) := [4,6,8,11,17,22,28]
private noncomputable def box459 : List (Fin 29) := [2,7,8,14,17,22,28]
private noncomputable def box460 : List (Fin 29) := [5,7,8,10,17,22,28]
private noncomputable def box461 : List (Fin 29) := [1,4,10,15,20,25,28]
private noncomputable def box462 : List (Fin 29) := [1,5,7,16,23,25,28]
private noncomputable def box463 : List (Fin 29) := [5,7,10,11,16,22,26]
private noncomputable def box464 : List (Fin 29) := [2,5,11,13,17,24,27]
private noncomputable def box465 : List (Fin 29) := [1,7,11,16,18,22,27]
private noncomputable def box466 : List (Fin 29) := [4,5,10,13,17,21,27]
private noncomputable def box467 : List (Fin 29) := [1,4,11,14,21,25,28]
private noncomputable def box468 : List (Fin 29) := [1,4,8,16,22,26,28]
private noncomputable def box469 : List (Fin 29) := [1,8,11,14,17,24,27]
private noncomputable def box470 : List (Fin 29) := [1,7,8,13,21,25,28]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(2349,box73),(3654,box454),(377,box11),(580,box455),(348,box456),(87,box457),(435,box458),(29,box459),(377,box460),(319,box217),(290,box461),(58,box462),(203,box463),(580,box464),(609,box465),(812,box466),(58,box467),(493,box468),(232,box469),(725,box470)] [] 3045
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box471 : List (Fin 29) := [4,5,8,11,13,17,28]
private noncomputable def pos77 := box471 :: pos75
private noncomputable def neg77 := box471 :: neg46
private noncomputable def mask77 := fullMask 1 box471 ||| mask75
private theorem eq77 : fullUnion 1 pos77 = mask77 := congrArg (fun a => fullMask 1 box471 ||| a) eq75
private noncomputable def box472 : List (Fin 29) := [2,4,8,16,19,23,28]
private noncomputable def box473 : List (Fin 29) := [5,9,10,11,18,23,24]
private noncomputable def box474 : List (Fin 29) := [3,7,11,14,17,21,24]
private noncomputable def box475 : List (Fin 29) := [1,7,12,19,20,23,24]
private noncomputable def box476 : List (Fin 29) := [1,4,12,17,21,23,27]
private noncomputable def box477 : List (Fin 29) := [1,6,12,16,21,23,25]
private noncomputable def box478 : List (Fin 29) := [1,7,10,16,19,22,27]
private noncomputable def box479 : List (Fin 29) := [2,8,10,15,16,21,26]
private noncomputable def box480 : List (Fin 29) := [2,6,11,15,18,22,25]
private noncomputable def box481 : List (Fin 29) := [2,6,9,15,21,23,25]
private noncomputable def box482 : List (Fin 29) := [3,7,9,15,18,21,25]
private noncomputable def box483 : List (Fin 29) := [2,6,9,14,16,22,28]
private noncomputable def box484 : List (Fin 29) := [3,6,10,14,18,22,25]
private noncomputable def box485 : List (Fin 29) := [3,6,10,12,18,22,26]
private noncomputable def box486 : List (Fin 29) := [3,5,8,12,19,24,27]
private noncomputable def box487 : List (Fin 29) := [3,7,10,12,15,22,27]
private noncomputable def box488 : List (Fin 29) := [3,6,9,12,20,21,27]
private noncomputable def box489 : List (Fin 29) := [3,5,7,14,19,24,27]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(1363,box472),(16327,box73),(551,box473),(1363,box474),(18734,box471),(957,box475),(609,box476),(87,box217),(10179,box477),(8236,box478),(319,box479),(5017,box11),(58,box480),(2030,box481),(8004,box482),(609,box483),(435,box484),(4060,box485),(1363,box486),(2088,box487),(3335,box488),(58,box489)] [] 20706
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box490 : List (Fin 29) := [2,5,7,11,13,24,28]
private noncomputable def pos79 := box490 :: pos77
private noncomputable def neg79 := box490 :: neg46
private noncomputable def mask79 := fullMask 1 box490 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box490 ||| a) eq77
private noncomputable def box491 : List (Fin 29) := [3,4,9,14,18,23,27]
private noncomputable def box492 : List (Fin 29) := [1,5,10,16,20,22,28]
private noncomputable def box493 : List (Fin 29) := [1,4,12,15,21,22,28]
private noncomputable def box494 : List (Fin 29) := [1,6,12,15,19,22,26]
private noncomputable def box495 : List (Fin 29) := [1,8,12,15,17,21,26]
private noncomputable def box496 : List (Fin 29) := [1,8,11,15,17,22,26]
private noncomputable def box497 : List (Fin 29) := [4,6,9,11,17,22,27]
private noncomputable def box498 : List (Fin 29) := [3,6,10,13,17,20,27]
private noncomputable def box499 : List (Fin 29) := [3,5,10,16,19,21,25]
private noncomputable def box500 : List (Fin 29) := [3,6,9,16,18,21,25]
private noncomputable def box501 : List (Fin 29) := [3,4,10,17,19,23,25]
private noncomputable def box502 : List (Fin 29) := [1,8,11,16,18,19,28]
private noncomputable def box503 : List (Fin 29) := [1,7,10,18,19,22,26]
private noncomputable def box504 : List (Fin 29) := [1,4,10,17,20,25,27]
private noncomputable def box505 : List (Fin 29) := [3,6,8,14,18,21,27]
private noncomputable def box506 : List (Fin 29) := [4,6,8,13,17,21,27]
private noncomputable def box507 : List (Fin 29) := [1,4,8,19,21,26,27]
private noncomputable def box508 : List (Fin 29) := [4,7,9,14,17,19,26]
private noncomputable def box509 : List (Fin 29) := [3,8,10,14,16,19,26]
private noncomputable def box510 : List (Fin 29) := [4,8,11,13,17,18,25]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(4524,box491),(899,box492),(9483,box73),(29174,box490),(3567,box493),(12615,box494),(4843,box495),(1218,box496),(16124,box217),(1537,box497),(1508,box498),(11542,box11),(7076,box499),(12760,box500),(4959,box501),(3509,box502),(1189,box503),(9135,box504),(3973,box505),(4756,box506),(174,box507),(6786,box508),(841,box509),(1711,box510)] [] 37149
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box511 : List (Fin 29) := [2,4,8,14,17,24,26]
private noncomputable def pos81 := box511 :: pos79
private noncomputable def neg81 := box511 :: neg46
private noncomputable def mask81 := fullMask 1 box511 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box511 ||| a) eq79
private noncomputable def box512 : List (Fin 29) := [1,6,9,16,20,23,26]
private noncomputable def box513 : List (Fin 29) := [4,7,9,12,17,21,25]
private noncomputable def box514 : List (Fin 29) := [3,5,10,13,19,22,25]
private noncomputable def box515 : List (Fin 29) := [5,6,10,13,16,21,24]
private noncomputable def box516 : List (Fin 29) := [1,6,10,13,19,22,28]
private noncomputable def box517 : List (Fin 29) := [3,7,11,16,18,19,23]
private noncomputable def box518 : List (Fin 29) := [3,7,10,12,16,20,27]
private noncomputable def box519 : List (Fin 29) := [3,5,9,13,18,21,27]
private noncomputable def box520 : List (Fin 29) := [3,5,11,13,17,20,27]
private noncomputable def box521 : List (Fin 29) := [1,6,11,17,18,24,25]
private noncomputable def box522 : List (Fin 29) := [3,5,7,11,18,25,28]
private noncomputable def box523 : List (Fin 29) := [2,6,11,13,16,21,27]
private noncomputable def box524 : List (Fin 29) := [1,7,10,15,18,21,27]
private noncomputable def box525 : List (Fin 29) := [1,5,12,16,19,21,27]
private noncomputable def box526 : List (Fin 29) := [4,6,9,13,16,21,26]
private noncomputable def box527 : List (Fin 29) := [3,6,11,14,16,19,26]
private noncomputable def box528 : List (Fin 29) := [1,4,9,16,19,24,28]
private noncomputable def box529 : List (Fin 29) := [3,6,9,15,17,21,25]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(174,box11),(87,box512),(145,box73),(290,box217),(319,box511),(174,box513),(87,box514),(29,box515),(232,box516),(58,box517),(29,box518),(29,box519),(58,box520),(29,box521),(290,box522),(145,box523),(58,box524),(116,box525),(29,box526),(29,box527),(87,box528),(29,box529)] [] 609
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box530 : List (Fin 29) := [1,7,9,13,20,22,26]
private noncomputable def box531 : List (Fin 29) := [1,7,9,13,17,21,28]
private noncomputable def box532 : List (Fin 29) := [1,10,11,12,14,24,27]
private noncomputable def box533 : List (Fin 29) := [2,6,13,15,18,19,23]
private noncomputable def box534 : List (Fin 29) := [1,3,5,16,22,27,28]
private noncomputable def box535 : List (Fin 29) := [3,4,5,12,22,25,28]
private noncomputable def box536 : List (Fin 29) := [1,4,5,17,22,25,28]
private noncomputable def box537 : List (Fin 29) := [0,6,13,17,20,23,26]
private noncomputable def box538 : List (Fin 29) := [0,7,9,11,23,27,28]
private noncomputable def box539 : List (Fin 29) := [5,8,10,11,15,18,25]
private noncomputable def box540 : List (Fin 29) := [5,7,9,11,17,19,25]
private noncomputable def box541 : List (Fin 29) := [4,8,10,11,16,19,25]
private noncomputable def box542 : List (Fin 29) := [0,3,12,18,21,24,28]
private noncomputable def box543 : List (Fin 29) := [3,7,11,12,18,19,24]
private noncomputable def box544 : List (Fin 29) := [3,7,8,12,17,21,26]
private noncomputable def box545 : List (Fin 29) := [3,7,10,12,16,21,24]
private noncomputable def box546 : List (Fin 29) := [3,8,11,12,17,21,22]
private noncomputable def box547 : List (Fin 29) := [1,6,11,14,16,20,28]
private noncomputable def box548 : List (Fin 29) := [4,6,10,13,14,21,25]
private noncomputable def box549 : List (Fin 29) := [2,6,11,13,16,21,25]
private noncomputable def box550 : List (Fin 29) := [2,4,6,16,20,25,27]
private noncomputable def leaf83 : SignCertificate.Tree 29 := .leaf [(26970,box346),(522,box530),(16733,box531),(6699,box532),(33640,box533),(34278,box534),(16414,box535),(8033,box536),(2175,box537),(16849,box538),(2349,box539),(36569,box540),(16820,box541),(928,box542),(10614,box543),(27579,box217),(4872,box544),(28246,box545),(2291,box546),(4408,box547),(43529,box548),(1044,box549),(12847,box550),(50112,box73)] [] 97643
private theorem checked83 : leaf83.checkCount tally 6 376740 mask81 pos81 neg46 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf83 thresholdOK eq81 checked83
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg46 := SignCertificate.splitExcludes box511 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg46 := SignCertificate.splitExcludes box490 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg46 := SignCertificate.splitExcludes box471 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg46 := SignCertificate.splitExcludes box454 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos71 neg46 := SignCertificate.splitExcludes box439 (by decide) ok75 ok74
private theorem ok71 : SignCertificate.Excludes 28 6 pos69 neg46 := SignCertificate.splitExcludes box421 (by decide) ok73 ok72
private theorem ok69 : SignCertificate.Excludes 28 6 pos67 neg46 := SignCertificate.splitExcludes box408 (by decide) ok71 ok70
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg46 := SignCertificate.splitExcludes box392 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg46 := SignCertificate.splitExcludes box377 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos47 neg46 := SignCertificate.splitExcludes box365 (by decide) ok65 ok64
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.splitExcludes box218 (by decide) ok63 ok48
private noncomputable def box551 : List (Fin 29) := [4,6,8,12,16,19,22]
private noncomputable def pos84 := box551 :: pos46
private noncomputable def neg84 := box551 :: neg21
private noncomputable def mask84 := fullMask 1 box551 ||| mask46
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box551 ||| a) eq46
private noncomputable def box552 : List (Fin 29) := [3,7,10,15,17,22,25]
private noncomputable def box553 : List (Fin 29) := [3,6,9,13,17,23,27]
private noncomputable def box554 : List (Fin 29) := [2,5,9,11,21,26,28]
private noncomputable def box555 : List (Fin 29) := [1,3,11,17,23,25,28]
private noncomputable def box556 : List (Fin 29) := [1,5,11,13,21,25,28]
private noncomputable def box557 : List (Fin 29) := [3,5,8,13,20,24,27]
private noncomputable def box558 : List (Fin 29) := [3,7,9,13,18,21,27]
private noncomputable def box559 : List (Fin 29) := [3,7,10,11,15,24,28]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(725,box73),(145,box552),(1102,box551),(116,box553),(464,box11),(87,box554),(261,box555),(406,box556),(29,box557),(203,box558),(58,box559)] [(232,box217)] 812
private theorem checked85 : leaf85.checkCount tally 6 376740 mask46 pos46 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos46 neg84 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq46 checked85
private noncomputable def box560 : List (Fin 29) := [3,5,9,11,15,21,23]
private noncomputable def pos86 := box560 :: pos84
private noncomputable def neg86 := box560 :: neg21
private noncomputable def mask86 := fullMask 1 box560 ||| mask84
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box560 ||| a) eq84
private noncomputable def box561 : List (Fin 29) := [1,8,11,12,17,26,28]
private noncomputable def box562 : List (Fin 29) := [1,8,10,13,19,26,27]
private noncomputable def box563 : List (Fin 29) := [1,7,9,13,19,25,28]
private noncomputable def box564 : List (Fin 29) := [1,7,8,15,19,25,28]
private noncomputable def box565 : List (Fin 29) := [1,6,8,17,18,27,28]
private noncomputable def box566 : List (Fin 29) := [1,7,13,15,17,22,28]
private noncomputable def box567 : List (Fin 29) := [6,7,10,13,17,19,26]
private noncomputable def box568 : List (Fin 29) := [4,7,8,13,17,22,27]
private noncomputable def box569 : List (Fin 29) := [4,6,11,13,17,19,28]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(203,box73),(319,box560),(29,box561),(29,box562),(29,box563),(58,box564),(29,box565),(29,box566),(29,box567),(58,box568),(29,box569)] [] 203
private theorem checked87 : leaf87.checkCount tally 6 376740 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box570 : List (Fin 29) := [1,6,8,11,15,21,28]
private noncomputable def pos88 := box570 :: pos86
private noncomputable def neg88 := box570 :: neg21
private noncomputable def mask88 := fullMask 1 box570 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box570 ||| a) eq86
private noncomputable def box571 : List (Fin 29) := [3,4,10,17,19,23,26]
private noncomputable def box572 : List (Fin 29) := [4,7,10,13,16,23,25]
private noncomputable def box573 : List (Fin 29) := [4,7,10,15,17,20,25]
private noncomputable def box574 : List (Fin 29) := [4,5,13,16,17,22,25]
private noncomputable def box575 : List (Fin 29) := [3,7,9,12,17,22,27]
private noncomputable def box576 : List (Fin 29) := [2,5,9,17,19,22,27]
private noncomputable def box577 : List (Fin 29) := [4,7,12,16,19,20,23]
private noncomputable def box578 : List (Fin 29) := [5,7,9,12,19,22,25]
private noncomputable def box579 : List (Fin 29) := [4,5,10,12,19,22,27]
private noncomputable def box580 : List (Fin 29) := [4,9,11,13,18,19,25]
private noncomputable def box581 : List (Fin 29) := [3,5,11,16,19,22,25]
private noncomputable def box582 : List (Fin 29) := [5,9,12,13,17,19,24]
private noncomputable def box583 : List (Fin 29) := [3,5,12,13,17,22,27]
private noncomputable def box584 : List (Fin 29) := [3,5,9,13,18,23,27]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(1247,box73),(1421,box570),(174,box571),(174,box11),(725,box572),(145,box573),(87,box574),(493,box575),(174,box576),(29,box577),(29,box578),(203,box579),(58,box580),(377,box581),(174,box582),(58,box583),(319,box584)] [] 1421
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box585 : List (Fin 29) := [1,4,8,16,19,22,25]
private noncomputable def pos90 := box585 :: pos88
private noncomputable def neg90 := box585 :: neg21
private noncomputable def mask90 := fullMask 1 box585 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box585 ||| a) eq88
private noncomputable def box586 : List (Fin 29) := [4,7,11,13,18,21,24]
private noncomputable def box587 : List (Fin 29) := [3,6,10,12,17,21,28]
private noncomputable def box588 : List (Fin 29) := [3,7,9,12,17,21,28]
private noncomputable def box589 : List (Fin 29) := [2,6,9,13,18,23,27]
private noncomputable def box590 : List (Fin 29) := [2,6,11,12,17,24,27]
private noncomputable def box591 : List (Fin 29) := [3,6,11,15,17,20,26]
private noncomputable def box592 : List (Fin 29) := [3,7,11,13,17,20,26]
private noncomputable def box593 : List (Fin 29) := [2,5,12,15,18,22,26]
private noncomputable def box594 : List (Fin 29) := [3,5,7,12,20,24,28]
private noncomputable def box595 : List (Fin 29) := [2,5,9,12,18,24,28]
private noncomputable def box596 : List (Fin 29) := [5,7,11,12,15,21,26]
private noncomputable def box597 : List (Fin 29) := [2,5,7,13,21,24,28]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(319,box73),(145,box586),(1015,box585),(551,box587),(29,box588),(696,box11),(261,box589),(58,box590),(145,box591),(377,box592),(116,box593),(174,box594),(29,box595),(58,box596),(232,box597)] [] 1015
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box598 : List (Fin 29) := [1,4,11,13,16,21,26]
private noncomputable def pos92 := box598 :: pos90
private noncomputable def neg92 := box598 :: neg21
private noncomputable def mask92 := fullMask 1 box598 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box598 ||| a) eq90
private noncomputable def box599 : List (Fin 29) := [0,5,10,21,23,25,28]
private noncomputable def box600 : List (Fin 29) := [1,6,9,16,18,24,28]
private noncomputable def box601 : List (Fin 29) := [3,8,9,16,19,20,25]
private noncomputable def box602 : List (Fin 29) := [5,7,9,12,17,22,25]
private noncomputable def box603 : List (Fin 29) := [2,6,9,10,19,25,28]
private noncomputable def box604 : List (Fin 29) := [3,7,9,10,19,22,28]
private noncomputable def box605 : List (Fin 29) := [5,7,10,13,18,19,25]
private noncomputable def box606 : List (Fin 29) := [4,8,10,13,18,19,25]
private noncomputable def box607 : List (Fin 29) := [3,6,10,14,17,19,28]
private noncomputable def box608 : List (Fin 29) := [5,6,8,15,19,22,25]
private noncomputable def box609 : List (Fin 29) := [3,6,8,12,17,23,28]
private noncomputable def box610 : List (Fin 29) := [2,5,8,16,19,23,27]
private noncomputable def box611 : List (Fin 29) := [2,6,7,15,18,23,28]
private noncomputable def box612 : List (Fin 29) := [2,5,12,15,19,23,25]
private noncomputable def box613 : List (Fin 29) := [5,8,11,12,17,20,24]
private noncomputable def box614 : List (Fin 29) := [3,5,10,15,20,22,25]
private noncomputable def box615 : List (Fin 29) := [3,5,9,11,17,24,28]
private noncomputable def box616 : List (Fin 29) := [2,5,7,12,20,25,28]
private noncomputable def box617 : List (Fin 29) := [5,8,9,14,18,20,24]
private noncomputable def box618 : List (Fin 29) := [2,7,8,12,17,24,28]
private noncomputable def box619 : List (Fin 29) := [3,7,10,18,19,20,24]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(232609,box73),(362790,box598),(5655,box599),(5655,box600),(1015,box601),(129862,box602),(20880,box603),(71949,box604),(7308,box605),(5655,box606),(12557,box607),(130181,box11),(132733,box608),(166228,box609),(15428,box610),(30392,box611),(20561,box612),(3219,box613),(33901,box614),(2436,box615),(10875,box616),(6467,box617),(37700,box618),(80359,box619)] [] 368445
private theorem checked93 : leaf93.checkCount tally 6 376740 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box620 : List (Fin 29) := [3,5,7,9,11,23,28]
private noncomputable def pos94 := box620 :: pos92
private noncomputable def neg94 := box620 :: neg21
private noncomputable def mask94 := fullMask 1 box620 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box620 ||| a) eq92
private noncomputable def box621 : List (Fin 29) := [1,8,13,17,19,22,25]
private noncomputable def box622 : List (Fin 29) := [4,6,10,14,16,22,25]
private noncomputable def box623 : List (Fin 29) := [4,8,11,13,16,19,25]
private noncomputable def box624 : List (Fin 29) := [1,10,12,15,17,21,27]
private noncomputable def box625 : List (Fin 29) := [4,6,10,13,15,21,27]
private noncomputable def box626 : List (Fin 29) := [3,6,10,12,16,22,27]
private noncomputable def box627 : List (Fin 29) := [6,8,11,15,16,21,22]
private noncomputable def box628 : List (Fin 29) := [4,6,8,16,19,22,25]
private noncomputable def box629 : List (Fin 29) := [1,6,14,17,19,21,27]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(203,box73),(203,box620),(87,box621),(29,box622),(58,box623),(87,box624),(58,box625),(29,box626),(29,box627),(29,box628),(29,box629)] [] 203
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box630 : List (Fin 29) := [1,6,11,13,17,22,25]
private noncomputable def pos96 := box630 :: pos94
private noncomputable def neg96 := box630 :: neg21
private noncomputable def mask96 : Nat := unionDigits% 29 1 1 mask44 [0,8,12,15,20,22,23] [4,6,8,12,16,19,22] [3,5,9,11,15,21,23] [1,6,8,11,15,21,28] [1,4,8,16,19,22,25] [1,4,11,13,16,21,26] [3,5,7,9,11,23,28] [1,6,11,13,17,22,25]
private theorem cached96 : fullMask 1 box630 ||| mask94 = mask96 := by decide +kernel
private theorem eq96 : fullUnion 1 pos96 = mask96 := (congrArg (fun a => fullMask 1 box630 ||| a) eq94).trans cached96
private noncomputable def box631 : List (Fin 29) := [4,7,8,10,16,23,28]
private noncomputable def box632 : List (Fin 29) := [3,5,9,12,19,21,28]
private noncomputable def box633 : List (Fin 29) := [3,8,10,14,17,20,24]
private noncomputable def box634 : List (Fin 29) := [3,5,8,16,17,21,28]
private noncomputable def box635 : List (Fin 29) := [4,5,10,14,16,21,27]
private noncomputable def box636 : List (Fin 29) := [2,7,10,15,18,19,27]
private noncomputable def box637 : List (Fin 29) := [2,4,7,16,20,23,28]
private noncomputable def box638 : List (Fin 29) := [3,5,8,12,18,24,27]
private noncomputable def box639 : List (Fin 29) := [3,4,8,15,17,23,28]
private noncomputable def box640 : List (Fin 29) := [5,7,8,12,18,21,26]
private noncomputable def box641 : List (Fin 29) := [4,7,9,12,16,21,26]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(87,box11),(29,box631),(116,box73),(203,box630),(58,box632),(29,box633),(29,box634),(29,box635),(29,box636),(58,box637),(58,box638),(29,box639),(29,box640),(58,box641)] [] 203
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box642 : List (Fin 29) := [4,8,9,11,13,19,25]
private noncomputable def pos98 := box642 :: pos96
private noncomputable def neg98 := box642 :: neg21
private noncomputable def mask98 := fullMask 1 box642 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box642 ||| a) eq96
private noncomputable def box643 : List (Fin 29) := [4,6,8,12,17,21,27]
private noncomputable def box644 : List (Fin 29) := [3,6,10,12,17,22,26]
private noncomputable def box645 : List (Fin 29) := [3,6,7,12,18,22,28]
private noncomputable def box646 : List (Fin 29) := [3,6,8,12,18,22,27]
private noncomputable def box647 : List (Fin 29) := [1,4,7,17,20,25,28]
private noncomputable def box648 : List (Fin 29) := [1,5,7,16,21,24,28]
private noncomputable def box649 : List (Fin 29) := [1,3,7,17,21,26,28]
private noncomputable def box650 : List (Fin 29) := [1,3,13,17,21,22,28]
private noncomputable def box651 : List (Fin 29) := [3,7,10,13,17,20,25]
private noncomputable def box652 : List (Fin 29) := [1,4,12,16,20,23,27]
private noncomputable def box653 : List (Fin 29) := [5,7,12,15,16,20,22]
private noncomputable def box654 : List (Fin 29) := [1,5,11,16,19,23,27]
private noncomputable def box655 : List (Fin 29) := [5,6,12,15,16,21,23]
private noncomputable def box656 : List (Fin 29) := [3,8,10,15,17,21,23]
private noncomputable def box657 : List (Fin 29) := [5,7,10,15,17,20,22]
private noncomputable def box658 : List (Fin 29) := [4,7,10,15,16,22,23]
private noncomputable def box659 : List (Fin 29) := [1,7,10,16,18,21,28]
private noncomputable def box660 : List (Fin 29) := [2,5,7,16,17,23,28]
private noncomputable def box661 : List (Fin 29) := [3,6,10,12,15,22,27]
private noncomputable def box662 : List (Fin 29) := [1,5,7,17,22,23,28]
private noncomputable def box663 : List (Fin 29) := [1,5,8,16,21,23,28]
private noncomputable def box664 : List (Fin 29) := [2,6,12,15,17,22,25]
private noncomputable def box665 : List (Fin 29) := [2,5,10,16,17,21,27]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(812,box11),(2842,box73),(348,box643),(319,box644),(435,box645),(145,box646),(2842,box642),(261,box647),(812,box648),(493,box649),(493,box650),(319,box651),(29,box652),(29,box653),(812,box654),(783,box655),(116,box656),(174,box657),(174,box658),(232,box659),(406,box660),(1334,box661),(319,box662),(203,box663),(232,box664),(174,box665)] [] 3654
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box666 : List (Fin 29) := [1,8,10,13,16,22,28]
private noncomputable def box667 : List (Fin 29) := [2,7,10,12,19,20,26]
private noncomputable def box668 : List (Fin 29) := [3,8,11,15,16,18,24]
private noncomputable def box669 : List (Fin 29) := [4,9,12,14,16,18,22]
private noncomputable def box670 : List (Fin 29) := [3,6,12,16,17,18,25]
private noncomputable def box671 : List (Fin 29) := [5,6,11,14,16,18,25]
private noncomputable def box672 : List (Fin 29) := [5,6,10,14,17,18,25]
private noncomputable def box673 : List (Fin 29) := [4,7,8,9,20,22,27]
private noncomputable def box674 : List (Fin 29) := [2,4,7,16,20,22,27]
private noncomputable def box675 : List (Fin 29) := [2,4,11,16,17,20,27]
private noncomputable def box676 : List (Fin 29) := [4,7,11,13,15,20,24]
private noncomputable def box677 : List (Fin 29) := [1,5,9,15,19,22,28]
private noncomputable def box678 : List (Fin 29) := [2,6,7,13,19,22,27]
private noncomputable def box679 : List (Fin 29) := [1,5,11,13,19,24,27]
private noncomputable def box680 : List (Fin 29) := [1,5,7,17,19,23,28]
private noncomputable def box681 : List (Fin 29) := [5,6,11,13,17,19,24]
private noncomputable def box682 : List (Fin 29) := [3,5,6,13,18,22,28]
private noncomputable def box683 : List (Fin 29) := [3,5,8,11,18,21,28]
private noncomputable def box684 : List (Fin 29) := [1,6,11,18,20,21,26]
private noncomputable def box685 : List (Fin 29) := [1,4,9,11,21,25,28]
private noncomputable def box686 : List (Fin 29) := [3,6,8,12,17,21,27]
private noncomputable def box687 : List (Fin 29) := [3,6,9,11,20,21,26]
private noncomputable def box688 : List (Fin 29) := [3,6,10,12,19,21,25]
private noncomputable def box689 : List (Fin 29) := [4,7,8,13,16,23,25]
private noncomputable def box690 : List (Fin 29) := [2,5,7,16,22,23,25]
private noncomputable def box691 : List (Fin 29) := [2,4,7,12,22,25,26]
private noncomputable def leaf100 : SignCertificate.Tree 29 := .leaf [(7598,box666),(1856,box667),(4959,box668),(2262,box669),(2668,box670),(145,box671),(899,box672),(435,box673),(1392,box674),(3306,box10),(3683,box675),(14355,box73),(4843,box676),(12789,box11),(7859,box677),(522,box678),(2320,box679),(6612,box680),(3973,box681),(1740,box682),(2001,box683),(1421,box684),(4640,box685),(9309,box686),(2465,box687),(7308,box688),(6148,box689),(1595,box690),(7047,box691)] [] 30450
private theorem checked100 : leaf100.checkCount tally 6 376740 mask98 pos98 neg21 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 neg21 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf100 thresholdOK eq98 checked100
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 neg21 := SignCertificate.splitExcludes box642 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg21 := SignCertificate.splitExcludes box630 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg21 := SignCertificate.splitExcludes box620 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg21 := SignCertificate.splitExcludes box598 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg21 := SignCertificate.splitExcludes box585 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg21 := SignCertificate.splitExcludes box570 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos84 neg21 := SignCertificate.splitExcludes box560 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 28 6 pos46 neg21 := SignCertificate.splitExcludes box551 (by decide) ok86 ok85
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg21 := SignCertificate.splitExcludes box217 (by decide) ok84 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg21 := SignCertificate.splitExcludes box207 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg21 := SignCertificate.splitExcludes box189 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg21 := SignCertificate.splitExcludes box179 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg21 := SignCertificate.splitExcludes box171 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg21 := SignCertificate.splitExcludes box160 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg21 := SignCertificate.splitExcludes box146 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg21 := SignCertificate.splitExcludes box136 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg21 := SignCertificate.splitExcludes box122 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg21 := SignCertificate.splitExcludes box111 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos24 neg21 := SignCertificate.splitExcludes box96 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 neg21 := SignCertificate.splitExcludes box57 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos7 neg21 := SignCertificate.splitExcludes box74 (by decide) ok24 ok23
private noncomputable def box692 : List (Fin 29) := [1,3,10,13,18,20,22]
private noncomputable def pos101 := box692 :: pos21
private noncomputable def neg101 := box692 :: neg0
private noncomputable def mask101 := fullMask 1 box692 ||| mask21
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box692 ||| a) eq21
private noncomputable def box693 : List (Fin 29) := [6,7,8,12,15,25,28]
private noncomputable def box694 : List (Fin 29) := [2,5,8,16,18,27,28]
private noncomputable def box695 : List (Fin 29) := [2,6,7,16,19,27,28]
private noncomputable def box696 : List (Fin 29) := [2,7,9,14,16,25,28]
private noncomputable def box697 : List (Fin 29) := [4,6,9,11,17,24,28]
private noncomputable def box698 : List (Fin 29) := [5,7,8,12,17,25,27]
private noncomputable def box699 : List (Fin 29) := [2,6,8,16,20,26,27]
private noncomputable def box700 : List (Fin 29) := [4,6,8,16,19,23,26]
private noncomputable def box701 : List (Fin 29) := [4,6,8,12,16,26,28]
private noncomputable def box702 : List (Fin 29) := [2,5,7,16,22,25,28]
private noncomputable def box703 : List (Fin 29) := [4,6,9,12,17,24,27]
private noncomputable def box704 : List (Fin 29) := [2,6,8,17,19,23,28]
private noncomputable def box705 : List (Fin 29) := [2,7,9,12,18,25,28]
private noncomputable def leaf102 : SignCertificate.Tree 29 := .leaf [(3364,box10),(9280,box692),(1653,box693),(145,box694),(348,box695),(493,box696),(580,box697),(3132,box11),(1653,box698),(348,box699),(1769,box700),(899,box701),(928,box702),(870,box703),(29,box704),(1421,box705)] [] 6496
private theorem checked102 : leaf102.checkCount tally 6 376740 mask21 pos21 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 28 6 pos21 neg101 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf102 thresholdOK eq21 checked102
private noncomputable def box706 : List (Fin 29) := [1,3,6,16,18,22,25]
private noncomputable def pos103 := box706 :: pos101
private noncomputable def neg103 := box706 :: neg0
private noncomputable def mask103 := fullMask 1 box706 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box706 ||| a) eq101
private noncomputable def box707 : List (Fin 29) := [2,8,10,13,20,21,28]
private noncomputable def box708 : List (Fin 29) := [2,8,10,12,20,24,27]
private noncomputable def box709 : List (Fin 29) := [5,7,10,12,14,23,28]
private noncomputable def box710 : List (Fin 29) := [5,9,10,12,15,20,28]
private noncomputable def box711 : List (Fin 29) := [4,8,10,12,16,20,28]
private noncomputable def box712 : List (Fin 29) := [5,7,11,12,18,21,26]
private noncomputable def box713 : List (Fin 29) := [4,5,8,12,19,24,28]
private noncomputable def box714 : List (Fin 29) := [5,9,12,13,18,21,24]
private noncomputable def box715 : List (Fin 29) := [5,7,12,13,20,22,24]
private noncomputable def box716 : List (Fin 29) := [5,7,11,13,15,21,27]
private noncomputable def box717 : List (Fin 29) := [4,8,11,13,16,21,26]
private noncomputable def leaf104 : SignCertificate.Tree 29 := .leaf [(1624,box707),(58,box708),(435,box10),(5626,box706),(3219,box11),(319,box709),(58,box710),(928,box711),(435,box712),(725,box713),(464,box714),(58,box715),(377,box716),(319,box717),(493,box131)] [] 3654
private theorem checked104 : leaf104.checkCount tally 6 376740 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 28 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box718 : List (Fin 29) := [1,4,7,11,14,19,28]
private noncomputable def pos105 := box718 :: pos103
private noncomputable def neg105 := box718 :: neg0
private noncomputable def mask105 : Nat := unionDigits% 29 1 1 seedMask [1,5,7,12,17,21,25] [3,6,7,11,12,16,20] [2,5,8,10,14,19,24] [0,6,8,14,20,24,27] [0,2,14,18,20,24,26] [1,3,10,13,18,20,22] [1,3,6,16,18,22,25] [1,4,7,11,14,19,28]
private theorem cached105 : fullMask 1 box718 ||| mask103 = mask105 := by decide +kernel
private theorem eq105 : fullUnion 1 pos105 = mask105 := (congrArg (fun a => fullMask 1 box718 ||| a) eq103).trans cached105
private noncomputable def box719 : List (Fin 29) := [2,8,9,16,21,23,26]
private noncomputable def box720 : List (Fin 29) := [3,6,10,12,20,25,26]
private noncomputable def box721 : List (Fin 29) := [3,6,15,16,19,21,25]
private noncomputable def box722 : List (Fin 29) := [3,8,12,16,18,22,24]
private noncomputable def box723 : List (Fin 29) := [3,6,13,16,18,22,25]
private noncomputable def box724 : List (Fin 29) := [2,6,10,17,19,22,27]
private noncomputable def box725 : List (Fin 29) := [2,9,10,17,20,24,25]
private noncomputable def box726 : List (Fin 29) := [2,6,11,18,22,24,25]
private noncomputable def box727 : List (Fin 29) := [2,8,12,16,20,22,25]
private noncomputable def box728 : List (Fin 29) := [2,6,12,19,20,24,25]
private noncomputable def box729 : List (Fin 29) := [4,6,9,18,20,22,25]
private noncomputable def box730 : List (Fin 29) := [3,8,12,17,18,20,25]
private noncomputable def box731 : List (Fin 29) := [3,6,9,12,18,25,27]
private noncomputable def box732 : List (Fin 29) := [3,6,9,17,19,22,26]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(87,box719),(319,box720),(2610,box10),(4437,box718),(1827,box11),(203,box721),(986,box722),(435,box723),(725,box724),(174,box725),(174,box726),(261,box727),(232,box728),(174,box729),(580,box730),(493,box731),(290,box732)] [(261,box1),(1131,box2)] 3045
private theorem checked106 : leaf106.checkCount tally 6 376740 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq103 checked106
private theorem ok105 : SignCertificate.Excludes 28 6 pos103 neg0 := SignCertificate.splitExcludes box718 (by decide) region39 ok106
private theorem ok103 : SignCertificate.Excludes 28 6 pos101 neg0 := SignCertificate.splitExcludes box706 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 28 6 pos21 neg0 := SignCertificate.splitExcludes box692 (by decide) ok103 ok102
private theorem ok21 : SignCertificate.Excludes 28 6 pos7 neg0 := SignCertificate.splitExcludes box73 (by decide) ok101 ok22
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg0 := SignCertificate.splitExcludes box28 (by decide) ok21 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos3 neg0 := SignCertificate.splitExcludes box23 (by decide) ok7 ok6
private theorem ok3 : SignCertificate.Excludes 28 6 pos1 neg0 := SignCertificate.splitExcludes box18 (by decide) ok5 ok4
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.splitExcludes box12 (by decide) ok3 ok2
private noncomputable def box733 : List (Fin 29) := [3,4,7,10,14,16,22]
private noncomputable def pos108 := box733 :: pos0
private noncomputable def neg108 := box733 :: seedNeg
private noncomputable def mask108 := fullMask 1 box733 ||| mask0
private theorem eq108 : fullUnion 1 pos108 = mask108 := congrArg (fun a => fullMask 1 box733 ||| a) eq0
private noncomputable def box734 : List (Fin 29) := [2,6,11,12,19,24,28]
private noncomputable def box735 : List (Fin 29) := [2,8,9,12,19,24,28]
private noncomputable def box736 : List (Fin 29) := [1,9,12,15,20,25,27]
private noncomputable def box737 : List (Fin 29) := [1,9,11,16,20,25,27]
private noncomputable def box738 : List (Fin 29) := [1,8,12,17,20,24,27]
private noncomputable def box739 : List (Fin 29) := [2,9,15,17,18,20,27]
private noncomputable def box740 : List (Fin 29) := [1,6,11,17,19,25,28]
private noncomputable def box741 : List (Fin 29) := [1,8,10,15,20,25,28]
private noncomputable def box742 : List (Fin 29) := [2,6,9,15,19,25,27]
private noncomputable def leaf109 : SignCertificate.Tree 29 := .leaf [(203,box10),(232,box733),(58,box734),(58,box735),(29,box736),(29,box737),(58,box738),(29,box739),(29,box740),(58,box741),(58,box742)] [] 203
private theorem checked109 : leaf109.checkCount tally 6 376740 mask0 pos0 neg108 := by decide +kernel
private theorem ok109 : SignCertificate.Excludes 28 6 pos0 neg108 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf109 thresholdOK eq0 checked109
private noncomputable def box743 : List (Fin 29) := [3,7,8,10,12,15,19]
private noncomputable def pos110 := box743 :: pos108
private noncomputable def neg110 := box743 :: seedNeg
private noncomputable def mask110 := fullMask 1 box743 ||| mask108
private theorem eq110 : fullUnion 1 pos110 = mask110 := congrArg (fun a => fullMask 1 box743 ||| a) eq108
private noncomputable def box744 : List (Fin 29) := [2,4,9,18,22,24,28]
private noncomputable def box745 : List (Fin 29) := [2,6,9,14,20,25,27]
private noncomputable def box746 : List (Fin 29) := [2,6,9,16,19,24,27]
private noncomputable def box747 : List (Fin 29) := [1,6,11,15,20,25,28]
private noncomputable def box748 : List (Fin 29) := [1,8,11,16,22,24,27]
private noncomputable def box749 : List (Fin 29) := [1,4,14,18,22,25,28]
private noncomputable def box750 : List (Fin 29) := [1,6,11,17,22,25,27]
private noncomputable def box751 : List (Fin 29) := [2,6,11,15,18,23,27]
private noncomputable def box752 : List (Fin 29) := [2,4,11,16,20,24,28]
private noncomputable def leaf111 : SignCertificate.Tree 29 := .leaf [(232,box10),(232,box743),(29,box744),(58,box745),(29,box746),(29,box747),(29,box748),(87,box749),(29,box750),(29,box751),(58,box752)] [] 203
private theorem checked111 : leaf111.checkCount tally 6 376740 mask108 pos108 neg110 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 28 6 pos108 neg110 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf111 thresholdOK eq108 checked111
private noncomputable def box753 : List (Fin 29) := [2,6,8,11,15,18,20]
private noncomputable def pos112 := box753 :: pos110
private noncomputable def neg112 := box753 :: seedNeg
private noncomputable def mask112 := fullMask 1 box753 ||| mask110
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box753 ||| a) eq110
private noncomputable def box754 : List (Fin 29) := [1,4,10,19,23,27,28]
private noncomputable def box755 : List (Fin 29) := [3,4,12,14,21,25,27]
private noncomputable def box756 : List (Fin 29) := [1,4,12,16,25,26,28]
private noncomputable def box757 : List (Fin 29) := [1,8,10,14,21,25,28]
private noncomputable def box758 : List (Fin 29) := [1,7,10,14,21,26,28]
private noncomputable def leaf113 : SignCertificate.Tree 29 := .leaf [(203,box10),(377,box753),(87,box754),(58,box755),(29,box756),(58,box757),(29,box758)] [] 203
private theorem checked113 : leaf113.checkCount tally 6 376740 mask110 pos110 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 28 6 pos110 neg112 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf113 thresholdOK eq110 checked113
private noncomputable def box759 : List (Fin 29) := [1,3,7,11,16,22,25]
private noncomputable def pos114 := box759 :: pos112
private noncomputable def neg114 := box759 :: seedNeg
private noncomputable def mask114 := fullMask 1 box759 ||| mask112
private theorem eq114 : fullUnion 1 pos114 = mask114 := congrArg (fun a => fullMask 1 box759 ||| a) eq112
private noncomputable def box760 : List (Fin 29) := [5,6,16,17,18,22,24]
private noncomputable def box761 : List (Fin 29) := [4,6,9,15,18,20,28]
private noncomputable def box762 : List (Fin 29) := [6,8,12,14,16,19,27]
private noncomputable def box763 : List (Fin 29) := [6,9,10,17,18,19,26]
private noncomputable def box764 : List (Fin 29) := [5,8,10,13,14,23,28]
private noncomputable def box765 : List (Fin 29) := [4,10,13,15,19,20,24]
private noncomputable def box766 : List (Fin 29) := [2,9,11,15,19,20,28]
private noncomputable def box767 : List (Fin 29) := [6,8,10,14,16,19,28]
private noncomputable def box768 : List (Fin 29) := [6,9,10,13,15,20,28]
private noncomputable def leaf115 : SignCertificate.Tree 29 := .leaf [(1827,box10),(29,box760),(3248,box759),(174,box761),(116,box762),(290,box763),(116,box764),(232,box765),(406,box766),(116,box767),(1015,box768)] [] 1827
private theorem checked115 : leaf115.checkCount tally 6 376740 mask112 pos112 neg114 := by decide +kernel
private theorem ok115 : SignCertificate.Excludes 28 6 pos112 neg114 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf115 thresholdOK eq112 checked115
private noncomputable def box769 : List (Fin 29) := [2,6,8,10,14,19,24]
private noncomputable def pos116 := box769 :: pos114
private noncomputable def neg116 := box769 :: seedNeg
private noncomputable def mask116 := fullMask 1 box769 ||| mask114
private theorem eq116 : fullUnion 1 pos116 = mask116 := congrArg (fun a => fullMask 1 box769 ||| a) eq114
private noncomputable def box770 : List (Fin 29) := [1,9,14,17,18,22,28]
private noncomputable def box771 : List (Fin 29) := [1,4,12,16,22,27,28]
private noncomputable def box772 : List (Fin 29) := [1,4,13,16,22,26,28]
private noncomputable def box773 : List (Fin 29) := [3,4,12,16,18,26,27]
private noncomputable def leaf117 : SignCertificate.Tree 29 := .leaf [(203,box10),(406,box769),(58,box53),(58,box770),(58,box771),(29,box772),(29,box773)] [] 203
private theorem checked117 : leaf117.checkCount tally 6 376740 mask114 pos114 neg116 := by decide +kernel
private theorem ok117 : SignCertificate.Excludes 28 6 pos114 neg116 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf117 thresholdOK eq114 checked117
private noncomputable def box774 : List (Fin 29) := [0,4,7,16,23,24,27]
private noncomputable def pos118 := box774 :: pos116
private noncomputable def neg118 := box774 :: seedNeg
private noncomputable def mask118 := fullMask 1 box774 ||| mask116
private theorem eq118 : fullUnion 1 pos118 = mask118 := congrArg (fun a => fullMask 1 box774 ||| a) eq116
private noncomputable def box775 : List (Fin 29) := [2,6,11,12,15,17,19]
private noncomputable def pos119 := box775 :: pos116
private noncomputable def neg119 := box775 :: neg118
private noncomputable def mask119 := fullMask 1 box775 ||| mask116
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box775 ||| a) eq116
private noncomputable def box776 : List (Fin 29) := [3,6,10,14,21,22,26]
private noncomputable def box777 : List (Fin 29) := [3,5,10,14,20,25,26]
private noncomputable def box778 : List (Fin 29) := [1,8,9,14,22,25,28]
private noncomputable def box779 : List (Fin 29) := [1,8,10,14,20,25,28]
private noncomputable def box780 : List (Fin 29) := [1,8,10,13,21,26,28]
private noncomputable def box781 : List (Fin 29) := [1,5,9,18,21,26,28]
private noncomputable def box782 : List (Fin 29) := [1,5,10,18,22,24,28]
private noncomputable def box783 : List (Fin 29) := [3,5,9,14,19,22,28]
private noncomputable def box784 : List (Fin 29) := [3,9,10,14,20,22,25]
private noncomputable def box785 : List (Fin 29) := [5,8,10,13,18,22,25]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(812,box774),(1015,box775),(145,box776),(87,box777),(145,box778),(58,box779),(145,box780),(290,box781),(29,box782),(145,box783),(145,box10),(232,box784),(116,box785)] [] 812
private theorem checked120 : leaf120.checkCount tally 6 376740 mask116 pos116 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos116 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq116 checked120
private noncomputable def box786 : List (Fin 29) := [1,7,10,12,14,19,24]
private noncomputable def pos121 := box786 :: pos119
private noncomputable def neg121 := box786 :: neg118
private noncomputable def mask121 : Nat := unionDigits% 29 1 1 seedMask [0,9,10,14,15,23,27] [3,4,7,10,14,16,22] [3,7,8,10,12,15,19] [2,6,8,11,15,18,20] [1,3,7,11,16,22,25] [2,6,8,10,14,19,24] [2,6,11,12,15,17,19] [1,7,10,12,14,19,24]
private theorem cached121 : fullMask 1 box786 ||| mask119 = mask121 := by decide +kernel
private theorem eq121 : fullUnion 1 pos121 = mask121 := (congrArg (fun a => fullMask 1 box786 ||| a) eq119).trans cached121
private noncomputable def box787 : List (Fin 29) := [3,6,10,13,18,21,28]
private noncomputable def box788 : List (Fin 29) := [3,6,9,14,17,22,28]
private noncomputable def box789 : List (Fin 29) := [3,6,9,15,18,22,27]
private noncomputable def box790 : List (Fin 29) := [2,5,11,18,20,21,28]
private noncomputable def box791 : List (Fin 29) := [2,5,11,17,18,22,28]
private noncomputable def box792 : List (Fin 29) := [4,6,11,16,17,21,26]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(174,box774),(29,box787),(319,box786),(58,box788),(29,box783),(87,box789),(58,box790),(29,box791),(87,box10),(29,box792)] [(58,box11)] 203
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box793 : List (Fin 29) := [0,8,13,16,20,21,24]
private noncomputable def pos123 := box793 :: pos121
private noncomputable def neg123 := box793 :: neg118
private noncomputable def mask123 := fullMask 1 box793 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box793 ||| a) eq121
private noncomputable def box794 : List (Fin 29) := [3,4,6,10,14,18,26]
private noncomputable def pos124 := box794 :: pos121
private noncomputable def neg124 := box794 :: neg123
private noncomputable def mask124 := fullMask 1 box794 ||| mask121
private theorem eq124 : fullUnion 1 pos124 = mask124 := congrArg (fun a => fullMask 1 box794 ||| a) eq121
private noncomputable def box795 : List (Fin 29) := [2,11,13,15,18,23,25]
private noncomputable def box796 : List (Fin 29) := [2,9,10,12,21,22,28]
private noncomputable def box797 : List (Fin 29) := [2,9,11,12,19,22,28]
private noncomputable def box798 : List (Fin 29) := [2,8,12,14,16,22,28]
private noncomputable def box799 : List (Fin 29) := [2,7,10,15,17,22,28]
private noncomputable def box800 : List (Fin 29) := [1,9,12,14,19,23,28]
private noncomputable def box801 : List (Fin 29) := [1,9,12,15,19,24,27]
private noncomputable def leaf125 : SignCertificate.Tree 29 := .leaf [(232,box794),(145,box774),(29,box795),(203,box793),(29,box796),(87,box797),(29,box798),(29,box799),(29,box800),(29,box801)] [] 203
private theorem checked125 : leaf125.checkCount tally 6 376740 mask121 pos121 neg124 := by decide +kernel
private theorem ok125 : SignCertificate.Excludes 28 6 pos121 neg124 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf125 thresholdOK eq121 checked125
private noncomputable def box802 : List (Fin 29) := [2,4,6,10,17,20,25]
private noncomputable def pos126 := box802 :: pos124
private noncomputable def neg126 := box802 :: neg123
private noncomputable def mask126 := fullMask 1 box802 ||| mask124
private theorem eq126 : fullUnion 1 pos126 = mask126 := congrArg (fun a => fullMask 1 box802 ||| a) eq124
private noncomputable def box803 : List (Fin 29) := [1,7,10,15,18,27,28]
private noncomputable def box804 : List (Fin 29) := [3,8,10,13,15,23,28]
private noncomputable def box805 : List (Fin 29) := [5,9,12,14,15,19,28]
private noncomputable def box806 : List (Fin 29) := [1,10,13,15,19,23,27]
private noncomputable def box807 : List (Fin 29) := [1,9,11,15,19,25,27]
private noncomputable def box808 : List (Fin 29) := [1,9,12,15,18,26,27]
private noncomputable def box809 : List (Fin 29) := [3,7,12,14,15,25,27]
private noncomputable def box810 : List (Fin 29) := [3,8,13,14,17,19,28]
private noncomputable def box811 : List (Fin 29) := [3,9,14,15,16,19,28]
private noncomputable def leaf127 : SignCertificate.Tree 29 := .leaf [(638,box802),(58,box803),(116,box774),(290,box793),(29,box804),(58,box805),(58,box806),(203,box800),(29,box807),(58,box808),(87,box809),(29,box810),(29,box811)] [] 406
private theorem checked127 : leaf127.checkCount tally 6 376740 mask124 pos124 neg126 := by decide +kernel
private theorem ok127 : SignCertificate.Excludes 28 6 pos124 neg126 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf127 thresholdOK eq124 checked127
private noncomputable def box812 : List (Fin 29) := [1,2,6,9,17,23,28]
private noncomputable def pos128 := box812 :: pos126
private noncomputable def neg128 := box812 :: neg123
private noncomputable def mask128 := fullMask 1 box812 ||| mask126
private theorem eq128 : fullUnion 1 pos128 = mask128 := congrArg (fun a => fullMask 1 box812 ||| a) eq126
private noncomputable def box813 : List (Fin 29) := [3,5,12,15,18,23,26]
private noncomputable def box814 : List (Fin 29) := [3,5,11,14,19,24,26]
private noncomputable def box815 : List (Fin 29) := [3,5,11,12,19,25,27]
private noncomputable def box816 : List (Fin 29) := [3,5,10,15,19,24,26]
private noncomputable def box817 : List (Fin 29) := [4,9,12,14,18,19,26]
private noncomputable def box818 : List (Fin 29) := [4,7,11,14,15,22,27]
private noncomputable def box819 : List (Fin 29) := [4,7,10,12,17,22,27]
private noncomputable def box820 : List (Fin 29) := [5,7,10,14,18,22,25]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(203,box812),(203,box793),(29,box813),(29,box814),(58,box815),(58,box816),(58,box817),(87,box818),(58,box819),(29,box820),(29,box60)] [] 203
private theorem checked129 : leaf129.checkCount tally 6 376740 mask126 pos126 neg128 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos126 neg128 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq126 checked129
private noncomputable def box821 : List (Fin 29) := [1,6,10,13,17,19,22]
private noncomputable def pos130 := box821 :: pos128
private noncomputable def neg130 := box821 :: neg123
private noncomputable def mask130 := fullMask 1 box821 ||| mask128
private theorem eq130 : fullUnion 1 pos130 = mask130 := congrArg (fun a => fullMask 1 box821 ||| a) eq128
private noncomputable def box822 : List (Fin 29) := [2,7,11,12,20,24,27]
private noncomputable def box823 : List (Fin 29) := [4,5,10,14,18,24,26]
private noncomputable def box824 : List (Fin 29) := [3,5,11,15,18,24,26]
private noncomputable def box825 : List (Fin 29) := [4,5,10,13,15,26,28]
private noncomputable def box826 : List (Fin 29) := [2,5,9,12,21,25,28]
private noncomputable def box827 : List (Fin 29) := [3,8,9,12,15,26,28]
private noncomputable def box828 : List (Fin 29) := [3,5,11,13,20,21,28]
private noncomputable def box829 : List (Fin 29) := [3,5,9,15,20,21,28]
private noncomputable def leaf131 : SignCertificate.Tree 29 := .leaf [(58,box822),(348,box774),(667,box821),(29,box823),(116,box824),(29,box825),(87,box826),(145,box827),(58,box793),(29,box828),(116,box829)] [] 406
private theorem checked131 : leaf131.checkCount tally 6 376740 mask128 pos128 neg130 := by decide +kernel
private theorem ok131 : SignCertificate.Excludes 28 6 pos128 neg130 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf131 thresholdOK eq128 checked131
private noncomputable def box830 : List (Fin 29) := [1,4,6,10,18,23,26]
private noncomputable def pos132 := box830 :: pos130
private noncomputable def neg132 := box830 :: neg123
private noncomputable def mask132 := fullMask 1 box830 ||| mask130
private theorem eq132 : fullUnion 1 pos132 = mask132 := congrArg (fun a => fullMask 1 box830 ||| a) eq130
private noncomputable def box831 : List (Fin 29) := [3,9,10,16,17,21,26]
private noncomputable def box832 : List (Fin 29) := [0,9,16,20,22,24,28]
private noncomputable def box833 : List (Fin 29) := [2,10,11,14,17,22,27]
private noncomputable def box834 : List (Fin 29) := [2,9,13,15,19,22,25]
private noncomputable def box835 : List (Fin 29) := [5,8,9,15,17,22,25]
private noncomputable def box836 : List (Fin 29) := [3,9,13,14,18,19,27]
private noncomputable def box837 : List (Fin 29) := [3,7,12,13,15,22,28]
private noncomputable def box838 : List (Fin 29) := [3,9,11,14,17,19,28]
private noncomputable def box839 : List (Fin 29) := [3,9,12,15,16,19,28]
private noncomputable def box840 : List (Fin 29) := [3,5,9,15,16,24,28]
private noncomputable def box841 : List (Fin 29) := [2,5,9,14,17,27,28]
private noncomputable def box842 : List (Fin 29) := [4,5,11,14,17,21,28]
private noncomputable def leaf133 : SignCertificate.Tree 29 := .leaf [(4988,box830),(145,box831),(29,box832),(3016,box793),(812,box833),(174,box834),(406,box835),(29,box836),(1479,box837),(406,box838),(464,box839),(522,box840),(116,box841),(29,box842)] [] 3045
private theorem checked133 : leaf133.checkCount tally 6 376740 mask130 pos130 neg132 := by decide +kernel
private theorem ok133 : SignCertificate.Excludes 28 6 pos130 neg132 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf133 thresholdOK eq130 checked133
private noncomputable def box843 : List (Fin 29) := [2,5,9,12,14,18,26]
private noncomputable def pos134 := box843 :: pos132
private noncomputable def neg134 := box843 :: neg123
private noncomputable def mask134 := fullMask 1 box843 ||| mask132
private theorem eq134 : fullUnion 1 pos134 = mask134 := congrArg (fun a => fullMask 1 box843 ||| a) eq132
private noncomputable def box844 : List (Fin 29) := [1,4,11,17,22,25,28]
private noncomputable def box845 : List (Fin 29) := [3,6,10,17,20,22,25]
private noncomputable def box846 : List (Fin 29) := [3,6,11,16,19,22,25]
private noncomputable def box847 : List (Fin 29) := [3,7,9,11,21,22,28]
private noncomputable def box848 : List (Fin 29) := [3,7,10,11,19,22,28]
private noncomputable def box849 : List (Fin 29) := [4,6,9,11,19,22,28]
private noncomputable def box850 : List (Fin 29) := [1,6,11,15,21,23,28]
private noncomputable def leaf135 : SignCertificate.Tree 29 := .leaf [(377,box793),(580,box843),(29,box844),(319,box774),(29,box845),(58,box846),(29,box847),(116,box848),(58,box849),(87,box850)] [] 406
private theorem checked135 : leaf135.checkCount tally 6 376740 mask132 pos132 neg134 := by decide +kernel
private theorem ok135 : SignCertificate.Excludes 28 6 pos132 neg134 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf135 thresholdOK eq132 checked135
private theorem ok134 : SignCertificate.Excludes 28 6 pos132 neg123 := SignCertificate.splitExcludes box843 (by decide) region40 ok135
private theorem ok132 : SignCertificate.Excludes 28 6 pos130 neg123 := SignCertificate.splitExcludes box830 (by decide) ok134 ok133
private theorem ok130 : SignCertificate.Excludes 28 6 pos128 neg123 := SignCertificate.splitExcludes box821 (by decide) ok132 ok131
private theorem ok128 : SignCertificate.Excludes 28 6 pos126 neg123 := SignCertificate.splitExcludes box812 (by decide) ok130 ok129
private theorem ok126 : SignCertificate.Excludes 28 6 pos124 neg123 := SignCertificate.splitExcludes box802 (by decide) ok128 ok127
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.splitExcludes box794 (by decide) ok126 ok125
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg118 := SignCertificate.splitExcludes box793 (by decide) region41 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg118 := SignCertificate.splitExcludes box786 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos116 neg118 := SignCertificate.splitExcludes box775 (by decide) ok121 ok120
private theorem ok118 : SignCertificate.Excludes 28 6 pos116 seedNeg := SignCertificate.splitExcludes box774 (by decide) region43 ok119
private theorem ok116 : SignCertificate.Excludes 28 6 pos114 seedNeg := SignCertificate.splitExcludes box769 (by decide) ok118 ok117
private theorem ok114 : SignCertificate.Excludes 28 6 pos112 seedNeg := SignCertificate.splitExcludes box759 (by decide) ok116 ok115
private theorem ok112 : SignCertificate.Excludes 28 6 pos110 seedNeg := SignCertificate.splitExcludes box753 (by decide) ok114 ok113
private theorem ok110 : SignCertificate.Excludes 28 6 pos108 seedNeg := SignCertificate.splitExcludes box743 (by decide) ok112 ok111
private theorem ok108 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box733 (by decide) ok110 ok109
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box11 (by decide) ok108 ok1

theorem region44 : SignCertificate.Excludes 28 6 [[1,4,8,11,14,19,27],[0,3,8,11,20,26,28],[0,4,12,14,18,20,28],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
